//! Pattern env extension: binding and labelling pattern variables, and operation-info
//! lookups.

use super::*;

// ── Pattern env extension ──────────────────────────────────────

/// A sort's parameters, each bound to the argument a receiver's (a scrutinee's) type writes for
/// it — what [`build_pattern_subst`] reads off that type, and [`walk_pattern_field_type_deep`]
/// applies to a type declared in those parameters (a field's, a provision's binding).
///
/// THE ARGUMENTS ARE THE RECEIVER'S, read where its type was written — and inside the sort
/// itself they name the sort's parameters too (`x: Car[V = List[T = V]]`), which there are the
/// ENCLOSING instance's, not the receiver's. So each parameter is replaced ONCE, never to a
/// fixpoint: `V ↦ List[T = V]` has none (MEASURED: the loader's stack overflowed on a member
/// reading `x.J` off such a parameter, and on one reading the field path `x.v.T`), and `A ↦
/// List[T = B], B ↦ Int64` would read the enclosing `B` as the receiver's `Int64`.
pub(super) struct PatternSubst {
    at: Substitution,
    /// An argument holds a parameter this binds, by its variable or by its reference: only
    /// then are the parameters renamed apart before they are replaced.
    captures: bool,
}

impl PatternSubst {
    pub(super) fn of(kb: &KnowledgeBase, at: Substitution) -> Self {
        let captures = at.iter().any(|(_, arg)| {
            let mut held = kb.collect_vars(arg);
            referenced_param_vars(kb, arg, &mut held);
            held.iter().any(|v| at.resolve_as_value(*v).is_some())
        });
        PatternSubst { at, captures }
    }

    /// The substitution as built: what to walk a type through where no argument holds a
    /// parameter.
    pub(super) fn as_built(&self) -> &Substitution {
        &self.at
    }

    /// Where an argument holds a parameter, the two substitutions to walk a type through in
    /// turn: the parameters renamed to fresh variables, then those bound to the arguments —
    /// whose own parameters nothing binds any more.
    pub(super) fn apart(&self, kb: &mut KnowledgeBase) -> Option<(Substitution, Substitution)> {
        if !self.captures {
            return None;
        }
        let mut apart = Substitution::new();
        let mut at = Substitution::new();
        let bound: Vec<(VarId, Value)> = self.at.iter().map(|(v, arg)| (*v, arg.clone())).collect();
        for (v, arg) in bound {
            let fresh = kb.fresh_var(v.name());
            let renamed = kb.alloc(Term::Var(Var::Global(fresh)));
            apart.bind_term(kb, v, renamed);
            at.bind_value(kb, fresh, arg);
        }
        Some((apart, at))
    }
}

/// Build a [`PatternSubst`] from a `parameterized(base, bindings)` type
/// for a constructor pattern's field types: each scrutinee binding's
/// param symbol maps to the type-param `Var(Global)` registered for
/// `parent_sort`, bound to the binding's value type. So
/// `case some(name)` over `Option[T = String]` resolves `some.value`'s
/// declared type to `String`, binding `name: String`.
///
/// Lookup is scoped to `parent_sort` via [`type_param_vid_in_sort`];
/// short-name resolution is ambiguous when many sorts declare
/// `sort T = ?`.
///
/// A TYPE ALIAS IS THE TYPE IT STANDS FOR (`x: IntS` under `sort IntS = Strm[T = Int64]`): its
/// application's bindings are the scrutinee's. Read as the bare name, an alias held none, so
/// `case strm(a)` bound `a` to `Strm`'s own `T`, which no annotation reached — `String.length(a)`
/// loaded on every build, and `a + b` over two such binders turned on which variable that `T`
/// happened to be (MEASURED: review 9's fix pass).
pub(super) fn build_pattern_subst(
    kb: &mut KnowledgeBase,
    scrutinee_type: &impl TermView,
    parent_sort: Symbol,
) -> Option<PatternSubst> {
    // WI-361: read the bindings form-agnostically — deep `parameterized(base,
    // bindings)` or term-backed `Fn{S, named}`. A non-parameterized scrutinee
    // (bare sort, arrow, …) yields no pattern subst. WI-342: carrier-agnostic
    // over [`TermView`] so a `Value::Node` scrutinee builds the subst too.
    let alias_shape = extract_sort_ref_sym(kb, scrutinee_type).and_then(|s| alias_leaf(kb, s));
    let extracted = match alias_shape {
        Some(shape) => extract_type(kb, &TermIdView(shape)),
        None => extract_type(kb, scrutinee_type),
    };
    let TypeExtractor::Parameterized { bindings, .. } = extracted else {
        return None;
    };

    let mut subst = Substitution::new();
    let mut any = false;
    for (param, value) in &bindings {
        if let Some(vid) = type_param_vid_in_sort(kb, parent_sort, *param) {
            // WI-342: bind the type-param value carrier-agnostically (`bind_value`),
            // so a `Value::Node` (denoted-bearing) type-param is preserved rather
            // than re-grounded. `walk_type_value` resolves a field type through this
            // binding via `resolve_as_value` (it may surface the Node); a ground
            // `Value::Term` binding is still read by `walk_type` (which narrows
            // to `Value::Term`).
            subst.bind_value(kb, vid, value.clone());
            any = true;
        }
    }
    any.then(|| PatternSubst::of(kb, subst))
}

/// WI-424 — a parametric sort's declared type parameters as `(param symbol,
/// canonical Var term)` pairs, source order — the same shape an operation's own
/// `type_params` take, so [`rigidify_op_type_params`] consumes either. Empty for a
/// non-sort or non-parametric `sort_sym`. Memoized on `kb.sort_param_pairs_cache`
/// because it is consulted per apply call site (receiver classification) and per eval
/// dispatch.
///
/// WI-954 — TWO MAP READS, and the `filter_map` is no longer a filter on anything.
/// This used to rebuild `<sort qn>.<param>` per parameter, re-resolve it globally, and
/// then chase its `SortAlias`, dropping any parameter whose alias was not a plain
/// `Var::Global` — a case that never arose (`add_type_param` is gated on
/// `TypeExpr::Variable`, so a declared parameter's alias IS a variable) and which the
/// loader now refuses outright. Both halves come straight from the declaration:
/// [`KnowledgeBase::type_param_syms_of`] for the parameters in source order,
/// [`KnowledgeBase::canonical_type_param_var`] for each one's variable.
///
/// ITS DOMAIN WIDENED, deliberately and without a gate. Passed an OPERATION symbol this
/// used to answer empty — a bracket parameter has no `SortAlias` for the old route to
/// chase — and now answers that operation's bracket parameters. That is coherent with
/// what this function is for (the doc above: "the same shape an operation's own
/// `type_params` take"), and adding a kind gate to preserve the old emptiness would be
/// a new rule with nothing asking for it. Every production caller passes a SORT or a
/// namespace; the one that could see the difference is `sort_application_parts`, whose
/// two branches produce the same `Some((sym, vec![]))` either way.
pub(super) fn sort_type_params_as_pairs(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
) -> Rc<Vec<(Symbol, TermId)>> {
    if let Some(cached) = kb.sort_param_pairs_cache.borrow().get(&sort_sym) {
        return cached.clone();
    }
    let pairs: Vec<(Symbol, TermId)> = kb
        .type_param_syms_of(sort_sym)
        .iter()
        .filter_map(|&param| Some((param, published_param_var(kb, sort_sym, param)?)))
        .collect();
    let rc = Rc::new(pairs);
    kb.sort_param_pairs_cache
        .borrow_mut()
        .insert(sort_sym, rc.clone());
    rc
}

/// [`sort_type_params_as_pairs`]' pairs with each variable as the `Var` it is — the shape
/// [`rigidify_op_type_params`] takes. TOTAL, because that function admits an entry only
/// when it IS a `Term::Var(Global)` (WI-849: the op table is `Var`-typed, the sort table
/// still `TermId`-typed); a non-var would mean that filter changed under us.
pub(super) fn param_pairs_as_vars(
    kb: &KnowledgeBase,
    pairs: &[(Symbol, TermId)],
) -> Vec<(Symbol, Var)> {
    pairs
        .iter()
        .map(|(n, t)| match kb.get_term(*t) {
            Term::Var(v) => (*n, *v),
            other => unreachable!(
                "sort_type_params_as_pairs admits only `Term::Var(Global)`, got {other:?}"
            ),
        })
        .collect()
}

/// WI-954 — the canonical variable of a parameter its OWNER has declared, with the
/// miss made LOUD. The two readers that enumerate `type_param_syms_of` and then look
/// each entry up ([`sort_type_params_as_pairs`], [`reconstruct_sort_params`]) would
/// otherwise drop a parameter silently, and dropping one is exactly what WI-384 says
/// must never happen — the built type would carry fewer named args than the sort
/// declares.
///
/// THE TWO GATES ARE NOT THE SAME PREDICATE, which is why this can miss at all.
/// Publication (`load`'s `assert_sort_alias`) is gated on [`is_sort_param_symbol`] —
/// the parameter's own DECLARING scope — while these readers enumerate the OWNER's
/// scope. They coincide because three of the four `add_type_param` sites register into
/// the scope the symbol was defined in; the `Item::AbstractSort` arm does not, since a
/// DOTTED `sort a.b.T = ?` written in a sort body defines `T` into the namespace
/// `ensure_intermediate_namespaces` made and registers it on the SORT. What that
/// spelling should mean is a separate question; this makes sure it cannot be answered
/// by quietly losing the parameter.
///
/// LATENT, NOT LIVE: the assertion does not fire anywhere in the workspace suite
/// (measured — 29 binaries, 4441 tests), so no corpus program writes that shape. It is
/// here because the divergence is reachable in principle and its symptom — a built type
/// with fewer named args than the sort declares — is silent by nature.
pub(super) fn published_param_var(
    kb: &KnowledgeBase,
    owner: Symbol,
    param: Symbol,
) -> Option<TermId> {
    let published = kb.canonical_type_param_var(param);
    debug_assert!(
        published.is_some(),
        "WI-954: `{}` declares `{}` as a type parameter but no canonical variable was \
         published for it — the type built for `{0}` would silently lose the parameter",
        kb.qualified_name_of(owner),
        kb.qualified_name_of(param),
    );
    published
}

/// The canonical `Var::Global` `parent_sort` declares for the parameter NAMED by
/// `param_sym` (a bare `T` off a binding key, or a qualified one). The resolution
/// itself is [`type_param_global_var`] — the same one the σ-class side uses, so a
/// carrier grounded here and a requirement attributed there speak of one variable.
///
/// Anchoring to `parent_sort` is what makes it hygienic: `sort T = ?` recurs across
/// List, Option, Stream …, so a name alone identifies nothing. WI-954 —
/// [`KnowledgeBase::type_param_sym_of`] anchors it by asking the OWNER for its own
/// declared parameters, where the pre-WI-954 spelling rebuilt `<parent qn>.<name>` and
/// re-resolved it against the whole table.
pub(super) fn type_param_vid_in_sort(
    kb: &KnowledgeBase,
    parent_sort: Symbol,
    param_sym: Symbol,
) -> Option<crate::kb::term::VarId> {
    let declared = kb.type_param_sym_of(parent_sort, kb.local_name_of(param_sym))?;
    type_param_global_var(kb, declared)
}

/// WI-20260827-EJ5F5 — what a pattern is being asked to do, which decides whether a bare
/// name in it is a CONSTRUCTOR or a BINDER.
///
/// The two are genuinely different questions and only the writing position separates
/// them, since the kernel spells a pattern binder as a bare identifier (`pattern_var` in
/// `grammar.js`) and spells a nullary constructor the same way.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum PatternRole {
    /// A `match` arm — REFUTABLE, so a bare name that names one of the position's own
    /// nullary constructors is that constructor (kernel-language.md, "Constructor
    /// patterns resolve against the scrutinee, not the scope").
    MatchArm,
    /// A `let` or `lambda` binder — IRREFUTABLE by construction, so every bare name is a
    /// binder however the surrounding scope spells its constructors. Rewriting one would
    /// turn a total binding into a partial match that fails at run time.
    Binder,
    /// A lambda's PARAMETER as a whole — a [`PatternRole::Binder`] whose tuple, if it is
    /// one, is the lambda's binder LIST and no tuple pattern: how many parameters a slot
    /// takes is the arity check's to say, in its own words (`a scalar `A` has no
    /// components to spread`), so the list is not held to the slot as a tuple pattern is
    /// ([`tuple_outside_position`]). What stands inside it is a `Binder`.
    ParameterList,
}

impl PatternRole {
    /// The role of a pattern's sub-patterns.
    fn within(self) -> Self {
        match self {
            PatternRole::MatchArm => PatternRole::MatchArm,
            PatternRole::Binder | PatternRole::ParameterList => PatternRole::Binder,
        }
    }
}

/// WI-20261001-80ZV8 — WHOSE TYPE IS THREADED INTO A BINDER'S SLOT, which decides what a slot
/// that type leaves open may be closed to ([`closed_where_named`]).
///
/// A slot left open means two opposite things. In a VALUE's type it is a slot nothing fixed:
/// `nil` has no element, `Bag.empty()` no member, and the bottom type says exactly that. In
/// a DECLARED type it is a slot the declaration leaves to whoever supplies the value —
/// `lambda (xs: List) -> …` takes ANY list, and a callback checked against `f: (o: Option) ->
/// Int64` any option — so a value does stand there, of a type the body does not know. Given
/// the bottom type, `lambda (xs: List) -> match xs  case cons(h, _) -> String.length(h)`
/// loaded and was then called with `[1]` (MEASURED, found reviewing the first cut of the
/// bottom fill). It is the unknown it always was.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BinderOf {
    /// The type of the VALUE being bound: a `let`'s expression, a `match` scrutinee, and
    /// what a pattern takes out of either.
    Value,
    /// A DECLARED type: a lambda parameter's annotation, the parameter slot of the arrow a
    /// lambda is checked against, a `let` annotation over a value whose own type is not
    /// known.
    Declaration,
}

/// WI-20260904-50B2K — WHAT AN ABSENT TYPE AT A SUB-PATTERN POSITION MEANS, which is the
/// one thing that decides what a binder with no type mints.
///
/// [`bind_and_label_pattern`] reaches its fallback whenever no type threads into a
/// binder's slot, and until now it minted the same inert `type_var` for BOTH reasons an
/// absence can have. That is the conflation this ticket separates one level up, found one
/// level down, and it was MEASURED: flipping the fallback wholesale to the engine's own
/// variable failed four rows, all `match s case SetLiteral(a, _, _) -> a` over a
/// `Set[T = Int64]`, with "expected Int64, got ??pat".
///
/// The two questions, and why the answer differs:
///
///   * `Unnameable` — the DECLARATION is what is missing. `SetLiteral` is a parse-level
///     marker with no declared field types, so its sub-patterns arrive with no context
///     type and NOTHING CAN EVER PIN THEM. An inference variable here stays unsolved
///     forever and reaches a conformance check unbound, which is a fail-open; the inert
///     form is structurally ground, so the check runs and compatible-with-anything is
///     exactly the M6 flounder posture `make_type_var` documents.
///   * `ToBeInferred` — a type EXISTS one level up and is itself a hole. `lambda (a, b)`
///     whose param type is rung 3's fresh variable is the case: the components are
///     precisely what inference must solve, and inference must COMMIT.
///
/// Not derivable at the fallback itself — it is a property of the PARENT, and by then the
/// parent's type is gone. So it is threaded, and each recursing arm answers for its own
/// children: a constructor field always `Unnameable` (no parent type can supply a
/// declaration the entity does not have), a tuple component from whether the parent type
/// is an unsolved variable, and either arm INHERITS when it has no type of its own — a
/// tuple nested in an undeclared constructor field is still unnameable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum UnpinnedBinder {
    /// Nothing can ever supply a type here. Keep the inert form.
    Unnameable,
    /// The type is to be INFERRED. Mint the engine's own variable, as the lambda's
    /// rung 3 does.
    ToBeInferred,
}

/// WI-20260904-50B2K — is a sub-pattern's PARENT type itself an inference hole, so that
/// its components are to be inferred rather than unnameable?
///
/// `Var::Global` ONLY. A `Var::Rigid` is a type parameter rigidified for the duration of
/// a body check (WI-392 / WI-1059) — a type that IS named, just abstract — and its
/// components are no more solvable than an undeclared field's. A concrete parent type
/// that simply is not a tuple is not a hole either: that is an arity or shape defect
/// belonging to whichever check owns it, and minting a bindable variable there would
/// invent evidence.
///
/// BOTH CARRIERS, because a type value is carrier-neutral in the typer: rung 3 mints a
/// `Value::Term` wrapping a `Term::Var` (a variable in TYPE position is interned by
/// construction — `TypeChild::Interned` holds a `TermId`), while WI-109's `Value::Var` is
/// the same variable spelled at the value level. Reading only one of them would answer
/// `false` for a hole depending on which side built it.
fn parent_type_is_inference_hole(kb: &KnowledgeBase, parent: &Value) -> bool {
    inference_hole_var(kb, parent).is_some()
}

/// The variable a type that is an inference hole ([`parent_type_is_inference_hole`]) is.
pub(super) fn inference_hole_var(kb: &KnowledgeBase, parent: &Value) -> Option<VarId> {
    match parent {
        Value::Var(Var::Global(v)) => Some(*v),
        Value::Term { id, .. } => match kb.get_term(*id) {
            Term::Var(Var::Global(v)) => Some(*v),
            _ => None,
        },
        _ => None,
    }
}

/// WI-20260827-EJ5F5 — re-point an arm's body / guard at the constructors the pattern
/// rewrite resolved, replacing every reference to a binder the rewrite REMOVED.
///
/// WHY THIS IS NEEDED AT ALL, and why it is not the pattern's job: the LOADER pushes a
/// `match_branch`'s written binder names onto its local-name frame before any type
/// exists (`load.rs`'s `binder_syms` / `local_names_stack`), so an arm body's `red`
/// inside `case red -> red` was already remapped to that binder's FRESH symbol. Rewriting
/// the pattern removes the binding; without this the reference resolves to nothing and
/// the program that used to load — wrongly, as a catch-all — stops loading. MEASURED:
/// `11:21: type mismatch in red.name: expected resolved name, got unresolved`.
///
/// The substitution is the arm's own meaning, and it is exactly what the PARENTHESIZED
/// spelling already gets for free: `case red() -> red` loads today and reads `red` as the
/// constructor, because the loader pushes no frame entry for a `pattern_constructor`.
/// Leaving the bare spelling to refuse would put a difference back between two spellings
/// this ticket exists to make identical.
///
/// NO CAPTURE. Each binding site mints its OWN symbol (WI-550), so an inner
/// `let red = …` / `lambda red -> …` inside the arm binds a DIFFERENT symbol and its
/// references remap to that one; `dead` reaches only the references the loader pointed at
/// the removed binder. A nested pattern is `NodeKind::Pattern`, whose `as_expr` is `None`,
/// so the walk returns it untouched rather than rewriting a binder into a constructor.
pub(super) fn repoint_arm_binders(
    node: &Rc<NodeOccurrence>,
    pairs: &[(Symbol, Symbol)],
) -> Rc<NodeOccurrence> {
    if pairs.is_empty() {
        return Rc::clone(node);
    }
    let Some(expr) = node.as_expr() else {
        return Rc::clone(node);
    };
    let hit = |sym: Symbol| pairs.iter().find(|(dead, _)| *dead == sym).map(|(_, c)| *c);
    // The three leaf spellings a body reference to a binder can arrive in — the same
    // three `body_specialize::reduce` substitutes for an inlined parameter.
    let leaf = match expr {
        Expr::VarRef { name } => hit(*name).map(|c| Expr::VarRef { name: c }),
        Expr::Ref(sym) => hit(*sym).map(Expr::Ref),
        Expr::Ident(sym) => hit(*sym).map(Expr::Ident),
        _ => None,
    };
    if let Some(e) = leaf {
        return NodeOccurrence::new_expr(e, node.span, node.owner);
    }
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
    crate::kb::node_occurrence::for_each_child(expr, |c| {
        children.push(repoint_arm_binders(c, pairs))
    });
    let rebuilt = crate::kb::simp_rewrite::reassemble(node, &children);
    // `red()` — the APPLIED spelling of the same reference. The loader saw the binder,
    // not a constructor, so it built an `Apply` whose FUNCTOR is the binder symbol; the
    // functor is not a child, so the walk above cannot reach it. Re-pointed after the
    // rebuild so the arguments are already done. Driven by
    // `an_arm_body_may_name_its_own_constructor`'s applied row.
    //
    // The other symbol-carrying `Expr` shapes are NOT reference positions for a binder
    // and are deliberately left alone: `Constructor.name` and `TypeValue.head` are
    // resolved declarations the loader only mints for a name it already resolved,
    // `DotApply.name` is a member selected ON the receiver (which IS a child, so the
    // walk reaches it), and every `*Within` form is post-elaboration — none can carry a
    // binder symbol here, and none could be driven if it were written.
    if let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        type_args,
        recv_type,
    }) = rebuilt.as_expr()
    {
        if let Some(ctor) = hit(*functor) {
            return NodeOccurrence::new_expr(
                Expr::Apply {
                    // WI-20260829-W6JH0: re-pointing the FUNCTOR does not change what the
                    // call's result was claimed to be — carry it.
                    recv_type: recv_type.clone(),
                    functor: ctor,
                    pos_args: pos_args.clone(),
                    named_args: named_args.clone(),
                    type_args: type_args.clone(),
                },
                rebuilt.span,
                rebuilt.owner,
            );
        }
    }
    rebuilt
}

/// WI-20260827-EJ5F5 — the nullary constructor a `Pattern::Var` OCCURRENCE denotes, or
/// `None` when it is an ordinary binder. The occurrence-level wrapper of
/// [`pattern_var_ctor_sym`], and the one all three readers go through.
///
/// The `: T` gate lives HERE rather than at the rewrite because it is a property of what
/// the name MEANS, not of what one reader does with it. When it sat at the rewrite alone,
/// `case (red: C) -> …` was a catch-all at run time while `collect_covered_entities`
/// recorded `red` as COVERED (so a genuinely non-exhaustive match reported nothing) and
/// `pattern_match_value` put the ground `eq(s, Ref(red))` into an arm that runs for every
/// OTHER constructor too — a false fact feeding guard and proof checking. An annotation is
/// only ever written on a binder, so it answers the question for every reader at once.
pub(super) fn var_pattern_ctor(
    kb: &KnowledgeBase,
    pattern: &NodeOccurrence,
    name: Symbol,
    scrutinee_ctors: &[Symbol],
) -> Option<Symbol> {
    if pattern.pattern_type_ann().is_some() {
        return None;
    }
    pattern_var_ctor_sym(kb, name, scrutinee_ctors)
}

/// The nullary constructor a bare `match`-arm name denotes at a position of type
/// `position_type`, or `None` when it is an ordinary binder.
///
/// The candidate set is derived HERE from the position's own type, by the same two calls
/// the enclosing `match` uses for its top-level scrutinee (`sort_functor_of_view` then
/// [`sort_constructor_syms`]) — so a NESTED position (`case some(red)`, `case (red, n)`)
/// asks the question of the type actually threaded to it, which is what makes the
/// resolution uniform with depth instead of stopping at the arm's outermost pattern.
pub(super) fn match_arm_nullary_ctor(
    kb: &KnowledgeBase,
    pattern: &NodeOccurrence,
    name: Symbol,
    position_type: Option<&Value>,
) -> Option<Symbol> {
    let ctors: Vec<Symbol> = position_type
        .and_then(|t| sort_functor_of_view(kb, t))
        .map(|s| sort_constructor_syms(kb, s))
        .unwrap_or_default();
    // The rewrite asks one question MORE than the other two readers — see
    // [`declares_a_nullary_entity`] for why that is a second question and not a second
    // answer to the shared one.
    var_pattern_ctor(kb, pattern, name, &ctors).filter(|c| declares_a_nullary_entity(kb, *c))
}

/// Bind a pattern's variables into `env`, AND record each tuple binder's component
/// label on the pattern (WI-803). Named for both jobs: as `extend_env_from_pattern`
/// it advertised only the first, so the second — whose result a caller must thread
/// onward or silently lose — lived only in the `#[must_use]` message.
///
/// WI-511 (WI-348): reads the `Pattern` occurrence DIRECTLY (no `pattern_to_term`
/// lowering, no `Ref`/`Fn` carrier to disambiguate). The sub-patterns are
/// already `Rc<NodeOccurrence>` children, so the recursion threads occurrences.
///
/// WI-803: RETURNS the pattern, relabelled — the same `Rc` when nothing changed,
/// a rebuilt one when a tuple binder list learned its components' LABELS from
/// `scrutinee_type` (`Pattern::Tuple.labels`, which `match_tuple_pattern` then
/// destructures by). The comment this function's three callers used to carry, "the
/// typer doesn't rewrite patterns", is no longer true, and the caller must thread
/// the result into its `reassemble` — a dropped result is not a compile error, it
/// is a binder list that silently falls back to reading by SLOT, which is the
/// WI-788 wrong answer the labels exist to prevent.
#[must_use = "WI-803: the relabelled pattern must reach the reassembled node, or \
              destructuring silently falls back to positional"]
pub(super) fn bind_and_label_pattern(
    kb: &mut KnowledgeBase,
    env: &mut TypingEnv,
    pattern: &Rc<NodeOccurrence>,
    scrutinee_type: Option<Value>,
    // The stable value path the value taken apart is, as the body names it (`h`, `h.s`),
    // where it is one: a binder is an alias of it, as a `let` of it is, and a field it
    // destructures is read at the path ([`PathOpenings`]). `None` for anything else.
    scrutinee_path: Option<&[Symbol]>,
    // WI-20260827-EJ5F5: which QUESTION this pattern is being read as. Threaded
    // unchanged into every sub-pattern — a `match` arm's whole pattern is refutable,
    // so each position inside it is too.
    role: PatternRole,
    // WI-20261001-80ZV8: whose type `scrutinee_type` is — see [`BinderOf`]. Threaded
    // unchanged into every sub-pattern: what is taken out of a declared type is declared.
    bound: BinderOf,
    // WI-20260827-EJ5F5: every `(dead binder, constructor)` pair this call rewrote, at
    // any depth. The caller MUST apply them to the arm's body and guard
    // ([`repoint_arm_binders`]) — the loader captured the written name into the arm's
    // local-name frame before any type was known, so a body reference to it is a
    // `VarRef` at the now-removed binder's fresh symbol and resolves to nothing. Empty
    // for `PatternRole::Binder`, which never rewrites.
    repointed: &mut Vec<(Symbol, Symbol)>,
    // WI-20260904-50B2K: what an ABSENT type at THIS position means — see
    // [`UnpinnedBinder`]. Read only by the `Pattern::Var` fallback; every recursing arm
    // answers it afresh for its own children, or inherits when it has no type either.
    unpinned: UnpinnedBinder,
    // WI-794: contradictions between a binder's WRITTEN annotation and the type the
    // context threads into its slot. An out-param rather than a `Result` because
    // env-extension must CONTINUE past a bad binder — every other binder in the same
    // pattern still has to land in the env, or the body reports a cascade of
    // `UnresolvedName`s that hide the real diagnostic.
    errors: &mut Vec<TypeError>,
    // WI-20260904-34J8Z: each tuple pattern bound here over a type that is an inference hole,
    // at any depth — the caller hands them to its walk ([`WalkSolutions::shapes`]).
    shapes: &mut Vec<TupleShape>,
    // WI-20261121-204T6: the type each binder of a lambda's parameter list whose binders project
    // one another is bound at, closed once before the list is bound ([`closed_binder_types`]);
    // `None` for any other pattern. Handed to the list's own elements only, not below them.
    closed: Option<&HashMap<Symbol, Value>>,
) -> Rc<NodeOccurrence> {
    let Some(pat) = pattern.as_pattern() else {
        return Rc::clone(pattern);
    };
    // WI-819: the binder's own annotation hangs on the pattern OCCURRENCE, not
    // on `Pattern::Var` — so it is read the same way for every variant.
    let type_ann = pattern.pattern_type_ann();
    let whole = role;
    let role = whole.within();
    match pat {
        Pattern::Var { name } => {
            // WI-20260827-EJ5F5: A BARE NAME THAT NAMES ONE OF THIS POSITION'S OWN
            // NULLARY CONSTRUCTORS IS THAT CONSTRUCTOR, not a binder — the spec rule
            // "Constructor patterns resolve against the scrutinee, not the scope", which
            // until now the typer applied to EXHAUSTIVENESS and to the arm's Γ fact and
            // to nothing that runs. The evaluator and `folded_call_match` read the stored
            // `Pattern`, so a `Var` there bound the whole scrutinee: `case red -> 1` was a
            // catch-all, every later arm was dead, and `pick(green())` answered 1.
            //
            // Rewriting HERE, rather than in the loader, is what the spec says and the
            // only place it can be done: which constructors are in view is a property of
            // the scrutinee's TYPE, which no load pass holds. The rewritten pattern
            // reaches everything downstream because the typer is tree-producing —
            // `MatchFinal` reassembles the match from `branch_patterns` and
            // `set_op_body_node` writes the result back.
            //
            // A WRITTEN ANNOTATION opts out (`case (red: C) -> …`): `: T` is only ever
            // written on a binder, so it is the author saying which of the two they meant,
            // and it is the repair for a binder whose name collides with a constructor.
            if role == PatternRole::MatchArm {
                if let Some(ctor) =
                    match_arm_nullary_ctor(kb, pattern, *name, scrutinee_type.as_ref())
                {
                    repointed.push((*name, ctor));
                    return NodeOccurrence::new_pattern(
                        Pattern::Constructor {
                            name: ctor,
                            pos_args: Vec::new(),
                            named_args: Vec::new(),
                        },
                        pattern.span,
                        pattern.owner,
                    );
                }
            }
            // Bind the pattern var even when its type is unknown — a
            // pattern-bound name is in scope regardless. Without this,
            // tuple-destructuring lambda params (`lambda (a, b) -> ...`, whose
            // sub-patterns recurse here with no component type) and match vars
            // over an un-inferred scrutinee stayed unbound and every reference
            // failed as `UnresolvedName`. (WI-289)
            // WI-517: a binder may carry its own `: Type` annotation
            // (`lambda (a: A, b: B) -> ...`). The type threaded from the
            // surrounding context (`scrutinee_type` — a constructor field, a
            // tuple component of a KNOWN scrutinee/expected type) takes
            // PRIORITY: it is what the value actually is, and the body is
            // checked against it. The binder's own annotation is used only as a
            // FALLBACK when the context type is unknown — the no-expected-arrow
            // case the WI targets (`let f = lambda (a: A, b: B) -> add(a, b)`),
            // where the threaded type is None and each element would otherwise
            // mint a fresh var and leave `add` dispatch-ambiguous. Letting the
            // context win (not the annotation) keeps this sound: a contradicting
            // annotation in a known-context position surfaces loudly through the
            // body's own use of the binder (bound to the real type), instead of
            // the lambda's arrow advertising one type while its body assumes
            // another. (The single-binder `lambda (x: T) -> ...` path pins
            // `param_type` from the annotation at the lambda level, so its arrow
            // reflects the annotation and a mismatch is caught by subsumption.)
            //
            // WI-794 — THE CONTEXT STILL WINS, but the losing annotation is no longer
            // DISCARDED SILENTLY. WI-517's claim above, that a contradiction "surfaces
            // loudly through the body's own use of the binder", holds only when the body
            // actually USES that binder at a type-constraining position: in
            // `lambda (a: Int64, b: String) -> a` nothing ever reads `b`, so the `String`
            // was accepted and ignored. That is the silent skip CLAUDE.md rules out — the
            // annotation is the user's explicit statement of intent, so a contradicting
            // one is now reported here, where the two types are both in hand.
            // WI-342: the env binds a carrier-agnostic `Value`, so a
            // `Value::Node` component type is preserved, not re-grounded.
            // The annotation occurrence rides alongside its `Value` to carry the span.
            // MEASURED: that span is currently the enclosing lambda's, not the written
            // type's — `term_to_expr_leaf_occ` stamps the annotation with its PARENT
            // pattern's span (node_occurrence.rs), because the loader lowers the
            // annotation through hash-consed KB terms, which own no span (one shared term,
            // many sites). So the diagnostic locates the lambda and names the BINDER to
            // disambiguate which annotation is meant. Reading it from the occurrence
            // anyway rather than hard-coding the pattern's: if per-annotation spans are
            // ever preserved, this sharpens with no change here.
            // INTERNED, not carried as a `Value::Node`, and that is load-bearing rather
            // than incidental. Comparing on the occurrence carrier was TRIED and makes
            // `resolved_type_is_ground` answer false — `node_type_is_ground` walks a
            // `Type`/`EffectExpression` spine, and a pattern's `type_ann` child is not yet
            // in that form (hence the "ground it to a `Value::Term`" step the lambda arm
            // performs on the same child). The gate then stands the check DOWN and every
            // contradiction loads clean again. Measured: 6 of the 11 WI-794 tests failed,
            // and precisely the rejection ones — a silent no-op of exactly the kind this
            // ticket exists to remove, caught only because those tests assert the
            // `binder-annotation` TAG rather than a bare `is_err`.
            //
            // One term per annotated binder is therefore the price of the check, and
            // nothing is wasted: when the context wins, this term answers the comparison;
            // when it does not, the same term becomes the binder's type below.
            // WI-819: decoded by `pattern_annotation_value`, the one reader —
            // carrier-preserving, so a `denoted`-bearing binder annotation is
            // compared as itself rather than flattened.
            // WI-1059: the annotation is discharged to the SAME level as the context
            // before the two are compared. `let seed: List[T = xs.T]` states a
            // projection; the context that reaches here has already had its projections
            // eliminated at the let site, so comparing the two raw reports a
            // contradiction between a type and itself — `expected List[T = ?T], got
            // List[T = xs.T]`. WI-819 avoided that by writing the ELIMINATED form back
            // onto the pattern, but that form can hold a pass-local skolem and the
            // pattern lands in the stored tree ([`value_contains_rigid`]), so the
            // discharge belongs here, where it is read, rather than in what is kept. The
            // env is the same `Symbol -> type` resolver the let site used.
            //
            // It is read as the `let` site and the lambda arm read theirs
            // ([`read_written_annotation`]), so where one of them threads its reading in as
            // the context — a `let`'s annotation holding a rigid, which is not written back,
            // and a lambda's one parameter — the two are one type. One difference, as before
            // SG16K: they read at the expression, this at the annotation, which carries no
            // rewrite's origin — so in a lambda a `@[simp]` rule's right-hand side wrote, a
            // denoting name's `internal` member is asked from the calling body's scope here
            // and from the rule's there (not driven).
            //
            // A projection that does not read is REFUSED here, and the raw annotation is the
            // binder's type, so the rest of the pattern still binds. Where the `let` site or
            // the lambda arm read the same annotation, they refused it first and this is never
            // reached; what reaches it is a binder of its own — one of several a lambda's
            // parameter list or a `let`'s tuple names, a `match` arm's — which no other site
            // reads. It was kept raw in silence (WI-20261103-SG16K's review: `lambda (s:
            // List[T = x.Nope], b: Int64)` loaded).
            let ann_ty: Option<(&Rc<NodeOccurrence>, Value)> = type_ann.and_then(|ann| {
                let v = pattern_annotation_value(kb, ann)?;
                // WI-20261001-89WZR: and to the body's PARAMETERS, as the `let` site reads
                // its whole-pattern annotation — so one binder's annotation naming a type
                // parameter in scope can be compared with the context at all (below).
                let v = written_type_at_body_rigids(kb, env, &v);
                let v = if value_contains_projection(kb, &v) {
                    let ctx = TypeErrorContext::BinderAnnotation { binder: *name };
                    match read_written_annotation(kb, env, &v, &ctx, ann) {
                        Ok(read) => read,
                        Err(e) => {
                            errors.push(e);
                            v
                        }
                    }
                } else {
                    v
                };
                Some((ann, v))
            });
            if let (Some(ctx), Some((ann_occ, ann))) = (scrutinee_type.as_ref(), ann_ty.as_ref()) {
                if let Some(err) =
                    binder_annotation_conflict(kb, *name, ctx, ann, Some(ann_occ.span.span))
                {
                    errors.push(err);
                }
            }
            let ty = scrutinee_type
                .or_else(|| ann_ty.map(|(_, v)| v))
                .unwrap_or_else(|| {
                    // WI-20260904-50B2K — THIS SITE SERVED BOTH QUESTIONS AT ONCE, the
                    // same conflation the ticket separates one level up, found one level
                    // down. It is now SPLIT, and [`UnpinnedBinder`] carries which one is
                    // being asked; the split is what the first attempt lacked, measured:
                    // flipping the whole site to the engine's variable failed FOUR rows,
                    // all `match s case SetLiteral(a, _, _) -> a` over a `Set[T = Int64]`
                    // with "type mismatch in match.rule (rule): expected Int64, got
                    // ??pat".
                    //
                    // THE NAME IS SHARED and only the FORM differs, which is the point:
                    // both are still "the sub-pattern's type", so a diagnostic that
                    // prints one reads the same as before.
                    let fresh = kb.intern("?pat");
                    match unpinned {
                        // A type EXISTS one level up and is itself a hole — a tuple
                        // binder whose param type is the lambda's own rung 3. The
                        // components are exactly what inference must solve, so this mints
                        // what rung 3 mints — including its CARRIER: WI-20260904-02ERR
                        // removed the interning caveat this comment used to record, so a
                        // per-site inference variable is no longer pinned in the term
                        // store. The two producers must move together; fixing only rung 3
                        // would leave every tuple-binder component still interned.
                        UnpinnedBinder::ToBeInferred => {
                            let vid = kb.fresh_var(fresh);
                            Value::Var(Var::Global(vid))
                        }
                        // The DECLARATION is what is missing and no parent can supply it.
                        // `SetLiteral` is a parse-level marker with no declared field
                        // types, so nothing will ever pin this; the inert form is
                        // structurally ground, which keeps the conformance check RUNNING
                        // and compatible-with-anything rather than withheld on an
                        // unsolvable variable.
                        UnpinnedBinder::Unnameable => Value::term(kb.make_type_var(fresh)),
                    }
                });
            // WI-20261001-80ZV8: what the value leaves open is closed where it gets a name
            // ([`closed_where_named`]) — once: a binder of a lambda's parameter list whose
            // binders project one another was closed, from this same type, before the list was
            // bound ([`closed_binder_types`], WI-20261121-204T6).
            let ty = match closed.and_then(|c| c.get(name)) {
                Some(closed) => closed.clone(),
                None => closed_where_named(kb, ty, Some(*name), bound, pattern.span, pattern.owner),
            };
            // A binder over a stable path is an alias of it, so a projection off the binder
            // is the one off the path (`case hold(s)` over `h` makes `s.E` `h.s.E`); over
            // anything else it is its own receiver. A reading through it is a reading of the
            // path at the binder's type, which a `let` that writes its variable's type makes
            // another than the path's own (`let t: Hold3 = k` over `k: hold3`): the body's
            // record is told, so it reads the one value at both (WI-20261221-0H36M).
            match scrutinee_path {
                Some(path) => {
                    let canonical = env.canonicalize_receiver_path(path.to_vec());
                    env.path_openings().aliased_at(canonical, &ty);
                    env.bind_var(*name, ty);
                    env.bind_receiver_alias(*name, path.to_vec());
                }
                None => {
                    env.bind_var(*name, ty);
                    env.clear_receiver_alias(*name);
                }
            }
            // Proposal 050.1: what the binder holds — the field path it reads, or the
            // regions of the value taken apart — so a write through it is charged where
            // that memory lies when its scope ends ([`charge_local_writes`]).
            env.bind_memory(*name, env.pattern_binder_memory(kb, scrutinee_path));
            // A binder writes no labels of its own; its `type_ann` is an Expr-kind
            // child the typer does not rewrite here.
            Rc::clone(pattern)
        }
        Pattern::Constructor {
            name,
            pos_args,
            named_args,
        } => {
            // WI-20261012-80259: the constructor the written name denotes HERE. A case is
            // named among the position's own constructors, imported or not, and it is that
            // constructor's fields the sub-patterns are typed from.
            let ctor_sym =
                position_constructor(kb, *name, scrutinee_type.as_ref()).unwrap_or(*name);
            // WI-20261012-80259: a name that denotes no constructor matches nothing, at
            // any position; one that does is a constructor the position can hold, or the
            // pattern is refused. The position is asked as its type reached here, before
            // what it leaves open is closed below: an open slot is not a type to be
            // outside of.
            if kb.sort_of_constructor(ctor_sym).is_none() {
                errors.push(TypeError::NoConstructor {
                    span: Some(pattern.span.span),
                    name: ctor_sym,
                });
            } else if let Some(position) = scrutinee_type.as_ref() {
                if let Some(err) = constructor_outside_position(kb, ctor_sym, position, pattern) {
                    errors.push(err);
                }
            }
            // WI-20261001-80ZV8: a scrutinee taken apart is a value read, and what its type
            // leaves open is one unknown for every binder below ([`closed_where_named`]) —
            // left open, a binder over `v: T` took the sort's own declaration variable.
            let scrutinee_type = scrutinee_type
                .map(|ty| closed_where_named(kb, ty, None, bound, pattern.span, pattern.owner));
            let field_types = kb.entity_field_types(ctor_sym).map(|f| f.to_vec());
            // Substitute the scrutinee's type args into the constructor's
            // declared field types. For `case some(name)` over
            // `Option[T = String]`, `some.value`'s declared type `T` resolves
            // to `String` — without this `name` binds to the raw type-param
            // term and surfaces as a bare `TermId` in later return-type checks.
            //
            // WI-946: the TOTAL belongs-to. For an EPONYMOUS parametric sort
            // (`sort Box { sort T = ?; entity Box(v: T) }`) the strict view
            // answered `None`, `build_pattern_subst` was never run, and `v` stayed
            // the abstract `T` — so `case Box(v) -> v` in an op returning `Int64`
            // over a `Box[T = Int64]` scrutinee was FALSELY REJECTED, while the
            // sort-nested spelling of the same declaration type-checked.
            let parent_sort = kb.sort_of_constructor(ctor_sym);
            let subst = scrutinee_type
                .as_ref()
                .zip(parent_sort)
                .and_then(|(st, p)| build_pattern_subst(kb, st, p));
            // WI-803: a constructor's sub-patterns may THEMSELVES be tuple binder
            // lists (`case Box((a, b)) ->`), so the rebuilt children are collected
            // in `for_each_pattern_child` order — positional then named — and
            // handed to `reassemble_pattern`, which returns this same `Rc` when
            // none of them moved.
            let mut rebuilt: Vec<Rc<NodeOccurrence>> =
                Vec::with_capacity(pos_args.len() + named_args.len());
            // WI-20260827-1F0QP: WHICH field a positional sub-pattern takes is the
            // rank-among-NOT-named rule, one owner
            // ([`KnowledgeBase::rank_positional_among_unnamed`]) — not a leading-index
            // copy. In `case two(y, a: 1)`, `y` is field `b`, so it must be typed from
            // `b`'s declared type. Zipping by index typed it from `a` instead, which is
            // invisible while an entity's fields share a type and a WRONG BINDER TYPE
            // the moment they don't (`a_mixed_pattern_binder_is_typed_from_the_field_it_takes`).
            let named_syms: SmallVec<[Symbol; 2]> = named_args.iter().map(|(s, _)| *s).collect();
            let pos_fields = match field_types.as_ref().map(|f| {
                let decl: SmallVec<[Symbol; 4]> = f.iter().map(|(s, _)| *s).collect();
                KnowledgeBase::rank_positional_among_unnamed(
                    &decl,
                    |fs| named_syms.contains(&fs),
                    pos_args.len(),
                )
            }) {
                Some(PositionalPlan::Assign(fields)) => Some(fields),
                // No declared field types to rank among, or more positional
                // sub-patterns than unfilled fields — an ill-formed pattern the
                // arity checks refuse elsewhere. Fall back to the slot, which types
                // what it can and leaves the rest `None`, as before.
                _ => None,
            };
            // The declared field each sub-pattern takes: a POSITIONAL one the field it RANKS to,
            // a NAMED one (WI-445: `case Box(v: some(x))`) the field it names — by FIELD NAME,
            // order-independent, so robust to declaration order.
            let declared_at = |i: usize| match &pos_fields {
                Some(fields) => field_types
                    .as_ref()
                    .and_then(|f| f.iter().find(|(fs, _)| *fs == fields[i])),
                None => field_types.as_ref().and_then(|f| f.get(i)),
            };
            let declared_named = |field_sym: Symbol| {
                field_types
                    .as_ref()
                    .and_then(|fields| fields.iter().find(|(fname, _)| *fname == field_sym))
            };
            // WI-20261001-80ZV8: what a field leaves open is opened here, where it is taken
            // out ([`FieldOpening`]) — once for the pattern, so a variable two fields share
            // is one unknown for both binders.
            //
            // OVER A STABLE PATH the fields are read AT THE PATH (`h.s`), as the expression `h.s`
            // and a written `h.s.E` read them, out of the body's record — so the three are one
            // type, and a variable two fields share is the holder's one unknown
            // ([`PathOpenings`]). Only when the path HAS a type for every field the pattern
            // takes out: one the holder's constructors declare alike ([`resolve_field_type`]).
            // A field typed by the constructor (`node(next: Box[T = ?])` beside `same(next:
            // Self)`) is no read the path can name — read at the path, `case same(m)` took the
            // opening `case node(n)` had made — and beside it the pattern reads none at the
            // path, so a variable it shares with another field stays one unknown of the
            // pattern's: read at the path for the field that had a type there, `case two(p, q)
            // -> agree(p, q)` split `?x` in two (MEASURED, both on a first cut of this rule).
            let at_path: Option<HashMap<Symbol, Value>> =
                scrutinee_path.zip(scrutinee_type.as_ref()).and_then(|(_, holder)| {
                    (0..pos_args.len())
                        .map(declared_at)
                        .chain(named_args.iter().map(|(f, _)| declared_named(*f)))
                        .map(|declared| {
                            let (field, _) = declared?;
                            let ctx = TypeErrorContext::EntityField {
                                entity: ctor_sym,
                                field: *field,
                            };
                            let (ty, _) = resolve_field_type(kb, holder, *field, &ctx, None).ok()?;
                            Some((*field, ty))
                        })
                        .collect()
                });
            let opening = field_types
                .as_ref()
                .filter(|_| at_path.is_none())
                .map(|fields| FieldOpening::of(kb, parent_sort, fields, scrutinee_type.as_ref()));
            // The type a sub-pattern over `declared` is bound at, and the path it takes apart
            // where the pattern reads at the path.
            let opened = |kb: &mut KnowledgeBase,
                          env: &TypingEnv,
                          declared: Option<&(Symbol, Value)>,
                          sub_pat: &Rc<NodeOccurrence>|
             -> (Option<Value>, Option<Vec<Symbol>>) {
                if let (Some(path), Some(at_path), Some(holder), Some((field, _))) =
                    (scrutinee_path, &at_path, &scrutinee_type, declared)
                {
                    let mut sub = path.to_vec();
                    sub.push(*field);
                    let at = ValuePath::of(&sub).expect("a field's path has its holder's head");
                    let read = open_field_at_path(
                        kb,
                        at_path[field].clone(),
                        holder,
                        Some(at),
                        Some(Recorded {
                            openings: env.path_openings(),
                            path: at,
                            holder,
                        }),
                        pattern.span,
                        pattern.owner,
                    );
                    return (Some(read), Some(sub));
                }
                // WI-342: the field type is a carrier-agnostic `Value`
                // (`entity_field_types`); resolve its sort-level type params
                // through the pattern subst without re-grounding. Deep-walk: a
                // parameterized field type (`source: Stream[T = T, E = E]`)
                // carries its type params NESTED in the `Fn`, which the shallow
                // `walk_type_value` left unsubstituted — so the destructure did
                // not thread the scrutinee's element / effect into the
                // sub-pattern var (WI-413).
                let field_type = match (declared, &subst) {
                    (Some((_, ty)), Some(s)) => Some(walk_pattern_field_type_deep(kb, s, ty)),
                    (Some((_, ty)), None) => Some(ty.clone()),
                    (None, _) => None,
                };
                let binder = match sub_pat.as_pattern() {
                    Some(Pattern::Var { name }) => Some(*name),
                    _ => None,
                };
                let read = match &opening {
                    Some(opening) => field_type
                        .map(|ty| opening.open(kb, ty, binder, pattern.span, pattern.owner)),
                    None => field_type,
                };
                (read, None)
            };
            // POSITIONAL sub-patterns: the field each one RANKS to (its declared type).
            for (i, sub_pat) in pos_args.iter().enumerate() {
                let (field_type, sub_path) = opened(kb, env, declared_at(i), sub_pat);
                rebuilt.push(bind_and_label_pattern(
                    kb,
                    env,
                    sub_pat,
                    field_type,
                    sub_path.as_deref(),
                    role,
                    bound,
                    repointed,
                    // WI-20260904-50B2K: a constructor field with no declared type is
                    // UNNAMEABLE whatever the scrutinee is — the missing thing is the
                    // ENTITY's declaration, and no parent type can supply it. Not
                    // inherited and not computed from `scrutinee_type`: a `SetLiteral`
                    // under an as-yet-unsolved scrutinee is no more solvable than one
                    // under a concrete `Set[T = Int64]`.
                    UnpinnedBinder::Unnameable,
                    errors,
                    shapes,
                    None,
                ));
            }
            // NAMED sub-patterns: the field each one names.
            for (field_sym, sub_pat) in named_args {
                let (field_type, sub_path) = opened(kb, env, declared_named(*field_sym), sub_pat);
                rebuilt.push(bind_and_label_pattern(
                    kb,
                    env,
                    sub_pat,
                    field_type,
                    sub_path.as_deref(),
                    role,
                    bound,
                    repointed,
                    // The positional loop's reason, unchanged by binding position.
                    UnpinnedBinder::Unnameable,
                    errors,
                    shapes,
                    None,
                ));
            }
            // WI-819: `rebuilt` holds SUB-PATTERNS only — the pattern's own `: T`
            // is carried across by the reassembler, since binding rewrites
            // sub-patterns and never the annotation.
            if ctor_sym == *name {
                crate::kb::node_occurrence::reassemble_pattern_subpatterns(pattern, &rebuilt)
            } else {
                // The name was read at the position, and the stored pattern says which
                // constructor that was: what runs matches the one that was typed.
                let mut rebuilt = rebuilt.into_iter();
                let pos_args: Vec<Rc<NodeOccurrence>> =
                    rebuilt.by_ref().take(pos_args.len()).collect();
                let named_args: Vec<(Symbol, Rc<NodeOccurrence>)> = named_args
                    .iter()
                    .map(|(field, _)| *field)
                    .zip(rebuilt)
                    .collect();
                NodeOccurrence::new_pattern_annotated(
                    Pattern::Constructor {
                        name: ctor_sym,
                        pos_args,
                        named_args,
                    },
                    type_ann.map(Rc::clone),
                    pattern.span,
                    pattern.owner,
                )
            }
        }
        Pattern::Tuple {
            positional,
            labels: old_labels,
        } => {
            // When the scrutinee is a tuple type, bind each sub-pattern to its
            // component type — so `lambda (a, b) -> a + b` checked against
            // `Function[(Int, Int), Int]` types a/b as Int and `+` dispatches
            // uniquely. Otherwise the component type is unknown and the
            // sub-pattern var mints a fresh type var.
            // WI-803: keep the component NAMES, which this read used to discard
            // (`named_tuple_field_types` maps them away). They are what binder `i`
            // is typed FROM, and recording them on the pattern is what lets the
            // matcher fetch that same component at run time instead of trusting
            // slot `i` of whatever value arrives — the WI-788 disagreement.
            // WI-20261012-80259: a tuple pattern matches a tuple and nothing else, so it is
            // held to its position as a literal and a constructor are.
            if let Some(position) = scrutinee_type
                .as_ref()
                .filter(|_| whole != PatternRole::ParameterList)
            {
                if let Some(err) = tuple_outside_position(kb, positional.len(), position, pattern) {
                    errors.push(err);
                }
            }
            let fields: Option<Vec<(Symbol, Value)>> = scrutinee_type
                .as_ref()
                .and_then(|t| named_tuple_field_pairs(kb, t));
            // WI-794: the index zip pairs binder `i` with component `i`, which is a
            // TRUSTWORTHY correspondence only at EQUAL arity — the rule
            // `validate_callback_effect_row` already follows for its place map. At
            // unequal arity binder `i` sits against an unrelated component, so an
            // annotation check there blames the annotation for what is really a missing
            // or extra parameter. MEASURED on the first cut of this fix:
            // `lambda (x: Int64, y: Int64)` at a `(a: Int64, b: String, c: Int64)` slot
            // reported "binder y: expected String, got Int64".
            //
            // Only the CHECK stands down; the BINDING is deliberately left exactly as it
            // was. Withholding the components instead was tried and REVERTED — fresh binder
            // vars made `p - q` dispatch-ambiguous in `wi785…::arity_mismatch_is_refused`
            // (then `…_still_refuses_to_match`, while that shape loaded and failed at the
            // match; WI-801 refuses it at load). So a misaligned component still types its
            // binder, and the arity defect is left to whichever check genuinely owns it.
            let aligned = fields.as_ref().is_none_or(|f| f.len() == positional.len());
            // WI-20260904-34J8Z: A KNOWN TUPLE OF ANOTHER WIDTH where an IRREFUTABLE pattern takes
            // one apart — a `let`'s, or one nested in a lambda's binder list — is refused, as one
            // the uses decide is ([`TupleShape`]) — kernel-language §6.7, "a binder list whose
            // length differs from its expected tuple's component count is a mismatch". `let (a, b)
            // = (1, 2, 3)` loaded and raised `match_failed`, where nothing else could happen. A
            // `match` arm's count is the match's: it does not match, and the next arm is tried
            // (WI-20261012-80259). A lambda's own list is the application match's (`visit.rs`,
            // WI-801).
            if !aligned && whole == PatternRole::Binder {
                if let Some(position) = scrutinee_type.as_ref() {
                    errors.push(TypeError::TypeMismatch {
                        site: TypeError::here(),
                        span: Some(pattern.span.span),
                        context: TypeErrorContext::PatternPosition {
                            pattern: WrittenPattern::Tuple,
                        },
                        expected: unsaid_tuple_of(kb, positional.len()),
                        quoted: None,
                        actual: position.clone(),
                    });
                }
            }
            // WI-20260904-34J8Z: THE VALUE'S TYPE IS A VARIABLE THE WALK HAS NOT DECIDED — a
            // tuple nested in a lambda's binder list, or one a `let` or a `match` takes apart
            // from an un-annotated binder. The pattern does not decide it: it spells no labels
            // (§6.7), and a positional tuple bound here would refuse every named value handed
            // to it (§4.5). Each element is typed at what it writes ([`written_component_types`],
            // as a lambda's own tuple is) and the pattern is held to the walk as a
            // [`TupleShape`], which each use's σ then meets: a value of another width or no
            // tuple is refused there, and a component types its binder there. Before, each
            // binder got a variable nothing tied to the parent's, and a use reached none of
            // them. A literal, a constructor or a wildcard element is bound as it was, its own
            // type standing in the shape.
            let hole = scrutinee_type.as_ref().and_then(|t| inference_hole_var(kb, t));
            let at_hole: Option<Vec<Value>> =
                hole.map(|_| written_component_types(kb, env, positional, "?pat", &HashMap::new()));
            // WI-20260904-50B2K: a component with no type of its own asks the question its
            // PARENT's type answers — an unsolved variable one level up makes every
            // component an inference hole (`lambda (a, b) -> a + b` at rung 3), while no
            // parent type at all leaves the question exactly as it reached here (a tuple
            // nested in an undeclared constructor field is still unnameable).
            //
            // Computed ONCE, above the loop: it is a property of this node, not of slot
            // `i`. And read only when `fields` gave the child nothing — a component that
            // IS typed never reaches the fallback.
            let child_unpinned = match scrutinee_type.as_ref() {
                Some(t) if parent_type_is_inference_hole(kb, t) => UnpinnedBinder::ToBeInferred,
                Some(_) => UnpinnedBinder::Unnameable,
                None => unpinned,
            };
            let mut rebuilt: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(positional.len());
            for (i, sub_pat) in positional.iter().enumerate() {
                // At a hole, a binder and a nested tuple are typed at what the element writes
                // — the component the shape holds them to. The other elements are bound as
                // they were.
                let at_hole_comp = at_hole
                    .as_ref()
                    .filter(|_| {
                        matches!(
                            sub_pat.as_pattern(),
                            Some(Pattern::Var { .. } | Pattern::Tuple { .. })
                        )
                    })
                    .map(|c| c[i].clone());
                let comp = fields
                    .as_ref()
                    .and_then(|f| f.get(i))
                    .map(|(_, v)| v.clone())
                    .or(at_hole_comp);
                rebuilt.push(if aligned {
                    bind_and_label_pattern(
                        kb,
                        env,
                        sub_pat,
                        comp,
                        None,
                        role,
                        bound,
                        repointed,
                        child_unpinned,
                        errors,
                        shapes,
                        closed.filter(|_| whole == PatternRole::ParameterList),
                    )
                } else {
                    let mut misaligned = Vec::new();
                    let bound_sub = bind_and_label_pattern(
                        kb,
                        env,
                        sub_pat,
                        comp,
                        None,
                        role,
                        bound,
                        repointed,
                        child_unpinned,
                        &mut misaligned,
                        shapes,
                        closed.filter(|_| whole == PatternRole::ParameterList),
                    );
                    // WI-20261012-80259: what is dropped is what was judged against a
                    // component the binder does not sit at. A name that denotes no
                    // constructor says nothing of the component, and is kept.
                    errors.extend(
                        misaligned
                            .into_iter()
                            .filter(|e| matches!(e, TypeError::NoConstructor { .. })),
                    );
                    bound_sub
                });
            }
            // WI-803: the LABELS, recorded only when there is one component per
            // binder. `aligned` is exactly that condition, and it is the right gate
            // for two independent reasons:
            //
            //  * a MISALIGNED list has no correspondence to record — binder `i`
            //    already sits against an unrelated component, which is what the
            //    WI-794 note above is about;
            //  * leaving the labels empty there keeps the POSITIONAL path, whose
            //    count test refuses the shape at run time wherever no load check has
            //    (`lambda (p, q)` against a 3-component tuple is refused at load since
            //    WI-801, `wi785…::arity_mismatch_is_refused`). A by-label read would
            //    not care about the extra component and would quietly succeed —
            //    turning a loud arity failure into an accepted program, which is the
            //    wrong direction.
            //
            // Width subtyping is unaffected: it makes the VALUE wider than the
            // type, never the type wider than the binder list, so a value with
            // extra components still meets a labelled pattern and its extras go
            // unread — exactly as a `.a` / `.c` reader would leave them.
            let labels: Vec<Symbol> = match &fields {
                Some(f) if aligned => f.iter().map(|(name, _)| *name).collect(),
                _ => Vec::new(),
            };
            let result = if labels == *old_labels {
                // Nothing new to record, so the "reuse `occ` when no child moved"
                // rule stays under its owner — the same call the Constructor arm
                // above makes. Hand-rolling the `Rc::ptr_eq` scan here as well left
                // two copies of that rule in one function, free to drift apart.
                crate::kb::node_occurrence::reassemble_pattern_subpatterns(pattern, &rebuilt)
            } else {
                // The labels changed, so `reassemble_pattern`'s "reuse when no
                // child moved" rule cannot apply — rebuild directly. WI-819: the
                // annotation is read straight off the occurrence, not recovered
                // from `rebuilt`, which holds sub-patterns only.
                NodeOccurrence::new_pattern_annotated(
                    Pattern::Tuple {
                        positional: rebuilt,
                        labels,
                    },
                    type_ann.map(Rc::clone),
                    pattern.span,
                    pattern.owner,
                )
            };
            if let (Some(parent), Some(components)) = (hole, at_hole) {
                let binders = positional.iter().map(|p| extract_pattern_var_name(p)).collect();
                let refutable = whole == PatternRole::MatchArm;
                shapes.push(TupleShape::new(Rc::clone(&result), parent, components, binders, refutable));
            }
            result
        }
        // A literal binds nothing, and is held to its position (WI-20261012-80259).
        Pattern::Literal { value } => {
            if let Some(position) = scrutinee_type.as_ref() {
                let written = literal_sort(kb, value);
                if let Some(err) = pattern_outside_position(
                    kb,
                    WrittenPattern::Literal,
                    Some(&written),
                    |_| written.clone(),
                    position,
                    pattern,
                ) {
                    errors.push(err);
                }
            }
            Rc::clone(pattern)
        }
        // wildcard — no bindings, and it matches at every position
        Pattern::Wildcard => Rc::clone(pattern),
    }
}

/// WI-20261012-80259 — an applied constructor written where the position holds no value it
/// builds: [`pattern_outside_position`] for `ctor`.
///
/// THE VALUE A CONSTRUCTOR PATTERN MATCHES IS THE ENTITY'S, which the subtype relation
/// already reads as its sort's (`sort_sym_compatible`'s entity leg) — so a position typed
/// at the sort, at the entity itself, or at anything the sort provides admits it, and the
/// refusal names the SORT, which is what the author compares with the position.
///
/// `ctor` is the constructor the written name denotes at the position
/// ([`position_constructor`]).
fn constructor_outside_position(
    kb: &mut KnowledgeBase,
    ctor: Symbol,
    position: &Value,
    pattern: &NodeOccurrence,
) -> Option<TypeError> {
    let (written, shown) = match constructor_pattern_sort(kb, ctor)? {
        ConstructedSort::Collection(collection) => (collection.clone(), collection),
        ConstructedSort::Of(sort) => (
            Value::term(kb.make_sort_ref(ctor)),
            Value::term(kb.make_sort_ref(sort)),
        ),
    };
    pattern_outside_position(
        kb,
        WrittenPattern::Constructor(ctor),
        Some(&written),
        |_| shown,
        position,
        pattern,
    )
}

/// WI-20261012-80259 — a tuple pattern written where no tuple can stand:
/// [`pattern_outside_position`] for a pattern of `arity` components. `case (x, y)` over a
/// `Box` loaded, and the arm never matched.
///
/// The empty pattern `()` is `Unit`'s one value. Any other is a tuple of that many
/// components of types nothing says here, which a tuple-typed position admits whatever
/// its own count — a count that differs is the match's to refuse, at run time — and no
/// sort does. Its type is built only to be printed in a refusal.
fn tuple_outside_position(
    kb: &mut KnowledgeBase,
    arity: usize,
    position: &Value,
    pattern: &NodeOccurrence,
) -> Option<TypeError> {
    if arity == 0 {
        let unit = Value::term(kb.make_named_tuple_type(&[]));
        return pattern_outside_position(
            kb,
            WrittenPattern::Tuple,
            Some(&unit),
            |_| unit.clone(),
            position,
            pattern,
        );
    }
    let shown = |kb: &mut KnowledgeBase| {
        let unsaid = kb.intern("?_");
        let fields: Vec<(Symbol, TermId)> = (0..arity)
            .map(|i| {
                let label = kb.intern(&crate::intern::positional_label(i));
                (label, kb.make_type_var(unsaid))
            })
            .collect();
        Value::term(kb.make_named_tuple_type(&fields))
    };
    pattern_outside_position(kb, WrittenPattern::Tuple, None, shown, position, pattern)
}

/// WI-20261012-80259 — the constructor an applied pattern's name denotes at a position,
/// where the scope resolved the name to NO constructor: the position's own of that name,
/// or `None`.
///
/// A CASE IS NAMED AMONG THE SCRUTINEE'S OWN CONSTRUCTORS, so it needs no import
/// (kernel-language, "Constructor patterns resolve against the scrutinee"): over `x: X`,
/// `case e1(v)` is `X.e1`. The loader leaves such a name unresolved, and the arm ran only
/// because the matcher compared last segments — on sub-patterns typed from no declaration
/// at all: `case pair(x, y) -> String.length(x)` over a pair of `Int64` loaded (MEASURED).
/// A position typed at an ENTITY has that entity for its one constructor.
///
/// A LOOKUP AMONG ONE SORT'S CONSTRUCTORS, not a comparison of two: a name the scope did
/// resolve to a constructor is that constructor — `case B.leaf(v)` over an `A` is `B`'s
/// and is refused — and a name that is no case of the position's sort is not found here.
/// `SetLiteral` is no case of `Set`: it is written `anthill.reflect.SetLiteral`.
///
/// THE NAME AS WRITTEN, whole: an unresolved name with a qualifier names nothing —
/// `case Bogus.e1(v)` was read as `X.e1` by its last segment (MEASURED, review). A name
/// the scope resolved to something that is NO constructor — an operation called `e1` in
/// scope — does not hide the case, and is looked up by the name it has; that one is no
/// longer known to have been written with a qualifier or without, so `case H.e1(v)` over
/// an operation `H.e1` is still read as the case (MEASURED, as before this change): a
/// pattern does not carry how its name was written.
fn position_constructor(
    kb: &mut KnowledgeBase,
    written: Symbol,
    position: Option<&Value>,
) -> Option<Symbol> {
    if kb.sort_of_constructor(written).is_some() {
        return None;
    }
    if !kb.symbols.is_resolved(written) && kb.qualified_name_of(written).contains('.') {
        return None;
    }
    let position = dealiased(kb, position?);
    let head = sort_functor_of_view(kb, &position)?;
    let mut own = sort_constructor_syms(kb, head);
    if own.is_empty() && kb.sort_of_constructor(head).is_some() {
        // The position's type is a constructor's own (variant) type, so its one
        // constructor is that declaration — the plain symbol, not the type face the
        // position names it by (WI-20260902-JB6RS).
        own.push(head.plain());
    }
    resolve_pattern_ctor(kb, written, &own)
}

/// What an applied constructor pattern's values are, for [`constructor_pattern_sort`].
enum ConstructedSort {
    /// The sort the constructor belongs to — itself, for a free-standing entity.
    Of(Symbol),
    /// The collection a `[…]` / `{…}` marker builds, as a type.
    Collection(Value),
}

/// The sort of the values an applied constructor pattern matches; `None` for a tuple's
/// marker, whose values have a tuple type and no sort — what a tuple pattern owes its
/// position is the tuple arm's.
///
/// A `[…]` / `{…}` marker stands for the collection it builds, as the literal does in an
/// expression: `case anthill.reflect.SetLiteral(a, _, _)` over a `Set` is how a set's
/// elements are taken apart.
fn constructor_pattern_sort(kb: &mut KnowledgeBase, ctor: Symbol) -> Option<ConstructedSort> {
    if kb.qualified_name_of(ctor) == dt::qualified(dt::TUPLE_LITERAL) {
        return None;
    }
    Some(match SeqLiteral::of_constructor(kb, ctor) {
        Some(kind) => {
            ConstructedSort::Collection(Value::term(kb.make_sort_ref_by_name(kind.base_name())))
        }
        None => ConstructedSort::Of(kb.sort_of_constructor(ctor).unwrap_or(ctor)),
    })
}

/// WI-20261012-80259 — THE TYPE A PATTERN STATES BY ITSELF: a literal's sort, the sort of
/// an applied constructor. `None` for a pattern that states none — a binder, a wildcard,
/// a tuple — and for a constructor whose sort has parameters.
///
/// Read where a lambda's parameter has no annotation and no expected arrow to take its
/// type from: `lambda circle(r) -> r` is a function of a `Shape`, as `lambda (s: Shape) ->
/// …` is, so applying it to a `Box` is refused at the call. Given the inference variable
/// every other unannotated parameter gets, the argument bound it and the program died
/// `match_failed`.
///
/// A PARAMETRIC SORT IS LEFT TO THE VARIABLE. `lambda some(x) -> x` states `Option` and
/// not its element, and the bare sort here is a DECLARED type ([`BinderOf::Declaration`]):
/// `x` is then an element nothing can name, where under the variable the argument says
/// it. MEASURED on the first cut: `let g = lambda some(x) -> x` then `g(o)` over an
/// `Option[T = Int64]`, returned as an `Int64`, was refused "expected Int64, got ?T".
/// Stating the sort at inference variables of its own is what would close it; until then
/// such a lambda applied to another sort's value still fails at the match.
pub(super) fn pattern_own_type(kb: &mut KnowledgeBase, pattern: &NodeOccurrence) -> Option<Value> {
    match pattern.as_pattern()? {
        Pattern::Literal { value } => Some(literal_sort(kb, value)),
        // A name that is no constructor states nothing, and is refused where it is bound.
        Pattern::Constructor { name, .. } if kb.sort_of_constructor(*name).is_none() => None,
        Pattern::Constructor { name, .. } => match constructor_pattern_sort(kb, *name)? {
            ConstructedSort::Of(sort) if kb.type_param_syms_of(sort).is_empty() => {
                Some(Value::term(kb.make_sort_ref(sort)))
            }
            ConstructedSort::Of(_) | ConstructedSort::Collection(_) => None,
        },
        Pattern::Var { .. } | Pattern::Wildcard | Pattern::Tuple { .. } => None,
    }
}

/// WI-20261012-80259 — A PATTERN IS TYPED AT ITS POSITION: a literal, an applied
/// constructor or a tuple written where no value it could match can stand is an error, at any depth
/// and in every role (`match` arm, `let`, lambda parameter). `Some(error)` when the
/// position's type decides against it, `None` when it admits the pattern or cannot be
/// asked.
///
/// The arm of such a pattern never matched, and nothing said so: `case 0` over a `Box`
/// and `case circle(r)` over a `Box` loaded, the second with `r` typed from `circle`'s own
/// field so that its body checked; in a `let` or a lambda parameter, where a pattern may
/// not fail, the program loaded and died `match_failed`.
///
/// THE QUESTION IS THE ONE AN EXPRESSION IS ASKED: would a value of the pattern's sort be
/// admitted here. So a position typed at a sort admits its own constructors and those of
/// every sort it is provided by — `case dog(n)` over an `Animal` that `Dog` provides — and a
/// literal of the position's type. A sort with abstract values admits none: a value there is
/// an instance, read through the sort's operations (`case cons(h, t)` over a `Stream` is
/// refused). It is asked of the position's SORT, its arguments left out: what an
/// argument says is said to the sub-pattern that field is threaded to, by this same check.
///
/// WHICH POSITIONS CAN BE ASKED. One whose type has a sort at its head; a tuple type, which
/// holds tuples and no literal or constructed value; the bottom type and an arrow, which
/// hold none of the three; and a RIGID — a type parameter of the enclosing operation or
/// sort, a slot a declared type leaves open, a projection off either — which inside a body
/// is a type equal to nothing but itself (kernel-language §8.1), so it holds none of the
/// three either: `f[T](x: T) = match x case 0 -> …` is refused as `if x then …` is.
///
/// A position whose type is STILL TO BE INFERRED is not judged — an unannotated binder's
/// variable, the inert form of a type nothing can name — and neither is any other head:
/// there the test stays a run-time one.
fn pattern_outside_position(
    kb: &mut KnowledgeBase,
    pattern: WrittenPattern,
    // The sort the pattern's values have, asked of a position typed at a sort; `None` for
    // a pattern whose values have none — a tuple of components.
    written: Option<&Value>,
    // What the refusal prints for the pattern, built only for one.
    shown: impl FnOnce(&mut KnowledgeBase) -> Value,
    position: &Value,
    at: &NodeOccurrence,
) -> Option<TypeError> {
    let position = dealiased(kb, position);
    let admitted = match type_head(kb, &position) {
        // A value typed at a sort with abstract values is an instance of that sort, used only
        // through its operations (proposal 073 §2): no pattern but a binder reads it — the
        // sort has no constructors, and the value it holds is not its provider's to match.
        TypeHead::SortRef(sort) | TypeHead::Parameterized { base: sort }
            if is_abstract_carrier_sort(kb, sort) =>
        {
            let actual = shown(kb);
            return Some(TypeError::Other {
                site: TypeError::here(),
                span: Some(at.span.span),
                context: TypeErrorContext::PatternPosition { pattern },
                expected: format!(
                    "a binder: a value of `{}` is an instance of `{}`, read only through its \
                     operations",
                    type_display_name_value(kb, &position),
                    kb.qualified_name_of(sort),
                ),
                actual: format!("a pattern of `{}`", type_display_name_value(kb, &actual)),
            });
        }
        TypeHead::SortRef(sort) | TypeHead::Parameterized { base: sort } => {
            written.is_some_and(|written| {
                let sort = Value::term(kb.make_sort_ref(sort));
                types_compatible(kb, &mut Substitution::new(), written, &sort)
            })
        }
        TypeHead::NamedTuple => pattern == WrittenPattern::Tuple,
        TypeHead::Nothing | TypeHead::Arrow => false,
        // A rigid: a type that is no literal's, no constructor's and no tuple's.
        TypeHead::Skolem(_) | TypeHead::RigidProjection | TypeHead::ExprCarried => false,
        TypeHead::TypeVar(_)
        | TypeHead::FlexVar(_)
        | TypeHead::PolyType
        | TypeHead::Denoted
        | TypeHead::EffectsRows
        | TypeHead::Error => return None,
    };
    if admitted {
        return None;
    }
    let actual = shown(kb);
    Some(TypeError::TypeMismatch {
        site: TypeError::here(),
        span: Some(at.span.span),
        context: TypeErrorContext::PatternPosition { pattern },
        expected: position,
        // Two types: the position's and the sort of what the pattern matches.
        quoted: None,
        actual,
    })
}

/// WI-794: does a binder's WRITTEN `: Type` annotation contradict the type the context
/// threads into its slot? `Some(error)` when the two are decisively incompatible, `None`
/// when they agree or when the pair cannot be judged.
///
/// DIRECTION. The binder is bound to `context_ty` — the context wins, which is WI-517's
/// soundness decision and is left untouched (see the `Pattern::Var` arm). So the
/// annotation is a CLAIM about a value that really has `context_ty`, and the claim is
/// truthful exactly when `context_ty` conforms to it: a WIDER annotation (`Int64` slot
/// annotated with a spec `Int64` provides) is imprecise but true and is accepted; a
/// NARROWER or disjoint one is false and is reported. The diagnostic then reads in the
/// user's direction — `expected` is what the slot really is, `actual` what they wrote.
///
/// GROUNDNESS GATE, the WI-385/WI-469 discipline: judge only when BOTH sides are DECIDED.
/// A generic callback slot (`(acc: Acc, x: xs.T) -> Acc`) threads a type var or an
/// unresolved projection into the binder, and an annotation is a legitimate way to PIN
/// it — rejecting there would refuse correct programs. Deliberately conservative: this
/// closes the decided case and leaves the polymorphic slot to unification, alongside the
/// same-family gap pinned as `known_gap_generic_callback_arrow_is_not_conformance_checked`.
///
/// DECIDED IS THE DETERMINED READING (WI-20261001-89WZR): a body's RIGID counts, a
/// flexible variable does not. WI-794 gated on the CONCRETE reading, which skipped
/// `let (a: U, b) = (y, 1)` with `y: T` — two of the body's own parameters, as decided as
/// two concrete types are — and the false annotation loaded. The annotation reaches here
/// read at the body's rigids ([`written_type_at_body_rigids`], at the caller), which is
/// what makes the two sides comparable at all.
///
/// THE GATE IS WIDER THAN THAT RATIONALE, and the difference is worth knowing before
/// relying on this check. `resolved_type_is_determined` takes an immutable
/// `&KnowledgeBase` and answers STRUCTURALLY — it consults no `Substitution`, because this
/// runs in the visit phase, which has none (the same reason the comparison below needs a
/// scratch one). So a type var that the surrounding inference HAS already bound to a
/// concrete type still reads as undecided here, and its contradiction is passed over
/// exactly as the original defect did. Not just the honestly-polymorphic slot: any slot
/// whose concreteness is known only through a substitution. Closing that needs the check
/// to run where `subst` is in hand, which is the argument-position alternative this ticket
/// rejected for a different reason (it would re-derive the binder↔slot alignment).
fn binder_annotation_conflict(
    kb: &mut KnowledgeBase,
    binder: Symbol,
    context_ty: &Value,
    annotation: &Value,
    span: Option<Span>,
) -> Option<TypeError> {
    if !resolved_type_is_determined(kb, context_ty) || !resolved_type_is_determined(kb, annotation)
    {
        return None;
    }
    // A scratch substitution: with both sides decided there is nothing to look up and
    // nothing to bind, so no inference is lost by discarding it. This check is a
    // VALIDATION — the binder's type is already decided above it.
    if types_compatible(kb, &mut Substitution::new(), context_ty, annotation)
        && !binder_takes_less(kb, annotation, context_ty)
    {
        return None;
    }
    Some(TypeError::TypeMismatch {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::BinderAnnotation { binder },
        expected: context_ty.clone(),
        // The two sides are the binder's WRITTEN annotation and the type its context
        // threads in — both types, neither an expression.
        quoted: None,
        actual: annotation.clone(),
    })
}

/// [`parameter_takes_less`], of a binder's `annotation`. The unknown its closing stands for, of a
/// slot the annotation leaves out itself (`b: a.L` beside `a: WrapH[L = State]`), is any type.
fn binder_takes_less(kb: &mut KnowledgeBase, annotation: &Value, context_ty: &Value) -> bool {
    let left_out = |kb: &mut KnowledgeBase, leaf: &Value| -> Option<Value> {
        let ViewHead::Var(Var::Rigid(r)) = leaf.head(kb) else {
            return None;
        };
        matches!(kb.minted_param(r.name()), Some(crate::kb::MintedParam::UnwrittenSlot { .. }))
            .then(|| Value::Var(Var::Global(kb.fresh_var(r.name()))))
    };
    let annotation = rewrite_type_leaves(kb, annotation, &left_out).unwrap_or_else(|| annotation.clone());
    parameter_takes_less(kb, &mut Substitution::new(), &annotation, context_ty)
}

/// WI-511 (WI-348): the optional type-annotation occurrence of a pattern
/// (`let p: T`, `lambda (x: T) -> …`).
///
/// WI-819: THE reader of THE annotation channel. It used to answer only for a
/// `Pattern::Var`, because that was the only variant with a slot — so a `let`
/// over any other pattern shape had to reach a second, `Expr::Let`-only field
/// instead. Both callers (the `Expr::Let` arm and the `Expr::Lambda` arm) now
/// come here, which is what makes `let x: Int64 = 1` and
/// `let (a, b): (Int64, String) = p` the same mechanism.
pub(super) fn extract_pattern_type_ann(
    pattern: &Rc<NodeOccurrence>,
) -> Option<&Rc<NodeOccurrence>> {
    pattern.pattern_type_ann()
}

/// WI-706: the ordered top-level binder slots of a lambda parameter pattern — the places
/// its arrow records ([`make_arrow_value`]). One slot per top-level parameter POSITION, so
/// the `Vec` length is the lambda's arity: a `Var` slot carries its binder symbol; every
/// other shape — a `_`/literal (names nothing) or a destructure (`Cons(h, t)` / a nested
/// tuple, whose sub-binders have no single positional identity) — is a `None` slot, which
/// stays position-aligned and names nothing a label could be aligned by.
pub(super) fn lambda_binder_slots(param: &Rc<NodeOccurrence>) -> Vec<Option<Symbol>> {
    /// One flat binder position: `Some(binder)` for a `Var`, `None` for any other
    /// shape (a `_`/literal, or a nested tuple/constructor with no single binder).
    fn slot(p: &Rc<NodeOccurrence>) -> Option<Symbol> {
        match p.as_pattern() {
            Some(Pattern::Var { name, .. }) => Some(*name),
            _ => None,
        }
    }
    match param.as_pattern() {
        Some(Pattern::Var { name, .. }) => vec![Some(*name)],
        // A flat tuple (`lambda (a, b) -> …`, including the nullary `()`): one slot
        // per element (a non-`Var` element is a `None` slot — position-aligned but
        // unmappable).
        Some(Pattern::Tuple { positional, .. }) => positional.iter().map(slot).collect(),
        // A single non-tuple parameter that binds no single alignable name — a `_`,
        // a literal, or a top-level `Cons(h, t)` destructure — is one `None` slot.
        Some(Pattern::Wildcard | Pattern::Literal { .. } | Pattern::Constructor { .. }) | None => {
            vec![None]
        }
    }
}

/// A binder of a lambda's parameter pattern that writes its type ([`written_binder_annotations`]).
pub(super) struct WrittenBinder<'p> {
    pub(super) name: Symbol,
    /// The annotation at the body's parameters as [`bind_and_label_pattern`] reads it, its
    /// projections not yet read.
    pub(super) ty: Value,
    /// The binder's place in the parameter list.
    at: usize,
    binder: &'p Rc<NodeOccurrence>,
    annotation: &'p Rc<NodeOccurrence>,
}

/// Each binder of a lambda's parameter pattern that writes its type — the one binder, or each
/// of a list of binders — with that annotation ([`WrittenBinder`]).
pub(super) fn written_binder_annotations<'p>(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    param: &'p Rc<NodeOccurrence>,
) -> Vec<WrittenBinder<'p>> {
    let binders: Vec<&Rc<NodeOccurrence>> = match param.as_pattern() {
        Some(Pattern::Var { .. }) => vec![param],
        Some(Pattern::Tuple { positional, .. }) => positional.iter().collect(),
        _ => Vec::new(),
    };
    binders
        .into_iter()
        .enumerate()
        .filter_map(|(at, binder)| {
            let name = extract_pattern_var_name(binder)?;
            let annotation = extract_pattern_type_ann(binder)?;
            let written = pattern_annotation_value(kb, annotation)?;
            Some(WrittenBinder {
                name,
                ty: written_type_at_body_rigids(kb, env, &written),
                at,
                binder,
                annotation,
            })
        })
        .collect()
}

/// WI-20261121-204T6 — does an annotation of `written` project a sibling? Walked as the parameter
/// cycle check walks for the receivers it reads ([`collect_projection_receivers`]).
pub(super) fn projects_a_sibling(kb: &KnowledgeBase, written: &[WrittenBinder<'_>]) -> bool {
    written
        .iter()
        .any(|w| !sibling_projections(kb, &w.ty, written).is_empty())
}

/// A projection off a binder of a lambda's list ([`sibling_projections`]).
struct SiblingRead {
    /// The binder.
    head: Symbol,
    /// What is projected.
    member: Symbol,
    /// Is it read through a FIELD of the binder (`s2.provider.K`, which reads the field off the
    /// binder's type and keeps what it opens in the record of the path, [`PathOpenings`]) rather
    /// than off it as it is (`a.L`, which reads the member off its type and keeps nothing)?
    through_field: bool,
    /// Where the receiver is written.
    at: crate::span::SourceSpan,
}

/// Each projection in `ty` off a binder of `written`. A projection's receiver and a rigid
/// projection's subject are not looked into, as [`collect_projection_receivers`] does not.
fn sibling_projections(
    kb: &KnowledgeBase,
    ty: &Value,
    written: &[WrittenBinder<'_>],
) -> Vec<SiblingRead> {
    let receivers = std::cell::RefCell::new(Vec::new());
    type_any_part(kb, ty, &|te| match te {
        TypeExtractor::ExprCarried { value, member } => {
            receivers.borrow_mut().push((value.clone(), *member));
            Some(false)
        }
        TypeExtractor::RigidTypeProjection { .. } => Some(false),
        _ => None,
    });
    receivers
        .into_inner()
        .iter()
        .filter_map(|(receiver, member)| {
            let segs = receiver_path_segs(kb, receiver)?;
            written.iter().any(|w| w.name == segs[0]).then(|| SiblingRead {
                head: segs[0],
                member: *member,
                through_field: segs.len() > 1,
                at: site_of(receiver).0,
            })
        })
        .collect()
}

/// The skolems `ty` holds, by id.
fn skolems_in(kb: &KnowledgeBase, ty: &Value) -> HashSet<u32> {
    let found = std::cell::RefCell::new(HashSet::new());
    type_any_part(kb, ty, &|te| {
        if let TypeExtractor::Skolem { id, .. } = te {
            found.borrow_mut().insert(*id);
        }
        None
    });
    found.into_inner()
}

/// WI-20261121-204T6 — each binder of `written`, in the order the annotations project one another
/// (no cycle: refused before this is asked, `param_projection_cycle`): its annotation as the BODY
/// reads it, after the siblings it projects ([`read_written_annotation`]), and that reading CLOSED
/// where named ([`closed_where_named`]), ONCE: the type the binder is bound at in the body
/// ([`closed_binder_types`]); and its component of the lambda's OWN tuple. Asked where nothing
/// around the lambda says its parameter type; the lambda's own tuple takes the components
/// ([`lambda_own_tuple`]), and its binders are typed at the body's readings.
///
/// THE COMPONENT KEEPS EACH PROJECTION OFF A BINDER OF THE LIST THE LAMBDA'S OWN
/// ([`SiblingReading::Own`]), read where the lambda is applied at the arguments, as an operation's
/// parameter `b: a.L` is read where the operation is called (WI-20261121-XS9YD). The body's
/// reading there made `b` a `State` beside `a: WrapH[L = State]` — the `a` it projects lost — and
/// any `State` passed, where the operation refuses one of another `P` than the `a` given holds
/// (MEASURED).
///
/// Each annotation is read with each sibling at its closed type, in the body's record, so the
/// reading here and the binder check's in the body read the sibling at one type and share what a
/// field read opens ([`PathOpenings`]). Read with the siblings at their annotations as written, in
/// the body's record, `lambda (s2: State, k: s2.provider.K)` read `s2.provider` at `State` here and
/// at `State[P = s2.P]` in the body — "the holder `s2` was opened at `State` and is read at `State[P
/// = s2.P]`", a build with debug assertions' stop (MEASURED); read so in a record of its own, a slot
/// nested in a field's written binding (`k: h.f.T` over `f: Box[T = List[T = ?]]`) opened to one
/// rigid here and another there, and the lambda was refused against its own annotation, "two
/// different unknowns" (MEASURED).
///
/// EXCEPT a MEMBER read off a sibling itself (`b: a.L`) whose closing filled a slot nested in a
/// written binding with a fresh rigid (`a: Pair[L = State]`, `State`'s `P`): what the member names
/// is the slot left open, which the reading binder's closing names as its own (`b.P`); read off the
/// closed `a` it was that rigid, and `k: b.provider.K` beside it read nothing ("no `requires` bound
/// on 'State' whose carrier is this abstract type parameter declares a member 'K'", MEASURED). That
/// member is read off the sibling's type as written ([`read_minted_siblings_as_written`]), which
/// keeps nothing in the record, and the rest of the annotation as every other is: so one that reads
/// such a sibling through a field as well (`k: Pair2[A = a.L, B = a.f.T]`) reads the field off the
/// sibling closed, in the body's record, as the binder check does (WI-20261121-XS9YD). Read with
/// the sibling as written, in a record of its own, the field's nested slot opened to one rigid here
/// and another there, "type mismatch in <binder>.k (binder-annotation)" (MEASURED); in the body's
/// record, the holder `a` was opened at its type as written and read in the body at its closing, a
/// build with debug assertions' stop (MEASURED).
///
/// An annotation that does not read keeps the type as written here, as [`written_component_types`]
/// keeps it: the binder check reads every annotation that projects at its turn and refuses it there
/// ([`bind_and_label_pattern`]'s binder arm), which the lambda arm asserts (`refused`).
pub(super) fn read_list_in_order(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    written: &[WrittenBinder<'_>],
) -> HashMap<Symbol, ClosedBinder> {
    let mut done: HashMap<Symbol, ClosedBinder> = HashMap::new();
    // The binders whose closing minted a rigid for a nested slot.
    let mut minted: HashSet<Symbol> = HashSet::new();
    let names: Vec<Symbol> = written.iter().map(|w| w.name).collect();
    let own_binders = ArrowBinders::of(&names);
    let mut pending: Vec<&WrittenBinder<'_>> = written.iter().collect();
    while !pending.is_empty() {
        let at = pending
            .iter()
            .position(|w| {
                sibling_projections(kb, &w.ty, written)
                    .iter()
                    .all(|r| r.head == w.name || !pending.iter().any(|p| p.name == r.head))
            })
            .expect("a lambda's parameters project one another with no cycle");
        let w = pending.remove(at);
        let readings = if value_contains_projection(kb, &w.ty) {
            let mut reading = env.clone();
            for sibling in written {
                let ty = done.get(&sibling.name).map_or(&sibling.ty, |closed| &closed.ty);
                reading.bind_var_for_a_reading(sibling.name, ty.clone());
                reading.clear_receiver_alias(sibling.name);
            }
            let ctx = TypeErrorContext::BinderAnnotation { binder: w.name };
            let ann = w.annotation;
            let off_written =
                read_minted_siblings_as_written(kb, &reading, w, written, &minted, &done, &ctx);
            let read = off_written.and_then(|off_written| {
                let read = |kb: &mut KnowledgeBase, receiver: &Value, _: &Value, member| {
                    match receiver_path_segs(kb, receiver)?[..] {
                        [head] => off_written.get(&(head, member)).cloned(),
                        _ => None,
                    }
                };
                let body = SiblingReading::Body(&read);
                read_written_annotation_with(kb, &reading, &w.ty, &ctx, ann, Some(body))
            });
            let own = SiblingReading::Own(&own_binders);
            read.and_then(|read| {
                let component =
                    read_written_annotation_with(kb, env, &w.ty, &ctx, ann, Some(own))?;
                Ok((component, read))
            })
        } else {
            Ok((w.ty.clone(), w.ty.clone()))
        };
        let ((component, read), refused) = match readings {
            Ok(readings) => (readings, false),
            Err(_) => ((w.ty.clone(), w.ty.clone()), true),
        };
        let ty = closed_where_named(
            kb,
            read.clone(),
            Some(w.name),
            BinderOf::Declaration,
            w.binder.span,
            w.binder.owner,
        );
        if !skolems_in(kb, &ty).is_subset(&skolems_in(kb, &read)) {
            minted.insert(w.name);
        }
        done.insert(w.name, ClosedBinder { at: w.at, component, read, ty, refused });
    }
    done
}

/// Each member `w`'s annotation reads OFF a sibling of `minted` itself (`a.L`), read off the
/// sibling's type as written — its own reading, its annotation read as the body reads it and not
/// closed ([`ClosedBinder`]) — by the sibling and the member: [`read_list_in_order`]'s exception.
/// `reading` holds every sibling read already at its closed type; each such sibling is bound at
/// its own reading for its own member's reading alone, which keeps nothing in the body's record. A
/// member that does not read is the annotation's refusal.
///
/// The reading, not the annotation: a sibling whose annotation projects in turn (`k: Pair2[A =
/// a.L, B = a.f.T]`) gave `j: Pair2[A = k.A]` the projection `a.L` unread, "expected Pair2[A = a.L,
/// …], got Pair2[A = State[P = ?P], …]" (MEASURED with the annotation put back; 338cce4e8 read
/// such a sibling as its annotation too).
fn read_minted_siblings_as_written(
    kb: &mut KnowledgeBase,
    reading: &TypingEnv,
    w: &WrittenBinder<'_>,
    written: &[WrittenBinder<'_>],
    minted: &HashSet<Symbol>,
    done: &HashMap<Symbol, ClosedBinder>,
    ctx: &TypeErrorContext,
) -> Result<HashMap<(Symbol, Symbol), Value>, TypeError> {
    let mut off_written = HashMap::new();
    let mut as_written: Option<TypingEnv> = None;
    for r in sibling_projections(kb, &w.ty, written) {
        if r.through_field
            || !minted.contains(&r.head)
            || off_written.contains_key(&(r.head, r.member))
        {
            continue;
        }
        let sibling = done
            .get(&r.head)
            .expect("a sibling whose closing minted a rigid has been read");
        let env = as_written.get_or_insert_with(|| reading.clone());
        env.bind_var_for_a_reading(r.head, sibling.read.clone());
        let projection = build_projection_from_segs(kb, &[r.head], r.member, r.at);
        let read = read_written_annotation(kb, env, &projection, ctx, w.annotation);
        // Only this member's reading sees the sibling as written.
        env.bind_var_for_a_reading(r.head, sibling.ty.clone());
        off_written.insert((r.head, r.member), read?);
    }
    Ok(off_written)
}

/// A binder's type closed before its list is bound ([`read_list_in_order`]): its place in the list;
/// its component of the lambda's own tuple, the annotation with each projection off a binder of the
/// list left the lambda's own; its annotation as the body reads it, and that reading closed where
/// named; and whether its annotation did not read, which the binder check must refuse
/// ([`binder_refused`]).
pub(super) struct ClosedBinder {
    pub(super) at: usize,
    pub(super) component: Value,
    pub(super) read: Value,
    ty: Value,
    pub(super) refused: bool,
}

/// Is `e` a refusal of binder `name`'s annotation?
pub(super) fn binder_refused(e: &TypeError, name: Symbol) -> bool {
    matches!(
        e,
        TypeError::Other {
            context: TypeErrorContext::BinderAnnotation { binder },
            ..
        } | TypeError::TypeMismatch {
            context: TypeErrorContext::BinderAnnotation { binder },
            ..
        } if *binder == name
    )
}

/// WI-20261121-204T6 — THE TYPE EACH BINDER OF `written` IS BOUND AT, closed once: its component of
/// `binder_type`, the tuple the lambda's list of binders is typed at, closed where named
/// ([`closed_where_named`]) as [`bind_and_label_pattern`] closes it — or, where nothing around the
/// lambda gave `binder_type` and the list was read before it was bound ([`read_list_in_order`],
/// `early`), that closing, of the same component.
///
/// The lambda arm binds each in the body's environment BEFORE the list is bound, and each binder
/// takes its own where it is bound (`closed`, [`bind_and_label_pattern`]), so an annotation read
/// before a sibling's turn — a forward one, `lambda (k: s2.provider.K, s2: State)` — reads the
/// sibling at the type it has from its turn on (MEASURED: it stopped a build with debug assertions,
/// as [`read_list_in_order`] quotes).
///
/// ONCE, because closing again is no identity: a slot nested in a written binding takes a fresh
/// rigid at each closing ([`UnwrittenFill`]), so `h: Hold2[X = List]` closed twice is two types —
/// "the holder `h` was opened at `Hold2[X = List[T = ?T]]` and is read at `Hold2[X = List[T =
/// ?T]]`" (MEASURED). What the binder check compares with the annotation is still the component as
/// it is, unclosed: closed, `b: a.L` beside `a: Pair[L = State]` was refused against its own
/// annotation, "expected State[P = b.P], got State[P = ?P]" (MEASURED).
///
/// `None` where `binder_type` is no tuple of the list's width, or gives a binder closed early another
/// component than the one it was closed from, which the lambda arm refuses: a list whose binders
/// project one another is a tuple pattern (one binder projecting itself is a cycle, refused before)
/// typed at its own tuple or at an `A` that fits it, and the grammar writes no annotation on the
/// list itself.
pub(super) fn closed_binder_types(
    kb: &mut KnowledgeBase,
    written: &[WrittenBinder<'_>],
    binder_type: &Value,
    param: &Rc<NodeOccurrence>,
    early: &HashMap<Symbol, ClosedBinder>,
) -> Option<HashMap<Symbol, Value>> {
    let Some(Pattern::Tuple { positional, .. }) = param.as_pattern() else {
        return None;
    };
    let components = named_tuple_field_pairs(kb, binder_type)
        .filter(|c| c.len() == positional.len())?;
    let closed = written
        .iter()
        .map(|w| {
            let closed: Value = match early.get(&w.name) {
                // Typed at another component than the one it was closed from, the binder would be
                // bound at a type unrelated to the arrow's parameter: refused by the lambda arm.
                Some(early) if !views_structurally_equal(kb, &components[w.at].1, &early.read) => {
                    return None;
                }
                Some(early) => early.ty.clone(),
                None => closed_where_named(
                    kb,
                    components[w.at].1.clone(),
                    Some(w.name),
                    BinderOf::Declaration,
                    w.binder.span,
                    w.binder.owner,
                ),
            };
            Some((w.name, closed))
        })
        .collect::<Option<HashMap<Symbol, Value>>>()?;
    Some(closed)
}

/// `exp`, the function type a lambda is checked against, in the lambda's own names: the
/// parameters it records, by position, renamed to the lambda's binders (`own`,
/// [`lambda_binder_slots`]), so a component, the result or a row label that projects or names
/// one of them is the lambda's (kernel-language §4.4). `exp` itself where it records none, or
/// its arity is not the lambda's.
pub(super) fn in_lambda_binders(
    kb: &mut KnowledgeBase,
    exp: &Value,
    own: &[Option<Symbol>],
) -> Value {
    let Some(theirs) = arrow_own_binders(kb, exp) else {
        return exp.clone();
    };
    if theirs.len() != own.len() {
        return exp.clone();
    }
    let renamed: HashMap<Symbol, Symbol> = theirs
        .iter()
        .zip(own)
        .filter_map(|(t, o)| Some(((*t)?, (*o)?)))
        .filter(|(t, o)| t != o)
        .collect();
    if renamed.is_empty() {
        return exp.clone();
    }
    substitute_ref_syms_value(kb, exp, &renamed)
}

/// A lambda's OWN TUPLE where its pattern is a list of binders — `lambda (a, b) -> …`,
/// `lambda () -> …` — and no type around it says its `A` (kernel-language §4.4: "A lambda's tuple
/// is its pattern's"). Positional, its components what each binder writes: its annotation, the
/// type a literal or a constructor written there states, else a variable left for the body and
/// the call to pin. So `let h = lambda (s: Int64, b: Int64) -> s + b` is `(Int64, Int64) -> Int64`
/// and `h("a", 1)` is refused at the argument (WI-20261103-2N4QH). `None` for a pattern of one
/// binder, whose own type is that binder's.
///
/// The annotation is the binder's own, read as [`bind_and_label_pattern`] reads it, so the
/// component and the binder it types are one type and the comparison there agrees by
/// construction — not a fresh variable beside the annotation, which is what made a synthesized
/// context displace the user's annotations (34J8Z's first obstacle).
///
/// `given`, by place: a component read already, the list's annotations having been read in order
/// before ([`read_list_in_order`], WI-20261121-204T6) — taken as it is, not read again.
pub(super) fn lambda_own_tuple(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    param: &Rc<NodeOccurrence>,
    given: &HashMap<usize, Value>,
) -> Option<Value> {
    let Some(Pattern::Tuple { positional, .. }) = param.as_pattern() else {
        return None;
    };
    let fields: Vec<(Symbol, Value)> = written_component_types(kb, env, positional, "?param", given)
        .into_iter()
        .enumerate()
        .map(|(i, ty)| (kb.intern(&positional_label(i)), ty))
        .collect();
    Some(named_tuple_value(kb, &fields, param.span, param.owner))
}

/// WI-20260904-34J8Z — `root` with each tuple pattern of `labelled` reading by its labels
/// ([`WalkSolutions::agreed_labels`]): the pattern rebuilt with them, and every node above it
/// rebuilt through the reassemblers, which carry the typer's stamps. A node with none of
/// `labelled` below it is the same `Rc`. ITERATIVE, as the walk that typed the body is: a body is
/// a chain of nested `let`s as deep as it is long, and this runs over all of it.
///
/// `Err` where a pattern its uses labelled is not in the body the walk returned: it would be read
/// by slot, and a value permuted against its type handed a binder the component it was not typed
/// from — the wrong value the labels are for.
pub(super) fn write_shape_labels(
    root: &Rc<NodeOccurrence>,
    labelled: &[(Rc<NodeOccurrence>, Rc<[Symbol]>)],
) -> Result<Rc<NodeOccurrence>, TypeError> {
    enum Step {
        Enter(Rc<NodeOccurrence>),
        Exit(Rc<NodeOccurrence>, usize),
    }
    let children = |node: &Rc<NodeOccurrence>| {
        let mut kids: Vec<Rc<NodeOccurrence>> = Vec::new();
        if let Some(expr) = node.as_expr() {
            crate::kb::node_occurrence::for_each_child(expr, |c| kids.push(Rc::clone(c)));
        } else if let Some(pat) = node.as_pattern() {
            crate::kb::node_occurrence::for_each_subpattern(pat, |c| kids.push(Rc::clone(c)));
        }
        kids
    };
    let mut found = vec![false; labelled.len()];
    let mut work = vec![Step::Enter(Rc::clone(root))];
    let mut done: Vec<Rc<NodeOccurrence>> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(node) => {
                let kids = children(&node);
                work.push(Step::Exit(node, kids.len()));
                work.extend(kids.into_iter().rev().map(Step::Enter));
            }
            Step::Exit(node, n) => {
                let kids = done.split_off(done.len() - n);
                let moved = kids.iter().zip(children(&node)).any(|(k, c)| !Rc::ptr_eq(k, &c));
                let target = labelled.iter().position(|(p, _)| Rc::ptr_eq(p, &node));
                let rebuilt = match (target, node.as_pattern()) {
                    (Some(t), Some(Pattern::Tuple { .. })) => {
                        found[t] = true;
                        NodeOccurrence::new_pattern_annotated(
                            Pattern::Tuple {
                                positional: kids,
                                labels: labelled[t].1.to_vec(),
                            },
                            node.pattern_type_ann().map(Rc::clone),
                            node.span,
                            node.owner,
                        )
                    }
                    _ if !moved => node,
                    (_, Some(_)) => {
                        crate::kb::node_occurrence::reassemble_pattern_subpatterns(&node, &kids)
                    }
                    _ => crate::kb::simp_rewrite::reassemble(&node, &kids),
                };
                done.push(rebuilt);
            }
        }
    }
    if let Some(t) = found.iter().position(|f| !f) {
        return Err(TypeError::Other {
            site: TypeError::here(),
            span: Some(labelled[t].0.span.span),
            context: TypeErrorContext::PatternPosition {
                pattern: WrittenPattern::Tuple,
            },
            expected: "the pattern the uses of this value labelled, in the body the typer \
                       returned"
                .to_string(),
            actual: "a body that does not hold it, so it would be read by slot (a typer defect)"
                .to_string(),
        });
    }
    Ok(done.pop().expect("write_shape_labels: the root is rebuilt last"))
}

/// What each element of a tuple pattern writes of its own type: its annotation, the type a literal
/// or a constructor written there states, else a fresh variable named `fresh`, left for the body
/// and the uses to pin. The components of a lambda's own tuple ([`lambda_own_tuple`]) and of a
/// [`TupleShape`] alike.
fn written_component_types(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    positional: &[Rc<NodeOccurrence>],
    fresh: &str,
    given: &HashMap<usize, Value>,
) -> Vec<Value> {
    positional
        .iter()
        .enumerate()
        .map(|(at, sub)| {
            if let Some(component) = given.get(&at) {
                return component.clone();
            }
            // As [`bind_and_label_pattern`] reads it: at the body's parameters, each projection
            // read where it is written. One that does not read is refused there, and the raw
            // annotation stands here as it does there.
            let written = extract_pattern_type_ann(sub)
                .and_then(|ann| {
                    let w = pattern_annotation_value(kb, ann)?;
                    let w = written_type_at_body_rigids(kb, env, &w);
                    if !value_contains_projection(kb, &w) {
                        return Some(w);
                    }
                    let binder = extract_pattern_var_name(sub).unwrap_or_else(|| kb.intern("_"));
                    let ctx = TypeErrorContext::BinderAnnotation { binder };
                    Some(read_written_annotation(kb, env, &w, &ctx, ann).unwrap_or(w))
                })
                .or_else(|| pattern_own_type(kb, sub));
            written.unwrap_or_else(|| {
                let fresh = kb.intern(fresh);
                Value::Var(Var::Global(kb.fresh_var(fresh)))
            })
        })
        .collect()
}

/// Does the `A` of the function type a lambda is checked against FIT the lambda's pattern, so
/// that the lambda takes it as its parameter type (WI-517: the context beats the binder's own
/// annotation)? A lambda of one binder takes any `A` whole; one of `n` binders, a tuple of `n`
/// components. Any other `A` — a tuple of another width, a non-tuple, a variable no argument has
/// pinned yet — leaves the lambda its own tuple ([`lambda_own_tuple`]), and the slot's relation
/// then judges the two as they are: `lambda (a, b, c)` at `A = (Int64, Int64)` is refused there,
/// three components meeting two (WI-801's check, which is the application match).
pub(super) fn context_fits_lambda(kb: &KnowledgeBase, a: &Value, param: &Rc<NodeOccurrence>) -> bool {
    match param.as_pattern() {
        Some(Pattern::Tuple { positional, .. }) => {
            matches!(extract_type(kb, a), TypeExtractor::NamedTuple(f) if f.len() == positional.len())
        }
        _ => true,
    }
}

// ── Operation info lookup ──────────────────────────────────────

/// The operation's declared result type, on whichever carrier it rides: a type that holds
/// a value, or one written through an alias, is an occurrence and no term. Read as a term
/// alone it answered `None` for such an operation, and a bare reference to a NULLARY one —
/// `pi`, `minValue`, where the result type decides the zero-arg-call reading — was then
/// "expected resolved name, got unresolved" (MEASURED).
pub(super) fn lookup_operation_return_type(kb: &KnowledgeBase, functor: Symbol) -> Option<Value> {
    lookup_operation_field(kb, functor, "return_type")
}

fn lookup_operation_field(kb: &KnowledgeBase, functor: Symbol, field: &str) -> Option<Value> {
    // WI-348: carrier-agnostic — the OperationInfo head may be a value fact
    // (Node-carrying) for ops with a `denoted` effect. Read fields through the
    // shared `op_info` helpers, which view either carrier.
    //
    // WI-20260912-1QVWA — the third keyed reader of these facts, and it had the same
    // miss shape as the two in `op_info`: asked about a functor that is not an
    // operation, it walked every `OperationInfo` fact to answer `None`. It shares their
    // rid source, so it shares the index.
    for rid in crate::kb::op_info::op_info_fact_rids(kb, functor) {
        let head = kb.rule_head_value(rid);
        if crate::kb::op_info::head_name_ref(kb, head) == Some(functor) {
            return crate::kb::op_info::head_field_value(kb, head, field);
        }
    }
    None
}

// ── Type unification ───────────────────────────────────────────
