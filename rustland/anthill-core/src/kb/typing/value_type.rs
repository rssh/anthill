//! WI-578 — value-level type computation (`value_type_term`), `@[simp]` guards, and
//! `find_dictionary` / type-bound verdicts.

use super::*;

// ── WI-578 — value-level type computation (`value_type_term`) ─────────────────
//
// `value_type_term(value, env)` (`env` = `kb` + `subst`) computes a runtime value's
// type-term, SUPERSEDING `min_sort_of_value` (which returned `None` on exactly the
// constructed values that matter). It reads the value through `TermView` — ONE
// carrier-agnostic walk, so a constructor reached as `Value::Entity` or as a
// hash-consed `Value::Term` types identically. (The M3 per-instance `Value::ty`
// cache + its `typed` producer were built but never wired in, and were removed as
// dead code; the type is recomputed on demand or read from an occurrence's
// `inferred_type`.)

/// WI-578 — reconstruct a constructor's parent-sort type-param bindings from a
/// field-unified substitution. Recovers each type-param's short name and the logic
/// `Var` it indirects to, then reads that var out of `subst`. An unbound param rides
/// as a fresh `?_` type-var (WI-384 — keep the sort's full param arity, never drop).
/// Extracted from [`check_constructor_iter`] so the value-level typer reuses this from
/// ONE source; the WI-516 occurrence-lowering is load-bearing — see the inline note.
///
/// WI-954 — THE ALIAS WALK IS GONE, and with it a two-source (index-or-scan) shape.
/// This used to recover the parameter set by decoding `SortAlias` FACTS: an O(1)
/// `SortAliasIndex.by_parent` read once `build_sort_alias_index` had run, and a live
/// scan of every `SortAlias` fact in the load-time window before it had — two data
/// sources whose disagreement was WI-955's subject, joined by a shared decoding rule
/// so they could not drift again. The declaration is now published directly, so there
/// is one source, no pre-index window, and no rule to share: the parameters come from
/// the owner and their variables from the map.
///
/// AND THE INDEX HALF WAS SILENTLY WRONG ACROSS LOAD PHASES. `by_parent`'s read had no
/// fallback-on-miss — the same hazard `resolve_sort_alias` documents for `by_sym`,
/// which `load_phase_inner` resets the index at every phase START to avoid — but a
/// caller running AFTER a phase completes reads whatever that phase's type-check built.
/// MEASURED on `wi946_belongs_to_readers_test`'s stdlib-then-source KB: the index held
/// 102 entries and the source's own `Crate.T` was not among them, so
/// `reconstruct_sort_params(Crate)` answered "no parameters" and `Boxed(5)` typed as a
/// bare `Ref(Crate)` instead of `Crate[T = Int64]`. That test recorded the bare answer
/// as a measurement with an instruction to revisit it if it ever changed; it changed
/// here, and the two spellings it compares still agree.
///
/// NOT [`sort_type_params_as_pairs`], which answers the same set: it is MEMOIZED with
/// no invalidator, and this runs in the load-time value-typing window where a
/// half-loaded sort's parameter list would poison every type-check-time reader. It also
/// keys by the QUALIFIED parameter symbol, where the type built here needs the BARE one
/// (`make_parameterized_type`'s named-arg key convention, WI-708/WI-726).
pub(super) fn reconstruct_sort_params(
    kb: &mut KnowledgeBase,
    parent_sym: Symbol,
    subst: &Substitution,
) -> Vec<(Symbol, TermId)> {
    // Collected under the shared borrow, then interned: `kb.intern` needs `&mut kb`.
    let declared: Vec<(String, VarId)> = kb
        .type_param_syms_of(parent_sym)
        .iter()
        .filter_map(
            |&p| match kb.get_term(published_param_var(kb, parent_sym, p)?) {
                Term::Var(Var::Global(v)) => Some((kb.local_name_of(p).to_string(), *v)),
                _ => None,
            },
        )
        .collect();
    let params: Vec<(Symbol, VarId)> = declared
        .into_iter()
        .map(|(short, vid)| (kb.intern(&short), vid))
        .collect();
    let mut param_bindings: Vec<(Symbol, TermId)> = Vec::with_capacity(params.len());
    for (param_sym, vid) in params {
        // WI-384: an unbound param becomes a `type_var` WILDCARD (not a bare logic
        // `Var`) so the built type keeps the sort's full param arity while staying
        // compatible with whatever the use-site declares. WI-516: a `Value::Node`-carried
        // binding is lowered to a Term so the reconstructed type KEEPS it rather than
        // dropping it. A parameter is bound to a type, which has a term form; one bound to a
        // carrier with none is a malformation of what bound it, and panics naming it.
        let bound_type = match subst.resolve_as_value(vid) {
            Some(Value::Term { id: bound_type, .. }) => *bound_type,
            Some(other) => {
                let other = other.clone();
                value_to_term(kb, &other).expect("a sort's parameter is bound to a type, which has a term")
            }
            None => {
                let name = kb.intern("?_");
                kb.make_type_var(name)
            }
        };
        param_bindings.push((param_sym, bound_type));
    }
    param_bindings
}

/// WI-20260826-JSFHG — does this expected type's HEAD name a constructor (an entity),
/// rather than a sort? The one question [`check_constructor_iter`] asks of its checking
/// direction before deciding which symbol to classify the application at.
///
/// Reads the head form-agnostically ([`type_head`]) so a bare `Colour.red` and a
/// parameterized `Option.some[T = Int64]` answer alike, and asks
/// [`KnowledgeBase::strict_parent_sort`] — the STRICT one, so an eponymous entity
/// (`sort Box { entity Box(..) }`), whose classification is already its own symbol, is
/// not an entity for this purpose and takes the unchanged path.
pub(super) fn type_head_names_an_entity<V: TermView>(kb: &KnowledgeBase, ty: &V) -> bool {
    let head = match type_head(kb, ty) {
        TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => s,
        _ => return false,
    };
    kb.strict_parent_sort(head).is_some()
}

/// WI-20260826-JSFHG — does a constructor name appear ANYWHERE in this type, at the head or
/// nested inside a binding (`List[T = Colour.red]`)?
///
/// THE STRUCTURAL SIBLING of [`type_head_names_an_entity`], and the two have genuinely
/// different owners in the same way [`type_head_is_callable`] and
/// [`type_contains_callable`] do. The head question is the CLASSIFICATION's: what a
/// constructor application is classified at is decided by the head of the type asked for,
/// and nothing deeper. This one is the AGGREGATE-LITERAL hint's: `[red(v: 1)]` in a
/// `List[T = Colour.red]` slot carries its variant one level down, so a head test would
/// withhold the hint from exactly the shape it exists for.
///
/// On every carrier: a term through its subterms, any other through the one walk over a
/// type's parts ([`type_any_part`]). It answered by the head alone off the term carrier,
/// which withheld the hint from a tuple slot with a component that holds a value — `p: (a:
/// Colour.red, b: Foo[T = Int64, N = 3])` given `(a: red(v: 7), b: mk(2))` was refused,
/// "expected (a: red, …), got (a: Colour, …)" (MEASURED).
pub(super) fn type_mentions_an_entity(kb: &KnowledgeBase, v: &Value) -> bool {
    if type_head_names_an_entity(kb, v) {
        return true;
    }
    match v {
        Value::Term { id, .. } => term_mentions_an_entity(kb, *id),
        other => type_any_part(kb, other, &|te| match te {
            TypeExtractor::SortRef(s) | TypeExtractor::Parameterized { base: s, .. } => {
                kb.strict_parent_sort(*s).is_some().then_some(true)
            }
            _ => None,
        }),
    }
}

/// [`type_mentions_an_entity`] over a hash-consed type term — this node's head, else any
/// argument's. The same spine [`term_contains_callable`] walks, for the same reason.
fn term_mentions_an_entity(kb: &KnowledgeBase, tid: TermId) -> bool {
    term_any_subterm(kb, tid, &|t, _| {
        type_head_names_an_entity(kb, &TermIdView(t))
    })
}

/// WI-20260826-JSFHG — the hint one COMPONENT of a tuple literal takes from the tuple's own
/// expected type, looked up by LABEL.
///
/// The named-tuple peer of the `element_hint` a `[…]` push derives from `expected`'s `T`:
/// a tuple literal carries no constructor of its own, so its components' declared types are
/// the expected tuple's fields and nothing else names them. Positional components are
/// matched through [`crate::intern::positional_label`], the `_N` convention's owner, rather
/// than by index — the expected tuple's field list is positional-then-named, so an index
/// would silently pair a positional component with a named field once both are present.
///
/// GATED ON THE COMPONENT TYPE MENTIONING A CONSTRUCTOR, which keeps this hint's population
/// the empty one every other part of this ticket rests on: a tuple type whose components
/// are ordinary sorts pushes nothing and its components type exactly as they did.
pub(super) fn tuple_component_expected(
    kb: &KnowledgeBase,
    expected: &Option<Value>,
    label: &str,
) -> Option<Value> {
    let exp = expected.as_ref()?;
    let ty = named_tuple_fields(kb, exp)
        .into_iter()
        .find(|(s, _)| kb.local_name_of(*s) == label)
        .map(|(_, t)| t)?;
    type_mentions_an_entity(kb, &ty).then_some(ty)
}

/// WI-20260826-JSFHG — is this argument a TUPLE literal, whose components the checking
/// direction reaches one level DOWN rather than at the head?
///
/// Its surface form is an `Expr::Constructor{TupleLiteral}` (the WI-462 shape), which
/// [`arg_is_constructor_application`] also answers `true` for — so this MUST be asked first,
/// or the tuple is judged by its own head (a `named_tuple`, never an entity) and takes no
/// hint at all.
///
/// LIST AND SET LITERALS HAVE THEIR OWN PREDICATE BESIDE THIS ONE
/// ([`seq_literal_kind`], consumed by [`seq_slot_arg_hint`]), and the split is worth
/// keeping rather than merging: they are
/// not tuples, and JSFHG had to EXCLUDE them for a reason that has since been repaired.
/// A first cut of that ticket included them here and `takeReds([blue(v: 1)])` against a
/// `List[T = Colour.red]` slot LOADED CLEAN, because a hinted literal took `element_hint`
/// as its element type unconditionally and never consulted what the elements typed as —
/// so the hint did not check the literal, it OVERWROTE it. WI-20260826-7JDWY closed that
/// hole ([`seq_literal_element_type`]) and the arm is restored.
///
/// The tuple path never had the hole — measured on the same shape,
/// `takePair((a: blue(v: 1), b: 2))` was refused `expected (a: red, …), got (a: blue, …)`
/// throughout.
pub(super) fn arg_is_tuple_literal(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    matches!(
        &arg.kind,
        NodeKind::Expr {
            expr: Expr::Constructor { name, .. },
            ..
        } if kb.qualified_name_of(*name) == dt::qualified(dt::TUPLE_LITERAL)
    ) || matches!(
        &arg.kind,
        NodeKind::Expr {
            expr: Expr::TupleLit { .. },
            ..
        }
    )
}

/// WI-20260826-7JDWY — is this argument a LIST or SET literal, whose ELEMENTS the checking
/// direction reaches one level down?
///
/// BOTH CARRIERS, for the reason [`seq_literal_element_type`] records: a source `[…]` in an
/// argument arrives as an `Expr::Constructor{ListLiteral}` (the un-lowered form — the
/// loader only lowers to a `cons`/`nil` spine in a rule / fact data slot whose declaration
/// names a `List`), while the `Expr::ListLit` shape comes from the term→occurrence build.
/// A predicate that knew only one of them would push the hint on one spelling of the same
/// program.
///
/// IT IS ASKED AFTER [`arg_is_constructor_application`], not before, and that is safe
/// rather than intended: `variant_slot_arg_hint` runs first in every chain and its
/// constructor arm answers `true` for the `ListLiteral` form — but it then asks
/// [`type_head_names_an_entity`] of a `List[T = …]` head, which names a sort, so it
/// declines and control reaches here. An earlier version of this note claimed the opposite
/// ordering; `/code-review` read the chains and found it false. It matters because
/// reordering `seq_slot_arg_hint` ABOVE `variant_slot_arg_hint` is what a reader would do
/// on the strength of the old claim — harmless today, and not a thing to rely on.
pub(super) fn seq_literal_kind(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> Option<SeqLiteral> {
    match &arg.kind {
        // A `cons` / `nil` spine is the list literal it is lowered from (§4.6).
        NodeKind::Expr {
            expr: Expr::Constructor { name, .. } | Expr::Apply { functor: name, .. },
            ..
        } if is_list_spine_constructor(kb, *name) => Some(SeqLiteral::List),
        NodeKind::Expr {
            expr: Expr::Constructor { name, .. },
            ..
        } => SeqLiteral::of_constructor(kb, *name),
        NodeKind::Expr {
            expr: Expr::ListLit(_),
            ..
        } => Some(SeqLiteral::List),
        NodeKind::Expr {
            expr: Expr::SetLit(_),
            ..
        } => Some(SeqLiteral::Set),
        _ => None,
    }
}

/// WI-20260826-JSFHG / WI-20260828-5NSZY — the hint a slot declared `List[T = X]` /
/// `Set[T = X]` pushes down to a LITERAL argument, so the literal's elements are typed
/// against `X` (`seq_element_expected` in [`visit_type`]) and then CHECKED against it
/// ([`seq_literal_element_type`]).
///
/// **SPLIT OUT OF [`variant_slot_arg_hint`]**, which is about §8.2's classification and had
/// been carrying this because the variant case was the first that needed it. The two ask
/// different questions of different types — that one whether the SLOT mentions an entity,
/// this one what the ELEMENT is — and a reader looking for "why does my list literal get an
/// expected type" was reading a function named for variants.
///
/// **THE GATE IS ON THE DECLARED ELEMENT, and admits three shapes**, each with its own item
/// and its own rows:
///
///  - it is GROUND (WI-20261013-M32C2): no type parameter and no variable left in the
///    element type the slot has at this call — as the signature writes it
///    (`total(xs: List[T = Sp])`), or with what the call itself fixes, its bracket and its
///    receiver (`cnt[A = Sp](xs: List[T = A])`) — so the slot declares the literal's
///    element type, as a declared return and an annotated `let` do. Joined first instead, as
///    every such slot was, `total([car(n: 1), van(n: 2)])` over two providers of `Sp` was
///    refused before the slot was read: `Car ⊔ Van` has no join, while each is admissible
///    at `Sp`. An element type still holding a parameter the call instantiates — the
///    callee's `[A]`, a data sort's `T` (`List.append(xs, ys: List[T = T])`) — declares
///    nothing: the literal joins, and the call instantiates the parameter from that join
///    beside its other arguments (§8.1).
///
///    ASKED OF `param_type`, which also carries what the call's other arguments pinned
///    ([`one_arg_hint`]'s `inst`), and not of the slot as the signature writes it. MEASURED
///    both ways: the written reading refuses `cnt[A = Sp]([car(n: 1), van(n: 2)])`, whose
///    bracket fixes `A`, and on every shape that pins a parameter from a sibling instead —
///    a `List[T = Car]` beside the literal, with and without a callback, the literal's
///    element a variable, a call, an `if`, or two elements with no join — the two readings
///    give one verdict: the literal is typed before the sibling pins anything, or the
///    sibling's instantiation already joins the literal's own type.
///
///  - it MENTIONS AN ENTITY (WI-20260826-JSFHG, restored by WI-20260826-7JDWY once the
///    elements were checked rather than overwritten): `takeReds([red(v: 1)])` against
///    `List[T = Colour.red]` drives, and `takeReds([blue(v: 1)])` is refused naming `blue`.
///  - it is CALLABLE BY HEAD (WI-20260828-5NSZY): `head_apply([inc], 41)` against
///    `List[T = Function[A = Int64, B = Int64]]` was REFUSED where its desugared twin
///    `head_apply(cons(inc, nil()), 41)` returned 42 — one program, two verdicts by
///    spelling. A bare operation name needs an arrow to lift against, and this is the only
///    thing that carries one into a literal. [`type_head_is_callable`] is
///    [`arrow_slot_arg_hint`]'s own predicate, borrowed so "is this slot callable" has one
///    answer wherever it is asked.
///
/// 5NSZY WITHHELD THE CALLABLE SHAPE deliberately, and said why: a hinted literal took its
/// element type from the hint without reading the elements, so pushing one would have traded
/// a correct refusal for a silent accept. WI-20260826-7JDWY removed that, which is what makes
/// this admissible now rather than a re-litigation of a settled decision.
///
/// THE ELEMENT IS READ THROUGH [`declared_element_type`], so the slot's collection must
/// match the literal's own surface: a `[…]` in a `Set[T = X]` slot is a shape disagreement
/// and gets nothing, which is the rule the check itself follows.
pub(super) fn seq_slot_arg_hint(
    kb: &KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    param_type: Option<&Value>,
    owner: SlotOwner,
) -> Option<Value> {
    let pt = param_type?;
    let kind = seq_literal_kind(kb, arg)?;
    let element = declared_element_type(kb, kind, Some(pt))?;
    (holds_no_parameter_the_call_instantiates(kb, &element, owner)
        || element_is_read_by_the_checking_direction(kb, &element))
    .then(|| pt.clone())
}

/// Whose parameters a slot's element type may hold ([`seq_slot_arg_hint`]).
#[derive(Clone, Copy)]
pub(super) enum SlotOwner {
    /// A call: of a named operation, whose own type parameters and its sort's the call
    /// instantiates, or of a function value — a name with no operation record — whose slot
    /// holds the value's own unknowns, every variable there counting as one.
    Call(Symbol),
    /// A construction, which instantiates its sort's parameters.
    Construction(Symbol),
}

/// WI-20261013-M32C2 — does `element` hold NO type parameter the call instantiates?
///
/// A parameter the call instantiates is a WRITTEN one: the callee's own `[A]`, a parameter of
/// its sort (`List.append`'s `T`, a constructor's `V`). A slot holding one declares nothing —
/// the literal joins, and the call instantiates the parameter from that join (§8.1). A
/// parameter the slot leaves UNWRITTEN — `Sp` bare, or `Sp[T = ?]`, an anonymous variable —
/// is no such parameter: nothing names it, so nothing ties one element's instance to
/// another's, and the slot declares `Sp`, each element checked against it alone. So
/// `List[T = Sp]` and `List[T = Sp[T = ?]]` declare alike, and `total[X](xs: List[T = Sp[T =
/// X]])` does not: its `X` is one for the whole list.
///
/// A variable that is a rigid (the caller's own parameter, carried in by an instantiation) or
/// a de Bruijn index counts as written; so does every variable at a function value's slot,
/// whose unknowns its call binds.
fn holds_no_parameter_the_call_instantiates(
    kb: &KnowledgeBase,
    element: &Value,
    owner: SlotOwner,
) -> bool {
    if type_is_ground(kb, element) {
        return true;
    }
    let mut written: Vec<VarId> = Vec::new();
    let sort = match owner {
        SlotOwner::Call(functor) => {
            let Some(op) = crate::kb::op_info::lookup_operation_info(kb, functor) else {
                return false;
            };
            written.extend(op.type_params.iter().filter_map(|(_, v)| match v {
                Var::Global(v) => Some(*v),
                _ => None,
            }));
            impl_parent_sort_of_op(kb, functor)
        }
        SlotOwner::Construction(ctor) => kb.sort_of_constructor(ctor),
    };
    if let Some(sort) = sort {
        written.extend(
            sort_type_params_as_pairs(kb, sort)
                .iter()
                .filter_map(|(_, t)| match kb.get_term(*t) {
                    Term::Var(Var::Global(v)) => Some(*v),
                    _ => None,
                }),
        );
    }
    !view_mentions_a_written_parameter(kb, element, &written)
}

/// The walk under [`holds_no_parameter_the_call_instantiates`]: a sort-parameter reference, a
/// variable in `written`, a rigid, a de Bruijn index, or a carrier with no structure to read.
fn view_mentions_a_written_parameter<V: TermView>(
    kb: &KnowledgeBase,
    ty: &V,
    written: &[VarId],
) -> bool {
    match ty.head(kb) {
        ViewHead::Var(Var::Global(v)) => written.contains(&v),
        ViewHead::Var(_) | ViewHead::Opaque => true,
        ViewHead::Const(_) | ViewHead::Bottom => false,
        ViewHead::Ident(sym) => is_sort_param_symbol(kb, sym),
        ViewHead::Functor {
            functor, pos_arity, ..
        } => {
            is_sort_param_symbol(kb, functor)
                || view_any_child(kb, ty, pos_arity, |c| {
                    view_mentions_a_written_parameter(kb, c, written)
                })
        }
    }
}

/// The two shapes of [`seq_slot_arg_hint`]'s gate that are §8.2's checking direction rather
/// than a declaration: an element type that MENTIONS AN ENTITY, whose variant the elements
/// are classified at, and one CALLABLE BY HEAD, whose arrow a bare operation name is lifted
/// against. A constructor's field reads them at the instance the position expects, as its
/// variant peer does ([`seq_field_expected_from_ctor`]).
pub(super) fn element_is_read_by_the_checking_direction(
    kb: &KnowledgeBase,
    element: &Value,
) -> bool {
    type_mentions_an_entity(kb, element) || type_head_is_callable(kb, element)
}

/// WI-578 — the shared build-finish tail of constructor typing. Given the field-
/// unified `subst` (its bindings pinned the parent sort's type-params), produce the
/// constructor's result type-term: the bare `Ref(Sort)` when no param survives (an
/// empty `subst`, a free-standing entity with no parent sort, or a non-`Fn` parent),
/// else `Sort[params]` via [`reconstruct_sort_params`] +
/// [`KnowledgeBase::make_parameterized_type`]. [`check_constructor_iter`] (wrapping the
/// result in a `TypeResult`) and [`constructor_value_type`] BOTH call this so the
/// occurrence-typer and the value-typer build the SAME type from ONE source — a
/// second, drifting notion of type is exactly what the typed-value substrate must
/// avoid (`docs/design/constrained-term-substrate.md`).
///
/// WI-20260826-JSFHG — `classify_sym` is the symbol the result type is HEADED at, and it
/// is the caller's decision rather than this function's: the value-typer, which has no
/// checking direction to read, always passes the parent (`parent_sort.unwrap_or(ctor)`),
/// while [`check_constructor_iter`] passes the CONSTRUCTOR when its `expected` names one
/// (§8.2). `parent_sort` stays a separate argument because the PARAMS are always the
/// parent's — a constructor declares none of its own — so `Option.some[T = Int64]` is
/// this function building `some` over `Option`'s reconstructed `T`.
///
/// THE TWO TYPERS STILL BUILD FROM ONE SOURCE. They differ only where the occurrence
/// typer has a hint the value typer structurally cannot have, which is the pre-existing
/// shape of the WI-384 expected-seed below — not a second notion of what a constructor's
/// type IS.
pub(super) fn finish_constructor_type(
    kb: &mut KnowledgeBase,
    classify_sym: Symbol,
    parent_sort: Option<Symbol>,
    subst: &Substitution,
) -> Value {
    let classify_type = kb.make_sort_ref(classify_sym);
    if subst.bindings.is_empty() {
        return Value::term(classify_type);
    }
    // A symbol with no registered sort at all has nothing to walk; its own symbol
    // is the type, so the simple `classify_type` sort_ref stands (which for this arm IS
    // the constructor's own symbol — WI-20260826-JSFHG renamed the variable that used to
    // be spelled `parent_type` here). WI-946: this arm
    // used to catch the free-standing / eponymous entity too, on the reasoning
    // that it has "no type params to discover" — false for an eponymous
    // PARAMETRIC sort (`sort Box { sort T = ?; entity Box(v: T) }`), whose params
    // are declared on the very symbol the entity shares. Both callers now pass
    // the TOTAL belongs-to, so that shape walks its own params here.
    let Some(parent_sym) = parent_sort else {
        return Value::term(classify_type);
    };
    let param_bindings = reconstruct_sort_params(kb, parent_sym, subst);
    if param_bindings.is_empty() {
        Value::term(classify_type)
    } else {
        Value::term(kb.make_parameterized_type(classify_type, &param_bindings))
    }
}

/// WI-578 — a fresh `?_` type-variable wildcard: the TOTAL fallback for an
/// under-determined type (an unbound var with no recorded bound, an opaque carrier).
/// Sound — a `type_var` reads as compatible-with-anything in the unify/subtype
/// dispatch, so an imprecise type never wrong-FIRES a guard (the M6 flounder posture).
pub(super) fn fresh_type_var(kb: &mut KnowledgeBase) -> Value {
    let name = kb.intern("?_");
    Value::term(kb.make_type_var(name))
}

/// A guarded `=` law instantiated at the expression it is used for (WI-20261117-V0RPW). The
/// law is a lemma over its type variable — `euclid_div: add[A](mul(?b: A, …), …) = ?a :-
/// EuclideanDomain[T = A], neq(?b, zero)` holds for every `A` that provides `EuclideanDomain`,
/// with `zero` that `A`'s — and using it for an expression instantiates `A` at the type of
/// what its bounded variable stands for there, as the typer typed it. The goal a proof asks
/// carries those types (`effects::clause_goal`, 077 S3.5e): `2n`'s place is at `BigInt`, `y`'s
/// at the type the call gave `y`. `match_subst` is the head's match, keyed by the clause's De
/// Bruijn slots; the result binds each such type variable the match leaves free. A bounded
/// variable whose match carries no type instantiates nothing, and the law is then not usable
/// there: its bound and its requirement stay open. Nothing is read off the value (S3.5e).
pub(crate) fn law_type_instantiation(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    match_subst: &Substitution,
) -> Substitution {
    let mut out = match_subst.clone();
    for (column, bound) in kb.rule_type_bounds(rid).to_vec() {
        let ViewHead::Var(Var::DeBruijn(t)) = bound.head(kb) else {
            continue;
        };
        let type_slot = Var::DeBruijn(t).as_vid();
        if out.resolve_as_value(type_slot).is_some() {
            continue;
        }
        let Some(matched) = out.resolve_as_value(Var::DeBruijn(column).as_vid()).cloned() else {
            continue;
        };
        // 077 S3.5e — the type the typer gave it, carried with the goal (`clause_goal`). A place
        // with none instantiates nothing: read off its value, the name `y` of `risky(x, y)` was
        // an `Expr`, and the law was dropped there with no word.
        let Some(ty) = (match &matched {
            Value::Node(occ) => occ.inferred_type(),
            _ => None,
        }) else {
            continue;
        };
        if !matches!(ty.head(kb), ViewHead::Var(_)) {
            out.bind_value(kb, type_slot, ty);
        }
    }
    // Each requirement the law declares, passed at the type it was instantiated at — the
    // typer's instance of it there, as a typed citation passes a clause's requirements: the
    // law's own `EuclideanDomain[T = A]`, read through by its `zero`. Where nothing provides
    // it, the lemma does not hold at that type, and the match is dropped. Only an instance
    // that binds its carrier alone (`Additive[T = A]`): one that writes more (`Conv[A = X, B =
    // Int64]`) is not built from the carrier, and is passed nothing — its read then holds the
    // lemma back, as before.
    for requirement in kb.rule_provider_requirements(rid).to_vec() {
        let dict_slot = Var::DeBruijn(requirement.dictionary).as_vid();
        if out.resolve_as_value(dict_slot).is_some() {
            continue;
        }
        if Value::term(requirement.instance).named_keys(kb).len() > 1 {
            continue;
        }
        let Some(ty) = out.resolve_as_value(Var::DeBruijn(requirement.carrier).as_vid()).cloned() else {
            continue;
        };
        let (Some(spec), Some(carrier)) = (
            sort_functor_of_view(kb, &Value::term(requirement.instance)),
            sort_functor_of_view(kb, &ty),
        ) else {
            continue;
        };
        match instance_dictionary_at(kb, spec, carrier, &ty, &ty) {
            Ok(dict) => out.bind_value(kb, dict_slot, dict),
            Err(_) => out.contradiction = true,
        }
    }
    // 077 S3.5e — and each typed column's `SortDomain` read (`domain_param_read`) at the type its
    // variable was instantiated at, the dictionary a citation passes there: a goal of the law's
    // guard passes it on (`nz(?b)` over `nz[A](?b: A)`), and the column's fill reads it. Before
    // S3.5e the fill read the type off the value where nothing was passed. A variable left open
    // is passed nothing, and the fill there faults (`lower_apply_domain`).
    if let Some(fd) = find_dictionary_symbol(kb) {
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        for read in clause_requirement_reads(kb, fd, &body) {
            let Some(p) = domain_param_read_slot(kb, &read) else {
                continue;
            };
            let Some(Expr::Var(Var::DeBruijn(d))) = requirement_read_out(kb, fd, &read).and_then(|o| o.as_expr()) else {
                continue;
            };
            let d_slot = Var::DeBruijn(*d).as_vid();
            if out.resolve_as_value(d_slot).is_some() {
                continue;
            }
            let Some(ty) = out.resolve_as_value(Var::DeBruijn(p).as_vid()).cloned() else {
                continue;
            };
            if !type_is_fixed(kb, &ty) {
                continue;
            }
            let want = domain_param_read_member(kb, &read);
            let Some(dict) = crate::kb::node_occurrence::value_to_term(kb, &ty)
                .ok()
                .and_then(|ty| concrete_domain_or_type(kb, ty, want))
            else {
                continue;
            };
            out.bind_value(kb, d_slot, Value::term(dict));
        }
    }
    out
}

/// WI-578 — the prelude sort a literal constant inhabits, as a `Ref(S)` type-term.
pub(super) fn literal_sort(kb: &mut KnowledgeBase, lit: &Literal) -> Value {
    let name = match lit {
        Literal::Int(_) => "Int64",
        Literal::BigInt(_) => "BigInt",
        Literal::Float(_) => "Float",
        Literal::Bool(_) => "Bool",
        Literal::String(_) => "String",
    };
    Value::term(kb.make_sort_ref_by_name(name))
}

/// WI-611 — the result type of a SELF-RETURNING spec op applied over a CONCRETE
/// receiver carrier. A container spec op whose declared return IS its enclosing
/// (self) sort — `insert(s: Set, x: T) -> Set`, `put(m: Map, …) -> Map`,
/// `union(a: Set, b: Set) -> Set` — produces a carrier of the SAME concrete sort
/// as its self-receiver argument: `insert(intBag, x)` is an `IntBag`, not the
/// abstract `Set`. [`constructor_value_type`] would otherwise read the operation
/// head as a bare `Ref(insert)` (an op has no entity fields), so a nested `@[simp]`
/// guard on the enclosing law — `member(?x, insert(?s, ?x)) <=> true`, whose
/// carrier argument is this `insert(…)` subterm — sees a non-provider head and
/// SUSPENDS (`sort_provides(Set, Set)` is not reflexive; the WI-596 nested gap).
/// Refining the subterm to the receiver's concrete carrier lets
/// `sort_provides(IntBag, Set)` hold and the nested law fire, WITHOUT changing the
/// `insert` functor (so the law's inner pattern still matches — the catch-22 the
/// override route could not escape). cf WI-350 (carrier-aware dispatch), WI-461
/// (bare self-receiver identity body).
///
/// `None` (keep the structural default) unless ALL hold: `op_sym` is a body-less
/// spec op (the dispatch notion the guard uses — [`lookup_spec_op_dispatch`]); its
/// declared return's sort head IS the spec sort itself (self-returning —
/// `member -> Bool` is NOT, so an outer `member` subterm keeps typing as `Bool`);
/// it has a self-receiver parameter ([`self_receiver_param_index`]); and that
/// argument's already-computed type is a CONCRETE provider of the spec (distinct
/// from the abstract spec sort, which keeps the declared self return — there is no
/// sharper carrier to name). The refined type is the receiver argument's OWN type:
/// the result carrier IS the receiver carrier.
///
/// The receiver ARGUMENT is the one bound to the receiver parameter ([`bound_arg`]), not
/// the child at that parameter's index: in `insert(?x, s: ?s)` over `(s, x)` the receiver
/// is the labelled child, and the positional one fills `x`. Read by index, that term took
/// the element's type for its carrier and kept the abstract return, so a law written over
/// the labelled spelling never fired.
fn self_return_spec_op_result_type(
    kb: &KnowledgeBase,
    op_sym: Symbol,
    pos_child_types: &[Value],
    named_child_types: &[(Symbol, Value)],
) -> Option<Value> {
    let spec_sort = lookup_spec_op_dispatch(kb, op_sym)?;
    let rec = crate::kb::op_info::lookup_operation_info(kb, op_sym)?;
    // Self-returning: the declared return's sort head is the enclosing spec sort.
    let ret_head = sort_functor_of_view(kb, &rec.return_type)?;
    if kb.canonical_sort_sym(ret_head) != kb.canonical_sort_sym(spec_sort) {
        return None;
    }
    // The self-receiver argument carries the result's carrier.
    let idx = self_receiver_param_index(kb, &rec.params, spec_sort)?;
    let pos_params =
        positional_param_indices(kb, &rec.params, pos_child_types.len(), named_child_types);
    let recv_ty = bound_arg(kb, &rec.params, &pos_params, idx, named_child_types)?
        .of(pos_child_types, named_child_types);
    let carrier = carrier_sort_of_value(kb, recv_ty)?;
    // Refine only for a CONCRETE provider — an abstract receiver (`carrier` is the
    // spec sort itself) keeps the declared self return, and a non-provider is never
    // refined to a sort it does not satisfy (never fabricate a providing head).
    if kb.canonical_sort_sym(carrier) == kb.canonical_sort_sym(spec_sort)
        || !sort_provides(kb, carrier, spec_sort)
    {
        return None;
    }
    Some(recv_ty.clone())
}

/// WI-578 — the result type-term of a constructor application, given its children's
/// already-computed types. The value-level analog of [`check_constructor_iter`]'s
/// build core MINUS the error-producing field VALIDATION (`value_type_term` is
/// TOTAL): look up
/// the constructor's parent sort + declared field types, unify each child type
/// against its field's declared type into a fresh substitution (pinning the sort's
/// type-params), then [`reconstruct_sort_params`] + build `Sort[params]` (or the bare
/// `Ref(Sort)`). An unregistered constructor / free-standing entity yields its own
/// bare sort ref. Never `None`.
pub(super) fn constructor_value_type(
    kb: &mut KnowledgeBase,
    ctor_sym: Symbol,
    pos_child_types: &[Value],
    named_child_types: &[(Symbol, Value)],
) -> Value {
    // WI-578 — mirror check_constructor_iter's seq/tuple-literal special-casing (the
    // typer-side check_tuple_literal_constructor / check_seq_literal_constructor): an
    // un-desugared `(...)` / `[...]` / `{...}` is loaded as a TupleLiteral / ListLiteral
    // / SetLiteral entity whose DECLARED type has no element field, so the field-driven
    // path below mistypes it as `Ref(TupleLiteral)` / `Ref(ListLiteral)` instead of
    // `Unit` / a named tuple / `List[T]` / `Set[T]`. Route to the aggregate / sequence
    // type so the value-typer and the occurrence-typer agree (no drift — the whole
    // point of the typed-value substrate).
    if kb.qualified_name_of(ctor_sym) == dt::qualified(dt::TUPLE_LITERAL) {
        return tuple_value_type(kb, pos_child_types.to_vec(), named_child_types.to_vec());
    }
    if kb.qualified_name_of(ctor_sym) == dt::qualified(dt::LIST_LITERAL) {
        return seq_literal_value_type(kb, SeqLiteral::List, pos_child_types);
    }
    if kb.qualified_name_of(ctor_sym) == dt::qualified(dt::SET_LITERAL) {
        return seq_literal_value_type(kb, SeqLiteral::Set, pos_child_types);
    }

    // WI-946: the TOTAL belongs-to — the value-typer twin of the same collapse
    // `check_constructor` makes, so the two keep producing one type from one
    // source (the WI-578 no-drift tie `finish_constructor_type` exists for).
    let parent_sort = kb.sort_of_constructor(ctor_sym);
    let parent_type = kb.make_sort_ref(parent_sort.unwrap_or(ctor_sym));
    let field_types = match kb.entity_field_types(ctor_sym) {
        Some(ft) => ft.to_vec(),
        // Not a registered constructor. WI-611: it may be a self-returning spec op
        // (`insert`/`put`/`union`), which types as its concrete receiver carrier so
        // a nested `@[simp]` law's carrier argument reads a provider and can fire.
        // Gated here (the non-constructor branch) so the common constructor path
        // never pays the operation-info scan. Otherwise the value's type is its own
        // bare sort.
        None => {
            if let Some(refined) =
                self_return_spec_op_result_type(kb, ctor_sym, pos_child_types, named_child_types)
            {
                return refined;
            }
            return Value::term(parent_type);
        }
    };
    let mut subst = Substitution::new();
    // Field-unify (named by field name, then positional by index) — pins the parent
    // sort's type-params from the children (the check_constructor_iter WI-384 order).
    for (field_sym, declared_type) in &field_types {
        if let Some((_, child_ty)) = named_child_types.iter().find(|(s, _)| s == field_sym) {
            unify_types(kb, &mut subst, child_ty, declared_type);
        }
    }
    for (i, child_ty) in pos_child_types.iter().enumerate() {
        if let Some((_, declared_type)) = field_types.get(i) {
            unify_types(kb, &mut subst, child_ty, declared_type);
        }
    }
    // What the sort's own `requires` clauses say of a parameter no field is typed by, as
    // [`check_constructor_iter`] reads them — a value has no enclosing scope, so its
    // carrier is a sort and its provision answers.
    if let Some(sort) = parent_sort {
        bind_sort_params_from_sort_requires_at_construction(kb, &mut subst, None, sort);
    }
    finish_constructor_type(kb, parent_sort.unwrap_or(ctor_sym), parent_sort, &subst)
}

/// WI-578 — the type-term of an anonymous aggregate (a tuple / `Unit`) from its
/// children's types: a `named_tuple` with positional components under the `_1.._n`
/// convention (WI-442) plus any named components — `Unit` for none. The
/// synthetic span is unused unless a child type is a `Value::Node` (denoted-poisoned),
/// which a runtime tuple's ground component types are not.
pub(super) fn tuple_value_type(
    kb: &mut KnowledgeBase,
    pos_types: Vec<Value>,
    named_types: Vec<(Symbol, Value)>,
) -> Value {
    let mut fields: Vec<(Symbol, Value)> = Vec::with_capacity(pos_types.len() + named_types.len());
    for (i, cty) in pos_types.into_iter().enumerate() {
        let name = kb.intern(&positional_label(i));
        fields.push((name, cty));
    }
    for (k, cty) in named_types {
        fields.push((k, cty));
    }
    let span = crate::span::SourceSpan::new(crate::span::SourceId::from_raw(0), 0, 0);
    named_tuple_value(kb, &fields, span, None)
}

/// WI-578 — the value-level analog of [`check_seq_literal_constructor`]: type an
/// un-desugared `[...]` / `{...}` (a `ListLiteral` / `SetLiteral` entity, which has no
/// element field) as `base[T = elem]`. The value path has no checking-direction
/// `expected`, so it reads the elements only. [`parameterized_value`] carries a
/// `Value::Node` element type (a denoted-poisoned element) losslessly.
///
/// WI-20260829-WBXGX — THE ELEMENTS ARE JOINED, not read off the first one. This is the
/// no-declaration arm of [`seq_literal_element_type`] on the value carrier, and it had
/// been left behind: a runtime `ListLiteral(1, "a")` answered `List[T = Int64]`, a
/// `String` inside a type that says `Int64` — the very defect the ticket closed on the
/// other three carriers, in the one place a value can be inspected at runtime. Found by
/// `/code-review`, which read the "one owner" claim beside this function and checked it.
///
/// A CLASH FLOUNDERS TO `?_` RATHER THAN ERRORING, and that is the difference from the
/// occurrence path rather than an oversight: a runtime value EXISTS, so there is no
/// program to refuse — the honest answer to "what type is this heterogeneous list" is that
/// it is under-determined. That is the M6 / WI-067 convention the typer already follows
/// for a cyclic or over-deep value ([`TYPE_DEPTH_CAP`]): under-determined suspends, never
/// crashes. An empty literal floundered here already, for the same reason.
pub(super) fn seq_literal_value_type(
    kb: &mut KnowledgeBase,
    kind: SeqLiteral,
    pos_child_types: &[Value],
) -> Value {
    let mut joined: Option<Value> = None;
    for cty in pos_child_types {
        joined = match joined {
            None => Some(cty.clone()),
            Some(acc) => combine_element_types(kb, &acc, cty),
        };
        if joined.is_none() {
            break;
        }
    }
    let t_val = joined.unwrap_or_else(|| fresh_type_var(kb));
    // WI-20260826-7JDWY: through [`seq_literal_type`], the one owner of "which symbol is a
    // literal typed at" — this site open-coded the same three calls behind the same
    // `base_name: &str` the [`SeqLiteral`] enum was introduced to remove, so it was the
    // fourth carrier the "one owner" claim had omitted (found by `/code-review`). A
    // synthetic span, as before: a runtime value has no source position.
    let span = crate::span::SourceSpan::new(crate::span::SourceId::from_raw(0), 0, 0);
    seq_literal_type(kb, kind, t_val, span, None)
}

/// WI-578 — the type-term of a value-level logic variable. Navigates its σ-binding
/// (M6 "binding is navigation"): a bound var derefs to its value and types THAT; an
/// unbound var reads its declared bound from the constraint store (Step-1), else a
/// fresh `?_`. The deref is a CYCLE-GUARDED loop — the SLD bind path is not
/// occurs-checked, so σ can carry a cyclic var spine; on a revisit we flounder (`?_`)
/// rather than loop (M6 / WI-067: an under-determined type suspends, never crashes).
/// WI-578 — depth bound for the [`value_type_term`] structural recursion.
/// A runtime value can be DEEP (a long `cons` list) or CYCLIC (`?x := cons(1, ?x)` —
/// the SLD bind path is not occurs-checked), either of which would otherwise recurse
/// unboundedly on the Rust stack. At the cap we flounder to a `?_` type-var (M6 /
/// WI-067: under-determined suspends, never crashes) — SOUND, and for the dominant
/// deep case (a homogeneous list) LOSSLESS, because each `cons`'s own head re-pins the
/// element type at every level, so the bound only ever truncates the *innermost*
/// subterm's type. (An unbounded-precision iterative walk, like the typer's worklist,
/// is the follow-up; the cap is the crash-safety floor.)
const TYPE_DEPTH_CAP: usize = 512;

/// How [`value_type_term_d`] reads a value headed by a sort, not by a constructor
/// ([`KnowledgeBase::is_type_value_head`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SortHeaded {
    /// As a construction of that sort: a value the runtime made, where such a head is also a pair
    /// the runtime builds (`Instance(dictionary, value)`), which is no type.
    Construction,
    /// As a type written as data, a value of `Type` (proposal 055 §2,
    /// [`is_type_written_as_data`]): a clause's arguments as its source writes them.
    WrittenType,
}

fn var_type_term(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    vid: VarId,
    depth: usize,
    sort_headed: SortHeaded,
) -> Value {
    let mut cur = vid;
    let mut seen: std::collections::HashSet<VarId> = std::collections::HashSet::new();
    // The resolved chain in visit order — `seen` cycle-guards; `chain` gives the
    // WI-595 refinement below a DETERMINISTIC constraint order (a `HashSet`
    // iteration order would make a multi-constraint refine vary run-to-run).
    let mut chain: Vec<VarId> = Vec::new();
    loop {
        if !seen.insert(cur) {
            return fresh_type_var(kb);
        }
        chain.push(cur);
        let bound = match subst.resolve_as_value(cur) {
            Some(b) => b.clone(),
            None => {
                // Unbound: its declared bound from the constraint store. A `Type`
                // constraint payload may be a reified GUARD (`subsort(typeof(?x), T)`)
                // or any carrier, not a clean sort/type — so return only the first that
                // is a real type-term (has a sort head), else `?_`. This both honors the
                // "least DECLARED sort" contract (like the superseded `store_sort_bound`)
                // AND keeps `value_type_term`'s output a `Term`/`Node` type-term (a raw
                // guard / non-type carrier would trip `named_tuple_value`'s `expect_term`).
                let constraints = subst.type_constraints_of(cur);
                for c in constraints {
                    if sort_functor_of_view(kb, &c).is_some() {
                        return c;
                    }
                }
                return fresh_type_var(kb);
            }
        };
        // CARRIER-AGNOSTIC var detection (WI-578 fix): a var→var binding is carried as
        // `Value::Term { Term::Var }` (the dominant resolver carrier), `Value::Node`, or
        // `Value::Var` — read it through `index_var` so the cycle-guarded LOOP follows
        // the whole spine. Matching only `Value::Var` would defeat the guard (the spine
        // would re-enter via the structural recursion with a FRESH `seen`).
        if let Some(Var::Global(next)) = bound.index_var(kb) {
            cur = next;
            continue;
        }
        // The bound value's OWN type is authoritative (M3: binding reads the
        // value's carrier). WI-595: SHARPEN an under-determined value type with the
        // carrier var's declared store bound — `?x: List[Int64]` bound to `nil`
        // reads `List[?]` from the value, and meeting the `List[Int64]` bound
        // recovers the element type. The refine is PINNED to the value's own sort
        // head: a meet is applied ONLY when it keeps `value_ty`'s head (sharpening
        // type-params), NEVER when it would CHANGE the head. A subsort bound
        // (`List` → `NonEmptyList`) must not move the head — `meet_types` returns the
        // subsort there, and firing on that head would run a law valid only for the
        // subsort against a value the head says it is not (the binding's conformance
        // is the bind-time check's job, not the type read's). A headless value stays
        // headless (suspend is sound — never fabricate a head from an unverified
        // bound). The head check also drops an incomparable bound (it meets to
        // `nothing`, a different head). Chain in visit order for determinism.
        // (never NAF-decide; WI-067).
        let mut value_ty = value_type_term_d(kb, subst, &bound, depth, sort_headed);
        let value_head = sort_functor_of_view(kb, &value_ty);
        if value_head.is_some() {
            for &v in &chain {
                for c in subst.type_constraints_of(v) {
                    if sort_functor_of_view(kb, &c).is_none() {
                        continue;
                    }
                    let refined = meet_types(kb, value_ty.clone(), c);
                    // WI-769: head equality CANONICALLY — the parameterized
                    // meet constructs on the canonical base Symbol, so a raw
                    // `==` against a twin-copy value head (WI-617) would read
                    // the SAME sort as a changed head and silently skip the
                    // sharpen. A genuinely different sort still refuses.
                    let same_head = match (sort_functor_of_view(kb, &refined), value_head) {
                        (Some(r), Some(v)) => same_sort_canonical(kb, r, v),
                        _ => false,
                    };
                    if same_head {
                        value_ty = refined;
                    }
                }
            }
        }
        return value_ty;
    }
}

/// WI-578 — the positional children's type-terms. Each child is materialized to an
/// owned `Value` ([`ViewItem::to_value`]) so the short `&kb` read-borrow drops before
/// the `&mut kb` recursion — the carrier-agnostic walk pattern.
pub(super) fn child_types_pos(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    v: &Value,
    pos_arity: usize,
    depth: usize,
    sort_headed: SortHeaded,
) -> Vec<Value> {
    let mut out = Vec::with_capacity(pos_arity);
    for i in 0..pos_arity {
        // Materialize first (drops the `&kb` read-borrow) so the recursion can take
        // `&mut kb`. `pos_arity` (from `head`) and `pos_arg(i)` are two reads of the
        // same value that MUST agree; a `None` at `i < pos_arity` is a carrier
        // inconsistency — a panic in every build (WI-20261221-0H36M). A `?_` placeholder kept
        // the result index-aligned with `field_types` (a silent drop-and-shift would bind
        // every later child to the WRONG declared field) but typed the value weaker.
        let child: Option<Value> = v.pos_arg(kb, i).map(|item| item.to_value());
        match child {
            Some(c) => out.push(value_type_term_d(kb, subst, &c, depth, sort_headed)),
            None => {
                panic!("value_type_term: pos_arity {pos_arity} but pos_arg({i}) is None"
                );
            }
        }
    }
    out
}

/// WI-578 — the named children's `(key, type-term)`s; see [`child_types_pos`]. A
/// missing key (vs `named_keys`) is index-safe here (matched by symbol downstream),
/// but still kept as a loud `?_` placeholder rather than silently dropped.
fn child_types_named(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    v: &Value,
    depth: usize,
    sort_headed: SortHeaded,
) -> Vec<(Symbol, Value)> {
    let keys = v.named_keys(kb);
    let mut out = Vec::with_capacity(keys.len());
    for k in keys {
        let child: Option<Value> = v.named_arg(kb, k).map(|item| item.to_value());
        match child {
            Some(c) => out.push((k, value_type_term_d(kb, subst, &c, depth, sort_headed))),
            None => {
                panic!("value_type_term: named_keys lists a key with no named_arg"
                );
            }
        }
    }
    out
}

/// WI-578 — the type-term of a runtime [`Value`], computed at the boundary. TOTAL and
/// CARRIER-AGNOSTIC: it reads the value through [`TermView`] (`head`/`pos_arg`), so a
/// constructor reached as a `Value::Entity` or as a hash-consed `Value::Term` types
/// identically (the one read path — WI-342/348). An under-determined part rides as a
/// `?_` type-var, never `None` — the totality that SUPERSEDES `min_sort_of_value`.
/// Returns the type as a `Value` type-term (the shape an occurrence's
/// `inferred_type` holds: `Ref(S)` / `Fn{S, named}` / denoted).
pub fn value_type_term(kb: &mut KnowledgeBase, subst: &Substitution, v: &Value) -> Value {
    value_type_term_d(kb, subst, v, 0, SortHeaded::Construction)
}

/// [`value_type_term`] of a value as a clause's source writes it, where a type written as data is
/// a value of `Type` (proposal 055 §2), as the typer reads it in a clause: `gbox(v: Box[V =
/// Int64])` over `entity gbox(v: T)` is at `T = Type`. A fact's key reads its arguments so (077
/// S3.4): read as a construction, `Box[V = Int64]` was typed as its own sort, `Box`, and the fact
/// was filed where its goal, at `Type`, never met it. Not the runtime's reading: a value it made
/// with a sort at its head is a pair (`Instance(dictionary, value)`), no type.
pub(super) fn written_value_type_term(kb: &mut KnowledgeBase, subst: &Substitution, v: &Value) -> Value {
    value_type_term_d(kb, subst, v, 0, SortHeaded::WrittenType)
}

fn value_type_term_d(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    v: &Value,
    depth: usize,
    sort_headed: SortHeaded,
) -> Value {
    // A typed source occurrence carries its type in `inferred_type`; honor it before
    // a structural recompute.
    if let Value::Node(occ) = v {
        if let Some(t) = occ.inferred_type() {
            return t;
        }
    }
    // 077 S3b step 6a — a closure, spliced or not, is at its lambda's type.
    if let Value::Closure(h) = v.carried() {
        return closure_value_type(kb, h);
    }
    // Bound the structural recursion (deep / cyclic values) — see TYPE_DEPTH_CAP.
    if depth >= TYPE_DEPTH_CAP {
        return fresh_type_var(kb);
    }
    match v.head(kb) {
        ViewHead::Const(lit) => literal_sort(kb, &lit),
        ViewHead::Var(Var::Global(vid)) => var_type_term(kb, subst, vid, depth, sort_headed),
        // A De Bruijn / Rigid var has no runtime σ-binding to read here.
        ViewHead::Var(_) => fresh_type_var(kb),
        // A bare 0-ary constructor (`nil`) reaches the `Functor` arm below at arity
        // 0 since WI-20260902-CZJ2N, where `constructor_value_type(kb, c, &[], &[])`
        // is exactly what its own arm computed.
        ViewHead::Functor { functor, .. }
            if sort_headed == SortHeaded::WrittenType && kb.is_type_value_head(functor) =>
        {
            type_type_value(kb)
        }
        ViewHead::Functor {
            functor,
            pos_arity,
            named_arity,
        } => {
            // 077 S3b step 6a — an operation's reference is at its signature, which its
            // structure does not show.
            if pos_arity == 0 {
                if let Some(t) = reference_value_type(kb, v, functor, named_arity) {
                    return t;
                }
            }
            let pos_types = child_types_pos(kb, subst, v, pos_arity, depth + 1, sort_headed);
            let named_types = child_types_named(kb, subst, v, depth + 1, sort_headed);
            constructor_value_type(kb, functor, &pos_types, &named_types)
        }
        // Bare identifier / bottom / opaque handle — no structural type to read.
        ViewHead::Ident(_) | ViewHead::Bottom | ViewHead::Opaque => fresh_type_var(kb),
    }
}

// ── 077 S3b step 6a: the type of a function value ──────────────────────────────────────────
//
// Nothing in a function value's structure shows its type: an operation's reference is a name,
// a closure an arena handle. Read structurally, `inc` was a sort named `inc` and a closure an
// unknown, so a type test refused the first at every function type and waited on the second.
// These read each at the type the typer gives it, so the test decides both (kernel-language
// §5.3; record in docs/design/077-s3b-check-member.md, "S3b.6a"). A function value whose type
// they cannot read is at a fresh variable, on which a type test waits: it is never refused
// or passed on a guess.

/// A closure is at the type the typer stamped on its lambda ([`Closure::lambda_type`]), its
/// effects included: `lambda (x: Int64) -> boom(x)` reads as `(Int64) -> Int64 @ Error`.
///
/// It waits (a fresh variable) where that type is not the closure's own:
/// - the stamp names a variable or a type parameter. A lambda written in a generic operation is
///   stamped at the operation's parameter — `constF[A]`'s `lambda (u: Int64) -> a` at `(Int64)
///   -> A` — and what `A` was at the call is on no part of the closure: a frame keeps no type
///   arguments (WI-20260919-N31XX). Read at `A`, `constF(5)` is refused at `(Int64) -> Int64`;
///   read with `A` unknown, `constF("s")` passes there.
/// - its result is converted where it is used (proposal 073 §2): it answers at the abstract type
///   it was used at, which its lambda's stamp is not.
/// - no typer ran over its lambda (a load with `run_typer: false`).
///
/// [`Closure::lambda_type`]: crate::eval::closure::Closure::lambda_type
fn closure_value_type(kb: &mut KnowledgeBase, h: &crate::eval::closure::ClosureHandle) -> Value {
    let stamp = h.with(|c| match c.result_conversion {
        Some(_) => None,
        None => c.lambda_type.clone(),
    });
    match stamp {
        Some(t) if type_is_fixed(kb, &t) => t,
        _ => fresh_type_var(kb),
    }
}

/// An operation's reference — the evaluator's `OpRef`, the term it crosses into a clause as, or
/// a bare name of an operation with parameters that the evaluator can run — is at the arrow the
/// typer gives the reference ([`operation_reference_type`]), or waits. `None` for a value headed
/// by `functor` that is no reference: a constructor, the name of an operation with no body (the
/// typer makes no reference of one), or the bare name of an operation with no parameters, which
/// at a value is the operation's call (WI-6Q43W).
fn reference_value_type(
    kb: &mut KnowledgeBase,
    v: &Value,
    functor: Symbol,
    named_arity: usize,
) -> Option<Value> {
    let op = match crate::kb::term_view::opref_operation(kb, v, functor) {
        Some(op) => op,
        None if named_arity == 0
            && kb.has_kind(functor, crate::intern::SymbolKind::Operation)
            && !super::eta::operation_is_nullary(kb, functor)
            && op_has_runnable_body(kb, functor) =>
        {
            functor
        }
        None => return None,
    };
    Some(operation_reference_type(kb, op).unwrap_or_else(|| fresh_type_var(kb)))
}

/// The type of operation `op`'s reference: the arrow the typer types the reference at
/// ([`eta::operation_as_function_value`]), its effects included — `inc(x: Int64) -> Int64`
/// reads as `(Int64) -> Int64`, `boom(x: Int64) -> Int64 effects {Error}` as `(Int64) -> Int64
/// @ Error`. Whatever evidence a reference carries (a dispatch dictionary, the operation's own
/// requirements) is fixed at the instance this arrow already is.
///
/// `None` where that arrow names a variable or a type parameter, and the reference waits. A
/// generic operation's is a ∀ (`idf[T](x: T) -> T`'s `∀T. (T) -> T`), and a type test compares
/// types and instantiates no ∀: read at fresh variables, `(?T) -> ?T`, it is refused at `(Int64)
/// -> Int64`, which `idf` is. A member of a sort with parameters is at them; an unwritten result
/// variable is a skolem (WI-1063).
fn operation_reference_type(kb: &mut KnowledgeBase, op: Symbol) -> Option<Value> {
    // The reference is read off no source: the occurrence only carries a span for what the
    // typer would report, and nothing is reported here.
    let occ = crate::kb::node_occurrence::NodeOccurrence::new_expr(
        crate::kb::node_occurrence::Expr::Ref(op),
        crate::span::SourceSpan::new(crate::span::SourceId::from_raw(0), 0, 0),
        None,
    );
    let ty = super::eta::operation_as_function_value(kb, op, &occ)?;
    type_is_fixed(kb, &ty).then_some(ty)
}

/// WI-283 — the type-directed firing guard for `@[simp]` rewriting.
///
/// A `@[simp]` rule's guard is its explicit `:- …` *plus* the `requires` of
/// its enclosing sort (proposal 043 §4.1). When the rule is scoped to a sort **that
/// may be provided** — its redex functor is dispatched ([`lookup_spec_op_dispatch`]),
/// e.g. `Numeric.add` — that law holds only for carriers that *satisfy* the
/// sort. So the rule fires only where the **carrier** arguments' least
/// sorts (read via [`sort_functor_of_view`] over each occurrence's
/// `inferred_type`) provide the spec; otherwise firing would rewrite
/// where the requirement is unmet (unsound — it would erase an ill-typed
/// call, or apply a law that doesn't hold for that carrier).
///
/// The carrier arguments are the parameters declared with the spec sort's
/// own type-parameter — `add(a: T, b: T)` → both `a` and `b`;
/// `scale(v: T, k: Int)` → just `v`; `bar(k: Int, x: T)` → just `x`. Using
/// a positional shortcut (`pos_args[0]`) instead would test the wrong
/// argument whenever the carrier is not the leading parameter — wrongly
/// firing where a *non-carrier* arg's type happens to provide the spec.
///
/// Returns `true` (fire) when the redex functor is **not** a spec op — a
/// concrete top-level identity (`transpose(transpose(?m)) = ?m`); the
/// functor symbol already pins the sort, so structural match is sound —
/// **or** it is a spec op with ≥1 carrier argument and every carrier's
/// least sort provides the spec. Returns `false` (don't fire) when the
/// signature is unavailable, a carrier argument is missing, its type is
/// unresolved (a free type var — satisfaction undecidable), or it does not
/// provide the spec.
///
/// MUST STAY SIDE-EFFECT-FREE and rid-independent (a pure function of `kb` +
/// `redex`). WI-655 relies on this: `simp_rewrite::try_fire` now ELIDES this
/// guard entirely for a node whose functor matches no `@[simp]` rule (it can't
/// fire), and memoizes one passing verdict across the sibling rules under a
/// matched functor. A diagnostic push / telemetry / cache-mutation added here
/// would make firing observably depend on whether a functor happened to match —
/// a silent divergence, since both paths still return the same `bool`.
pub fn simp_fire_guard_holds(kb: &KnowledgeBase, redex: &NodeOccurrence) -> bool {
    let (functor, pos_args) = match redex.as_expr() {
        Some(Expr::Apply {
            functor, pos_args, ..
        }) => (*functor, pos_args),
        Some(Expr::Constructor { name, pos_args, .. }) => (*name, pos_args),
        _ => return true,
    };
    // A non-spec-op functor is a concrete monomorphic identity whose functor
    // already pins the sort, so a structural match is sound → fire (guard-free).
    let Some(spec_sort) = lookup_spec_op_dispatch(kb, functor) else {
        return true;
    };
    // An operation that names neither its sort nor one of the sort's parameters leaves a
    // call no ARGUMENT for another carrier to stand at. What can still direct it to one is
    // a requirement or a selection, and both name a witness through a type parameter of a
    // sort something provides: `operation g[A](x: A) requires Sp[T = A] = Sp.name()` is
    // answered by `A`'s provider. Without a parameter, or without a provider, the
    // operation is the sort's own as the one above is, and the equation its definition.
    // The two cheap legs first: a provided sort with parameters — nearly every functor
    // that reaches here — leaves before the operation's record is read.
    if (!sort_is_parametric(kb, spec_sort) || !spec_has_any_providers(kb, spec_sort))
        && signature_names_no_carrier(kb, functor, spec_sort)
    {
        return true;
    }
    // WI-578: each carrier argument's sort head is read from the typer-pushed
    // `inferred_type` (was `min_sort`, removed) on its occurrence. A carrier
    // supplied by name (no positional slot) reads as `None` → don't fire — the
    // `@[simp]` matcher does not match a positional rule LHS against a named-arg
    // redex either, so such a redex never reaches a fire regardless.
    // The `@[simp]` firing decision is two-valued (fire / don't) — a
    // non-`Fire` outcome (`DontFire` or an under-determined `Suspend`) is "don't
    // fire this rewrite"; WI-300's guard consumes the third state directly.
    matches!(
        simp_guard_holds_core(kb, functor, spec_sort, |i| {
            pos_args
                .get(i)
                .and_then(|a| a.inferred_type())
                .and_then(|t| sort_functor_of_view(kb, &t))
        }),
        FindDictOutcome::Fire
    )
}

/// The goals of a `@[simp]` equation's guard, typed where the equation fires: each variable of
/// the left-hand side `lhs` has the type of the parameter the match placed it at, read at the
/// bindings the redex's arguments give the callee's sort. A comparison in the guard is then the
/// one at that type, through its instance: `neq(?k, ?k2)` in `Map`'s law compares at the map's
/// `K`, as the map does. `fresh` is the frame `lhs` was opened in; each goal is typed on a copy
/// opened in a frame of its own, and handed back in `fresh`'s. `None` where a goal does not type
/// there, which a guard that typed where it was written can do only at the types of this redex.
pub(crate) fn guard_goals_typed_at(
    kb: &mut KnowledgeBase,
    body: &[Rc<NodeOccurrence>],
    lhs: TermId,
    fresh: &[VarId],
    redex: &NodeOccurrence,
) -> Option<Vec<Rc<NodeOccurrence>>> {
    let mut sigma = Substitution::new();
    let mut declared: Vec<(VarId, Value)> = Vec::new();
    lhs_declared_types(kb, lhs, redex, &mut sigma, &mut declared);
    let mine: Vec<VarId> = (0..fresh.len())
        .map(|i| {
            let name = kb.intern(&format!("?guard_{i}"));
            kb.fresh_var(name)
        })
        .collect();
    let mut env = TypingEnv::empty();
    env.mark_rule_body_dispatch();
    for (v, ty) in declared {
        if let Some(i) = fresh.iter().position(|f| *f == v) {
            let at = resolve_type_deep_value(kb, &sigma, &ty);
            env.bind_var(mine[i].name(), at);
        }
    }
    let mut back = Substitution::new();
    for (m, f) in mine.iter().zip(fresh) {
        back.bind_value(kb, *m, Value::Var(Var::Global(*f)));
    }
    // As a rule body's goals are typed at load ([`type_rule_bodies`]), and with no rewriting:
    // a guard is proved as goals.
    let mut errors: Vec<TypeError> = Vec::new();
    let typed: Vec<Rc<NodeOccurrence>> = body
        .iter()
        .map(|atom| {
            let opened = crate::kb::node_occurrence::open_debruijn_node(kb, atom, &mine);
            let typed =
                dispatch_calls_in_occ(kb, &env, &(false, Vec::new()), &opened, None, &mut errors);
            crate::kb::node_occurrence::substitute_occurrence(kb, &typed, &back)
        })
        .collect();
    errors.is_empty().then_some(typed)
}

/// The declared parameter type of each variable of the pattern `pattern` matched at `redex`,
/// pushed onto `out`, with `sigma` binding the callee sorts' parameters where an argument has a
/// type: `put(?m, ?k2, ?v)` at `Map.put(m0, k, 7)` with `m0: Map[K = (a: Int64), …]` binds
/// `K`, which `?k2`'s declared `K` then reads.
fn lhs_declared_types(
    kb: &mut KnowledgeBase,
    pattern: TermId,
    redex: &NodeOccurrence,
    sigma: &mut Substitution,
    out: &mut Vec<(VarId, Value)>,
) {
    let (functor, children) = match kb.get_term(pattern) {
        Term::Fn { functor, pos_args, .. } => (*functor, pos_args.clone()),
        _ => return,
    };
    let args: Vec<Rc<NodeOccurrence>> = match redex.as_expr() {
        Some(Expr::Apply { pos_args, .. }) | Some(Expr::Constructor { pos_args, .. }) => pos_args.clone(),
        _ => return,
    };
    let Some(info) = crate::kb::op_info::lookup_operation_info(kb, functor) else {
        return;
    };
    let params: Vec<Value> = info
        .params
        .iter()
        .map(|(_, ty)| expand_sort_application(kb, ty).unwrap_or_else(|| ty.clone()))
        .collect();
    for (i, child) in children.iter().enumerate() {
        let (Some(param), Some(arg)) = (params.get(i), args.get(i)) else {
            continue;
        };
        // Each argument with a type says the callee sort's parameters, as the call's own typing
        // reads them: `nth(?xs, ?i)` at `nth(arr(n: 2), 5)` binds `C` to `Arr`, which `?xs`
        // then reads.
        if let Some(ty) = arg.inferred_type() {
            unify_types(kb, sigma, param, &ty);
        }
        match kb.get_term(*child) {
            Term::Var(Var::Global(v)) => out.push((*v, param.clone())),
            Term::Fn { .. } => lhs_declared_types(kb, *child, arg, sigma, out),
            _ => {}
        }
    }
}

/// WI-20261003-4DYR6 — does `functor`'s signature leave a call no ARGUMENT, result or
/// effect for a carrier other than `sort` to stand at: no parameter and no result typed
/// at `sort`, and none of `sort`'s type parameters named in a parameter, the result or the
/// effect row?
///
/// `sort Util { sort T = ?; operation f(x: Int64) -> Int64 }` gives `f` no such place.
/// With nothing providing `Util`, `Util.f(41)` is `Util`'s own operation; it was read as
/// waiting for a carrier that no call could bring, and `rule f(?x) <=> ?x + 1 @[simp]`
/// never fired — the program loaded clean and died `OperationBodyMissing`, where the same
/// sort without its unused parameter ran.
///
/// NOT BY ITSELF "the sort's own": a requirement or a selection directs such a call to a
/// provider through a type parameter, so each reader adds what closes that — no parameter
/// ([`clause_defined_own_operation`]), or no parameter or no provider
/// ([`simp_fire_guard_holds`]). The sort is read at its HEAD, as every reader of a carrier
/// position reads it: a sort nested in another type (`xs: List[T = Sp]`) is no position a
/// call is dispatched on.
pub(super) fn signature_names_no_carrier(
    kb: &KnowledgeBase,
    functor: Symbol,
    sort: Symbol,
) -> bool {
    signature_carrier(kb, functor, sort) == Some(SignatureCarrier::NamesNone)
}

/// Where `functor`'s signature lets a call's carrier of `sort` stand — read off one
/// operation record for both shapes [`unselectable_spec_operation_call`] asks about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SignatureCarrier {
    /// No parameter, result or effect stands at `sort` or names one of its type parameters
    /// ([`signature_names_no_carrier`]).
    NamesNone,
    /// The result is `sort` itself — `-> Self`, or the bare sort
    /// (`LogicalStream.guard(cond: Bool) -> LogicalStream[T = Unit, E = E]`) — and no
    /// parameter or effect stands at `sort` or names one of its type parameters. `Self` in a
    /// sort is that sort, so the result is no provider of it: `g() -> Box = Mon.unit(7)` is a
    /// type error beside `operation unit(x: Int64) -> Self` (kernel-language.md §5.4). The
    /// type expected of the result still binds the sort's parameters, and a provision at
    /// that binding answers (`IntBag provides Bag[T = Int64]` answers `Bag.empty()` expected
    /// at `Bag[T = Int64]`), so for a sort with parameters only the dispatch can say whether
    /// one does.
    ResultOnly,
    /// Anything else: some parameter, the result or an effect names a carrier.
    Named,
}

/// `functor`'s [`SignatureCarrier`] for `sort`; `None` for a symbol with no operation record.
pub(super) fn signature_carrier(
    kb: &KnowledgeBase,
    functor: Symbol,
    sort: Symbol,
) -> Option<SignatureCarrier> {
    let rec = crate::kb::op_info::lookup_operation_info(kb, functor)?;
    let names_a_carrier = carrier_position_of(kb, sort);
    if rec.params.iter().any(|(_, ty)| names_a_carrier(ty))
        || rec.effects.iter().any(&names_a_carrier)
    {
        return Some(SignatureCarrier::Named);
    }
    if !names_a_carrier(&rec.return_type) {
        return Some(SignatureCarrier::NamesNone);
    }
    let result_is_the_sort = carrier_sort_of_value(kb, &rec.return_type)
        .is_some_and(|s| same_sort_canonical(kb, s, sort));
    Some(if result_is_the_sort {
        SignatureCarrier::ResultOnly
    } else {
        SignatureCarrier::Named
    })
}

/// Whether a written type is a position a call's carrier of `sort` can stand at: `sort` at
/// its head, or one of `sort`'s type parameters anywhere in it.
fn carrier_position_of(kb: &KnowledgeBase, sort: Symbol) -> impl Fn(&Value) -> bool + '_ {
    let params = sort_type_params_as_pairs(kb, sort);
    let syms: SmallVec<[Symbol; 4]> = params.iter().map(|(s, _)| *s).collect();
    let vars: SmallVec<[VarId; 4]> = params
        .iter()
        .filter_map(|(_, t)| match kb.get_term(*t) {
            Term::Var(Var::Global(v)) => Some(*v),
            _ => None,
        })
        .collect();
    move |ty: &Value| {
        carrier_sort_of_value(kb, ty).is_some_and(|s| same_sort_canonical(kb, s, sort))
            || type_mentions_spec_param(kb, ty, &syms, &vars)
    }
}

/// WI-596 — is `spec_sort` a *self-representing* container over `params` (some
/// parameter is typed with the spec sort itself, e.g. `member(x: T, s: Set)`)?
/// Such a sort names its carrier by the SORT, not by a type-parameter, so the
/// carrier arguments are the sort-typed ones and its type-parameters are content.
/// Shared by [`simp_guard_holds_core`] and [`op_has_spec_carrier_param`] so they
/// classify carriers identically.
pub(super) fn spec_self_represented_by(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    spec_sort: Symbol,
) -> bool {
    params.iter().any(|(_n, pty)| {
        carrier_sort_of_value(kb, pty).is_some_and(|s| same_sort_canonical(kb, s, spec_sort))
    })
}

/// WI-596 — the spec PARAMETER at which parameter type `param_type` CARRIES spec `spec_sort`
/// (so that its argument's runtime type decides the instance), or `None` when it carries
/// nothing. For a carrier-parameter typeclass (`PartialEq.eq(a: T, b: T)`) the carriers are
/// the type-param-typed parameters, each standing at its type parameter; for a
/// self-representing container (`Set.member(x: T, s: Set)`) they are the sort-typed
/// parameters, standing at the sort itself (and the content `x: T` carries no obligation).
/// The per-parameter half of [`simp_guard_decision`]'s carrier decision, factored out so the
/// WI-300 witness selector applies the SAME rule — and returns the parameter it read, so no
/// caller reads the parameter's type a second time to learn where the carrier stands.
pub(super) fn spec_carrier_param_of(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    type_params: &[String],
    self_representing: bool,
    param_type: &Value,
) -> Option<Symbol> {
    let s = carrier_sort_of_value(kb, param_type)?;
    let carries = if self_representing {
        same_sort_canonical(kb, s, spec_sort)
    } else {
        type_params.iter().any(|tp| tp.as_str() == kb.local_name_of(s))
    };
    carries.then_some(s)
}

/// Does parameter type `param_type` carry `spec_sort` at all? [`spec_carrier_param_of`] as a
/// yes/no.
pub(super) fn param_is_spec_carrier(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    type_params: &[String],
    self_representing: bool,
    param_type: &Value,
) -> bool {
    spec_carrier_param_of(kb, spec_sort, type_params, self_representing, param_type).is_some()
}

/// WI-300 — does `functor` (a spec op of `spec_sort`) have at least one carrier
/// parameter, i.e. can a call to it ground the spec's instance from its arguments?
/// A nullary or all-content op (`Monoid.unit() -> T`, `Numeric.fromInt(n: Int)`)
/// has none: its arguments never determine the carrier, so it cannot serve as a
/// WI-300 requirement witness (the witness scan must skip it, else the guard
/// permanently `DontFire`s — [`simp_guard_decision`] refuses a call with no carrier
/// argument). Uses the SAME carrier rule as the guard.
pub(super) fn op_has_spec_carrier_param(
    kb: &KnowledgeBase,
    functor: Symbol,
    spec_sort: Symbol,
) -> bool {
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, functor) else {
        return false;
    };
    let type_params = kb.type_params_of_sort(spec_sort);
    let self_representing = spec_self_represented_by(kb, &rec.params, spec_sort);
    rec.params
        .iter()
        .any(|(_n, pty)| param_is_spec_carrier(kb, spec_sort, &type_params, self_representing, pty))
}

/// WI-283 / WI-292 — the shared spec-op firing decision for `@[simp]` rewriting,
/// parameterized over how each positional argument's carrier sort head is read.
/// Both the typer ([`simp_fire_guard_holds`]) and the resolver
/// ([`simp_requires_guard_holds`]) share this core for the *which-argument-
/// carries-the-spec* decision, so they cannot disagree on that. They DO feed it
/// different sort readers — the typer the per-occurrence `inferred_type`, the
/// resolver a structural [`value_type_term`] under an empty subst — so for a
/// given carrier they can still differ on *whether* it provides the spec (e.g. a
/// constraint-typed unbound var the typer resolves but the resolver reads as
/// headless). Each individual firing stays sound (it fires only when its own
/// reader says the carrier provides); the divergence is a completeness gap, not
/// unsoundness.
///
/// `spec_sort` is `functor`'s already-resolved dispatch sort
/// ([`lookup_spec_op_dispatch`]); each caller resolves it once and applies its
/// OWN non-spec-op default (the typer fires a non-spec-op monomorphic identity,
/// the resolver leaves its requires-guarded rule skipped), so this core handles
/// only the spec-op case and never re-dispatches. The carrier arguments depend on the
/// sort's shape (WI-596): for a carrier-parameter typeclass they are the parameters
/// declared with the spec sort's own type-parameter (`add(a: T, b: T)` → both
/// `a` and `b`; `scale(v: T, k: Int)` → just `v`); for a self-representing
/// container (some parameter is typed with the sort itself) they are the
/// sort-typed parameters (`member(x: T, s: Set)` → just `s`), and the content
/// type-parameter arguments (`x: T`) carry no obligation. See [`simp_guard_decision`]
/// for the verdict.
pub(super) fn simp_guard_holds_core(
    kb: &KnowledgeBase,
    functor: Symbol,
    spec_sort: Symbol,
    arg_carrier_sort: impl Fn(usize) -> Option<Symbol>,
) -> FindDictOutcome {
    simp_guard_decision(kb, functor, spec_sort, arg_carrier_sort).0
}

/// What decided a [`FindDictOutcome::DontFire`], for a load refusal to name — the two
/// questions [`simp_guard_decision`] asks refuse for different reasons, and a sentence about
/// one carrier is false about a combination.
pub(super) enum GuardRefusal {
    /// A carrier at the spec's CARRIER parameter that provides no instance.
    Carrier(Symbol),
    /// Carriers, `(spec parameter, carrier sort)` in parameter order, that no provision
    /// binds together.
    NoProvision(SmallVec<[(Symbol, Symbol); 4]>),
}

/// [`simp_guard_holds_core`]'s verdict, with what decided a refusal.
///
/// `Fire` when the carriers the spec's arguments stand at have an instance, `DontFire` when
/// the KNOWN ones cannot have one (a signature-less op, or one with no carrier argument —
/// `Monoid.unit() -> T` — never fires), `Suspend` otherwise while a carrier is unknown
/// (`arg_carrier_sort` answers `None`: a missing positional slot, an unresolved type, a
/// headless type — under-determined, never NAF-decided; WI-067). Every carrier is read ONCE,
/// in parameter order, before anything is decided: a carrier not read yet can neither rescue
/// a known one that fails nor create a provision, so a refusal on the known ones is the same
/// whatever order the arguments come in. (It was not — the loop returned at the first carrier
/// it read, so `(unknown, non-providing)` waited where `(non-providing, unknown)` refused.)
///
/// TWO QUESTIONS, by where the carriers stand (WI-20260925-PRVA2 (c)).
///
///   * Every carrier at the spec's CARRIER parameter ([`spec_carrier_param`]) — every carrier
///     of a one-parameter spec, and of a self-representing one — asks each carrier to provide
///     the spec, through both channels ([`carrier_provides_spec`]: its own out-edges, walked
///     transitively, and a witness provision filed for it, WI-1043). The provision a carrier
///     there needs is filed under it or for it, so that IS the provision question.
///   * A carrier at ANOTHER parameter asks the provision: `Conv[A, B]`'s `conv(a: A, b: B)`
///     under `sort Meters provides Conv[A = Meters, B = String]` — `String` provides no `Conv`
///     and never will; it is the provision's second binding, not a provider. Asked per
///     carrier, a woven `Conv.conv(?x, ?u, ?r)` DontFired on `String` once `?x = m(v: 3)`, `?u
///     = "km"`, and the clause answered nothing where value dispatch answers `7`; so did a
///     `require[Conv[A = Meters, B = String]]` over `Conv.tag("km", ?r)`, whose one carrier
///     stands at `B`. So these ask whether SOME provision binds every such parameter at its
///     carrier ([`provision_admits_carriers`]).
pub(super) fn simp_guard_decision(
    kb: &KnowledgeBase,
    functor: Symbol,
    spec_sort: Symbol,
    arg_carrier_sort: impl Fn(usize) -> Option<Symbol>,
) -> (FindDictOutcome, Option<GuardRefusal>) {
    let Some(carriers) = call_carriers(kb, functor, spec_sort, arg_carrier_sort) else {
        return (FindDictOutcome::DontFire, None);
    };
    let known = carriers.known_bindings();
    let refusal = if !carriers.asks_provisions {
        // A carrier that IS the sort provides it ([`sort_provides`]): the value there is
        // the sort's own or some provider's, and the law is each one's.
        known
            .iter()
            .find(|&&(_, carrier)| !carrier_provides_spec(kb, carrier, spec_sort))
            .map(|&(_, carrier)| GuardRefusal::Carrier(carrier))
    } else if !known.is_empty() && !provision_admits_carriers(kb, spec_sort, &known) {
        Some(GuardRefusal::NoProvision(known))
    } else {
        None
    };
    match refusal {
        Some(refusal) => (FindDictOutcome::DontFire, Some(refusal)),
        None if carriers.known.len() < carriers.count => (FindDictOutcome::Blocked, None),
        None => (FindDictOutcome::Fire, None),
    }
}

/// The carrier arguments of one call of a spec operation, read once for the questions asked
/// of them: [`simp_guard_decision`]'s, and which supplier of a defaulted operation answers the
/// call ([`supplier_answers_at`]).
pub(crate) struct CallCarriers {
    /// How many of the operation's parameters carry the spec.
    count: usize,
    /// `(parameter index, spec parameter, carrier sort)` for each carrier the reader knows, in
    /// parameter order.
    pub(crate) known: SmallVec<[(usize, Symbol, Symbol); 4]>,
    /// A carrier stands at a parameter other than the spec's carrier parameter, so a supplier
    /// found at that parameter answers only where its provision binds the others
    /// ([`supplier_answers_at`]).
    pub(crate) at_several_parameters: bool,
    /// The guard's question is whether a provision binds the carriers where they stand
    /// ([`provision_admits_carriers`]), not whether each carrier provides the spec: every spec
    /// with a dictionary and two or more type-vars, wherever its carriers stand (decision 1 of
    /// `docs/design/spec-carrier-set.md`, WI-20261122-CXR5B).
    asks_provisions: bool,
}

impl CallCarriers {
    /// The known carriers as a provision binds them, `(spec parameter, carrier sort)`.
    pub(crate) fn known_bindings(&self) -> SmallVec<[(Symbol, Symbol); 4]> {
        self.known
            .iter()
            .map(|&(_, param, carrier)| (param, carrier))
            .collect()
    }
}

/// [`CallCarriers`] of a call to `functor`, each carrier read by `arg_carrier_sort` at its
/// parameter's index; `None` for an operation with no signature or no carrier parameter.
pub(crate) fn call_carriers(
    kb: &KnowledgeBase,
    functor: Symbol,
    spec_sort: Symbol,
    arg_carrier_sort: impl Fn(usize) -> Option<Symbol>,
) -> Option<CallCarriers> {
    // The caller has already resolved `functor`'s spec sort (one
    // `lookup_spec_op_dispatch` per firing decision, shared with its own
    // non-spec-op default) and passes it in — a non-spec-op functor never
    // reaches here. Without the signature we can't tell which arguments carry the spec,
    // so we can't verify the law applies — don't fire.
    let rec = crate::kb::op_info::lookup_operation_info(kb, functor)?;
    let type_params = kb.type_params_of_sort(spec_sort);

    // WI-596 — two shapes of spec sort name their carrier differently, and the
    // "which argument carries the spec" decision must follow the shape (see
    // [`spec_carrier_param_of`] / [`spec_self_represented_by`]):
    //
    //   * A pure carrier-parameter typeclass (`Magma`, `Eq`, `Numeric`) names its
    //     carrier BY a type-parameter — `op2(a: T, b: T)` — so its instances ARE
    //     the type-param values (`fact Magma[T = Int64]` ⇒ `Int64` provides
    //     `Magma`). The carrier arguments are the type-param-typed ones.
    //   * A self-representing container (`Set`, `Map`, `List`, `Stream`) names its
    //     carrier by the SORT ITSELF — `insert(s: Set, x: T)`, `get(m: Map, …)` —
    //     and its type-parameters (`T`, `K`/`V`) are CONTENT (element / key /
    //     value), NOT required to provide the sort. Only the sort-typed arguments
    //     carry an obligation.
    let self_representing = spec_self_represented_by(kb, &rec.params, spec_sort);

    // Only CARRIER arguments decide the instance; a content argument's
    // under-determination is irrelevant, so it is never read here (this is
    // what keeps the guard from over-suspending on an unbound content arg). Each is kept
    // with the spec parameter it stands at — the key a provision binds it by.
    let carrier_params: SmallVec<[(usize, Symbol); 4]> = rec
        .params
        .iter()
        .enumerate()
        .filter_map(|(i, (_, pty))| {
            spec_carrier_param_of(kb, spec_sort, &type_params, self_representing, pty)
                .map(|param| (i, param))
        })
        .collect();
    if carrier_params.is_empty() {
        return None;
    }
    let known = carrier_params
        .iter()
        .filter_map(|&(i, param)| arg_carrier_sort(i).map(|carrier| (i, param, carrier)))
        .collect();
    let asks_provisions = !self_representing && spec_asks_provisions(kb, spec_sort);
    let at_several_parameters =
        asks_provisions && !every_carrier_at_carrier_param(kb, spec_sort, &carrier_params);
    Some(CallCarriers {
        count: carrier_params.len(),
        known,
        at_several_parameters,
        asks_provisions,
    })
}

/// WI-20261122-CXR5B (decision 1 of `docs/design/spec-carrier-set.md`) — is a call of
/// `spec_sort`'s operation asked whether a PROVISION is at what it fixes, wherever its carriers
/// stand, rather than whether each carrier provides the spec? A spec with a dictionary and two
/// or more type-vars. Asked at the spec's single carrier parameter alone, the question — and
/// the refusal, "`Foo` provides no `Sp`" or "no provision of `Sp` binds `A = Foo`" — turned on
/// which type-var is declared first. A spec self-representing by its declaration (decision 8:
/// `joinTwo(a: Self, …)` beside `peek(c: C)`) keeps the per-carrier question: its carrier is the
/// provider, and a call with no `Self` value is judged by what it fixes elsewhere (e7).
pub(crate) fn spec_asks_provisions(kb: &KnowledgeBase, spec_sort: Symbol) -> bool {
    kb.type_params_of_sort(spec_sort).len() > 1
        && !spec_is_self_representing(kb, kb.canonical_sort_sym(spec_sort))
}

/// Does every carrier stand at `spec_sort`'s CARRIER parameter — the one its operations
/// receive on ([`spec_carrier_param`], cached per spec)?
fn every_carrier_at_carrier_param(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carrier_params: &[(usize, Symbol)],
) -> bool {
    let Some(carrier_param) = spec_carrier_param(kb, spec_sort) else {
        return false;
    };
    let name = kb.local_name_of(carrier_param);
    carrier_params
        .iter()
        .all(|&(_, param)| kb.local_name_of(param) == name)
}

/// WI-20260925-PRVA2 (c) — does SOME provision of `spec_sort` bind each of `carriers`'
/// parameters at its carrier? `carriers` pairs a spec parameter with the carrier sort there.
/// The same rows the provider search offers, read at the heads the guard has:
///
///   * a CONVERSION row answers nothing ([`is_conversion_row`]) — `Conv2 provides Conv[A = A,
///     B = B]` says "hold a `Conv2` and you can obtain a `Conv`", and nothing is a `Conv2`
///     unless a provision says so, whose derived row is here too. Read as a provision with
///     only variables in it, it admitted EVERY carrier pair: the WI-642 refusal of
///     `Conv.conv(5, 6)` was lost, and a `@[simp]` law rewrote that ill-typed call;
///   * a binding to a TYPE VARIABLE of its provider admits any carrier, once — a variable
///     binding two parameters (`Same provides Conv[A = X, B = X]`) binds them alike, so
///     `(Int64, String)` is no instance of it;
///   * a binding with a SORT head admits a carrier that is that sort or provides it (the
///     subtype relation [`sort_provides`] walks); one headed by a type parameter (`F[T = X]`)
///     is generic in its head;
///   * a STRUCTURAL binding (an arrow, a tuple, `Nothing`) admits no carrier: a carrier here
///     is a sort head, never one of those;
///   * a parameter the provision leaves UNBOUND admits any carrier.
///
/// Heads, not types: which instance applies at the call's full types is the fetch's question
/// ([`fetch_dictionary`]), so a row this admits may still be decided against there — never
/// the converse. Both channels at once: [`provides_rows_of_spec`] holds a carrier's own
/// provision and a witness's alike.
fn provision_admits_carriers(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carriers: &[(Symbol, Symbol)],
) -> bool {
    provides_rows_of_spec(kb, spec_sort).any(|row| row_admits_carriers(kb, &row, carriers))
}

/// [`provision_admits_carriers`] for one provision `row`: does it bind each of `carriers`'
/// parameters at its carrier?
pub(super) fn row_admits_carriers(
    kb: &KnowledgeBase,
    row: &ProvidesRow,
    carriers: &[(Symbol, Symbol)],
) -> bool {
    if is_conversion_row(kb, row) {
        return false;
    }
    let bindings = row.bindings(kb);
    let mut variables: SmallVec<[(ValueIdentity, Symbol); 4]> = SmallVec::new();
    carriers.iter().all(|&(param, carrier)| {
        let name = kb.local_name_of(param);
        let Some((_, bound)) = bindings.iter().find(|(k, _)| kb.local_name_of(*k) == name) else {
            return true;
        };
        if is_type_param_view(kb, bound) {
            let variable = value_identity_key(bound);
            return match variables.iter().find(|(v, _)| *v == variable) {
                Some(&(_, earlier)) => {
                    same_sort_canonical(kb, earlier, carrier)
                        || sort_provides(kb, earlier, carrier)
                        || sort_provides(kb, carrier, earlier)
                }
                None => {
                    variables.push((variable, carrier));
                    true
                }
            };
        }
        type_head_admits_carrier(kb, bound, carrier)
    })
}

/// Does a type with this head admit a value of sort `carrier` — the head is a type
/// parameter, or `carrier` is that sort or provides it? A type with no sort head (an arrow, a
/// tuple, `Nothing`) admits none: a carrier here is a sort head.
pub(super) fn type_head_admits_carrier(kb: &KnowledgeBase, ty: &Value, carrier: Symbol) -> bool {
    match sort_functor_of_view(kb, ty) {
        Some(sort) if is_sort_param_symbol(kb, sort) => true,
        Some(sort) => same_sort_canonical(kb, sort, carrier) || sort_provides(kb, carrier, sort),
        None => false,
    }
}

/// WI-292 — the RESOLVER-side type-satisfaction check for a requires-guarded
/// `@[simp]` redex: the counterpart of [`simp_fire_guard_holds`] that reads each
/// argument's carrier sort from [`value_type_term`], sharing the carrier decision
/// ([`simp_guard_holds_core`]).
///
/// WI-641 Phase 2 — CARRIER-NEUTRAL: the redex arrives as a `&Value`, so its
/// positional carrier arguments are read in their own carrier. A `Value::Node`
/// child carries its type in `inferred_type` (WI-578) — which `value_type_term`
/// honors — so the resolver reads the SAME per-occurrence type the typer's
/// [`simp_fire_guard_holds`] does, and the two phases can no longer disagree on a
/// requires-guarded Node redex (the former version reified the whole redex to a
/// term, discarding those carried types and interning a transient). A term child
/// stays a structural recompute (unchanged).
///
/// This is only the *type* half of the resolver's firing decision; the caller
/// ([`crate::kb::resolve::KnowledgeBase::fire_simp_equation`]) gates it behind the
/// `@[simp]` tag (`equation_is_directional_rewrite` — a non-directional
/// law like `add_comm` must never fire) and `equation_is_requires_guarded`.
/// Returns `true` only for a body-less SPEC-OP redex whose carrier arguments
/// provide the spec; a non-`Fn` redex or a non-spec-op (a concrete / defaulted
/// op) returns `false`. A container-sort rule (`Set.member`) is left skipped two
/// ways: it is not `@[simp]`-tagged AND its carrier is an *element* whose type does
/// not provide the container (so even when it reaches the carrier check it fails).
///
/// `value_type_term` consults `subst` only for variable heads; the resolver
/// passes the frame σ (WI-595), so a constraint-typed carrier var is decidable
/// where the store determines it and reads headless (`None` → don't fire)
/// otherwise. Sound (a σ never fabricates a providing sort), conservatively
/// incomplete on a still-unbound carrier (never NAF-decide; WI-067).
pub(crate) fn simp_requires_guard_holds(
    kb: &mut KnowledgeBase,
    redex: &Value,
    subst: &Substitution,
) -> bool {
    let (functor, pos_arity) = match redex.head(kb) {
        ViewHead::Functor {
            functor: f,
            pos_arity,
            ..
        } => (f, pos_arity),
        // A non-`Fn` redex (a bare const / var / nullary ref / anonymous
        // aggregate) is not a spec-op application the type dispatch can decide —
        // keep a requires-guarded rule with such an LHS skipped (don't fire).
        _ => return false,
    };
    // Only a (body-less) spec-op redex is decidable here: its carrier arguments'
    // types select the dispatch. Resolve the spec sort FIRST so a non-spec-op (a
    // defaulted op, or an op of a sort that is its only carrier) requires-guarded rule stays
    // skipped — the resolver's conservative default — rather than firing; the
    // resolved `spec_sort` is then threaded into the shared core (one dispatch,
    // not two).
    let Some(spec_sort) = lookup_spec_op_dispatch(kb, functor) else {
        return false;
    };
    // Each positional argument's carrier sort head, read CARRIER-NEUTRALLY: pull
    // the child as a `Value` (Node child → occurrence, term child → `Value::term`)
    // and type it via `value_type_term`. Collected first because `value_type_term`
    // needs `&mut kb` (it may intern sort refs), so it runs BEFORE the
    // immutable-`kb` core call. Only positional carriers are considered — as in
    // the typer's `simp_fire_guard_holds` (a named-arg carrier never matches a
    // positional rule LHS anyway).
    let mut arg_sorts: Vec<Option<Symbol>> = Vec::with_capacity(pos_arity);
    for i in 0..pos_arity {
        // Own the child out (`to_value`) before the mutable `value_type_term`
        // borrow so the immutable `pos_arg` view is dropped first.
        let child: Option<Value> = redex.pos_arg(kb, i).map(|it| it.to_value());
        let sort = match child {
            Some(c) => {
                let ty = value_type_term(kb, subst, &c);
                sort_functor_of_view(kb, &ty)
            }
            None => None,
        };
        arg_sorts.push(sort);
    }
    matches!(
        simp_guard_holds_core(kb, functor, spec_sort, |i| arg_sorts
            .get(i)
            .copied()
            .flatten()),
        FindDictOutcome::Fire
    )
}

/// WI-1040 — the named-argument label under which a `find_dictionary` goal carries
/// its OUTPUT slot: the clause variable the resolved dictionary binds to.
///
/// A NAMED arg, not a positional one, and that is the whole reason acceptance (f)
/// ("`requires(X)` behaves exactly as before") holds structurally: the converter's
/// idempotence gate, the typer sweep's, and the resolver arm's argument reads are
/// all POSITIONAL, so a goal without an `out` is byte-identical to what WI-300
/// delivered. `out` is present iff the surface said `require[…]`.
///
/// ONE FORM, ONE OWNER (the WI-900 rule): the sweep always emits the extended
/// shape; `requires(X)` IS the no-`out` case, not a second encoding. No persistence
/// migration exists — a rewritten rule body is an in-memory contract between the
/// sweep and the resolver arm, re-elaborated from source on every load.
pub(crate) const REQUIREMENT_OUT_LABEL: &str = "out";

/// WI-20260925-P7VP4 — the label that makes a requirement read a SLOT read:
/// `find_dictionary(Spec, op, args…, slot: k, out: ?d)` is the clause's condition for slot
/// `k` of the called operation `op`'s dictionary chain ([`op_dict_entries`]), which the
/// call carries woven. Present on no read an author writes. See
/// [`super::infer_rule_body_requirements`].
pub(crate) const REQUIREMENT_SLOT_LABEL: &str = "slot";

/// Proposal 077 S3.3 (060.1 §9 items 4 and 6) — the label that makes a `SortDomain` read a
/// typed column's PARAMETER read: `find_dictionary(SortDomain[T = ?#p], SortDomain, ?#p, out:
/// ?#d, domain_param: true)` is the clause's `SortDomain` at its type parameter `?#p`, which a
/// citation passes and the column's own dictionary is built from at load
/// ([`super::install_typed_head_domain_goals`]). Present on no read an author writes.
pub(crate) const REQUIREMENT_DOMAIN_PARAM_LABEL: &str = "domain_param";

/// Proposal 077 S3b.6b+ — the label of a rule's IMPLICIT `SortDomain` read:
/// `find_dictionary(SortDomain[T = τ], SortDomain, out: ?#d, domain_type: true)` holds the
/// `SortDomain` of a type `τ` a goal of the clause needs and nothing the clause holds builds —
/// `Marker[T = A]` in `sort Fwd` with `A`, or `A` itself where no column carries it. A rule
/// takes it with no line written, and each citation of the clause passes it at the type it
/// fixes `τ` to (kernel-language §5.3). It runs as no goal (`resolve::is_routing_only_read`).
/// Present on no read an author writes.
pub(crate) const REQUIREMENT_DOMAIN_TYPE_LABEL: &str = "domain_type";

/// The label of a read for a call under a form the evaluator runs whole (a `let`, `match`,
/// `if` or `lambda`). Two things follow. A SLOT read derives its slot from the call's
/// argument values where no citation supplied it, as the bridge does for a call in a goal.
/// And a read no provider answers binds the absence of that provider instead of failing the
/// clause: the form may not run the call (an `if` branch, a `match` case), and when it does,
/// the call refuses the absence and has no value.
pub(crate) const REQUIREMENT_IN_FORM_LABEL: &str = "in_form";

/// The three-way outcome of a dictionary read's carrier decision. Three-way *by construction* (never
/// NAF-decide, WI-519 / WI-067): the guard RESOLVES the requirement — it does not
/// decide it false when the binding is under-determined.
pub(crate) enum FindDictOutcome {
    /// Every carrier is ground and provides the spec → the rule fires.
    Fire,
    /// A ground carrier has no provider → the rule does not fire (sound: a
    /// well-typed use would carry the instance).
    DontFire,
    /// A carrier type is under-determined → suspend as residual; retry once the
    /// binding is determined.
    Blocked,
}

/// Each witness argument's CARRIED TYPE (`value_type_term`, WI-578) — the same
/// total type reader `simp_requires_guard_holds` uses. Read whole and kept whole:
/// the head constructor is what selects a provider row, and the type ARGUMENTS are
/// what a sub-dictionary fetch needs, so collapsing to the head here would throw
/// away half of what [`fetch_dictionary`] must pass on. Needs `&mut kb` (it may
/// intern sort refs), so it runs before any immutable-`kb` walk.
fn witness_arg_types(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    arg_vals: &[Value],
) -> Vec<Value> {
    arg_vals
        .iter()
        .map(|v| value_type_term(kb, subst, v))
        .collect()
}

/// The WI-300 guard decision over already-read carried types. A headless argument
/// rides as `None`; [`simp_guard_holds_core`] decides Fire/DontFire/Suspend from
/// only the CARRIER indices (a headless carrier ⇒ Suspend).
///
/// An argument that is still a VARIABLE rides as `None` too where the type it carries pins
/// no carrier ([`concrete_receiver_carrier`]: the spec itself, or a sort other sorts
/// provide): that type is the variable's bound, and the sort of the value bound to it later
/// — some provider of the bound — is what decides the instance.
/// Read as the carrier, `rule late(?s, ?x) :- Sp.dflt(?s, ?x), ?s <=> car(n: 1)` took `Sp`'s
/// own dictionary before `?s` was bound and answered `Sp`'s default where `Car`'s member
/// answers.
fn guard_over_arg_types(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    op_functor: Symbol,
    arg_vals: &[Value],
    arg_types: &[Value],
) -> FindDictOutcome {
    let arg_sorts: Vec<Option<Symbol>> = arg_types
        .iter()
        .zip(arg_vals)
        .map(|(t, v)| {
            let sort = sort_functor_of_view(kb, t)?;
            // The values come σ-walked, so a variable here is an unbound one.
            let unbound = matches!(v.head(kb), ViewHead::Var(_));
            (!unbound || concrete_receiver_carrier(kb, spec_sort, t).is_some()).then_some(sort)
        })
        .collect();
    simp_guard_holds_core(kb, op_functor, spec_sort, |i| {
        arg_sorts.get(i).copied().flatten()
    })
}

/// WI-20260913-J38VE — the bindings a dictionary read's instance writes, read off its slot 0:
/// a guard's instance (`Sp[C = A, P = Int64]`), or the bare spec an inferred read names,
/// which binds nothing. Empty is a real answer: every reader of [`Self::written`] behaves
/// for it as for an instance that names no element.
pub(crate) struct RequirementBracket {
    /// The bindings as written, `(param, value-type)`. Keys are matched by LOCAL NAME
    /// downstream, as every other reader of a spec-parameter key is.
    pub(crate) written: Vec<(Symbol, Value)>,
}

/// WI-20260913-J38VE — read the [`RequirementBracket`] off a read's slot 0. CARRIER-BLIND,
/// through `extract_type`: the instance reaches here as a σ-walked `Value`, which may be a
/// term or an occurrence depending on the path that stored it. A non-`Parameterized`
/// instance is the bare spec and answers the empty bracket.
pub(crate) fn requirement_bracket(kb: &KnowledgeBase, instance: &Value) -> RequirementBracket {
    let TypeExtractor::Parameterized { bindings, .. } = extract_type(kb, instance) else {
        return RequirementBracket { written: Vec::new() };
    };
    RequirementBracket { written: bindings }
}

/// WI-20260909-QMFC5 — is this rewritten goal the TYPED-HEAD ANCHOR form rather than the
/// witness one?
///
/// The two forms share one relation and one argument layout: slot 1 holds the WITNESS OP
/// in one and the SPEC BASE in the other. Asking whether that symbol is a SORT is the
/// discriminator the shapes already carry — a spec op is an `Operation`, so the two can
/// never be confused and no kernel symbol had to be minted to tell them apart. The
/// equality is belt to that brace: the anchor emitter writes the spec base into BOTH
/// slots, so a sort there that is not this goal's own spec is a shape nothing produces.
///
/// `has_kind`, NOT `kind_of`. Symbol categories are a SET and `kind_of` reports only the
/// FIRST-DECLARED one — its own doc says to ask `has_kind` "whenever the question is 'can
/// this name serve as an X'", which is exactly this question. MEASURED with `kind_of`: a
/// program declaring `namespace test.Desc` before `sort Desc` answered `Namespace` here,
/// so an anchored goal was routed down the WITNESS path with a sort in the op slot, found
/// no signature, and the clause SILENTLY answered nothing where the same program without
/// that namespace answered `7`. The same desync WI-20260824-Q0093 found once already.
pub(super) fn is_anchor_form(kb: &KnowledgeBase, spec_sort: Symbol, slot1: Symbol) -> bool {
    slot1 == spec_sort && kb.has_kind(slot1, crate::kb::SymbolKind::Sort)
}

/// WI-20260909-QMFC5 — the anchor form's guard: does the carrier VALUE's carried type
/// provide the spec?
///
/// [`simp_guard_holds_core`] is BYPASSED rather than generalized, and that is the point
/// of the second path: its whole job is reading an op's params to learn which arguments
/// carry the spec (WI-596's two shapes), and the anchor has one argument which IS the
/// carrier by construction. So the question collapses to one [`sort_provides`] — the same
/// oracle the witness path reaches through the shared core, asked directly.
///
/// Three-valued exactly as the witness path is: a headless carried type SUSPENDS and is
/// never NAF-decided (WI-067), because the head variable may simply not be bound yet.
fn anchor_guard(kb: &KnowledgeBase, spec_sort: Symbol, arg_types: &[Value]) -> FindDictOutcome {
    let Some(ty) = arg_types.first() else {
        // No carrier argument at all. The emitter always writes one, so this is a
        // malformed goal rather than an undecided one — don't fire.
        return FindDictOutcome::DontFire;
    };
    match sort_functor_of_view(kb, ty) {
        // BOTH CHANNELS. [`carrier_provides_spec`] is the documented owner of "does this
        // carrier supply this spec" — a sort's own out-edges PLUS a provision another sort
        // declares FOR it (`sort Rival provides Desc[T = Leaf]`, WI-1043). A bare
        // [`sort_provides`] here is blind to the second: the clause would load and then
        // answer nothing.
        Some(carrier) if carrier_provides_spec(kb, carrier, spec_sort) => FindDictOutcome::Fire,
        Some(_) => FindDictOutcome::DontFire,
        None => FindDictOutcome::Blocked,
    }
}

/// WI-1016 — THE ONE KEY SPELLING every producer of a spec-parameter binding must use:
/// the bare short-name symbol when one is registered, else the spec-qualified parameter.
///
/// Written out at three sites (the anchor's pinned binding, `witness_sort_goal`'s pinned
/// loop, and the shared wildcard tail), which is two too many for a rule whose whole
/// content is "both carriers key alike" — a producer that spelled it differently put one
/// slot under two `Symbol`s, latent for exactly as long as every reader compared by local
/// name. `/code-review` asked for one owner; this is it. The typer's own producer,
/// [`sort_goal_from_subst`], spelled it inline a fourth time until WI-20260929-WBHTM.
///
/// `fallback` is what stands in when the spec-qualified name does not resolve. It differs
/// per caller and is therefore passed rather than chosen here: the pinned producers fall
/// back to the parameter symbol they already hold, while the wildcard tail declines to
/// synthesize at all and never reaches this function.
pub(super) fn spec_param_key(
    kb: &KnowledgeBase,
    spec_qn: &str,
    short: &str,
    fallback: Symbol,
) -> Symbol {
    let qualified = kb
        .try_resolve_symbol(&format!("{spec_qn}.{short}"))
        .unwrap_or(fallback);
    kb.try_resolve_symbol(short).unwrap_or(qualified)
}

/// WI-20260909-QMFC5 — the anchor form's [`SortGoal`]: the carrier's carried type pinned
/// at the spec's carrier PARAMETER, with the rest wildcarded by the shared tail.
///
/// WHICH PARAMETER, WITHOUT AN OP. [`spec_carrier_param_or_sole`] (WI-1102 over WI-1076)
/// is the op-INDEPENDENT owner of that question — the param some declared operation
/// receives on, else a sole parameter gated on not-self-representing. It answers `None`
/// for a SELF-REPRESENTING spec, which needs no parameter at all: there the carrier is
/// the SORT, and the goal's [`SortGoal::carrier`] discriminant takes it, exactly as
/// [`witness_sort_goal`]'s self-representing branch does from the same value.
///
/// THE SECOND GATE THAT PREDICATE'S DOC DEMANDS — "which parameter an operation takes" is
/// "not by itself which parameter names the carrier" — was the load-time check of
/// `require[X]`'s anchor, removed with that form (proposal 060.1 §5). A guard's carrier is
/// the binding the loader reads at the introducer's parameter.
pub(super) fn anchor_sort_goal(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    arg_types: &[Value],
    // WI-20260913-J38VE — the written bracket's bindings, for the shared tail.
    written: &[(Symbol, Value)],
) -> Option<WitnessGoal> {
    let carrier_ty = arg_types.first()?.clone();
    if spec_is_self_representing(kb, kb.canonical_sort_sym(spec_sort)) {
        // As [`witness_sort_goal`]: a type that pins no carrier decides no instance.
        let sort = concrete_receiver_carrier(kb, spec_sort, &carrier_ty)?;
        let mut bindings: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
        self_represented_elements(kb, spec_sort, sort, &carrier_ty, written, &mut bindings);
        let carrier = GoalCarrier {
            sort,
            args: receiver_type_args(kb, &carrier_ty),
            at_slot: false,
        };
        return Some(sort_goal_with_wildcards(
            kb,
            spec_sort,
            bindings,
            Some(carrier),
            written,
        ));
    }
    let param = spec_carrier_param_or_sole(kb, spec_sort)?;
    // One key spelling for every producer — see [`spec_param_key`].
    let short = kb.local_name_of(param).to_string();
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let key = spec_param_key(kb, &spec_qn, &short, param);
    // The carried type itself is the binding, on the carrier it rides.
    let mut bindings: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    bindings.push((key, carrier_ty));
    Some(sort_goal_with_wildcards(
        kb, spec_sort, bindings, None, written,
    ))
}

/// WI-1040 — the outcome of READING a rule-body requirement for its VALUE, the
/// mode `require[X]` adds to WI-300's check-only guard.
///
/// Staged per `docs/design/requirement-channel.md` §2.1: **after the typing pass,
/// run time performs no typing operations**. What happens here is a table read —
/// the carried types decide which already-selected provider row applies — and a
/// composition of the rows the conditional provisions name. No inference, no type
/// unification, no instance selection.
pub(crate) enum FindDictFetch {
    /// The guard did not fire, so there is nothing to fetch: its own three-way
    /// verdict stands, unchanged from the no-`out` path.
    Guard(FindDictOutcome),
    /// The dictionary: `Dictionary(sub₀ … subₙ₋₁, impl: S)`.
    ///
    /// **ONE REPRESENTATION** (`requirement-channel.md` §9, which settles §10 item
    /// 2). This is not "the SLD form" of a dictionary — it is THE form. WI-1045
    /// retired the eval-side arena, so an operation call's frame holds this very
    /// value: the two sides do not merely compare equal through a view, they are
    /// built by ONE producer ([`dictionary_of_tree`]) and the crossing converts
    /// nothing.
    ///
    /// STORAGE IS NOT PART OF THE SHAPE: a stored term unifies and indexes as this value does,
    /// and the fetch leaves the choice to who takes it. The SEARCH stores it
    /// ([`crate::eval::dictionary::Dictionary::into_stored`], which has the reason and what it
    /// costs); a host's pair and an operation's frame hold the value.
    Fetched(crate::eval::value::Dictionary),
    /// The guard fired but no single row could be produced here. `detail` names
    /// what was asked for and what came back.
    Undecided { detail: String },
    /// Two rows for one carried type. A DEFECT, not a semantics (§4): overlap is
    /// refused at typing/load, so reaching this means the coherence machinery let
    /// one through. The caller is expected to be loud about it in debug and to
    /// degrade to "cannot decide" in release, never to pick one.
    Defect { detail: String },
}

/// WI-1040 — read a rule-body requirement for its VALUE: decide whether the carrier
/// provides it, and where it does, FETCH the provider tree for `spec_sort` at the
/// witness arguments' carried types.
///
/// `resolve` runs with an EMPTY scope and no σ, exactly as
/// [`resolve_bridge_requirements`] does and for the same reason: a rule clause has
/// no caller frame whose slots could satisfy this by forwarding, so a slot can only
/// resolve by CONSTRUCTION (`Leaf`/`Conditional`), never `FromScope`. And no
/// SELECTION — 058 §3.3 puts rule bodies out of scope for the bracket channel.
pub(crate) fn fetch_dictionary(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    op_functor: Symbol,
    arg_vals: &[Value],
    // WI-20260913-J38VE — the bracket the read's instance writes: its bindings fill the spec
    // elements the witness call does not name.
    bracket: &RequirementBracket,
    // WI-20260911-5G28A S2 — may a RANKING answer a tie? [`DefaultRung::Consult`] when the
    // read BINDS its dictionary (nobody chose, so 058 §3.2's default fills the silence);
    // [`DefaultRung::Unranked`] when it CHECKS a supplied one, where proposal 060 §4 lets
    // only a UNIQUE local row veto it — a default among rivals answers "which provider
    // wins", not "which one the caller chose" (WI-20260922-ATFGH's reading).
    rung: DefaultRung,
) -> FindDictFetch {
    let arg_types = witness_arg_types(kb, subst, arg_vals);
    // WI-20260909-QMFC5 — one relation, two grounding paths. The guard and the goal are
    // chosen together from the same discriminant, so an anchored goal can never be
    // guarded one way and fetched the other.
    let anchored = is_anchor_form(kb, spec_sort, op_functor);
    let verdict = if anchored {
        anchor_guard(kb, spec_sort, &arg_types)
    } else {
        guard_over_arg_types(kb, spec_sort, op_functor, arg_vals, &arg_types)
    };
    match verdict {
        FindDictOutcome::Fire => {}
        other => return FindDictFetch::Guard(other),
    }
    let built = if anchored {
        anchor_sort_goal(kb, spec_sort, &arg_types, &bracket.written)
    } else {
        witness_sort_goal(kb, spec_sort, op_functor, &arg_types, &bracket.written)
    };
    let Some(WitnessGoal {
        goal,
        from_carried_types,
    }) = built
    else {
        // TWO PATHS, TWO SENTENCES. The witness form's failure IS a missing op signature;
        // the anchor form has no op at all, and on it `op_functor == spec_sort`, so the
        // shared message told the author that `Desc` "has no recorded signature" —
        // pointing them at an operation that does not exist.
        return FindDictFetch::Undecided {
            detail: if anchored {
                format!(
                    "the typed head binding's carried type cannot be read as a term, or \
                     pins no carrier of `{}`, so it cannot say which instance is meant",
                    kb.qualified_name_of(spec_sort),
                )
            } else {
                format!(
                    "`{}` has no recorded signature, or its carrier argument's type pins \
                     no carrier of `{}`, so the witness arguments' carried types cannot \
                     say which instance is meant",
                    kb.qualified_name_of(op_functor),
                    kb.qualified_name_of(spec_sort),
                )
            },
        };
    };
    fetch_built_dictionary(kb, goal, from_carried_types, rung)
}

pub(crate) fn fetch_dictionary_from_type(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    instance: &Value,
    carrier_type: &Value,
    rung: DefaultRung,
    provider: Option<Symbol>,
) -> FindDictFetch {
    fetch_tree_from_type(kb, subst, instance, carrier_type, rung, provider)
        .map_or_else(|miss| miss, |tree| fetched_dictionary_of_tree(kb, &tree))
}

/// [`fetch_dictionary_from_type`] stopped at the instance it resolved, before the dictionary is
/// built from it: `Err` with the fetch's verdict where it resolves none. For a reader at LOAD
/// that asks of the instance what its dictionary cannot say ([`super::rule_goal_routes::
/// fetch_at_goal`]: which provider in it supplies an operation twice).
pub(super) fn fetch_tree_from_type(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    instance: &Value,
    carrier_type: &Value,
    rung: DefaultRung,
    provider: Option<Symbol>,
) -> Result<ResolvedRequiresNode, FindDictFetch> {
    let goal = match provider_requirement_goal_with_provider(
        kb,
        subst,
        carrier_type,
        instance,
        provider,
    ) {
        Ok(goal) => goal,
        Err(TypeBoundVerdict::Refuted) => return Err(FindDictFetch::Guard(FindDictOutcome::DontFire)),
        Err(TypeBoundVerdict::Blocked) => return Err(FindDictFetch::Guard(FindDictOutcome::Blocked)),
        Err(TypeBoundVerdict::Holds) => {
            unreachable!("building a requirement returns its goal on success")
        }
    };
    fetch_built_tree(kb, goal, false, rung)
}

pub(super) fn fetch_built_dictionary(
    kb: &mut KnowledgeBase,
    goal: SortGoal,
    from_carried_types: bool,
    rung: DefaultRung,
) -> FindDictFetch {
    fetch_built_tree(kb, goal, from_carried_types, rung)
        .map_or_else(|miss| miss, |tree| fetched_dictionary_of_tree(kb, &tree))
}

/// The dictionary of a resolved instance, as a fetch answers it.
pub(super) fn fetched_dictionary_of_tree(kb: &mut KnowledgeBase, tree: &ResolvedRequiresNode) -> FindDictFetch {
    match dictionary_of_tree(kb, tree) {
        Ok(d) => FindDictFetch::Fetched(d),
        // WI-20261216-P0R3N — a provider giving an operation no single implementation: the
        // dictionary is refused where it is built, here when the clause runs.
        Err(miss @ TreeDictionaryMiss::Refused { .. }) => FindDictFetch::Undecided {
            detail: miss.refusal(kb).expect("a refusal says why"),
        },
        Err(TreeDictionaryMiss::Unbuildable) => FindDictFetch::Undecided {
            detail: "cannot build a dictionary value here: either the resolved tree \
                     names a caller slot (a rule clause has none, and this \
                     resolution ran with an empty scope, so `FromScope` should be \
                     unreachable), or this KB never loaded \
                     `anthill.realization.runtime.Dictionary`"
                .into(),
        },
    }
}

/// [`fetch_built_dictionary`]'s resolution: the instance `goal` resolves to, or the fetch's
/// verdict where it resolves none.
fn fetch_built_tree(
    kb: &mut KnowledgeBase,
    goal: SortGoal,
    from_carried_types: bool,
    rung: DefaultRung,
) -> Result<ResolvedRequiresNode, FindDictFetch> {
    Err(match resolve_in_empty_scope(kb, &goal, rung) {
        ResolutionResult::Resolved(tree) => return Ok(tree),
        ResolutionResult::Ambiguous { goal_text, tie, .. } => {
            let detail = format!(
                "two providers answer `{goal_text}` at run time: {}",
                tie.candidates
                    .iter()
                    .map(|s| kb.qualified_name_of(*s).to_string())
                    .collect::<Vec<_>>()
                    .join(", "),
            );
            // WI-20260830-X9PB4 — A TIE IS ONLY A DEFECT WHEN THE CARRIED TYPES DECIDED
            // THE WHOLE GOAL. `Defect`'s contract is "overlap is refused at typing/load,
            // so reaching this means the coherence machinery let one through", and that
            // reading needs the goal to be decided ENTIRELY by those types. Where an
            // element came from anywhere else — WI-20260830-X9PB4's synthesized wildcard,
            // or WI-20260913-J38VE's written bracket — two providers may tie for a reason
            // the call never constrained, which is no overlap and no defect, so the honest
            // verdict is "cannot decide" and the caller delays. Both sources are MEASURED
            // as debug aborts on legal programs; see [`WitnessGoal`].
            //
            // AND A TIE WITH THE RANKINGS WITHHELD IS NO DEFECT EITHER: it is 058 §3.3's
            // named-instance case — rivals at one carrier, which the language admits — and
            // the goal only asked whether a UNIQUE row exists to check a supplied
            // dictionary against (WI-20260911-5G28A S2).
            if from_carried_types && rung == DefaultRung::Consult {
                FindDictFetch::Defect { detail }
            } else {
                FindDictFetch::Undecided { detail }
            }
        }
        // The guard said the carrier PROVIDES the spec and instance synthesis then
        // found no tree. The two readers are not the same oracle — the guard's
        // `carrier_provides_spec` is a BINDING-BLIND reachability question over sort
        // heads (a WI-450 witness provision at other type arguments than the call's
        // answers it), where synthesis resolves the call's own types — so this is a
        // reachable COMPLETENESS gap, not an invariant break, and is deliberately not
        // a `debug_assert`: firing on that shape would reject programs that run
        // correctly today whenever nothing reads the dictionary.
        //
        // Reported as UNDECIDED (⇒ the caller delays), not as failure: `out` is
        // present, so this clause asked to be PASSED a dictionary, and answering
        // "no solution" would be exactly the silent skip a delay refuses to be.
        ResolutionResult::NoMatch {
            goal_text, hint, ..
        } => FindDictFetch::Undecided {
            detail: format!("no provider answers `{goal_text}` ({hint})"),
        },
        // WI-20261204-HHHCD — nothing absent, and nothing decided: the caller delays.
        ResolutionResult::Undecided {
            goal_text, hint, ..
        } => FindDictFetch::Undecided {
            detail: format!("`{goal_text}` is undecided ({hint})"),
        },
        ResolutionResult::Cyclic { path, .. } => FindDictFetch::Undecided {
            detail: format!(
                "the provider chain re-enters its own goal: {}",
                path.join(" → ")
            ),
        },
    })
}

/// WI-1040 — the [`SortGoal`] a witness call's carried types denote: which of the
/// spec's parameters each CARRIER argument binds, read through the same
/// carrier decision the guard uses ([`param_is_spec_carrier`] /
/// [`spec_self_represented_by`]), so the goal and the guard cannot disagree about
/// which argument carries the spec.
///
/// The two spec shapes bind differently, and that is WI-596's distinction applied
/// once more rather than re-derived: a carrier-PARAMETER typeclass (`Desc.describe(x:
/// T)`) names its carrier BY a type-parameter, so the argument's carried type is the
/// BINDING; a SELF-REPRESENTING container (`Set.member(x: T, s: Set)`) names its
/// carrier by the sort itself, where no binding is pinned and the argument's sort
/// head is the [`SortGoal::carrier`] discriminant instead (WI-350).
///
/// `None` only when the operation has no recorded signature — the same condition
/// under which the guard itself declines.
///
/// WHAT READS THIS, censused because WI-20260830-X9PB4 widened what it emits: ONE
/// caller, [`fetch_dictionary`], which itself has ONE — `read_dictionary_into`, the
/// `out` arm of `builtin_find_dictionary`, which every dictionary read takes.
///
/// AND THE OTHER PRODUCER OF A [`SortGoal`] STILL OMITS, which is the right question to
/// ask (raised by /code-review) and is answered by measurement rather than by symmetry.
/// [`sort_goal_from_subst`] — the typer's, feeding `dispatch_spec_op_cached`,
/// `CalleeSlotSource::Dispatch` and the receiver-carrier path — drops a spec param σ
/// does not resolve. It is NOT the same question:
///
///  * There an unresolved param is a FLEX VAR the typer may still pin; here nothing
///    more will ever arrive, because the goal is rebuilt from runtime values at the
///    moment the goal runs.
///  * The compile-time route had a mechanism this one does not — an un-pinnable SLOT
///    became WI-857's `Unavailable` marker inside a dictionary that still got built
///    (until WI-20260925-4ZZKZ, which fails such a resolution). `fetch_dictionary`'s goal
///    IS the whole dictionary, so there is no slot to mark.
///
/// MEASURED rather than argued, on the shape this ticket is about: the same spec, the
/// same provision (`Leaf provides Desc[T = Leaf[N], Note = N]`) and the same carrier,
/// dispatched with NO `require` at all, answers `Int(7)` on the typer path — so the two
/// producers are not observably in disagreement about it. Whether they should be one
/// producer anyway is a separate question with its own population, recorded here and
/// not credited to this ticket.
pub(super) fn witness_sort_goal(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    op_functor: Symbol,
    arg_types: &[Value],
    // WI-20260913-J38VE — the written bracket's bindings, for the shared tail. The loop
    // below is UNTOUCHED by them: an element a witness parameter names is pinned from the
    // call's CARRIED TYPE, and a written binding that disagrees with a carried type is a
    // question for where the requirement is declared, not one to re-answer here with the
    // opposite precedence.
    written: &[(Symbol, Value)],
) -> Option<WitnessGoal> {
    let rec = crate::kb::op_info::lookup_operation_info(kb, op_functor)?;
    let type_params = kb.type_params_of_sort(spec_sort);
    let self_representing = spec_self_represented_by(kb, &rec.params, spec_sort);
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let mut bindings: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    let mut carrier: Option<GoalCarrier> = None;
    // NO `from_carried_types` LOCAL: the flag is owned by [`sort_goal_with_wildcards`],
    // which is the only thing that can CLEAR it (it is what mints the wildcards and what
    // reads the written bracket). One left behind here would tell a reader this function
    // still tracks the value that decides Defect-vs-Undecided when the callee does.
    for (i, (_pname, pty)) in rec.params.iter().enumerate() {
        // The parameter a carrier stands at: the spec's own sort for a self-representing
        // spec, else one of its type-parameters, whose short name is the binding key.
        let Some(param_sym) =
            spec_carrier_param_of(kb, spec_sort, &type_params, self_representing, pty)
        else {
            continue;
        };
        let Some(arg_ty) = arg_types.get(i).cloned() else {
            continue;
        };
        if self_representing {
            if carrier.is_some() {
                continue;
            }
            // A type that pins no carrier decides no instance ([`concrete_receiver_carrier`]):
            // the spec itself, a sort others provide, a type not known. Taken as the carrier,
            // a citation at `s: Sp` filled the clause's read with `Sp`'s own dictionary, the
            // read then derived `Car`'s from the value, and the two disagreed.
            let Some(sort) = concrete_receiver_carrier(kb, spec_sort, &arg_ty) else {
                continue;
            };
            self_represented_elements(kb, spec_sort, sort, &arg_ty, written, &mut bindings);
            // WI-20260828-EKWDC: the carrier's own type ARGUMENTS come off the very
            // value its sort was read from. This producer and the dispatch one
            // ([`receiver_carrier`]) must build the SAME goal for one program — a
            // carrier here that carried only its sort would instantiate the provider's
            // `requires` chain in the declaration scope, which is the defect.
            carrier = Some(GoalCarrier {
                sort,
                args: receiver_type_args(kb, &arg_ty),
                at_slot: false,
            });
            continue;
        }
        let short = kb.local_name_of(param_sym).to_string();
        // The key spelling `resolve` matches provider heads against — [`spec_param_key`].
        let key = spec_param_key(kb, &spec_qn, &short, param_sym);
        // The carried type itself is the binding, on the carrier it rides. A type that is
        // no term used to be put in as its nominal head alone, its arguments dropped, and
        // one with no such head left out — a bare head matches no provision written over an
        // applied type, so the requirement was asked about a sort the value is not at.
        if bindings.iter().all(|(k, _)| *k != key) {
            bindings.push((key, arg_ty));
        }
    }
    // WI-20260830-X9PB4 — THE SPEC'S REMAINING ELEMENTS RIDE AS WILDCARDS, and they must
    // ride rather than be OMITTED because the two readings are opposite ones.
    //
    // `FiniteCollection.size(c: C)` names `C` and no other element, so the loop above
    // built `FiniteCollection[C = List[T = String]]` for
    // `require[FiniteCollection[C = List[T = String]]]` — `Element` simply absent. An
    // ABSENT type param is DISCRIMINATING at [`collect_provides_candidates`] ("a concrete
    // `T = Int` on `fact Eq[T = Int]` … else every concrete `Eq` impl would match a bare
    // `Eq` goal"), so `List provides FiniteCollection[C = List[T], Element = T, E = {}]`
    // was rejected on the element the goal never had an opinion about: ZERO candidates,
    // `NoMatch`, `Undecided`, and the woven call delayed where the plain spelling
    // answered `Int(2)`.
    //
    // A PRESENT-BUT-ABSTRACT one is the leniency WI-507 already established for exactly
    // this shape, and its own doc names it: "a carrier-only `clear(c)` pins only the
    // carrier `C`, so the spec's sibling `Element` arrives as `Ref(Sort.Element)` —
    // matches any impl-param binding WITHOUT constraining it: the concrete carrier
    // already pins the shared impl param `T`, and this sibling is whatever that pinning
    // implies via the provider's `provides` fact". That is this goal, one producer over:
    // the carrier is concrete and the sibling is not. `goal_from_requires_entry` gets the
    // same shape for free — a written `requires Iterable[C = C, Element = Element, E = E]`
    // spells every element — and this producer, which rebuilds the goal from the WITNESS
    // CALL rather than from the written bracket, is the one that has to synthesize them.
    //
    // AND THE WILDCARD IS THE LAST RESORT, NOT THE FIRST. The tail below mints one only
    // for an element NOBODY NAMED — WI-20260913-J38VE gave it the written bracket, so an
    // element the author spelled is pinned from what they wrote. The synthesis is still
    // right for the rest, because a witness-grounded goal is built from the call's
    // argument types and the author may have written no bracket at all.
    //
    // THE HISTORY, BECAUSE TWO REASONS EXPIRED HERE IN A ROW. This comment once read
    // "because `lower_require` STRIPS the bracket's type arguments"; WI-20260909-51W18
    // deleted that strip and the bracket rides whole on slot 0. It then read that closing
    // the gap "means READING slot 0, which is a `fetch_dictionary` signature change" —
    // and that is what J38VE did. The gap it named was the author writing
    // `Cap[P = Int64]`, the provider binding `P = Int64`, and the clause delaying anyway
    // because the written binding was replaced by a wildcard here.
    //
    // NOT A WEAKER MATCH: a wildcard is refused against a CONCRETE candidate binding
    // (`fact Eq[T = Int64]` at a wildcard `T` still fails `dispatch_values_match`), so
    // the coherence rule the strict reject protects — wi325 / wi237 — is untouched. What
    // it admits is a candidate whose value for the element is its OWN parameter, which
    // is universally quantified and therefore cannot discriminate anything.
    //
    // EFFECT-ROW PARAMS ARE LEFT OUT, deliberately: an omitted row is ALREADY
    // non-discriminating at the matcher (`sort_param_is_effect_row` skips it there, for
    // WI-387/WI-714's reason — "a row is the observation effect, not carrier identity"),
    // so that question has an owner and a wildcard here would take it away from it and
    // answer it differently.
    //
    // MEASURED, on a purpose-built fixture, because the WHOLE 3934-test binary passes
    // with this guard removed and a green corpus is therefore no evidence about it:
    // `provides Walk[C = Src, E = Error]` — a provision writing a CONCRETE non-empty row
    // — keeps answering `require[Walk[C]]` with the guard and STOPS with it dropped, its
    // `?d` falling to one indefinite solution, because `Ref(Walk.E)` reaches
    // `dispatch_values_match` against the written `Error` and the two sort symbols
    // differ. The `E = {}` sibling is unmoved either way, which is what makes that a
    // measurement rather than an un-drivable fixture.
    // `wi_x9pb4_require_dictionary_element_test::an_effect_row_element_is_left_to_its_
    // own_owner` drives both arms.
    // A self-represented spec's instance is its carrier's: none pinned, no goal.
    if self_representing && carrier.is_none() {
        return None;
    }
    Some(sort_goal_with_wildcards(
        kb, spec_sort, bindings, carrier, written,
    ))
}

/// The elements of a self-represented `spec_sort` that its carrier's provision gives it at a
/// receiver of type `carrier_ty`, whose sort is `carrier`, pushed onto `bindings` — read by
/// the typer's own reader of a provision at a receiver ([`bind_spec_params_from_provision`]),
/// so the goal a requirement read builds at run time is the one the typed call builds.
///
/// Left to the wildcard tail, `Sp`'s `T` under `Car provides Sp[T = Int64]` met that concrete
/// binding and refused it, so a carrier that provides the spec found no provider: a woven
/// call never ran, and a `require[Sp]` anchored at a `Car` never bound its dictionary.
///
/// What it leaves to the tail: an element the WRITTEN bracket names ([`written_element`]),
/// which selects the row as the author wrote it — `require[Sp[T = String]]` at a `Car`
/// finds no row rather than `Car`'s at `Int64`; an effect row, which the tail leaves out of
/// the match; and a binding that is not ground. Nothing for a spec with no parameter.
fn self_represented_elements(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    carrier: Symbol,
    carrier_ty: &Value,
    written: &[(Symbol, Value)],
    bindings: &mut SmallVec<[(Symbol, Value); 2]>,
) {
    if kb.type_params_of_sort(spec_sort).is_empty() {
        return;
    }
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let mut at_receiver = Substitution::new();
    bind_spec_params_from_provision(kb, &mut at_receiver, spec_sort, carrier, carrier_ty, None);
    for (param, value) in spec_param_bindings(kb, &at_receiver, spec_sort) {
        let short = kb.local_name_of(param).to_string();
        if sort_param_is_effect_row(kb, spec_sort, &short)
            || !type_is_ground(kb, &value)
            || written_element(kb, written, &short).is_some()
        {
            continue;
        }
        let key = spec_param_key(kb, &spec_qn, &short, param);
        if bindings.iter().all(|(k, _)| *k != key) {
            bindings.push((key, value));
        }
    }
}

/// WI-20260909-QMFC5 — the SHARED tail of every [`SortGoal`] this tier builds: fill the
/// spec's remaining elements with wildcards and assemble.
///
/// Extracted from [`witness_sort_goal`] verbatim when the typed-head anchor became a
/// SECOND producer of the pinned set. The wildcard rule and its `synthesized` flag are
/// subtle enough (see below, and [`WitnessGoal`]) that a copy is a copy that drifts —
/// and the flag decides whether a resolution TIE reads as a defect or as "cannot decide",
/// which is a verdict neither producer may answer differently.
pub(super) fn sort_goal_with_wildcards(
    kb: &mut KnowledgeBase,
    spec_sort: Symbol,
    mut bindings: SmallVec<[(Symbol, Value); 2]>,
    carrier: Option<GoalCarrier>,
    // WI-20260913-J38VE — what the author WROTE, for the elements the carrier does not
    // pin. See the loop body.
    written: &[(Symbol, Value)],
) -> WitnessGoal {
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let mut from_carried_types = true;
    for short in kb.type_params_of_sort(spec_sort) {
        if sort_param_is_effect_row(kb, spec_sort, &short) {
            continue;
        }
        if bindings
            .iter()
            .any(|(k, _)| kb.local_name_of(*k) == short.as_str())
        {
            continue;
        }
        // `type_params_of_sort` just listed this name, so the qualified symbol is
        // expected to resolve; a miss leaves the element ABSENT, which is exactly the
        // pre-ticket reading, and is the same `continue` the sibling goal producer
        // [`sort_goal_from_subst`] takes on the same lookup. Not made loud here because
        // that would be a NEW refusal on a shape neither producer has ever seen fail —
        // the two must keep answering one way.
        let Some(qualified) = kb.try_resolve_symbol(&format!("{spec_qn}.{short}")) else {
            continue;
        };
        // The same key spelling the pinned loop uses, so a wildcard and a pinned binding
        // are keyed alike — [`spec_param_key`], reached with the qualified symbol this
        // arm has already proved resolves.
        let key = spec_param_key(kb, &spec_qn, &short, qualified);
        // REACHING HERE IS ITSELF THE TIE VERDICT, so it is set ONCE rather than in each
        // arm below. This tail fills an element the producer above did not pin — from the
        // bracket or from a wildcard — and NEITHER is a carried type, which is the whole
        // of what [`WitnessGoal::from_carried_types`] asks. Set after the three `continue`s
        // above, which leave their elements ABSENT and are not this tail filling anything.
        from_carried_types = false;
        // WI-20260913-J38VE — THE AUTHOR'S OWN BINDING BEATS A MINTED WILDCARD, and the
        // wildcard's justification is exactly why: it stands in for an element NOBODY
        // NAMED. Where the bracket names one, there is nothing to stand in for — and
        // minting anyway is not neutral, because a wildcard is REFUSED against a
        // provider's concrete binding (`Red provides Sp[C = Red, P = Int64]`), so the
        // synthesis actively DESTROYED the one fact that could have selected a row. That
        // is not a corner: it is every spec with a second element, since a spec op names
        // only the carrier and the shared tail therefore wildcards all the rest.
        if let Some(tid) = written_element(kb, written, &short) {
            bindings.push((key, tid));
            continue;
        }
        // The spec's OWN parameter symbol as the value — `is_type_param_value`'s
        // wildcard. A `requires` clause holds an element its author did not pin as no
        // binding (WI-20261020-DNX0E); this goal is a witness's, read by its own readers.
        let wildcard = Value::term(kb.alloc(Term::Ref(qualified)));
        bindings.push((key, wildcard));
    }
    WitnessGoal {
        goal: SortGoal {
            spec_sort,
            bindings,
            carrier,
            left_open: SmallVec::new(),
        },
        from_carried_types,
    }
}

/// WI-20260913-J38VE — the written bracket's value for one spec element, as a goal term,
/// or `None` when the bracket says nothing DISCRIMINATING about it and the caller must
/// mint its wildcard instead.
///
/// BY LOCAL NAME, which is how every other reader of a spec-parameter key asks: the
/// bracket's keys come off the stored instance and the caller's `short` off
/// `type_params_of_sort`, and [`spec_param_key`] exists precisely because the two can be
/// different `Symbol`s for one parameter.
///
/// A POSITIVE TEST, not a list of exclusions: only a NAMED TYPE — a sort, or a sort
/// applied to arguments — can pin an element, and everything else takes the mint path.
/// Written that way round because the values a bracket can carry are a growing set
/// ([`TypeExtractor`] has nine variants) and a new one must default to the PRE-TICKET
/// behaviour, not to being pinned as though it were a type.
///
/// THE WHOLE WRITTEN TYPE, ON THE CARRIER IT RIDES, and not its sort head: a goal takes a
/// type that holds a value as it takes a term. Reduced to the bare SORT HEAD, arguments
/// discarded — which is what a written binding, always a `Value::Node`, once got —
/// `Box[E = Leaf]` became `Box`, which both failed to match a provider's applied binding AND
/// matched one it should not: `require[Sp[P = Box[E = Other]]]` selected the `Box[E = Leaf]`
/// row. Found by `/code-review` on WI-20260913-J38VE's own diff; driven by
/// `wi_j38ve…::an_applied_written_element_pins_what_the_author_actually_wrote`. (It was
/// then lowered to a term, while a goal's bindings were `TermId`s.)
///
/// THE CARRIER SITE READS THE WHOLE TYPE TOO: the type a runtime value carries, in
/// [`anchor_sort_goal`] and [`witness_sort_goal`].
///
/// The two shapes that would otherwise be silently wrong, named so the test is read as
/// deliberate rather than incidental:
///
///  * A PROJECTION (`Desc[T = p.E]`) is not a type — it names WHICH carried type to look
///    at. Pinning `p.E` itself would put a projection in the goal where a sort belongs, and
///    no provider head matches that.
///  * A value naming a TYPE PARAMETER is the wildcard SPELLED OUT (`requires
///    Spec[Element = Element]`, WI-507's leniency) — a `SortRef`, so the positive test
///    admits it and [`is_type_param_value`] is what turns it away. Taking the mint path
///    is not merely equivalent in the goal: it is what leaves
///    [`WitnessGoal::from_carried_types`] cleared, and a pin that set it would turn a
///    legal program's ambiguity into a debug abort.
///
/// NEITHER EXCLUSION IS DRIVEN TO A DIFFERENT ANSWER, and that is stated rather than
/// implied by a test name. MEASURED 2026-09-13: a projected element reaches here only
/// where the producer above did not already pin it, and every spelling of that — a
/// projection at a NON-carrier element of a two-parameter spec, on both the anchor and
/// the witness route — is REFUSED AT LOAD first ("head bound(s) — Box — provide no
/// `Sp`"), because a projection needs a typed head root and a typed head takes the anchor
/// route. A written type-parameter name is DROPPED upstream by WI-20260909-51W18's rule
/// (`require[Cap[P = P]]` stores no binding at all), and a head-introduced type variable
/// resolves to its GUARD-GIVEN BOUND (`T = Desc`, not a parameter reference —
/// `wi_51w18…::a_head_introduced_type_variable_resolves_inside_the_bracket`). So both
/// lines are written for the value they carry if those upstream rules move, and a
/// back-out of either changes no row today.
fn written_element(
    kb: &mut KnowledgeBase,
    written: &[(Symbol, Value)],
    short: &str,
) -> Option<Value> {
    let value = written
        .iter()
        .find(|(k, _)| kb.local_name_of(*k) == short)?
        .1
        .clone();
    if !matches!(
        extract_type(kb, &value),
        TypeExtractor::SortRef(_) | TypeExtractor::Parameterized { .. }
    ) {
        return None;
    }
    // As written, on the carrier it rides: a goal takes a type that holds a value as it
    // takes a term.
    if is_type_param_view(kb, &value) {
        return None;
    }
    Some(value)
}

/// WI-20260830-X9PB4 — [`witness_sort_goal`]'s answer, and WHETHER EVERY ELEMENT OF IT
/// CAME OFF A CARRIED TYPE.
///
/// The flag exists because one downstream verdict turns on it and nothing else can
/// recover it. `fetch_dictionary` maps a resolution TIE to
/// [`FindDictFetch::Defect`] — "overlap was typing/load's to refuse, so reaching this
/// means the coherence machinery let one through", loud in debug. That reading holds
/// only while the goal is decided ENTIRELY by the carried types the resolver read: a tie
/// then really is two providers claiming one carried type. A goal carrying an element
/// from any OTHER source is not decided entirely by them — two providers may tie for a
/// reason the call never constrained, which is no defect at all — so that tie is
/// [`FindDictFetch::Undecided`] instead, and the call delays.
///
/// MEASURED, and it is a regression X9PB4 introduced and then closed rather
/// than a hypothetical: `Carrier provides MidA` + `Carrier provides MidB`, each
/// `provides Spec[C = Mid?, Note = <its own N>]`, made
/// `require[Spec[C]], Spec.probe(carrier(), ?r)` fire
/// `debug_assert!(false, "find_dictionary: two providers answer …")` — an abort in
/// every debug build, on a program with no overlap. With the wildcard loop backed out
/// the same program answered ONE INDEFINITE solution. Driven by
/// `wi_x9pb4_require_dictionary_element_test::a_tie_on_a_synthesized_element_delays_
/// rather_than_reporting_a_defect`.
///
/// WI-20260913-J38VE — AND A WRITTEN ELEMENT CLEARS IT TOO, which is the same regression
/// one source over and was MEASURED on the very fixture above. Spell the element the
/// author had left to the wildcard — `require[Spec[C = Carrier, Note = Int64]]` — and a
/// first cut that kept the flag SET aborted:
/// `find_dictionary: two providers answer `Spec[C = Carrier, Note = Int64]` at run time:
/// MidA, MidB`. Note that the tie is on `C` and has nothing to do with `Note`: pinning an
/// element does not make an unrelated tie into overlap, and the flag is deliberately the
/// COARSE question ("did anything but a carried type decide this goal") rather than an
/// attribution of the tie. Driven by
/// `wi_j38ve_written_bracket_fetch_test::a_tie_a_written_element_does_not_cause_stays_a_
/// delay`, whose control is the same program at the bare spelling.
pub(super) struct WitnessGoal {
    pub(super) goal: SortGoal,
    /// True iff EVERY element of this goal was read off a CARRIED TYPE — the witness
    /// call's argument types, or the anchor's head binding. False as soon as one element
    /// came from anywhere else: a minted wildcard, or (WI-20260913-J38VE) the author's
    /// written bracket.
    from_carried_types: bool,
}

/// WI-1040 — a resolved provider tree as the dictionary.
///
/// THE ONE PRODUCER, for both sides of the crossing (WI-1045). The eval side had
/// its own copy of this walk (`Interpreter::port_resolved_tree`) that differed
/// only in building an arena handle; with one representation there is nothing to
/// differ in, so that copy now delegates here and the two crossings cannot spell
/// one tree two ways.
///
/// Built in WI-1019's shape: the sub-dictionaries are POSITIONAL children (slot `k`
/// is the k-th entry of the WI-857 dictionary layout, so the order is the identity)
/// and the impl carrier is the one named child. A resolved tree holds no absence
/// (WI-20260925-4ZZKZ), and a value-only route refuses the call it cannot build one for
/// (`BridgeRequirements::Refused`, WI-20261216-N0XG2).
///
/// `Err(Unbuildable)` when the tree names a caller slot — `FromScope` cannot arise from the
/// empty-scope resolution this is called on, and answering so rather than inventing a slot name
/// keeps that true — or when the KB has no `anthill.realization.runtime.Dictionary` to name;
/// `Err(Refused)` where a provider in it gives an operation of its spec no single implementation
/// (WI-20261216-P0R3N): the dictionary would hold one of each, so none is built.
pub(crate) fn dictionary_of_tree(
    kb: &mut KnowledgeBase,
    tree: &ResolvedRequiresNode,
) -> Result<Dictionary, TreeDictionaryMiss> {
    // WI-865: `&mut`, because the marker is now minted PER ABSENCE — the one thing a
    // single hoisted marker symbol could not express. Same walk, same shape; the
    // symbol in a marker slot is the one `emit_tree_as_projection` mints for the same
    // node, so the two producers still spell one tree one way.
    // Each part is built once and shared ([`ResolvedRequiresNode::part_key`]).
    fn build(
        kb: &mut KnowledgeBase,
        tree: &ResolvedRequiresNode,
        built: &mut HashMap<(Symbol, *const ResolvedRequiresNode), Dictionary>,
    ) -> Result<Dictionary, TreeDictionaryMiss> {
        let key = tree.part_key();
        if let Some(done) = key.and_then(|key| built.get(&key)) {
            return Ok(done.clone());
        }
        let at = dictionary_application_view(kb, tree);
        // WI-20261216-P0R3N — what the dictionary runs, chosen here.
        let provider = tree.impl_sort().ok_or(TreeDictionaryMiss::Unbuildable)?;
        let ops = dictionary_operations(kb, provider, tree.spec_sort(), at)
            .map_err(|(op, why)| TreeDictionaryMiss::Refused { op, why })?;
        let (impl_sort, subs, labels): (Symbol, Vec<Dictionary>, Option<&[Symbol]>) = match tree {
            ResolvedRequiresNode::Leaf { impl_sort, .. } => (*impl_sort, Vec::new(), None),
            ResolvedRequiresNode::Conditional {
                impl_sort,
                sub_resolutions,
                labels,
                ..
            } => (
                *impl_sort,
                sub_resolutions
                    .iter()
                    .map(|s| build(kb, s, built))
                    .collect::<Result<Vec<_>, _>>()?,
                labels.as_deref(),
            ),
            ResolvedRequiresNode::FromScope { .. } => return Err(TreeDictionaryMiss::Unbuildable),
        };
        let dict = Dictionary::build_at(kb, impl_sort, subs, labels, at, ops).ok_or(TreeDictionaryMiss::Unbuildable)?;
        if let Some(key) = key {
            built.insert(key, dict.clone());
        }
        Ok(dict)
    }
    build(kb, tree, &mut HashMap::new())
}

/// Why [`dictionary_of_tree`] builds no dictionary.
pub(crate) enum TreeDictionaryMiss {
    /// The tree names a caller slot, or the knowledge base never loaded the runtime `Dictionary`.
    Unbuildable,
    /// A provider in the tree gives the operation `op` of its spec no single implementation
    /// (WI-20261216-P0R3N): a dictionary holds one of each of its operations.
    Refused { op: Symbol, why: UnsuppliedDispatch },
}

impl TreeDictionaryMiss {
    /// The refusal as the load would say it, where the miss is one.
    pub(crate) fn refusal(&self, kb: &KnowledgeBase) -> Option<String> {
        match self {
            TreeDictionaryMiss::Unbuildable => None,
            TreeDictionaryMiss::Refused { op, why } => Some(why.clone().type_error(*op, None, None).format(kb)),
        }
    }
}

/// How [`typed_pattern_bounds_hold`] reads a bound whose variable the match left UNFILLED: a
/// variable only the equation's right side writes, which its guard fills (`pick(?x) <=> w(?y:
/// ?t) :- src(?y)`'s `?y`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnfilledBound {
    /// Undecided, so the equation does not apply. The typer's reading at load, where the guard's
    /// witness is not known: a call of an operation with no body that only such an equation would
    /// rewrite is refused there (user, 2026-12-05).
    Decline,
    /// Set aside until the guard fills the variable (user, 2026-12-05: "Y is unfilled - delay"),
    /// the resolver's reading. The answer says whether one was set aside; the resolver then reads
    /// the bounds again, under [`Self::Decline`], on what the guard bound.
    Delay,
}

/// WI-582 — the resolver-side firing guard for EXPLICIT typed rule patterns
/// (`?x: T`), under the carrier-neutral one-way `match_view` firing (simp
/// rewriter convergence). `match_view_oneway` binds each opened rule global
/// (`fresh[db_index]`) directly to the redex child it matched, so the bound for
/// DeBruijn slot `db_index` is checked against `msubst[fresh[db_index]]` (its
/// CARRIED type via `value_type_term`, WI-578) — no synthetic-`u32::MAX - n`
/// decode. Three-valued (WI-067): a VARIABLE on either side suspends (don't fire);
/// a refuted conformance skips; empty bounds (an untyped rule) trivially hold. A bound
/// whose variable the match left unfilled, and a requirement at it, are read as
/// `unfilled` says; the `bool` is whether one was set aside ([`UnfilledBound::Delay`]).
pub(crate) fn typed_pattern_bounds_hold(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    msubst: &Substitution,
    fresh: &[VarId],
    unfilled: UnfilledBound,
) -> Option<(Substitution, bool)> {
    let bounds = kb.rule_type_bounds(rid).to_vec();
    if bounds.is_empty() {
        return Some((msubst.clone(), false));
    }
    kb.open_rule_provider_requirements(rid, fresh);
    let mut check = msubst.clone();
    // 077 S3.5e — the types the law's own typing fixed for its bounds' variables
    // ([`record_fixed_bound_types`]): a variable only the right side writes reads its type here,
    // and its guard's witness is then checked at it, where its type was read off the witness.
    for (slot, ty) in kb.rule_fixed_bound_types(rid).to_vec() {
        let Some(&g) = fresh.get(slot as usize) else {
            return None; // no opened global for the slot → cannot decide
        };
        if check.resolve_as_value(g).is_none() {
            check.bind_value(kb, g, Value::term(ty));
        }
    }
    let mut delayed = false;
    for (db_index, stored) in bounds {
        let Some(&gvid) = fresh.get(db_index as usize) else {
            return None; // no opened global for the bound slot → cannot decide
        };
        let Some(matched) = check.resolve_as_value(gvid).cloned() else {
            // The match did not fill it: a variable only the right side writes.
            match unfilled {
                UnfilledBound::Decline => return None,
                UnfilledBound::Delay => {
                    delayed = true;
                    continue;
                }
            }
        };
        // WI-20260911-5G28A — OPEN THE BOUND against the same `fresh` globals the head
        // was opened with. A bound's own type variables are frame slots since this
        // ticket and the stored term is De Bruijn-closed, so reading it raw would ask
        // `types_compatible` about a `DeBruijn(k)` — a variable, hence a permanent
        // `Suspend`, hence a rewrite that never fires. A var-free bound (every bound the
        // rewrite route carries in the corpus) opens to itself.
        let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, &stored, fresh);
        // COLLAPSE, deliberately: a rewrite has two outcomes, so `Suspend` and
        // `Refuted` are both "don't fire" here. The goal reader (WI-742) keeps
        // them apart — that is the whole reason the decision is factored out.
        let bound = walk_type_deep_value(kb, &check, &opened);
        // 077 S3.5e (question 2 (a); taken by default 22) — THE TYPER'S TYPE, never one read off
        // a value: a part of the redex binds the bound's variables at the type the typer stamped
        // on it, at load and in a term `kb.simplify` typed (S3.5c). A value no typing reached —
        // a raw term handed to `kb.apply_eq_rules`, a value a goal is bound to at run time —
        // binds none, and the equation is not applied to it. Checking such a value at a bound
        // with no variable left in it reads nothing, and stays.
        let stamped = matches!(&matched, Value::Node(occ) if occ.inferred_type().is_some());
        match pin_bound_from_value(kb, &check, &matched, &bound) {
            TypeBoundPin::Pinned { pin } => {
                if !stamped && pin.iter().any(|(_, value)| !kb.value_is_unbound_var(value)) {
                    return None;
                }
                for (&v, value) in pin.iter() {
                    check.bind_value(kb, v, value.clone());
                }
                if check.is_contradiction() {
                    return None;
                }
            }
            TypeBoundPin::NotApplicable => {
                if type_bound_verdict_view(kb, &check, &matched, &bound) != TypeBoundVerdict::Holds
                {
                    return None;
                }
            }
            TypeBoundPin::Refuted | TypeBoundPin::Blocked => return None,
        }
    }
    for r in kb.rule_provider_requirements(rid).to_vec() {
        let Some(carrier) = check.resolve_as_value(fresh[r.carrier as usize]).cloned() else {
            // At the type of a variable the match did not fill: read as its bound is.
            match unfilled {
                UnfilledBound::Decline => return None,
                UnfilledBound::Delay => {
                    delayed = true;
                    continue;
                }
            }
        };
        let instance = kb.term_from_debruijn(r.instance, fresh);
        let instance = walk_type_deep_value(kb, &check, &Value::term(instance));
        let FindDictFetch::Fetched(dictionary) =
            fetch_dictionary_from_type(kb, &check, &instance, &carrier, DefaultRung::Consult, None)
        else {
            return None;
        };
        let dictionary = dictionary.into_stored(kb);
        check.bind_value(kb, fresh[r.dictionary as usize], dictionary);
        if check.is_contradiction() {
            return None;
        }
    }
    Some((check, delayed))
}

/// 077 S3.5e — record, on rule `rid`, the types its clause's typing fixed for the type variables of
/// its typed bounds ([`KnowledgeBase::rule_fixed_bound_types`]): each typed variable `var_types`
/// gives a type with no variable in it is unified with its bound, and each frame slot that unifies
/// to such a type is recorded. `pick(?x) <=> w(?y: ?t) :- src(?y)` types `?y` at `Int64`, by
/// `src`'s column, so its `?t` is `Int64`: the rewriter reads it there, where it read it off the
/// guard's witness. A slot the typing leaves open — the law's own type parameter, a part of the
/// redex's type — is not recorded, and is the redex's ([`typed_pattern_bounds_hold`]).
pub(crate) fn record_fixed_bound_types(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    var_types: &std::collections::HashMap<u32, Value>,
) {
    let bounds = kb.rule_type_bounds(rid).to_vec();
    if bounds.is_empty() {
        return;
    }
    let name = kb.intern("fixed");
    let fresh: Vec<VarId> = (0..kb.rule_globals(rid).len()).map(|_| kb.fresh_var(name)).collect();
    let mut pin = Substitution::new();
    for (d, stored) in bounds {
        let Some(ty) = var_types.get(&d) else { continue };
        if type_mentions_flex_var(kb, ty) {
            continue;
        }
        let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, &stored, &fresh);
        let bound = walk_type_deep_value(kb, &pin, &opened);
        // A typing at odds with its bound is the typer's refusal, made where the clause is typed.
        let _ = pin_type_vars(kb, &mut pin, ty, &bound);
    }
    let fixed: Vec<(u32, TermId)> = fresh
        .iter()
        .enumerate()
        .filter_map(|(slot, &g)| {
            let ty = walk_type_deep_value(kb, &pin, &pin.resolve_as_value(g)?.clone());
            if type_mentions_flex_var(kb, &ty) {
                return None;
            }
            let ty = crate::kb::node_occurrence::value_to_term(kb, &ty)
                .expect("a type the typing fixed is a type, which has a term");
            Some((slot as u32, ty))
        })
        .collect();
    kb.set_rule_fixed_bound_types(rid, fixed);
}

/// WI-742 — the three-valued answer to "does this value's CARRIED type satisfy
/// this declared bound", the one decision behind both readings of a `?x: T`
/// annotation: WI-582's rewrite guard ([`typed_pattern_bounds_hold`], which
/// collapses suspension to no match) and proposal 060 §2's generated `domain(?x, T)` body
/// goal (which needs all three).
///
/// ONE PREDICATE, TWO READERS — not two implementations. The equational and
/// relational readings of the annotation must agree on what it MEANS
/// (`kernel-language.md` §5.3: "the same carried-type decision when `?x` is
/// bound"); a second copy of these four steps is a copy that drifts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TypeBoundVerdict {
    /// The carried type conforms — keep the binding / fire.
    Holds,
    /// The carried type is determined and does NOT conform — fail this binding.
    Refuted,
    /// Undecidable HERE, not false: one of the two sides is a VARIABLE, so the
    /// relation would answer about everything rather than about this pair. Never
    /// NAF-decided (WI-067) — the rewrite reader declines to fire, the goal reader
    /// suspends and is re-asked by rotation.
    ///
    /// It used to mean "or the bound is not nominal" as well, which is a much wider
    /// set and the wrong one: an arrow or a tuple is a fully determined type that
    /// [`types_compatible`] has an arm for, so withholding on it left rows the guard
    /// exists to reject standing as conditional answers. See [`type_bound_verdict`].
    Blocked,
}

/// [`TypeBoundVerdict`] for one `(value, declared bound)` pair.
///
/// The carried type is [`value_type_term`] (WI-578) — the value's full stored
/// type term, never collapsed to a head symbol. Conformance is the ordinary
/// [`types_compatible`], which is subsort for a nominal sort bound and explicit obligations
/// for a spec bound; both read load-built relations, so this performs no typing
/// operation in the staging sense (proposal 060's rule).
///
/// WI-20260908-PW9A0 — `domain` RESTRICTS, so the only thing that withholds a verdict
/// is an under-determined SIDE, never a merely non-nominal one. Both guards used to ask
/// `sort_functor_of_view(..).is_none()`, inherited from WI-582 where this returned
/// `bool` for a rewrite and both were `return false` — "don't fire", the safe answer for
/// anything undecided, which loses nothing in a rewrite. WI-742 relabelled them
/// `Suspend` without re-deriving them, and as a GOAL verdict that is a different and
/// stronger claim. MEASURED on a ground fixture with nothing undetermined anywhere: a
/// clause `g(?a: (Int64) -> Int64, ?b)` over two rows of concrete lists returned BOTH as
/// conditional answers — value bound, its type known, the bound known, and no verdict —
/// where the arrow arm of [`types_compatible`] refutes both outright. The `named_tuple`
/// arm is the same story, and its holding direction now works too: a `(x: Int64)` bound
/// keeps a `(x: 1)` row, drops a `(x: true)` one, and drops a list.
///
/// BOTH SIDES, not just the bound. Narrowing only the bound would fix the refutations
/// and leave the one case that should HOLD still suspended: the value side's guard
/// demands a nominal CARRIED type, so an actual function value against an arrow bound
/// would never be admitted.
pub(crate) fn type_bound_verdict(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Value,
    bound_tid: TermId,
) -> TypeBoundVerdict {
    type_bound_verdict_view(kb, subst, value, &Value::term(bound_tid))
}

/// WI-743 — [`type_bound_verdict`] over a bound READ THROUGH THE VIEW rather than
/// handed in as a `TermId`.
///
/// The `TermId` front is right for WI-742's generated guard, whose bound IS an interned
/// term the loader resolved and the typer spliced. It is wrong for a type that arrives
/// as an ordinary GOAL ARGUMENT — a source-written `domain(?x, T)`, or (WI-743's case,
/// retired by WI-20260925-SHED7) a type bound by unifying the caller's `List[T = String]`
/// against a derived clause's `List[T = ?T]` — which rides whatever carrier produced it.
/// MEASURED: demanding `Value::Term` there reported a malformed-goal Error on
/// `rule text(?w: List[T = String]) :- ?w <=> ["ab"]` — the element type arrived as a
/// `Value::Node` occurrence and the row came back conditional instead of definite.
///
/// `Value` AND NOT A GENERIC `TermView`, which is what an earlier draft took and what
/// `/code-review` caught: making it generic forced [`type_is_undetermined`] generic too,
/// which replaced its `Value::Term` carrier match with `as_bind_value` — and that
/// UNWRAPS A SPLICED NODE to its interned term and walks it, so a type the predicate
/// used to call determined became undetermined and a definite row became conditional.
/// A `Value` is already a `TermView`, so the leaf arm's carrier reaches
/// `types_compatible` with no change to what either predicate decides.
pub(crate) fn type_bound_verdict_view(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Value,
    bound: &Value,
) -> TypeBoundVerdict {
    // Proposal 077.1 stage 3 — a reflect type takes at run time what its slot takes at load
    // ([`reflect_slot_admits`]): a NAME is a `Symbol`, though the term of a constructor's name is
    // its nullary instance too. MEASURED before (2026-12-29): over `EntityInfo(name: ?n)`, a rule
    // whose column is written `?x: Symbol` answered nothing for `red`, read as a `Colour`.
    let is_name = matches!(
        value.head(kb),
        ViewHead::Ident(_) | ViewHead::Functor { pos_arity: 0, named_arity: 0, .. }
    );
    // So with an occurrence, which a goal quotes at a column typed `NodeOccurrence` (`probe(42)`):
    // its stamped type is what it stands for, `Int64`.
    let is_occurrence = matches!(value, Value::Node(_)) && is_occurrence_type(kb, bound);
    // And with a TYPE written as data, a `Type` (kernel-language.md §4.4): read as a term, a
    // sort's name is no value of any sort.
    let is_type = matches!(type_head(kb, bound), TypeHead::SortRef(s)
        if kb.qualified_name_of(s) == "anthill.prelude.Type")
        && is_type_written_as_data(kb, value);
    if is_occurrence || is_type || reflect_slot_admits(kb, bound, is_name) {
        return TypeBoundVerdict::Holds;
    }
    let ty = value_type_term(kb, subst, value);
    // WI-20260908-PW9A0 — SUSPEND IS FOR AN UNDER-DETERMINED SIDE, NOT FOR A NON-NOMINAL
    // ONE, and either side may be the undetermined one. `domain` RESTRICTS: where both
    // sides are determined types there is a verdict, and withholding one leaves a row
    // the guard was written to reject standing as a conditional answer.
    if type_is_undetermined(kb, &ty) || type_is_undetermined(kb, bound) {
        return TypeBoundVerdict::Blocked; // WI-067 — never NAF-decide an open variable
    }
    // A spec over a parameter in a stored bound is the requirement a head wrote through
    // its member (`?x: Summable.T`) or a type variable: the matched value's sort provides
    // it. The spec written as the variable's type is refused at load
    // ([`check_rule_sort_uses`]), so no bound holds one as a type.
    let holds = types_compatible(kb, &mut Substitution::new(), &ty, bound);
    if holds {
        TypeBoundVerdict::Holds
    } else {
        TypeBoundVerdict::Refuted
    }
}

/// WI-20260911-5G28A — what a `domain` goal can say about a bound that MENTIONS A TYPE
/// VARIABLE, read in mode **(in, out)**: the value is the INPUT and the type is the
/// OUTPUT, because a value's type is FUNCTIONALLY DETERMINED by the value
/// ([`value_type_term`], WI-578).
///
/// WHY THIS EXISTS. A bound like `List[T = ?t]` reaches [`type_bound_verdict`] with a
/// free `?t`, and that predicate's whole rule (WI-067, WI-20260908-PW9A0) is that an
/// open variable never gets a verdict — so it SUSPENDS, for good, whatever the value is.
/// MEASURED on b43d9670: `my_rule([1, 2], ?r)` answered `?r = [1, 2]` as a CONDITIONAL,
/// carrying `domain([1, 2], List(T: ?t))` twice as an undischarged residual. The value
/// was ground, its type was `List[T = Int64]`, and nothing read it — the bound PARKED
/// instead of deciding.
///
/// AND IT IS A PIN, NOT A VERDICT, which is why it is a separate answer rather than a
/// fourth `TypeBoundVerdict`. WI-067's rule is intact: nothing here decides an open
/// variable. It INSTANTIATES one, from the only thing that can determine it, and then
/// ordinary conformance applies to the instantiated pair. The alternative — letting the
/// goal enumerate the free type over every derived domain — opens one choice point per
/// sort in the KB and was measured at WT8WG item 7 as 20 rows for a `nest` clause whose
/// body binds its variable outright and can have at most ONE answer.
///
/// 077 S3.5e — WHAT A CALLER BINDS OF THE PIN is the caller's: the resolver's two readers (the
/// `domain` builtin and the typed-head `apply_domain`) take the answer as a VERDICT at some
/// instance and bind only its joins; the rewriter binds it for a value the typer stamped
/// ([`typed_pattern_bounds_hold`]). The (in, out) reading above is this function's.
pub(crate) enum TypeBoundPin {
    /// The bound mentions no type variable — this reading does not apply, and the
    /// ordinary [`type_bound_verdict`] owns the pair.
    NotApplicable,
    /// The value is of the bound at the instance `pin` names. 077 S3.5e — the resolver's two
    /// readers take it as a VERDICT, the value of the bound at some instance, and keep of the
    /// pin only its joins ([`KnowledgeBase::type_variable_joins`]): no type read off a value is
    /// bound, and two columns of one head are tied by the type their citation passed (S3.5a).
    /// The rewriter binds it where the value is one the typer stamped
    /// ([`typed_pattern_bounds_hold`]).
    Pinned { pin: Substitution },
    /// The value's type is determined and cannot satisfy the bound under ANY pin
    /// (`[1, 2]` against `List[T = ?t]` where σ already holds `?t := String`).
    Refuted,
    /// The value's own type is not determined yet, so it cannot pin anything. Re-asked
    /// by rotation, exactly as [`TypeBoundVerdict::Blocked`] is.
    Blocked,
}

/// [`TypeBoundPin`] for one `(value, bound)` pair — the (in, out) read.
///
/// `unify_types`, not `types_compatible`: the point is to BIND, and the subtype relation
/// treats a variable as a wildcard and binds nothing. The σ handed back is fresh, so a
/// failed unification leaves the caller's own σ untouched (the discipline
/// `types_compatible`'s doc states for its threading callers).
pub(crate) fn pin_bound_from_value(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Value,
    bound: &Value,
) -> TypeBoundPin {
    pin_bound(kb, subst, value, bound, false)
}

/// WI-20260925-SHED7 — [`pin_bound_from_value`] for a value whose type is only PARTLY
/// determined: `[]` is a `List[?]`, `[?h]` too (proposal 060 §2.3, decided with the user).
///
/// The one difference is the gate. The value's type must have a HEAD — a value whose own
/// type is a variable still pins nothing and suspends — but its ARGUMENTS may be unknown,
/// and each unknown becomes a FRESH LOGIC VARIABLE in the pin rather than the reflect
/// `TypeVar` placeholder [`value_type_term`] writes for it. That is the whole point: the
/// placeholder is a wildcard no later binding can reach, while the variable is what a
/// second column pinned — `same(?a: T, ?b: T)` over `([?h], [red()])` read `T` as
/// `List[T = ?e]` off `?a` and `?b` bound `?e := Colour`, which resumed `?h`'s waiting
/// element fill. Since 077 S3.5e the reader keeps only the joins, and `T` is the type the
/// citation passed (S3.5a): `List[T = Colour]`, typed off `[red()]` where the query is typed.
///
/// Read by the typed-head `apply_domain` only. The conformance builtin keeps the closed
/// reading, where an open argument is a suspension, because it decides a VERDICT; this one
/// feeds a `fill`, and a `fill` that never reads the open argument (`[]`'s `nil` case) has a
/// definite answer.
pub(crate) fn pin_bound_from_value_open(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Value,
    bound: &Value,
) -> TypeBoundPin {
    pin_bound(kb, subst, value, bound, true)
}

/// The one body of [`pin_bound_from_value`] (`open: false`) and
/// [`pin_bound_from_value_open`] (`open: true`), which differ in how they read the value's
/// type — and, for the open reading, a bound σ has already pinned.
///
/// The bound is an actual type expression. Provider requirements belong to its
/// carrier variables and are checked explicitly, including nested occurrences;
/// no nominal spec is reinterpreted as its providers for this comparison.
fn pin_bound(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Value,
    bound: &Value,
    open: bool,
) -> TypeBoundPin {
    pin_bound_as_a_bound(kb, subst, value, bound, open)
}

fn pin_bound_as_a_bound(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Value,
    bound: &Value,
    open: bool,
) -> TypeBoundPin {
    if !type_mentions_flex_var(kb, bound) {
        return TypeBoundPin::NotApplicable;
    }
    // WALK THE BOUND THROUGH σ FIRST. A tie is only a tie if the SECOND column sees what
    // the FIRST pinned: `my_rule(?x: List[T = ?t], ?res: List[T = ?t])` checks `?x`,
    // binds `?t := Int64` into the caller's σ, and the `?res` goal must then read `?t`
    // as `Int64` and REFUTE a `["a"]` — not re-bind it to `String`.
    let bound = walk_type_deep_value(kb, subst, bound);
    let ty = if open {
        // PINNED ALREADY — by the guard in front of the body, or by a tie's other column:
        // nothing is left to read off the value, so the conformance is asked of its CLOSED
        // type, which interns nothing (an unknown part is the one `?_` placeholder,
        // compatible with anything), and the pin is empty. The common case: a typed head
        // with a variable in its bound whose value the guard could type.
        if !type_mentions_flex_var(kb, &bound) {
            let ty = value_type_term(kb, subst, value);
            return if types_compatible(kb, &mut Substitution::new(), &ty, &bound) {
                TypeBoundPin::Pinned {
                    pin: Substitution::new(),
                }
            } else {
                TypeBoundPin::Refuted
            };
        }
        // A PART THE VALUE DOES NOT CARRY IS THE BOUND'S. `err(error: 5)` says nothing of
        // `Result`'s `T`, so its open type is `Result[T = ?t, E = Int64]`, and against the
        // bound `Result[T = Int64, E = ?e]` the unknown `?t` met `Int64` as a type of its own
        // and the check refused the value — a typed head over a value its bound admits
        // answered nothing.
        value_type_open_with_unknowns(kb, subst, value)
            .map(|(ty, unknowns)| read_unknowns_from_bound(kb, &ty, &bound, &unknowns))
    } else {
        // THE VALUE'S OWN TYPE MUST BE DETERMINED, and this is the same question
        // [`type_bound_verdict_view`] asks of it — an under-determined input cannot pin an
        // output. Without it a value whose carried type is itself a variable would unify the
        // bound with a variable and call that a decision.
        Some(value_type_term(kb, subst, value)).filter(|ty| !type_is_undetermined(kb, ty))
    };
    let Some(ty) = ty else {
        return TypeBoundPin::Blocked;
    };
    // A carrier of the bound with provider requirements has them checked against the value's
    // type ([`carrier_requirements_hold`]), except one whose dictionary the clause was handed:
    // σ says which, so the pin reads through it there. Nowhere else, which keeps the common
    // bound's pin from copying σ.
    let mut pin = if kb.mentions_var(&bound, &|v| match v {
        Var::Global(g) => !kb.type_var_provider_requirements(g).is_empty(),
        _ => false,
    }) {
        Substitution::with_parent(subst.clone())
    } else {
        Substitution::new()
    };
    if pin_type_vars(kb, &mut pin, &ty, &bound) {
        TypeBoundPin::Pinned { pin }
    } else {
        TypeBoundPin::Refuted
    }
}

/// WI-20260925-SHED7 — `value`'s type with its unknowns OPEN — each a fresh logic variable —
/// or `None` while the type has no head (the value is itself unbound). `[]` reads as
/// `List[T = ?t]`: the type of a value whose element type nothing names yet.
pub(crate) fn value_type_open(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Value,
) -> Option<Value> {
    let ty = value_type_term(kb, subst, value);
    if !type_head_is_decidable(kb, &ty) {
        return None;
    }
    Some(open_type_placeholders(kb, &ty))
}

/// [`value_type_open`], and the fresh variables it put where the value's type is not known.
fn value_type_open_with_unknowns(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Value,
) -> Option<(Value, Vec<VarId>)> {
    let ty = value_type_term(kb, subst, value);
    if !type_head_is_decidable(kb, &ty) {
        return None;
    }
    let unknowns = std::cell::RefCell::new(Vec::new());
    let opened = match &ty {
        Value::Term { id, .. } => Value::term(open_term_placeholders(kb, *id, &unknowns)),
        other => other.clone(),
    };
    Some((opened, unknowns.into_inner()))
}

/// `ty` with each of its `unknowns` that stands opposite a part of `bound` with no variable in
/// it replaced by that part ([`pin_bound_as_a_bound`]). The bound is read through the view: it
/// is walked through the run's σ, so a part of it may be a value a query bound (a closure in a
/// value-in-type slot), which stands where it stood.
fn read_unknowns_from_bound(
    kb: &mut KnowledgeBase,
    ty: &Value,
    bound: &Value,
    unknowns: &[VarId],
) -> Value {
    if unknowns.is_empty() {
        return ty.clone();
    }
    // Unknowns are opened on a term only ([`value_type_open_with_unknowns`]), so a type that
    // has some is one.
    let Value::Term { id: t, .. } = ty else {
        unreachable!("a type with unknowns opened in it is a term: {ty:?}")
    };
    fn walk(kb: &mut KnowledgeBase, t: TermId, b: &Value, unknowns: &[VarId]) -> Value {
        match kb.get_term(t).clone() {
            Term::Var(Var::Global(v))
                if unknowns.contains(&v) && !type_mentions_flex_var(kb, b) =>
            {
                b.clone()
            }
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => {
                let ViewHead::Functor {
                    functor: bf,
                    pos_arity,
                    ..
                } = b.head(kb)
                else {
                    return Value::term(t);
                };
                if functor != bf || pos_args.len() != pos_arity {
                    return Value::term(t);
                }
                let pos: Vec<(TermId, Option<Value>)> = pos_args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| (a, b.pos_arg(kb, i).map(|x| view_item_value(&x))))
                    .collect();
                let named: Vec<(Symbol, TermId, Option<Value>)> = named_args
                    .iter()
                    .map(|&(k, a)| (k, a, b.named_arg(kb, k).map(|x| view_item_value(&x))))
                    .collect();
                let mut changed = false;
                let mut read = |kb: &mut KnowledgeBase, a: TermId, x: Option<Value>| match x {
                    Some(x) => {
                        let r = walk(kb, a, &x, unknowns);
                        changed |= !matches!(r, Value::Term { id, .. } if id == a);
                        r
                    }
                    None => Value::term(a),
                };
                let pos: Vec<Value> = pos.into_iter().map(|(a, x)| read(kb, a, x)).collect();
                let named: Vec<(Symbol, Value)> =
                    named.into_iter().map(|(k, a, x)| (k, read(kb, a, x))).collect();
                if changed {
                    kb.fn_value(functor, pos, named)
                } else {
                    Value::term(t)
                }
            }
            _ => Value::term(t),
        }
    }
    walk(kb, *t, bound, unknowns)
}

/// `ty` with every reflect `TypeVar` placeholder — [`value_type_term`]'s "not known" — replaced
/// by a fresh logic variable a later pin can bind. See [`pin_bound_from_value_open`].
pub(super) fn open_type_placeholders(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    match ty {
        Value::Term { id, .. } => Value::term(open_term_placeholders(
            kb,
            *id,
            &std::cell::RefCell::new(Vec::new()),
        )),
        other => other.clone(),
    }
}

fn open_term_placeholders(
    kb: &mut KnowledgeBase,
    t: TermId,
    unknowns: &std::cell::RefCell<Vec<VarId>>,
) -> TermId {
    rewrite_term_leaves(kb, t, &|kb, t| {
        matches!(type_head(kb, &Value::term(t)), TypeHead::TypeVar(_)).then(|| {
            let name = kb.intern("T");
            let vid = kb.fresh_var(name);
            unknowns.borrow_mut().push(vid);
            kb.alloc(Term::Var(Var::Global(vid)))
        })
    })
}

/// WI-20260911-5G28A — MATCH a determined type against a bound, binding the bound's type
/// VARIABLES to what stands opposite them. One-way, and that is the mode: the value's type
/// is the INPUT and the bound's variables the OUTPUTS.
///
/// NOT [`unify_types`], and the difference is a carrier. `unify_types` recognises a
/// variable through [`resolved_var`], whose occurrence arm reads a **`TypeNode::Var`** —
/// the carrier a TYPE occurrence uses. A source-written `domain(?x, List[T = ?e])` lowers
/// its bound as an ordinary **`Expr`** occurrence, so `?e` arrives as `Expr::Var(Global)`,
/// `resolved_var` answers `None`, and the structural arms compare a variable against
/// `Letter` and REFUSE. MEASURED: `rule varBound(?x) :- ?x <=> [a()], domain(?x,
/// List[T = ?e])` answered 0 rows — a refutation, where WI-067's rule is that an open
/// variable never gets a verdict, let alone that one. (WI-20260911-WT8WG hit the same
/// carrier from the other side and answered it with a DELAY; this reads it instead.)
///
/// So the variable test here is [`type_head`]'s own `FlexVar`, which is carrier-neutral by
/// construction — the same reader `view_has_type_variable` uses for the same shape — and
/// widening `resolved_var` is deliberately NOT the repair: that predicate answers for
/// every unifier in the typer, and an `Expr::Var` is a VALUE variable everywhere except a
/// type position. Here the position is a type by construction.
///
/// A SUBTREE WITH NO VARIABLE IN IT FALLS TO [`types_compatible`], so the parts the author
/// pinned keep the SUBTYPE relation they would have had; only the variable positions are
/// bound. A variable that is already pinned (an earlier column of the same tie) is CHECKED
/// against what stands opposite it rather than re-bound — that is what makes
/// `my_rule([1, 2], ["a"])` refute.
pub(super) fn pin_type_vars(
    kb: &mut KnowledgeBase,
    pin: &mut Substitution,
    ty: &Value,
    bound: &Value,
) -> bool {
    if let Some(vid) = bindable_type_var(kb, bound) {
        let ty_val = walk_type_deep_value(kb, pin, ty);
        if carrier_requirements_hold(kb, pin, vid, &ty_val) == TypeBoundVerdict::Refuted {
            return false;
        }
        return match pin.resolve_as_value(vid).cloned() {
            Some(prev) => types_compatible(kb, pin, &ty_val, &prev),
            None => bind_resolved(kb, pin, vid, ty_val),
        };
    }
    if !type_mentions_flex_var(kb, bound) {
        return types_compatible(kb, pin, ty, bound);
    }
    let (
        ViewHead::Functor {
            functor: bf,
            pos_arity: bp,
            named_arity: bn,
        },
        ViewHead::Functor {
            functor: tf,
            pos_arity: tp,
            named_arity: tn,
        },
    ) = (bound.head(kb), ty.head(kb))
    else {
        return false;
    };
    // SAME HEAD, SAME SHAPE — or this is not a PIN at all, and the question falls back to
    // the relation it would have had.
    //
    // THE FALLBACK IS NOT BELT-AND-BRACES, it is what keeps SUBTYPING (`/code-review` on
    // this ticket's first cut). The structural descent below is exact equality on the head
    // and the arities, where `type_bound_verdict_view` used `types_compatible` — which
    // honours `nothing`-is-bottom and nominal widening. Without the fallback, a value whose
    // type is a strict subtype with a different head, or `Nothing` (a body ending in
    // `Error.raise`), came back `Refuted` where it used to HOLD — and since
    // `expand_unwritten_type_params` now turns every bare `?x: List` into `List[T = ?t]`,
    // that narrowing would have reached bounds no author changed.
    //
    // NOTHING IS PINNED ON THAT PATH, which is the honest outcome: a subtype relation that
    // is not a structural match supplies no value for the variable, and inventing one would
    // be inventing an answer. `pin` is threaded in, so a partial bind made before the
    // mismatch can survive into the `types_compatible` call — that is the same
    // early-return-on-false discipline `types_compatible`'s own doc states for its
    // threading callers, and the caller discards σ on `false`.
    if bf != tf || bp != tp || bn != tn {
        // A SORT THAT REFINES THE BOUND'S pins it through the instance its `requires` clauses
        // give it, as a call's type argument is read (`unify_through_refinement`): `narrow(k:
        // 3)` under `sort Narrow requires Wide[W = Int64]` pins `Wide[W = ?w]`'s `?w` to
        // `Int64`. The subtype relation reads `?w` as a type of its own there, at an invariant
        // parameter, and refused the value.
        if unify_through_refinement(kb, pin, ty, tf, bound, bf) {
            return true;
        }
        return types_compatible(kb, pin, ty, bound);
    }
    for i in 0..bp {
        let (Some(b), Some(t)) = (bound.pos_arg(kb, i), ty.pos_arg(kb, i)) else {
            return types_compatible(kb, pin, ty, bound);
        };
        let (b, t) = (b.to_value(), t.to_value());
        if !pin_type_vars(kb, pin, &t, &b) {
            return false;
        }
    }
    // BY SHORT NAME, not by `Symbol` identity, and that is the neighbour's own rule:
    // `parameterized_compatible_view` matches a binding with
    // `short_name_of(kb.local_name_of(*p)) == short` for exactly this reason. The two sides
    // of a comparison reach their parameter keys through different resolutions — a rule's
    // stored bound and an operation parameter's filled slot both spell `T` and can carry
    // two `Symbol`s for it. MEASURED with raw-symbol lookup: the RIGID rows
    // (`op(x: List, y: List) -> List[T = x.T]`) fell out of the named loop on the very
    // first key, took the `types_compatible` fallback, and were refused at the column bind
    // — while the CONCRETE row, whose argument type came from the same place as its column
    // type, passed. Found by this ticket's own suite after `/code-review`'s fix landed.
    let ty_keys: Vec<Symbol> = ty.named_keys(kb);
    for key in bound.named_keys(kb) {
        let short = short_name_of(kb.local_name_of(key)).to_string();
        let t_key = ty_keys
            .iter()
            .copied()
            .find(|k| short_name_of(kb.local_name_of(*k)) == short);
        let (Some(b), Some(t)) = (
            bound.named_arg(kb, key),
            t_key.and_then(|k| ty.named_arg(kb, k)),
        ) else {
            return types_compatible(kb, pin, ty, bound);
        };
        let (b, t) = (b.to_value(), t.to_value());
        if !pin_type_vars(kb, pin, &t, &b) {
            return false;
        }
    }
    true
}

/// WI-20260908-PW9A0 — is this type a VARIABLE, the one thing
/// [`type_bound_verdict`] must withhold judgment on?
///
/// The predicate borrows [`types_compatible`]'s own: its `type_var` arm is a WILDCARD
/// returning `true`, so a variable on either side makes the relation say "compatible"
/// about everything, which is not a verdict. `FlexVar` is an open inference variable and
/// means the same; `Skolem` is included conservatively — a rigid variable has no arm
/// either, so deciding it would rest on the `_ => false` catch-all rather than on a rule.
///
/// EVERY OTHER SHAPE IS DETERMINED and gets a real answer: `arrow` and `named_tuple` have
/// their own subtyping arms, and a shape with no arm falls to `false`, which for a bound
/// the value does not satisfy is the RIGHT answer — the guard restricts.
pub(crate) fn type_is_undetermined(kb: &KnowledgeBase, ty: &Value) -> bool {
    if !type_head_is_decidable(kb, ty) {
        return true;
    }
    match ty {
        Value::Term { id, .. } => type_term_has_variable(kb, *id),
        // A `Value::Node` carrier is a value-in-type occurrence; its own head was
        // tested above and its children are occurrences rather than type terms, so
        // there is nothing further to walk here.
        _ => false,
    }
}

/// WI-20260908-PW9A0 — does this type's HEAD have a decision procedure in
/// [`types_compatible`] that means something for a `domain` guard?
///
/// AN ALLOWLIST, NOT A DENYLIST, and that is the whole design. The obvious spelling is
/// "withhold on the shapes that cannot be judged", which requires enumerating them —
/// and every shape left off that list silently acquires a VERDICT it never had. There
/// are seven such shapes here, `/code-review` found them one at a time, and each is a
/// different wrong answer: `nothing` is a subtype of everything, so it would HOLD
/// against every bound and fire every typed pattern on a value that cannot exist;
/// `expr_carried` / `rigid_type_projection` are rigid unknowns that `expr_carried_zeta`
/// actively REFUSES against a concrete type, silently dropping rows that should have
/// floundered loudly; `poly_type` is named in `type_dispatch_name_view` precisely so it
/// "must never MATCH `arrow`" — a deliberate non-answer, not a claim of non-conformance;
/// and `Error` is reserved for malformed user input (WI-391), where a quiet "does not
/// conform" is the silent skip this repo's rules forbid.
///
/// So the question is asked the other way round. The four shapes below are the ones a
/// bound is written in and `types_compatible` genuinely relates — nominal (`bare_sort_
/// compatible`, `parameterized_compatible_view`) and structural (`arrow_compatible_view`,
/// `named_tuple_compatible`). EVERYTHING ELSE SUSPENDS, which is exactly what it did
/// before this ticket, so the widening is confined to the two structural shapes it is
/// FOR — and those two have driven rows either way (hold, refute, and refute on a nested
/// field). A shape added to `TypeHead` later withholds by default and has to be admitted
/// deliberately, rather than picking up a verdict by omission.
fn type_head_is_decidable<V: TermView>(kb: &KnowledgeBase, ty: &V) -> bool {
    matches!(
        type_head(kb, ty),
        TypeHead::SortRef(_)
            | TypeHead::Parameterized { .. }
            | TypeHead::Arrow
            | TypeHead::NamedTuple
    )
}

/// WI-20260908-PW9A0 — [`type_is_undetermined`]'s recursion over a hash-consed type
/// term's ARGUMENTS.
///
/// NOT `KnowledgeBase::value_is_ground`, and the difference is the whole point:
/// groundness is a question about the TERM, determinacy is a question about the TYPE,
/// and a type variable is a perfectly GROUND term that denotes an unknown type.
/// MEASURED — for `f((x: ?y))` against a `(x: Int64)` bound the carried type is
/// `named_tuple(x: <type var>)`, and `value_is_ground` answers `true` for it, so routing
/// this question through that owner admitted exactly the row it was meant to withhold.
///
/// A type's arguments are its `Term::Fn` children on both spellings — a parameterized
/// type IS `Fn{base, named bindings}` (WI-361, there is no `parameterized(..)` wrapper),
/// a `named_tuple`'s fields and an `arrow`'s parts ride the same way — so one child walk
/// covers every shape rather than a per-shape list that a new form could fall out of.
fn type_term_has_variable(kb: &KnowledgeBase, t: TermId) -> bool {
    // [`is_type_variable`], NOT [`type_head_is_decidable`] — the two ask different
    // questions and this walk wants the second-order one. MEASURED by trying the
    // allowlist here: an ARROW's children include its EFFECTS ROW, which is not a shape
    // a bound is written in and so is not on the allowlist, so every arrow bound
    // withheld and the two rows this ticket exists to fix went back to suspending. What
    // a child must not be is a WILDCARD — the thing that makes `types_compatible` answer
    // `true` about everything — and that is a variable.
    term_any_subterm(kb, t, &|t, _| is_type_variable(kb, &TermIdView(t)))
}

/// named_tuple(fields: [...]) <: named_tuple(fields: [...])
/// Width subtyping: actual may have more fields than expected.
/// Depth subtyping: each expected field's type must be a supertype of actual's.
/// WI-342: the sole `named_tuple` subtyping, carrier-agnostic over [`TermView`].
/// NAME-KEYED width subtyping: every `expected` component must appear in
/// `actual` with a compatible type, and `actual`'s extras — dropped from
/// ANYWHERE — are not observed (WI-804). Order is not part of `<:`; the
/// order-PRESERVING scan is an interim holding permutation back until
/// destructuring binds by label, NOT a claim that `<:` is ordered. The
/// equal-arity variant, which lets a named-binder callback arrow's contravariant
/// param check accept a multi-param op's eta arrow, belongs to
/// [`arrow_params_compatible`] (WI-775) as [`TupleAlign::PARAM_LIST`].
pub(super) fn named_tuple_compatible<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    actual: &A,
    expected: &B,
) -> bool {
    named_tuple_compatible_as(kb, subst, actual, expected, TupleAlign::DATA)
}

/// [`named_tuple_compatible`] with the alignment stated explicitly — `PARAM_LIST`
/// only from [`arrow_params_compatible`], where the tuples are parameter lists.
fn named_tuple_compatible_as<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    actual: &A,
    expected: &B,
    mode: TupleAlign,
) -> bool {
    let actual_fields = named_tuple_fields(kb, actual);
    let expected_fields = named_tuple_fields(kb, expected);
    match align_named_tuple_slots(kb, &actual_fields, &expected_fields, mode) {
        Some(slots) => aligned_pairs(&slots, &actual_fields, &expected_fields)
            .all(|(act_type, exp_type)| types_compatible(kb, subst, act_type, exp_type)),
        None => false,
    }
}

/// WI-775: the subtyping twin of [`unify_arrow_params`] — a `<:` between two
/// arrow PARAMETER LISTS. WI-782: the alignment is POSITIONAL with equal arity
/// (no by-name rung), admitted when the names line up or one side carries the
/// synthetic `_1.._n` convention. See [`align_named_tuple_slots`].
///
/// Argument order is `sub <: super`, exactly as [`types_compatible`] takes it,
/// and this function does NOT perform the contravariant swap — the CALLER does,
/// passing the expected arrow's param list as `sub`. Hence the neutral names:
/// at the two arrow call sites `sub` is bound to the EXPECTED arrow's params.
/// Do not "fix" that by swapping the forwarded arguments; it would invert arrow
/// subtyping silently.
pub(super) fn arrow_params_compatible<A: TermView, B: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    sub: &A,
    sup: &B,
) -> bool {
    // WALKED, as [`unify_arrow_params`] walks: a slot holding a variable σ bound to a tuple is
    // that tuple, and read unwalked it would fall to `types_compatible`'s DATA relation — by
    // name, width-subtyping — which is the tuple match, not the parameter-list one. No count
    // selects the relation: every arrow is a `Function`, and a one-tuple parameter and the
    // list are one type (kernel-language §4.4).
    let (sub_w, sup_w) = (walk_view(kb, subst, sub), walk_view(kb, subst, sup));
    if both_named_tuples(kb, &sub_w, &sup_w) {
        return named_tuple_compatible_as(kb, subst, &sub_w, &sup_w, TupleAlign::PARAM_LIST);
    }
    types_compatible(kb, subst, &sub_w, &sup_w)
}

// ── Unified type checking ──────────────────────────────────────
