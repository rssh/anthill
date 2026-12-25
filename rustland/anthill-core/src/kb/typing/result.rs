//! `TypeResult` (a node's type plus its effects) and the type-value helpers the typer
//! builds results with: effect merging, arrow construction, deep resolution walks and
//! symbol substitution over carried types.

use super::*;

// ── TypeResult ─────────────────────────────────────────────────

/// Result of type_check: inferred type + updated env + collected effects.
/// Mirrors typing_pass_spec.anthill: `TypeResult(type: Type, env: TypingEnv, effects: List[Type])`
#[derive(Clone)]
pub struct TypeResult {
    /// WI-342 ty-slot migration: the inferred type is carrier-agnostic — a
    /// ground type rides as `Value::Term`, a denoted-bearing type (today: a
    /// lambda arrow carrying a `Modify[c]` effect) as `Value::Node`. The typer is
    /// now `Value`-native end-to-end: consumers read it through [`TermView`]
    /// (`Value: TermView`); no re-grounding bridge remains.
    pub ty: Value,
    pub env: TypingEnv,
    /// WI-342 effects-vertical: effect labels are carrier-agnostic `Value`
    /// (ground → `Value::Term`, denoted-bearing → `Value::Node`). Pre-E2 every
    /// label is `Value::Term` (behaviour-identical to the old `Vec<TermId>`).
    pub effects: Vec<Value>,
    /// WI-283: the (possibly-rewritten) occurrence this result describes.
    /// The typer is *tree-producing*: every result carries the node it
    /// is the type of, so a parent build-frame can reassemble itself
    /// from rewritten children and the [`TypeBuildFrame::Stamp`] frame
    /// can record the inferred type onto the *resulting* node. For a
    /// node that no `@[simp]` rule rewrites this is the input occurrence
    /// (identity); a firing frame replaces it with the synthesized RHS
    /// (`synthesized_expr`, with the input occ as its `from`).
    pub node: Rc<NodeOccurrence>,
}

impl TypeResult {
    /// Pure result — no effects. WI-342: takes a ground `TermId` (the common
    /// case) and wraps it `Value::Term`, so the ~14 ground producers are
    /// unchanged. A producer of a `Value`-carried type (the LambdaBody Node
    /// arrow) builds `TypeResult { ty: <Value>, .. }` directly.
    pub fn pure(ty: TermId, env: TypingEnv, node: Rc<NodeOccurrence>) -> Self {
        Self {
            ty: Value::term(ty),
            env,
            effects: Vec::new(),
            node,
        }
    }

    /// Pure result whose type is already carrier-agnostic (`Value`) — e.g. a
    /// var-ref whose bound type came from the `Value`-carried env (WI-341 Stage
    /// A). A `Value::Node` (denoted-bearing callback arrow) flows through
    /// unchanged.
    pub fn pure_value(ty: Value, env: TypingEnv, node: Rc<NodeOccurrence>) -> Self {
        Self {
            ty,
            env,
            effects: Vec::new(),
            node,
        }
    }
}

/// Extract the resource symbol named by an effect label, carrier-agnostically
/// (WI-361/WI-342). A `Modify[c]` label is a `parameterized` type whose binding
/// value carries the resource as `denoted(Ref(c))` → `Some(c)`; a bare effect
/// label (e.g. `ReadIO` = a `sort_ref`, no binding) has no resource → `None`.
/// One `extract_type` classification reads BOTH the ground `TermId` and the
/// `Value::Node` (denoted-bearing) forms — no `TermId`-specific twin. Effect
/// labels are well-formed `parameterized(base: sort_ref(Modify), …)` types
/// (`make_sort_ref` base) in production, so the base classifies cleanly.
pub(crate) fn extract_effect_resource_sym(kb: &KnowledgeBase, effect: &Value) -> Option<Symbol> {
    let TypeExtractor::Parameterized { bindings, .. } = extract_type(kb, effect) else {
        return None;
    };
    bindings
        .iter()
        .find_map(|(_, v)| effect_binding_resource(kb, v))
}

/// The resource sort a `Modify` binding value names — `denoted(Ref(c)) → c` —
/// read carrier-agnostically over [`TermView`] (one walk for the ground `TermId`
/// `denoted(value: Ref(c))` and the `Value::Node` `Denoted{Expr::Ref(c)}`
/// occurrence alike, no per-carrier branch): [`type_head`] classifies the
/// `denoted` wrapper and the inner `sort_ref` / bare `Ref(S)` for either carrier,
/// and `named_arg` reads the `value` child as a `ViewItem` (itself a `TermView`).
fn effect_binding_resource<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Symbol> {
    match type_head(kb, v) {
        TypeHead::Denoted => {
            let value_sym = kb.lookup_symbol("value")?;
            let inner = v.named_arg(kb, value_sym)?;
            match type_head(kb, &inner) {
                TypeHead::SortRef(s) => Some(s),
                _ => None,
            }
        }
        // Defensive: a non-`denoted` bare value names its sort directly.
        TypeHead::SortRef(s) => Some(s),
        _ => None,
    }
}

/// WI-342: place a carrier-agnostic type [`Value`] into a [`TypeChild`] slot of a
/// `Value::Node` occurrence being built — `Term` → `Ground`, `Node` → `Node`.
/// A scalar/`Var` type value is a typer bug (types are `Term`/`Node`); re-ground
/// it defensively so we don't panic.
/// WI-20260904-02ERR: [`value_to_type_child`] with the caller's provenance. A type
/// VARIABLE is the only child whose carrier is minted here rather than carried in, so it is
/// the only one whose span this decides; every other arm ignores it.
pub(crate) fn value_to_type_child_at(
    kb: &mut KnowledgeBase,
    v: &Value,
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> TypeChild {
    match v {
        Value::Var(var) => kb.type_var_child(*var, span, owner),
        other => value_to_type_child(kb, other),
    }
}

pub(super) fn value_to_type_child(kb: &mut KnowledgeBase, v: &Value) -> TypeChild {
    match v {
        Value::Term { id: t, .. } => TypeChild::Interned(*t),
        Value::Node(occ) => TypeChild::Node(Rc::clone(occ)),
        // WI-20260904-02ERR: a VARIABLE in a type slot is well-formed, not a typer bug.
        // WI-1079 admitted it at the READING end (`type_head`'s arm, and the `FlexVar` /
        // `Skolem` reflect forms) and never gave the BUILDING path the matching arm — so
        // this site called it "a typer bug" while `type_head` called the same form
        // "perfectly well-formed". `type_var_child` decides the carrier (see there: a
        // `DeBruijn` is still interned, a per-site `Global`/`Rigid` is not).
        //
        // THE SPAN COMES FROM THE CALLER when it has one — see [`value_to_type_child_at`],
        // which is what the container builders use. This bare entry point has none to
        // inherit, so it stamps `empty_span()`; `/code-review` found the earlier version
        // claiming producers called `type_var_child` directly when NONE did, which meant
        // every inferred var was stamped offset 0 of the FIRST LOADED SOURCE — a real file
        // position, in the prelude, that any diagnostic anchored on it would point at.
        Value::Var(v) => kb.type_var_child(*v, crate::kb::node_occurrence::empty_span(), None),
        other => {
            // WI-20260929-0RP29: an entity-carried type (σ's splice spine) takes the builders'
            // carrier.
            let why = match other {
                Value::Entity { .. } => match entity_type_on_builders(kb, other) {
                    Ok(t) => return value_to_type_child(kb, &t),
                    Err(why) => why,
                },
                _ => "not a type carrier".to_string(),
            };
            // Anything else — a scalar, or an entity spine that is no type — is a typer bug
            // here (types are `Term`/`Node`/`Var`, an entity converted), in every build.
            panic!("WI-342: non-type Value in a TypeChild slot ({why}): {other:?}")
        }
    }
}

/// WI-20260904-02ERR: does this type value force the OCCURRENCE carrier for its container?
///
/// Two forms cannot ride a hash-consed container. A `Value::Node` is the original one — a
/// `denoted` that cannot hash-cons. A `Value::Var` is the one this ticket added: a per-site
/// inference variable is unique to its site, so a container built over it is shareable with
/// NOTHING and interning it buys nothing while pinning a slot for ever.
///
/// THE GATE USED TO SPELL ONLY THE FIRST, and each builder's ground branch then read every
/// remaining field with `expect_term` — so a variable field walked into "expected a
/// hash-consed Value::Term, got Value::Var" rather than taking the carrier it needed.
/// MEASURED on `wi_50b2k_binder_inference_test`'s two nested/solved-arrow rows.
fn type_value_needs_occurrence(v: &Value) -> bool {
    matches!(v, Value::Node(_) | Value::Var(_))
}

/// WI-342: build `parameterized(base, bindings)` carrier-agnostically. When any
/// binding value is a `Value::Node` (e.g. a `List` whose element type is a
/// lambda-arrow carrying `Modify[c]`), mint a `Value::Node` via
/// [`KnowledgeBase::make_parameterized_occ`] so the poisoned child is CARRIED,
/// not re-grounded; otherwise the hash-consed [`KnowledgeBase::make_parameterized_type`].
/// `base` is the ground `sort_ref` (`List`/`Set`/…); `span`/`owner` stamp the new
/// occurrence when Node-carried. BOTH of the loader's type lowerings build here — a type
/// position (`Loader::parameterized_child`) and a clause's binding value
/// (`assemble_binding_value`, WI-20260924-F3FYJ) — so a binding and the same type written
/// in a signature take one carrier. (The type position kept a copy of this split until
/// WI-20260929-AAQT5; the two differed whenever an argument had no parameter to bind,
/// which the binding position carried in a `SortView` and the type position dropped.)
pub(crate) fn parameterized_value(
    kb: &mut KnowledgeBase,
    base: TermId,
    bindings: &[(Symbol, Value)],
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Value {
    // WI-470 scope: a parameterized type stays HASH-CONSED when closed — a `TermId`
    // `Fn{S, named}` carries its bindings fully (no erasure) and is the load-bearing
    // index key (`by_sort`/`fact_dedup`), exactly the "nominal, heavily-shared"
    // structure the representation note keeps hash-consed. Only a POISONED binding
    // value (a `denoted` that cannot hash-cons) forces the `Value::Node` carrier; the
    // arrow→effect-row spine is what this migration moves to occurrence-primary, not
    // `List[T]`. (Flipping closed parameterizeds to `Node` added erasure risk at every
    // `.as_term()` consumer for no payoff — reverted.)
    match type_children(kb, bindings, span, owner) {
        TypeChildren::Occurrence(children) => {
            Value::Node(kb.make_parameterized_occ(TypeChild::Interned(base), children, span, owner))
        }
        TypeChildren::Terms(terms) => Value::term(kb.make_parameterized_type(base, &terms)),
    }
}

/// WI-20260923-32XFQ — a type's children on the carrier they need, the choice
/// [`parameterized_value`] and [`named_tuple_value`] each made the same way: an OCCURRENCE
/// child list the moment any child needs one ([`type_value_needs_occurrence`] — a
/// `Value::Node`, or a `Value::Var` whose variable must stay one), else the hash-consed
/// `TermId`s every child then is.
enum TypeChildren {
    Occurrence(Vec<(Symbol, TypeChild)>),
    Terms(Vec<(Symbol, TermId)>),
}

fn type_children(
    kb: &mut KnowledgeBase,
    items: &[(Symbol, Value)],
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> TypeChildren {
    // An ENTITY-carried child (σ's splice spine) is converted first ([`entity_type_on_builders`]);
    // one that does not convert is a typer bug, and panics naming why.
    let converted: Vec<(Symbol, Value)>;
    let items = if items.iter().any(|(_, v)| matches!(v, Value::Entity { .. })) {
        converted = items
            .iter()
            .map(|(s, v)| {
                let v = match v {
                    Value::Entity { .. } => entity_type_on_builders(kb, v).unwrap_or_else(|why| {
                        panic!("a type's entity-carried child is no type ({why}): {v:?}")
                    }),
                    _ => v.clone(),
                };
                (*s, v)
            })
            .collect();
        &converted[..]
    } else {
        items
    };
    if items
        .iter()
        .any(|(_, v)| type_value_needs_occurrence(v) || matches!(v, Value::Entity { .. }))
    {
        let mut children: Vec<(Symbol, TypeChild)> = Vec::with_capacity(items.len());
        for (s, v) in items {
            children.push((*s, value_to_type_child_at(kb, v, span, owner)));
        }
        TypeChildren::Occurrence(children)
    } else {
        // Closed: no child is a `Value::Node` OR a `Value::Var` (checked above), so every
        // one is a `Value::Term` — hash-consed.
        let mut terms: Vec<(Symbol, TermId)> = Vec::with_capacity(items.len());
        for (s, v) in items {
            terms.push((*s, v.expect_term()));
        }
        TypeChildren::Terms(terms)
    }
}

/// WI-342: build `named_tuple(fields)` carrier-agnostically. When any field type
/// is a `Value::Node` (e.g. a tuple element that is a lambda carrying `Modify[c]`),
/// mint a `Value::Node` via [`KnowledgeBase::make_named_tuple_occ`] — whose `fields`
/// is the WI-361 `Value`-carried `List[TypeField]` mirroring the term form — so the
/// poisoned field is CARRIED, not re-grounded; otherwise the hash-consed
/// [`KnowledgeBase::make_named_tuple_type`]. `TermView` reads both carriers alike.
pub(super) fn named_tuple_value(
    kb: &mut KnowledgeBase,
    fields: &[(Symbol, Value)],
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Value {
    match type_children(kb, fields, span, owner) {
        TypeChildren::Occurrence(children) => {
            Value::Node(kb.make_named_tuple_occ(children, span, owner))
        }
        TypeChildren::Terms(terms) => Value::term(kb.make_named_tuple_type(&terms)),
    }
}

/// WI-20260929-0RP29 — a type child on a carrier the type builders take, or why it is not a
/// type. A term, an occurrence and a variable are children as they are. A raw LEAF a σ walk
/// left (`Value::SymbolRef`, the `Term::Ref` not yet interned) is held as its term, as
/// `splice_non_term_bindings` holds one. An ENTITY spine is REBUILT
/// ([`entity_type_on_builders`]).
pub(super) fn type_child_value(kb: &mut KnowledgeBase, v: Value) -> Result<Value, String> {
    match v {
        Value::Term { .. } | Value::Node(_) | Value::Var(_) => Ok(v),
        Value::Entity { .. } => entity_type_on_builders(kb, &v),
        // INFALLIBLE by `lowers_to_leaf_term`'s contract (every arm it admits is an `Ok`).
        leaf if leaf.lowers_to_leaf_term() => Ok(Value::term(
            kb.alloc_from_value(&leaf)
                .expect("lowers_to_leaf_term admits only infallible leaves"),
        )),
        other => Err(format!("a {}, which is not a type", other.type_name())),
    }
}

/// WI-20260929-0RP29 — an ENTITY-carried type rebuilt on the carriers the type builders
/// produce, each form through its own builder: the ONE owner of that conversion, which the
/// builders themselves ask ([`type_children`], [`value_to_type_child`]) and the projection
/// elimination asks of a child it grounded. σ hands back an entity for a type it spliced an
/// occurrence into (`splice_non_term_bindings` → `fn_value`, for ANY form: an application, a
/// named tuple, an arrow, an effect row), and no builder took one — `parameterized_value`
/// read it as a term and PANICKED the loader, in the branch join (`if` / `match` / a list
/// literal over a generic call whose answer holds a value, MEASURED) as in the projection
/// elimination before it. Read through [`extract_type`], its children converted first ([`type_child_value`]:
/// read, not interned, so a variable inside stays on the occurrence, WI-20260904-02ERR's
/// rule).
///
/// A SPEC VIEW IS NO TYPE, and is answered only as the term it is when every child is one. A
/// view that holds a value (`SortView(Desc)[E = {Modify[c]}]`) rides the entity carrier, which
/// every reader of a spec takes through the view ([`unwrap_spec_view_value`]); it has no form
/// a type builder takes and is refused here. It is not rebuilt as an application either:
/// [`extract_type`] reads its named bindings and drops its positional `sort` slot, and the
/// application built from that names no spec. No row hands a builder a spec view (MEASURED
/// over `wi_tests`, WI-20260829-2NMXA): a spec is read, not placed in a type.
pub(super) fn entity_type_on_builders(kb: &mut KnowledgeBase, v: &Value) -> Result<Value, String> {
    let sp = crate::kb::node_occurrence::empty_span();
    let owner = None;
    let child = |kb: &mut KnowledgeBase, c: Value| -> Result<TypeChild, String> {
        let c = type_child_value(kb, c)?;
        Ok(value_to_type_child_at(kb, &c, sp, owner))
    };
    let required = |kb: &KnowledgeBase, key: &str| -> Result<Value, String> {
        view_child_value(kb, v, key).ok_or_else(|| format!("a type with no `{key}` child"))
    };
    match extract_type(kb, v) {
        TypeExtractor::Parameterized { base, bindings } if is_sort_view_functor(kb, base) => {
            let ViewHead::Functor {
                functor,
                pos_arity,
                ..
            } = v.head(kb)
            else {
                return Err("a spec view with no head".to_string());
            };
            let slots: Vec<Value> = (0..pos_arity)
                .map(|i| v.pos_arg(kb, i).map(|item| view_item_value(&item)))
                .collect::<Option<_>>()
                .ok_or_else(|| "a spec view whose positional slot does not read".to_string())?;
            let mut pos: Vec<Value> = Vec::with_capacity(slots.len());
            for slot in slots {
                pos.push(type_child_value(kb, slot)?);
            }
            let mut named: Vec<(Symbol, Value)> = Vec::with_capacity(bindings.len());
            for (k, b) in bindings {
                named.push((k, type_child_value(kb, b)?));
            }
            match kb.fn_value(functor, pos, named) {
                view @ Value::Term { .. } => Ok(view),
                _ => Err("a spec view that holds a value, which is not a type".to_string()),
            }
        }
        TypeExtractor::Parameterized { base, bindings } => match kb.effect_ctor(base) {
            Some(form) => {
                let read = |kb: &mut KnowledgeBase, key: &str| -> Result<TypeChild, String> {
                    let c = required(kb, key)?;
                    child(kb, c)
                };
                let node = match form {
                    EffectCtor::Merge => EffectExprNode::Merge {
                        left: read(kb, "left")?,
                        right: read(kb, "right")?,
                    },
                    EffectCtor::Open => EffectExprNode::Open {
                        tail: read(kb, "tail")?,
                    },
                    EffectCtor::Present => EffectExprNode::Present {
                        label: read(kb, "label")?,
                    },
                    EffectCtor::Absent => EffectExprNode::Absent {
                        label: read(kb, "label")?,
                    },
                    EffectCtor::Guarded => EffectExprNode::Guarded {
                        label: read(kb, "label")?,
                        guard: required(kb, "guard")?,
                    },
                    // Nullary, so an application of it holds arguments it does not have.
                    EffectCtor::EmptyRow => {
                        return Err("the empty row applied to arguments, which it has none of"
                            .to_string())
                    }
                };
                Ok(Value::Node(NodeOccurrence::new_effect_expr(
                    node, sp, owner,
                )))
            }
            None => {
                let mut rebuilt: Vec<(Symbol, Value)> = Vec::with_capacity(bindings.len());
                for (k, b) in bindings {
                    rebuilt.push((k, type_child_value(kb, b)?));
                }
                sort_application_value(kb, base, &rebuilt, sp, owner)
            }
        },
        TypeExtractor::NamedTuple(fields) => {
            let mut rebuilt: Vec<(Symbol, Value)> = Vec::with_capacity(fields.len());
            for (k, f) in fields {
                rebuilt.push((k, type_child_value(kb, f)?));
            }
            Ok(named_tuple_value(kb, &rebuilt, sp, owner))
        }
        TypeExtractor::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            let (p, r, e) = (child(kb, param)?, child(kb, result)?, child(kb, effects)?);
            Ok(Value::Node(kb.make_arrow_occ(p, r, e, binders, sp, owner)))
        }
        TypeExtractor::EffectsRows(expr) => {
            let e = child(kb, expr)?;
            Ok(Value::Node(kb.make_effects_rows_occ(e, sp, owner)))
        }
        // A rigid type-receiver projection (`P.Key`, WI-428): its three slots are ground, and
        // it is rebuilt as the term it always is. Its subject is a type, on whichever
        // carrier it rides — a provision's binding written through an alias is an
        // occurrence — and the projection holds that type's term.
        TypeExtractor::RigidTypeProjection {
            sort,
            subject,
            member,
        } => {
            let subject = type_child_value(kb, subject)?;
            match crate::kb::node_occurrence::value_to_term(kb, &subject) {
                Ok(id) => Ok(Value::term(kb.make_rigid_projection(sort, id, member))),
                Err(_) => Err("a rigid projection whose subject has no term".to_string()),
            }
        }
        TypeExtractor::PolyType { body, .. } => {
            let b = child(kb, body)?;
            let binders = required(kb, "binders")?;
            let context = view_child_value(kb, v, "context")
                .unwrap_or_else(|| crate::kb::load::build_value_list(kb, Vec::new()));
            Ok(Value::Node(
                kb.make_poly_type_occ(binders, context, b, sp, owner),
            ))
        }
        // A bare name, rebuilt as the reference the term carrier holds it as (the nullary
        // canon, WI-20260902-JB6RS) — a sort's, or a name the loader resolved to nothing and
        // reported where it was written. MEASURED before this arm: `lambda (y: Bogus) -> …` in
        // the body of a relation cited with a bracket panicked here — the loader's report of
        // `Bogus` was the program's fault, the panic the typer's.
        TypeExtractor::SortRef(name) => Ok(Value::term(kb.alloc(Term::Ref(name)))),
        _ => Err("an entity-carried value that is not a type".to_string()),
    }
}

/// `base` applied to `bindings` through the carrier-choosing builder — or why not: a head that
/// is neither a sort nor one of a sort's constructors has no application to rebuild into, and
/// building one would invent a sort.
///
/// A CONSTRUCTOR head is a VARIANT type (§8.2, `some[T = T]`: the constructor over its sort's
/// parameters) and is rebuilt as one. Refused, a σ walk that substituted into a variant type —
/// `put(s: Sp, x: (a: some[T = T], b: List))` behind a provision with one binding that is no
/// term (`E = {Error}`), the operation need not read it — panicked the loader on a member that
/// fits (MEASURED: review 9).
///
/// A head that names NO DECLARATION is a name the loader resolved to nothing and reported
/// where it was written ("unresolved name"), and its application is rebuilt as written, as
/// [`entity_type_on_builders`] rebuilds the bare name: the load is refused already, and the
/// typer reads on to its own verdicts about the type as written. Refused, σ's splice into it
/// stopped the load before it could report: `idb[A](x: A) -> Foo[T = Bogus[T = A], N = 3]`
/// called with a `Foo[T = Int64, N = 3]` — a debug assertion in [`rewrite_occ_deep`]
/// (WI-20261221-0H36M) — and `idb[A](x: A, f: (y: Bogus[T = A]) -> Int64)` called so, a
/// panic in every build in [`value_to_type_child`] (MEASURED 2026-12-25, the debug CLI). A
/// head declared as something else — an operation, a const — is refused where the type writes
/// a bracket on it, and the bracket is not kept.
pub(super) fn sort_application_value(
    kb: &mut KnowledgeBase,
    base: Symbol,
    bindings: &[(Symbol, Value)],
    sp: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Result<Value, String> {
    let variant = kb
        .sort_of_constructor(base)
        .is_some_and(|sort| kb.has_kind(sort, crate::intern::SymbolKind::Sort));
    let unresolved = kb.kinds(base).is_empty();
    if !variant && !unresolved && !kb.has_kind(base, crate::intern::SymbolKind::Sort) {
        return Err(format!(
            "a type under `{}`, which is not a sort, with no form to rebuild it into",
            kb.qualified_name_of(base),
        ));
    }
    let base_ref = kb.make_sort_ref(base);
    Ok(parameterized_value(kb, base_ref, bindings, sp, owner))
}

/// WI-20260824-6RXGD — the GROUND twin of a written value-in-type LITERAL type argument,
/// or `None` for every other shape.
///
/// A denoted written in a type-argument bracket (`field_access[Name = "x"](…)`,
/// `Vec[N = 3]`) arrives as a `Value::Node`: `Loader::type_expr_to_value` mints any
/// denoted-bearing type on that carrier because a denoted can carry POISON — a value
/// occurrence referring to a parameter, as in `Modify[c]`. A LITERAL carries none, and a
/// binding to a Node is unreadable by a term-backed callee: the `TermId` deep σ-walk that
/// resolves a return type mentioning the parameter stops at a non-`Term` binding (WI-394).
/// (The `Value`-level walk the apply resolves the return through now SPLICES such a binding
/// back — [`splice_non_term_bindings`] — so that stop no longer strands it; the re-grounding
/// is kept, and dropping it is unmeasured.)
/// [`synthesize_field_access`] already builds its own `Name` argument ground for that
/// reason; this gives the surface channel the same shape, so a call a person writes binds
/// where the compiler's own rewrite does.
///
/// NOT A CARRIER RULE CHANGE. Only this one call site re-grounds, and only a closed
/// literal — every other consumer of the written type still sees the Node it saw before,
/// including `lower_value_or_gate`, whose WI-366 gate reads term-representability to decide
/// whether a `provides Foo[Int64, 3]` clause is reported as unresolved rather than silently
/// accepted.
pub(super) fn ground_literal_denoted(kb: &mut KnowledgeBase, v: &Value) -> Option<Value> {
    let Value::Node(occ) = v else {
        return None;
    };
    let NodeKind::Type(TypeNode::Denoted { value }) = &occ.kind else {
        return None;
    };
    let NodeKind::Expr {
        expr: Expr::Const(lit),
        ..
    } = &value.kind
    else {
        return None;
    };
    let lit_term = kb.alloc(Term::Const(lit.clone()));
    Some(Value::term(kb.make_denoted(lit_term)))
}

/// WI-759 — the string a `denoted` value-in-type carries, or `None` for any other type form.
/// Carrier-neutral: the denoted's inner value rides as an occurrence from the typer's own
/// synthesis and as a hash-consed term from a written `[Name = "f"]` type argument.
pub(super) fn denoted_name(kb: &KnowledgeBase, v: &Value) -> Option<String> {
    let TypeExtractor::Denoted(inner) = extract_type(kb, v) else {
        return None;
    };
    match &inner {
        Value::Str(s) => Some(s.clone()),
        Value::Term { id } => match kb.get_term(*id) {
            Term::Const(Literal::String(s)) => Some(s.clone()),
            _ => None,
        },
        Value::Node(occ) => match occ.as_expr() {
            Some(Expr::Const(Literal::String(s))) => Some(s.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// WI-462: thread a tuple LITERAL's EXPECTED component types into its inferred ones, IN
/// PLACE. A component's inferred type can be a free var (`cons(h, t)` over a bare
/// `xs : List` binds `h` to a fresh `?_`) while the expected type carries the real one;
/// unifying the two binds the var (`h ⟹ xs.T`) and the σ-walked result replaces it, so the
/// tuple built from `fields` carries it. A component the expected type does not account for
/// is left alone.
///
/// WI-800: the correspondence is [`align_named_tuple_slots`] in [`TupleAlign::DATA`] mode —
/// the SAME walk, in the same argument order (`actual`, `expected`), that the relation
/// DECIDING this literal's conformance runs: `types_compatible` →
/// [`named_tuple_compatible`], which hardcodes `DATA`. It used to be an independent
/// order-blind lookup keyed on SHORT names, which disagreed with that relation in both
/// directions:
///
///  * it threaded where the relation REFUSES. A permuted literal `(b: ?_, a: 3)` against
///    `(a: Int64, b: String)` had `String` threaded into its `b` component, so the type
///    reported back in the "got" position was one the literal was never given and the
///    relation never accepted. Not a soundness bug — the relation still refuses the
///    program — but the message describes a fiction.
///  * it threaded a DIFFERENT slot than the relation aligns whenever the two disagree
///    about which component a name picks. `find` takes the FIRST component of that name;
///    the alignment takes the first at or after the previous match. With duplicate labels
///    those are different components, and it is the ALIGNMENT's choice that the relation
///    (and so the accepted program) is built on.
///
/// Sharing the walk also keeps width working: the drop is name-keyed from ANYWHERE
/// (WI-804), so `(head: h, mid: 1, rest: t)` against `(head: …, rest: …)` still threads
/// `rest`, which a raw index-for-index zip would have missed.
///
/// It also moves the keying from SHORT NAMES to SYMBOL IDENTITY, which the old doc had
/// warned against ("regardless of symbol identity"). That warning does not survive the
/// sharing, and the reason is not local: `fields` is the very list the built tuple type
/// carries, so the symbols conformance compares on the ACTUAL side are these, and the ones
/// it compares on the EXPECTED side are `exp_fields`'. Threading now agrees with the
/// relation by construction — where the symbols fail to line up, conformance fails on the
/// same comparison, so the hint is only ever withheld from a program that is refused
/// anyway.
///
/// `DATA` is the discipline of the relation that decides ACCEPTANCE, which is not the only
/// relation this literal's type may meet: `check_apply_iter`'s INFERENCE unify can reach
/// [`unify_named_tuple`], whose `EQUALITY` discipline takes exact width and so refuses a
/// width step this hint took. That is tolerated for the same reason the unify itself is —
/// its failure does not decide acceptance (see the `wi799_tuple_align_policy` module doc) —
/// but it is why the claim here is "the relation that decides", not "every relation that
/// runs". If a hint threaded under the wrong one of the three ever costs something
/// measurable, the fix is to make the discipline a parameter, not to widen `DATA`.
///
/// This is a hint, not a relation: alignment failure is a threading NO-OP (every component
/// keeps its inferred type) and the refusal is left to the relation, which reports it with
/// a located diagnostic. It must stay that way — a `TupleAlign::DATA` miss here is not
/// evidence the program is ill-typed, only that there is no expectation to push down.
///
/// RESIDUAL (not this ticket): the pass exists at all only because `types_compatible` will
/// not BIND a var on the actual side — a checking relation that bound would need no
/// separate hint, and no second correspondence to keep in step with the first. WI-800
/// removes the duplicate correspondence, not the duplicate pass.
///
/// WI-20261105-MHF0B: AN EXPECTED COMPONENT THAT NAMES A TYPE PARAMETER'S OWN VARIABLE IS LEFT
/// ALONE. A literal handed as an argument is expected at the callee's parameter type, whose
/// variables are the callee's (one variable per parameter at every call site); unified with it
/// here, in a σ nothing reads afterwards, a component typed at a lambda's binder took the callee's
/// variable in its place, and the call's own unify never met the binder:
/// `lambda x -> both((a: x, b: 10))`, `both[T](p: (a: T, b: T))`, kept `x` untyped and `g("a")`
/// loaded. The call's unify relates the component to the parameter in the call's σ.
pub(super) fn thread_expected_tuple_fields(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    fields: &mut [(Symbol, Value)],
    exp_fields: &[(Symbol, Value)],
) {
    let Some(slots) = align_named_tuple_slots(kb, fields, exp_fields, TupleAlign::DATA) else {
        return;
    };
    for (&slot, (_, exp_ty)) in slots.iter().zip(exp_fields.iter()) {
        if names_a_type_parameter_variable(kb, exp_ty) {
            continue;
        }
        unify_types(kb, subst, &fields[slot].1, exp_ty);
        let walked = walk_type_deep_value(kb, subst, &fields[slot].1);
        fields[slot].1 = walked;
    }
}

/// WI-470: build an `arrow(param, result, effects)` type as an occurrence —
/// always a `Value::Node` (occurrence-primary; the representation note disclaims
/// hash-consing for arrows/binders). A ground child rides as `TypeChild::Interned`
/// (poison flows up, not down), so a fully-ground arrow is a Node spine over
/// interned leaves; a denoted-bearing child (e.g. a lambda body effect `Modify[c]`)
/// is CARRIED as a poisoned `TypeChild::Node`. Consumers read either through
/// `TermView` (`arrow_compatible_view` / `subtype_effect_rows` at the op-boundary
/// return check); a genuine TermId demand materializes via `occurrence_to_term`
/// (WI-815 retired the memoizing `cached_term` wrapper — structural identity is
/// now a `GoalKey` walk, which needs no term at all). Label order is not
/// load-bearing — row unify/subtype compare label
/// sets. `span`/`owner` stamp the occurrences. (WI-342 introduced the Node arm for
/// poisoned arrows; WI-470 made it the sole arm.)
///
/// `binders` are the function's own parameters by position — a lambda's binder slots, an
/// operation's parameters — and the arrow records them ([`node_occurrence::TypeNode::Arrow`]),
/// so a label over one is read as its position wherever the value goes, and a label over
/// anything else is known to be no parameter of this function. Recorded even where the row
/// names none: `lambda (k) -> g(d)` writes `g.y`, a callback parameter's place, which is no
/// parameter of the lambda and must not be read at `y`'s position, as `g` itself would be.
pub(super) fn make_arrow_value(
    kb: &mut KnowledgeBase,
    param: &Value,
    result: &Value,
    effects: &[Value],
    binders: &[Option<Symbol>],
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Value {
    // WI-470 (occurrence-primary): an inferred arrow is minted unconditionally as
    // a `Value::Node` occurrence — the representation note disclaims hash-consing
    // for arrows/binders, so the typer no longer chooses the hash-consed
    // `make_arrow_type` for the ground case. A ground child still rides as
    // `TypeChild::Interned(TermId)` (poison flows up, not down), so a fully-ground
    // arrow is a Node spine over interned leaves; consumers read it through
    // `TermView` (already carrier-agnostic — `unify_*`, `extract_type`,
    // `decompose_effect_row`), and a genuine TermId demand materializes via
    // `occurrence_to_term` (WI-815). Label order is not load-bearing (rows compare as
    // sets). The former `if poisoned` ground fast-path is retired: the hash-consed
    // arrow is now a *derived* form, not the primary one.
    //
    // THE ROW IS WHAT APPLYING THE VALUE INCURS, read as the operation boundary reads a
    // body's incurred effects ([`explode_incurred_effect_row`]): a row element is its labels
    // and tails, a guarded atom its label, an absence nothing; and the row is a set. Three
    // shapes reach here from a call's effects or an operation's declared row, and each was
    // wrong placed as a label (WI-20260908-9WVT7):
    //  * a GUARDED atom a call kept, its guard not refuted (WI-067), over the CALLEE's own
    //    parameters. A value's type has no reader for it: applying a function value never
    //    discharges. Wrapped in `present` it was a label named `guarded(…)`, so a slot
    //    declaring `Error[DivisionByZero]` refused `lambda () -> a / b`; placed as the atom,
    //    it reached a row variable through the multi-tail absorb and a later call to the
    //    same operation refuted it with its own arguments, dropping a real effect;
    //  * an ABSENCE, which is the callee's claim about its own body and no effect its caller
    //    incurs. Wrapped in `present` it was a label named `-X`, refused by a closed slot;
    //  * two atoms of one label: a dispatched `a / b` carries the spec operation's guarded
    //    atom beside the implementation's. Kept twice, a reader that counts labels (a
    //    provision's closed row, a requirement's exact cover) refused the value.
    let mut incurred: Vec<Value> = Vec::new();
    for effect in effects {
        match explode_incurred_effect_row(kb, effect) {
            Some(atoms) => merge_effects_into(kb, &mut incurred, &atoms),
            None => merge_effects_into(kb, &mut incurred, std::slice::from_ref(effect)),
        }
    }
    let mut row = kb.make_empty_row_occ(span, owner);
    for label in incurred.iter().rev() {
        // WI-470: a row-tail `Var` (a row-polymorphic body's open tail, threaded
        // here as `Value::Term(Var::Global)` by `effect_row_present_values`) folds
        // as `open(tail)`, NOT `present(var)` — mirroring the canonicalization the
        // retired ground path got from `build_canonical_effects_rows`. Wrapping a
        // tail var in `present` would make `decompose_effect_row` read it as a
        // present LABEL rather than the row tail (the WI-441 bug class), corrupting
        // row unify/subtype of an inferred row-polymorphic function value.
        let atom = match label {
            Value::Term { id: t, .. } if kb.row_tail_var_of(*t).is_some() => {
                let tail = kb.row_tail_var_of(*t).expect("checked is_some");
                kb.make_open_occ(TypeChild::Interned(tail), span, owner)
            }
            _ => {
                let label_child = value_to_type_child_at(kb, label, span, owner);
                kb.make_present_occ(label_child, span, owner)
            }
        };
        row = kb.make_merge_occ(TypeChild::Node(atom), TypeChild::Node(row), span, owner);
    }
    let effects_child =
        TypeChild::Node(kb.make_effects_rows_occ(TypeChild::Node(row), span, owner));
    // WI-20260904-02ERR: the arrow builder has the written span — an un-annotated binder
    // is the commonest inferred type var, so this is the one that most wants provenance.
    let binders = (!binders.is_empty()).then(|| kb.make_arrow_binders(binders, span, owner));
    let param_child = value_to_type_child_at(kb, param, span, owner);
    let result_child = value_to_type_child_at(kb, result, span, owner);
    Value::Node(kb.make_arrow_occ(param_child, result_child, effects_child, binders, span, owner))
}

/// An arrow's own places by position, as [`node_occurrence::TypeNode::Arrow`] records them
/// — `None` for a type that is no arrow or records none, and a `None` slot at a position
/// that binds no single name (the `_i` [`KnowledgeBase::make_arrow_binders`] writes there).
/// Read on either carrier.
///
/// A list that does not read so is malformed and asserted: read as "no places" it would
/// stand the row check down at every slot that names one, in silence.
pub(super) fn arrow_own_binders<V: TermView>(
    kb: &mut KnowledgeBase,
    ty: &V,
) -> Option<Vec<Option<Symbol>>> {
    let extracted = extract_callable_type(kb, ty);
    extracted_own_binders(kb, &extracted)
}

/// [`arrow_own_binders`] of a type already classified by [`extract_callable_type`].
pub(super) fn extracted_own_binders(
    kb: &mut KnowledgeBase,
    ty: &TypeExtractor,
) -> Option<Vec<Option<Symbol>>> {
    let TypeExtractor::Arrow {
        binders: Some(binders),
        ..
    } = ty
    else {
        return None;
    };
    Some(binder_list_places(kb, binders))
}

/// An arrow's `binders` list read by position: each parameter's place, `None` at a position
/// that binds no single name (its positional label `_i`).
pub(super) fn binder_list_places(kb: &KnowledgeBase, binders: &Value) -> Vec<Option<Symbol>> {
    let elements = value_list_elements(kb, binders);
    debug_assert!(
        !elements.is_empty() || value_is_nil_list(kb, binders),
        "an arrow's `binders` must be a list of its places (`make_arrow_binders`)",
    );
    elements
        .iter()
        .enumerate()
        .map(|(i, b)| match extract_type(kb, b) {
            TypeExtractor::Denoted(inner) => {
                let place = place_head_sym(kb, &inner);
                debug_assert!(place.is_some(), "an arrow's binder {i} names no place");
                place
            }
            other => {
                debug_assert!(
                    matches!(other, TypeExtractor::SortRef(s)
                        if crate::intern::is_positional_label_at(kb.local_name_of(s), i)),
                    "an arrow's binder {i} is neither a place nor its positional label",
                );
                None
            }
        })
        .collect()
}

/// A declared arrow's own parameters by position ([`arrow_own_binders`]), a position that
/// binds no single name standing as its positional label `_i`, which no label names — so the
/// list keeps the arity a positional alignment reads. `None` for a type that records none.
pub(super) fn declared_arrow_places<V: TermView>(
    kb: &mut KnowledgeBase,
    ty: &V,
) -> Option<SmallVec<[Symbol; 4]>> {
    let binders = arrow_own_binders(kb, ty)?;
    Some(
        binders
            .iter()
            .enumerate()
            .map(|(i, b)| b.unwrap_or_else(|| kb.intern(&crate::intern::positional_label(i))))
            .collect(),
    )
}

/// Merge two effect lists (set union). WI-342 effects-vertical: dedup
/// carrier-agnostically via [`views_structurally_equal`] (WI-486) — a ground
/// `Value::Term` label and a `Value::Node` label (now live — `Modify[c]`) of the
/// same structure dedup ACROSS carriers, not just within one. Set semantics thus
/// hold for both carriers at the merge point, not only after the row
/// canonicalizer.
pub(super) fn merge_effects(kb: &KnowledgeBase, a: &[Value], b: &[Value]) -> Vec<Value> {
    let mut result = a.to_vec();
    merge_effects_into(kb, &mut result, b);
    result
}

/// WI-657(8): in-place peer of [`merge_effects`] for the accumulator idiom
/// (`acc = merge_effects(kb, &acc, &more)`). Dedup-appends `incoming` into `acc`
/// without the per-call `acc.to_vec()` copy the by-value form pays — the
/// accumulation loops (`if/match/collection` join, per-arg effect roll-up) run
/// this many times per node, so copying the growing accumulator each round was an
/// O(n²) realloc. Behaviour-identical: same carrier-agnostic dedup, same order.
pub(super) fn merge_effects_into(kb: &KnowledgeBase, acc: &mut Vec<Value>, incoming: &[Value]) {
    for e in incoming {
        // WI-486: carrier-agnostic dedup so a ground `Value::Term` label and a
        // `Value::Node` `Modify[c]` of the same structure collapse across carriers.
        if !acc.iter().any(|r| views_structurally_equal(kb, r, e)) {
            acc.push(e.clone());
        }
    }
}

/// NodeOccurrence-aware var_ref detection — peer of
/// [`extract_var_ref_sym`] for the [`type_check_node`] dispatch path.
/// Returns the symbol the variable refers to when `occ`'s Expr is a
/// `VarRef`; otherwise `None`.
pub(super) fn extract_var_ref_sym_node(occ: &Rc<NodeOccurrence>) -> Option<Symbol> {
    if let NodeKind::Expr {
        expr: Expr::VarRef { name },
        ..
    } = &occ.kind
    {
        Some(*name)
    } else {
        None
    }
}

/// Recursively replace `Term::Ref(s)` with `Term::Ref(map[s])` inside
/// `term`. Used to substitute param-name references in operation effects
/// at call sites — e.g., `Cell.set` declares `effects Modify[c]` (with
/// `c` as its parameter); when called as `Cell.set(s, ...)` from a body,
/// `Modify[c]` is rewritten to `Modify[s]` so the calling op's declared
/// `effects Modify[s]` matches. Caller is expected to short-circuit on
/// empty maps (the typical case) — this fn does not check.
pub(crate) fn substitute_ref_syms(
    kb: &mut KnowledgeBase,
    term: TermId,
    map: &HashMap<Symbol, Symbol>,
) -> TermId {
    let var_ref_sym = kb.resolve_symbol("anthill.reflect.Expr.var_ref");
    substitute_ref_syms_rec(kb, term, map, var_ref_sym)
}

fn substitute_ref_syms_rec(
    kb: &mut KnowledgeBase,
    term: TermId,
    map: &HashMap<Symbol, Symbol>,
    var_ref_sym: Symbol,
) -> TermId {
    rewrite_term_leaves(kb, term, &|kb, t| match *kb.get_term(t) {
        Term::Ref(s) => Some(
            map.get(&s)
                .map_or(t, |&new_sym| kb.alloc(Term::Ref(new_sym))),
        ),
        // WI-592: a `var_ref(name: Ref(b))` is a binder VARIABLE reference, not a
        // bare param-name occurrence to rename. Leave it intact — recursing would
        // rewrite the binder's `name` child, corrupting `var_ref(name: c)` into
        // `var_ref(name: Green)` when `map` carries `c ↦ Green` (a constructor /
        // value argument, which `ArgPlaces::heads` records for a re-keyed
        // effect). The call's VALUE substitution (`build_call_guard_sigma` →
        // [`substitute_ref_terms`]) is what replaces a bound binder, and it does
        // so WHOLESALE (WI-552), so a binder→binder rename rides that path; this
        // pass touches only the bare `Ref` spine of effect LABELS (`Modify[c]` →
        // `Modify[s]`, WI-209). The same recurse-corruption WI-552 fixed in
        // `substitute_ref_terms`, here for the param-name rename.
        Term::Fn { functor, .. } if functor == var_ref_sym => Some(t),
        _ => None,
    })
}

/// WI-342 effects-vertical: param-name `Ref` substitution over a carrier-agnostic
/// type or effect label. A ground (`Value::Term`) one rewrites via [`substitute_ref_syms`];
/// a `Value::Node` one via the occurrence rewriter, which re-keys its hash-consed children
/// the same way.
pub(super) fn substitute_ref_syms_value(
    kb: &mut KnowledgeBase,
    e: &Value,
    map: &HashMap<Symbol, Symbol>,
) -> Value {
    match e {
        Value::Term { id: t, .. } => Value::term(substitute_ref_syms(kb, *t, map)),
        // WI-342 E2: re-key the `Ref` spine of a `Value::Node` label (a callee's
        // `Modify[c]` → the caller's `Modify[s]`) via the occurrence rewriter.
        Value::Node(occ) => Value::Node(crate::kb::node_occurrence::substitute_ref_syms_occ(
            kb, occ, map,
        )),
        other => other.clone(),
    }
}

/// WI-342 effects-vertical: deep type-var resolution over a carrier-agnostic
/// effect label. Ground labels resolve via [`walk_type_deep`]; a live
/// `Value::Node` label (`Modify[c]`) carries its resource as an `Expr::Ref`, not
/// a type variable, so there is nothing to resolve and it is returned as-is —
/// correct, not merely deferred. (A future Node label that nests an unresolved
/// type-var in a binding would need an occurrence walk here; none is minted.)
pub(super) fn walk_type_deep_value(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    e: &Value,
) -> Value {
    walk_type_deep_value_g(kb, subst, e, false)
}

/// The grounding sibling of [`walk_type_deep_value`] — see [`walk_type_deep_g`]. δ-grounds
/// a concrete-subject `RigidProjection` (incl. one nested in a `Value::Node` binding) at
/// the call-site result-resolve points; otherwise identical pure-σ propagation.
pub(super) fn resolve_type_deep_value(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    e: &Value,
) -> Value {
    walk_type_deep_value_g(kb, subst, e, true)
}

/// The children of an entity or a tuple walked by [`walk_type_deep_value_g`]: the new
/// payload, or `None` when no child changed. A half no child of changed keeps its
/// allocation.
fn walk_payload_deep(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    pos: &Rc<[Value]>,
    named: &Rc<[(Symbol, Value)]>,
    w: &mut DeepWalk,
) -> Option<(Rc<[Value]>, Rc<[(Symbol, Value)]>)> {
    let same = |a: &Value, b: &Value| value_identity_key(a) == value_identity_key(b);
    let walked_pos: Vec<Value> = pos
        .iter()
        .map(|c| deep_value(kb, subst, c, w))
        .collect();
    let walked_named: Vec<(Symbol, Value)> = named
        .iter()
        .map(|(s, c)| (*s, deep_value(kb, subst, c, w)))
        .collect();
    let pos_same = pos.iter().zip(&walked_pos).all(|(a, b)| same(a, b));
    let named_same = named.iter().zip(&walked_named).all(|((_, a), (_, b))| same(a, b));
    if pos_same && named_same {
        return None;
    }
    Some((
        if pos_same { pos.clone() } else { walked_pos.into() },
        if named_same { named.clone() } else { walked_named.into() },
    ))
}

/// Shared body of [`walk_type_deep_value`] (`ground = false`, pure σ) and
/// [`resolve_type_deep_value`] (`ground = true`, σ + call-time concrete-fill).
pub(super) fn walk_type_deep_value_g(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    e: &Value,
    ground: bool,
) -> Value {
    deep_value(kb, subst, e, &mut DeepWalk::new(ground))
}

/// One deep walk of a type through σ: whether it grounds, and the variables whose bindings it
/// is expanding, so a binding that holds its own variable is walked once
/// ([`walk_var_chain`]). The term walk never needed one, as it stops at a binding off the term
/// carrier; this walk follows those bindings, and `d-mutual-callbacks` makes one cyclic (`A` a
/// list of lists of itself).
struct DeepWalk {
    ground: bool,
    expanding: SmallVec<[VarId; 4]>,
}

impl DeepWalk {
    fn new(ground: bool) -> Self {
        DeepWalk { ground, expanding: SmallVec::new() }
    }
}

/// [`walk_type_deep_value_g`] within one walk.
fn deep_value(kb: &mut KnowledgeBase, subst: &Substitution, e: &Value, w: &mut DeepWalk) -> Value {
    match e {
        // The term walk first — byte-identical wherever every binding it meets is a term —
        // then the bindings it cannot hold; see [`splice_non_term_bindings`].
        Value::Term { id: t, .. } => {
            let walked = walk_type_deep_g(kb, subst, *t, w.ground);
            splice_non_term_bindings(kb, subst, walked, w)
                .unwrap_or_else(|| Value::term(walked))
        }
        // WI-441: a NODE-carried type DOES carry type-param vars — a callback
        // arrow's effect-row tail (`@ {EffP, -Modify[x]}`) is a GROUND child
        // Var inside the occurrence tree. The old "Nodes carry Refs, not
        // type-param vars" assumption left those un-walked, so the rigidify
        // pass missed them (the body then unified/leaked the raw Global).
        // Rebuild share-preservingly: unchanged subtrees keep their Rc.
        //
        // An occurrence that IS a variable is read as its `Value::Var` spelling below: the
        // rewrite substitutes a variable one level up, in its parent's child slot, since the
        // binding may ride another carrier, and at the top there is no parent.
        Value::Node(occ) => match occ.as_type() {
            Some(TypeNode::Var(Var::Global(vid))) => walk_var_chain(kb, subst, e, *vid, w),
            _ => Value::Node(rewrite_occ_deep(kb, subst, occ, w)),
        },
        // WI-20260904-B1KFS — AN ENTITY-CARRIED TYPE'S INNER VARS ARE WALKED TOO. This
        // was `other => other.clone()`, so `Map[K = ?T]` had its `?T` resolved as a term
        // and left RAW as its `Value::Entity` twin — one type, two answers, and the
        // disagreeing one silently skips the resolution. That entity is not exotic:
        // `KnowledgeBase::fn_value` builds it for ANY application with a non-leaf child,
        // which is what `KnowledgeBase::reify` hands back for a type carrying an
        // occurrence. It is the SAME mistake the WI-441 note above records having already
        // been made and fixed for `Value::Node` — "the old `Nodes carry Refs, not
        // type-param vars` assumption left those un-walked, so the rigidify pass missed
        // them (the body then unified/leaked the raw Global)" — on the untouched twin.
        //
        // `Value::Tuple` rides the same arm: it is the functor-LESS application, and a
        // child of one is reached exactly as a child of an entity is.
        //
        // AN UNCHANGED APPLICATION IS RETURNED AS ITSELF, as the occurrence arm above
        // returns an unchanged occurrence: a value on this carrier is identified by its
        // allocation ([`value_identity_key`]), so a walk that rebuilt it whatever it found
        // answered "changed" to every caller that compares before and after, and gave a
        // goal that holds one a new identity per walk — an entry in the dispatch memo that
        // nothing could find again.
        Value::Entity {
            functor,
            pos,
            named,
        } => match walk_payload_deep(kb, subst, pos, named, w) {
            Some((pos, named)) => Value::Entity {
                functor: *functor,
                pos,
                named,
            },
            None => e.clone(),
        },
        Value::Tuple { pos, named } => match walk_payload_deep(kb, subst, pos, named, w) {
            Some((pos, named)) => Value::Tuple { pos, named },
            None => e.clone(),
        },
        // A `Value::Var` CHILD IS RESOLVED HERE, and the first draft of this arm said it
        // was "resolved by the caller's walk — see `walk_value_to_resolved`". That was
        // WRONG and the error is worth keeping visible: `walk_value_to_resolved` chases
        // the TOP-LEVEL var chain only and never descends into an entity (its own doc says
        // "every other form (`Value::Node`, entities) is already resolved"). So
        // `Entity{K: Value::Var(?T)}` walked to itself with `?T` raw while its term twin
        // `Map[K = Term::Var(?T)]` resolved — the SAME carrier disagreement this ticket
        // removes, surviving on the other VAR SPELLING. And the shape is producible
        // precisely because a `Value::Var` is a LEAF (`lowers_to_leaf_term`): `fn_value`
        // builds the entity as soon as a SIBLING child is non-leaf, so a var rides beside
        // it. `reify_value` (kb/mod.rs) needed both this arm and the children arms above
        // for the same reason; one without the other is half a walk.
        //
        Value::Var(Var::Global(vid)) => walk_var_chain(kb, subst, e, *vid, w),
        // A LEAF: a scalar, a rigid/De Bruijn var (neither is σ-bound), an interpreter
        // handle. Nothing beneath it to resolve.
        other => other.clone(),
    }
}

/// A variable `e` read through σ, on either carrier it rides as a value — `Value::Var`, or the
/// occurrence `TypeNode::Var`: its chain of links followed to the end ([`sigma_chain_end`], which
/// follows a link on every carrier and stops where the chain comes back to a variable it passed),
/// and that end walked. A chain that ends at a variable answers that variable, on the carrier σ
/// holds it on; an unbound `e` answers itself.
///
/// The occurrence spelling was returned untouched at the top of a type, and a link onto it — the
/// callee's `T` bound to a lambda binder's variable — stopped there: `T ↦ ?a`, `?a ↦ Int64` read
/// `?a`, interned as a term by [`splice_non_term_bindings`], where its `Value::Var` and term
/// spellings read `Int64`.
fn walk_var_chain(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    e: &Value,
    vid: VarId,
    w: &mut DeepWalk,
) -> Value {
    let Some(end) = sigma_chain_end(kb, subst, vid) else {
        return e.clone();
    };
    if kb.value_global_var(end).is_some() {
        return end.clone();
    }
    // A binding that holds its own variable answers the variable where the walk meets it again.
    if w.expanding.contains(&vid) {
        return e.clone();
    }
    let end = end.clone();
    w.expanding.push(vid);
    let read = deep_value(kb, subst, &end, w);
    w.expanding.pop();
    read
}

/// THE BINDINGS THE TERM WALK CANNOT HOLD. [`walk_type_deep_g`] is `TermId` in and out, so
/// a variable bound to a non-`Term` carrier comes back from it as the bare variable —
/// `walk_type` "deliberately STOPS" there (WI-394) — and a bare variable in a RESOLVED type
/// is a wildcard. A type rides the occurrence carrier whenever it carries a denoted, so an
/// operation's own type parameter bound to `Foo[T = Int64, N = 3]` was dropped from every
/// return type that names it. MEASURED, each loading with ZERO errors while its hash-consed
/// twin (`Foo[T = Int64]` against `Foo[T = String]`) is refused:
///
///   * `idf[A](x: A) -> A` returning `Foo[T = Int64, N = 3]` where the caller declares
///     `Foo[T = String, N = 3]` — the identity function, a WRONG ACCEPT;
///   * `wrap[A](x: A) -> Option[T = A]`, the same one level down;
///   * and a field projection on such a value refused outright: `field_access`'s declared
///     `-> FieldOf[T = R, Name = Name]` kept `R` a variable, so the reduction saw an
///     abstract operand and `mk(1).v` stayed `FieldOf[T = ?R, Name = "v"]`.
///
/// So each such variable is replaced by its binding, walked on ITS carrier, and the spine
/// above it is rebuilt through [`KnowledgeBase::fn_value`] — the one owner of the
/// term-versus-entity decision, which hash-conses an application whose children are all
/// leaves and builds a `Value::Entity` otherwise, read through `TermView` exactly like its
/// term twin. `None` when nothing needed splicing, so the common case keeps its term.
/// [`rewrite_occ_deep`] asks the same of an occurrence's interned children, and places
/// the answer with [`spliced_type_child`].
///
/// THE SAME TWO STOPS AS THE TERM WALK, for the same reasons: a NEUTRAL head
/// (`RigidProjection` / `ExprCarried`) is an identity slot and is not descended, and a
/// variable whose chain ends UNBOUND is the variable the chain ends at — itself, or the one it
/// was bound to, held as its term as the term walk holds it. One more is this walk's
/// own: a binding that is a VALUE-world occurrence (an expression, not a `Type` /
/// `EffectExpression` one) is not a type, and is left as the variable rather than spliced
/// into a type position — the answer the term walk always gave it.
fn splice_non_term_bindings(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    t: TermId,
    w: &mut DeepWalk,
) -> Option<Value> {
    match kb.get_term(t).clone() {
        Term::Var(Var::Global(vid)) => {
            let bound = subst.resolve_as_value(vid)?;
            if matches!(bound, Value::Term { .. }) {
                return None; // `walk_type` already followed it
            }
            let bound = bound.clone();
            // A chain ending at a VARIABLE, on either spelling — `TypeNode::Var` is a variable's
            // NESTED spelling and must not escape into value position (WI-20260904-02ERR) — is that
            // END variable, held as a bare `Value::Var`: what the term walk answers for the same
            // chain carried on terms, without interning a per-site variable the term store would
            // keep (WI-20261105-MHF0B; held as a `Term::Var` it was). Left as the variable it
            // started from, a callee's own parameter `B` bound to a caller's open variable kept
            // `B` in the call's type — one binding, two answers by
            // carrier, and `Pair.mk(o)` under an un-annotated `lambda (o)` typed `Pair[A = ?_, …]`
            // with `A` tied to nothing (MEASURED: review 9).
            let walked = deep_value(kb, subst, &bound, w);
            let end = match &walked {
                Value::Var(end) => Some(*end),
                Value::Node(occ) => match occ.as_type() {
                    Some(TypeNode::Var(end)) => Some(*end),
                    _ => None,
                },
                _ => None,
            };
            if let Some(end) = end {
                return (end != Var::Global(vid)).then_some(Value::Var(end));
            }
            match walked {
                Value::Node(occ) if occ.as_type().is_none() && occ.as_effect_expr().is_none() => {
                    None
                }
                Value::Term { id, .. } if id == t => None,
                // A LEAF (a value-in-type literal reaching the variable as `Value::Int(3)`) is
                // held as its term, the lowering `fn_value` gives the same leaf one level down
                // — so one type does not take two carriers depending on its depth.
                leaf if leaf.lowers_to_leaf_term() => {
                    kb.alloc_from_value(&leaf).ok().map(Value::term)
                }
                spliced => Some(spliced),
            }
        }
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } => {
            if matches!(
                type_head(kb, &TermIdView(t)),
                TypeHead::RigidProjection | TypeHead::ExprCarried
            ) {
                return None;
            }
            let mut changed = false;
            let mut pos = Vec::with_capacity(pos_args.len());
            for c in pos_args {
                let s = splice_non_term_bindings(kb, subst, c, w);
                changed |= s.is_some();
                pos.push(s.unwrap_or_else(|| Value::term(c)));
            }
            let mut named = Vec::with_capacity(named_args.len());
            for (k, c) in named_args {
                let s = splice_non_term_bindings(kb, subst, c, w);
                changed |= s.is_some();
                named.push((k, s.unwrap_or_else(|| Value::term(c))));
            }
            changed.then(|| kb.fn_value(functor, pos, named))
        }
        _ => None,
    }
}

/// WI-441: deep-resolve vars inside a NODE-carried type occurrence by
/// rebuilding it with every `TypeChild::Interned` mapped through
/// [`walk_type_deep`] and every `TypeChild::Node` recursed. Share-preserving:
/// an unchanged subtree returns its original `Rc` (so an all-ground-stable
/// tree costs only the traversal). `Denoted` (a VALUE occurrence — no type
/// vars) and `ExprCarried` (an expression receiver) are returned as-is — neither can
/// embed a row var today; extend when one does. `NamedTuple` WAS in that list and is
/// not any more: WI-20260904-02ERR walks its `Value`-carried `fields` through
/// [`walk_type_deep_value_g`], because once a type VARIABLE could ride the occurrence
/// carrier a tuple's field types stopped resolving (a wrong accept).
fn rewrite_occ_deep(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    occ: &Rc<NodeOccurrence>,
    w: &mut DeepWalk,
) -> Rc<NodeOccurrence> {
    fn child(
        kb: &mut KnowledgeBase,
        subst: &Substitution,
        c: &TypeChild,
        w: &mut DeepWalk,
        changed: &mut bool,
    ) -> TypeChild {
        match c {
            TypeChild::Interned(t) => {
                let walked = walk_type_deep_g(kb, subst, *t, w.ground);
                // The bindings the term walk cannot hold, as in `walk_type_deep_value_g`'s
                // `Value::Term` arm — the SAME drop on this carrier: `Two[L = A, R = Foo[T =
                // Int64, N = 3]]` with `A` bound to an occurrence-carried type kept `A` a
                // wildcard (MEASURED: a wrong `L` loaded clean). Placed by
                // [`spliced_type_child`].
                //
                // Every spliced type has a child form: the splice gives a term, an occurrence, a
                // variable, or an application rebuilt around one, which the builders take
                // ([`entity_type_on_builders`]) — its head a sort, a sort's constructor, an effect
                // constructor, or a name the loader reported unresolved
                // ([`sort_application_value`]). One with none — a spec view holding a value, a
                // spec being read and never placed in a type — is a typer bug, refused in every
                // build. WI-20261221-0H36M: it was a debug assertion, and a release build kept the
                // term walk's answer, the binding dropped: the wrong accept the splice was written
                // against. MEASURED 2026-12-25: never met over anthill-core's suite under
                // `ANTHILL_TEST_NODE_CARRIER=1`, which puts every type written in a declaration on
                // the occurrence this walks (12 697 passed; the 29 that fail there fail at a fact's
                // call bracket, `load.rs`, not here), nor in the gate, debug assertions on; the
                // one program found to meet it named an unresolved type, now rebuilt as written.
                if let Some(spliced) = splice_non_term_bindings(kb, subst, walked, w) {
                    *changed = true;
                    return spliced_type_child(kb, &spliced).unwrap_or_else(|why| {
                        panic!(
                            "rewrite_occ_deep: the spliced type has no occurrence child ({why}): \
                             {spliced:?} (WI-20261221-0H36M)"
                        )
                    });
                }
                if walked != *t {
                    *changed = true;
                }
                TypeChild::Interned(walked)
            }
            // WI-20260904-02ERR: the SECOND σ walk that must be able to change a child's
            // carrier (the first is `node_occurrence::map_type_child`). A bound `?T` becomes
            // the interned type it denotes; an unbound one keeps the un-interned leaf.
            // Without this arm the recursion below returns an occurrence and the variable is
            // never substituted on this path — the deep walk would silently stop resolving
            // type vars that moved carrier.
            //
            // Read as the same variable at the top of a type is ([`walk_var_chain`]): its chain
            // followed on every carrier and the end walked, then placed by
            // [`spliced_type_child`]. Read as the term its binding denotes, the term walk stopped
            // at a link to a variable bound off the term carrier: `(S) -> S` with `S ↦ U`, `U ↦
            // Buf[N = 3]` read `U`. A binding with no child form is the loud `⊥` it always was.
            TypeChild::Node(n) if matches!(n.as_type(), Some(TypeNode::Var(Var::Global(_)))) => {
                let read = deep_value(kb, subst, &Value::Node(Rc::clone(n)), w);
                if matches!(&read, Value::Node(r) if Rc::ptr_eq(r, n)) {
                    return TypeChild::Node(Rc::clone(n));
                }
                *changed = true;
                match spliced_type_child(kb, &read) {
                    Ok(c) => c,
                    Err(_) => TypeChild::Interned(
                        crate::kb::node_occurrence::type_denoted_by(kb, &read)
                            .unwrap_or_else(|| kb.alloc(Term::Bottom)),
                    ),
                }
            }
            TypeChild::Node(n) => {
                let r = rewrite_occ_deep(kb, subst, n, w);
                if !Rc::ptr_eq(&r, n) {
                    *changed = true;
                }
                TypeChild::Node(r)
            }
        }
    }
    let mut changed = false;
    let rebuilt: Option<NodeKind> = match &occ.kind {
        NodeKind::Type(node) => match node {
            // WI-20260904-02ERR: substituting a var can change its CARRIER, which a
            // `NodeKind` cannot express — so it is done one level up, in `child` above.
            TypeNode::Var(_) => None,
            // The name stays; σ acts on the type it stands for.
            TypeNode::Aliased { alias, stands_for } => {
                let s = child(kb, subst, stands_for, w, &mut changed);
                Some(NodeKind::Type(TypeNode::Aliased {
                    alias: *alias,
                    stands_for: s,
                }))
            }
            TypeNode::Defaulted { param, stands_for } => {
                let s = child(kb, subst, stands_for, w, &mut changed);
                Some(NodeKind::Type(TypeNode::Defaulted {
                    param: *param,
                    stands_for: s,
                }))
            }
            TypeNode::Arrow {
                param,
                result,
                effects,
                binders,
            } => {
                let (p, r, e) = (
                    child(kb, subst, param, w, &mut changed),
                    child(kb, subst, result, w, &mut changed),
                    child(kb, subst, effects, w, &mut changed),
                );
                // The arrow's own binders are places, not types, so σ / rigidify / δ-ground
                // have nothing to say about them: TRANSPLANTED, not rewritten.
                Some(NodeKind::Type(TypeNode::Arrow {
                    param: p,
                    result: r,
                    effects: e,
                    binders: binders.clone(),
                }))
            }
            TypeNode::Parameterized { base, bindings } => {
                // Proposal 074 stage 8 — A HIGHER-KINDED PARAMETER'S APPLICATION KEEPS ITS
                // HEAD, as its term twin's functor is never walked: walked, `Ref(F)` read as
                // `F`'s variable, so an open carrier's application headed by a variable and read
                // as no type (`?F[T = Int64]`, an `Error` to `extract_type`), and a filled one
                // took its constructor's keys by name. Grounding fills it with the constructor,
                // each argument at the open parameter of its name, as the term walk does
                // ([`apply_constructor`]; by name since WI-20261124-H31PJ). MEASURED, under
                // ANTHILL_TEST_NODE_CARRIER=1: `UseM`'s `lift(x: Int64) -> F[Int64] =
                // Mon.pure(x)` was refused, "expected ?F[T = Int64], got M[T = Int64]".
                let hk_head = match base {
                    TypeChild::Interned(t) => match kb.get_term(*t) {
                        Term::Ref(f) if is_higher_kinded_param(kb, *f) => Some(*f),
                        _ => None,
                    },
                    TypeChild::Node(_) => None,
                };
                let bs: Vec<(Symbol, TypeChild)> = bindings
                    .iter()
                    .map(|(s, c)| (*s, child(kb, subst, c, w, &mut changed)))
                    .collect();
                match hk_head {
                    Some(carrier) => {
                        let filled = if w.ground {
                            filled_constructor(kb, subst, carrier)
                        } else {
                            None
                        };
                        match filled.filter(|c| constructor_fits_slot_names(kb, c, carrier)) {
                            // The constructor applied by name, on this carrier: its written
                            // arguments, then each open parameter the slot's argument of its
                            // name.
                            Some(ctor) => {
                                changed = true;
                                let short = |kb: &KnowledgeBase, s: Symbol| {
                                    short_name_of(kb.local_name_of(s)).to_string()
                                };
                                let mut nb: Vec<(Symbol, TypeChild)> = Vec::new();
                                for (k, v) in &ctor.written {
                                    let key = kb.intern(&short(kb, *k));
                                    nb.push((key, value_to_type_child_at(kb, v, occ.span, occ.owner)));
                                }
                                for open in &ctor.open {
                                    let want = short(kb, *open);
                                    if let Some((_, c)) = bs.iter().find(|(k, _)| short(kb, *k) == want) {
                                        let key = kb.intern(&want);
                                        nb.push((key, c.clone()));
                                    }
                                }
                                Some(NodeKind::Type(TypeNode::Parameterized {
                                    base: TypeChild::Interned(kb.make_sort_ref(ctor.base)),
                                    bindings: nb,
                                }))
                            }
                            None => Some(NodeKind::Type(TypeNode::Parameterized {
                                base: base.clone(),
                                bindings: bs,
                            })),
                        }
                    }
                    None => {
                        let b = child(kb, subst, base, w, &mut changed);
                        Some(NodeKind::Type(TypeNode::Parameterized {
                            base: b,
                            bindings: bs,
                        }))
                    }
                }
            }
            TypeNode::EffectsRows { effects_expr } => {
                let e = child(kb, subst, effects_expr, w, &mut changed);
                Some(NodeKind::Type(TypeNode::EffectsRows { effects_expr: e }))
            }
            // WI-1083 — σ DOES NOT WALK UNDER A ∀, and that is a decision rather than
            // an omission: a `PolyType`'s binders are bound, so a σ that happened to
            // carry one of them would substitute under its own binder (capture). The
            // body's genuinely free variables lose nothing by it, because every
            // consumer instantiates the ∀ away first
            // ([`instantiate_poly_type`]) and what a σ walk meets downstream is the
            // instantiated body. Joins `Denoted` / `ExprCarried`, which decline for their
            // own reasons. (`NamedTuple` USED to be in this list and no longer is —
            // WI-20260904-02ERR gave it a walking arm above.)
            // WI-20260904-02ERR — A NAMED TUPLE'S FIELDS ARE WALKED. It used to join the
            // decliners above, and its "own reason" was never written down because it did
            // not have one: WI-361 carries `fields` as a `Value`-carried
            // `List[NamedTupleElement]` rather than as `TypeChild` children, so the
            // `child` helper this function is built on had nothing to walk — an omission
            // wearing a decision's clothes.
            //
            // IT WAS UNREACHABLE UNTIL A VARIABLE COULD RIDE THIS CARRIER. A tuple whose
            // field types were all ground stayed HASH-CONSED, and `walk_type_deep_g`
            // resolved its vars structurally; only a `denoted` field forced the occurrence
            // form, and a `denoted` carries no type var to resolve. Once a per-site type
            // variable stopped being interned, `(a: Int64, b: ?param)` took the occurrence
            // carrier and its `?param` stopped resolving — MEASURED as a WRONG ACCEPT, not
            // a crash: `both_halves_of_a_solved_arrow_resolve_together` LOADED
            // `Function[A = Int64, B = (a: Int64, b: String)]` whose body pins `b` to
            // `Int64`.
            //
            // `walk_type_deep_value_g` is the right walk and already total over the shapes
            // in that list — it descends `Value::Entity` (WI-20260904-B1KFS) and resolves a
            // `Value::Var` child (the arm below it), which are exactly the element records
            // and the field types.
            //
            // REBUILT UNCONDITIONALLY. The other arms set `changed` by comparing children,
            // but WI-486 left ONE `Value` comparator and it is not a cheap structural
            // equality — so this arm pays a rebuild of the tuple occurrence rather than a
            // deep compare to decide whether to. Correct either way; the share-preservation
            // the sibling arms get is what is given up.
            TypeNode::NamedTuple { fields } => {
                let walked = deep_value(kb, subst, fields, w);
                changed = true;
                Some(NodeKind::Type(TypeNode::NamedTuple { fields: walked }))
            }
            TypeNode::Denoted { .. } | TypeNode::ExprCarried { .. } | TypeNode::PolyType { .. } => {
                None
            }
        },
        NodeKind::EffectExpr(node) => match node {
            EffectExprNode::Merge { left, right } => {
                let (l, r) = (
                    child(kb, subst, left, w, &mut changed),
                    child(kb, subst, right, w, &mut changed),
                );
                Some(NodeKind::EffectExpr(EffectExprNode::Merge {
                    left: l,
                    right: r,
                }))
            }
            EffectExprNode::Present { label } => {
                let l = child(kb, subst, label, w, &mut changed);
                Some(NodeKind::EffectExpr(EffectExprNode::Present { label: l }))
            }
            EffectExprNode::Guarded { label, guard } => {
                // Substitute the label (a `TypeChild`, like `Present`); the guard
                // `Value` is inert phase-1 metadata (decompose treats guarded as
                // present), carried unchanged. (This used to cite `TypeNode::NamedTuple`
                // as the precedent; that arm now walks its fields — WI-20260904-02ERR —
                // so the reason here stands on the guard's own inertness alone.)
                let l = child(kb, subst, label, w, &mut changed);
                Some(NodeKind::EffectExpr(EffectExprNode::Guarded {
                    label: l,
                    guard: guard.clone(),
                }))
            }
            EffectExprNode::Absent { label } => {
                let l = child(kb, subst, label, w, &mut changed);
                Some(NodeKind::EffectExpr(EffectExprNode::Absent { label: l }))
            }
            EffectExprNode::Open { tail } => {
                let t = child(kb, subst, tail, w, &mut changed);
                Some(NodeKind::EffectExpr(EffectExprNode::Open { tail: t }))
            }
            EffectExprNode::EmptyRow => None,
        },
        _ => None,
    };
    match rebuilt {
        Some(kind) if changed => Rc::new(NodeOccurrence {
            kind,
            span: occ.span,
            owner: occ.owner,
        }),
        _ => Rc::clone(occ),
    }
}

/// A type [`splice_non_term_bindings`] produced, placed as a child of a type occurrence. A
/// term and an occurrence are children as they are — an occurrence-carried binding stays
/// one, UNINTERNED. An application rebuilt around one (a `Value::Entity`: `Option[T = A]`
/// with `A` bound to `Foo[T = Int64, N = 3]`) takes the builders' carrier through their one
/// owner ([`type_child_value`] → [`entity_type_on_builders`]) — it was LOWERED to a term here,
/// a local copy of the conversion the builders now make (WI-20260930-FZA6H). An error, naming
/// why, only when it is not a type.
fn spliced_type_child(kb: &mut KnowledgeBase, v: &Value) -> Result<TypeChild, String> {
    match v {
        Value::Term { id, .. } => Ok(TypeChild::Interned(*id)),
        Value::Node(occ) => Ok(TypeChild::Node(Rc::clone(occ))),
        other => type_child_value(kb, other.clone()).map(|t| value_to_type_child(kb, &t)),
    }
}

/// WI-342 env data-flow: resolve sort-level type params in a carrier-agnostic
/// constructor field type through the pattern subst (`case some(name)` over
/// `Option[T = String]` resolves `name`'s declared `T` to `String`). A field's
/// top-level type-param var is resolved through the subst via [`resolve_as_value`]
/// (so a `Value::Node` type-param value — a denoted-bearing arg — is surfaced as a
/// Node, not dropped); a ground binding routes through [`walk_type`] as before. A
/// `Value::Node` field carries `Ref`s, not type-param vars, so it is returned as-is
/// (same rationale as [`walk_type_deep_value`]).
pub(super) fn walk_type_value(kb: &KnowledgeBase, subst: &Substitution, ty: &Value) -> Value {
    // Iterative + cycle-guarded (WI-417), mirroring `walk_type`: follow a
    // `Value::Term(Var)` binding chain via `resolve_as_value`. A field type that
    // is itself a type-param var resolves through the subst's `Value` binding,
    // which may be a `Value::Node` (carried, not re-grounded). A non-var /
    // unbound term falls to the TermId walk; a `Value::Node` ends the chain. A
    // CYCLIC substitution (those vars are all unified) returns a representative
    // instead of recursing forever.
    let mut cur = ty.clone();
    let mut visited: SmallVec<[VarId; 4]> = SmallVec::new();
    loop {
        let t = match &cur {
            Value::Term { id: t, .. } => *t,
            _ => return cur,
        };
        let vid = match kb.get_term(t) {
            Term::Var(Var::Global(vid)) => *vid,
            _ => return Value::term(walk_type(kb, subst, t)),
        };
        if visited.contains(&vid) {
            return cur;
        }
        match subst.resolve_as_value(vid) {
            Some(bound) => {
                visited.push(vid);
                cur = bound.clone();
            }
            None => return Value::term(walk_type(kb, subst, t)),
        }
    }
}

/// DEEP counterpart of [`walk_type_value`] for a constructor pattern's field
/// type. [`walk_type_value`] resolves only a TOP-LEVEL type-param var; a
/// PARAMETERIZED field type (`recw.source: Stream[T = T, E = E]`) carries its
/// type-param vars NESTED in the `Fn`'s named_args, which the shallow
/// [`walk_type`] leaves untouched — so destructuring `case recw(src)` over a
/// `Rec[T = Elem, E = Eff]` scrutinee left `src : Stream[T = ?_, E = ?_]`
/// instead of threading the carrier's element/effect in (WI-413; the same gap
/// also blocked a `List`-impl `split -> Option[(T, List)]` from threading its
/// destructured head). Recurse into the parameterized type's children while
/// preserving the top-level `Value::Node` surfacing (a denoted-bearing
/// type-param value is carried, not re-grounded).
pub(super) fn walk_pattern_field_type_deep(
    kb: &mut KnowledgeBase,
    subst: &PatternSubst,
    ty: &Value,
) -> Value {
    match subst.apart(kb) {
        Some((apart, at)) => {
            let ty = pattern_field_type_through(kb, &apart, ty);
            pattern_field_type_through(kb, &at, &ty)
        }
        None => pattern_field_type_through(kb, subst.as_built(), ty),
    }
}

/// [`walk_pattern_field_type_deep`]'s walk through one substitution.
fn pattern_field_type_through(kb: &mut KnowledgeBase, subst: &Substitution, ty: &Value) -> Value {
    // Top-level type-param var → resolve through the subst's `Value` binding
    // first, so a `Value::Node` (denoted) binding surfaces rather than being
    // dropped by the term-only deep walk (which keeps a Node-bound var).
    // Iterative + cycle-guarded (WI-417): a cyclic `Value::Term(Var)` chain
    // returns its representative rather than recursing forever.
    let mut cur = ty.clone();
    let mut visited: SmallVec<[VarId; 4]> = SmallVec::new();
    loop {
        let Value::Term { id: t, .. } = &cur else {
            break;
        };
        let Term::Var(Var::Global(vid)) = kb.get_term(*t) else {
            break;
        };
        let vid = *vid;
        if visited.contains(&vid) {
            break;
        }
        match subst.resolve_as_value(vid) {
            Some(bound) => {
                visited.push(vid);
                cur = bound.clone();
            }
            None => break,
        }
    }
    // Otherwise deep-walk: a parameterized `Fn` has its type params resolved in
    // every nested position; a ground term / `Value::Node` is returned as-is.
    let walked = walk_type_deep_value(kb, subst, &cur);
    // Proposal 074 stage 8 (H4's rule): a field applying its sort's higher-kinded parameter is at
    // the constructor the scrutinee's type fills it with, applied by order — `case optT(run)` over
    // an `OptionT[F = List, T = Int64]` binds `run: List[Option[Int64]]`. Found by part 6's
    // /code-review: the walk left the application's head, and `run` was `F[Option[Int64]]`, the
    // sort's own `F`, refused against `List[Option[Int64]]`.
    fill_higher_kinded_heads(kb, subst, &walked).unwrap_or(walked)
}
