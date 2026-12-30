//! The iterative typer's VISIT half: `visit_type` pushes a node's children with their
//! hints; plus reassembly of rewritten children and `@[simp]` firing.

use super::*;

/// Dispatch a single Visit: produce a leaf TypeResult directly,
/// delegate to a recursive helper, or push a Build frame + child
/// Visits for the env-changing Let / Match / Lambda cases.
pub(super) fn visit_type(
    kb: &mut KnowledgeBase,
    occ: Rc<NodeOccurrence>,
    env: Env,
    expected: Option<Value>,
    // WI-283: the `@[simp]` fire-fuel for this node; passed unchanged to
    // child Visits and to the Apply/Constructor/Let/Match build frames so
    // a fire can spend it (`fuel - 1`) when it re-`Visit`s the RHS.
    fuel: usize,
    // WI-1104: where this node sits in its rule body ([`NodePos`]). Passed on to the
    // three build frames that can BE a rule-body goal (`Apply` / `ApplyHints` /
    // `DotApply`); a CHILD visit is data by construction and takes `NodePos::Value` from
    // [`push_visit`] without being told.
    pos: NodePos,
    // WI-20260904-50B2K part (c), step 2 — the walk's inference state, for the ONE reader
    // in this function: `check_bare_ref`'s env-var path, which ∀-eliminates a generalized
    // lambda and must tell the walk it did (`note_instantiation`). It is `&mut` rather
    // than a return channel because the elimination happens inside a three-way dispatch
    // whose other arms have nothing to report.
    solving: &mut WalkSolutions,
    work: &mut Vec<TypeWorkOp>,
    results: &mut Vec<Result<TypeResult, TypeError>>,
) {
    // Expr / MatchBranch don't derive Clone (Expr's classification
    // RefCell + the implicit sharing through Rc), so we match by
    // reference and `Rc::clone` / hand-clone the slots we need.
    let occ_span = Some(occ.span.span);
    let expr = match &occ.kind {
        NodeKind::Expr { expr, .. } => expr,
        NodeKind::RuleHead { .. }
        | NodeKind::Pattern { .. }
        | NodeKind::Type(_)
        | NodeKind::EffectExpr(_) => {
            // RuleHead never appears in op/rule body position; Pattern
            // is reached via its parent Expr's pattern slot and handled
            // there, not as a typing target on its own (WI-318).
            // WI-342: Type/EffectExpr occurrences are type-level data,
            // not an expression typing target.
            results.push(Err(TypeError::BottomExpr { span: occ_span }));
            return;
        }
    };
    // The children of a compound expression are written as an operation body is, in a
    // rule body too.
    let mut env = env.under(&occ);
    // What types the function values written in this node ([`Env::typed_at`]): this visit's
    // alone, and no child's until it is handed on.
    let typed_at = env.typed_at.take();
    match expr {
        // A rule's own term keeps a list, a set and a tuple as the node a clause is
        // matched on; an operation body writes each as a constructor. Where the text is
        // written as an operation body is, the constructor is what is typed, and what
        // the typed tree keeps ([`literal_as_constructor`]); in a rule's own term the
        // three literal arms below type the node. What this decides is the node the typed
        // tree keeps: eval constructs the constructor and has no case for the literal, and
        // a clause is matched on the literal. `()` is `Unit` on either node.
        // WI-20260926-QCJ0B — a set literal that is a set's value, in a rule's own term too:
        // written as an operation body is, so its constructor is desugared to the
        // construction of the provider its element type selects, evaluated whole.
        Expr::SetLit(_) if literal_is_a_set_value(kb, expected.as_ref()) => {
            let env = env.as_operation_body_text().typing_function_values_at(typed_at);
            let constructor = literal_as_constructor(kb, &occ);
            visit_type(kb, constructor, env, expected, fuel, pos, solving, work, results);
        }
        Expr::ListLit(_) | Expr::SetLit(_) | Expr::TupleLit { .. }
            if env.written_as_an_operation_body() =>
        {
            let env = env.typing_function_values_at(typed_at);
            let constructor = literal_as_constructor(kb, &occ);
            visit_type(kb, constructor, env, expected, fuel, pos, solving, work, results);
        }
        // ── Iterative cases ─────────────────────────────────────
        Expr::Let {
            pattern,
            value,
            body,
        } => {
            // WI-511: pattern is a Pattern-kind occurrence, read occurrence-native
            // by the env-extension helpers — no `pattern_to_term` bridge.
            let pattern = Rc::clone(pattern);
            // WI-819: the `: T` annotation comes off the PATTERN — the one
            // channel, read through the same `extract_pattern_type_ann` the
            // lambda arm uses. It used to come off an `Expr::Let.type_annotation`
            // that only a `let` had, which is why `let x: T` and `let (a, b): T`
            // behaved differently for no reason the author could see. Everything
            // downstream of this line (WI-399 projection elimination, WI-400
            // alias canonicalization, the value's expected type, and the
            // WI-379 conformance check at `LetAfterValue`) is unchanged.
            let annotation =
                extract_pattern_type_ann(&pattern).and_then(|ann| pattern_annotation_value(kb, ann));
            // WI-399: discharge an expression-carried projection (`s.cell.T`) in the
            // let annotation HERE, where `env` resolves the receiver's type — the
            // let-binding peer of the op-call elimination in `check_apply_iter`. The
            // eliminated type then feeds BOTH the value's expected (below) and the
            // value-vs-annotation conformance at `LetAfterValue`, so a concrete
            // projection annotation (`s.cell.T` = `String`) checks the value against
            // `String`, not the opaque projection. A projection whose receiver type is
            // NOT concretely known in scope (a bare / abstract receiver, a missing
            // member) is a LOUD error here — never silently leaked to `unify_types`
            // (which now refuses an un-eliminated projection head, the WI-399 safety
            // net). [`read_written_annotation`] reads the receivers off the env's
            // `var_bindings`, the `Symbol -> type` resolver (the analog of `param_to_arg_type`).
            // WI-819: the elimination below REWRITES the annotation, and the
            // pattern is now where the binder reads it from — so the rewritten
            // type is written BACK onto the pattern (`pattern` is rebound). Left
            // un-rewritten, `bind_and_label_pattern` would compare the
            // eliminated context type against the raw `s.T` and report the WI-794
            // binder contradiction between a type and itself.
            let mut pattern = pattern;
            let annotation = match annotation {
                Some(ann) if value_contains_projection(kb, &ann) => {
                    let var = extract_pattern_var_name(&pattern).unwrap_or_else(|| kb.intern("_"));
                    let ctx = TypeErrorContext::LetBinding { var };
                    // A projection off a name that denotes a sort is that sort's member
                    // (`dd.T` under `let dd = D` is `D.T`, where the receiver's type, `Type`,
                    // has no member `T`); a let-aliased receiver is the path it names (WI-400
                    // increment C: `let y = z; let k: y.M` reads `y.M` as `z.M`). WI-459: a
                    // let-annotation is a BODY-site projection — the receiver is the in-scope
                    // value itself, there is no call argument to re-key to.
                    match read_written_annotation(kb, &env, &ann, &ctx, &occ) {
                        Ok(elim) => {
                            // WI-1059: the rewrite lands in the STORED tree (`LetFinal`
                            // reassembles the `Let` from its children so a rewrite in any
                            // of them propagates — WI-283), so it must not carry anything
                            // whose identity is PASS-LOCAL. A `Var::Rigid` is exactly that:
                            // it is minted fresh per body check, so a stored annotation
                            // holding one is stale the moment the pass ends, and a second
                            // `type_check_sorts` over the same KB compares it against that
                            // pass's rigids — `expected L[T = ?T], got L[T = ?T]`, two
                            // skolems rendering alike. MEASURED on `List.reverse`'s
                            // `let seed: List[T = xs.T] = nil`, and reachable on main by
                            // WRITING the parameter out (`xs: List[T = T]`); WI-1059 only
                            // made the bare spelling reach it too. The eliminated form is
                            // still what this pass CHECKS against — it just does not
                            // outlive the pass.
                            if !value_contains_rigid(kb, &elim) {
                                let ann_occ = value_to_pattern_annotation(kb, &elim, occ.span);
                                pattern = with_pattern_annotation(&pattern, ann_occ);
                            }
                            Some(elim)
                        }
                        Err(e) => {
                            results.push(Err(e));
                            return;
                        }
                    }
                }
                other => other,
            };
            // WI-20261001-89WZR: the annotation names the type parameters in scope as
            // the author wrote them; the value it is checked against, and expected of,
            // carries the body's rigids. Read at that level for this pass only — the
            // stored pattern keeps what was written.
            let annotation = annotation.map(|ann| written_type_at_body_rigids(kb, &env, &ann));
            let value_occ = Rc::clone(value);
            let body_occ = Rc::clone(body);
            // WI-270: value's expected is the let's annotation only —
            // the outer `expected` doesn't constrain `let x = e` since
            // `e`'s type isn't required to match the let-expression's
            // result type. The let's own `expected` instead flows
            // through to the body.
            work.push(TypeWorkOp::Build(TypeBuildFrame::LetAfterValue {
                occ: Rc::clone(&occ),
                pattern,
                annotation: annotation.clone(),
                body_occ,
                body_expected: expected,
                fuel,
                // WI-537: stash the let-site Γ before `env` moves into the value
                // visit — the body rebuilds its `Env` from the value's result
                // types under this same flow.
                outer_flow: env.flow.clone(),
            }));
            // WI-342 S4a: the let-annotation is a carrier-agnostic `Value` and IS
            // the value's expected type (WI-270) — thread it directly.
            push_visit(work, value_occ, env, annotation, fuel);
        }
        Expr::Match {
            scrutinee,
            branches,
        } => {
            let scrutinee_occ = Rc::clone(scrutinee);
            let branches_cloned: Vec<MatchBranch> = branches
                .iter()
                .map(|b| MatchBranch {
                    pattern: Rc::clone(&b.pattern),
                    guard: b.guard.as_ref().map(Rc::clone),
                    body: Rc::clone(&b.body),
                    span: b.span,
                })
                .collect();
            work.push(TypeWorkOp::Build(TypeBuildFrame::MatchAfterScrutinee {
                occ: Rc::clone(&occ),
                branches: branches_cloned,
                outer_env: env.clone(),
                body_expected: expected,
                fuel,
            }));
            push_visit_no_hint(work, scrutinee_occ, env, fuel);
        }
        Expr::Lambda { param, body } => {
            // WI-511: `param` is a Pattern-kind Rc<NodeOccurrence>, read
            // occurrence-native by the typer's pattern helpers — no
            // `pattern_to_term` bridge.
            let param = Rc::clone(param);
            let body_occ = Rc::clone(body);
            // The function type the lambda is checked against, in the lambda's own names
            // ([`in_lambda_binders`]): `takes(lambda (x: Box, y: x.E) -> y)` over `f: (x: Box,
            // y: x.E) -> x.E` reads the slot's `x.E` as the lambda's own.
            let expected =
                expected.map(|exp| in_lambda_binders(kb, &exp, &lambda_binder_slots(&param)));
            // Each binder that writes its type is bound before any annotation is read, so one may
            // project another written after it (`lambda (y: x.E, x: Box) -> y`), as an operation's
            // parameter may (kernel-language §4.4); a cycle is refused, as an operation's is. Bound
            // where the lambda's own types are read ([`read_list_in_order`]), and in the body, where
            // the binder check reads the annotations too, at the type each has from its turn on,
            // closed once ([`closed_binder_types`], WI-20261121-204T6). Only where an annotation
            // projects a sibling: otherwise the binders are read as they always were.
            let binders = written_binder_annotations(kb, &env, &param);
            let written: Vec<(Symbol, Value)> =
                binders.iter().map(|w| (w.name, w.ty.clone())).collect();
            if let Some(cycle) = param_projection_cycle(kb, &written) {
                let mut names: Vec<String> =
                    cycle.iter().map(|s| kb.local_name_of(*s).to_owned()).collect();
                names.extend(names.first().cloned());
                results.push(Err(projection_type_error(
                    &TypeErrorContext::BinderAnnotation { binder: cycle[0] },
                    occ_span,
                    &format!(
                        "cyclic projection among a lambda's parameters: {} — a parameter's type \
                         may project another parameter, not form a cycle",
                        names.join(" -> ")
                    ),
                )));
                return;
            }
            let projects_sibling = projects_a_sibling(kb, &binders);
            // The expected function's `A`, the checking direction (`let f: Function[A, B] =
            // lambda q -> ...` threads `Function[A, B]` here as `expected`).
            let context_a = expected
                .as_ref()
                .and_then(|exp| extract_function_param_type(kb, exp));
            // Where the lambda takes an `A` — the ladder below, where the parameter list writes no
            // type of its own — its binders are typed at its components, and nothing of the list
            // is read before they are bound. Else the list's annotations are read now, in order,
            // each binder's type closed once, and the lambda's own tuple is what they read
            // ([`read_list_in_order`], WI-20261121-204T6).
            let takes_context = context_a.as_ref().is_some_and(|a| {
                extract_pattern_type_ann(&param).is_none() && context_fits_lambda(kb, a, &param)
            });
            let closed_early = if projects_sibling && !takes_context {
                read_list_in_order(kb, &env, &binders)
            } else {
                HashMap::new()
            };
            // The lambda's own tuple keeps each projection off a binder of the list the arrow's
            // own, read where the lambda is applied, and the binders are typed at the annotations
            // as the body reads them (WI-20261121-XS9YD).
            let own_components: HashMap<usize, Value> = closed_early
                .values()
                .map(|c| (c.at, c.component.clone()))
                .collect();
            let body_components: HashMap<usize, Value> = closed_early
                .values()
                .map(|c| (c.at, c.read.clone()))
                .collect();
            // Lambda param type, in priority order:
            //   1. explicit annotation on the pattern,
            //   2. the expected arrow's param slot (checking direction —
            //      e.g. `let f: Function[A, B] = lambda q -> ...` already
            //      threads `Function[A, B]` here as `expected`),
            //   3. a fresh LOGIC variable (synthesis — left for body usage and
            //      the eventual call site to pin via unification).
            // WI-20260904-50B2K: rung 3 used to mint a `type_var`, which the line
            // above already said was wrong — a `type_var` CANNOT be pinned by
            // unification. See the mint site below.
            // Previously this used only (1), so an unannotated lambda left
            // its param unbound in the body env and every reference to it
            // failed resolution as `UnresolvedName`.
            // WI-342: the param type is carrier-agnostic (`Value`) — the env binds
            // it directly, and `LambdaBody` builds the arrow's param slot from it
            // (a `Value::Node` denoted-bearing param is carried, not re-grounded).
            // WI-511 / WI-819: the annotation rides the Pattern occurrence's
            // `type_ann` child — the ONE channel, read through the same
            // `extract_pattern_type_ann` the `Expr::Let` arm uses, and decoded by
            // the same `pattern_annotation_value`.
            //
            // The comment this replaces claimed "the grammar's `pattern_var`
            // doesn't surface one today, so this is normally None". That was
            // FALSE before WI-819 and is doubly so now: WI-517's `typed_binder`
            // (`lambda (x: T) -> …`, `lambda (a: A, b: B) -> …`) has surfaced one
            // since it landed — it is the very feature this ladder's rung (1)
            // exists for.
            //
            // Reads through `pattern_annotation_value` rather than a bare
            // `occurrence_to_term`, so a `denoted`-bearing annotation keeps its
            // `Value::Node` carrier instead of being flattened to `Value::Term`
            // (the carrier is information — see that function).
            // WI-20261001-89WZR: at the body's parameters, as the `let` arm reads its own.
            let ann_type: Option<Value> = extract_pattern_type_ann(&param).and_then(|ann_occ| {
                let written = pattern_annotation_value(kb, ann_occ)?;
                Some(written_type_at_body_rigids(kb, &env, &written))
            });
            // Each projection read where it is written ([`read_written_annotation`]) — the
            // reading `bind_and_label_pattern` makes of this same annotation before comparing it
            // with `param_type`, so at arity 1 the two are one type. WI-20261103-SG16K: this arm
            // read only the projections off a name that denotes a sort, so `lambda (s: List[T =
            // x.E])` under `x: Leaf[E = Int64]` was compared as `List[T = x.E]` with the binder's
            // own `List[T = Int64]` and refused.
            let ann_type = match ann_type {
                Some(ann) if value_contains_projection(kb, &ann) => {
                    let binder =
                        extract_pattern_var_name(&param).unwrap_or_else(|| kb.intern("_"));
                    let ctx = TypeErrorContext::BinderAnnotation { binder };
                    match read_written_annotation(kb, &env, &ann, &ctx, &occ) {
                        Ok(ann) => Some(ann),
                        Err(e) => {
                            results.push(Err(e));
                            return;
                        }
                    }
                }
                other => other,
            };
            // THE APPLICATION MATCH AT THE PATTERN (kernel-language §4.4): a lambda's tuple is
            // its pattern's, so `lambda (a, b, c)` given where `A = (Int64, Int64)` is refused
            // here, three binders meeting two components — WI-801's check, which no count
            // beside the tuple states any more. Only a GROUND `A` is judged: one still holding
            // a variable (a callee's type parameter, a hint no argument has pinned) may yet be
            // a tuple of this width.
            if let (Some(a), None) = (&context_a, &ann_type) {
                if !context_fits_lambda(kb, a, &param) && resolved_type_is_ground(kb, a) {
                    if let Some(own) = lambda_own_tuple(kb, &env, &param, &own_components) {
                        results.push(Err(TypeError::TypeMismatch {
                            site: TypeError::here(),
                            span: Some(param.span.span),
                            context: TypeErrorContext::PatternPosition {
                                pattern: WrittenPattern::Tuple,
                            },
                            expected: a.clone(),
                            quoted: None,
                            actual: own,
                        }));
                        return;
                    }
                }
            }
            // `param_type` is the arrow's `A`; `binder_type` what the binder is typed at in the
            // body. They differ only where a one binder written with its type takes a wider `A`.
            let (binder_type, param_type): (Option<Value>, Value) = match ann_type {
                // ONE BINDER WRITTEN WITH ITS TYPE, at a tuple `A` its annotation admits by the
                // tuple match: the lambda takes the whole tuple, and a component its own type
                // does not name is dropped (rule 6 of proposal 002, kernel-language §4.4), so
                // the lambda's arrow is at `A` itself and stands where `A` is expected — `lambda
                // (p: (age: Int64)) -> p.age` at `A = (age: Int64, name: String)` — while the
                // binder keeps the type it wrote: `p.name` is refused there, as it is where the
                // same lambda is bound by a `let`. An `A` the annotation does not admit leaves
                // the annotation, which the slot's relation then refuses (WI-794). Only a GROUND
                // tuple, so a hint still holding a variable never displaces what the binder
                // wrote.
                Some(ann) => match context_a {
                    Some(a)
                        if matches!(extract_type(kb, &a), TypeExtractor::NamedTuple(_))
                            && resolved_type_is_ground(kb, &a)
                            && types_compatible(kb, &mut Substitution::new(), &a, &ann) =>
                    {
                        (Some(ann), a)
                    }
                    _ => (None, ann),
                },
                None => match context_a
                    .filter(|a| context_fits_lambda(kb, a, &param))
                    // WI-20261012-80259: a literal or an applied constructor written as the
                    // parameter says what the parameter is.
                    .or_else(|| pattern_own_type(kb, &param))
                {
                    Some(a) => (None, a),
                    // A list of binders with no fitting context: its own tuple, of what each
                    // binder writes ([`lambda_own_tuple`]); where its annotations project one
                    // another, the binders are typed at them as the body reads them.
                    None => match lambda_own_tuple(kb, &env, &param, &own_components) {
                        Some(own) => {
                            let body = (!closed_early.is_empty())
                                .then(|| lambda_own_tuple(kb, &env, &param, &body_components))
                                .flatten();
                            (body, own)
                        }
                        None => (None, {
                    // WI-20260904-50B2K — SYNTHESIS MINTS THE ENGINE'S OWN VARIABLE, and
                    // the two forms answer different questions. A `type_var` means "no
                    // type is available here": INERT by design, compatible with anything
                    // WITHOUT committing (`KnowledgeBase::make_type_var`'s doc, the M6
                    // flounder posture), which is right for `value_type_term`'s runtime
                    // fallback — a run-time reader must not commit what typing never
                    // decided — and wrong here. An un-annotated binder is not a type
                    // nobody could name; it is a type TO BE INFERRED, and inference is
                    // exactly what must commit. Note the ladder comment above stated that
                    // intent all along ("to pin via unification") while the mint could
                    // not honour it.
                    // NOT INTERNED — WI-20260904-02ERR delivered the carrier this site was
                    // waiting for. `kb.fresh_var` mints a brand-new `VarId` every time, so
                    // the old `Value::term(type_param_var_term(..))` took that function's
                    // `alloc` fallback on EVERY un-annotated binder and left a refcounted
                    // `Term::Var` nothing releases — one pinned `TermStore` slot per binder
                    // PER LOAD, unbounded in a process that loads repeatedly, against
                    // CLAUDE.md's rule that transient terms are not interned.
                    //
                    // `Value::Var` IS THE CARRIER NOW, and the note this replaces was right
                    // that it used to fail: `value_to_type_child` called a `Var` in a type
                    // slot "a typer bug". It no longer does — it routes through
                    // `KnowledgeBase::type_var_child`, which gives a per-site `Global` the
                    // `TypeNode::Var` occurrence carrier and leaves a shared `DeBruijn`
                    // interned. A BARE type variable in VALUE position stays `Value::Var`,
                    // which is what σ already substitutes; the occurrence form is the
                    // NESTED spelling, minted at that narrowing seam.
                    let fresh = kb.intern("?param");
                    let vid = kb.fresh_var(fresh);
                    Value::Var(Var::Global(vid))
                        }),
                    },
                },
            };
            let binder_type = binder_type.unwrap_or_else(|| param_type.clone());
            // The body's environment, and each binder of a list that projects itself bound in it at
            // its type closed once, before any of their annotations is read in it: a forward one
            // reads its sibling at the type the sibling has from its turn on, and the binder takes
            // that type at its turn ([`closed_binder_types`], WI-20261121-204T6).
            let closed = if projects_sibling {
                let Some(closed) =
                    closed_binder_types(kb, &binders, &binder_type, &param, &closed_early)
                else {
                    results.push(Err(projection_type_error(
                        &TypeErrorContext::BinderAnnotation { binder: binders[0].name },
                        occ_span,
                        "a list of binders that project one another is typed at no tuple of its \
                         width, or at another than the one its annotations were read at",
                    )));
                    return;
                };
                Some(closed)
            } else {
                None
            };
            let mut lambda_env = (*env).clone();
            for (name, ty) in closed.iter().flatten() {
                lambda_env.bind_var(*name, ty.clone());
                lambda_env.clear_receiver_alias(*name);
            }
            // What the body incurs is the function's row, incurred where it is applied.
            lambda_env.hold_to_guarded_row(None);
            // Proposal 050.1: the lambda's scope begins here — its parameters and its body's
            // names are bound from now on.
            let memory_mark = lambda_env.memory_mark();
            // WI-794: at arity 1 the binder is typed at its annotation (`binder_type`, which
            // the arrow's `A` widens only where the annotation admits a wider slot), so the two
            // agree and nothing fires here — that case is rejected one altitude up, by the
            // whole-arrow subsumption at the argument position, and keeps its existing
            // diagnostic. At arity 2+ `param_type` comes
            // from the CONTEXT and the per-binder annotations are compared against its
            // components; this is the channel WI-794 measured as unchecked.
            let mut binder_errors = Vec::new();
            let mut param_repoints: Vec<(Symbol, Symbol)> = Vec::new();
            // WI-20260904-34J8Z: the shapes this lambda's patterns record from here on — its
            // parameters' and its body's — are frozen where its body ends.
            let shape_mark = solving.shapes.len();
            let mut shapes = Vec::new();
            let param = bind_and_label_pattern(
                kb,
                &mut lambda_env,
                &param,
                Some(binder_type),
                // A parameter is no path of the body's.
                None,
                // WI-20260827-EJ5F5: a lambda parameter BINDS. `lambda red -> …` over a
                // `C` must be a total function of `C`, so a name colliding with one of
                // `C`'s constructors is still the binder the author wrote — and nothing
                // is rewritten, so nothing has to be re-pointed. Asserted rather than
                // asserted-in-a-comment: an empty sink is what makes discarding it safe.
                PatternRole::ParameterList,
                // WI-20261001-80ZV8: a parameter's type is DECLARED — its annotation, or
                // the parameter slot of the arrow the lambda is checked against — so a
                // slot it leaves open is any instance, never the bottom type.
                BinderOf::Declaration,
                &mut param_repoints,
                // WI-20260904-50B2K: the SEED, and it is only ever read when
                // `param_type` gives a sub-pattern nothing. Nothing encloses a lambda's
                // parameter list, so there is no question to inherit — the tuple arm
                // below answers for the components from `param_type` itself, which is a
                // fresh variable exactly when rung 3 minted it.
                UnpinnedBinder::Unnameable,
                &mut binder_errors,
                &mut shapes,
                closed.as_ref(),
            );
            debug_assert!(
                closed_early
                    .iter()
                    .filter(|(_, c)| c.refused)
                    .all(|(name, _)| binder_errors.iter().any(|e| binder_refused(e, *name))),
                "an annotation the list's reading in order could not read is refused by the binder check"
            );
            solving.shapes.extend(shapes);
            debug_assert!(
                param_repoints.is_empty(),
                "WI-20260827-EJ5F5: a parameter binds, and must never rewrite",
            );
            // Proposal 073 §2: a parameter typed at a spec over a parameter is an instance, and
            // the body's calls at its carrier read the slot its application fills.
            let instances = lambda_instance_requires(kb, &lambda_env, &param);
            occ.set_instance_binders(
                (!instances.is_empty()).then(|| lambda_env.hold_instance_binders(kb, instances)),
            );
            // WI-270: if expected is `arrow(param, result, effects)`,
            // decompose and pass `result` to the body. Mismatching
            // shapes (or `None`) leave the body without a hint. WI-342 S3a: the
            // body's expected hint is a carrier-agnostic `Value` — no re-ground.
            let body_expected = expected
                .as_ref()
                .and_then(|exp| arrow_parts(kb, exp).map(|(_, ret, _)| ret));
            // The lambda body runs under the SAME Γ as the lambda site (the
            // binder narrows types, not the flow); capture it before `env` moves
            // into the frame.
            let body_env = env.with_types(lambda_env);
            work.push(TypeWorkOp::Build(TypeBuildFrame::LambdaBody {
                occ: Rc::clone(&occ),
                param_type,
                outer_env: env,
                binder_error: binder_errors.into_iter().next(),
                param,
                memory_mark,
                shape_mark,
            }));
            push_visit(work, body_occ, body_env, body_expected, fuel);
        }

        // ── Leaf cases ──────────────────────────────────────────
        //
        // ONE ARM, and the inner match is what keeps `Literal` compile-time exhaustive
        // here: it carries no wildcard, so a sixth literal kind is a build error at this
        // site rather than a runtime surprise. (It was NOT, until the unreachable
        // `Expr::Const(_) => BottomExpr` catch-all was removed: with that arm present a
        // new variant compiled clean here while nine other sites in the crate refused
        // it — measured.)
        //
        // `try_make_sort_ref_by_name`, NOT the infallible form (WI-913). The infallible
        // one mints an Unresolved sort out of a name that denotes nothing, and its own
        // doc names exactly this caller: "a typer arm then reads it as a real type".
        // `type_check_expr`/`type_check_node` are `pub` and a `KnowledgeBase::new()`
        // that never ran `register_prelude` is a legal state, so on such a KB every
        // integer literal would type as a freshly interned phantom `Int64` that unifies
        // with nothing — surfacing far away as an unexplained subsumption mismatch
        // instead of here, at the literal that caused it.
        //
        // A `BigInt` literal is one that exceeded `i64` at parse — it cannot be an
        // `Int` value, so it types as `BigInt`. (Previously lumped with `Int`; the
        // WI-379 args-before-expected order made that mis-typing visible — `100…0 +
        // 100…0` declared `-> BigInt` pinned `Numeric.T` to the literal's type from the
        // argument, so a literal typed `Int` made the sum `Int`, rejected against the
        // `BigInt` return.)
        Expr::Const(lit) => {
            let sort_name = match lit {
                Literal::Int(_) => "Int64",
                Literal::BigInt(_) => "BigInt",
                Literal::Float(_) => "Float",
                Literal::String(_) => "String",
                Literal::Bool(_) => "Bool",
            };
            match kb.try_make_sort_ref_by_name(sort_name) {
                Some(t) => results.push(Ok(TypeResult::pure(t, unwrap_env(env), Rc::clone(&occ)))),
                None => results.push(Err(TypeError::BottomExpr { span: occ_span })),
            }
        }
        // WI-714: a macro-spliced value's type belongs to its BUILDER, not the
        // typer — only `guarded_of` (which constructs the recipe) knows it. Read
        // the type the constructor stamped (`set_inferred_type`, carrier-neutral);
        // else adopt the context's expected type; else we genuinely don't know it
        // → loud error, never a fabricated one.
        //
        // 077 S3.5c item 6 — except a CLOSURE carried into a term built at run time. An
        // operation handed `f` builds `Holder(f: f, tag: "t")` and queries it, and the query
        // is typed as a rule body is: the closure carries no type, and a constructor's field
        // hints only a name or a lambda. It is the caller's value, typed where its builder
        // typed it, and stands here as a variable bound to it does: at a type of its own,
        // which the slot it fills fixes. MEASURED: refused as a post-elaboration form without
        // this (`wi_bxmpk_goal_value_carried_test`'s query rows).
        Expr::Spliced(carried) => match occ.inferred_type().or_else(|| expected.clone()) {
            Some(ty) => results.push(Ok(TypeResult::pure_value(
                ty,
                unwrap_env(env),
                Rc::clone(&occ),
            ))),
            None if matches!(carried, Value::Closure(_)) => {
                let name = kb.intern("closure");
                let ty = Value::Var(Var::Global(kb.fresh_var(name)));
                results.push(Ok(TypeResult::pure_value(ty, unwrap_env(env), Rc::clone(&occ))));
            }
            None => results.push(Err(TypeError::BottomExpr { span: occ_span })),
        },
        Expr::Ref(sym) => {
            let r = check_bare_ref(
                kb,
                &*env,
                &env.flow,
                *sym,
                occ_span,
                &occ,
                expected.as_ref(),
                None,
                solving,
            );
            results.push(r);
        }
        Expr::Ident(sym) => {
            let r = check_bare_ref(
                kb,
                &*env,
                &env.flow,
                *sym,
                occ_span,
                &occ,
                expected.as_ref(),
                None,
                solving,
            );
            results.push(r);
        }
        Expr::VarRef { name } => {
            // WI-275: thread the expected type so a bare operation reference in a
            // function-typed position is eta-lifted to a function value rather than
            // denoting its return type.
            let r = check_bare_ref(
                kb,
                &*env,
                &env.flow,
                *name,
                occ_span,
                &occ,
                expected.as_ref(),
                None,
                solving,
            );
            results.push(r);
        }

        // Proposal 055 §2 — a nominal type expression in value position, classified
        // by the LOADER. The typer's job here is what §1 calls VALIDATION, and it
        // starts at the arguments; the denotation is not re-decided.
        //
        // NOTHING PUSHES A `Type` HINT DOWN, and that absence is the point of the
        // increment: the WI-707 arm hinted every argument of a sort application with
        // `Type` so a bare sort name inside would read as one. It no longer needs to —
        // a nested nominal type is itself minted as an `Expr::TypeValue` by the same
        // loader rule that minted this node, so the reading is carried, not hinted.
        Expr::TypeValue {
            head,
            pos_args,
            named_args,
        } => {
            let head = *head;
            // Proposal 074 §1.1 — where a dictionary of its spec is expected, the application
            // is refused: it is a type, and a dictionary is `Dictionary.instance[…]()`.
            if let Some(refused) =
                spec_application_where_a_dictionary_is_expected(kb, &occ, head, expected.as_ref())
            {
                results.push(Err(refused));
                return;
            }
            let occ_clone = Rc::clone(&occ);
            work.push(TypeWorkOp::Build(TypeBuildFrame::TypeValue {
                occ: occ_clone,
                head,
                pos_args: pos_args.clone(),
                named_args: named_args.clone(),
                env: env.clone(),
            }));
            for (_, arg) in named_args.iter().rev() {
                push_visit(work, Rc::clone(arg), env.clone(), None, fuel);
            }
            for arg in pos_args.iter().rev() {
                push_visit(work, Rc::clone(arg), env.clone(), None, fuel);
            }
        }

        // ── Iterative Apply / Constructor ───────────────────────
        // Push child Visits for every arg in reverse so they pop in
        // forward order, then a Build frame that drains the
        // pre-computed arg results and runs the subst / dispatch /
        // classify logic without recursing through `type_check_node`.
        Expr::Apply {
            functor,
            pos_args,
            named_args,
            recv_type,
            ..
        } => {
            // A pair a goal holds as a value (WI-20261129-AAGB8): typed at its place, its
            // dictionary not read as the construction it is in an elaborated body.
            if is_instance_pair(kb, *functor, pos_args, named_args) {
                let r = type_instance_pair(kb, &occ, expected.as_ref(), occ_span)
                    .map(|ty| TypeResult::pure_value(ty, unwrap_env(env), Rc::clone(&occ)));
                results.push(r);
                return;
            }
            if let Some(lambda) = spec_member_as_lambda(
                kb,
                &occ,
                *functor,
                pos_args,
                named_args,
                recv_type.as_ref(),
                expected.as_ref(),
            ) {
                push_visit_at(work, lambda, env, expected, fuel, pos);
                return;
            }
            if let Some(r) = paren_less_member_as_function(
                kb,
                &*env,
                &env.flow,
                &occ,
                *functor,
                pos_args,
                named_args,
                recv_type.as_ref(),
                expected.as_ref(),
                solving,
            ) {
                results.push(r);
                return;
            }
            // WI-20260902-4NEKZ — A DOTTED PAREN-LESS CITATION OF A RULE IS THAT
            // RELATION, in a rule-body VALUE slot as in an operation body. The chain
            // survives to here only where the loader did NOT collapse it — an operation
            // body's is already a `var_ref` by `try_qualified_rule_ref`, and a logical
            // position's is already the bare name by 719FJ — so this rung is reached by
            // exactly the population that was walking into its own leaves and reporting
            // one false "unresolved name" per segment. See
            // [`dotted_citation_relation`] for the measurement and for why the repair is
            // the typer's rather than the loader's.
            //
            // THE SHAPE GATE IS AT THE CALL SITE, not only inside, because this arm
            // types EVERY application in every body: a converter-minted `field_access`
            // is binary and unnamed, so a node that is not keeps the two `usize`
            // compares and skips the call — and with it the by-name symbol lookup
            // `field_access`'s identity needs. Not a measured saving (a single suite
            // run cannot rank one this small: 326.36s before, 326.64s after, with five
            // tests added), just the cheap tests written first.
            if pos_args.len() == 2 && named_args.is_empty() {
                // A segment hidden from the scope the text is written in is refused before
                // the readings below, which look the whole name up without asking.
                if let Some(e) = dotted_name_hidden(kb, &*env, &occ) {
                    results.push(Err(e));
                    return;
                }
                if let Some(rel) = dotted_citation_relation(kb, &occ) {
                    let r = relation_reference_type(kb, rel, occ_span, &occ, None)
                        .map(|ty| TypeResult::pure_value(ty, unwrap_env(env), Rc::clone(&occ)));
                    results.push(r);
                    return;
                }
                // A dotted name of an OPERATION in a RULE BODY is read as its one-segment
                // name is, as the operation body reads the call the loader lowers the chain
                // to (`Loader::try_qualified_op_ref`, [`member_as_function`]) — WI-20260902-
                // CZJ2N for a nullary one, WI-20261030-4BXDW for the rest. At a parameter
                // that expects a function it is that function value, typed as the reference
                // the name is, which a call's stored fragment then applies (`apply1(S.twice,
                // 3, ?r)`); elsewhere one that takes arguments denotes nothing, as `twice`
                // does, and a nullary one is its CALL — the reading `seven` gets from the
                // loader and the chain gets from the resolver where it reduces it as an
                // operand (`reduce_dot_value`), typed as the call the operation body lowers
                // the chain to, which a call's stored fragment then makes; a chain inside a data
                // term the clause does not type (`?x <=> [S.seven, 1]`) stays the chain, as
                // §6.7 keeps it in a data slot. A fact pattern's
                // field is typed so too, as the one-segment name is — refused where it takes
                // arguments and the field's type is no function — and keeps the chain as its
                // term, the one its fact holds, as the relation rung above leaves it.
                //
                // RULE BODIES ONLY. An operation body never brings the chain here: its loader
                // has lowered it already. MEASURED REDUNDANT TODAY, and kept as the statement
                // of that scope: `loader_chain_dotted_name` needs the written-dot flag, and
                // only the rule-body walk (and the materializer it falls back on) sets it. It
                // becomes load-bearing the day an operation-body producer marks its dots too.
                if env.in_rule_body() {
                    if let Some((op, recv_type)) = dotted_citation_operation(kb, &*env, &occ) {
                        if let Some(r) = member_as_function(
                            kb,
                            &*env,
                            &env.flow,
                            &occ,
                            op,
                            recv_type.as_ref(),
                            expected.as_ref(),
                            solving,
                        ) {
                            results.push(r);
                            return;
                        }
                        // The nullary operation's call, typed as the node the operation body
                        // lowers the chain to, so a call's stored fragment makes it: `?r <=>
                        // idv(S.seven)` passed the chain to `idv`, where `idv(seven)` passes 7.
                        let pass = crate::kb::simp_rewrite::simp_pass(kb);
                        let call = NodeOccurrence::synthesized_expr_written(
                            Expr::Apply {
                                functor: op,
                                pos_args: Vec::new(),
                                named_args: Vec::new(),
                                type_args: Vec::new(),
                                recv_type,
                            },
                            Rc::clone(&occ),
                            pass,
                            occ.owner,
                            true,
                        );
                        push_visit_at(work, call, env, expected, fuel, pos);
                        return;
                    }
                }
                // A dotted name no reading above gave a value is refused once, as the name it
                // is, in both bodies: its segments are no values to type one by one. One with
                // a value prefix is the dot on that value, member by member, as the operation
                // body's walk builds it.
                match dotted_name_without_value(kb, &*env, &occ) {
                    Some(DottedNameReading::Refused(e)) => {
                        results.push(Err(e));
                        return;
                    }
                    Some(DottedNameReading::MembersOf { receiver, members }) => {
                        let pass = crate::kb::simp_rewrite::simp_pass(kb);
                        let dot = members.into_iter().fold(receiver, |receiver, name| {
                            NodeOccurrence::synthesized_expr_written(
                                Expr::DotApply {
                                    receiver,
                                    name,
                                    pos_args: Vec::new(),
                                    named_args: Vec::new(),
                                    type_args: Vec::new(),
                                },
                                Rc::clone(&occ),
                                pass,
                                occ.owner,
                                true,
                            )
                        });
                        push_visit_at(work, dot, env, expected, fuel, pos);
                        return;
                    }
                    None => {}
                }
            }
            // Proposal 069 §3 — a compound argument a default the call takes names is
            // bound to a local first, and the call is typed under the binding: the
            // default then names the local, and the argument is evaluated once.
            if let Some(bound) = bind_arguments_a_default_names(kb, &env, &occ) {
                push_visit_at(work, bound, env, expected, fuel, pos);
                return;
            }
            let functor = *functor;
            // WI-20260824-JM6ZW — NO SORT-APPLICATION HINT. A sort-headed bracket
            // application is an `Expr::TypeValue` by the time it is typed (proposal 055
            // §1: both bodies' walks record it, from the resolved head and the written
            // bracket), so a SORT-headed `Expr::Apply` is not a type application this arm
            // could re-read from the expected sort: it goes to `check_apply_iter` like
            // any other application, which refuses it as the call it is not.
            //
            // WI-657(5): keep `pos_args`/`named_args` as the borrowed pattern slots for
            // every local read AND the reversed push_visit loops; clone ONCE into the
            // Build frame below. Previously they were cloned into locals here and cloned
            // AGAIN into the frame — two SmallVec clones per Apply, ~1681+ execs.
            let occ_clone = Rc::clone(&occ);
            // WI-275: bidirectional inference for higher-order arguments. Look up
            // the callee's declared parameter types; a lambda or bare operation
            // reference in a function-typed slot gets that `Function[A, B, E]`
            // pushed in as its expected type (`hof_arg_hint`). The lambda then
            // types its parameter from `A` instead of leaving it an unconstrained
            // var (which makes an overloaded body call like `add(x, 1)` dispatch-
            // ambiguous), and a bare op name is eta-lifted to a function value.
            // Value/literal args take no hint, preserving the WI-379
            // args-before-expected order that lets their own type drive
            // dispatch. WI-427: a NESTED-CALL argument additionally gets the
            // declared param type as its hint when that type pins by equality
            // (fully ground) — the `expected → argument` half of bidirectional
            // inference (`nested_call_arg_hint`). The lookup is gated on the
            // call actually having a lambda/ref or nested-call argument.
            let has_hof_arg = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| is_hof_shaped(kb, a));
            let has_call_arg = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| {
                    matches!(
                        &a.kind,
                        NodeKind::Expr {
                            expr: Expr::Apply { .. },
                            ..
                        }
                    )
                });
            // WI-20260824-JM6ZW: a TYPE-VALUE argument no longer opens this lookup. It
            // did (`has_sort_arg`) only to feed the `Type` hint, which is gone; the
            // argument check reads the declared parameter on its own, so the lookup below
            // answers only the HINT question and validation never depended on it.
            //
            // WI-20260826-JSFHG: a CONSTRUCTOR argument needs the callee's declared param
            // type as its hint ([`variant_slot_arg_hint`]), so the param lookup must fire
            // for it too. `has_call_arg` sees only the `Expr::Apply` spelling; the
            // field-named build `takeRed(red(v: 1))` is an `Expr::Constructor` and matched
            // NONE of the gates, so its slot type was never looked up and the hint
            // was asked with `None`. The exact peer of `has_ctor_field` on the Constructor
            // arm.
            //
            // WHAT ELSE THIS UNGATES IS NOTHING, and the argument is worth stating because
            // widening a shared gate normally reaches every reader behind it: the calls
            // newly looking `op_info` up are exactly those with a constructor argument and
            // NO hof / call one, and each of the older hints requires
            // the argument shape whose absence defines that case — so on such a call they
            // still answer `None` with a real `pt` in hand. Only `variant_slot_arg_hint`
            // can fire here that could not before. (`inst` likewise: `known` is empty
            // whenever `has_hof_arg` is false, and nothing is instantiated from an empty map.)
            let has_ctor_arg = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| arg_is_constructor_application(kb, a));
            // WI-821: keep the WHOLE record — `known_arg_types_and_staged` reads
            // `type_params` besides `params`, and re-looking the record up there
            // would clone every field a second time per hof-bearing call.
            // A function value held in a construction or a literal (`some(tyOf)`, `[λ]`) is
            // typed at the instance its slot has, which a sibling may fix: it stages that
            // sibling as a callback argument does ([`arg_holds_function_value`]).
            let has_fn_value_arg = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| !is_hof_shaped(kb, a) && arg_holds_function_value(kb, a));
            // Proposal 074 §1.1: a spec application at a parameter typed at its sort with a
            // dictionary is hinted with that type ([`spec_instance_arg_hint`]), so that it is
            // refused naming `Dictionary.instance[…]()`; any other type value opens nothing.
            let has_spec_application_arg = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| yields_spec_application(kb, a, None));
            // A literal of a rule's own term or of a contract, where its slot may say that a value
            // it holds is an option's payload ([`option_payload_hint`]). An operation body's is a
            // constructor.
            let has_payload_arg = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| {
                    matches!(
                        a.as_expr(),
                        Some(Expr::ListLit(_) | Expr::SetLit(_) | Expr::TupleLit { .. })
                    ) && fills_an_option_field_with_a_computed_value(kb, a)
                });
            let reads_params = has_hof_arg
                || has_call_arg
                || has_ctor_arg
                || has_fn_value_arg
                || has_spec_application_arg
                || has_payload_arg;
            // WI-20261013-M32C2: WHAT THE CALLEE IS decides where its slots are read. A value
            // in scope — a parameter, a `let` — is a function value, whose slots are its
            // arrow's ([`function_value_param_slots`]); any other name is an operation, whose
            // slots are its record's. One symbol is never both: a value in scope shadows an
            // operation of its name, and the call's symbol is the value's (measured with a
            // parameter `f` beside a top-level `operation f`).
            let callee_value = if reads_params {
                env.lookup_var(functor)
            } else {
                None
            };
            debug_assert!(
                callee_value.is_none() || lookup_operation_info_full(kb, functor).is_none(),
                "`{}` names both a value in scope and an operation: the check asks the \
                 operation first, these hints would read the value",
                kb.qualified_name_of(functor)
            );
            let op_info = if reads_params && callee_value.is_none() {
                lookup_operation_info_full(kb, functor)
            } else {
                None
            };
            // WI-485 + WI-793: the param→argument-type map that lets a sibling callback
            // param's projection be eliminated BEFORE it hints a lambda, and the argument
            // positions this call must type FIRST for that map to be complete. See
            // `known_arg_types_and_staged` for the ordering problem and why staging is the
            // fix; built only when a higher-order argument is present, since a hint is only
            // load-bearing for a lambda.
            // WI-20261204-41GH9 (078 §3): and a call with no value of its spec (`Set.empty()`),
            // whose provider is chosen at the type the call's other arguments fix.
            let has_silent_spec_call_arg = has_call_arg
                && pos_args
                    .iter()
                    .chain(named_args.iter().map(|(_, a)| a))
                    .any(|a| is_silent_spec_call(kb, a));
            let (known_param_arg_types, staged) = match (
                &op_info,
                has_hof_arg || has_fn_value_arg || has_silent_spec_call_arg,
            ) {
                (Some(op), true) => {
                    known_arg_types_and_staged(kb, &env, functor, op, pos_args, named_args)
                }
                _ => (HashMap::new(), Vec::new()),
            };
            let site = op_info
                .as_ref()
                .and_then(|op| call_site_bindings_for_hint(kb, &env, op, &occ_clone, functor));
            // Nothing is staged for a function value: the staging reads an operation's record.
            let op_params = match &callee_value {
                Some(fn_type) => function_value_param_slots(
                    kb,
                    fn_type,
                    pos_args.len(),
                    pos_args.len() + named_args.len(),
                ),
                None => op_info.map(|op| op.params),
            };
            // What this call's readings open off an argument that is no path, one record for
            // the hints below and the check ([`PathOpenings`]).
            let openings = PathOpenings::default();
            let records = CallRecords {
                caller: &env,
                call: &openings,
            };
            if staged.is_empty() {
                // THE ORDINARY PATH, unchanged: no argument hint depends on a sibling
                // argument's type, so hint everything and visit everything.
                let (mut pos_hints, mut named_hints) = apply_arg_hints(
                    kb,
                    functor,
                    op_params.as_ref(),
                    pos_args,
                    named_args,
                    &known_param_arg_types,
                    Some(records),
                    site.as_ref(),
                );
                // A quote's own field hands its `Term` to an operation's name written there,
                // which is the term it spells (`check_bare_ref`'s quoted arm): an entity
                // constructor has no operation record to hint its fields from.
                if !env.written_as_an_operation_body() && kb.is_entity_constructor(functor) {
                    for ((label, arg), hint) in named_args.iter().zip(named_hints.iter_mut()) {
                        if hint.is_none() {
                            *hint = quoted_field_hint(kb, functor, *label, arg);
                        }
                    }
                }
                // What each argument's visit takes for the function values in it, where this is
                // a construction ([`function_value_field_hints`]).
                let mut pos_at: Vec<Option<Value>> = vec![None; pos_args.len()];
                let mut named_at: Vec<Option<Value>> = vec![None; named_args.len()];
                // A field that holds a pair a goal was built with is the pair's place
                // (WI-20261129-AAGB8).
                if kb.is_entity_constructor(functor) {
                    instance_pair_field_hints(
                        kb,
                        functor,
                        pos_args,
                        named_args,
                        &expected,
                        &mut pos_hints,
                        &mut named_hints,
                    );
                }
                // A `cons` / `nil` spine a rule body builds by its name, as the
                // constructor arm hints the one an operation body builds (§4.6).
                if let Some(fields) = is_list_spine_constructor(kb, functor)
                    .then(|| kb.entity_field_types(functor).map(|f| f.to_vec()))
                    .flatten()
                {
                    for ((field, _), hint) in fields.iter().zip(pos_hints.iter_mut()) {
                        if let Some(h) = spine_field_expected(kb, functor, *field, &expected) {
                            *hint = Some(h);
                        }
                    }
                    for ((label, _), hint) in named_args.iter().zip(named_hints.iter_mut()) {
                        if let Some(h) = spine_field_expected(kb, functor, *label, &expected) {
                            *hint = Some(h);
                        }
                    }
                }
                put_option_payload_hints(
                    kb,
                    &occ,
                    expected.as_ref(),
                    &mut pos_hints,
                    &mut named_hints,
                );
                if kb.is_entity_constructor(functor) {
                    let instance = if typed_at.is_some() { &typed_at } else { &expected };
                    (pos_at, named_at) = function_value_field_hints(
                        kb,
                        functor,
                        pos_args,
                        named_args,
                        instance,
                        &mut pos_hints,
                        &mut named_hints,
                    );
                }
                work.push(TypeWorkOp::Build(TypeBuildFrame::Apply {
                    occ: occ_clone,
                    fn_sym: functor,
                    pos_args: pos_args.clone(),
                    named_args: named_args.clone(),
                    env: env.clone(),
                    expected,
                    fuel,
                    staged_results: Vec::new(),
                    pos,
                    openings: openings.clone(),
                }));
                for (((_, arg), hint), at) in
                    named_args.iter().zip(named_hints).zip(named_at).rev()
                {
                    let env = env.clone().typing_function_values_at(at);
                    push_visit(work, Rc::clone(arg), env, hint, fuel);
                }
                for ((arg, hint), at) in pos_args.iter().zip(pos_hints).zip(pos_at).rev() {
                    let env = env.clone().typing_function_values_at(at);
                    push_visit(work, Rc::clone(arg), env, hint, fuel);
                }
            } else {
                // WI-793: STAGED. A callback param projects a sibling (`f: (…, x: xs.T) -> …`)
                // whose argument no no-typing reader can answer for, so that argument is
                // visited FIRST and the hints for everything else are built in the
                // `ApplyHints` frame below, once its type exists.
                //
                // Only the STAGED arguments are hinted here — hinting the rest now would be
                // discarded work, and the lambda's hint in particular would be computed
                // against the very map that is still incomplete. A staged argument keeps
                // the hint it would otherwise have had: it is never hof-shaped, and a staged
                // sequence literal whose slot projects what is not typed yet is hinted
                // nothing rather than in the callee's names (see `apply_arg_hints`).
                let pos_slots = op_params
                    .as_ref()
                    .map(|ps| positional_param_indices(kb, ps, pos_args.len(), named_args))
                    .unwrap_or_default();
                let mut staged_hints: Vec<Option<Value>> = staged
                    .iter()
                    .map(|&unified| {
                        let (arg, pt) = if unified < pos_args.len() {
                            // The parameter this positional argument FILLS (the ranking,
                            // WI-20260827-1F0QP), not the one at its slot.
                            let pt = op_params
                                .as_ref()
                                .zip(pos_slots.get(unified).copied().flatten())
                                .and_then(|(ps, p)| ps.get(p))
                                .map(|(_, t)| t.clone());
                            (&pos_args[unified], pt)
                        } else {
                            let (label, arg) = &named_args[unified - pos_args.len()];
                            // WI-426: match the named-arg label to its param by name.
                            let pt = op_params
                                .as_ref()
                                .and_then(|ps| ps.iter().find(|(s, _)| same_label(kb, *s, *label)))
                                .map(|(_, t)| t.clone());
                            (arg, pt)
                        };
                        // Before any sibling is typed nothing is instantiated from one, and a
                        // path re-keys only a projection the elimination reads, of which a
                        // staged argument's slot has none to read yet: neither is computed for
                        // it. What the call's own bracket and receiver bind is instantiated —
                        // the call binds it before it reads any argument
                        // ([`call_site_bindings_for_hint`]) — so a staged literal's slot is
                        // the one the call has (WI-20261013-M32C2): `List.append[T = Sp](ss,
                        // [car(n: 1), van(n: 2)])` declares `Sp` for the literal as
                        // `cnt[A = Sp]([…])` does, where it was joined and refused.
                        one_arg_hint(
                            kb,
                            functor,
                            arg,
                            pt,
                            &known_param_arg_types,
                            &HashMap::new(),
                            &HashMap::new(),
                            site.as_ref(),
                            // Nor does it read a field path for the call's record.
                            None,
                        )
                    })
                    .collect();
                for (index, slot) in option_payload_slots(kb, &occ, expected.as_ref()) {
                    if let Some(k) = staged.iter().position(|unified| *unified == index) {
                        put_payload_slot(kb, &mut staged_hints[k], slot);
                    }
                }
                work.push(TypeWorkOp::Build(TypeBuildFrame::ApplyHints {
                    occ: occ_clone,
                    fn_sym: functor,
                    pos_args: pos_args.clone(),
                    named_args: named_args.clone(),
                    env: env.clone(),
                    expected,
                    fuel,
                    staged: staged.clone(),
                    // Non-empty whenever `staged` is — staging is keyed off the params.
                    op_params: op_params.clone().unwrap_or_default(),
                    known: known_param_arg_types,
                    site,
                    pos,
                    openings: openings.clone(),
                }));
                // Reverse, so they pop in ASCENDING unified order — the order
                // `known_arg_types_and_staged` sorted `staged` into and the order the
                // `Apply` frame splices their results back by.
                for (k, &unified) in staged.iter().enumerate().rev() {
                    let arg = arg_at(pos_args, named_args, unified)
                        .expect("WI-793: a staged index was produced by `arg_at` itself");
                    push_visit(
                        work,
                        Rc::clone(arg),
                        env.clone(),
                        staged_hints[k].clone(),
                        fuel,
                    );
                }
            }
        }
        Expr::Constructor {
            name,
            pos_args,
            named_args,
            ..
        } => {
            let name = *name;
            // WI-657(5): borrow the pattern slots for local reads + the push_visit loops;
            // clone once into the Build frame below (was two clones per Constructor).
            // WI-427: the constructor-field twin of the nested-call hint — a
            // GROUND declared field type flows down into a field value that is
            // itself a call, so `hold(poly())` pins poly's return-only type
            // param exactly like an operation param slot does. Same gate, same
            // soundness argument (`nested_call_arg_hint`); a field type that
            // mentions the sort's own params (`cell: P`) is non-ground and
            // takes no hint. Other field values stay unhinted.
            // WI-462: a positional/named tuple `(h, t)` lowers to a `Constructor{TupleLiteral}`
            // (named `_1`/`_2`/declared fields) — that, not `Expr::TupleLit`, is the surface
            // form (`convert.rs` `TupleLiteral` build) and the one `check_tuple_literal_-
            // constructor` threads. (The `Expr::TupleLit` IR is a non-surface shape whose build
            // frame takes no expected, so a hint on it would be dropped — not recognized here.)
            fn is_tuple_lit(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
                let NodeKind::Expr {
                    expr: Expr::Constructor { name, .. },
                    ..
                } = &arg.kind
                else {
                    return false;
                };
                // WI-657(6): the O(1) cached-symbol compare, with its cross-check.
                kb.is_ordered_product_functor(*name)
            }
            let has_call_field = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| {
                    matches!(
                        &a.kind,
                        NodeKind::Expr {
                            expr: Expr::Apply { .. },
                            ..
                        }
                    )
                });
            // WI-462: a TUPLE-LITERAL field value gets the constructor's expected pushed
            // down to its component types (so `some((h, t))` under `Option[(xs.T, …)]`
            // threads `h ⟹ xs.T`); other field values keep the nested-call hint.
            let has_tuple_field = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| is_tuple_lit(kb, a));
            // Owned field-type list (Symbol + declared Value), looked up once when any
            // field needs a hint — used both for the nested-call hint and to find a
            // tuple-literal field's declared symbol for the WI-462 expected derivation.
            // A TYPE-VALUE field (`ResourceRow(t: Cell)`) does not open it: it did only to
            // feed the `Type` hint (WI-707), which WI-20260824-JM6ZW removed, and the
            // field check reads the declared field type on its own.
            //
            // WI-20260826-JSFHG: a CONSTRUCTOR field value needs the declared field type
            // looked up too — `has_call_field` sees only the `Expr::Apply` spelling, so a
            // field-named build (`hold(v: red(v: 1))`) took no hint at all without this.
            // Same containment argument as `has_ctor_arg` on the Apply arm: the builds
            // newly looking `field_types` up have no call / tuple field, and
            // each older hint here is gated on exactly one of those shapes.
            let has_ctor_field = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| arg_is_constructor_application(kb, a));
            // WI-20260828-8Q0Q5: a BARE OPERATION NAME field needs the declared field type
            // too — it is the shape [`arrow_slot_arg_hint`] reads, and none of the
            // gates above sees it (a bare name is not a call, a tuple or a
            // constructor application), so such a build took no hint at all. Same
            // containment argument as its siblings: the builds newly looking `field_types`
            // up have none of those shapes, and every older hint here is gated on
            // exactly one of them, so none of them can fire on a build that only just
            // started computing the table.
            //
            // AND A LAMBDA (WI-20260911-VNQTR), which [`arrow_field_expected_from_ctor`]
            // types at the construction's instance as it does an operation name. The
            // positional chain reads its field off this table, so without it the hint
            // reached a lambda written by name and not one written by position, and the
            // positional spelling's verdict turned on whether a sibling was a call
            // (MEASURED).
            let has_fn_value_field = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| arg_is_function_value_literal(kb, a));
            let field_types: Option<Vec<(Symbol, Value)>> = if has_call_field
                || has_tuple_field
                || has_ctor_field
                || has_fn_value_field
            {
                kb.entity_field_types(name).map(|ft| ft.to_vec())
            } else {
                None
            };
            // WI-20260826-JSFHG: when THIS build is itself a tuple literal, its components'
            // declared types live in the expected TUPLE, not in `field_types` (the
            // `TupleLiteral` entity declares none). See [`tuple_component_expected`].
            let self_is_tuple_lit = kb.qualified_name_of(name) == dt::qualified(dt::TUPLE_LITERAL);
            // WI-20260826-7JDWY: when THIS build is a LIST or SET literal, every element's
            // declared type is the expectation's `T` — the exact peer of the tuple case
            // above, and needed for the same reason: the `ListLiteral` / `SetLiteral`
            // entity declares no element fields, so `field_types` is empty and every
            // existing hint reads it.
            //
            // THE CHECK ALONE IS NOT ENOUGH WITHOUT IT. [`seq_literal_element_type`] now
            // judges each element against the declared element type, and a constructor
            // element with no expectation of its own is classified at its PARENT sort
            // (§8.2) — so `takeReds([red(v: 1)])` against `List[T = Colour.red]` was
            // refused `expected red, got Colour`, a program the slot exists for. The hint
            // pushed here is what makes the classification the check demands reachable.
            //
            // UNCONDITIONAL, matching what the `Expr::ListLit` build frame already does
            // for the other carrier — the two spellings of one literal must not differ by
            // which hints their elements get.
            let seq_element_expected: Option<Value> = SeqLiteral::of_constructor(kb, name)
                .and_then(|k| declared_element_type(kb, k, expected.as_ref()));
            // The instance the fields are hinted at: what the construction's own bracket
            // and receiver bind, then what the expectation says of the rest
            // ([`constructor_instance_for_hint`]).
            let site = constructor_instance_for_hint(kb, &env, &occ, name, &expected);
            let site_instance = site.as_ref().map(|s| s.expected.clone());
            let instance = if site_instance.is_some() { &site_instance } else { &expected };
            // WI-20261013-M32C2: what the construction ITSELF fixes — its bracket and its
            // receiver, without the expectation — for a literal argument's slot, as a call's
            // bracket and receiver fix its own ([`seq_field_expected_from_ctor`]).
            let fixed_instance = site.map(|s| s.fixed);
            // THE FIELD A POSITIONAL ARGUMENT TAKES is the next one no name took, as the check
            // reads it ([`check_constructor_iter`]): `ff(lambda (q) -> q, n: "s")` hinted the
            // lambda with the field at its slot, `n` (WI-20261020-JV9J6).
            let pos_fields = field_types
                .as_ref()
                .map(|fs| positional_param_indices(kb, fs, pos_args.len(), named_args))
                .unwrap_or_default();
            let mut pos_hints: Vec<Option<Value>> = pos_args
                .iter()
                .enumerate()
                .map(|(i, arg)| {
                    // Ahead of the `field_types` read: a `ListLiteral` / `SetLiteral`
                    // declares no element fields, so there is nothing there to consult.
                    if let Some(h) = &seq_element_expected {
                        return Some(h.clone());
                    }
                    let field = field_types
                        .as_ref()
                        .zip(pos_fields.get(i).copied().flatten())
                        .and_then(|(fs, slot)| fs.get(slot))
                        .cloned();
                    if let Some(h) = field
                        .as_ref()
                        .and_then(|(fs, _)| spine_field_expected(kb, name, *fs, &expected))
                    {
                        return Some(h);
                    }
                    if self_is_tuple_lit {
                        let label = crate::intern::positional_label(i);
                        if let Some(h) = tuple_component_expected(kb, &expected, &label) {
                            return Some(h);
                        }
                    }
                    if is_tuple_lit(kb, arg) {
                        if let Some((fs, _)) = &field {
                            if let Some(h) =
                                tuple_field_expected_from_ctor(kb, name, *fs, instance)
                            {
                                return Some(h);
                            }
                        }
                    }
                    nested_call_arg_hint(kb, arg, field.as_ref().map(|(_, t)| t))
                        .or_else(|| variant_slot_arg_hint(kb, arg, field.as_ref().map(|(_, t)| t)))
                        .or_else(|| {
                            seq_slot_arg_hint(
                                kb,
                                arg,
                                field.as_ref().map(|(_, t)| t),
                                SlotOwner::Construction(name),
                            )
                        })
                        .or_else(|| {
                            let fs = field.as_ref().map(|(s, _)| *s)?;
                            arrow_field_expected_from_ctor(kb, name, fs, instance, arg)
                        })
                        .or_else(|| arrow_slot_arg_hint(kb, arg, field.as_ref().map(|(_, t)| t)))
                        .or_else(|| {
                            let (_, ft) = field.as_ref()?;
                            ctor_arg_unlocks_a_field_hint(kb, arg, ft).then(|| ft.clone())
                        })
                        .or_else(|| {
                            let fs = field.as_ref().map(|(s, _)| *s)?;
                            variant_field_expected_from_ctor(kb, name, fs, instance, arg)
                        })
                        .or_else(|| {
                            let fs = field.as_ref().map(|(s, _)| *s)?;
                            seq_field_expected_from_ctor(
                                kb,
                                name,
                                fs,
                                &fixed_instance,
                                instance,
                                arg,
                            )
                        })
                })
                .collect();
            let mut named_hints: Vec<Option<Value>> = named_args
                .iter()
                .map(|(fname, arg)| {
                    if let Some(h) = spine_field_expected(kb, name, *fname, &expected) {
                        return Some(h);
                    }
                    if self_is_tuple_lit {
                        let label = kb.local_name_of(*fname).to_string();
                        if let Some(h) = tuple_component_expected(kb, &expected, &label) {
                            return Some(h);
                        }
                    }
                    if is_tuple_lit(kb, arg) {
                        if let Some(h) = tuple_field_expected_from_ctor(kb, name, *fname, instance)
                        {
                            return Some(h);
                        }
                    }
                    let ft = field_types
                        .as_ref()
                        .and_then(|fs| fs.iter().find(|(s, _)| s == fname))
                        .map(|(_, t)| t.clone());
                    nested_call_arg_hint(kb, arg, ft.as_ref())
                        .or_else(|| variant_slot_arg_hint(kb, arg, ft.as_ref()))
                        .or_else(|| {
                            seq_slot_arg_hint(kb, arg, ft.as_ref(), SlotOwner::Construction(name))
                        })
                        .or_else(|| {
                            arrow_field_expected_from_ctor(kb, name, *fname, instance, arg)
                        })
                        .or_else(|| arrow_slot_arg_hint(kb, arg, ft.as_ref()))
                        .or_else(|| {
                            let ft = ft.as_ref()?;
                            ctor_arg_unlocks_a_field_hint(kb, arg, ft).then(|| ft.clone())
                        })
                        .or_else(|| {
                            variant_field_expected_from_ctor(kb, name, *fname, instance, arg)
                        })
                        .or_else(|| {
                            seq_field_expected_from_ctor(
                                kb,
                                name,
                                *fname,
                                &fixed_instance,
                                instance,
                                arg,
                            )
                        })
                })
                .collect();
            put_option_payload_hints(
                kb,
                &occ,
                expected.as_ref(),
                &mut pos_hints,
                &mut named_hints,
            );
            // THE FUNCTION VALUES FURTHER IN are typed at the instance this node is expected at,
            // or stands at in one ([`Env::typed_at`]), beside the hints above and into none of
            // them but a function value's own ([`function_value_typed_at`]).
            let instance = match &typed_at {
                None => instance.clone(),
                Some(_) => constructor_instance_for_hint(kb, &env, &occ, name, &typed_at)
                    .map(|s| s.expected)
                    .or_else(|| typed_at.clone()),
            };
            let slot_at = |kb: &mut KnowledgeBase, field: Option<Symbol>, label: &str| {
                if let Some(kind) = SeqLiteral::of_constructor(kb, name) {
                    declared_element_type(kb, kind, typed_at.as_ref())
                } else if self_is_tuple_lit {
                    tuple_component_type(kb, instance.as_ref()?, label)
                } else {
                    function_field_expected(kb, name, field?, &instance)
                }
            };
            let mut pos_at: Vec<Option<Value>> = vec![None; pos_args.len()];
            let mut named_at: Vec<Option<Value>> = vec![None; named_args.len()];
            if instance.is_some() {
                for (i, arg) in pos_args.iter().enumerate() {
                    if arg_holds_function_value(kb, arg) {
                        let field = field_types
                            .as_ref()
                            .zip(pos_fields.get(i).copied().flatten())
                            .and_then(|(fs, slot)| Some(fs.get(slot)?.0));
                        let slot = slot_at(kb, field, &crate::intern::positional_label(i));
                        pos_at[i] = function_value_typed_at(kb, arg, slot, &mut pos_hints[i]);
                    }
                }
                for (i, (label, arg)) in named_args.iter().enumerate() {
                    if arg_holds_function_value(kb, arg) {
                        let written = kb.local_name_of(*label).to_string();
                        let slot = slot_at(kb, Some(*label), &written);
                        named_at[i] = function_value_typed_at(kb, arg, slot, &mut named_hints[i]);
                    }
                }
            }
            work.push(TypeWorkOp::Build(TypeBuildFrame::Constructor {
                occ: Rc::clone(&occ),
                ctor_sym: name,
                pos_args: pos_args.clone(),
                named_args: named_args.clone(),
                env: env.clone(),
                span: occ_span,
                expected,
                fuel,
            }));
            for (((_, arg), hint), at) in named_args.iter().zip(named_hints).zip(named_at).rev() {
                let env = env.clone().typing_function_values_at(at);
                push_visit(work, Rc::clone(arg), env, hint, fuel);
            }
            for ((arg, hint), at) in pos_args.iter().zip(pos_hints).zip(pos_at).rev() {
                let env = env.clone().typing_function_values_at(at);
                push_visit(work, Rc::clone(arg), env, hint, fuel);
            }
        }

        // ── If / collection literals (WI-285) ───────────────────
        //    Native Build frames, like Apply / Constructor: push child
        //    Visits + a Build frame that drains their results. No
        //    re-entry into `type_check_node`, so a deep else-if chain
        //    (which nests in the else branch) stays on the heap.
        Expr::If {
            condition,
            then_branch,
            else_branch,
        } => {
            let condition = Rc::clone(condition);
            let then_branch = Rc::clone(then_branch);
            let else_branch = Rc::clone(else_branch);
            // WI-537 / proposal 050: fork Γ at the branch — the then-branch
            // assumes the condition, the else-branch its negation — so a guard
            // refutable from the flow (`if neq(b, 0) then div(a, b)`) finds the
            // fact in its env's Γ. The condition rides as a carrier-agnostic
            // `Value::Node` goal ("start raw", open Q A); it is read only by
            // the resolver bridge (WI-067 discharge), so narrowing is additive
            // — the branches' *types/effects* are unchanged from before.
            let cond_fact = Value::Node(Rc::clone(&condition));
            // Proposal 050.1: each branch is an arm of a fork of its own, so a connection a
            // store makes in one is not read in the other ([`FlowEnv::in_branch`]).
            let fork = env.types.new_fork();
            // An `if` binds nothing of its own, so its branches keep the enclosing scope's mark.
            let mark = env.flow.scope_mark;
            let mut then_flow = env.flow.assume(kb, cond_fact.clone());
            if let Some(is_true) = variable_condition_is(kb, &cond_fact, true) {
                then_flow = then_flow.assume(kb, is_true);
            }
            let then_env = env.with_flow(then_flow.in_branch(fork, 0, mark));
            let mut else_flow = match negate_goal(kb, &cond_fact) {
                Some(neg) => env.flow.assume(kb, neg),
                None => env.flow.clone(),
            };
            if let Some(is_false) = variable_condition_is(kb, &cond_fact, false) {
                else_flow = else_flow.assume(kb, is_false);
            }
            let else_env = env.with_flow(else_flow.in_branch(fork, 1, mark));
            // Drain order [cond, then, else]: push reversed. The
            // condition is always `Bool` (no hint); both branches share
            // the if's `expected` (WI-270), now under their narrowed Γ.
            work.push(TypeWorkOp::Build(TypeBuildFrame::IfExpr {
                occ: Rc::clone(&occ),
                env: Rc::clone(&env.types),
                expected: expected.clone(),
            }));
            push_visit(work, else_branch, else_env, expected.clone(), fuel);
            push_visit(work, then_branch, then_env, expected, fuel);
            push_visit_no_hint(work, condition, env, fuel);
        }
        Expr::Proof {
            target,
            strategy,
            conclude,
            body,
            ..
        } => {
            // WI-538 / proposal 025 §"In-body and control-flow proofs":
            // discharge the proof's goal from the local Γ and, on
            // success, `assume` it into Γ for the continuation (the
            // proposal-050 in-body-`proof` modification rule, symmetric
            // to a call's `ensures`). The goal is the `conclude`
            // proposition in the Γ vocabulary, or — the short form — the
            // `target` rule as a 0-ary atom ([`in_body_proof_goal`]).
            let target = *target;
            // Tier-A `by derivation` is proved inline over Γ ∪ KB under the resolver's
            // floundering guard. Tier-B (external) and open obligations contribute nothing
            // here: an external proof's conclusion may be assumed only once the Γ-snapshot +
            // prove-pass gate verifies it (follow-on); until then it stays conservatively
            // undischarged — never a silent drop.
            let derivation = strategy.is_some_and(|s| kb.local_name_of(s) == "derivation");
            let conclude = conclude.clone();
            let body = Rc::clone(body);
            // Children order [conclude?, body] (matches `for_each_child`
            // / `reassemble_group`). The proof's type is the
            // continuation's; the goal is type-checked (no hint, like an
            // `if` condition) under the pre-proof env for well-formedness.
            work.push(TypeWorkOp::Build(TypeBuildFrame::ProofStmt {
                occ: Rc::clone(&occ),
                env: Rc::clone(&env.types),
                has_conclude: conclude.is_some(),
            }));
            work.push(TypeWorkOp::Build(TypeBuildFrame::ProofDischarge {
                target,
                derivation,
                has_conclude: conclude.is_some(),
                body,
                env: env.clone(),
                expected,
                fuel,
            }));
            // A conclusion is proved once it is typed, so that each `eq` in it is decided at
            // the member it was typed at ([`TypeBuildFrame::ProofDischarge`]).
            if let Some(c) = conclude {
                push_visit_no_hint(work, c, env, fuel);
            }
        }
        Expr::ListLit(elems) => {
            let elems = elems.clone();
            // WI-270: an outer `List[T = X]` makes X each element's
            // expected, and the empty-list fallback. WI-20260826-7JDWY: read through
            // [`declared_element_type`], which is head-gated — see there.
            let element_hint = declared_element_type(kb, SeqLiteral::List, expected.as_ref());
            work.push(TypeWorkOp::Build(TypeBuildFrame::ListLit {
                occ: Rc::clone(&occ),
                env: Rc::clone(&env.types),
                element_hint: element_hint.clone(),
                count: elems.len(),
            }));
            for e in elems.iter().rev() {
                push_visit(work, Rc::clone(e), env.clone(), element_hint.clone(), fuel);
            }
        }
        Expr::SetLit(elems) => {
            let elems = elems.clone();
            let element_hint = declared_element_type(kb, SeqLiteral::Set, expected.as_ref());
            work.push(TypeWorkOp::Build(TypeBuildFrame::SetLit {
                occ: Rc::clone(&occ),
                env: Rc::clone(&env.types),
                element_hint: element_hint.clone(),
                count: elems.len(),
            }));
            for e in elems.iter().rev() {
                push_visit(work, Rc::clone(e), env.clone(), element_hint.clone(), fuel);
            }
        }
        Expr::TupleLit { positional, named } => {
            let positional = positional.clone();
            let named = named.clone();
            let named_names: Vec<Symbol> = named.iter().map(|(s, _)| *s).collect();
            // The components take no hint but this one, in a clause's or a contract's tuple.
            let mut pos_hints: Vec<Option<Value>> = vec![None; positional.len()];
            let mut named_hints: Vec<Option<Value>> = vec![None; named.len()];
            put_option_payload_hints(
                kb,
                &occ,
                expected.as_ref(),
                &mut pos_hints,
                &mut named_hints,
            );
            // Drain order [pos…, named…]: push named reversed, then
            // positional reversed.
            work.push(TypeWorkOp::Build(TypeBuildFrame::TupleLit {
                occ: Rc::clone(&occ),
                env: Rc::clone(&env.types),
                pos_count: positional.len(),
                named_names,
            }));
            for ((_, e), hint) in named.iter().zip(named_hints).rev() {
                push_visit(work, Rc::clone(e), env.clone(), hint, fuel);
            }
            for (e, hint) in positional.iter().zip(pos_hints).rev() {
                push_visit(work, Rc::clone(e), env.clone(), hint, fuel);
            }
        }

        // A surface `?x` whose name matches an in-scope binding (param /
        // let / lambda / match) *refers to* that binding — the same lookup
        // the `Ident` path does via `check_bare_ref`. WI-279: this is what
        // gives a value-receiver `?x.method()` a concrete type to dispatch
        // on (`?xs: List[Int]` ⇒ `min_sort` = List). Only `Var::Global`
        // carries a name; a genuinely-free `?x` (no matching binding), a
        // `DeBruijn`, or a `Rigid` falls back to a fresh type-var — not a
        // typer-level error, so the surrounding apply / let still
        // type-checks and declared signatures resolve it on the consumer
        // side. One that SURVIVES typing in a value position is refused on the
        // stored body (`unbound_value_variable`, WI-20261020-VQPRP), whose
        // binders are this env's: a new binder form binds there too.
        Expr::Var(var) => {
            // Exact-symbol lookup resolves any in-scope `?x` — let/lambda/match
            // binders share an intern with their body var, and WI-487 makes an
            // op-body `?b` referencing a param carry that param's own Symbol (the
            // key `env.bind_var` uses), so the param case now hits exactly too.
            // A genuinely-free `?x` matches nothing and gets a fresh type-var.
            let bound = match var {
                // 077 S3.5c item 6: a query's variable is read by its id, where no binder in
                // scope has its name.
                Var::Global(vid) => env.lookup_var(vid.name()).or_else(|| env.lookup_query_var(*vid, &occ)),
                // WI-282: a RULE-body var is De Bruijn-encoded (rules carry no
                // lexical param env); its type comes from the rule's constraint
                // collection, installed on the env as `debruijn_types`. This is
                // what gives a rule-body `?x.field` / `?x.method(...)` receiver a
                // concrete sort to dispatch on — the op-body path's `lookup_var`
                // peer. A free body var (no constraint) misses and gets a fresh
                // type-var, as a free op-body `?x` does.
                Var::DeBruijn(idx) => env.lookup_debruijn(*idx),
                _ => None,
            };
            // WI-20260911-VNQTR — a parameter the signature writes inline (`m(y: ?t)`), read
            // as a VALUE (`= Cell[V = ?t]`), is read as a bracket's `U` is: through the
            // `requires TypeValue[T = ?t]` slot ([`lower_param_read_to_slot`]). With no slot
            // the read is left as it is, and `check_operation_bodies` refuses it.
            if bound.is_none() {
                if let Some(param) = inline_param_read(kb, var, env.param_rigids()) {
                    if let Some(lowered) = lower_param_read_to_slot(kb, &env, &occ, param) {
                        let type_ty = kb.make_sort_ref_by_name("anthill.prelude.Type");
                        results.push(Ok(TypeResult::pure(type_ty, unwrap_env(env), lowered)));
                        return;
                    }
                }
            }
            // WI-20260904-50B2K part (c), step 2 — THE SAME ELIMINATION AS
            // `check_bare_ref`'s, through the one owner. `?g` and `g` name one binding; a ∀
            // that leaves only one of them gives one program two verdicts.
            // WI-20260929-6NMGQ: what the reference types into — itself, or the wrapper
            // that hands a quantified lambda its dictionaries.
            let mut reference = Rc::clone(&occ);
            let bound = match bound {
                Some(t) => {
                    let name = match var {
                        Var::Global(vid) => Some(vid.name()),
                        _ => None,
                    };
                    match eliminate_env_schema(kb, solving, name, occ_span, t, &occ) {
                        Ok((t, node)) => {
                            reference = node;
                            Some(t)
                        }
                        Err(e) => {
                            results.push(Err(e));
                            return;
                        }
                    }
                }
                None => None,
            };
            let ty = bound.unwrap_or_else(|| {
                // WI-20260904-50B2K — DELIBERATELY STILL A `type_var`, FLIPPED AND MEASURED
                // INERT, and this mint is the census row that closes the column.
                //
                // MEASURED: 22,798 reaches across the whole `wi_tests` binary — the most
                // heavily driven of the five — and the flip to the engine's own variable
                // changed NOTHING. 4127/0, and byte-identical diagnostics on every shape
                // built to tell them apart: a free `?x` at two INCOMPATIBLE slots
                // (`addI(takes_int(?x), takes_str(?x))`), at one slot, as a dot receiver,
                // and in an entity field all load under both.
                //
                // AND THE REASON IS STRUCTURAL, NOT A THIN CORPUS. Neither form can ever
                // REFUSE: the inert one is compatible-with-anything so a check that RUNS on
                // it accepts, and a variable is NON-GROUND so the check is WITHHELD. The
                // only way the flip changes an answer is if something BINDS the variable
                // and a later reader sees the binding — which needs a σ or an env SHARED
                // between this mint and that reader. A free `?x`'s type is read once per
                // use: `validate_arg_against_param`'s σ is the callee instantiation and is
                // discarded with the call, so nothing carries a binding from one use to the
                // next. That is exactly what a binder HAS (its type goes into the body's
                // env and the body reads it in the same pass), and it is why `?param` and
                // `?pat` moved and these two did not.
                //
                // SO THE COLUMN'S PREDICATE WAS NEVER "is this to be inferred" — it is
                // "does a later reader in the SAME PASS see what this mint produced".
                // Flipping this needs the inference-state thread the ticket names in its
                // wi342 discussion, which is part (c)'s ground and not a re-spelling here.
                let fresh = kb.intern("?logical_var");
                Value::term(kb.make_type_var(fresh))
            });
            results.push(Ok(TypeResult::pure_value(ty, unwrap_env(env), reference)));
        }

        // WI-279: a value-receiver dot form `?x.member(args)` / `?x.member`.
        // Type the receiver + args (no hint), then a `DotApply` Build frame
        // resolves `member` against the receiver's least sort and synthesizes
        // the dispatched call. Running here (in the typer, env in hand) is what
        // lets a receiver referencing a let/lambda/match-bound local resolve.
        Expr::DotApply {
            receiver,
            name,
            pos_args,
            named_args,
            type_args,
        } => {
            let member = *name;
            let receiver = Rc::clone(receiver);
            // WI-443: only the receiver is pre-typed (its sort drives the
            // dispatch); the raw arg occurrences ride on the frame and are
            // typed exactly once — with the callee's param hints — inside
            // the synthesized call.
            work.push(TypeWorkOp::Build(TypeBuildFrame::DotApply {
                occ: Rc::clone(&occ),
                member,
                pos_args: pos_args.clone(),
                named_args: named_args.clone(),
                type_args: type_args.clone(),
                env: env.clone(),
                expected,
                fuel,
                pos,
            }));
            push_visit_no_hint(work, receiver, env, fuel);
        }
        // Post-elaboration forms — emitted by req_insertion, not the
        // surface typer.
        Expr::HoApply { .. }
        | Expr::Instantiation { .. }
        | Expr::ApplyWithin { .. }
        | Expr::HoApplyWithin { .. }
        | Expr::ConstructorWithin { .. }
        | Expr::LambdaWithin { .. }
        | Expr::RequirementAtSort { .. }
        | Expr::Dictionary { .. }
        | Expr::Bottom => results.push(Err(TypeError::BottomExpr { span: occ_span })),
    }
}

/// WI-283: reassemble `occ` from the children's (possibly-rewritten)
/// `TypeResult.node`s — supplied as the node's child results in
/// `for_each_child` source order, all `Ok` — returning `occ` unchanged
/// (same `Rc`) when no child moved. The mechanism that makes the typer
/// *tree-producing*: a `@[simp]` rewrite below a node propagates up as the
/// ancestor chain is rebuilt.
pub(super) fn reassemble_children(
    occ: &Rc<NodeOccurrence>,
    child_results: &[&Result<TypeResult, TypeError>],
) -> Rc<NodeOccurrence> {
    let nodes: Vec<Rc<NodeOccurrence>> = child_results
        .iter()
        .map(|r| Rc::clone(&r.as_ref().expect("reassemble_children: Ok child").node))
        .collect();
    crate::kb::simp_rewrite::reassemble(occ, &nodes)
}

/// [`reassemble_children`] for a contiguous slice of child results (the
/// `for_each_child`-ordered `group` the wrapper frames drain). WI-408:
/// unconditional — the typer itself produces rewrites (`some(...)` coercion
/// insertion), not just `@[simp]` firings, so a rewritten child must always
/// propagate; `reassemble`'s ptr-eq short-circuit keeps the unchanged case
/// allocation-free.
pub(super) fn reassemble_group(
    occ: &Rc<NodeOccurrence>,
    child_results: &[Result<TypeResult, TypeError>],
) -> Rc<NodeOccurrence> {
    let refs: Vec<&Result<TypeResult, TypeError>> = child_results.iter().collect();
    reassemble_children(occ, &refs)
}

/// WI-283: reassemble a `Match` from its (rewritten) scrutinee + branch
/// bodies. Match needs its own path because its **guards are not among the
/// visited children** (so they have no result in `branch_results`): each is
/// typed on its own under the arm's Γ, handed in as `branch_guards`, and
/// interleaved after its body, reproducing
/// `for_each_child(Match)` order ([scrutinee, pattern, body, guard?, …])
/// for the shared `reassemble`. WI-318: `pattern` is a Pattern-kind
/// occurrence child. WI-803: patterns are no longer passed through identical —
/// `branch_patterns` carries each one as `bind_and_label_pattern` returned it,
/// relabelled where a `case (p, q) ->` binder list met a known named-tuple
/// scrutinee. Re-reading `branch.pattern` off `occ` here would drop those labels
/// and send the arm back to destructuring by slot.
/// `branch_results` are the branch-body `TypeResult`s (all `Ok`), in
/// branch order. Returns `occ` unchanged when nothing moved.
pub(super) fn reassemble_match(
    occ: &Rc<NodeOccurrence>,
    scr_node: &Rc<NodeOccurrence>,
    branch_patterns: &[Rc<NodeOccurrence>],
    // WI-20260827-EJ5F5: the re-pointed guards as typing left them, in branch order.
    // Handed in rather than re-read off `occ` for the same reason `branch_patterns` is.
    branch_guards: &[Option<Rc<NodeOccurrence>>],
    branch_results: &[Result<TypeResult, TypeError>],
) -> Rc<NodeOccurrence> {
    let branches = match occ.as_expr() {
        Some(Expr::Match { branches, .. }) => branches,
        _ => return Rc::clone(occ),
    };
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(1 + branch_results.len() * 3);
    children.push(Rc::clone(scr_node));
    debug_assert_eq!(
        branch_patterns.len(),
        branches.len(),
        "WI-803: one relabelled pattern per branch",
    );
    debug_assert_eq!(
        branch_guards.len(),
        branches.len(),
        "WI-20260827-EJ5F5: one re-pointed guard slot per branch",
    );
    for (((branch, pattern), guard), r) in branches
        .iter()
        .zip(branch_patterns.iter())
        .zip(branch_guards.iter())
        .zip(branch_results.iter())
    {
        // WI-318: emit pattern in for_each_child order.
        children.push(Rc::clone(pattern));
        children.push(Rc::clone(
            &r.as_ref().expect("reassemble_match: Ok body").node,
        ));
        // WI-20260827-EJ5F5: `branch.guard` decides only WHETHER this arm has a guard
        // slot — `for_each_child` emits one exactly when the written branch has one — and
        // `branch_guards` decides WHAT goes in it.
        if branch.guard.is_some() {
            if let Some(g) = guard {
                children.push(Rc::clone(g));
            }
        }
    }
    crate::kb::simp_rewrite::reassemble(occ, &children)
}

/// WI-283: try firing a `@[simp]` rule at `node` — the typer's Apply/Constructor
/// firing site. Reuses `simp_rewrite`'s matcher + RHS builder, including its
/// type-directed guard ([`simp_fire_guard_holds`]): `node`'s children are already
/// typed (bottom-up), so their `min_sort` is available for the guard there.
///
/// WI-757: `Err` is a macro-RHS lowering whose MACRO rejected the occurrences it
/// was handed, or whose expansion builds a call no rewrite may put where it fires, or an
/// equation that applies where the chain's `fuel` is spent. The caller turns it into a
/// load error at this redex via [`fire_refusal_error`] and abandons the node — so one
/// refusal yields exactly one error, and a fire that instead succeeds leaves nothing
/// behind that could go stale. `try_fire_dot_rule` is the sibling site under the same
/// contract.
pub(super) fn fire_simp(
    kb: &mut KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    rids: &[RuleId],
    fuel: usize,
) -> Result<Option<Rc<NodeOccurrence>>, crate::kb::simp_rewrite::FireRefusal> {
    crate::kb::simp_rewrite::try_fire(kb, node, rids, fuel)
}

/// Render a [`FireRefusal`](crate::kb::simp_rewrite::FireRefusal) as the typer's error
/// at `redex`, the node the rule fired on. A call a macro builds is refused as the
/// rule naming its operation is ([`effectful_rewrite_error`]), located where the
/// redex was written: the expansion's own spans are the macro's choice.
pub(super) fn fire_refusal_error(
    kb: &KnowledgeBase,
    refusal: crate::kb::simp_rewrite::FireRefusal,
    redex: &Rc<NodeOccurrence>,
) -> TypeError {
    match refusal {
        crate::kb::simp_rewrite::FireRefusal::Macro(rejection) => {
            macro_rejection_error(rejection, redex)
        }
        crate::kb::simp_rewrite::FireRefusal::EffectfulCall { rule, op, block } => {
            effectful_rewrite_error(
                kb,
                rule,
                op,
                &block,
                RewriteCall::MacroBuilt,
                Some(redex.written_site().span),
            )
        }
        // Located where the chain began: the call the author wrote.
        crate::kb::simp_rewrite::FireRefusal::RewriteLimit { rule, op } => {
            TypeError::SimpRewriteLimit {
                span: Some(redex.written_site().span),
                op,
                rule,
                limit: kb.simp_limit(),
            }
        }
    }
}

/// WI-757: render a carried-out [`MacroRejection`](crate::kb::simp_rewrite::MacroRejection)
/// as the typer's error, located at the offending sub-expression the macro named —
/// falling back to `redex`, the node the rule fired on, when it named none.
fn macro_rejection_error(
    rejection: crate::kb::simp_rewrite::MacroRejection,
    redex: &Rc<NodeOccurrence>,
) -> TypeError {
    // WI-745: a `TypeError`'s span is a bare byte range; the FILE it indexes into is
    // stamped separately, per operation body (`check_operation_bodies` tags each error
    // with `op.body_node.span.source`). So a span from another file would render a
    // `path:line:col` that is silently wrong. Every rejection today names an occurrence
    // descended from the macro's own arguments — same file as the redex by
    // construction — and this makes that a CHECKED precondition rather than a latent
    // assumption, for the `reject(message, at:)` op 043.1 §7 plans.
    debug_assert!(
        rejection.span.is_none_or(|s| s.source == redex.span.source),
        "WI-757: macro `{:?}` rejected at a span from another file than the redex — \
         the load error would resolve it against the redex's file and render the \
         wrong line:col",
        rejection.macro_name,
    );
    TypeError::MacroRejected {
        span: Some(rejection.span.map_or(redex.span.span, |s| s.span)),
        macro_name: rejection.macro_name,
        detail: rejection.detail,
    }
}

/// WI-374 (kernel-language §8.1 expansion, let-annotation site): rewrite a bare
/// or PARTIAL parametric-sort annotation to KEEP the value's inferred
/// parameters instead of erasing them. Annotation-written bindings stay
/// authoritative; every param the annotation leaves unwritten takes the
/// value's inferred binding: `let s : Stream = List.iterator(xs)` binds `s` at
/// `Stream[T = Int64, E = {}]`, and `let s : Stream[T = Int64] = …` keeps its
/// written `T` while taking `E` from the value. A defined-type / alias
/// annotation resolves to its shape FIRST (WI-381), so its definition-fixed
/// bindings count as written.
///
/// This is the site-scoped form of §8.1: the annotation occurrence is the
/// per-occurrence identity, and the value's type supplies the bindings the
/// expansion's fresh vars would have unified against — no transient vars
/// needed. Returns `None` (annotation kept as written, today's behavior) when
/// there is nothing to keep: a non-sort-application annotation, a value type
/// carrying no parameters, or a CROSS-SORT pair (the value's base merely
/// *provides* the annotated spec — enrichment there must read the provider
/// fact's view, not name-aligned params; conformance was already checked by
/// the caller either way).
pub(super) fn unroll_annotation_with_inferred(
    kb: &mut KnowledgeBase,
    ann: &Value,
    vty: &Value,
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Option<Value> {
    // Value side FIRST — cheap (no KB scan): nothing to keep unless the value's
    // type is a sort application carrying bindings. The annotation side may pay
    // a SortAlias fact scan (`resolve_alias_shape`), so it only runs after this
    // gate — `let n : Int64 = 5` never reaches it.
    let (v_base, v_bindings) = match extract_type(kb, vty) {
        TypeExtractor::Parameterized { base, bindings } => (base, bindings),
        _ => return None,
    };
    // Annotation side: bare ref (alias-shape resolved, WI-381) or partial
    // application; its bindings seed the merge as the written-authoritative set.
    let (ann_base, mut merged) = sort_application_parts(kb, ann)?;
    if kb.canonical_sort_sym(ann_base) != kb.canonical_sort_sym(v_base) {
        return None;
    }
    let mut changed = false;
    for (p, v) in &v_bindings {
        // WI-764: locate the annotation's slot for this param by the shared key rule, NOT
        // by raw identity. The two sides are the SAME sort (checked just above) but key one
        // slot differently — the annotation writes a BARE `E`, the value carries the
        // canonical `anthill.prelude.Relation.E`. Raw identity missed, so the value's
        // binding fell to the `None` arm and was PUSHED: `let r : Relation[E = {Error}] =
        // person_row` built `Relation[T = .., E = .., E = ..]`, one slot bound twice, in
        // ordinary source. Measured, not hypothesised. A duplicate-label type then makes
        // every later lookup for that slot depend on which copy interned first.
        // Derived via `for_bases` rather than hard-coded `Label`: the two are the same sort
        // only because of the early return above, and this function's own doc contemplates
        // relaxing that for the cross-sort provider case — deriving the mode keeps it
        // tracking the gate instead of silently becoming a cross-sort label match.
        let mode = BindingKeyMatch::for_bases(kb, ann_base, v_base);
        let slot = binding_index_for_param(kb, &merged, *p, mode).map(|i| &mut merged[i]);
        match slot {
            // A written ANONYMOUS wildcard (`Stream[T = ?]`) pins nothing —
            // the value's inferred binding replaces it instead of being
            // erased under it (the wildcard already passed conformance
            // against anything). A NAMED var (`Pair[A = ?t, B = ?t]`) is NOT
            // replaced: independently overwriting each slot would silently
            // lose the same-var tie the user wrote.
            // WI-1063: via the shared [`value_is_anonymous_wildcard`], which is the one owner
            // of "the author wrote `?` here". It reads the PARSER's carrier as well as the
            // `type_var` one this site used to test alone — a widening, and a measured one:
            // the full workspace suite is green either way, so no delivered program reaches
            // this site with an anonymous `Var::Global` annotation. Shared anyway, because a
            // second reader of the convention is how the two spellings drift apart.
            Some(slot) if value_is_anonymous_wildcard(kb, &slot.1) => {
                slot.1 = v.clone();
                changed = true;
            }
            Some(_) => {}
            None => {
                merged.push((*p, v.clone()));
                changed = true;
            }
        }
    }
    if !changed {
        return None;
    }
    let base = kb.make_sort_ref(ann_base);
    Some(parameterized_value(kb, base, &merged, span, owner))
}

/// WI-374: read a type as a SORT APPLICATION — `(base sort, written
/// bindings)` — resolving a defined-type / alias to its shape first (WI-381),
/// so a structured alias contributes its definition-fixed bindings and a bare
/// alias OF a bare sort reports the UNDERLYING base (`sort MyList = List`
/// participates like `List`). `None` when the type is not a sort application
/// (arrow, tuple, projection, var, …). Shared by the let-annotation merge and
/// the signature expansion so WI-381 alias semantics live in one place.
pub(super) fn sort_application_parts(
    kb: &mut KnowledgeBase,
    ty: &Value,
) -> Option<(Symbol, Vec<(Symbol, Value)>)> {
    if let Some(s) = extract_sort_ref_sym(kb, ty) {
        // A parametric sort is never an alias: a non-empty declared param set skips the
        // alias-shape fact scans on the hot path. The declaration's names, not the canonical
        // variables (`sort_type_params_as_pairs`), so the loader may ask it too — a refused
        // declaration's parameter has no variable published, and that reader asserts one.
        if !kb.type_param_syms_of(s).is_empty() {
            return Some((s, vec![]));
        }
        match resolve_alias_shape(kb, s) {
            Some(shape) => match extract_type(kb, &TermIdView(shape)) {
                TypeExtractor::Parameterized { base, bindings } => Some((base, bindings)),
                _ => Some((
                    extract_sort_ref_sym(kb, &TermIdView(shape)).unwrap_or(s),
                    vec![],
                )),
            },
            None => Some((s, vec![])),
        }
    } else {
        match extract_type(kb, ty) {
            TypeExtractor::Parameterized { base, bindings } => Some((base, bindings)),
            _ => None,
        }
    }
}
