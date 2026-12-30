//! Validating call arguments against parameters: argument binding, arrow/callback
//! checks, arity and result-column errors, effect-row self-contradiction.

use super::*;

/// WI-408: outcome of validating one supplied argument / field value against
/// its declared type.
pub(super) enum ArgValidation {
    /// Conforms as-is, or unchecked (a non-ground / polymorphic position is
    /// left for spec-op dispatch / return conformance).
    Ok,
    /// Bare `T` supplied for a declared `Option[T]`: accepted by INSERTING a
    /// `some(...)` coercion around the argument occurrence (the WI-408
    /// some-insertion pass — first slice of the implicit-conversion
    /// framework). The payload is the resolved declared `Option` type, which
    /// the caller stamps onto the synthesized wrapper node.
    WrapSome { declared: Value },
    /// Concrete, ground, and non-conforming.
    Fail(TypeError),
}

/// WI-385: subtype-check one supplied value's type (`actual`) against a declared
/// parameter / field type (`declared`), GATED on groundness. Both sides are
/// first walked through the inference `subst` (so a param a prior argument
/// already pinned reads as its concrete type); the check fires ONLY when both
/// resolve to a fully-concrete type (`resolved_type_is_ground`) — a polymorphic
/// or still-free position is left for spec-op dispatch / return conformance.
/// `Fail` carries the RESOLVED forms (a clean "expected Int, got String",
/// never a raw `?_`) when the concrete actual does not conform. The shared
/// core of the operation-argument (`check_apply_iter`) and entity-field
/// (`check_constructor_iter`) validation.
///
/// Two boundary CONVERSIONS are accepted rather than flagged:
///  - **value→Term reflection** (`is_reflect_term_type`): total, both positions.
///  - **some-coercion** (WI-408, both positions): a bare `T` against a declared
///    `Option[T]` validates `actual` against the element `T` and, on success,
///    returns `WrapSome` — the caller wraps the argument occurrence in a
///    synthesized `some(...)`, so the value is PROPERLY Option-typed at
///    runtime (replaces WI-385's lenient-accept interim, under which the
///    value stayed bare in memory). A bare value that would need a NESTED
///    insertion (`Option[Option[T]]` supplied a bare `T`) is rejected loudly —
///    one wrap is inserted, never a silent double-wrap.
pub(super) fn validate_arg_against_param(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    actual: &Value,
    declared: &Value,
    span: Option<Span>,
    context: TypeErrorContext,
    // Read as [`validate_arg_as_written`] reads it.
    actual_node: Option<&Rc<NodeOccurrence>>,
) -> ArgValidation {
    let verdict = validate_arg_as_written(kb, subst, actual, declared, span, context.clone(), actual_node);
    if matches!(verdict, ArgValidation::Fail(_)) || !type_contains_callable(kb, declared) {
        return verdict;
    }
    let mut trial = subst.clone();
    if function_takes_less(kb, &mut trial, actual, declared) {
        return ArgValidation::Fail(TypeError::TypeMismatch {
            site: TypeError::here(),
            span,
            context,
            expected: walk_type_deep_value(kb, subst, declared),
            quoted: None,
            actual: walk_type_deep_value(kb, subst, actual),
        });
    }
    verdict
}

/// Proposal 077.1 §5 — does a function in `actual` take less than the function type that stands
/// there in `declared`? A type argument left out in a parameter of a function type is a type
/// parameter of the function type, so `f: (b: Bag) -> Int64` takes a `Bag` of every type, and
/// `intBag(b: Bag[Int64])` is no such function: the body may give `f` a `Bag[Bool]` (MEASURED
/// 2026-12-30, before: `both(intBag)` loaded, and `intBag` was called with one). The relation
/// reads a slot left out as any instantiation, so it cannot see this: each such slot is asked
/// here as an unknown type of its own ([`SlotVar::Rigid`]).
///
/// A parameter of `actual` that is still open is compared by unification, in `trial`, where the
/// two have one head: `same[A](a: Bag[A], b: Bag[A])` does not take two bags of two types.
pub(super) fn function_takes_less(
    kb: &mut KnowledgeBase,
    trial: &mut Substitution,
    actual: &Value,
    declared: &Value,
) -> bool {
    let actual = walk_view(kb, trial, actual);
    let declared = walk_view(kb, trial, declared);
    if let (Some((Some(d_param), d_result, _)), Some((Some(a_param), a_result, _))) =
        (arrow_parts(kb, &declared), arrow_parts(kb, &actual))
    {
        let d_param = walk_view(kb, trial, &d_param);
        let a_param = walk_view(kb, trial, &a_param);
        let pairs: Vec<(Value, Value)> = if both_named_tuples(kb, &d_param, &a_param) {
            let d_fields = named_tuple_fields(kb, &d_param);
            let a_fields = named_tuple_fields(kb, &a_param);
            if d_fields.len() != a_fields.len() {
                return false;
            }
            // By label where the two have the same labels, by position otherwise (§4.4).
            let of_label = |label: &Symbol| a_fields.iter().find(|(k, _)| k == label).map(|(_, a)| a.clone());
            let by_label: Option<Vec<Value>> = d_fields.iter().map(|(k, _)| of_label(k)).collect();
            let given = by_label.unwrap_or_else(|| a_fields.iter().map(|(_, a)| a.clone()).collect());
            d_fields.into_iter().map(|(_, d)| d).zip(given).collect()
        } else {
            vec![(d_param, a_param)]
        };
        if pairs.iter().any(|(d, a)| parameter_takes_less(kb, trial, a, d)) {
            return true;
        }
        return function_takes_less(kb, trial, &a_result, &d_result);
    }
    match (extract_type(kb, &declared), extract_type(kb, &actual)) {
        (
            TypeExtractor::Parameterized { base: d_base, bindings: d_bindings },
            TypeExtractor::Parameterized { base: a_base, bindings: a_bindings },
        ) if same_sort_canonical(kb, d_base, a_base) => d_bindings.iter().any(|(k, d)| {
            let short = short_name_of(kb.local_name_of(*k)).to_owned();
            a_bindings
                .iter()
                .find(|(ak, _)| short_name_of(kb.local_name_of(*ak)) == short)
                .is_some_and(|(_, a)| function_takes_less(kb, trial, a, d))
        }),
        // A tuple's components, by label; two tuples with other labels are the relation's to report.
        (TypeExtractor::NamedTuple(d_fields), TypeExtractor::NamedTuple(a_fields)) => {
            d_fields.iter().any(|(label, d)| {
                a_fields
                    .iter()
                    .find(|(k, _)| k == label)
                    .is_some_and(|(_, a)| function_takes_less(kb, trial, a, d))
            })
        }
        _ => false,
    }
}

/// Does a parameter typed `taken` take less than one typed `given`, a parameter of a function
/// type: is there a type for the slots that `given` leaves out at which `taken` refuses the
/// value? See [`function_takes_less`].
pub(super) fn parameter_takes_less(
    kb: &mut KnowledgeBase,
    trial: &mut Substitution,
    taken: &Value,
    given: &Value,
) -> bool {
    if !leaves_a_slot_open(kb, given) {
        return false;
    }
    // A function that is given takes every instance of what its own parameters leave out, which
    // is how the relation reads them as written: `h(g: (b: Bag[Int64]) -> Int64)` takes one.
    let every = expand_sorts_where_it_stands(kb, given, SlotVar::Rigid);
    let taken = walk_type_deep_value(kb, trial, taken);
    if resolved_type_is_determined(kb, &taken) {
        // A parameter that refuses the type as it is written is the relation's to report.
        return !types_compatible(kb, trial, &every, &taken)
            && types_compatible(kb, &mut trial.clone(), given, &taken);
    }
    let head = type_base_sort_view(kb, &every);
    head.is_some() && head == type_base_sort_view(kb, &taken) && !unify_types(kb, trial, &every, &taken)
}

/// [`validate_arg_against_param`], a type argument that a function type leaves out read as any.
fn validate_arg_as_written(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    actual: &Value,
    declared: &Value,
    span: Option<Span>,
    context: TypeErrorContext,
    // WI-20260824-Q0093: the occurrence `actual` is the type OF, when the caller has one
    // — read only on the failure path, by [`quoted_type_value`], so a rejected
    // `Type`-valued expression is quoted. `None` from a caller with no
    // expression in hand (a relational result column, a declared/actual signature pair).
    actual_node: Option<&Rc<NodeOccurrence>>,
) -> ArgValidation {
    let actual_g = walk_view(kb, subst, actual);
    let declared_g = walk_view(kb, subst, declared);
    // WI-836: [`walk_view`] resolves only the HEAD var / sort-alias chain — it stops at a
    // `Term::Fn`, so a type variable NESTED inside a sort application survives it. Feeding
    // that head-only resolution to `resolved_type_is_ground`, a WHOLE-STRUCTURE predicate,
    // read a param written `List[T = X]` (op type param) or `Box[T = T, O = O]` (the sort's
    // own params, written out) as NON-ground even once σ had fully bound it — so the gate
    // below SKIPPED the check and every generic multi-argument operation silently accepted
    // heterogeneous arguments. RETRY deeply on the non-ground verdict, which pairs the
    // predicate with a resolution of matching depth. (The narrative — why the three
    // neighbouring checks all fire, so the area looked covered — is in
    // `wi836_type_var_arg_agreement_test`'s module doc, beside the programs that pin it.)
    //
    // THIS is the site that must decide it, not the arg-unify loops whose `unify_types`
    // boolean is discarded: unify is EQUALITY, while this check is SUBTYPING plus the three
    // conversions below (reflect-`Term`, WI-408 some-coercion, provider-admissible
    // carrier→bare-spec). A unify-false would over-reject all three.
    //
    // Retried, not substituted for the shallow walk: for a shallow-ground value the deep
    // walk is an identity (groundness means no var and no sort-param ref anywhere left to
    // substitute), so this buys the newly-checkable case without putting an occurrence
    // rebuild on the hot path of every conforming argument. PURE σ (`walk_type_deep_value`,
    // not the grounding `resolve_type_deep_value`): a rigid projection stays an inert
    // neutral leaf and so stays non-ground and skipped, exactly as before — this widens
    // what σ RESOLVES, never what it δ-grounds.
    //
    // WITHHELD WHEN A CALLABLE APPEARS ANYWHERE ([`type_contains_callable`]). This gate does
    // not OWN arrow conformance: an arrow argument is routed to the component-wise
    // `validate_arrow_param_result` (WI-469) and `validate_callback_effect_row` (WI-440)
    // precisely BECAUSE its components must be judged one at a time with the effects row
    // left to dispatch. Deep-walking σ into a callback's row makes the arrow read as ground,
    // which hands it instead to the whole-type `types_compatible`, which decides the row as a
    // whole where dispatch decides it later. Measured, not predicted, when a `Function` slot
    // still stated no parameter count: without this, `wi787_eta_spread_named_tuple_test` (3
    // cases), `wi784_closure_arity_test`'s rigid-`A` case and `wi424`'s row-gated callback all
    // flipped from load-clean to refused.
    //
    // WI-1085 — THE HOLE THIS LEFT IS CLOSED, and NOT by moving this carve-out. The gap
    // pinned here as `known_gap_two_callback_arguments_sharing_a_type_var_are_not_checked`
    // was read as a consequence of the withholding alone; it was equally a consequence of the
    // checker the callable is routed TO, which tested each component for groundness AS
    // WRITTEN and so skipped a variable σ had already pinned. Resolving the component first
    // (WI-1084 for the result, WI-1085 for the param) closes it with this withholding
    // untouched — the pin is now the positive `two_callback_arguments_sharing_a_type_var_-
    // must_agree`.
    //
    // STRUCTURAL, not a head test — the correction the first cut needed. `types_compatible`
    // DECOMPOSES a sort application down to `arrow_compatible_view`, so a callable NESTED in
    // one is judged by the same arrow relation as a top-level one: measured, a head-only
    // guard newly REFUSED `take[X](l: List[T = Function[A = X, B = Int64]], w: X)` applied
    // to a list of a 2-parameter operation's eta arrow, a program that loads clean before
    // WI-836. The withholding is decided on the DEEP-WALKED pair, which additionally covers
    // a callable σ INTRODUCES (`List[T = X]` with `X := (Int64) -> Bool`) — a shallow test
    // could not see that one at all. When it fires, the SHALLOW pair is kept and the gate
    // below skips exactly as it did before this ticket.
    // WI-1059: the DETERMINED reading — a `Var::Rigid` is not a hole, so a pair carrying one
    // is checkable here (see [`type_value_is_ground_g`] for why this is a different question
    // from the CONCRETE one WI-387 FIX 3 asks of the same walk). This is the gate whose skip
    // was WI-1059's second leak: a rigidified `E` made the pair non-ground and the function
    // returned `Ok` without checking anything.
    let mut both_ground =
        resolved_type_is_determined(kb, &actual_g) && resolved_type_is_determined(kb, &declared_g);
    // Groundness (cheap, and the verdict on a measured 69% of calls) is tested FIRST, so a
    // conforming concrete argument never pays for the walk or the callable scan.
    let mut holds_callable = false;
    let (actual_g, declared_g) = if both_ground {
        (actual_g, declared_g)
    } else {
        let deep_a = walk_type_deep_value(kb, subst, &actual_g);
        let deep_d = walk_type_deep_value(kb, subst, &declared_g);
        // WI-20261024-XGRKZ — a parameter whose type a higher-kinded parameter heads
        // (`x: F[T = Int64]`) is taken at the constructor σ fills it with: `F := Option`
        // makes it `Option[T = Int64]`, and the argument is checked there. The pure walk
        // leaves the head as written, so the pair read as open and `Lift.lift(car(n: 1),
        // some("s"))` was checked against nothing (MEASURED). Only the head is filled
        // ([`fill_higher_kinded_heads`]): a projection stays the neutral it is, and a
        // callback's row is not walked. IN BOTH BRANCHES: a pair holding a callable keeps its
        // shallow form, and the head rule below then reads the filled head too —
        // `[lambda …]` where `F[T = (Int64) -> Int64]` is `Option[…]` is refused at
        // `Option`/`List`; left `F`, the rule declined it and the call loaded (MEASURED).
        let fill = |kb: &mut KnowledgeBase, d: Value| fill_higher_kinded_heads(kb, subst, &d).unwrap_or(d);
        if type_contains_callable(kb, &deep_a) || type_contains_callable(kb, &deep_d) {
            holds_callable = true;
            (actual_g, fill(kb, declared_g))
        } else {
            let deep_d = fill(kb, deep_d);
            both_ground = resolved_type_is_determined(kb, &deep_a)
                && resolved_type_is_determined(kb, &deep_d);
            (deep_a, deep_d)
        }
    };
    if !both_ground {
        // The arrows the pair holds are judged here, where the pair is withheld from the
        // whole-type relation ([`callback_rows_error`]).
        if holds_callable {
            if let Some(err) = callback_rows_error(kb, subst, &declared_g, &actual_g, span, &context, actual_node) {
                return ArgValidation::Fail(err);
            }
        }
        // WI-469: a denoted-bearing arrow callback param whose EFFECTS row is
        // non-ground (it carries the op's `EffP` type-param and a binder-relative
        // `-Modify[x]`) makes the WHOLE arrow non-ground, so the gate above would
        // skip it — silently accepting a callback whose CONCRETE param/result
        // element type is wrong (a `(String) -> Bool` where `(Int64) -> Bool` is
        // declared). When the arrow's param/result ARE concrete, validate them
        // here (contravariant param, covariant result); the effects-row alignment
        // stays deferred to dispatch / `validate_callback_effect_row`. A genuinely
        // polymorphic param/result (a free type-var) stays non-ground and is left
        // for dispatch — distinguishing polymorphic-non-ground from denoted-but-
        // concrete, the WI-385 groundness discipline.
        if let Some(err) =
            validate_arrow_param_result(kb, subst, &actual_g, &declared_g, span, &context)
        {
            return ArgValidation::Fail(err);
        }
        // WI-RKMD4: THE VARIABLE FREES ITS OWN SLOT, NOT THE HEAD ABOVE IT. Everything
        // above this line treats "not ground" as "not mine to decide", and for the
        // variable-occupied SLOTS that is right. It is not right for the constructor the
        // slots hang off: `Message[Trust = Untrusted]` against `Text[Trust = ?t]` is a
        // decided mismatch at `Message`/`Text` no matter what `?t` turns out to be, and
        // returning `Ok` here is what let it through. See [`nominal_head_mismatch`] for
        // why a silent pass is the WORST outcome available at this gate rather than a
        // neutral one.
        //
        // The pair here is the WI-836 retry's — DEEP-walked, or the shallow one it kept for
        // a callable. Either is admissible: a shallow read resolves strictly less, and
        // less-resolved can only make this check DECLINE (a var and a sort-param are both
        // "not a nominal head"), never claim a mismatch it would not claim deeply.
        if nominal_head_mismatch(kb, subst, &actual_g, &declared_g, HeadPosition::Argument) {
            return ArgValidation::Fail(conformance_error(
                kb,
                declared_g,
                actual_g,
                span,
                context,
                actual_node,
            ));
        }
        // THE CALLABLE-KIND VERDICT IS NOT ASKED AGAIN HERE, and it was until
        // `/code-review` read the call above. `nominal_head_mismatch`'s FIRST statement is
        // `callable_against_callable_free(actual, declared)` on these same two values, so a
        // second call on the line below could never be true — the comment defending it
        // ("the two reach different pairs: this one sees the whole argument, that one the
        // per-binding descent") described where the verdict was FIRST placed, not where it
        // ended up. MEASURED before removing it: neutralized, the anthill-core suite is
        // 5605/0, unchanged. The whole-argument pair is covered — by the call inside
        // `nominal_head_mismatch`, which the head test above reaches with it.
        //
        // WI-408'S SOME-COERCION WHERE THE OPTION IS NOT DETERMINED YET (`k: Option[T = A]`, `A`
        // bound by a later argument or never): a value that is decidedly no option conforms to
        // no `Option[T = …]` as it is, whatever `A` becomes, so the payload is the one reading
        // left — checked against the element as the ground path does, and wrapped. Returned
        // `Ok`, the call left the value bare in memory while every projection over the parameter
        // read it as wrapped, and `match k` failed at run time (`orElse(41, 0)` over `d: k.T`;
        // `f(3, b)` over a value-in-type payload — MEASURED: review 9); read raw instead, `k.T`
        // asked the bare value for a member and correct calls were refused.
        //
        // So is a call whose type is open and can be no option ([`payload_of_no_option`]):
        // `?a - ?b` at a bare `v: Option`, which says nothing of what it holds
        // ([`inferred_payload_slot`]).
        let can_be_no_option = |kb: &mut KnowledgeBase| {
            is_open_type(kb, &actual_g)
                && actual_node.is_some_and(|node| {
                    payload_of_no_option(kb, subst, &declared_g, node).is_some()
                })
        };
        if is_option_type(kb, &declared_g)
            && (decidedly_not_an_option(kb, &actual_g) || can_be_no_option(kb))
        {
            return some_coercion(kb, subst, actual_g, declared_g, span, context, actual_node);
        }
        return ArgValidation::Ok;
    }
    // value→Term reflection: total conversion, accept any actual vs declared Term.
    if is_reflect_term_type(kb, &declared_g) {
        return ArgValidation::Ok;
    }
    if types_compatible(kb, subst, &actual_g, &declared_g) {
        return ArgValidation::Ok;
    }
    // A REFUSED PAIR HOLDING CALLABLES IS NAMED BY ITS ROW where a row is what refuses it: the
    // relation above has decided, and this only says why. A callback a context-free lambda
    // types ground — `lambda () -> put(r, 4)` is `() -> Int64 @ {Modify[r]}` by its own tuple
    // (kernel-language §4.7) — reaches this ground path, where the non-ground one above names
    // the callback's row (`an arrow inside the declared type (a closed row)`).
    if type_contains_callable(kb, &declared_g) {
        if let Some(err) =
            callback_rows_error(kb, subst, &declared_g, &actual_g, span, &context, actual_node)
        {
            return ArgValidation::Fail(err);
        }
    }
    // WI-408 some-coercion: a non-conforming value against `Option[T]`
    // re-checks against the element `T` (so `description: "…"` peels to a
    // Term and the reflection above accepts it) and reports the wrap. Runs
    // AFTER `types_compatible` so an already-conforming Option is never
    // re-wrapped; an `Option[T]` actual against `Option[Option[T]]` declared
    // is a valid PAYLOAD and takes the one outer wrap.
    if is_option_type(kb, &declared_g) {
        return some_coercion(kb, subst, actual_g, declared_g, span, context, actual_node);
    }
    // WI-385: a concrete carrier conforms to a BARE spec it PROVIDES — e.g.
    // `List[Int]` passed where `Stream` is declared (`List provides Stream`).
    // `types_compatible` confines provider-admissibility to its bare↔bare arm (so
    // it never drops a PARAMETERIZED spec's bindings), so a parameterized-carrier-
    // vs-bare-spec pairing reaches here unaccepted. The declared spec here is bare
    // (no bindings to drop), so an admissible provider is sound to accept —
    // restoring the pre-WI-385 behavior (no arg/field check rejected it) for the
    // concrete-provider→bare-spec case.
    if let (Some(actual_base), Some(declared_sort)) = (
        type_base_sort_view(kb, &actual_g),
        extract_sort_ref_sym(kb, &declared_g),
    ) {
        if sort_provides_admissibly(kb, actual_base, declared_sort) {
            return ArgValidation::Ok;
        }
    }
    ArgValidation::Fail(conformance_error(
        kb,
        declared_g,
        actual_g,
        span,
        context,
        actual_node,
    ))
}

/// WI-408: `actual` against the option `declared` as its `some(…)` payload — checked against the
/// element and wrapped, or refused naming the OUTER pair.
fn some_coercion(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    actual_g: Value,
    declared_g: Value,
    span: Option<Span>,
    context: TypeErrorContext,
    actual_node: Option<&Rc<NodeOccurrence>>,
) -> ArgValidation {
    match extract_type_param(kb, &declared_g, "T") {
        // An option given for an `Option[T = Term]` is the slot's value: what it holds converts
        // to a `Term`, as any value does at one. Read as the payload, which a `Term` admits too,
        // `some("s")` went in as `some(some("s"))` (MEASURED, WI-20261227-0H77H: `qt(q:
        // some("s"))` in an operation body, over `q: Option[T = Term]`).
        Some(inner) if is_reflect_term_type(kb, &inner) && is_option_type(kb, &actual_g) => {
            ArgValidation::Ok
        }
        Some(inner) => {
            match validate_arg_against_param(
                kb,
                subst,
                &actual_g,
                &inner,
                span,
                context.clone(),
                actual_node,
            ) {
                ArgValidation::Ok => ArgValidation::WrapSome {
                    declared: declared_g,
                },
                // A callback's row refused at the payload names its own cause, which the outer
                // pair would hide (`expected Option[T = () -> Int64], got () -> Int64`).
                ArgValidation::Fail(err @ TypeError::Other { .. }) => ArgValidation::Fail(err),
                // WrapSome: the value is bare at BOTH depths of a nested
                // Option — a single wrap cannot repair it; demand the
                // explicit inner `some(...)` rather than silently
                // guessing the nesting depth. Fail: report the OUTER
                // expected/actual pair (clearer than the peeled element
                // mismatch).
                ArgValidation::WrapSome { .. } | ArgValidation::Fail(_) => {
                    ArgValidation::Fail(TypeError::TypeMismatch {
                        site: TypeError::here(),
                        span,
                        context,
                        expected: declared_g,
                        quoted: quoted_type_value(kb, actual_node, &actual_g),
                        actual: actual_g,
                    })
                }
            }
        }
        // A bare `Option` (unconstrained element) has no element to
        // re-check — any value is its `some` payload.
        None => ArgValidation::WrapSome {
            declared: declared_g,
        },
    }
}

/// The slot a value meets where the `some` coercion will wrap it ([`some_coercion`]): the payload
/// `T` of an `Option[T = …]` slot given a value decidedly no option — the slot its wrapped twin
/// `some(…)` meets — for the inference a call and a construction make before they check. `None`
/// for any other slot or value. Met as the whole `Option`, a callback bound nothing:
/// `runOpt(q, lambda (z) -> put(q, 5))` over `o: Option[T = (k: Cell[V = Int64]) -> Int64 @
/// {E}]` was refused "unconstrained", where `runOpt(q, some(lambda …))` ran (MEASURED). The
/// argument is read under `subst`, as the check reads it.
pub(super) fn some_coerced_slot(
    kb: &KnowledgeBase,
    subst: &Substitution,
    slot: &Value,
    arg: &Value,
) -> Option<Value> {
    if !is_option_type(kb, slot) || !decidedly_not_an_option(kb, &walk_view(kb, subst, arg)) {
        return None;
    }
    extract_type_param(kb, slot, "T")
}

/// The slot the argument `value`, of type `arg`, meets for the inference a call and a construction
/// make before they check: [`some_coerced_slot`]'s, and the payload's too where the argument's type
/// is open and the call can give no option ([`payload_of_no_option`]). Met as a bare `Option`,
/// `?a - ?b` was given the type `Option` and taken for the slot's own value, and a goal's `raw(v: ?a
/// - ?b)` met no fact, with no message (MEASURED, WI-20261227-0H77H).
pub(super) fn inferred_payload_slot(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    slot: &Value,
    arg: &Value,
    value: &Rc<NodeOccurrence>,
) -> Option<Value> {
    if let Some(payload) = some_coerced_slot(kb, subst, slot, arg) {
        return Some(payload);
    }
    if !is_option_type(kb, slot) {
        return None;
    }
    let arg = walk_type_deep_value(kb, subst, arg);
    is_open_type(kb, &arg)
        .then(|| payload_of_no_option(kb, subst, slot, value))
        .flatten()
}

/// The slot a computed value of type `ty` meets in a clause where it is the PAYLOAD of `slot`, an
/// `Option[T]` ([`some_coercion`]): one decidedly no option ([`some_coerced_slot`]), or an option
/// where the slot holds options of options and it is no value of the slot itself (`opt(1)`, an
/// `Option[T = String]`, at an `Option[T = Option[T = String]]`). `None` where the value is the
/// slot's own, or its type is still open and may be.
pub(super) fn some_payload_slot(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    slot: &Value,
    ty: &Value,
) -> Option<Value> {
    // At what the clause has said of the slot: beside `k: opt(1)`, the `v` of `boxk(k: E, v:
    // Option[T = E])` holds options of options.
    let slot = &walk_type_deep_value(kb, subst, slot);
    if let Some(payload) = some_coerced_slot(kb, subst, slot, ty) {
        return Some(payload);
    }
    let ty = walk_type_deep_value(kb, subst, ty);
    // A bare `Option` says nothing of what it holds: a value that is no option is its payload, at
    // the value's own type ([`some_coercion`]), and any option is its own.
    if is_bare_option(kb, slot) {
        return decidedly_not_an_option(kb, &ty).then_some(ty);
    }
    // A value of the very type the slot holds is its payload, whatever that type turns out to be:
    // no type is an option of itself. `idE(?x)`, over `idE(x: E) -> E`, is one at an `Option[T = E]`.
    let holds = extract_type_param(kb, slot, "T").filter(|_| is_option_type(kb, slot));
    if let Some(holds) = holds.filter(|holds| views_structurally_equal(kb, holds, &ty)) {
        return Some(holds);
    }
    let payload = option_of_options(kb, slot).filter(|_| is_an_option(kb, &ty))?;
    // By conformance, as an operation body's argument is met: an `Option[T = red]` is a value of
    // an `Option[T = Colour]`. What an option holds may be open, as beside `some(none())`.
    let conforms = |kb: &mut KnowledgeBase, to: &Value| {
        let to = walk_type_deep_value(kb, subst, to);
        types_compatible(kb, &mut subst.clone(), &ty, &to)
            || unify_types(kb, &mut subst.clone(), &to, &ty)
    };
    (!conforms(kb, slot) && conforms(kb, &payload)).then_some(payload)
}

/// Is `slot` an `Option` that says nothing of what it holds (`v: Option`)?
pub(super) fn is_bare_option(kb: &KnowledgeBase, slot: &Value) -> bool {
    is_option_type(kb, slot) && extract_type_param(kb, slot, "T").is_none()
}

/// Is `ty` a sort applied over an option, at any depth (`Bx[E = Option[T = String]]`, a list of
/// these, a tuple with one)?
pub(super) fn is_applied_over_an_option(kb: &KnowledgeBase, ty: &Value) -> bool {
    let components = named_tuple_fields(kb, ty);
    components
        .iter()
        .any(|(_, component)| is_applied_over_an_option(kb, component))
        || nominal_head_parts(kb, ty).is_some_and(|(_, bindings)| {
            bindings
                .iter()
                .any(|(_, held)| is_option_type(kb, held) || is_applied_over_an_option(kb, held))
        })
}

/// Is `slot` an `Option` declared to hold options?
pub(super) fn holds_options_of_options(kb: &KnowledgeBase, slot: &Value) -> bool {
    option_of_options(kb, slot).is_some()
}

/// The payload of `slot`, where it holds options of options.
fn option_of_options(kb: &KnowledgeBase, slot: &Value) -> Option<Value> {
    is_option_type(kb, slot)
        .then(|| extract_type_param(kb, slot, "T"))
        .flatten()
        .filter(|payload| is_option_type(kb, payload))
}

/// What a value written at the `Option` slot `slot` is asked for its type by, to say whether it is
/// the slot's payload: the value itself, or, where it is written `some(…)` and the slot may hold
/// options of options, what that holds — `some(txt(1))` at an `Option[T = Option[T = String]]` is
/// the payload, and `some(opt(1))` the slot's own. `None` where the writing says it is the slot's
/// own: `none`, and a `some(…)` where the slot holds no option.
pub(crate) fn asked_at_option(
    kb: &KnowledgeBase,
    slot: &Value,
    value: &Value,
) -> Option<AskedAtOption> {
    let mut value = value.clone();
    // What the `some(…)` read so far stand at; `None` once it is a type nothing has fixed.
    let mut at = Some(slot.clone());
    let mut in_some = false;
    while crate::kb::load::is_written_option(kb, &value) {
        let holds = at.and_then(|at| extract_type_param(kb, &at, "T"));
        at = match holds {
            Some(holds) if is_option_type(kb, &holds) => Some(holds),
            Some(holds) if !may_become_an_option(kb, &holds) => return None,
            _ => None,
        };
        value = held_in_some(kb, &value)?;
        in_some = true;
    }
    Some(AskedAtOption {
        value,
        in_some,
        holds_unknown: at.is_none(),
    })
}

/// [`asked_at_option`]'s answer.
pub(crate) struct AskedAtOption {
    /// The value, out of each `some(…)` it is written in.
    pub(crate) value: Value,
    /// Is it written in one?
    pub(crate) in_some: bool,
    /// Is what the slot holds a type nothing has fixed (`v: Option[T = E]`)? The loader puts no
    /// `some` around data there.
    pub(crate) holds_unknown: bool,
}

/// What `value` holds, written `some(…)`; `None` for `none`.
pub(super) fn held_in_some<V: TermView>(kb: &KnowledgeBase, value: &V) -> Option<Value> {
    let ViewHead::Functor { pos_arity, .. } = value.head(kb) else {
        return None;
    };
    let positional = view_pos_children(kb, value, pos_arity).into_iter();
    let named = view_named_children(kb, value).into_iter();
    positional.chain(named.map(|(_, held)| held)).next()
}

/// May the `Option` type `slot` hold options, for all that is known of it here: is what it holds a
/// type nothing has fixed?
pub(crate) fn holds_a_type_unknown(kb: &KnowledgeBase, slot: &Value) -> bool {
    extract_type_param(kb, slot, "T").is_none_or(|holds| may_become_an_option(kb, &holds))
}

/// Is `ty` a type nothing has fixed yet ([`is_open_type`]) that an instance may make an option: not
/// an opaque sort's name (`Type`), which stands for itself?
fn may_become_an_option(kb: &KnowledgeBase, ty: &Value) -> bool {
    match type_head(kb, ty) {
        TypeHead::SortRef(_) => is_type_param_view(kb, ty),
        _ => is_open_type(kb, ty),
    }
}

/// Can what the clause has yet to say of `ty`, the type of a value at the `Option` slot `slot`,
/// make it the slot's payload ([`some_payload_slot`])? It is open itself — `same(txt(1))` over
/// `same[A](a: A) -> A`, before `txt(1)` is read — or, where the slot holds options of options, an
/// option of what is.
pub(super) fn payload_is_undecided(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    slot: &Value,
    ty: &Value,
) -> bool {
    let slot = &walk_type_deep_value(kb, subst, slot);
    if !is_option_type(kb, slot) {
        return false;
    }
    let ty = walk_type_deep_value(kb, subst, ty);
    is_open_type(kb, &ty)
        || option_of_options(kb, slot).is_some()
            && is_option_type(kb, &ty)
            && extract_type_param(kb, &ty, "T").is_none_or(|of| is_open_type(kb, &of))
}

/// Can what the clause has yet to say of the `Option` slot `slot` itself make an option of type
/// `ty` its payload: is what the slot holds still open? `boxk(v: opt(1), k: opt(1))` over
/// `boxk(k: E, v: Option[T = E])`, before `k` is read.
pub(super) fn slot_may_hold_options(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    slot: &Value,
    ty: &Value,
) -> bool {
    let slot = walk_type_deep_value(kb, subst, slot);
    let ty = walk_type_deep_value(kb, subst, ty);
    is_option_type(kb, &slot)
        && is_an_option(kb, &ty)
        && extract_type_param(kb, &slot, "T").is_some_and(|holds| is_open_type(kb, &holds))
}

/// The payload type of the `Option` slot `slot`, where the call `value`, whose own type is open,
/// can give no `Option` whatever fixes that type: the type it gives must provide a spec that no
/// provision answers at an `Option`. `?a + ?b` is one — nothing provides `Additive` at an
/// `Option` — and so is `top(?a, ?b)` over `top[A](a: A, b: A) -> A requires Ord[A]`; and a call
/// that gives the type of an argument which is one, `same(?a + ?b)`. Read as the slot's own
/// value, the arithmetic was held to an `Additive` at the `Option` and refused in a goal, and in a
/// head stored bare with no message (MEASURED).
pub(super) fn payload_of_no_option(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    slot: &Value,
    value: &Rc<NodeOccurrence>,
) -> Option<Value> {
    let slot = walk_type_deep_value(kb, subst, slot);
    if !is_option_type(kb, &slot) {
        return None;
    }
    // A bare `Option` holds a value of any type.
    let holds = extract_type_param(kb, &slot, "T");
    // Asked at an option of a type nothing has fixed (`Option[T = ?T]`, as a call opens a bare
    // `o: Option`), a provision has no answer yet; what no `Option` provides, that one does not.
    let option = match (&holds, nominal_head_parts(kb, &slot)) {
        (Some(holds), Some((option, _))) if is_open_type(kb, holds) => {
            Value::term(kb.make_sort_ref(option))
        }
        _ => slot,
    };
    if !gives_no_option(kb, &option, value) {
        return None;
    }
    Some(holds.unwrap_or_else(|| {
        let name = kb.intern("T");
        Value::Var(Var::Global(kb.fresh_var(name)))
    }))
}

/// [`payload_of_no_option`]'s question of `value`, at the `Option` type `option`.
fn gives_no_option(kb: &mut KnowledgeBase, option: &Value, value: &Rc<NodeOccurrence>) -> bool {
    let Some((op, pos, named)) = value.as_expr().and_then(expr_call_parts) else {
        return false;
    };
    let signature = kb.op_record(op).and_then(|rec| rec.signature.as_ref());
    let Some((gives, params)) = signature.map(|sig| (sig.return_type.clone(), sig.params.clone()))
    else {
        return false;
    };
    let parameter = |kb: &KnowledgeBase, ty: &Value| match type_head(kb, ty) {
        TypeHead::FlexVar(var) => Some(var),
        TypeHead::SortRef(name) | TypeHead::TypeVar(name) => type_param_global_var(kb, name),
        _ => None,
    };
    let Some(result) = parameter(kb, &gives) else {
        return false;
    };
    let mut at_option = Substitution::new();
    at_option.bind_value(kb, result, option.clone());
    // The spec whose member it is, at its parameters as the option fixes them; and each the
    // operation requires.
    let mut goals: Vec<SortGoal> = Vec::new();
    if let Some(spec) = spec_op_parent_sort(kb, op).filter(|_| woven_call_dispatches(kb, op)) {
        goals.push(sort_goal_from_subst(kb, &at_option, spec, None));
    }
    for entry in op_requires_entries(kb, op) {
        let entry = normalize_op_requires_entry(kb, &entry);
        let Some(mut goal) = goal_from_requires_entry(kb, &entry) else {
            continue;
        };
        goal.bindings
            .retain(|(_, ty)| parameter(kb, ty) == Some(result));
        for (_, ty) in &mut goal.bindings {
            *ty = option.clone();
        }
        goals.push(goal);
    }
    let unanswered = goals.into_iter().any(|goal| {
        !goal.bindings.is_empty()
            && spec_has_any_providers(kb, goal.spec_sort)
            && matches!(
                resolve_at_declaration(kb, &goal),
                ResolutionResult::NoMatch { .. }
            )
    });
    unanswered
        || arguments_at_their_parameters(kb, &params, pos, named)
            .into_iter()
            .any(|(_, argument, (_, ty))| {
                parameter(kb, ty) == Some(result) && gives_no_option(kb, option, argument)
            })
}

/// Each argument of a call that fills a parameter, with its place, positional before named, and
/// the parameter it fills.
pub(super) fn arguments_at_their_parameters<'a>(
    kb: &KnowledgeBase,
    params: &'a [(Symbol, Value)],
    pos_args: &'a [Rc<NodeOccurrence>],
    named_args: &'a [(Symbol, Rc<NodeOccurrence>)],
) -> Vec<(usize, &'a Rc<NodeOccurrence>, &'a (Symbol, Value))> {
    let slots = positional_param_indices(kb, params, pos_args.len(), named_args);
    let positional = pos_args
        .iter()
        .zip(slots)
        .map(|(arg, slot)| (arg, slot.and_then(|slot| params.get(slot))));
    let named = named_args
        .iter()
        .map(|(label, arg)| (arg, match_named_arg_param(kb, params, *label)));
    positional
        .chain(named)
        .enumerate()
        .filter_map(|(index, (arg, param))| Some((index, arg, param?)))
        .collect()
}

/// Is `ty` decidedly NOT an option — neither an option (bare, applied, or one of its
/// constructors' variant types; an alias of one reads as one through [`walk_view`]) nor a type
/// still open ([`is_open_type`]) that an option may yet turn out to be?
fn decidedly_not_an_option(kb: &KnowledgeBase, ty: &Value) -> bool {
    !is_open_type(kb, ty) && !is_an_option(kb, ty)
}

/// Is `ty` an option: `Option`, bare or applied, or one of its constructors' variant types
/// (`Option.some[T = String]`)?
fn is_an_option(kb: &KnowledgeBase, ty: &Value) -> bool {
    nominal_head_parts(kb, ty)
        .is_some_and(|(base, _)| is_option_sort(kb, kb.sort_of_constructor(base).unwrap_or(base)))
}

/// How many options deep is `ty`, read under `subst`: 2 for an `Option[T = Option[T = String]]`,
/// 0 for a `String`.
pub(super) fn option_depth(kb: &mut KnowledgeBase, subst: &Substitution, ty: &Value) -> usize {
    let mut depth = 0;
    let mut ty = Some(walk_type_deep_value(kb, subst, ty));
    while let Some(option) = ty.filter(|ty| is_an_option(kb, ty)) {
        depth += 1;
        ty = extract_type_param(kb, &option, "T");
    }
    depth
}

/// Is `ty` a type nothing has fixed yet: a variable, a declared type parameter, an unresolved
/// projection?
fn is_open_type(kb: &KnowledgeBase, ty: &Value) -> bool {
    match type_head(kb, ty) {
        TypeHead::FlexVar(_)
        | TypeHead::TypeVar(_)
        | TypeHead::Denoted
        | TypeHead::ExprCarried
        | TypeHead::RigidProjection
        | TypeHead::Nothing
        | TypeHead::Error => true,
        // A head that is itself a parameter — a declared type parameter, an opaque `sort T =
        // ?` — is no nominal head ([`nominal_head_parts`]), and still open.
        TypeHead::Parameterized { .. } | TypeHead::SortRef(_) => {
            nominal_head_parts(kb, ty).is_none()
        }
        TypeHead::Skolem(_)
        | TypeHead::Arrow
        | TypeHead::PolyType
        | TypeHead::EffectsRows
        | TypeHead::NamedTuple => false,
    }
}

/// WI-RKMD4: does `actual` disagree with `declared` at a NOMINAL HEAD CONSTRUCTOR —
/// the one verdict a pair the [`validate_arg_against_param`] groundness gate SKIPS can
/// still reach?
///
/// WHY THE SKIP WAS NOT A NEUTRAL OUTCOME. `both_ground` is the WI-385 discipline: a
/// position still carrying a variable is someone else's to settle, so leave it. That is
/// right about the variable's own SLOT and wrong about the constructor the slot hangs
/// off. `sum_flat(m: Text[Trust = ?t])` applied to a `Message[Trust = Untrusted]` is a
/// mismatch at `Message`/`Text` under EVERY instantiation of `?t`, and nobody downstream
/// re-asks it: the arg-unify loop's failure to bind `?t` is discarded, so `?t` stays free
/// and the RESULT type `Text[Trust = ?t]` reaches the next call still open. A free
/// variable is not a neutral leftover there — it is the MAXIMALLY PERMISSIVE value,
/// because the consumer instantiates it to whatever it wants. Measured on
/// `examples/guardians`, where `?t` is an information-flow label, the consumer was a
/// `sink(body: Text[Trust = Public])` and the accepted program was an exfiltration: the
/// silent pass LAUNDERED the label the signature exists to carry.
///
/// WHAT IT DECIDES, AND WHAT IT REFUSES TO DECIDE. Only the nominal spine — a bare sort
/// or a sort application, on BOTH sides, and not a `Function` spec. Every other form
/// answers "not mine": a variable (flex, rigid or a declared `type_var`), an arrow, a
/// named tuple, an effects row, a neutral projection, `nothing`. Those are the forms
/// whose conformance genuinely is deferred, and three of them (arrow, row, neutral) have
/// owners that this gate is deliberately positioned AFTER — `validate_arrow_param_result`,
/// `validate_callback_effect_row`, dispatch.
///
/// THE TWO CONVERSIONS ARE HEAD DISAGREEMENTS BY CONSTRUCTION, so neither may be read as
/// one: a declared reflect `Term` takes a value of any sort, and a declared `Option[T]`
/// takes a bare `T` through the WI-408 some-coercion. The ground path below the gate
/// accepts both INSTEAD of comparing, and this predicate must not contradict it. They are
/// withheld at DIFFERENT widths, which is the point of stating them separately: `Term`
/// takes any value at all, so nothing about the pair is decidable; the some-coercion
/// concerns only the OUTER head, so two `Option`s still descend and a wrong element sort
/// is refused under an `Option` exactly as under any other container.
///
/// `symmetric` is the DIRECTION question, and it is only false at the top. There the pair
/// is `actual <: declared` and the relation is the directed one. Below the top the
/// parameter's declared VARIANCE decides which side is the subtype, and this predicate
/// does not read variance — so it claims a mismatch only when NEITHER direction could
/// hold, the verdict covariant, contravariant, invariant and bivariant all agree on.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum HeadPosition {
    /// The outer ARGUMENT (or entity-field) position. Directed — the pair is `actual <:
    /// declared` — and the ONE place the two boundary conversions can apply.
    Argument,
    /// A nested binding, or a callback component. Neither boundary conversion reaches
    /// here.
    ///
    /// **THE PAIR IS STILL DIRECTED, and that is the correction /code-review found.** The
    /// sentence that stood here — "the parameter's declared VARIANCE is not read, so only
    /// a verdict both directions agree on may be claimed" — was true while every verdict
    /// under this position was symmetric, and stopped being true when WI-20260904-50B2K
    /// put [`callable_against_callable_free`], a ONE-DIRECTIONAL verdict, at
    /// [`nominal_head_mismatch`]'s top. It is claimed here, and soundly: every caller
    /// hands `(subtype-candidate, supertype-candidate)` in that order, and the
    /// CONTRAVARIANT caller reaches that convention by SWAPPING its operands rather than
    /// by asking a different question (see the parameter arm of [`validate_arrow_param_result`]). A directed
    /// verdict inside therefore reads one relation at both callers.
    ///
    /// **WHAT IS STILL NOT READ is the sort parameter's own VARIANCE at the per-binding
    /// descent**, which pairs `actual`'s binding with `declared`'s at the same label — a
    /// covariant reading. A verdict claimed there is wrong for a parameter declared
    /// contravariant.
    ///
    /// **BUILT, MEASURED AND NOT SHIPPED**, and the measurement is at the descent loop in
    /// [`nominal_head_mismatch`] rather than repeated here. The short of it: the gate is
    /// three lines ([`declared_variance`] has existed since WI-293), the INVARIANT default
    /// must ask the un-swapped direction or it refuses WI-836's program the moment its
    /// container is a user sort, and CONTRAVARIANT — the only arm that could then change
    /// an answer — reaches this descent zero times against ~196k reaches as the positive
    /// control. So the exposure is real and stated, and closing it waits for a program
    /// that reaches it. /code-review asked twice for an owner rather than prose; a ticket
    /// was written and deleted, because the description was longer than the fix and the
    /// fix turned out to be unmeasurable. WI-20260905-175SD owns what is actually missing:
    /// a PROGRAM that reaches this descent with a non-covariant parameter.
    Nested,
}

/// WI-20260904-50B2K — is `actual` a FUNCTION where `declared` can hold none? A decided
/// mismatch whatever the variables inside either side turn out to be, so it is claimable
/// on a NON-GROUND pair, which is the whole point: once an un-annotated lambda binder is
/// the engine's own variable, every type carrying one is non-ground and the groundness
/// gate withholds every verdict about it.
///
/// ONE DIRECTION, and the asymmetry is measured on both sides.
///   * ACTUAL callable, DECLARED callable-free: decided. There is no coercion from a
///     function to a type with no function anywhere in it.
///   * The REVERSE has two: an eta-lift and a zero-arg thunk. Claiming it broke
///     `wi_cbrsw_permission_effect_test::a_denial_of_a_sub_capability_does_not_forbid_the_
///     super_capability` with "expected () -> Unit, got Unit" on a program that must load.
///
/// `type_contains_callable` on the declared side, not a head test, is what keeps the
/// WI-408 some-coercion: a lambda handed to an `Option[T = Function[…]]` slot must be
/// WRAPPED, and that declared type contains a callable, so this declines.
fn callable_against_callable_free(kb: &KnowledgeBase, actual: &Value, declared: &Value) -> bool {
    // THE REFLECT-`Term` ESCAPE IS PART OF THE VERDICT, not of its callers. `value->Term`
    // is a TOTAL conversion — `validate_arg_against_param` states it as "accept any actual
    // vs declared Term" — so a function IS admissible in a `Term` slot and this claim must
    // decline. Found by `/code-review`, MEASURED: with the check left to the callers, this
    // verdict answered first at `nominal_head_mismatch`'s top and
    // `term_to_string(lambda x -> x)` flipped from LOADS CLEAN to "expected Term, got
    // ??param -> ??param" — while its ANNOTATED twin kept loading, because a ground pair
    // never reaches the non-ground branch at all. Asking it HERE is what makes one owner
    // cover both call sites; a caller-side guard is the shape that goes missing at the
    // second one.
    //
    // UNCONDITIONAL, where `nominal_head_mismatch`'s own reflect guard is
    // `HeadPosition::Argument`-gated: this verdict is an ADDITION, so declining more widely
    // than necessary can only withhold a refusal, never invent one.
    !is_reflect_term_type(kb, declared)
        && type_head_is_callable(kb, actual)
        && !type_contains_callable(kb, declared)
        && resolved_type_is_determined(kb, declared)
}

fn nominal_head_mismatch(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    actual: &Value,
    declared: &Value,
    position: HeadPosition,
) -> bool {
    // WITHHELD AT A CALLABLE HEAD — per NODE, which is as wide as WI-836's measurement
    // reaches and no wider. `types_compatible` decomposes a sort application down to
    // `arrow_compatible_view`, so comparing a `Function[A, B, E]` against anything here
    // would be a back door to the refusal WI-836 measured as WRONG: `take[X](l: List[T =
    // Function[A = X, B = Int64]], w: X)` applied to `cons(sub2, nil())` reaches this
    // descent as `Function[A = ?X, B = Int64]` against `Int64`, and that program loads and
    // evaluates (`wi836…::a_callback_slot_nested_in_a_sort_application_still_withholds`).
    //
    // NOT the whole-type [`type_contains_callable`], which is the withholding the WI-836
    // retry itself uses and which would be an exclusion wider than its justification here:
    // that ticket's evidence is about a callable being COMPARED, not about one being
    // present somewhere in the type. A callable nested in a binding this walk never
    // reaches — `Config[Fmt = Text[Trust = ?t], Hook = Function[…]]` — leaves the `Fmt`
    // disagreement perfectly decidable, and the coarse test would have dropped it. An
    // ARROW head needs no mention: it is not a nominal head, so it declines below anyway.
    // WI-20260904-50B2K — ABOVE the withholding below, because that withholding is
    // SYMMETRIC where its evidence is one-directional. WI-836's program descends to
    // actual `Int64` against declared `Function[A = ?X, B = Int64]` and must load; this
    // verdict is the OTHER pairing, actual callable against a callable-free declared, and
    // `takes_list([lambda x -> 7])` against `takes_list(l: List[T = Int64])` is decided at
    // the `T` binding no matter what the lambda's binder turns out to be.
    // THE ONE SITE, and it serves BOTH pairs — this function is called with the WHOLE
    // argument against the WHOLE declared type at `validate_arg_against_param`'s
    // non-ground branch (a lambda in an `Int64` field: `plain(lambda x -> x)` against
    // `entity plain(v: Int64)`) and again on each descent (a lambda inside a
    // `List[T = Int64]`). The gate used to ask the verdict a second time for the first of
    // those; measured dead and removed.
    if callable_against_callable_free(kb, actual, declared) {
        return true;
    }
    if type_head_is_callable(kb, actual) || type_head_is_callable(kb, declared) {
        return false;
    }
    if position == HeadPosition::Argument && is_reflect_term_type(kb, declared) {
        return false;
    }
    let (Some((a_base, a_bindings)), Some((d_base, d_bindings))) = (
        nominal_head_parts(kb, actual),
        nominal_head_parts(kb, declared),
    ) else {
        return false;
    };
    if !nominal_heads_compatible(kb, subst, a_base, d_base, position) {
        // The WI-408 some-coercion is a head disagreement BY CONSTRUCTION — a bare `T`
        // against a declared `Option[T]` — so at the ARGUMENT position this verdict is not
        // this predicate's to reach. It withholds the HEAD verdict only, not the whole
        // check: two `Option`s agree at their head and reach the descent below, where a
        // wrong element sort is refused exactly as it is under any other container. (The
        // ground path draws the same line — it re-checks against the ELEMENT, so
        // `Option[Message[…]]` against `Option[Text[Trust = ?t]]` fails there too.)
        //
        // AT THE ARGUMENT POSITION ONLY, and the guard is the whole point of
        // [`HeadPosition`] rather than a second bool. The coercion is inserted by
        // `check_apply_iter` around the ARGUMENT OCCURRENCE — there is no such rewrite for
        // a nested slot or a callback component — so honouring it deeper withholds a
        // verdict nobody else reaches. MEASURED (found by `/code-review`): with this
        // withheld at every depth, `take(xs: List[T = Option[T = Text[Trust = ?t]]])` given
        // a `List[T = Message[…]]` loaded CLEAN and laundered `?t` to `Public` at the sink,
        // while its ground twin was refused — the exact shape this ticket exists to close,
        // one level down.
        return position == HeadPosition::Nested || !is_option_type(kb, declared);
    }
    // DESCEND ONLY THROUGH ONE SORT'S OWN PARAMETERS. `nest3` is why there is a descent
    // at all: `List[T = Message[…]]` against `List[T = Text[Trust = ?t]]` agrees at
    // `List` and disagrees one level down, and a head-only test would have called that
    // program clean. It stops at a CROSS-SORT accept (provider admissibility, an alias
    // shape) because such an accept translates the parameter space, and this predicate
    // does not own that translation — [`parameterized_compatible_view`] does, and it gets
    // the pair once σ has determined it.
    if !same_sort_canonical(kb, a_base, d_base) {
        return false;
    }
    // `Label`, not [`BindingKeyMatch::for_bases`]: that predicate asks
    // `same_sort_canonical` and the guard above has already answered it, so calling it
    // here would read as if a cross-sort key spelling were handled and could only ever
    // return this same value.
    for (param, dv) in &d_bindings {
        let Some(av) = binding_for_param(kb, &a_bindings, *param, BindingKeyMatch::Label).cloned()
        else {
            continue;
        };
        // WI-20260904-50B2K — READING THE DECLARED VARIANCE HERE WAS BUILT, MEASURED AND
        // NOT SHIPPED, recorded so the next reader does not re-derive it. Pairing
        // `actual`'s binding with `declared`'s at the same label is a COVARIANT reading
        // and the only one this loop has; [`HeadPosition::Nested`]'s doc states the
        // exposure. [`declared_variance`] has existed since WI-293, so the gate is three
        // lines — and the three lines are the wrong trade:
        //
        //   COVARIANT     is what this loop already does.
        //   INVARIANT     is the DEFAULT (every sort with no variance fact), and asking
        //                 the swapped direction there DECIDES where the design says
        //                 withhold — the predicates under this descent are
        //                 one-directional by construction, this ticket's own fourth edit
        //                 having made them so. Driven: WI-836's program over a user sort
        //                 `Holder[T = Function[A = X, B = Int64]]` given `holder(v: 1)`
        //                 went from loading to "expected Holder[T = Function[A = ?X,
        //                 B = Int64]], got Holder[T = Int64]", while the identical program
        //                 over `List` (covariant) loads — WI-836's own row. So invariant
        //                 must ask the un-swapped direction, i.e. behave as covariant.
        //   CONTRAVARIANT is then the ONLY arm that could change an answer, and
        //                 `Contravariant(sort: Function, param: A)` is the only such fact
        //                 in the stdlib — so it needs a `Function` on BOTH sides, agreeing
        //                 at the head, reaching the non-ground branch. Probed over the
        //                 whole binary: ZERO reaches, against 145,858 Invariant and 50,480
        //                 Covariant as the positive control; two hand-built programs did
        //                 not reach it either.
        //   BIVARIANT     needs both facts on one parameter. Nothing asserts both.
        //
        // A four-arm match whose two live arms are the current behaviour and whose other
        // two cannot be driven READS as "variance is handled here" while nothing exercises
        // it — worse than this comment. Ship it when a program reaches it, which is
        // WI-20260905-175SD: find the witness first, and if none exists say so
        // structurally (the likely reason being that a `Function` pair is decided earlier,
        // by `arrow_compatible`'s hardcoded variance or by the head verdict, and never
        // reaches this NOMINAL descent).
        if nominal_head_mismatch(kb, subst, &av, dv, HeadPosition::Nested) {
            return true;
        }
    }
    false
}

/// The nominal spine of a type — `(head sort, its bindings)` for a bare sort `S` (no
/// bindings) or an application `S[…]`; `None` for every other form. The reading
/// [`nominal_head_mismatch`] is confined to, split out so the "which forms are nominal"
/// question is answered in ONE place rather than at each of its two uses.
///
/// A HEAD THAT IS ITSELF A PARAMETER IS NOT A HEAD, and it is spelled as a `Symbol` like
/// any other, which is what makes it worth stating. `sort Spec[F[T]]`'s marked carrier
/// `F` reaches here as `Parameterized { base: F }` — a higher-kinded slot the unifier
/// FILLS (`F[T = A] ≟ Option[T = X]` ⟹ `F := Option`, see [`parameterized_base_term`]),
/// so reading `F` as a constructor and comparing it to `Option` calls a fillable variable
/// a mismatch. MEASURED: without this, `wi453_hk_concrete_fill_test`'s two arg-carrier
/// rows are refused. `walk_view` does not close the gap — it resolves the head var /
/// alias chain and STOPS at a `Term::Fn`, so an application's FUNCTOR is never resolved
/// (which is exactly why a bare `T` reaches here already resolved to its var, and a
/// higher-kinded `F[…]` does not).
pub(super) fn nominal_head_parts(kb: &KnowledgeBase, ty: &Value) -> Option<(Symbol, Vec<(Symbol, Value)>)> {
    let (base, bindings) = match extract_type(kb, ty) {
        TypeExtractor::SortRef(s) => (s, Vec::new()),
        TypeExtractor::Parameterized { base, bindings } => (base, bindings),
        _ => return None,
    };
    if is_sort_param_symbol(kb, base)
        || matches!(
            resolve_sort_alias(kb, base).map(|t| kb.get_term(t)),
            Some(Term::Var(_))
        )
    {
        return None;
    }
    Some((base, bindings))
}

/// Are two nominal HEADS compatible — nominal identity, entity subtyping, `refines`,
/// provider admissibility, alias shape?
///
/// Asked by handing the two bare sort references to [`types_compatible`], which is the
/// same thing [`parameterized_compatible_view`] does with its two bases and for the same
/// reason: the head question already has an owner, and a second spelling of it here
/// would be a second opinion about when two sort identities are one — the drift WI-872
/// found five call sites of.
///
/// ON THE `Value` CARRIER, and it took a fix to make that available. `Value::SymbolRef(S)`
/// views as `ViewHead::Ref(S)` — exactly what [`type_head`] reads as a bare sort — but
/// [`types_compatible_view_structural`] had NO `sort_ref`↔`sort_ref` arm, so two of them
/// fell to its `_ => false` and reported every head as a mismatch, identical ones
/// included. WI-RKMD4 wired that arm (see [`bare_sort_compatible`]) rather than routing
/// around it through `kb.alloc(Term::Ref(…))`: interning a term to ask a question is the
/// wrong shape for a TRANSIENT query — hash-consing is for persistent, heavily-shared
/// structure — and routing around a silent wrong answer leaves it there for the next
/// producer. So this call is now that arm's DRIVER: every head comparison the corpus makes
/// goes through it.
///
/// Every probe substitution is DISCARDED, in both directions: this predicate is consulted
/// at a gate that otherwise returns `Ok` unchanged, so it must add refusals and nothing
/// else — no binding it makes may survive into the caller's σ.
pub(super) fn nominal_heads_compatible(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    actual: Symbol,
    declared: Symbol,
    position: HeadPosition,
) -> bool {
    if same_sort_canonical(kb, actual, declared) {
        return true;
    }
    let a_ref = Value::SymbolRef(actual);
    let d_ref = Value::SymbolRef(declared);
    let mut probe = subst.clone();
    if types_compatible(kb, &mut probe, &a_ref, &d_ref) {
        return true;
    }
    if position == HeadPosition::Nested {
        let mut probe = subst.clone();
        if types_compatible(kb, &mut probe, &d_ref, &a_ref) {
            return true;
        }
    }
    false
}

/// WI-469: validate a callback argument's CONCRETE arrow param/result element
/// types against the declared arrow param, for the case the
/// [`validate_arg_against_param`] groundness gate skips: a denoted-bearing arrow
/// whose EFFECTS row is non-ground (an `EffP` type-param + a binder-relative
/// `-Modify[x]`) but whose PARAM and RESULT types are concrete. Returns
/// `Some(error)` when a concrete component is decisively incompatible; `None`
/// when neither side is an arrow, or a relevant component is non-ground (left for
/// dispatch / unification — a genuinely polymorphic callback must NOT be rejected
/// here).
///
/// Variance follows function subtyping (the same relation [`function_types_compatible`]
/// uses, but component-wise so the non-ground effects row is left untouched):
///   * `A` is CONTRAVARIANT — the callback must accept the value the declared
///     function is applied to (`declared.A <: actual.A`);
///   * the result is COVARIANT — the callback's result must satisfy the declared
///     result (`actual.result <: declared.result`).
/// Each component check fires only when BOTH sides of it are ground, so a
/// polymorphic actual / declared component is conservatively skipped — groundness
/// asked of the component AFTER σ resolves it, so "polymorphic" means genuinely
/// un-pinned and not merely written with a variable (WI-1084/WI-1085).
///
/// ONE RELATION FOR EVERY SPELLING: every arrow is a `Function` (kernel-language §4.4), so
/// an `arrow` and a `Function[A, B, E]` are read alike, and two `A`s that are both tuples are
/// two parameter lists — related under [`TupleAlign::PARAM_LIST`], the same components with
/// the same labels in the same order or one of them positional (a function value keeps the
/// mapping it was minted at, WI-1088). HOW MANY COMPONENTS, and which labels, is decided
/// whatever the component types are, since instantiation changes neither (§4.4); a component
/// whose type is still polymorphic is deferred.
pub(super) fn validate_arrow_param_result(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    actual: &Value,
    declared: &Value,
    span: Option<Span>,
    context: &TypeErrorContext,
) -> Option<TypeError> {
    let (Some((Some(d_param), d_result, _)), Some((Some(a_param), a_result, _))) =
        (arrow_parts(kb, declared), arrow_parts(kb, actual))
    else {
        // Not both callables (or a param-less form) — nothing this helper can decide.
        return None;
    };
    // WI-1085: RENDERED AS σ RESOLVES IT — the type each side HAS at this call site, which is
    // what the reader needs. The measured message for two callback arguments sharing one
    // variable was `expected ?X -> Int64, got String -> Int64`: the reader was shown the
    // variable and not the `Int64` the FIRST argument had pinned it to. (`walk_type_deep_value`
    // is pure σ, so this names a binding and never δ-grounds one into existence.)
    let mismatch = |kb: &mut KnowledgeBase, subst: &mut Substitution| TypeError::TypeMismatch {
        site: TypeError::here(),
        span,
        context: context.clone(),
        expected: walk_type_deep_value(kb, subst, declared),
        // A CALLBACK's arrow component against the slot's: the pair is two arrow types,
        // and neither side is an expression this call has an occurrence for.
        quoted: None,
        actual: walk_type_deep_value(kb, subst, actual),
    };
    // σ-RESOLVED (WI-1084's step, taken for the parameter by WI-1085): the groundness gate is
    // what defers a genuinely polymorphic component, and read AS WRITTEN a variable the
    // argument-unify loop had already pinned still read as non-ground and was skipped.
    let d_param_r = walk_type_deep_value(kb, subst, &d_param);
    let a_param_r = walk_type_deep_value(kb, subst, &a_param);
    let pairs: Vec<(Value, Value)> = if both_named_tuples(kb, &d_param_r, &a_param_r) {
        let d_fields = named_tuple_fields(kb, &d_param_r);
        let a_fields = named_tuple_fields(kb, &a_param_r);
        // THE SHAPE IS DECIDED HERE, ground or not.
        let Some(slots) = align_named_tuple_slots(kb, &d_fields, &a_fields, TupleAlign::PARAM_LIST)
        else {
            return Some(mismatch(kb, subst));
        };
        aligned_pairs(&slots, &d_fields, &a_fields)
            .map(|(d, a)| (d.clone(), a.clone()))
            .collect()
    } else {
        // ONE TUPLE AGAINST A SORT is decided too: no instantiation of the tuple's components
        // makes it a sort, so `two[A](x: A, y: A)` at `(v: Int64) -> Int64` is refused however
        // polymorphic `two`'s parameters are. A variable, or an alias that may stand for a tuple,
        // decides nothing.
        let is_tuple = |kb: &KnowledgeBase, t: &Value| matches!(type_head(kb, t), TypeHead::NamedTuple);
        let is_sort = |kb: &KnowledgeBase, t: &Value| match type_head(kb, t) {
            TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => resolve_alias_shape(kb, s).is_none(),
            _ => false,
        };
        if (is_tuple(kb, &d_param_r) && is_sort(kb, &a_param_r))
            || (is_tuple(kb, &a_param_r) && is_sort(kb, &d_param_r))
        {
            return Some(mismatch(kb, subst));
        }
        vec![(d_param_r, a_param_r)]
    };
    for (d, a) in &pairs {
        if resolved_type_is_ground(kb, d) && resolved_type_is_ground(kb, a) && !types_compatible(kb, subst, d, a) {
            return Some(mismatch(kb, subst));
        }
        // WI-RKMD4 — THE SAME HOLE, ONE COORDINATE OVER. The groundness gate above is WI-385's,
        // and it skips a component still carrying a variable — right about the variable's
        // SLOT, wrong about the constructor it hangs off. MEASURED, both directions: `run(f:
        // (m: Message[Trust = Untrusted]) -> Int64)` given a `cb(t: Text[Trust = ?t])`, and
        // the mirror, both loaded clean while the all-ground pair beside them was refused.
        // OPERANDS SWAPPED, because the position is CONTRAVARIANT: the obligation is
        // `d <: a`, so `d` is the subtype-candidate and goes in the `actual` slot.
        if nominal_head_mismatch(kb, subst, d, a, HeadPosition::Nested) {
            return Some(mismatch(kb, subst));
        }
    }
    // WI-1084 — RESOLVE THE RESULT THROUGH σ BEFORE ASKING WHETHER IT IS GROUND, for the
    // reason the parameter check above shares. A component σ leaves non-ground is deferred.
    let d_result_r = walk_type_deep_value(kb, subst, &d_result);
    let a_result_r = walk_type_deep_value(kb, subst, &a_result);
    // Covariant result: `actual.result <: declared.result`.
    if resolved_type_is_ground(kb, &d_result_r)
        && resolved_type_is_ground(kb, &a_result_r)
        && !types_compatible(kb, subst, &a_result_r, &d_result_r)
    {
        return Some(mismatch(kb, subst));
    }
    None
}

/// WI-408: the synthesized `some(value)` constructor occurrence around a
/// coerced argument / field node. `declared` (the resolved `Option[T]`) is
/// stamped as the wrapper's inferred type here — the `Stamp` frame only
/// stamps the enclosing node's own result, never an inserted child.
pub(super) fn synthesize_some_wrap(
    kb: &mut KnowledgeBase,
    child: &Rc<NodeOccurrence>,
    declared: &Value,
) -> Rc<NodeOccurrence> {
    let some_sym = kb.resolve_symbol("anthill.prelude.Option.some");
    let value_sym = some_payload_label(kb);
    let pass = crate::kb::simp_rewrite::simp_pass(kb);
    // Named form `some(value: child)` — the canonical `some` shape (the
    // loader canonicalizes source-written positional `some(x)` to it too).
    let node = NodeOccurrence::synthesized_expr(
        Expr::Constructor {
            name: some_sym,
            pos_args: Vec::new(),
            named_args: vec![(value_sym, Rc::clone(child))],
            from_projection: false,
            recv_type: None,
            type_args: Vec::new(),
        },
        Rc::clone(child),
        pass,
        child.owner,
    );
    node.set_inferred_type(declared.clone());
    node
}

/// `some(child)` as a clause writes it, for a payload the clause's typing found: the dispatch walk
/// reads it as the application it is.
pub(super) fn some_as_written(
    kb: &mut KnowledgeBase,
    child: &Rc<NodeOccurrence>,
) -> Rc<NodeOccurrence> {
    let functor = kb.resolve_symbol("anthill.prelude.Option.some");
    let written = Expr::Apply {
        recv_type: None,
        functor,
        pos_args: Vec::new(),
        named_args: vec![(some_payload_label(kb), Rc::clone(child))],
        type_args: Vec::new(),
    };
    let pass = crate::kb::simp_rewrite::simp_pass(kb);
    NodeOccurrence::synthesized_expr(written, Rc::clone(child), pass, child.owner)
}

/// The field `some(…)` holds its payload at — the label [`synthesize_some_wrap`] writes, and the
/// segment a path through a wrapped argument's parameter reads it at ([`wrapped_arg_params`]).
pub(super) fn some_payload_label(kb: &mut KnowledgeBase) -> Symbol {
    kb.intern("value")
}

/// A synthesized named-tuple LITERAL occurrence, type already stamped.
///
/// ONE owner for a shape with a load-bearing and non-obvious representation: the
/// surface form of `(a: 1, b: 2)` is an `Expr::Constructor` over
/// `anthill.reflect.TupleLiteral` whose elements ALL ride in `named_args`
/// (parse/convert.rs relabels positional ones `_1`, `_2`, …). It is NOT
/// `Expr::TupleLit`, a rule term's literal node, which eval delivers as the value it
/// already is rather than constructing it, and
/// NOT an `Expr::Apply`, which eval would dispatch as an operation call
/// (`UnknownOperation`). Eval routes the constructor through `start_constructor`
/// to a `Value::Tuple`, and `classify_ctor_arg` hoists an `_N`-at-index-N run
/// back into `Value::Tuple.pos` — so ONE construction serves both the positional
/// and the named spelling, provided the labels are the type's own.
///
/// Callers: WI-727's variadic capture record and WI-801's spread-call
/// normalization. Both previously restated the routing invariant above in their
/// own words, which is two owners for one fact about eval.
pub(super) fn synthesize_named_tuple_literal(
    kb: &mut KnowledgeBase,
    from: &Rc<NodeOccurrence>,
    named_args: Vec<(Symbol, Rc<NodeOccurrence>)>,
    ty: Value,
) -> Rc<NodeOccurrence> {
    let pass = crate::kb::simp_rewrite::simp_pass(kb);
    let functor = kb.resolve_symbol(dt::qualified(dt::TUPLE_LITERAL));
    let occ = NodeOccurrence::synthesized_expr(
        Expr::Constructor {
            name: functor,
            pos_args: Vec::new(),
            named_args,
            from_projection: false,
            recv_type: None,
            type_args: Vec::new(),
        },
        Rc::clone(from),
        pass,
        from.owner,
    );
    occ.set_inferred_type(ty);
    occ
}

/// WI-408: rebuild `occ` with `some(...)` wrappers around the flagged
/// children. `wraps` carries `(child-index, declared-Option-type)` pairs —
/// indices in reassembly order (positional args, then named args); every
/// other slot takes the child's TYPED result node (itself possibly
/// rewritten). The rebuilt node starts with fresh annotation cells, so the
/// caller must rebuild BEFORE writing `classification` /
/// the typer's stamps onto the apply/constructor occurrence.
pub(super) fn wrap_some_children(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    wraps: &[(usize, Value)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> Rc<NodeOccurrence> {
    let children = some_wrapped_children(kb, wraps, pos_results, named_results);
    crate::kb::simp_rewrite::reassemble(occ, &children)
}

/// The typed argument OCCURRENCES of one application, in reassembly order
/// (positional then named), with the WI-408 some-coercions materialized.
///
/// Shared by the two rewrites that need it — [`wrap_some_children`], which then
/// reassembles the call in place, and [`gather_args_into_tuple`], which
/// folds them into one tuple. The `wraps` indices are into THIS order, so the
/// wrapping must happen here rather than at either caller: a coerced argument has
/// to become `some(v)` BEFORE it becomes a tuple component, or the wrapper lands
/// on the wrong node.
///
/// `check_apply_iter` bailed on any ill-typed child up front
/// (`collect_arg_errors`), which is what makes the `Ok`-child expectation hold.
fn some_wrapped_children(
    kb: &mut KnowledgeBase,
    wraps: &[(usize, Value)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> Vec<Rc<NodeOccurrence>> {
    let mut children: Vec<Rc<NodeOccurrence>> = pos_results
        .iter()
        .chain(named_results.iter())
        .map(|r| Rc::clone(&r.as_ref().expect("some_wrapped_children: Ok child").node))
        .collect();
    for (idx, declared) in wraps {
        children[*idx] = synthesize_some_wrap(kb, &children[*idx], declared);
    }
    children
}

/// The TUPLED FORM of an application of a function value (kernel-language §4.4): `f(v₁, …,
/// vₙ)` over `A = (l₁: T₁, …, lₙ: Tₙ)` becomes `f((l₁: v₁, …, lₙ: vₙ))`, each argument at the
/// component it met — by position or by label, `fields` being `A`'s components in `A`'s order.
/// The ONE place the conversion is made, and the only place it CAN be made: it needs `A`'s
/// labels, which are erased by the time eval runs. Every callable then takes the same one value:
/// an operation of several parameters spreads it (`spread_eta_args`), a lambda hands it to its
/// pattern (`match_tuple_pattern`), a callable of one parameter takes it whole.
///
/// THE TUPLE IS POSITIONAL, whatever `A` names, and that is the whole run-time convention: an
/// application hands its callable `A`'s components in `A`'s order, and the callable names them
/// by what was decided where it became a value — an operation of several parameters takes them
/// by the component each parameter met at its slot, a lambda by slot, a callable of one
/// parameter relabels the tuple to the labels its own type reads it by
/// (`Value::OpRef::spread_labels`, `Closure::relabel`). Positions agree across every function
/// type a value meets (§4.4: the same labels in the same order, or one of the two positional),
/// so no label is read at run time where two types could disagree on one. The `_N` labels are
/// hoisted into `Value::Tuple.pos` by `classify_ctor_arg` (eval/eval.rs).
///
/// `keep_labels` hands `fields`' own labels over instead, for an `A` the call's arguments decided
/// (a variable until this call): the callee then takes the tuple whole, and recorded no labels to
/// relabel a positional one by.
///
/// `None` for a non-`Apply` occurrence, or a component no argument meets — both refused by the
/// caller first, which reports this `None` loudly.
#[allow(clippy::too_many_arguments)]
pub(super) fn gather_args_into_tuple(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    fields: &[(Symbol, Value)],
    keep_labels: bool,
    wraps: &[(usize, Value)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    named_results: &[Result<TypeResult, TypeError>],
) -> Option<Rc<NodeOccurrence>> {
    // WI-20260829-W6JH0: carried for the reason `reorder_named_args_in_apply` records.
    let Some(Expr::Apply {
        functor,
        type_args,
        recv_type,
        ..
    }) = occ.as_expr()
    else {
        return None;
    };
    let (functor, type_args) = (*functor, type_args.clone());
    let bound = bound_args(kb, fields, pos_results.len(), named_args)?;
    let children = some_wrapped_children(kb, wraps, pos_results, named_results);
    let components: Vec<(Symbol, Rc<NodeOccurrence>)> = bound
        .iter()
        .enumerate()
        .map(|(i, b)| {
            let at = match b {
                BoundArg::Pos(j) => *j,
                BoundArg::Named(k) => pos_results.len() + k,
            };
            let label = if keep_labels { fields[i].0 } else { kb.intern(&positional_label(i)) };
            (label, Rc::clone(&children[at]))
        })
        .collect();
    // Typed at `A`'s components, in the labels handed over — the tuple it is.
    let positional: Vec<(Symbol, Value)> = components
        .iter()
        .zip(fields)
        .map(|((label, _), (_, ty))| (*label, ty.clone()))
        .collect();
    let a_positional = named_tuple_value(kb, &positional, occ.span, occ.owner);
    if let Some(tupled) = tupled_form_spread_into(kb, occ, &components) {
        // Typed at this typing's `A`, as the tuple built below would be. A typing stamps every
        // node it hands back, the ones it reuses as they are included (`TypeBuildFrame::Stamp`),
        // and the call above it is stamped next; the tuple is reused without being visited, so it
        // is stamped here, or it would hold an earlier typing's type under this one's call.
        if let Some(Expr::Apply { pos_args, .. }) = tupled.as_expr() {
            pos_args[0].set_inferred_type(a_positional);
        }
        return Some(tupled);
    }
    let tuple_node = synthesize_named_tuple_literal(kb, occ, components, a_positional);
    let pass = crate::kb::simp_rewrite::simp_pass(kb);
    Some(NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: recv_type.clone(),
            functor,
            pos_args: vec![tuple_node],
            named_args: Vec::new(),
            type_args,
        },
        Rc::clone(occ),
        pass,
        occ.owner,
    ))
}

/// The tupled form `occ` was spread from, where it is the one [`gather_args_into_tuple`] is about
/// to build: a call of a function value TYPED AGAIN — a sealed body under the typer oracle, every
/// body of a load nothing seals — comes in tupled, `f((_1: x, _2: y))`, is spread to `f(x, y)`
/// ([`spread_one_tuple_argument`], which spreads every one tuple of a function value at a tuple
/// `A`) and gathered here once more. Where the callee, the labels and the component nodes are
/// the ones the tupled call holds, that call IS the result, and is handed back as it is rather
/// than copied: a copy is a new tree wrapping the old one's provenance, so a body grew at every
/// typing and the oracle read each sealed body that applies a function value as REWRITTEN.
/// WI-20261205-ZJNDG; MEASURED before: `Delay.delayForce` (`t()`), `List.foldLeft` and
/// `List.foldRight` (`f(…)`) came back from a second typing as new trees, 445 → 991, 1 295 →
/// 2 615 and 1 795 → 4 615 lines of `Debug`, the same once provenance and the fresh skolems of
/// the typing were set aside. `None` wherever it differs, and gather builds as before.
fn tupled_form_spread_into(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    components: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<Rc<NodeOccurrence>> {
    let spread = kb.register_pass("anthill.typer.one_tuple_argument_list");
    if occ.synthesized_by() != Some(spread) {
        return None;
    }
    let tupled = occ.synthesized_from()?;
    let unadorned = |e: &Expr| match e {
        Expr::Apply {
            functor,
            named_args,
            type_args,
            recv_type,
            ..
        } if named_args.is_empty() && type_args.is_empty() && recv_type.is_none() => Some(*functor),
        _ => None,
    };
    let (Some(Expr::Apply { pos_args, .. }), Some(functor)) =
        (tupled.as_expr(), tupled.as_expr().and_then(unadorned))
    else {
        return None;
    };
    if occ.as_expr().and_then(unadorned) != Some(functor) || pos_args.len() != 1 {
        return None;
    }
    let Some(Expr::Constructor {
        name,
        pos_args: none,
        named_args: held,
        ..
    }) = pos_args[0].as_expr()
    else {
        return None;
    };
    let same = Some(*name) == kb.tuple_literal_sym
        && none.is_empty()
        && held.len() == components.len()
        && held
            .iter()
            .zip(components)
            .all(|((l0, c0), (l, c))| l0 == l && Rc::ptr_eq(c0, c));
    same.then(|| Rc::clone(tupled))
}

/// ONE TUPLE IS ALWAYS THE ARGUMENT LIST (kernel-language §4.4): `f(t)`, for any one argument
/// `t` whose type is a tuple, is the application of `f` to `t`'s components, named where the tuple
/// names them — for a call of an operation by its name and for a call through a function value
/// alike. So over `r(t: (Int64, Int64), n: Int64 = 100)`, `r((1, 2))` gives `t = 1` and `n = 2`
/// and is refused at `t`, and `add2((a: 1, b: 2))` gives `a = 1`, `b = 2`.
///
/// Returns the call rewritten so the components ARE its arguments, for the `Apply` frame to type
/// again (a component read that cannot be built is the call's error, not a reason to leave the
/// call as written): a tuple written at the call is spliced (`add2((a: 1, b: 2))` is `add2(a: 1, b: 2)`),
/// any other is bound to a local first and read by component (`let t$… = p in r(t$…._1,
/// t$…._2)`), so it is evaluated once. `None` where the call takes the tuple as it is:
///
/// * an operation of ONE parameter, to which the tuple is data (`get_a(p)`, `age_of(person)`),
///   and one with a `...rest` capture, whose arguments the capture rewrite reads;
/// * a function value whose `A` is no tuple: the one argument is `A`;
/// * a callee that is neither (a constructor, a relation), a dot call's receiver (`p.f()`), a
///   rule body's own term, whose arguments are terms (what a rule body EVALUATES — a call of
///   its own term, a compound expression — is written as an operation body is, and is spread),
///   and a call this rewrite built — its components are what the tuple held, and one of them
///   that is a tuple is that component.
///
/// For a function value at a tuple `A` EVERY one tuple is spread, the one already in `A`'s
/// labels and order too: the application then hands its callable the components it gathers
/// into `A`'s positional tuple ([`gather_args_into_tuple`]), read by the tuple's own static
/// labels here. A value of tuple type may hold its components in another order than its type
/// writes them, or more of them (the tuple match admits both), and nothing at run time may
/// guess which.
pub(super) fn spread_one_tuple_argument(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    pos_results: &[Result<TypeResult, TypeError>],
) -> Result<Option<Rc<NodeOccurrence>>, TypeError> {
    if !env.written_as_an_operation_body() {
        return Ok(None);
    }
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        type_args,
        recv_type,
    }) = occ.as_expr()
    else {
        return Ok(None);
    };
    if pos_args.len() != 1 || !named_args.is_empty() {
        return Ok(None);
    }
    if matches!(occ.synthesized_from().and_then(|f| f.as_expr()), Some(Expr::DotApply { .. })) {
        return Ok(None);
    }
    let pass = kb.register_pass("anthill.typer.one_tuple_argument_list");
    if occ.synthesized_by() == Some(pass) {
        return Ok(None);
    }
    let Some(Ok(arg)) = pos_results.first() else {
        return Ok(None);
    };
    let TypeExtractor::NamedTuple(fields) = extract_type(kb, &arg.ty) else {
        return Ok(None);
    };
    let spreads = match env.lookup_var(*functor) {
        Some(fn_ty) => {
            let fn_ty = instantiate_poly_type(kb, &fn_ty).map_or(fn_ty, |inst| inst.ty);
            let callee = extract_callable_type(kb, &fn_ty);
            matches!(
                application_target(kb, &Substitution::new(), &callee),
                ApplicationTarget::Tuple(_)
            )
        }
        None => {
            lookup_operation_info_full(kb, *functor).is_some_and(|op| op.params.len() != 1)
                && kb.op_capture_param(*functor).is_none()
        }
    };
    if !spreads {
        return Ok(None);
    }
    let tuple = &arg.node;
    // A positional component is a positional argument, a named one the argument of its label.
    let label_of = |kb: &KnowledgeBase, l: Symbol| -> Option<Symbol> {
        let short = short_name_of(kb.local_name_of(l));
        crate::intern::positional_label_index(short).is_none().then_some(l)
    };
    let (pos, named, local) = match tuple.as_expr() {
        Some(Expr::TupleLit { positional, named }) => (positional.clone(), named.clone(), None),
        // A body's `(…)` is the `TupleLiteral` application, a positional component under its
        // `_N` label (`synthesize_named_tuple_literal`).
        Some(Expr::Constructor {
            name,
            pos_args,
            named_args,
            ..
        }) if Some(*name) == kb.tuple_literal_sym => {
            let mut pos = pos_args.clone();
            let mut named = Vec::new();
            for (label, component) in named_args {
                match label_of(kb, *label) {
                    Some(label) => named.push((label, Rc::clone(component))),
                    None => pos.push(Rc::clone(component)),
                }
            }
            (pos, named, None)
        }
        _ => {
            // A name no source can write (`$` is no identifier character) and no other local
            // has: eval reads a local by its name.
            let local = kb.intern_unique(&format!("t${}", kb.symbols.symbol_count()));
            let read = NodeOccurrence::synthesized_expr(Expr::Ref(local), Rc::clone(tuple), pass, tuple.owner);
            let mut pos = Vec::new();
            let mut named = Vec::new();
            for (label, _) in &fields {
                let short = short_name_of(kb.local_name_of(*label)).to_owned();
                let component = synthesize_field_access(kb, &read, &short, occ).map_err(|e| {
                    e.unwrap_or_else(|| panic!("the prelude defines `{}`", dt::qualified(dt::FIELD_ACCESS)))
                })?;
                match label_of(kb, *label) {
                    Some(_) => named.push((kb.intern(&short), component)),
                    None => pos.push(component),
                }
            }
            (pos, named, Some(local))
        }
    };
    let call = NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: recv_type.clone(),
            functor: *functor,
            pos_args: pos,
            named_args: named,
            type_args: type_args.clone(),
        },
        Rc::clone(occ),
        pass,
        occ.owner,
    );
    Ok(Some(match local {
        None => call,
        Some(local) => {
            let pattern = NodeOccurrence::new_pattern(Pattern::Var { name: local }, tuple.span, tuple.owner);
            NodeOccurrence::synthesized_expr(
                Expr::Let {
                    pattern,
                    value: Rc::clone(tuple),
                    body: call,
                },
                Rc::clone(occ),
                pass,
                occ.owner,
            )
        }
    }))
}

/// AN OPERATION OF ONE PARAMETER HAS ITS PARAMETER'S TYPE FOR ITS TUPLE (kernel-language §4.4),
/// so a call handing it several arguments is the application match of them against that tuple:
/// over `get_a(t: (a: Int64, b: Int64))`, `get_a(1, 2)` and `get_a(b: 2, a: 1)` are
/// `get_a((a: 1, b: 2))`. Returns the call with the arguments gathered into one tuple written at
/// it — positional ones at the components in order, named ones at their labels — for the `Apply`
/// frame to type again, so each component is typed and the tuple checked against the parameter
/// as any argument is. `None` where the call is not such a call:
///
/// * one argument, or none — the parameter's value, or a call its default or the arity check
///   answers;
/// * a call that names the parameter (`get_a(t: …)`): an operation of one parameter called by
///   its name may still name it;
/// * a parameter whose declared type is no tuple (`inc(x: Int64)` given two arguments is the
///   count error it was), a `...rest` capture, a function value (Path 2 matches its own
///   arguments), a dot call, a rule body's own term.
pub(super) fn gather_one_parameter_arguments(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
) -> Option<Rc<NodeOccurrence>> {
    if !env.written_as_an_operation_body() {
        return None;
    }
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        type_args,
        recv_type,
    }) = occ.as_expr()
    else {
        return None;
    };
    if pos_args.len() + named_args.len() < 2 && named_args.is_empty() {
        return None;
    }
    if env.lookup_var(*functor).is_some()
        || matches!(occ.synthesized_from().and_then(|f| f.as_expr()), Some(Expr::DotApply { .. }))
        || kb.op_capture_param(*functor).is_some()
    {
        return None;
    }
    let op = lookup_operation_info_full(kb, *functor)?;
    let [(param, param_ty)] = op.params.as_slice() else {
        return None;
    };
    if named_args.iter().any(|(l, _)| same_label(kb, *l, *param)) {
        return None;
    }
    let TypeExtractor::NamedTuple(fields) = extract_type(kb, param_ty) else {
        return None;
    };
    let pos_slots = positional_param_indices(kb, &fields, pos_args.len(), named_args);
    let positional_tuple = fields
        .iter()
        .enumerate()
        .all(|(i, (l, _))| is_positional_label_at(short_name_of(kb.local_name_of(*l)), i));
    let tuple = if positional_tuple && named_args.is_empty() {
        Expr::TupleLit {
            positional: pos_args.clone(),
            named: Vec::new(),
        }
    } else {
        // A positional argument meets the component its rank gives it; one that meets none is
        // kept at a component of its own, and the tuple check refuses it as a call refuses an
        // argument with no parameter.
        let mut named: Vec<(Symbol, Rc<NodeOccurrence>)> = Vec::with_capacity(pos_args.len() + named_args.len());
        for (i, a) in pos_args.iter().enumerate() {
            let label = match pos_slots[i] {
                Some(c) => fields[c].0,
                None => kb.intern(&positional_label(fields.len() + i)),
            };
            named.push((label, Rc::clone(a)));
        }
        named.extend(named_args.iter().cloned());
        Expr::TupleLit {
            positional: Vec::new(),
            named,
        }
    };
    let pass = crate::kb::simp_rewrite::simp_pass(kb);
    let tuple = NodeOccurrence::synthesized_expr(tuple, Rc::clone(occ), pass, occ.owner);
    Some(NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: recv_type.clone(),
            functor: *functor,
            pos_args: vec![tuple],
            named_args: Vec::new(),
            type_args: type_args.clone(),
        },
        Rc::clone(occ),
        pass,
        occ.owner,
    ))
}

/// WI-426 / WI-783 / WI-1100 — WHICH declared slot each argument of a call fills.
/// The one binder: a positional argument fills slot `i`, a label fills the slot it
/// names, and no slot may be filled twice. Everything a caller can ask about a call's
/// SHAPE is read off this — the label diagnostics (`label_errors`) and the arity ones
/// ([`call_arity_error`]) alike — so the two cannot answer from different pairings.
pub(super) struct ArgumentBinding {
    /// One [`TypeError`] per offending LABEL: one that names no parameter, and one that
    /// binds a parameter a positional argument (or an earlier label) already filled.
    /// Empty = every label resolved to a distinct free slot.
    pub(super) label_errors: Vec<TypeError>,
    /// The declared parameters this call filled with nothing and whose declaration gives
    /// no default, in declaration order. Carried as the NAMES rather than as a count: with
    /// labels in play a call can supply the right number of arguments and still leave a
    /// slot empty, and which one it is is the whole of what the author has to fix. A
    /// parameter left out that declares a default is not here: the call takes the default
    /// (proposal 069 §1.1, [`complete_defaulted_arguments`]).
    unfilled: Vec<Symbol>,
    /// Positional arguments past the end of the declared list — each occupies no slot
    /// at all. Counted rather than flagged so the diagnostic can state the count given.
    surplus_positional: usize,
    /// Whether the call wrote ANY named argument. Read only by
    /// [`relational_result_column`], which §5.3 restricts to the all-positional
    /// spelling — see there.
    has_named_args: bool,
}

impl ArgumentBinding {
    /// Whether the call leaves out a parameter that declares no default — the arity
    /// verdict's to refuse ([`call_arity_error`]).
    pub(super) fn leaves_a_parameter_unfilled(&self) -> bool {
        !self.unfilled.is_empty()
    }
}

/// WI-20260827-1F0QP: the PARAMETER each POSITIONAL argument of a call binds — one
/// owner, read by every site that used to write `params.get(i)`.
///
/// Entry `i` is the parameter index positional argument `i` fills, or `None` when it
/// fills none (a surplus argument, including a relational goal's RESULT column). With
/// named arguments in play that is NOT `i`: they rank among the parameters the labels
/// have not already taken ([`KnowledgeBase::rank_positional_among_unnamed`]), the same
/// rule a constructor's arguments follow (kernel §6.3).
///
/// The no-labels case returns the identity, so every call written without a label — all
/// but a handful in the tree — takes exactly the mapping it always had, and this
/// function is the only place the two cases are told apart.
///
/// EVERY reader must use this, not just the one that binds. The type checker validates
/// argument `i` against parameter `i`, the inference loop unifies against parameter `i`,
/// and the function-value path indexes its slot list by `i`: with the rank rule live and
/// those three left alone, a mixed call would be CHECKED against one parameter and BOUND
/// to another — a silent wrong-type delivery, which is worse than the load error the
/// rank rule replaced. Review-found, after exactly that shipped in a first draft.
pub(in crate::kb) fn positional_param_indices<P: Labelled, L: Labelled>(
    kb: &KnowledgeBase,
    params: &[P],
    pos_count: usize,
    named_args: &[L],
) -> SmallVec<[Option<usize>; 4]> {
    if named_args.is_empty() {
        return (0..pos_count)
            .map(|i| (i < params.len()).then_some(i))
            .collect();
    }
    let decl: SmallVec<[Symbol; 4]> = params.iter().map(Labelled::label).collect();
    let assigned = match KnowledgeBase::rank_positional_among_unnamed(
        &decl,
        |p| named_args.iter().any(|l| same_label(kb, p, l.label())),
        pos_count,
    ) {
        PositionalPlan::Assign(f) => f,
        // Over-applied: more positional arguments than parameters the labels left open.
        // Which of them is surplus is not a question with an answer, so NONE of them is
        // matched to a parameter and `call_arity_error` reports the count. The old
        // slot mapping matched the leading ones and reported the rest, which is how a
        // relational RESULT column used to be found — see [`relational_result_column`],
        // which now asks the question directly instead of inferring it from a surplus.
        PositionalPlan::OverArity { .. } => return (0..pos_count).map(|_| None).collect(),
        PositionalPlan::Skip => {
            unreachable!("rank_positional_among_unnamed returned Skip for a call's arguments")
        }
    };
    (0..pos_count)
        .map(|i| {
            assigned
                .get(i)
                .and_then(|f| params.iter().position(|p| p.label() == *f))
        })
        .collect()
}

/// WI-20260929-0RP29 — WHICH ARGUMENT a call binds to parameter `i`: the POSITIONAL one that
/// fills it ([`positional_param_indices`] — in a MIXED call not the one at index `i`, since
/// positional arguments rank among the parameters the labels left open), else the one NAMED
/// with its label (WI-426: by name, not symbol identity). `pos_params` is that function's
/// answer for this call, computed once by a caller that asks for several parameters.
///
/// ONE OWNER for "the argument bound to parameter `i`" among the readers of a TYPED call's
/// arguments by parameter — the receiver's carrier and the spec parameters it binds, a
/// carrier-param receiver and its projection subject, the enclosing licence, a dispatched
/// override's effects (through [`supplied_arg_type`] / [`bound_arg_result`] where they read the
/// argument's type). A guard's σ ([`build_call_guard_sigma`]) ranks through the same
/// [`positional_param_indices`] and [`match_named_arg_param`]. Each used to answer it with
/// `pos_results.get(i)`, the argument at the parameter's INDEX, and a mixed call then
/// dispatched on one argument while the typer read another. The WI-793 hint staging, which
/// runs BEFORE the arguments are typed, reads the same ranking ([`param_arg_index`]).
pub(in crate::kb) enum BoundArg {
    Pos(usize),
    Named(usize),
}

impl BoundArg {
    /// The argument this names, out of the call's positional and labelled lists.
    pub(in crate::kb) fn of<'a, T>(&self, pos: &'a [T], named: &'a [(Symbol, T)]) -> &'a T {
        match self {
            BoundArg::Pos(j) => &pos[*j],
            BoundArg::Named(k) => &named[*k].1,
        }
    }
}

pub(in crate::kb) fn bound_arg<P: Labelled, L: Labelled>(
    kb: &KnowledgeBase,
    params: &[P],
    pos_params: &[Option<usize>],
    i: usize,
    named_args: &[L],
) -> Option<BoundArg> {
    if let Some(j) = pos_params.iter().position(|p| *p == Some(i)) {
        return Some(BoundArg::Pos(j));
    }
    let pname = params.get(i)?.label();
    named_args
        .iter()
        .position(|n| same_label(kb, n.label(), pname))
        .map(BoundArg::Named)
}

/// The argument EVERY parameter of a call takes, in declaration order: [`bound_arg`] asked
/// of each. `None` where the call does not fill its parameter list — a parameter no
/// argument is bound to, or a labelled call with a positional argument no parameter takes.
///
/// A call written WITHOUT labels may carry positional arguments past its parameters, and
/// they are bound to none: a rule-body goal at arity + 1 is the functional-relation view,
/// its last column the result (kernel §5.3). A label makes the call not that shape — the
/// result column belongs to the all-positional spelling alone — so there a positional
/// argument left over is one the call has no place for, and nothing is aligned.
///
/// For a reader that wants the arguments in PARAMETER order and has only the call's
/// shape to go by: the rule-body readers of a call no typer reordered (the requirement
/// witness and the inferred conditions, through [`align_call_args_to_params`]), and the
/// resolver's own reduction of one (`KnowledgeBase::call_args_in_param_order`).
pub(in crate::kb) fn bound_args<P: Labelled, L: Labelled>(
    kb: &KnowledgeBase,
    params: &[P],
    pos_count: usize,
    named_args: &[L],
) -> Option<SmallVec<[BoundArg; 4]>> {
    let pos_params = positional_param_indices(kb, params, pos_count, named_args);
    if !named_args.is_empty() && pos_params.iter().any(Option::is_none) {
        return None;
    }
    (0..params.len())
        .map(|i| bound_arg(kb, params, &pos_params, i, named_args))
        .collect()
}

/// What a declared parameter and a written argument are matched by — the NAME each
/// carries, whatever rides beside it: a parameter's type, an argument's occurrence or its
/// type, or nothing at all (the resolver holds an operation's arg places as bare symbols).
/// So [`positional_param_indices`] and [`bound_arg`] answer for a call on any carrier.
pub(in crate::kb) trait Labelled {
    fn label(&self) -> Symbol;
}

impl Labelled for Symbol {
    fn label(&self) -> Symbol {
        *self
    }
}

impl<T> Labelled for (Symbol, T) {
    fn label(&self) -> Symbol {
        self.0
    }
}

/// [`bound_arg`]'s TYPED result — the synthesized argument bound to parameter `i`, when it
/// synthesized.
pub(super) fn bound_arg_result<'a>(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    pos_params: &[Option<usize>],
    i: usize,
    pos_results: &'a [Result<TypeResult, TypeError>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    named_results: &'a [Result<TypeResult, TypeError>],
) -> Option<&'a TypeResult> {
    match bound_arg(kb, params, pos_params, i, named_args)? {
        BoundArg::Pos(j) => pos_results.get(j),
        BoundArg::Named(j) => named_results.get(j),
    }
    .and_then(|r| r.as_ref().ok())
}

/// WI-426 / WI-783: named-argument COVERAGE against a callee's parameter list —
/// every label must name a DISTINCT parameter that no positional argument has
/// already filled. Yields one [`TypeError`] per offending label; empty = clean.
///
/// This is a PRECONDITION of [`reorder_named_args_in_apply`], not a courtesy
/// check: that reorder sorts an UNMATCHED label last, and eval binds what it is
/// handed positionally (`start_apply` having discarded the labels), so a typo'd
/// or duplicated label would otherwise slide into whichever slot was left over
/// and bind a parameter the caller never named.
///
/// Shared by both callee kinds so their diagnostics cannot drift apart — a named
/// operation (`op.params`) and a function VALUE, whose `A`'s components it binds
/// ([`application_target`]) — with `subject` naming the kind in the message. `#[track_caller]` so `site` still records the CALLING path rather than
/// this one shared body.
///
/// WI-1100: it also REPORTS THE COVERAGE it was already computing. Until then the
/// `covered` vector was built, read for the duplicate-label test, and dropped — and
/// the doc here said missing parameters are "deliberately NOT checked: partial
/// application is legal (WI-374)". That citation was to the wrong ticket and the wrong
/// language rule: WI-374 is the *type*-application expansion (a parametric sort left
/// partly unwritten), and the kernel spec has always said the opposite about VALUE
/// arguments — every component an application meets is met once (§4.4, "Two matches
/// relate tuples"; the application match a call's arguments meet an operation's
/// parameters by, §5.4). No under-applied call produces a
/// function value anywhere in this language; it produced an `EvalError::ArityMismatch`
/// on whichever execution first reached it, which is the deferral WI-1100 removed.
#[track_caller]
pub(super) fn bind_call_arguments(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    pos_count: usize,
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    callee: Symbol,
    subject: &str,
    span: Option<Span>,
) -> ArgumentBinding {
    let positional_filled = pos_count.min(params.len());
    // Proposal 069 §1.1: a parameter left out whose declaration gives a default is
    // filled, by the default — asked only of a call that leaves one out.
    let mut defaults: Option<Option<CallDefaults>> = None;
    let mut without_default = |position: usize| {
        !defaults
            .get_or_insert_with(|| call_defaults(kb, callee))
            .as_ref()
            .is_some_and(|d| d.has(position))
    };
    // Most calls pass no labels at all; keep the common path allocation-free
    // (the pre-WI-783 inline version was guarded by the same emptiness test).
    // `unfilled` allocates only for a call that is already wrong.
    if named_args.is_empty() {
        return ArgumentBinding {
            label_errors: Vec::new(),
            unfilled: (positional_filled..params.len())
                .filter(|&i| without_default(i))
                .map(|i| params[i].0)
                .collect(),
            surplus_positional: pos_count - positional_filled,
            has_named_args: false,
        };
    }
    let site = std::panic::Location::caller();
    // WI-20260827-1F0QP: a MIXED call ranks its positional arguments among the
    // parameters NOT already given by name — ONE rule with the constructor spelling
    // (§6.3), through the same owner. Marking the first `pos_count` parameters filled
    // and then reading the labels made `add2(2, a: 1)` a load error ("named argument
    // 'a' binds a parameter already given") while the constructor `two(2, a: 1)` was
    // legal, so an author had two models to learn for one shape.
    //
    // `same_label` is the comparator, not `Symbol` equality, which is why this calls
    // the list-taking [`KnowledgeBase::rank_positional_among_unnamed`] rather than
    // `positional_to_named_plan`: a call-site label and the declared parameter need
    // not be the same `Symbol` (`same_label` is the tree's existing rule here).
    // WI-20260827-1F0QP: through [`positional_param_indices`], the one owner — so which
    // parameter this check calls FILLED and which one the type checker validates against
    // and the runtime binds cannot disagree. Marking the first `pos_count` parameters
    // filled and then reading the labels made `add2(2, a: 1)` a load error ("named
    // argument 'a' binds a parameter already given") while the constructor `two(2, a: 1)`
    // was legal, so an author had two models to learn for one shape.
    let pos_params = positional_param_indices(kb, params, pos_count, named_args);
    let mut covered = vec![false; params.len()];
    // How many positional arguments actually LAND, once the named ones have taken their
    // parameters — the named-arg twin of `positional_filled` above, which counted against
    // the whole parameter list and so under-reported the surplus of a mixed over-applied
    // call (`add2(2, 3, a: 1)` has one surplus argument, not none).
    let positional_filled = pos_params.iter().filter(|p| p.is_some()).count();
    for idx in pos_params.iter().flatten() {
        covered[*idx] = true;
    }
    let mut label_errors = Vec::new();
    for (arg_name, _) in named_args.iter() {
        let reason = match params
            .iter()
            .position(|(s, _)| same_label(kb, *s, *arg_name))
        {
            None => Some(format!("names no parameter of {subject}")),
            Some(idx) if covered[idx] => Some("binds a parameter already given".to_string()),
            Some(idx) => {
                covered[idx] = true;
                None
            }
        };
        if let Some(reason) = reason {
            label_errors.push(TypeError::Other {
                site,
                span,
                context: TypeErrorContext::OperationArgument {
                    op_name: callee,
                    param: *arg_name,
                },
                expected: "a named argument matching a distinct unbound parameter".to_string(),
                actual: format!(
                    "named argument '{}' {}",
                    short_name_of(kb.local_name_of(*arg_name)),
                    reason
                ),
            });
        }
    }
    ArgumentBinding {
        unfilled: (0..params.len())
            .filter(|&i| !covered[i] && without_default(i))
            .map(|i| params[i].0)
            .collect(),
        label_errors,
        surplus_positional: pos_count - positional_filled,
        has_named_args: true,
    }
}

/// WI-1104 — is this call the FUNCTIONAL-RELATION form, and if so WHICH positional
/// argument is its result column?
///
/// `Some(i)`: the call is a rule-body GOAL written at the operation's arity + 1
/// (kernel §5.3, WI-938) — `vec_add(a, b, ?c)` resolves as `unify(vec_add(a, b), ?c)` —
/// and `i` indexes the extra column, the one receiving the RESULT. `None`: an ordinary
/// call, whose every argument fills a declared slot.
///
/// ONE OWNER, TWO READERS, and that is the point of naming it. [`call_arity_error`] reads
/// it to ADMIT the extra column; [`check_apply_iter`] reads it to TYPE-CHECK that column
/// against the callee's declared return. Before WI-1104 only the first reading existed and
/// the column was never checked at all — the positional validation loop reads
/// `written_params.get(i)`, so an argument past the declared list was skipped, and nothing
/// downstream picked it up either: the goal's shape is decided at resolution
/// (`functional_relation_arity` / `dispatched_relation_arity`, kb/resolve.rs) where the
/// declared return is not consulted. `Desc.describe(leaf(), "not an int")` against
/// `-> Int64` loaded clean and answered nothing.
///
/// The three conditions, each load-bearing:
///   * [`NodePos::RuleBodyGoal`] — a VALUE-position call has no relational reading at all
///     (that was WI-1104's headline defect; see [`call_arity_error`]);
///   * `unfilled.is_empty()` — every declared slot is filled, so the surplus is genuinely
///     EXTRA rather than an argument that landed in the wrong place;
///   * `surplus_positional == 1` — EXACTLY one column over, so "in a rule body anything
///     goes" is not what was traded for the relational view. No label can be the surplus:
///     a label fills a slot, so a surplus is positional by construction, which is what
///     makes `params.len()` the column's index.
pub(super) fn relational_result_column(
    params: &[(Symbol, Value)],
    binding: &ArgumentBinding,
    pos: NodePos,
) -> Option<usize> {
    // WI-20260827-1F0QP added the `has_named_args` clause, and it is the SPEC's own
    // condition rather than a guard bolted on: §5.3 says of the functional-relation view
    // that "named arguments are not this shape: the result column is positional and
    // last". It was implied before only because a labelled call could not reach here —
    // a label over a positionally-filled parameter was a coverage error. With the rank
    // rule live it can: `Desc.describe(x: leaf(), ?r)` fills every parameter by name and
    // leaves one positional over, which is `unfilled` empty and `surplus_positional == 1`
    // exactly like the relational spelling. Without this clause that answered
    // `Some(params.len())` and the caller indexed `pos_results` out of bounds — a PANIC
    // on an ordinary load, review-found. Now it is the ordinary over-arity call it is,
    // and `call_arity_error` names the count.
    (pos == NodePos::RuleBodyGoal
        && !binding.has_named_args
        && binding.unfilled.is_empty()
        && binding.surplus_positional == 1)
        .then_some(params.len())
}

/// WI-1104 — the verdict on a relational goal's RESULT column
/// ([`relational_result_column`]): does the value written there fit what the operation
/// RETURNS?
///
/// Judged by the check an ARGUMENT gets ([`validate_arg_against_param`]) — the same
/// groundness gate (an unbound `?r`, the overwhelmingly common spelling, is non-ground
/// and left to resolution) and the same reflect-`Term` and provider-carrier tolerances —
/// but run in BOTH DIRECTIONS, which is where a column stops being an argument. The
/// context is [`TypeErrorContext::OperationReturn`], so the diagnostic reads `<op>.return`
/// rather than naming a parameter the column does not fill.
///
/// **WHY BOTH.** An argument flows IN, so `actual <: declared` is the whole question. A
/// result column is a UNIFICATION TARGET: the resolver binds the returned value into it
/// and coerces nothing, so the pair must be able to hold the same values, and subtyping
/// in EITHER direction alone admits a column that can never unify. Review-found, and the
/// two halves are exact mirrors — with a `-> (a: Int64, b: Int64)` return:
///
/// ```text
/// mk(v: 0).pair((a: 1, b: 2, c: 3))     -- column WIDER  than the return
/// mk(v: 0).triple((a: 1, b: 2))         -- column NARROWER (against `-> (a, b, c)`)
/// ```
///
/// Neither can ever unify. Under the argument direction alone the narrow one is refused
/// (a value with fewer fields does not fit a wider slot) and the wide one LOADS CLEAN,
/// because a named tuple with MORE fields is a subtype of one with fewer — the exact
/// "dead goal indistinguishable from one with no solutions" this check exists to remove,
/// admitted by the check itself. Requiring both directions refuses both, and leaves every
/// pair that could unify alone: for a scalar pair the two directions coincide, so the 78
/// decidable sites the suite drives are untouched (measured — one revert, one run).
///
/// The REVERSE direction runs on a CLONE of σ. `validate_arg_against_param` may bind
/// through `types_compatible`, and the reversed pair is asked as a QUESTION about this
/// call, not as part of its inference — the forward direction is the one whose bindings
/// this call is entitled to keep.
///
/// WHERE IT FIRES, MEASURED at this site rather than assumed. **Zero** times over an
/// `anthill load` of all thirteen `.anthill` projects in the repo — no shipped program
/// writes a relational goal on a callee this check can see, because the spelling needs a
/// callee with a SIGNATURE at the goal, which today means a spec op or a dot
/// ([`call_dispatch_shape`] rung 2); a plain operation named as a goal is a
/// `CallDispatch::Subgoal` and never reaches `check_apply_iter`. **93** times over the
/// `wi_tests` binary, **85 of them decidable** (both sides ground, so the check fires
/// rather than deferring), across 47 callees — the stdlib's own `Numeric.add` (22),
/// `Numeric.mul` and `PartialOrd.gt` among them. The corpus zero is not coverage
/// (WI-1034/WI-1063); the 85 are, and they are what a wrong check here would refuse.
///
/// **THE ONE PLACE IT DIVERGES from an argument: `WrapSome` is REFUSED, not applied.**
/// The WI-408 some-coercion repairs a bare `T` in an `Option[T]` slot by wrapping the
/// argument occurrence — a REWRITE. Here the goal is `unify(f(a…), col)` and the resolver
/// coerces nothing, so wrapping would change what the rule MEANS while making the load
/// look clean (WI-1058's third reason for not rewriting a rule body). Left un-wrapped and
/// un-reported it is a goal that can never unify, which is the defect this closes. So it
/// is reported, with the declared `Option[T]` as the expected type.
pub(super) fn result_column_error(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    column_type: &Value,
    declared_return: &Value,
    callee: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    let context = TypeErrorContext::OperationReturn {
        op_name: callee,
        surface: None,
    };
    // The natural orientation first: its `Fail` already renders "expected <return>, got
    // <column>", which is what the author needs to read.
    match validate_arg_against_param(
        kb,
        subst,
        column_type,
        declared_return,
        span,
        context.clone(),
        // A RESULT COLUMN is a goal's argument place, not an expression: there is no
        // occurrence here whose denotation a message could name.
        None,
    ) {
        ArgValidation::Fail(err) => return Some(err),
        ArgValidation::WrapSome { declared } => {
            return Some(TypeError::TypeMismatch {
                site: TypeError::here(),
                span,
                context,
                expected: declared,
                quoted: None,
                actual: column_type.clone(),
            })
        }
        ArgValidation::Ok => {}
    }
    // …then the reverse (see this function's doc). Its own `Fail` message would read
    // backwards — "expected <column>, got <return>" — so only its VERDICT is taken and
    // the mismatch is stated in the reader's orientation.
    let mut probe = subst.clone();
    match validate_arg_against_param(
        kb,
        &mut probe,
        declared_return,
        column_type,
        span,
        context,
        None,
    ) {
        ArgValidation::Ok => None,
        ArgValidation::Fail(_) | ArgValidation::WrapSome { .. } => Some(TypeError::TypeMismatch {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::OperationReturn {
                op_name: callee,
                surface: None,
            },
            expected: declared_return.clone(),
            quoted: None,
            actual: column_type.clone(),
        }),
    }
}

/// WI-1100 — the ARITY verdict on a call to a named operation: every declared slot is
/// filled exactly once, and no argument occupies a slot that does not exist. Read off
/// [`bind_call_arguments`]'s binding rather than re-derived, so "which slot does this
/// argument fill" is answered ONCE for a call. A bare count comparison would not do:
/// with labels in play a call can supply the right NUMBER of arguments and still leave a
/// slot empty (`pair(a: 1, bogus: 2)`), and only the binder knows which.
///
/// THE DEFECT IT CLOSES: nothing compared a call's argument count against the callee's
/// declaration. The positional loop reads `written_params.get(i)`, so a SURPLUS argument
/// simply matched no parameter and was skipped; a MISSING one left a parameter with
/// nothing to check against. Measured on the built CLI: `concat("a", "b", "c", "d")` on
/// the binary `String.concat` answered `loaded: 2602 facts, 176 rules` and `128 pass, 0
/// failed`, with the error deferred to `EvalError::ArityMismatch` on whichever execution
/// first reached the expression — and on the RESOLUTION path deferred to nothing at all,
/// the goal answering `no solutions` indistinguishably from one that legitimately has
/// none. What surfaced it: WI-1097's duplicate-id refusal built its message with a
/// four-argument `concat`, so the error path of an error-detection gate was itself broken
/// and the whole suite stayed green, because no test drove a store with a collision.
///
/// **BOTH NUMBERS ARE IN THE SOURCE'S CURRENCY** — what the author wrote, not what the
/// typer holds. `supplied` is counted at the call site BEFORE the WI-727 capture rewrite
/// appends its synthesized record (see the caller), and `capture_param` is subtracted
/// from the declared side and described instead: a `...args` slot is not an argument any
/// caller writes, so reporting it on either side states a count the source cannot have.
///
/// **THE RULE-BODY TOLERANCE, and why it is a reading rather than a hole.** A rule body's
/// goal may be written at the operation's arity + 1: that is the FUNCTIONAL-RELATION view
/// (kernel §5.3, WI-938) — `vec_add(a, b, ?c)` resolves as `unify(vec_add(a, b), ?c)`,
/// with the last column receiving the result — and it is the shape the WI-1043 rule-body
/// spec-op dispatch is written in (`rule answer(?r) :- Desc.describe(leaf(), ?r)`, where
/// `describe` takes one parameter). Those atoms reach this check through
/// [`dispatch_calls_in_occ`], so refusing arity + 1 there would refuse a delivered
/// language feature — 17 tests across five files, measured.
///
/// **WI-1104 SCOPED IT TO THE POSITION IT WAS ALWAYS ABOUT.** Until then the tolerance
/// was gated on `TypingEnv::rule_body_dispatch`, a PER-RULE flag, while GOAL-vs-VALUE is
/// [`BodyPos`] — so a VALUE-position rule-body call over-applied by exactly one was
/// admitted too, and MEASURED:
///
/// ```text
/// rule r(?y) :- leaf().describe(?d), ?y = concat("a", "b", "c")   -- loaded clean
/// ```
///
/// One program, two verdicts, decided by where it was written: an operation body carrying
/// the same expression was refused. The gate is now [`NodePos`], which rides the typer's
/// work-stack frame and so answers per NODE — see [`relational_result_column`], the one
/// owner of "is this the functional-relation form", read both here and by the RESULT-
/// COLUMN check the same tolerance now carries.
///
/// WHAT THE NARROWING COSTS, measured at this site over an `anthill load` of the repo's
/// thirteen projects: on stdlib + host bindings, 84 calls reach here from inside a rule
/// body — **44 at a goal, 40 at a value**, so the gate decides 40 sites differently and
/// is in no sense inert. Every project still loads clean, which says the second half:
/// nothing shipped was RELYING on the tolerance in a value position.
pub(super) fn call_arity_error(
    kb: &mut KnowledgeBase,
    params: &[(Symbol, Value)],
    binding: &ArgumentBinding,
    supplied: usize,
    capture_param: Option<Symbol>,
    callee: Symbol,
    pos: NodePos,
    span: Option<Span>,
) -> Option<TypeError> {
    if binding.surplus_positional == 0 && binding.unfilled.is_empty() {
        return None;
    }
    // The functional-relation view (see this function's doc). ADMITTED here and CHECKED
    // by the caller: the same predicate answers which column is the result.
    if relational_result_column(params, binding, pos).is_some() {
        return None;
    }
    let plural = |n: usize| if n == 1 { "" } else { "s" };
    let unfilled_names = || {
        binding
            .unfilled
            .iter()
            .map(|s| format!("`{}`", short_name_of(kb.local_name_of(*s))))
            .collect::<Vec<_>>()
            .join(", ")
    };
    // A LABELLED call with more positional arguments than the parameters its labels leave
    // open matches none of them to a parameter ([`positional_param_indices`]), so every
    // open parameter is unfilled — and "no argument fills it" would send the author to
    // add one. What is wrong is the count, so the count is what is said. At a rule-body
    // goal, one over is the spelling of a functional-relation goal with a label in it, and
    // a label makes the call not that view (kernel §5.3): said too, so the repair is not
    // guessed.
    let unfilled_tail = if binding.has_named_args && binding.surplus_positional > 0 {
        let (given, open) = (binding.surplus_positional, binding.unfilled.len());
        format!(
            "; {given} positional argument{} for the {open} parameter{} no label names{}{}",
            plural(given),
            plural(open),
            if open == 0 {
                String::new()
            } else {
                format!(" ({})", unfilled_names())
            },
            if pos == NodePos::RuleBodyGoal && given == open + 1 {
                " — a goal takes the operation's result in one more positional argument \
                 only where the call writes no label"
            } else {
                ""
            },
        )
    } else if binding.unfilled.is_empty() {
        String::new()
    } else {
        format!(
            "; no argument fills parameter{} {}",
            plural(binding.unfilled.len()),
            unfilled_names(),
        )
    };
    // The DECLARED count in the same currency `supplied` is counted in: what a caller
    // writes. A variadic capture slot is not one of those — it is filled by the WI-727
    // rewrite, from named arguments the fixed list does not name — so it is subtracted
    // here and described instead.
    //
    // WI-1130 CORRECTED BOTH HALVES OF THE CAPTURE CASE. The tail read "plus any named
    // arguments the `...rest` capture collects", naming only ONE of the slot's two
    // channels — a POSITIONAL argument may fill it too (056 §5.4). And the COUNT still
    // said "expected 1 argument" for `cap[R](x: Int64, ...rest: R)`, which an author
    // reading it would take as forbidding the perfectly legal `cap(1, 2)`; the headline
    // and the tail contradicted each other. Both now admit the extra positional slot, and
    // state the EXCLUSIVITY — the rule `normalize_variadic_capture` refuses
    // `cap(1, 2, a: 3)` under. (The count half was found by a `/code-review` pass.)
    let declared = params.len() - usize::from(capture_param.is_some());
    let expected = match capture_param {
        // NO COUNT AT ALL for the capture case, and deliberately not the "N or N+1" a
        // review first proposed: that is false too. The named channel is UNBOUNDED —
        // `cap(1, a: 2, b: 3)` writes THREE arguments against one declared parameter and
        // is legal (`wi1100_call_arity_test::an_empty_variadic_capture_still_loads`) — so
        // no range describes what this callee admits. What is true is the SHAPE, so the
        // shape is what it states; the two counts the author can check against remain in
        // `actual` ("got N arguments") and in `unfilled_tail`.
        Some(c) => format!(
            "the parameter list `{}` filled — it declares {declared} parameter{}, and the \
             `...{}` capture takes EITHER one further positional argument OR any number of \
             named arguments the fixed list does not name, never both",
            kb.qualified_name_of(callee),
            plural(declared),
            short_name_of(kb.local_name_of(c)),
        ),
        // A parameter that declares a default may be left out (proposal 069 §1.1), so the
        // count is a range where one does.
        None => {
            let defaulted = call_defaults(kb, callee)
                .map_or(0, |d| d.by_position.iter().filter(|x| x.is_some()).count());
            format!(
                "{}{} argument{} — the parameter list `{}` declares",
                if defaulted == 0 {
                    String::new()
                } else {
                    format!("{} to ", declared - defaulted)
                },
                declared,
                plural(declared),
                kb.qualified_name_of(callee),
            )
        }
    };
    Some(TypeError::Other {
        site: TypeError::here(),
        span,
        // The subject is the call's SHAPE, not any one parameter — the same
        // `arity` pseudo-parameter the function-VALUE path's count mismatch
        // reports under, so the two render alike.
        context: TypeErrorContext::OperationArgument {
            op_name: callee,
            param: kb.intern("arity"),
        },
        expected,
        actual: format!("{supplied} argument{}{unfilled_tail}", plural(supplied)),
    })
}

/// The COUNT an application of a function value gets wrong — the application match's own
/// verdict (kernel-language §4.4): every component of a tuple `A` is met once, and a function has
/// no defaults, so an argument too many or a component no argument meets is refused. `None` when
/// the count is right. The `arity` pseudo-parameter is the subject, as [`call_arity_error`]'s is
/// for a call by name, so the two render alike.
pub(super) fn function_value_arity_error(
    kb: &mut KnowledgeBase,
    components: usize,
    binding: &ArgumentBinding,
    supplied: usize,
    callee: Symbol,
    span: Option<Span>,
) -> Option<TypeError> {
    if binding.surplus_positional == 0 && binding.unfilled.is_empty() {
        return None;
    }
    let plural = |n: usize| if n == 1 { "" } else { "s" };
    let tail = if binding.unfilled.is_empty() {
        String::new()
    } else {
        format!(
            "; no argument meets component{} {}",
            plural(binding.unfilled.len()),
            binding
                .unfilled
                .iter()
                .map(|s| format!("`{}`", short_name_of(kb.local_name_of(*s))))
                .collect::<Vec<_>>()
                .join(", "),
        )
    };
    Some(TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::OperationArgument {
            op_name: callee,
            param: kb.intern("arity"),
        },
        expected: format!(
            "{components} argument{} — the components of the tuple this function value takes",
            plural(components)
        ),
        actual: format!("{supplied} argument{}{tail}", plural(supplied)),
    })
}

/// WI-426: rebuild an operation-call `Apply` with its NAMED arguments reordered
/// into the callee's PARAMETER declaration order. Eval binds arguments
/// positionally — `start_apply` discards the labels and appends the named args
/// after the positional ones (eval.rs), delegating ordering to the typer — so
/// without this reorder a call written `two(b: …, a: …)` binds the value meant
/// for `b` to param `a` at runtime. The named labels match params by NAME
/// (see [`match_named_arg_param`]), not symbol identity. `some_wraps` (combined
/// pos+named indices in original order) are applied first so their indices stay
/// valid, then the named tail is sorted by each label's matched param index (an
/// unmatched label — a missing-param call, reported elsewhere — sorts last,
/// never silently rebinding). Returns `None` when `occ` is not a plain `Apply`.
pub(super) fn reorder_named_args_in_apply(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    params: &[(Symbol, Value)],
    pos_count: usize,
    some_wraps: &[(usize, Value)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> Option<Rc<NodeOccurrence>> {
    // WI-20260829-W6JH0: `recv_type` rides along with `type_args`. This rebuild runs
    // BEFORE the receiver type is read (it reorders a NAMED-argument call into positional
    // form and rebinds `occ`), so dropping it made a form-(3) bracket inert on any call
    // written with named arguments while working on the positional spelling of the same
    // call — one claim, two verdicts, decided by argument spelling. Found by /code-review.
    let (functor, labels, type_args, recv_type) = match occ.as_expr()? {
        Expr::Apply {
            functor,
            named_args,
            type_args,
            recv_type,
            ..
        } => (
            *functor,
            named_args.iter().map(|(s, _)| *s).collect::<Vec<Symbol>>(),
            type_args.clone(),
            recv_type.clone(),
        ),
        _ => return None,
    };
    let mut children = some_wrapped_children(kb, some_wraps, pos_results, named_results);
    let named_children = children.split_off(pos_count);
    let pos_children = children;
    // Precompute each label's matched param index (immutable kb borrow) before
    // sorting, so the sort key needs no kb access. Every label matches a distinct
    // param here — the caller's named-arg COVERAGE check already rejected unknown
    // / duplicate labels with a loud error — so `usize::MAX` is defensive only.
    let keys: Vec<usize> = labels
        .iter()
        .map(|&label| {
            params
                .iter()
                .position(|(s, _)| same_label(kb, *s, label))
                .unwrap_or(usize::MAX)
        })
        .collect();
    let mut triples: Vec<(usize, Symbol, Rc<NodeOccurrence>)> = keys
        .into_iter()
        .zip(labels)
        .zip(named_children)
        .map(|((k, l), c)| (k, l, c))
        .collect();
    triples.sort_by_key(|(k, _, _)| *k);
    // WI-20260827-1F0QP: a MIXED call is rewritten ALL-POSITIONAL, in PARAMETER ORDER.
    //
    // The runtime binds argument `i` to parameter `i` — `start_apply` streams
    // `pos_args ++ named_args` and `enter_operation` zips that against `params` — so
    // this rewrite is the ONLY thing that puts a call's arguments where its body reads
    // them. `pos ++ (named sorted by param)` lands correctly exactly when the
    // positional arguments occupy the LEADING parameters, which is the shape every
    // call had while a mixed one was refused at load. Now that `bind_call_arguments`
    // ranks them among the NOT-named, the positional arguments no longer do, and
    // emitting them first would hand parameter 0 an argument meant for parameter 1.
    //
    // Sorting ALL the arguments by parameter index and emitting them positionally is
    // the shape an all-positional call already has, so every downstream reader — the
    // SLD unfold's `anf_flatten`, `body_specialize`'s `reduce`, WI-938's
    // functional-relation view (which requires `named_arity: 0`) — sees a form it
    // already handles, rather than a novel all-named one. The labels are a SPELLING
    // that this pass has finished validating; nothing after it reads them.
    //
    // Untouched when the call is not mixed: an all-positional call has no labels to
    // rank against and an all-named one has no positional arguments to move, so both
    // keep the exact node they had. And untouched when it leaves a parameter out for its
    // default (proposal 069 §1.1): positional, the arguments would read as the leading
    // parameters, so the labels stay until the completion writes the call out whole
    // ([`complete_defaulted_arguments`]).
    if !pos_children.is_empty()
        && !triples.is_empty()
        && pos_children.len() + triples.len() == params.len()
    {
        // Through [`positional_param_indices`], the owner `bind_call_arguments` and the
        // two type-check loops read — so the parameter an argument is CHECKED against is
        // by construction the one it is BOUND to.
        let named_occs: Vec<(Symbol, Rc<NodeOccurrence>)> =
            triples.iter().map(|(_, l, c)| (*l, Rc::clone(c))).collect();
        let pos_params = positional_param_indices(kb, params, pos_children.len(), &named_occs);
        if pos_params.iter().all(|p| p.is_some()) {
            let mut ordered: Vec<(usize, Rc<NodeOccurrence>)> = pos_params
                .iter()
                .flatten()
                .copied()
                .zip(pos_children)
                .collect();
            ordered.extend(triples.into_iter().map(|(k, _, c)| (k, c)));
            ordered.sort_by_key(|(k, _)| *k);
            let pass = crate::kb::simp_rewrite::simp_pass(kb);
            return Some(NodeOccurrence::synthesized_expr(
                Expr::Apply {
                    recv_type,
                    functor,
                    pos_args: ordered.into_iter().map(|(_, c)| c).collect(),
                    named_args: Vec::new(),
                    type_args,
                },
                Rc::clone(occ),
                pass,
                occ.owner,
            ));
        }
    }
    let named_pairs: Vec<(Symbol, Rc<NodeOccurrence>)> =
        triples.into_iter().map(|(_, l, c)| (l, c)).collect();
    let pass = crate::kb::simp_rewrite::simp_pass(kb);
    Some(NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type,
            functor,
            pos_args: pos_children,
            named_args: named_pairs,
            type_args,
        },
        Rc::clone(occ),
        pass,
        occ.owner,
    ))
}

/// Wrap a BARE `EffectExpression` node (`merge(…)` / `present(…)` / `open(…)` /
/// `empty_row`, the shape a BOUND row-tail var walks to) into the canonical
/// `effects_rows(…)` wrapper the row machinery consumes. Carrier-preserving: a
/// ground expression stays ground, an occurrence stays an occurrence, and an entity spine
/// stays one — every reader takes the wrapper through the view.
///
/// THE ROW IR MINTS TWO CARRIERS. WI-20260820-CTD6D asked whether a `Value::Entity`-carried
/// row is REACHABLE (give the wrapper an `Entity` constructor and drive the flatten) or
/// UNREACHABLE BY CONSTRUCTION (say which producers can mint an effect-row `Value`, then
/// make the case loud), and answered the second from the row IR itself:
///
///  * EVERY row-structural position in the occurrence IR is a
///    [`TypeChild`](crate::kb::node_occurrence::TypeChild) — `TypeNode::EffectsRows
///    { effects_expr }`, and `EffectExprNode`'s `Merge{left, right}` / `Present{label}` /
///    `Guarded{label}` / `Absent{label}` / `Open{tail}` — and `TypeChild` has two
///    variants, `Interned(TermId)` and `Node(Rc<NodeOccurrence>)`. The one non-`TypeChild`
///    child anywhere in the algebra is `Guarded.guard`, a `List[reflect.Term]`, which is
///    not a row. [`type_child_view_item`](crate::kb::term_view::type_child_view_item) maps
///    those two onto `ViewItem::Term` / `ViewItem::Node` and [`view_item_value`] onto
///    `Value::Term` / `Value::Node`, so READING a row's child never widens the carrier;
///  * the two constructor families agree. The term builders
///    (`make_effect_expression_{empty_row,present,guarded,absent,open,merge}`,
///    `make_effects_rows_type`) all return `TermId`; the occurrence builders
///    (`make_{merge,present,open,empty_row}_occ`, `make_effects_rows_occ`) all return
///    `Rc<NodeOccurrence>`. There is no third: a row is minted as a term or as an
///    occurrence;
///  * the LOADER is that same two-variant map. `type_expr_to_value` (kb/load.rs) is total
///    over `TypeChild`, and it builds BOTH an operation's declared `effect_values` and its
///    `params` — which is why the `OperationInfo` emission beside it already states this
///    invariant in the same breath, as `unreachable!("a param type is Term or Node")`. The
///    NARROWING direction says it too: [`value_to_type_child`], where a `Value` enters the
///    row IR, calls a scalar / `Var` / `Entity` in that slot "a typer bug";
///
/// AND σ MINTS A THIRD, outside the IR. The deep walk splices a binding the term walk cannot
/// hold into the term's spine through `fn_value` (`splice_non_term_bindings`,
/// WI-20260929-0RP29), so a term row open at a tail bound to an occurrence row — `open(?f)`,
/// `?f := {Modify[c]}` — comes back as a `Value::Entity`, a type on the entity carrier like any
/// other σ spine. It reaches here as a `Function` type's `E` read off a call's walked result
/// (`mk(gen, lambda () -> put(c, 4), …)` over `-> Function[…, E = Rho]`, `gen[E]() effects {E}`
/// beside a writer sharing `Rho`), and the readers of a walked call row met it too: each
/// panicked in the arm below (MEASURED, WI-20260820-RDNS4). It is wrapped on its spine; those
/// readers take the bare expression through the view and wrap nothing.
///
/// ONE CARRIER ESCAPES THE IR ARGUMENT, and needs its own census — found by review of
/// CTD6D, not by the bullets above. The classifier keys on `head(kb).functor_sym()`, and
/// WI-436 makes a 0-ARY row constructor read as a bare [`ViewHead::Ref`]: `empty_row` is one
/// (it is by volume the most common row shape reaching here — 27 621 of the 97 799 probed
/// calls). A `Value::SymbolRef(empty_row)` answers `ViewHead::Ref(empty_row)`, so it would
/// classify as a bare row WITHOUT ever passing through the row IR. It is not reachable, for a
/// producer reason rather than a structural one (a nullary `Value::Entity { functor:
/// empty_row }` answers the same, and is wrapped as every entity is):
///
///  * `Value::SymbolRef` has exactly FOUR producers. Three are at its evaluator minter
///    (`symbol_value`, eval/builtins.rs): `Dictionary.impl`, `OpRef.op`, `OpRef.named`.
///    The fourth is in the TYPER — [`nominal_heads_compatible`] (WI-RKMD4), which mints a
///    bare sort reference to ask the head question and discards it. Each hands back a sort
///    or operation symbol the KB already holds; none can be an `EffectExpression`
///    constructor. The count is stated rather than the reason alone because it is what
///    licenses the panic arm below, and a census outside the evaluator is exactly the kind
///    a later reader would not think to look for.
///
/// `ctd6d_row_carrier_tests` drives the `SymbolRef` case directly, so this verdict is pinned
/// rather than only argued.
///
/// MEASURED as well as argued, before σ's splice. A probe here and at both callers, over the
/// whole workspace suite (5353 tests over 35 binaries), logged 969 760 row-position values:
/// every one was `Value::Term` or `Value::Node` and the third arm never fired. A corpus run is only a
/// lower bound — which is why the verdict rests on the IR above and the run is only what
/// says nothing reachable contradicts it. The same run measured something the corpus DOES
/// leave uncovered: all 97 799 values that reached THIS function were `Value::Term`, so the
/// `Value::Node` arm is never taken by any program in the suite. `ctd6d_row_carrier_tests`
/// drives it directly for that reason.
///
/// The last arm is an OR-PATTERN over every remaining `Value` variant with NO `_`, so a new
/// carrier is a COMPILE ERROR here and its author has to decide, instead of inheriting a
/// silent fallback. It PANICS rather than taking [`value_to_type_child`]'s softer
/// `debug_assert!`-plus-fallback on the same invariant, and the difference is that that site
/// has a meaningful degradation to fall back ON (a fresh `?ungrounded` type var) whereas
/// this one does not: the only thing left to do with an unwrappable row is carry it whole,
/// which IS the defect. That is what the old `_ => None` cost: both callers read it as "not a
/// row" and carried the value whole — the pre-WI-441 leak. At an operation boundary that
/// surfaces as the malformed row atom `merge[left = present[…], …]` (WI-329's own back-out
/// measurement records the message verbatim; WI-493's combinator chain is the one that must
/// stay load-clean of it), and inside a lambda's arrow it becomes the malformed
/// `present(label = merge(…))` WI-329 fixed for the other carriers. The declassification was
/// silent BY CONSTRUCTION, because the classification is by FUNCTOR HEAD
/// ([`value_is_bare_row_expr`] reads `head(kb).functor_sym()`, which every carrier answers)
/// while only the carrier decided whether the wrap happened.
///
pub(super) fn wrap_bare_effect_expr_as_row(kb: &mut KnowledgeBase, expr: &Value) -> Value {
    match expr {
        Value::Term { id: t, .. } => Value::term(kb.make_effects_rows_type(*t)),
        Value::Node(occ) => Value::Node(kb.make_effects_rows_occ(
            TypeChild::Node(Rc::clone(occ)),
            occ.span,
            occ.owner,
        )),
        // σ's splice spine (see the doc), wrapped on it.
        Value::Entity { .. } => {
            let effects_rows = kb.resolve_symbol("anthill.prelude.TypeExtractor.EffectsRows");
            let expr_key = kb.intern("effects_expr");
            kb.fn_value(effects_rows, Vec::new(), vec![(expr_key, expr.clone())])
        }
        // No `_`: see the doc above. A new `Value` variant lands here as a compile error.
        Value::Int(_)
        | Value::BigInt(_)
        | Value::Float(_)
        | Value::Bool(_)
        | Value::Str(_)
        | Value::Unit
        | Value::Tuple { .. }
        | Value::Closure(_)
        | Value::OpRef { .. }
        | Value::Stream(_)
        | Value::Substitution(_)
        | Value::Map(_)
        | Value::Cell(_)
        | Value::Kb(_)
        | Value::FactRef(_)
        | Value::Var(_)
        | Value::SymbolRef(_)
        | Value::Relation { .. } => unreachable!(
            "effect row on a carrier no row rides: row-shaped by functor head, but not a \
             `Value::Term` or `Value::Node` the row IR mints, nor a `Value::Entity` spine σ \
             splices (WI-20260820-CTD6D; this fn's doc carries the census): {expr:?}"
        ),
    }
}

/// WI-441: explode a ROW-shaped effect value into its component atoms —
/// the present labels plus the row-tail var (as a bare `Value::Term` Var
/// atom). Returns `None` when `effect` is not row-shaped (an ordinary
/// label like `Modify[c]` / `Error` / a bare row var — those compare
/// atom-to-atom as before). Row-shaped = the `effects_rows` wrapper OR a
/// bare `EffectExpression` node (`merge`/`present`/`absent`/`open`/
/// `empty_row`, matched by QUALIFIED functor so a user sort named `merge`
/// is not misclassified) — a bound row var walks to the bare form.
/// Absent atoms are DROPPED: they are constraints on the row, not effects
/// the body incurs.
pub(super) fn explode_incurred_effect_row(
    kb: &mut KnowledgeBase,
    effect: &Value,
) -> Option<Vec<Value>> {
    explode_declared_effect_row(kb, effect).map(|(atoms, _absent)| atoms)
}

/// WI-20260830-APWM3 — the DECLARED twin of [`explode_incurred_effect_row`]: flatten one
/// declared effect atom into `(atoms that ADMIT an incurred effect, ABSENT labels)`.
/// `None` when the atom is not row-shaped, and the caller then keeps it whole — exactly
/// as the incurred side does.
///
/// THE DEFECT IT CLOSES. A declared atom is a ROW whenever it was written as a
/// projection off a parameter (`effects {llm.E, Error}`) and the parameter's type is
/// CONCRETE: `llm: LiveLlm` with `LiveLlm provides Llm[E = {External}]` eliminates
/// `llm.E` to `merge[left = present[label = External], right = empty_row]`. The
/// coverage comparison then asked "is the incurred label `External` among the declared
/// members" of a list holding that merge as ONE OPAQUE MEMBER, and answered no —
/// `expected declared: [{merge[…]}, Error], got undeclared effect: External`. Only a
/// NON-EMPTY CONCRETE instantiation trips it: an abstract receiver leaves a row var
/// with nothing to flatten, and `E = {}` flattens to nothing. So the only row that
/// loaded at a concrete carrier was the OVER-declared literal one (`{External, Error}`),
/// which is the opposite of what row polymorphism is for.
///
/// THE MIRROR DIRECTION WAS ALREADY FIXED, which is why this is a gap and not a design
/// choice: WI-375 decomposes an `effects_rows(…)` wrapper on the BODY side precisely so
/// "the effect machinery sees flat labels, not the wrapper as one opaque effect". Same
/// reading, other side of the same comparison.
///
/// THE THREE BUCKETS, and why absences ride along rather than being dropped as they are
/// on the incurred side. An incurred `absent` is not an effect anything performs, so
/// [`explode_incurred_effect_row`] drops it; a DECLARED one is proposal 064's negative
/// claim (`-Permission[Model]`) and has its own reader — the denied-effect diagnostic.
/// Returning both buckets is what keeps a `-X` buried inside a projected row visible to
/// that reader; scanning the un-flattened list for a top-level `absent` functor (what
/// this replaced) could not see one.
///
/// A TAIL VAR IS AN ADMITTING ATOM, not a label: a declared row ending in an open tail
/// admits whatever binds there, and the incurred side explodes its own tails the same
/// way, so the two meet as equal vars.
pub(super) fn explode_declared_effect_row(
    kb: &mut KnowledgeBase,
    effect: &Value,
) -> Option<(Vec<Value>, Vec<Value>)> {
    if !effect_value_is_row_shaped(kb, effect) {
        return None;
    }
    let subst = Substitution::new();
    let (present, tails, absent) = decompose_effect_row(kb, &subst, effect)?;
    let mut atoms = present;
    for t in tails {
        atoms.push(Value::term(t));
    }
    Some((atoms, absent))
}

/// WI-440: two effect labels match modulo POSITIONAL binder alignment.
/// Direct structural equality first ([`resolved_labels_equal`]); otherwise an
/// applied-effect pair (`Modify[c]` vs `Modify[x]`) matches when the base
/// effect sorts are EQUAL and the resources are corresponding places under
/// `place_map` (actual-side place → declared-side place) — the positional
/// binder correspondence between an eta'd op's own params and the declared
/// callback's registered `CallbackParam` places.
fn labels_match_aligned(
    kb: &KnowledgeBase,
    subst: &Substitution,
    place_map: &HashMap<Symbol, Symbol>,
    a: &Value,
    e: &Value,
) -> bool {
    if resolved_labels_equal(kb, subst, a, e) {
        return true;
    }
    if labels_match_by_subsumption(kb, a, e) {
        return true;
    }
    let (
        TypeExtractor::Parameterized { base: a_base, .. },
        TypeExtractor::Parameterized { base: e_base, .. },
    ) = (extract_type(kb, a), extract_type(kb, e))
    else {
        return false;
    };
    if a_base != e_base {
        return false;
    }
    match (
        extract_effect_resource_sym(kb, a),
        extract_effect_resource_sym(kb, e),
    ) {
        (Some(ar), Some(er)) => ar == er || place_map.get(&ar) == Some(&er),
        _ => false,
    }
}

/// WI-705: reject a call whose SIGNATURE — the op's own effect row, or any of its
/// arrow / `Function`-typed param rows — an instantiation has made UNINHABITABLE:
/// present AND absent the same label (`{X, -X}`, the WI-328 piece-d
/// self-contradictory shape). Runs AFTER the argument-unification loops, so `subst`
/// carries the FULL instantiation — explicit `[E = {…}]` args AND argument/context
/// inference alike.
///
/// This is the SIGNATURE-altitude generalization of the WI-700 reject that lived
/// inside [`validate_callback_effect_row`]: that one fired only for an eta'd
/// OP-REF callback arg (a lambda arg, or a param with no arg at all, bailed at the
/// var-ref extraction) and only inspected the ONE callback param being validated.
/// Two shapes slipped through it: (a) the op's OWN row (`g[E]() effects {E, -X}`
/// called `g[E = {X}]()` — no callback param to inspect), and (b) a lambda callback
/// with a self-contradictory instantiated declared row. Being actual-agnostic and
/// covering the own-row plus every param row, this subsumes the WI-700 reject (now
/// removed) — including the case where inference (not an explicit `[…]`) binds the
/// offending row param, which the old per-arg check caught because it too ran after
/// unification. Placed before [`validate_callback_effect_row`] so that function may
/// assume an inhabitable declared row and own only actual-vs-declared conformance.
///
/// Gated on at least one op type param actually BOUND in `subst`: an uninstantiated
/// signature carries its rows as declared (a literal `{X, -X}` is a load-time
/// concern, not this call-site one), and only binding a row tail can newly make a
/// row uninhabitable. So the check is a no-op for a call that instantiates nothing.
///
/// KNOWN LIMITATION (not a WI-700 regression — the old check never saw these
/// either): a contradiction in a RETURN-position arrow row, or in the inner row of a
/// nested/curried arrow param, is not decomposed here; only the op's own row and the
/// OUTER row of each directly arrow-typed param are checked.
///
/// `eliminated` holds the parameter types this call's projection elimination rewrote
/// (WI-20260929-0RP29): a row is read as the call reads it, so `@ {EffP, -s.E}` over a stream
/// whose row is `{R}` or `{Error[Foo]}` is `{EffP, -R}` / `{EffP, -Error[Foo]}` here. Read as
/// declared, `-s.E` was an atom that denied nothing, and `each[EffP = {R}](s, f)` — the row
/// `{R, -R}` — loaded where its written twin was refused (MEASURED).
pub(super) fn check_signature_self_contradiction(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    op: &OperationInfoFull,
    eliminated: &HashMap<Symbol, Value>,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    let any_param_bound = op.type_params.iter().any(|(_, v)| {
        let vt = type_param_var_term(kb, *v);
        resolved_var(kb, &walk_view(kb, subst, &TermIdView(vt))).is_none()
    });
    // A projection the call eliminated instantiates a row as a bound type parameter does: `g: …
    // @ {Error[Foo], -s.E}` over a stream raising `Error[Foo]` is `{Error[Foo], -Error[Foo]}`
    // at this call, in an operation that declares no type parameter at all.
    if !any_param_bound && eliminated.is_empty() {
        return Ok(());
    }

    // (a) the op's OWN declared effect row. `op.effects` is a flat list of atoms /
    // written-row wrappers; decompose each RAW (resolving row params through
    // `subst`) and ACCUMULATE present/absent across the whole list — a clash may
    // span two elements (`[{E}, -X]`) as well as one wrapper (`{E, -X}`). A
    // non-decomposable element (malformed) contributes nothing and is reported by
    // its own diagnostic path; it must not mask or fabricate a clash here.
    let mut present: Vec<Value> = Vec::new();
    let mut tails: Vec<TermId> = Vec::new();
    let mut absent: Vec<Value> = Vec::new();
    for e in &op.effects {
        if let Some((p, t, a)) = decompose_effect_row_raw(kb, subst, e) {
            present.extend(p);
            tails.extend(t);
            absent.extend(a);
        }
    }
    if let Some(err) = uninhabitable_row_error(
        kb,
        subst,
        &present,
        &tails,
        &absent,
        &op.effects,
        fn_sym,
        None,
        span,
    ) {
        return Err(err);
    }

    // (b) each arrow / `Function`-typed PARAM's declared effect row (after subst).
    // `arrow_parts` gates a non-callable param cheaply; a param row is a single
    // self-contained expression, so its clash is within the one decomposition.
    for (param_sym, param_type) in &op.params {
        let param_type = eliminated.get(param_sym).unwrap_or(param_type);
        let Some((_, _, Some(eff))) = arrow_parts(kb, param_type) else {
            continue;
        };
        let row = canonical_effects_row(kb, &eff);
        let Some((p, t, a)) = decompose_effect_row_raw(kb, subst, &row) else {
            continue;
        };
        if let Some(err) = uninhabitable_row_error(
            kb,
            subst,
            &p,
            &t,
            &a,
            std::slice::from_ref(&row),
            fn_sym,
            Some(*param_sym),
            span,
        ) {
            return Err(err);
        }
    }
    Ok(())
}

/// The WI-705 uninhabitability test for one decomposed row (or the accumulated
/// present/absent of the op's own multi-element row). Returns the diagnostic iff
/// some label is present AND absent AND UNCONDITIONALLY present — a `guarded(X, g)`
/// atom decomposes to a conservative present `X` ([`decompose_effect_row_raw`],
/// WI-478), but it is only CONDITIONALLY present (WI-067 discharge may refute `g`
/// and drop it), so a guarded present that clashes with `-X` is NOT a hard
/// contradiction: defer to discharge rather than reject a row that may be
/// inhabitable. The guarded re-walk (`rows` are the source rows to re-scan) runs
/// only once a candidate clash exists — rare, since it needs an absent label — so
/// the common no-lacks path pays nothing beyond the cheap present/absent scan.
fn uninhabitable_row_error(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    present: &[Value],
    tails: &[TermId],
    absent: &[Value],
    rows: &[Value],
    fn_sym: Symbol,
    param: Option<Symbol>,
    span: Option<Span>,
) -> Option<TypeError> {
    let clash = uninhabitable_row_clash(kb, subst, present, tails, absent, rows)?;
    Some(signature_self_contradiction_error(
        kb, fn_sym, param, &clash, span,
    ))
}

/// WI-705's verdict WITHOUT its diagnostic — what a row unconditionally contradicts in its
/// own absences, or `None`: the row variable it holds and lacks whole (`{R, -R}`, user
/// decision 2026-10-01), else the denied label it presents — an absence over a row variable
/// denying the labels of the row that variable is bound to ([`lacked_parts`]).
///
/// Split out by WI-20260825-CBRSW so the LOAD-time twin
/// ([`check_declared_row_contradiction`]) asks the same question the call-site check
/// asks, rather than re-deriving the guarded-deferral rule a second time. The two
/// RENDER differently — a load error names a declaration, a `TypeError` names a call —
/// but "is this row uninhabitable" is one decision and lives here.
pub(super) fn uninhabitable_row_clash(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    present: &[Value],
    tails: &[TermId],
    absent: &[Value],
    rows: &[Value],
) -> Option<Value> {
    // A row variable held and lacked: nothing guards a variable.
    if let Some(var) = row_holds_a_variable_it_lacks(kb, subst, tails, absent) {
        return Some(Value::term(var));
    }
    // Cheap pre-check: is any present label also absent at all? (Almost always no —
    // a row needs a `-X` lacks-constraint to clash.) Bail before the guarded walk.
    row_self_contradiction(kb, subst, present, absent)?;
    let (absent, _) = lacked_parts(kb, subst, absent);
    let absent = absent.as_slice();
    // A candidate clash exists. Gather the dischargeable (guarded) labels — each
    // cancels ONE present occurrence of that label (a `guarded(X,g)` atom decomposes
    // to a present `X`, WI-478). A label is a genuine contradiction only if it is
    // present AND absent AND has an UNCONDITIONAL occurrence, i.e. it appears in
    // `present` more times than in `guarded` (so a row carrying both `X :- g` and a
    // literal `X` alongside `-X` still rejects on the literal). Multiset-counted so a
    // label that is only ever guarded (`{X :- g, -X}`) defers to WI-067 discharge.
    let mut guarded: Vec<Value> = Vec::new();
    for r in rows {
        for (label, _guard) in collect_guarded_atoms(kb, subst, r) {
            guarded.push(label);
        }
    }
    // WI-20260825-CBRSW: counted with the same DIRECTIONAL verdict the pre-check used
    // ([`label_violates_absence`]), not with equality. Counting by equality here would
    // have made the pre-check's wider reading unreachable — a `Permission[GptModel]`
    // that violates `-Permission[Model]` is not EQUAL to it, so both counts came out 0
    // and `find` returned `None`, i.e. the pre-check found the clash and this line
    // dropped it. The guarded side is counted the same way, so a `Permission[GptModel]
    // :- g` still defers to WI-067 discharge exactly as a literal one does.
    fn count(kb: &mut KnowledgeBase, subst: &Substitution, hay: &[Value], needle: &Value) -> usize {
        hay.iter()
            .filter(|h| label_violates_absence(kb, subst, h, needle))
            .count()
    }
    let clash_idx = absent
        .iter()
        .position(|a| count(kb, subst, present, a) > count(kb, subst, &guarded, a))?;
    Some(absent[clash_idx].clone())
}

/// The WI-705 diagnostic: an instantiation (explicit `[E = {…}]` or inferred) made a
/// signature row admit AND lack `clash`. `param = Some(_)` names a callback PARAM row
/// (context `OperationArgument`, wording shared with the removed WI-700 reject so its
/// `shield`/`Outside`/`lack` assertions still hold); `param = None` names the op's OWN
/// effect row (context `OperationEffects`).
fn signature_self_contradiction_error(
    kb: &KnowledgeBase,
    fn_sym: Symbol,
    param: Option<Symbol>,
    clash: &Value,
    span: Option<Span>,
) -> TypeError {
    let label = type_display_name_value(kb, clash);
    let op_qn = kb.qualified_name_of(fn_sym);
    match param {
        Some(param_sym) => TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::OperationArgument {
                op_name: fn_sym,
                param: param_sym,
            },
            expected: format!(
                "callback parameter `{}` of `{}` to have a consistent effect row",
                kb.local_name_of(param_sym),
                op_qn,
            ),
            actual: format!(
                "its instantiation makes it both admit and lack `{label}` \
                 (violates its `-{label}` lacks-constraint)",
            ),
        },
        None => TypeError::Other {
            site: TypeError::here(),
            span,
            context: TypeErrorContext::OperationEffects { op_name: fn_sym },
            expected: format!("operation `{op_qn}` to have a consistent effect row"),
            actual: format!(
                "its instantiation makes its effect row both admit and lack `{label}` \
                 (violates its `-{label}` lacks-constraint)",
            ),
        },
    }
}

/// WI-440 — the `-Modify[binder]` CHECKING direction: validate a callback
/// argument's effect row against the declared callback parameter's row,
/// aligning the two binder spaces positionally. The declared row's labels
/// name the callback's registered `CallbackParam` places (`<op>.f.x`, the
/// WI-341 binder→place resolution); the ACTUAL argument's row names its own
/// places — for an eta'd operation, that op's OWN param places (`<pred>.c`);
/// for a LAMBDA, its top-level binder symbols (`lambda (c) -> …`, the WI-550
/// gensym'd identity its body effects reference) — param i of one corresponds
/// to param i of the other (`arg_places` order / binder order).
///
/// For each PRESENT label of the actual row:
///   * covered by a declared PRESENT label (mod alignment) → ok;
///   * matching a declared ABSENT label (mod alignment) → REJECT — the
///     lacks-constraint violation (`Modify[c]` against `-Modify[x]`);
///   * otherwise: declared row OPEN — a tail of it still flexible — → absorbed, unless every
///     flexible tail lacks it (a write to the callback's own parameter, which no row variable
///     takes) → REJECT whatever the tails are bound to later; NOT OPEN →
///     REJECT — an effect the declared row does not admit, which would escape the
///     WI-352/353 boundary propagation (that derives from the DECLARED callback row,
///     not from the argument actually passed). A RIGID tail opens nothing: it is the
///     enclosing operation's own row and admits itself only ([`rigid_row_tails`]).
///
/// An absence over a ROW (`-R`, `-s.E`; user decisions 2026-10-01) is judged before the
/// labels, for every actual row — open or carrying absences of its own included, since its own
/// absences are what can state it ([`row_unshown_outside_lacked`]).
///
/// A ROW VARIABLE of the actual row is judged too, under a declared row that is NOT OPEN once σ
/// is applied: a rigid one (the enclosing operation's own row) is admitted where the declared
/// row holds that variable itself, and nowhere else. Under a declared row still open it is
/// unification's, and a label is refused there only where every flexible tail lacks it.
///
/// Conservative skips (return `None`, no check): a non-arrow/`Function`
/// declared or actual type, a missing effects child, a row that fails to decompose.
/// VALIDATION-only: `subst` is read (label walking / bound row-tail resolution) and never
/// extended — inference stays with the `unify_types` pass that precedes this check.
///
/// EVERY CALLBACK, HOWEVER IT IS WRITTEN (WI-20260929-0RP29). The places a label of the row
/// may name are the ones the argument's TYPE records as its own ([`arrow_own_binders`]): a
/// lambda's binders and an operation's parameters, wherever the value came through — a `let`,
/// a tuple's component, a pattern, a list's element. A label naming one is read at its
/// position, and one naming a callback parameter's place says its position itself; any other
/// label is read as it stands — one naming a value in scope names that value. A label left
/// naming a binder out of scope that the type does not record is refused where the declared
/// row speaks of a binder in the same effect ([`unplaced_binder`]). Nothing is passed over.
///
/// WI-706 closed the LAMBDA gap: a non-eta argument no longer bails. A lambda's inferred row
/// rides its arrow type (`arrow_parts(actual)`, built from the body's effects by the
/// `LambdaBody` frame), and its top-level binder slots, which the arrow records, align to the
/// declared places exactly as an op's parameters do. So
/// `shield[EffP = {}](lambda () -> poke())` — a lambda whose body incurs `{Outside}` —
/// is now REJECTED against the `-Outside` slot, agreeing with the eta twin `…(poke)`.
/// (The *self-contradiction* half — a lambda whose DECLARED param row is uninhabitable
/// after instantiation — is closed one altitude up by [`check_signature_self_contradiction`],
/// WI-705; this owns the actual-vs-declared conformance for the lambda BODY.)
///
/// An un-flattenable lambda parameter (a `_`, a `Cons(h, t)` destructure, or a nested
/// tuple) yields a `None` place slot: it stays position-aligned to the declared param
/// but contributes no place-map entry, so a PLACE-CARRYING actual label over one of its
/// parts cannot be matched to a declared label by alignment. Where the declared row speaks
/// of a binder in the same effect, such a label is refused as a binder at no position the
/// type records ([`unplaced_binder`]); otherwise it is handled by the same absent/closed
/// checks as any other — absorbed by an open declared tail (a row-polymorphic row) that does
/// not lack it, or rejected on a closed row. A PLACE-INDEPENDENT label (`Outside` / `External`, the WI-698
/// motivation) needs no alignment and is always checked precisely, so a place-free escape
/// through a destructure lambda is caught — which the prior whole-lambda skip missed.
pub(super) fn validate_callback_effect_row(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    fn_sym: Symbol,
    param_sym: Symbol,
    declared: &Value,
    arg_occ: &Rc<NodeOccurrence>,
    actual: &Value,
    span: Option<Span>,
) -> Option<TypeError> {
    let at = CallbackAt::Parameter {
        op: fn_sym,
        param: param_sym,
        occ: arg_occ,
        env,
    };
    callback_row_error(kb, subst, &at, declared, actual, span)
}

/// [`validate_callback_effect_row`]'s verdict for a callback standing `at` any position: the
/// callback `actual` against the declared arrow `declared`.
pub(super) fn callback_row_error(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    at: &CallbackAt<'_>,
    declared: &Value,
    actual: &Value,
    span: Option<Span>,
) -> Option<TypeError> {
    // Cheap head gate before `arrow_parts` (which interns its child keys on
    // every call): most arguments land in non-callable param slots.
    if !type_head_is_callable(kb, declared) {
        return None;
    }
    let subject = |kb: &KnowledgeBase| at.subject(kb);
    // WI-705 (was WI-700): the self-contradictory-instantiation reject moved OUT of
    // here to the SIGNATURE-altitude `check_signature_self_contradiction` (run after
    // the arg-unify loops, before this per-arg validation) — actual-agnostic,
    // covering every callback shape plus the op's OWN row, over the FULL instantiation
    // (explicit + inferred). So by the time control reaches here the declared row is
    // guaranteed inhabitable, and this function owns only actual-vs-declared
    // CONFORMANCE. Decompose the declared row via the FILTERING wrapper (restored from
    // WI-700's raw read): a self-contradictory row can no longer arrive, so the
    // filter's `None` now means only a genuinely malformed row — a conservative skip,
    // matching the other conformance skips below.
    let (_, _, decl_eff) = arrow_parts(kb, declared)?;
    let decl_eff = decl_eff?;
    let decl_row = canonical_effects_row(kb, &decl_eff);
    let (e_present, e_tails, e_absent) = decompose_effect_row(kb, subst, &decl_row)?;
    // The ACTUAL callback's row. WI-700 eta-lifts a nullary op ref so its declared
    // row is present here (an arrow) instead of collapsed to its return type.
    let (_, _, act_eff) = arrow_parts(kb, actual)?;
    let act_eff = act_eff?;
    let act_row = canonical_effects_row(kb, &act_eff);
    let (a_present, a_tails, a_absent) = decompose_effect_row(kb, subst, &act_row)?;
    // WI-20260929-0RP29 (user decisions, 2026-10-01) — an absence over a ROW VARIABLE (`-R`)
    // denies that row whole, not a label. A callback holding the variable itself violates it
    // (`@ {R}` against `-R`, `-s.E` over `{Error[Foo], R}`). Beside a RIGID one — the enclosing
    // operation's own row, unknown here — neither a label nor another rigid row variable can be
    // shown outside it, and is refused, unless the callback's own row lacks it (`@ {Q, -R}`,
    // which holds the callback's own callers to it). Read as a label, `-R` matched none and
    // admitted anything.
    let e_lacked = lacked_rows(kb, subst, &e_absent);
    let (e_absent, _) = lacked_parts(kb, subst, &e_absent);
    let held = a_tails
        .iter()
        .map(|t| walk_type(kb, subst, *t))
        .find(|t| e_lacked.vars.contains(t))
        .map(Value::term)
        .or_else(|| {
            // The unwritten row itself, which a row holds as the projection that names it.
            a_present
                .iter()
                .find(|l| {
                    e_lacked
                        .neutrals
                        .iter()
                        .any(|n| resolved_labels_equal(kb, subst, l, n))
                })
                .cloned()
        });
    if let Some(held) = held {
        let held = type_display_name_value(kb, &held);
        return Some(TypeError::Other {
            site: TypeError::here(),
            span,
            context: at.context(),
            expected: format!(
                "callback for {} to lack the row `{held}` (its `-…` \
                 lacks-constraint)",
                at.slot(kb),
            ),
            actual: format!("{} raises the row `{held}` itself", subject(kb)),
        });
    }
    let a_lacked = lacked_rows(kb, subst, &a_absent);
    if let Some(rv) =
        row_unshown_outside_lacked(kb, subst, &a_present, &a_tails, &e_lacked, &a_lacked)
    {
        let row = type_display_name_value(kb, &rv);
        let what = match a_present
            .iter()
            .find(|l| !resolved_labels_equal(kb, subst, l, &rv))
        {
            Some(la) => format!("declares `{}`", type_display_name_value(kb, la)),
            None => {
                let q = rigid_row_tails(kb, subst, &a_tails)
                    .into_iter()
                    .find(|t| !views_structurally_equal(kb, &Value::term(*t), &rv))
                    .map(|t| type_display_name_value(kb, &Value::term(t)))
                    .unwrap_or_default();
                format!("raises the row `{q}`")
            }
        };
        return Some(TypeError::Other {
            site: TypeError::here(),
            span,
            context: at.context(),
            expected: format!(
                "callback for {} to lack the row `{row}` (its `-…` \
                 lacks-constraint), which is the enclosing operation's own and unknown here",
                at.slot(kb),
            ),
            actual: format!(
                "{} {what}, which cannot be shown outside that row — a callback typed by the \
                 enclosing operation states it on its own row (`@ {{…, -{}}}`)",
                subject(kb),
                row.trim_start_matches('?'),
            ),
        });
    }
    // A PURE actual row conforms to any (consistent) declared row. What the row LACKS is no
    // effect: its absences bear on the row-absence half above only.
    if a_present.is_empty() && a_tails.is_empty() {
        return None;
    }
    // A ROW VARIABLE OF THE ACTUAL UNDER A DECLARED ROW THAT IS NOT OPEN once σ is applied — by
    // a bracket, by an argument that bound its row parameter, or by a projection off a receiver
    // that says its row. A RIGID one is the enclosing operation's own row, unknown here: it
    // cannot be shown empty, nor inside another such row, so the declared row admits it only
    // where it holds that very variable. A flexible one closes with the row, and under a
    // declared row still open the variable is unification's. The label checks below used to be
    // skipped for every actual row holding a variable or an absence, and a callable's row is
    // read by nothing else: `two(pure1, g)` over `g: … @ {Q}` — `pure1` closes the shared row —
    // raised out of a `main` typed pure, where `two(g, pure1)` was refused; so did a callback
    // typed `@ {Error[Foo], -R}`, the very spelling the `-R` refusal asks for (MEASURED).
    //
    // A DECLARED ROW WHOSE TAILS ARE ALL RIGID IS NOT OPEN (WI-20261013-450KA). It was read as
    // one — any tail absorbed any label — and this check is the only reader of the row where
    // the argument's type is not yet determined (a `let`-held lambda of two parameters carries
    // its parameter list as a variable): `run[EffP = {R}](q, lambda (k) -> Error.raise("boom"))`
    // inside `use[R](…) effects {R}` loaded, and a `go` typed pure raised; `put(k, 5)` there
    // wrote the cell (MEASURED). Where the type is determined the whole-type relation runs
    // after this and refuses what a rigid tail cannot take, so the verdict turned on the
    // spelling.
    let e_rigid = rigid_row_tails(kb, subst, &e_tails);
    let e_open = row_is_open(kb, subst, &e_tails);
    // What the two refusals of a row that is not open call it — built where one is made, so an
    // admitted callback allocates nothing.
    let not_open_row = |kb: &KnowledgeBase| -> (String, &'static str) {
        if e_rigid.is_empty() {
            return ("a closed row".to_string(), "the closed row");
        }
        let own = e_rigid
            .iter()
            .map(|t| format!("`{}`", type_display_name_value(kb, &Value::term(*t))))
            .collect::<Vec<_>>()
            .join(", ");
        let admits = if e_rigid.len() == 1 {
            "the enclosing operation's own row, which admits only itself"
        } else {
            "the enclosing operation's own rows, which admit only themselves"
        };
        (format!("a row closed but for {own}, {admits}"), "that row")
    };
    if !e_open {
        let rigid = rigid_row_tails(kb, subst, &a_tails)
            .into_iter()
            .find(|t| !e_rigid.contains(t));
        if let Some(q) = rigid {
            let row = type_display_name_value(kb, &Value::term(q));
            let (row_kind, the_row) = not_open_row(kb);
            return Some(TypeError::Other {
                site: TypeError::here(),
                span,
                context: at.context(),
                expected: format!(
                    "callback effects admitted by {} ({row_kind})",
                    at.slot(kb),
                ),
                actual: format!(
                    "{} raises the row `{row}`, the enclosing operation's own and unknown here, \
                     which {the_row} does not admit",
                    subject(kb),
                ),
            });
        }
    }
    // The callback's OWN BINDERS by position, as its type records them ([`arrow_own_binders`])
    // — what a label of its row may name, aligned below to the declared slot's places. `None`
    // for a type that records none, whose row names none of its own, and its row is judged all
    // the same. The whole check used to return
    // for an argument whose expression said no binders, so `Strm.each(s, h.f)` passed a
    // callback raising its own stream's row where `let g = h.f` then `Strm.each(s, g)` was
    // refused, and `each2[EffP = {}](h.f)` passed one raising a label the row denies
    // (MEASURED) — the verdict turned on how the callback was written (WI-20260929-0RP29).
    // Read here, below the pure row's return: a row that names nothing needs no places.
    let actual_places = arrow_own_binders(kb, actual);
    // WI-706: the actual callback's argument places, aligned to the declared places
    // positionally. An eta'd op contributes its `arg_places` (all real); a lambda contributes
    // its top-level binder slots (`None` for a `_`/literal position, which occupies a slot so
    // arity stays aligned but names nothing an effect place could reference).
    let declared_places: SmallVec<[Symbol; 4]> = at.declared_places(kb, declared);
    // Positional alignment is meaningful only for EQUAL arities — a mismatch
    // (which the generic arg validation rejects on the param type) must not
    // silently truncate the map and mis-align the surviving places.
    //
    // WI-1084 — EXCEPT WHEN THERE ARE NO DECLARED PLACES AND NOTHING NEEDS ONE, which is a
    // real population rather than a corner: a `Function[A, B, E]` parameter registers NO
    // argument places (it names no binders — its `A` is one argument's data type), so this
    // bail discarded the row check ENTIRELY for every `Function`-typed callback slot. That
    // is one of the two levels behind the measured leak `operation bang[A](x: A) -> A
    // effects {Error[T = String]}` reaching a slot declaring `E = {}` and RAISING at
    // runtime out of a `use_it() -> Int64` that declares no effects at all.
    //
    // THE MAP IS ONLY EVER CONSULTED FOR A BINDER-RELATIVE LABEL — `labels_match_aligned`
    // tries structural equality FIRST and reaches `place_map` only for an applied effect
    // whose resource is a place (`Modify[x]`). So when the actual's present labels are all
    // place-FREE there is nothing to align and the empty map costs nothing; `{Error}` versus
    // `{}` is decidable without knowing any correspondence. When the actual DOES name one of
    // its own places, the bail stands unchanged — a `Function` slot cannot express a
    // binder-relative effect, so there is no correspondence to establish and refusing on an
    // absent one would be inventing a verdict rather than reaching it.
    //
    // ONLY AN ACTUAL THAT HAS PLACES CAN DISAGREE IN ARITY (WI-20260929-0RP29). The bail used
    // to count a callback held in a variable that is no callable place — a `let`-, pattern- or
    // lambda-bound name, a `Function[…]`-typed parameter, a `const` — as one with NO places,
    // which "disagrees" with every slot declaring one: `let g = mk()` then `two(inc, g)`, and
    // the stdlib's own `List.mapElems[EffP = {}]([1, 2], g)`, passed a raising callback into a
    // closed row and a pure `main` died, where `two(inc, mk())` was refused (MEASURED).
    //
    // AND A SLOT THAT NAMES NO BINDERS (a `Function[…]`) DROPS NO LABEL BUT THE ONE IT CANNOT
    // JUDGE. A label naming one of the callback's own binders has no correspondence here, and
    // only where the declared row speaks of a place in the same effect (`Modify[c]`, `-Modify[c]`)
    // does admitting or denying it turn on one — that label alone is passed over below
    // (`unaligned_own`). Everything else is judged: the bail used to return for the whole row
    // as soon as the callback named a binder, so `eachF[E = {}](c, g)` passed a `let`-bound
    // lambda that wrote its binder AND raised `Error[Foo]` beside it, out of a pure `main`
    // (MEASURED: review 9 — reachable for every lambda once a `let` recorded its places).
    let mut unaligned_own: SmallVec<[Symbol; 4]> = SmallVec::new();
    if let Some(places) = &actual_places {
        if places.len() != declared_places.len() {
            if !declared_places.is_empty() {
                return None;
            }
            unaligned_own.extend(places.iter().flatten().copied());
        }
    }
    let place_map: HashMap<Symbol, Symbol> = actual_places
        .iter()
        .flat_map(|places| places.iter().zip(declared_places.iter().copied()))
        .filter_map(|(a, e)| a.map(|a| (a, e)))
        .collect();
    // WI-20260908-9WVT7 — RESOLVE EACH LABEL THROUGH σ BEFORE COMPARING IT.
    // `labels_match_aligned` decides by structural equality after
    // `walk_value_to_resolved`, which chases a TOP-LEVEL variable chain and does NOT
    // descend into an `Fn`'s arguments. So a declared `Error[T = ?P]` was compared
    // UNRESOLVED against an actual `Error[T = Boom]` and reported as "a closed row …
    // does not admit" — even though argument unification had already bound
    // `?P := Boom` (measured by instrumenting the comparison: the label's `T` child
    // chased to the actual's `Boom` TermId while the label itself did not). Not
    // `Error`-specific: any parameterized label whose argument is a call-site-bound
    // type parameter was affected, and `Permission[C]` is the second witness.
    //
    // ALL THREE LISTS, and `e_absent` is not optional. It feeds the SAME comparator
    // below, so resolving only the present ones would leave the `-Label[Arg]`
    // lacks-constraint reject dead exactly when the denied label's argument resolves
    // through σ — including WI-CBRSW's `-Permission[X]`, whose whole purpose is to
    // deny privilege escalation. It also keeps the reject's message coherent: `viol`
    // and `la` are printed in one sentence and would otherwise be two spellings of
    // one σ.
    //
    // PLACED HERE, BELOW THE BAILS, NOT AT EACH `decompose_effect_row`. Three `?`
    // exits and the pure-actual early return sit above, and `walk_type_deep_value`
    // reaches `TermStore::alloc`, which increments a refcount on a hash-cons HIT that
    // nothing here releases. MEASURED over stdlib + three example corpora: of the
    // 31 / 19 / 80 / 19 invocations that reached the old (higher) site, ZERO reached
    // this loop — every one left at the pure-actual bail, so the walk was pure cost
    // and pure leak. `walk_type_deep_value` and not its grounding sibling
    // `resolve_type_deep_value`: this is a CHECK, so it propagates σ and must not
    // δ-ground a concrete-subject projection on the way.
    let e_present: Vec<Value> = e_present
        .iter()
        .map(|l| walk_type_deep_value(kb, subst, l))
        .collect();
    let e_absent: Vec<Value> = e_absent
        .iter()
        .map(|l| walk_type_deep_value(kb, subst, l))
        .collect();
    let a_present: Vec<Value> = a_present
        .iter()
        .map(|l| walk_type_deep_value(kb, subst, l))
        .collect();
    // A GUARDED ATOM OF THE DECLARED ROW ADMITS NO LABEL OF THE CALLBACK'S (proposal 048,
    // "Lattice of guarded rows": `{E} <: {E :- g}` holds only where `g` is entailed, and an
    // undecided entailment refuses). The decomposition reads `E :- g` as `E`, conservatively
    // present: right for what the slot charges where the callback is applied, wrong for what
    // it admits. A slot `@ {Error[Foo] :- eq(x, 0)}` promises its operation that the callback
    // raises only at `x = 0`, the operation's own row is checked on that promise, and nothing
    // here shows a callback keeps it: `runG(lambda (x) -> 7 / k, 5)` loaded and raised out of a
    // `main` declaring no `Error` (MEASURED, WI-20260908-9WVT7), and so did an unguarded
    // callback in the same slot. The guarded labels leave the admitting list one occurrence
    // per atom, so an unguarded twin beside one (`{E, E :- g}`) still admits, and a callback
    // label only a guarded atom would admit is refused by name below.
    let e_guarded: Vec<Value> = collect_guarded_atoms(kb, subst, &decl_row)
        .into_iter()
        .map(|(label, _)| walk_type_deep_value(kb, subst, &label))
        .collect();
    let mut e_admitting = e_present.clone();
    for g in &e_guarded {
        if let Some(pos) = e_admitting
            .iter()
            .position(|e| views_structurally_equal(kb, e, g))
        {
            e_admitting.remove(pos);
        }
    }
    // A label naming no parameter the callback's type records is compared as it stands.
    let open_lacks = if e_open {
        open_tail_lacks(kb, subst, &e_tails)
    } else {
        None
    };
    for la in &a_present {
        // A denial wins over an atom that admits the label: `@ {Error, -Error[Wide]}` refuses a
        // callback raising `Narrow`, which the bare `Error` alone admits.
        let denied = e_absent
            .iter()
            .find(|le| labels_match_aligned(kb, subst, &place_map, la, le));
        if denied.is_none()
            && e_admitting
                .iter()
                .any(|le| labels_match_aligned(kb, subst, &place_map, la, le))
        {
            continue;
        }
        if let Some(viol) = denied {
            return Some(TypeError::Other {
                site: TypeError::here(),
                span,
                context: at.context(),
                expected: format!(
                    "callback for {} to lack `{}` (its `-…` lacks-constraint)",
                    at.slot(kb),
                    type_display_name_value(kb, viol),
                ),
                // WI-706: the diagnostic subject — the offending op by name, or "the
                // lambda argument". Built here (only on the reject path), so the clean
                // typing pass allocates nothing.
                actual: format!(
                    "{} declares `{}` on the corresponding parameter",
                    subject(kb),
                    type_display_name_value(kb, la),
                ),
            });
        }
        // Admitted only by a guarded atom of the declared row (see `e_guarded` above).
        if let Some(guarded) = e_guarded
            .iter()
            .find(|le| labels_match_aligned(kb, subst, &place_map, la, le))
        {
            return Some(TypeError::Other {
                site: TypeError::here(),
                span,
                context: at.context(),
                expected: format!(
                    "callback effects admitted by {}, whose row holds `{}` \
                     only under a guard",
                    at.slot(kb),
                    type_display_name_value(kb, guarded),
                ),
                actual: format!(
                    "{} declares `{}`, and nothing shows it raises that only where the guard \
                     holds; a slot that writes the label unguarded admits it",
                    subject(kb),
                    type_display_name_value(kb, la),
                ),
            });
        }
        // One of the callback's own binders at a slot naming none, where the declared row speaks
        // of a place in the same effect: which place the binder receives is nobody's to say, so
        // the row neither admits it nor shows it absent. Refused, naming the spelling that can
        // say it: `eachF[E = {Modify[c]}](c, g)` over a `g` writing its argument is right only if
        // `eachF` applies `g` to `c`, and the same slot admitted `onOther`, applying it to `o`
        // (MEASURED: review 9 — the bail passed both).
        if let Some(own) =
            extract_effect_resource_sym(kb, la).filter(|place| unaligned_own.contains(place))
        {
            if e_present.iter().chain(e_absent.iter()).any(|le| {
                extract_effect_resource_sym(kb, le).is_some() && same_effect_sort(kb, la, le)
            }) {
                return Some(TypeError::Other {
                    site: TypeError::here(),
                    span,
                    context: at.context(),
                    expected: format!(
                        "callback effects admitted by {} — {}, so its row cannot say which value \
                         the callback is given",
                        at.slot(kb),
                        at.no_place_for_own_parameter().0,
                    ),
                    actual: format!(
                        "{} declares `{}` on its own parameter `{}`{}",
                        subject(kb),
                        type_display_name_value(kb, la),
                        kb.local_name_of(own),
                        at.no_place_for_own_parameter().1,
                    ),
                });
            }
        }
        // A LABEL THAT NAMES A VALUE, AND NO DECLARED LABEL IS IT. A value in scope at the call
        // — a parameter of the enclosing operation, a local — is that value, compared above as
        // it stands: `run3[EffP = {}](c, mk(c))` over `mk(c) -> … @ {Modify[c]}` writes `c`,
        // which the row denies or does not admit, and a label naming a value used to be passed
        // over for every callback whose places are unknown (MEASURED: a pure operation wrote
        // the cell). One that names NOTHING in scope and no parameter the callback's type
        // records is a binder out of its scope — an enclosing lambda's, named by a lambda it
        // returned, or a part of a parameter the lambda destructures ([`unplaced_binder`]):
        // where the declared row speaks of one of ITS binders in the same effect, admitting
        // and denying both turn on a correspondence nobody states, and the call is refused for
        // that — not passed, and not refused for a row the callback might well satisfy.
        if let Some(binder) = at.env().and_then(|env| unplaced_binder(kb, env, &place_map, la)) {
            let speaks_of_a_binder = e_present.iter().chain(e_absent.iter()).any(|le| {
                extract_effect_resource_sym(kb, le)
                    .is_some_and(|e| declared_places.contains(&e))
                    && same_effect_sort(kb, la, le)
            });
            if speaks_of_a_binder {
                return Some(TypeError::Other {
                    site: TypeError::here(),
                    span,
                    context: at.context(),
                    expected: format!(
                        "a callback for {} whose row names values in \
                         scope and its own parameters",
                        at.slot(kb),
                    ),
                    actual: format!(
                        "{} declares `{}`, and `{}` is a binder out of scope here, which \
                         the callback's type does not record as a parameter of its own",
                        subject(kb),
                        type_display_name_value(kb, la),
                        kb.local_name_of(binder),
                    ),
                });
            }
        }
        if !e_open {
            let (row_kind, the_row) = not_open_row(kb);
            return Some(TypeError::Other {
                site: TypeError::here(),
                span,
                context: at.context(),
                expected: format!(
                    "callback effects admitted by {} ({row_kind})",
                    at.slot(kb),
                ),
                actual: format!(
                    "{} declares `{}`, which {the_row} does not admit",
                    subject(kb),
                    type_display_name_value(kb, la),
                ),
            });
        }
        // AN OPEN ROW WHOSE EVERY ROW VARIABLE LACKS THE LABEL DOES NOT ADMIT IT, whatever the
        // variable is bound to later. A row variable of the slot takes no label over the
        // callback's own parameter ([`callback_at_slot`] records it as lacked): the variable
        // stands outside the arrow, where the parameter names nothing. Read as open, the row
        // admitted it, and a construction checks its fields before its expectation binds the
        // sort's row parameter: `let b: Box[EB = {}] = box(g: lambda (z) -> put(z, 5))` over
        // `entity box(g: (z: Cell[V = Int64]) -> Int64 @ {EB})` loaded, and applying `b.g` wrote
        // the cell from an operation declaring nothing (MEASURED, WI-20261014-N2YEK).
        if open_lacks.as_ref().is_some_and(|lacks| {
            lacks.iter().all(|ls| {
                ls.iter()
                    .any(|l| labels_match_aligned(kb, subst, &place_map, la, l))
            })
        }) {
            // The callback's own parameter: one its type records.
            let own = extract_effect_resource_sym(kb, la)
                .filter(|place| place_map.contains_key(place) || unaligned_own.contains(place));
            let why = match own {
                Some(place) => format!(
                    " over its own parameter `{}`, which names nothing outside the callback's \
                     arrow, where the row variable stands",
                    kb.local_name_of(place),
                ),
                None => ", which the row variable lacks".to_string(),
            };
            return Some(TypeError::Other {
                site: TypeError::here(),
                span,
                context: at.context(),
                expected: format!(
                    "callback effects admitted by {} (a row variable, which may not take `{}`)",
                    at.slot(kb),
                    type_display_name_value(kb, la),
                ),
                actual: format!(
                    "{} declares `{}`{why}",
                    subject(kb),
                    type_display_name_value(kb, la),
                ),
            });
        }
    }
    None
}

/// What each flexible tail of a row lacks, read once for every label the row is asked of —
/// `None` where the row has no flexible tail or one of them lacks nothing, so takes any label.
fn open_tail_lacks(
    kb: &KnowledgeBase,
    subst: &Substitution,
    tails: &[TermId],
) -> Option<Vec<Vec<Value>>> {
    let mut out = Vec::new();
    for t in tails {
        let Term::Var(Var::Global(vid)) = kb.get_term(walk_type(kb, subst, *t)) else {
            continue;
        };
        let lacks = subst.lacks_of(*vid);
        if lacks.is_empty() {
            return None;
        }
        out.push(lacks);
    }
    (!out.is_empty()).then_some(out)
}


/// A CALLBACK'S ROW IS JUDGED WHEREVER THE CALLBACK STANDS, not only at an operation's callback
/// parameter. A pair holding a callable that is not ground is withheld from the whole-type
/// relation ([`validate_arg_against_param`]), and the row's own check ran at a callback parameter
/// alone, so a callback reached a closed row through an option's payload, a list's element, a
/// result, a tuple, an entity field, a function value's parameter or the `some(…)` an option's
/// slot wraps a bare one in, and a pure operation ran its effect: `run_opt(some(lambda () ->
/// put(r, 4)))` over `o: Option[T = () -> Int64 @ {}]`, `run_opt(lambda () -> put(r, 4))`, and
/// `holder(lambda () -> put(r, 5))` over `entity holder(f: () -> Int64 @ {})` wrote the cell
/// (MEASURED). Each arrow `declared` holds opposite an arrow of `actual` ([`map_held_arrows`]) is
/// judged as a callback parameter's is ([`callback_row_error`]): below the top always, and the
/// top where the site hands the value written there (`node`) — an operation's callback parameter
/// judges its own first, with its places and its scope ([`validate_callback_effect_row`]), and a
/// pair no value stands behind (a member's signature against its spec's, a result column) is no
/// callback passed.
pub(super) fn callback_rows_error(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    declared: &Value,
    actual: &Value,
    span: Option<Span>,
    context: &TypeErrorContext,
    node: Option<&Rc<NodeOccurrence>>,
) -> Option<TypeError> {
    let top = match node {
        Some(node) if type_head_is_callable(kb, declared) && type_head_is_callable(kb, actual) => {
            Some(CallbackAt::Top { context, node })
        }
        _ => None,
    };
    if let Some(at) = &top {
        if let Some(err) = callback_row_error(kb, subst, at, declared, actual, span) {
            return Some(err);
        }
    }
    let mut pairs: Vec<(Value, Value)> = Vec::new();
    nested_callable_pairs(kb, subst, declared, actual, false, &mut pairs);
    let at = CallbackAt::Nested { context };
    pairs
        .iter()
        .find_map(|(d, a)| callback_row_error(kb, subst, &at, d, a, span))
}

/// The arrows `declared` holds, each beside the arrow `actual` holds at the same position
/// ([`map_held_arrows`]). `top`: the pair itself too, where both are callables.
pub(super) fn nested_callable_pairs(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    declared: &Value,
    actual: &Value,
    top: bool,
    out: &mut Vec<(Value, Value)>,
) {
    map_held_arrows(kb, subst, declared, Some(actual), top, &mut |_, d, a| {
        if let Some(a) = a {
            out.push((d.clone(), a.clone()));
        }
        None
    });
}

/// THE POSITIONS A CALLBACK'S ROW IS READ AT IN A TYPE, one walk for every reader of them: the
/// check that holds a callback to its declared row ([`callback_rows_error`]), the slot the
/// call's argument loops unify an argument with and the pairs the call's row inference reads
/// ([`slot_at_argument_row`], [`infer_discharged_row_tails`]). Below an application of one sort
/// at each parameter it declares `Covariant` or no variance for — a value widens through the one
/// and must be the same at the other, so the callback's row is held to the declared one at both;
/// a tuple's component; an arrow's result. Not a contravariant or bivariant parameter, nor an
/// effect-row slot, which holds a row, nor an arrow's parameter.
///
/// `declared` rebuilt with each arrow it holds there replaced by what `f` answers for it — handed
/// the arrow `actual` holds at the same position, where `actual` is given, and asked of an arrow
/// after its own result — or kept; a position `actual` holds no counterpart for is not visited.
/// `top`: `declared` itself too. `None`: nothing replaced, so an unchanged type keeps its carrier.
///
/// Read through σ, and a variable is not read again inside its own binding: a σ bound around the
/// unifier's occurs check can hold a cycle, and the walk down the results would follow it for
/// ever (MEASURED, a stack overflow, while the unifier still admitted `A` a list of lists of
/// itself for `two[A, B](f: (x: A) -> B, g: (y: B) -> A)` given `lambda (x) -> [x]` twice).
pub(super) fn map_held_arrows(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    declared: &Value,
    actual: Option<&Value>,
    top: bool,
    f: &mut dyn FnMut(&mut KnowledgeBase, &Value, Option<&Value>) -> Option<Value>,
) -> Option<Value> {
    map_held_arrows_on(kb, subst, declared, actual, top, f, &mut SmallVec::new())
}

/// [`map_held_arrows`] below the variables `entered` names, on the path to `declared`.
fn map_held_arrows_on(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    declared: &Value,
    actual: Option<&Value>,
    top: bool,
    f: &mut dyn FnMut(&mut KnowledgeBase, &Value, Option<&Value>) -> Option<Value>,
    entered: &mut SmallVec<[VarId; 4]>,
) -> Option<Value> {
    let var = match resolved_var(kb, declared) {
        Some(vid) if entered.contains(&vid) => return None,
        Some(vid) => {
            entered.push(vid);
            Some(vid)
        }
        None => None,
    };
    let out = map_held_arrows_at(kb, subst, declared, actual, top, f, entered);
    if var.is_some() {
        entered.pop();
    }
    out
}

/// [`map_held_arrows`] at one position: `declared` against `actual`, read through σ.
fn map_held_arrows_at(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    declared: &Value,
    actual: Option<&Value>,
    top: bool,
    f: &mut dyn FnMut(&mut KnowledgeBase, &Value, Option<&Value>) -> Option<Value>,
    entered: &mut SmallVec<[VarId; 4]>,
) -> Option<Value> {
    let d = walk_view(kb, subst, declared);
    let a = actual.map(|a| walk_view(kb, subst, a));
    let (sp, owner) = site_of(&d);
    if type_head_is_callable(kb, &d) {
        if a.as_ref().is_some_and(|a| !type_head_is_callable(kb, a)) {
            return None;
        }
        let rebuilt = match arrow_parts(kb, &d) {
            Some((_, d_result, _)) => {
                let a_result = a.as_ref().and_then(|a| arrow_parts(kb, a)).map(|(_, r, _)| r);
                match (&a, &a_result) {
                    (Some(_), None) => None,
                    _ => map_held_arrows_on(kb, subst, &d_result, a_result.as_ref(), true, f, entered)
                        .and_then(|r| callable_with_result(kb, &d, &r)),
                }
            }
            None => None,
        };
        if !top {
            return rebuilt;
        }
        let node = rebuilt.clone().unwrap_or_else(|| d.clone());
        return f(kb, &node, a.as_ref()).or(rebuilt);
    }
    if let Some((d_base, d_bindings)) = nominal_head_parts(kb, &d) {
        let a_bindings = match &a {
            Some(a) => match nominal_head_parts(kb, a) {
                Some((a_base, a_bindings)) if same_sort_canonical(kb, d_base, a_base) => Some(a_bindings),
                _ => return None,
            },
            None => None,
        };
        let mut changed = false;
        let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(d_bindings.len());
        for (label, dv) in d_bindings {
            let short = short_name_of(kb.local_name_of(label)).to_owned();
            let held = !matches!(
                declared_variance(kb, d_base, label),
                Variance::Contravariant | Variance::Bivariant
            ) && !sort_param_is_effect_row(kb, d_base, &short);
            let av = match &a_bindings {
                Some(bs) => bs.iter().find(|(l, _)| same_label(kb, *l, label)).map(|(_, v)| v.clone()),
                None => Some(dv.clone()),
            };
            let mapped = match (held, &av, &a_bindings) {
                (true, Some(av), Some(_)) => map_held_arrows_on(kb, subst, &dv, Some(av), true, f, entered),
                (true, Some(_), None) => map_held_arrows_on(kb, subst, &dv, None, true, f, entered),
                _ => None,
            };
            changed |= mapped.is_some();
            out.push((label, mapped.unwrap_or(dv)));
        }
        return changed.then(|| {
            let base_ref = kb.make_sort_ref(d_base);
            parameterized_value(kb, base_ref, &out, sp, owner)
        });
    }
    if let TypeExtractor::NamedTuple(d_fields) = extract_type(kb, &d) {
        let a_fields = match &a {
            Some(a) => match extract_type(kb, a) {
                TypeExtractor::NamedTuple(fields) => Some(fields),
                _ => return None,
            },
            None => None,
        };
        let mut changed = false;
        let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(d_fields.len());
        for (name, dv) in d_fields {
            let mapped = match &a_fields {
                Some(fields) => match fields.iter().find(|(n, _)| *n == name) {
                    Some((_, av)) => map_held_arrows_on(kb, subst, &dv, Some(av), true, f, entered),
                    None => None,
                },
                None => map_held_arrows_on(kb, subst, &dv, None, true, f, entered),
            };
            changed |= mapped.is_some();
            out.push((name, mapped.unwrap_or(dv)));
        }
        return changed.then(|| named_tuple_value(kb, &out, sp, owner));
    }
    None
}

/// Where a callback stands whose row [`callback_row_error`] judges: what a refusal names it by,
/// and which places the declared row names the callback's own binders by.
pub(super) enum CallbackAt<'a> {
    /// An operation's callback parameter, with the places it registered and the argument written
    /// there.
    Parameter {
        op: Symbol,
        param: Symbol,
        occ: &'a Rc<NodeOccurrence>,
        env: &'a TypingEnv,
    },
    /// The arrow a site checks the value written there against: an entity field's, a collection
    /// element's, a function value's parameter, an option's payload a bare callback is wrapped
    /// in. Its row names the callback's binders by the parameters the arrow records.
    Top {
        context: &'a TypeErrorContext,
        node: &'a Rc<NodeOccurrence>,
    },
    /// An arrow a checked type holds below its top (an option's payload): no places there.
    Nested { context: &'a TypeErrorContext },
}

impl CallbackAt<'_> {
    fn context(&self) -> TypeErrorContext {
        match self {
            CallbackAt::Parameter { op, param, .. } => TypeErrorContext::OperationArgument {
                op_name: *op,
                param: *param,
            },
            CallbackAt::Top { context, .. } | CallbackAt::Nested { context } => (*context).clone(),
        }
    }

    /// The declared arrow, as a refusal names it: `parameter `f` of `m.apply``.
    fn slot(&self, kb: &KnowledgeBase) -> String {
        match self {
            CallbackAt::Parameter { op, param, .. } => format!(
                "parameter `{}` of `{}`",
                kb.local_name_of(*param),
                kb.qualified_name_of(*op)
            ),
            CallbackAt::Top { .. } => "the declared arrow".to_string(),
            CallbackAt::Nested { .. } => "an arrow inside the declared type".to_string(),
        }
    }

    /// The callback, as a refusal names it: an argument where it is one.
    fn subject(&self, kb: &KnowledgeBase) -> String {
        match self {
            CallbackAt::Parameter { occ, .. } => callback_actual_subject(kb, occ),
            CallbackAt::Top { context, node } => match context {
                TypeErrorContext::OperationArgument { .. } => callback_actual_subject(kb, node),
                _ => match node.as_expr() {
                    Some(Expr::Lambda { .. }) => "the lambda".to_string(),
                    _ if extract_var_ref_sym_node(node).is_some() => callback_actual_subject(kb, node),
                    _ => "the value".to_string(),
                },
            },
            CallbackAt::Nested { .. } => "a callback inside the value".to_string(),
        }
    }

    /// The declared arrow's own parameters by position, which its row names the callback's
    /// binders by: those its type records ([`declared_arrow_places`]), else a callback
    /// parameter's registered places.
    fn declared_places(&self, kb: &mut KnowledgeBase, declared: &Value) -> SmallVec<[Symbol; 4]> {
        if let Some(places) = declared_arrow_places(kb, declared) {
            return places;
        }
        match self {
            CallbackAt::Parameter { param, .. } => kb.symbols.arg_places(*param).iter().copied().collect(),
            CallbackAt::Top {
                context: TypeErrorContext::OperationArgument { param, .. },
                ..
            } => kb.symbols.arg_places(*param).iter().copied().collect(),
            CallbackAt::Top { .. } | CallbackAt::Nested { .. } => SmallVec::new(),
        }
    }

    /// Why a label over the callback's own parameter cannot be judged against the declared
    /// row, and what to write instead where something can be.
    fn no_place_for_own_parameter(&self) -> (&'static str, &'static str) {
        match self {
            CallbackAt::Parameter { .. } => (
                "a `Function[…]` slot names no parameter",
                "; type the slot as an arrow that names it (`(x: …) -> … @ {…[x]}`)",
            ),
            CallbackAt::Top { .. } | CallbackAt::Nested { .. } => ("its row names no parameter of its own here", ""),
        }
    }

    /// The call's scope, where a label may name a binder out of it: only a parameter's row
    /// names the callback's binders, so only there can a binder be told from a value.
    fn env(&self) -> Option<&TypingEnv> {
        match self {
            CallbackAt::Parameter { env, .. } => Some(env),
            CallbackAt::Top { .. } | CallbackAt::Nested { .. } => None,
        }
    }
}

/// The place an effect label names that is a BINDER OUT OF SCOPE at the call and no parameter
/// the callback's type records: a value place (`Modify[k]`) that `aligned` does not map and
/// that is no value in scope at the call (`env`). A lambda's binder is such a place outside the
/// lambda; so is an operation's parameter outside that operation. `None` for a label naming no
/// value, a value in scope, or a global identity (an ambient resource, a nullary constructor).
fn unplaced_binder(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    aligned: &HashMap<Symbol, Symbol>,
    label: &Value,
) -> Option<Symbol> {
    let place = extract_effect_resource_sym(kb, label)?;
    if aligned.contains_key(&place) {
        return None;
    }
    binder_out_of_scope(kb, env, place).then_some(place)
}

/// Is `place` a binder that is no value in scope at the call (`env`)? A lambda's binder is one
/// outside the lambda, an operation's parameter outside that operation, a callback parameter's
/// place everywhere but in the row of its own arrow. Not a global identity (an ambient
/// resource, a nullary constructor), which is in scope wherever it is named.
fn binder_out_of_scope(kb: &KnowledgeBase, env: &TypingEnv, place: Symbol) -> bool {
    if env.lookup_var(place).is_some() {
        return false;
    }
    // A per-site binder (a lambda's, a `let`'s, a pattern's) has no declaration to resolve to.
    // A declared one is a binder only if it is no type as well — the value-place reading of
    // `KindSet::is_place` (WI-974).
    use crate::intern::SymbolKind;
    let kinds = kb.kinds(place);
    kinds.is_empty()
        || kinds.is_place(SymbolKind::Param)
        || kinds.is_place(SymbolKind::CallbackParam)
        || kinds.is_place(SymbolKind::LocalLet)
}

/// A CALLBACK ARGUMENT AS ITS SLOT READS IT, before the two are unified (WI-20261013-1TJQH) —
/// two things, both about the callback's own parameters:
///
///  * THE ARGUMENT'S ROW IN THE SLOT'S BINDER NAMES. Where the argument's type records its
///    parameters by position ([`arrow_own_binders`]) and the slot names as many, a label
///    over the callback's parameter `i` is renamed to the slot's (`Modify[c]` of `setter(c)`
///    into `f: (x: …) -> … @ {Modify[x], EffP}` is `Modify[x]`), as [`validate_callback_effect_row`]
///    aligns them — so the slot's own label takes it and the rest of the row is the row
///    parameter's. Returned: the argument's type so renamed, `None` where nothing was.
///    Unrenamed, the label met no declared one, went to the tail, and `EffP` was inferred for
///    a callback PARAMETER alone, whose place unifies by position ([`unify_denoted_view`]):
///    the same row from a lambda, a `let` or an operation left it unconstrained (MEASURED).
///
///  * A ROW VARIABLE OF THE SLOT TAKES NO LABEL OVER A BINDER OUT OF SCOPE AT THE CALL: each
///    flexible tail of the slot's row is made to lack every label of the argument's row that
///    still names one — the slot's own binder, a parameter of the callback at no aligned
///    position, or a place that is no value there ([`binder_out_of_scope`]: an enclosing
///    lambda's binder that a lambda it returned names). So the tail's own lacks check
///    ([`bind_row_tail`]) refuses
///    that label and binds every other. The variable stands outside the callback's arrow — it
///    is the called operation's row parameter, read in that operation's own row and result —
///    and there the binder names nothing. Bound, `run(q, g)` over `g: (k: Cell[V = Int64]) ->
///    Int64 @ {Modify[k]}` and a slot typed `@ {EffP}` charged the call `Modify[g.k]`, which
///    the enclosing operation's boundary drops: an operation declaring no effect wrote the
///    cell it handed on (MEASURED). And a slot denying the write (`@ {EffP, -Modify[x]}`)
///    admitted it, the label the tail took covering itself before the absence was read —
///    `wi440_callback_lacks_test` and `wi441_iterable_arrow_pred_test` hold those.
///
/// A callback parameter's place is refused by [`bind_row_tail`] on its own, wherever two rows
/// meet ([`label_over_callback_binder`]); what a call adds is the binders only it can tell from
/// a value in scope — a lambda's, an operation's parameter.
///
/// What decides is the label's place, not its carrier: [`bind_row_tail`] used to decline every
/// label holding a value unless it rode a term, which refused a callback writing a cell in
/// scope (`Modify[r]`, a value at the call, which the row parameter takes).
///
/// The head of a field path is its place (`Modify[k.contents]` is over `k`), as the effect
/// re-key reads it ([`place_head_sym`]).
pub(super) fn callback_at_slot(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &mut Substitution,
    param_sym: Symbol,
    declared: &Value,
    actual: &Value,
) -> Option<Value> {
    if !type_head_is_callable(kb, declared) {
        return None;
    }
    let (_, _, act_eff) = arrow_parts(kb, actual)?;
    // Most rows hold no value: nothing to rename or deny, and no row is decomposed.
    if !view_bears_denoted(kb, &act_eff?) {
        return None;
    }
    let mut renamed: HashMap<Symbol, Symbol> = HashMap::new();
    let mut unaligned: SmallVec<[Symbol; 4]> = SmallVec::new();
    if let Some(places) = arrow_own_binders(kb, actual) {
        let declared_places: SmallVec<[Symbol; 4]> = match declared_arrow_places(kb, declared) {
            Some(places) => places,
            None => kb.symbols.arg_places(param_sym).iter().copied().collect(),
        };
        if places.len() == declared_places.len() {
            renamed.extend(
                places
                    .iter()
                    .zip(declared_places)
                    .filter_map(|(a, e)| a.filter(|a| *a != e).map(|a| (a, e))),
            );
        } else {
            unaligned.extend(places.iter().flatten().copied());
        }
    }
    let aligned = (!renamed.is_empty()).then(|| substitute_ref_syms_value(kb, actual, &renamed));
    let at_slot = aligned.as_ref().unwrap_or(actual);

    let tails: SmallVec<[VarId; 2]> = match arrow_parts(kb, declared) {
        Some((_, _, Some(decl_eff))) => {
            let decl_row = canonical_effects_row(kb, &decl_eff);
            decompose_effect_row(kb, subst, &decl_row)
                .map(|(_, tails, _)| tails)
                .unwrap_or_default()
                .iter()
                .filter_map(|t| match kb.get_term(walk_type(kb, subst, *t)) {
                    Term::Var(Var::Global(vid)) => Some(*vid),
                    _ => None,
                })
                .collect()
        }
        _ => SmallVec::new(),
    };
    if tails.is_empty() {
        return aligned;
    }
    let Some((_, _, Some(eff))) = arrow_parts(kb, at_slot) else {
        return aligned;
    };
    let row = canonical_effects_row(kb, &eff);
    let Some((present, _, _)) = decompose_effect_row(kb, subst, &row) else {
        return aligned;
    };
    let denied: Vec<Value> = present
        .into_iter()
        .filter(|la| {
            type_any_part(kb, la, &|te| match te {
                TypeExtractor::Denoted(inner) => {
                    Some(place_head_sym(kb, inner).is_some_and(|place| {
                        unaligned.contains(&place) || binder_out_of_scope(kb, env, place)
                    }))
                }
                _ => None,
            })
        })
        .collect();
    if !denied.is_empty() {
        for vid in tails {
            subst.add_lacks(vid, denied.iter().cloned());
        }
    }
    aligned
}

/// A callable WRITTEN at a function-typed slot, as the slot reads it — rule 6 of proposal 002
/// ([`callable_at_slot`]) asked of an argument whose expression is an operation taken as a
/// value or a lambda of one binder, under the call's σ.
pub(super) enum WrittenAtSlot {
    /// The argument is no such callable, or its reference already met a tuple slot where it
    /// was typed: its type stands as it is.
    NotWritten,
    /// The callable re-expressed at the slot — the type the call reads it at from here on. An
    /// operation's reference records the slot's labels, which its value carries.
    At(Value),
    /// The slot's `A` is still a variable: the match waits for the call's other arguments.
    Waits,
}

/// [`WrittenAtSlot`] for `arg` at the slot `slot`. An operation's reference whose slot `A` was
/// known where it was typed already met it there ([`check_bare_ref`]); one that met a slot
/// whose `A` was a variable (a call's type parameter) meets it here, where the call's other
/// arguments may have pinned it. A lambda of several binders has a tuple with no labels, which
/// meets the slot by position — what the function-type relation already does — so only a
/// lambda of ONE binder is re-read: it takes the whole tuple, and a component its own type does
/// not name is dropped.
pub(super) fn callable_written_at_slot(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    arg: &TypeResult,
    slot: &Value,
) -> WrittenAtSlot {
    if !type_head_is_callable(kb, slot) || !type_head_is_callable(kb, &arg.ty) {
        return WrittenAtSlot::NotWritten;
    }
    let params = match (arg.node.eta_slot_labels(), arg.node.as_expr()) {
        (Some(None), _) => match extract_var_ref_sym_node(&arg.node) {
            Some(op) => CallableParams::of_operation(kb, op),
            None => return WrittenAtSlot::NotWritten,
        },
        (None, Some(Expr::Lambda { param, .. }))
            if param.as_pattern().is_some_and(|p| p.binder_arity() == 1) =>
        {
            CallableParams::One
        }
        _ => return WrittenAtSlot::NotWritten,
    };
    // Proposal 077.1 §5 — a lambda is asked at the type it writes: re-read at the slot, `lambda (b:
    // Bag[T = Int64]) -> 1` has the slot's `Bag`. Kept as written, the argument check refuses it.
    if function_takes_less(kb, &mut subst.clone(), &arg.ty, slot) {
        return WrittenAtSlot::NotWritten;
    }
    match callable_at_slot(kb, subst, &arg.ty, params, slot) {
        CallableAtSlot::AtSlot { ty, slot_labels } => {
            arg.node.set_eta_slot_labels(slot_labels);
            WrittenAtSlot::At(ty)
        }
        CallableAtSlot::Waits => WrittenAtSlot::Waits,
        CallableAtSlot::Refused => WrittenAtSlot::NotWritten,
    }
}

/// Are `a` and `e` labels of one effect sort (`Modify[k]`, `Modify[x]`)?
fn same_effect_sort(kb: &KnowledgeBase, a: &Value, e: &Value) -> bool {
    match (extract_type(kb, a), extract_type(kb, e)) {
        (
            TypeExtractor::Parameterized { base: a_base, .. },
            TypeExtractor::Parameterized { base: e_base, .. },
        ) => a_base == e_base,
        _ => false,
    }
}

/// WI-706: the diagnostic subject naming the offending callback argument — the operation by
/// qualified name (`operation `…poke3``), a parameter or a local by its own (`the callback
/// `g``), a generic phrase for an inline lambda (it has no name to cite) and for any other
/// expression (a field, a call's result).
fn callback_actual_subject(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>) -> String {
    if let Some(sym) = extract_var_ref_sym_node(occ) {
        return if kb.has_kind(sym, crate::intern::SymbolKind::Operation) {
            format!("operation `{}`", kb.qualified_name_of(sym))
        } else {
            format!("the callback `{}`", kb.local_name_of(sym))
        };
    }
    match occ.as_expr() {
        Some(Expr::Lambda { .. }) => "the lambda argument".to_string(),
        _ => "the argument".to_string(),
    }
}

/// The HEAD symbol of a binding value: a bare sort (`Ref(X)` or the nullary `Fn{X}`, both
/// answered by [`extract_sort_ref_sym`]), an `Ident(X)`, or the FUNCTOR of a STRUCTURED
/// term — a parameterized type's base, an effect row's or an arrow's type-extractor
/// functor.
///
/// ANY ARITY, and deliberately (WI-20260923-N3W68 #7, which found this doc promising a
/// nullary `Fn` only). [`dispatch_values_match`] compares these heads as its coarse
/// fallback, and that fallback is load-bearing for structured values — its doc has the
/// measurement.
///
/// A NULLARY `Fn` that reaches the match below is NOT a bare sort — [`extract_sort_ref_sym`]
/// answered every one of those — but a meta-constructor [`type_head`] classifies apart,
/// in practice `Nothing`. It answers `None`, as its `Ref` spelling does (there is no `Ref`
/// arm below): one nullary term, one answer (WI-20260902-CZJ2N). It used to answer
/// `Some(Nothing)` for the `Fn` spelling alone — WI-20260923-N3W68 #12. MEASURED, only the
/// `Ref` spelling reaches here (2074 times across the workspace suite, all
/// `anthill.prelude.Nothing`), so the alignment changes no answer any corpus asks for.
///
/// Of a type on any carrier: an occurrence heads as the term it stands for, so the coarse
/// head is one answer whichever carrier the type rides.
pub(super) fn sort_sym_of_view<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Symbol> {
    if let Some(s) = extract_sort_ref_sym(kb, v) {
        return Some(s);
    }
    match v.head(kb) {
        // bare `Ref` handled above via `extract_sort_ref_sym` (WI-361); `Ident` here.
        ViewHead::Ident(s) => Some(s),
        ViewHead::Functor {
            functor,
            pos_arity,
            named_arity,
        } if pos_arity + named_arity > 0 => Some(functor),
        _ => None,
    }
}

/// True iff an `OperationInfo` exists for `op_sym` and it has no body.
/// (Operations declared without a body ⇒ specs / abstract decls.) WI-305: the
/// body is no longer a fact field; it lives in the `op_body_node` side-table,
/// so the body presence is read from there. The OperationInfo-existence gate is
/// preserved — a symbol with no `OperationInfo` (which the old field-walk would
/// report as "has body" via the loop falling through to `false`) must keep that
/// answer so non-operation symbols are not misclassified as body-less spec ops.
pub(super) fn operation_has_no_body(kb: &KnowledgeBase, op_sym: Symbol) -> bool {
    if crate::kb::op_info::lookup_operation_info(kb, op_sym).is_none() {
        return false; // no OperationInfo ⇒ not a body-less operation
    }
    kb.op_body_node(op_sym).is_none()
}

/// True iff `op_sym` resolves to an operation the runtime can actually
/// invoke by symbol: an `OperationInfo` exists for it AND its `body` is
/// `some(...)`. A symbol with no `OperationInfo` (e.g. the auto-bound
/// `anthill.prelude.String.eq` a `provides` block registers) or with
/// `body = none` (a spec-level declaration / derived op) is NOT a valid
/// static-dispatch rewrite target — the runtime resolves those via a
/// registered builtin or the spec's own derived rule. WI-237.
///
/// WI-20261025-ZAWX9 — the record's fast path is read in place: a cached signature is
/// what makes [`crate::kb::op_info::lookup_operation_info`] answer from the record, and
/// its body is that record's, so the answer is the same without building an
/// `OpInfoRecord` (which clones every field) to read one `is_some()`. Eval asks this per
/// dictionary dispatch of a defaulted operation, twice.
pub(crate) fn op_has_runnable_body(kb: &KnowledgeBase, op_sym: Symbol) -> bool {
    if let Some(rec) = kb.op_record(op_sym) {
        if rec.signature.is_some() {
            return rec.body.is_some();
        }
    }
    match crate::kb::op_info::lookup_operation_info(kb, op_sym) {
        Some(rec) => rec.body_node.is_some(),
        None => false,
    }
}
