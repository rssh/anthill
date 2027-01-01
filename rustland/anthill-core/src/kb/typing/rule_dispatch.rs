//! Dispatching calls inside rule bodies: body positions, data-slot hints, call-dispatch
//! shapes and their errors.

use super::*;

/// WI-282 / WI-1026 / WI-1043: recursively rewrite the calls a rule body's dispatch
/// DECIDES — an `Expr::DotApply`, and a DIRECT call on a spec op of either half — to
/// their dispatched form, preserving all non-call structure (`reassemble`'s ptr-eq
/// short-circuit keeps unchanged subtrees allocation-free). A dot or a DEFAULTED call is
/// dispatched as a unit via the typer's own walk (`type_check_node`), which recurses into
/// the receiver — so a nested `?x.a.b` chain dispatches outward-in through one call,
/// never double-visited here. A BODY-LESS call is walked into first and then decided (see
/// the acting arm). A pattern occurrence (`as_expr` = `None`) is left unchanged: a dot in
/// a pattern's type annotation is a TYPE projection, not a value dispatch.
///
/// WI-1026 added the second shape and with it the second REASON. A rule body naming
/// a defaulted spec op directly (`Desc.describe(leaf(), ?r)`) has no dot to trigger
/// the walk, so nothing typed it and nothing ran the WI-444 carrier-override
/// decision on it: the resolver folded `op_body_node(fn_sym)` — the SPEC'S DEFAULT —
/// and MEASURED, a carrier whose implementation arrives by a WI-431 instance fact
/// answered `1` where the same call in an operation body answered the supplied `7`,
/// and a two-supplier TIE answered `1` where the operation body is REFUSED AT LOAD.
/// Routing it through the same `check_apply_iter` keeps the pin and the refusal in
/// ONE owner rather than growing a rule-body copy (058 §3.1/§3.7: dispatch answers
/// by the value, and a read that SELECTS goes loud on the second candidate).
///
/// WI-1043 added the BODY-LESS half — the same rule one guard over
/// (`arbitrate_unarbitrated_supplier_tie` rather than `arbitrate_defaulted_supplier_tie`), and
/// the sentence that used to exclude it was wrong on its own terms: "it has no default to
/// shadow, so `reduce_op_value` leaves it un-ground and the goal residualizes rather than
/// answering wrongly" — residualizing IS the wrong answer. MEASURED, every supply shape
/// answered `[]` from a rule body where the same call in an operation body pins the
/// supplied implementation or is REFUSED at load. The gate is [`spec_op_call_parent`],
/// the union of the two halves, written once in [`defaulted_spec_op_parent`]'s
/// neighbourhood rather than as a fourth spelling (WI-1042).
///
/// WI-1056 took the ERROR POLICY: a body-less atom now reports every failure its
/// type-check finds, not only the two 058 ties of its own call. That is the FIRST rule-body
/// type check the language has ever run, so what it costs was decided site by site rather
/// than assumed — the corpus's 7 reports in 4 files split THREE ways, and only the last is
/// an exemption:
///
///   * **Two were typer gaps, fixed.** An entity CONSTRUCTOR applied in a rule body died as
///     `UnknownApplyFunctor` whenever it was eponymous or free-standing, because this
///     site's gate asked `is_constructor_symbol` where the question is
///     `is_entity_constructor` (`check_apply_iter`, WI-926/WI-1056). And a same-base
///     PARTIAL type application was refused against a fuller one — `Box[T = Int64]` against
///     `Box[T = Int64, U = Bool]` — although the BARE form `Box` was already accepted, both
///     halves of one spec sentence (kernel-language §"Expansion during unification")
///     decided opposite ways ([`parameterized_compatible_view`]).
///   * **One was a source error, fixed at its source.** `stdlib/anthill/prelude/bigint.anthill`'s
///     induction schema wrote bare `0` / `1` where `BigInt` is declared; a small literal is
///     an `Int64` and there is no implicit widening.
///   * **Seven reports at 4 sites were WI-282's exemption**, an untyped rule-head variable
///     as a dot receiver. It is gone (WI-20261105-MP9C8): such a dot was answered as data.
///
/// WI-1058 WIDENED IT to every `Expr::Apply`, and what made that possible is not more
/// readings but ONE distinction: the walk now knows whether a node is a GOAL or DATA
/// ([`BodyPos`]), so a functor can answer differently in the two positions it is written
/// in. See [`call_dispatch_shape`] for the goal-position ladder,
/// [`data_functor_error`] for why a data slot is NOT type-checked (three measured
/// reasons — lost expectation, lost scope, and a rewrite that changes what the rule
/// means), and `wi1058_rule_body_position_test` for the corrected measurement: the
/// narrowing's own note predicted "two whole readings" split ~220/~150, and the retaken
/// count is 28 subgoals against 295 reports from ONE producer, the loader's synthesized
/// `<Sort>.induction`.
fn walk_calls_in_occ(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    // The `@[simp]` gate ([`simp_gate`]), read once for the pass: typing asserts no equation.
    simp: &(bool, Vec<RuleId>),
    occ: &Rc<NodeOccurrence>,
    pos: BodyPos,
    // WI-1058 — the ENCLOSING rule's head functor, for the two checks that report about a
    // node rather than about a call: the message must name the rule whose TEXT the author
    // has to edit, not the callee it names (review-found — every other rule-body site in
    // the typer passes the enclosing symbol). `None` only if the head carries no functor.
    rule_sym: Option<Symbol>,
    // WI-20260904-50B2K part (b) — THE DECLARED TYPE OF THE SLOT THIS NODE WAS WRITTEN
    // IN, when the enclosing DATA term had one to give ([`data_slot_arg_hints`]). `None`
    // at the seed — a rule's top-level atom sits in no slot — and `None` for every child
    // whose parent declares nothing about it, which is what this walk handed every child
    // before this ticket.
    expected: Option<Value>,
    // WI-20260904-50B2K: the DECLARED type of this slot, read straight off the callee's
    // cached signature — the CHECK channel, beside `expected`'s HINT channel. Wider on
    // purpose: every slot with a declaration has one, where a hint is supplied only where
    // imposing a type top-down is correct.
    declared: Option<Value>,
    errors: &mut Vec<TypeError>,
) -> Rc<NodeOccurrence> {
    // ONE predicate for the shapes this walk decides, shared with the pre-scan
    // ([`occ_needs_call_dispatch`]) so a shape walked but not acted on, or acted on
    // but not walked, is impossible. It answers WHICH shape, because the error tail
    // below is not the same for all of them (WI-1043).
    //
    // WI-20260903-FC2X4 — that pairing is why `CallDispatch::CompoundExpression` was added THERE
    // rather than as an arm of the `match` below. A first cut short-circuited a binder
    // form in this function alone, which left the pre-scan answering `true` for a body
    // whose only dispatch-shaped node sits inside a lambda while this walk did nothing —
    // the "acted on but not walked" case the sentence above says cannot happen. Raised by
    // `/code-review`.
    let shape = call_dispatch_shape(kb, occ, pos);
    // WI-1043 — a BODY-LESS spec-op call is walked INTO as well as decided, so every
    // node beneath it keeps the decision and the error policy it had before this
    // ticket; the shape was admitted for a DISPATCH VERDICT, not to take the subtree
    // over. `type_check_node` types the whole atom, and this frame's tail reports only
    // TIES for that shape, so handing it the subtree SWALLOWED two delivered rule-body
    // diagnostics — `eq(?v, ?p.bogus)`'s member-not-found on a KNOWN receiver (WI-282)
    // and `eq(?r, ?b.guarded(0))`'s definite value-precondition violation (WI-602),
    // both raised INSIDE an `eq` atom, which loads as a call on the body-less
    // `PartialEq.eq`. MEASURED as two suite failures, not predicted. The two older
    // shapes do not recurse: `type_check_node` owns their subtree and reports all of it.
    // WI-1056 — where this atom's descendants START reporting. [`already_reported`] is
    // matched against the TAIL from here, never the whole accumulator: `errors` belongs to
    // `type_rule_bodies` and spans every atom of every rule in the batch, and the dedup key
    // is the rendered `(span, message)` — which `TypeError::span` answers `None` for on
    // some variants. Keyed against the whole vector, two genuinely distinct UNLOCATED
    // errors that render alike, in different rules, would collapse to one report and the
    // second would only appear on a later load. The question this guard asks is "did a
    // descendant of THIS node already say it", so the tail is exactly its domain.
    let mark = errors.len();
    let walked = match (shape, occ.as_expr()) {
        // WI-1058 — an UNTYPED position is left entirely alone, subtree included: a
        // discharge's binder tuple `tuple(?f₁, …, ?fₙ)`, and a binder form's pattern.
        // Neither is a value, so neither is walked — the wrapper is never read as a call
        // on a functor that names nothing.
        (_, _) if pos == BodyPos::Untyped => Rc::clone(occ),
        (Some(CallDispatch::Checked | CallDispatch::CompoundExpression | CallDispatch::Fragment), _)
        | (_, None) => Rc::clone(occ),
        (_, Some(expr)) => {
            // Collect child clones first so the immutable borrow on `occ` ends
            // before the mutable-`kb` recursion below.
            let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
            for_each_child(expr, |c| children.push(Rc::clone(c)));
            let child_pos = child_body_positions(kb, expr, pos, children.len());
            // WI-20260904-50B2K part (b) — and WHAT TYPE each slot declares, over the same
            // order and the same length.
            let (mut child_expected, child_declared) =
                data_slot_arg_hints(kb, shape, expr, children.len());
            unify_side_hint(kb, env, expr, pos, &mut child_expected);
            // The two shapes typed whole below type each child again, so a call held in a
            // child is said, or refused, there.
            let again = (matches!(shape, Some(CallDispatch::BodyLessSpecOp | CallDispatch::Call))
                && !env.typed_again_by_its_parent)
                .then(|| env.typed_again());
            let child_env = again.as_ref().unwrap_or(env);
            // The code a quote holds is dispatched, a method call read as the call it is, and is
            // otherwise as written: no set is built of a literal in it, and no equation applied.
            let quote = expr_call_parts(expr).is_some_and(|(f, ..)| kb.is_quote_functor(f));
            let quoted_env = quote.then(|| child_env.in_a_quote());
            let child_env = quoted_env.as_ref().unwrap_or(child_env);
            let no_equations = (false, Vec::new());
            let simp = if quote { &no_equations } else { simp };
            // WI-20260904-50B2K — AND WHAT EACH SLOT DECLARES, which is a WIDER list than
            // the hints and answers a different question. A hint is only supplied where a
            // top-down type is CORRECT to impose (a lambda in a callable slot, a call in a
            // ground slot, …), and gating the CHECK on that left every other slot
            // unchecked: measured, `?r <=> addI([], 1)` LOADED in a rule body where its
            // operation-body twin was refused "expected Int64, got List[T = ??T]" — a
            // collection literal is not one of the shapes `apply_arg_hints` hints.
            let new_children: Vec<Rc<NodeOccurrence>> = children
                .iter()
                .zip(child_pos)
                .zip(child_expected)
                .zip(child_declared)
                .map(|(((c, p), e), d)| {
                    walk_calls_in_occ(kb, child_env, simp, c, p, rule_sym, e, d, errors)
                })
                .collect();
            crate::kb::simp_rewrite::reassemble(occ, &new_children)
        }
    };
    // A function handed to a relation is applied, if at all, in a clause of that relation,
    // where nothing says whose it is: the clause that hands it over is held to its row.
    if let (BodyPos::Goal(commit) | BodyPos::GoalTuple(commit), Some(_)) = (pos, walked.as_expr()) {
        // At a checked position the walk's own shape answers; at a tolerated one it says
        // nothing of a relation goal, so it is asked as if checked.
        let relation = shape == Some(CallDispatch::Subgoal)
            || (!commit.checked() && relation_goal(kb, &walked, pos));
        // 077 S4 step 5 — NOT IN A CLAUSE THE LOAD MAKES FOR A SORT'S DOMAIN. Its goal hands a
        // field of the value to the domain of the field's own type, `SortDomainFill[T = F].fill(?f)`
        // (`fill_derive`'s `emit_fill_clauses`), and a function type's domain applies none: it
        // is the test of being a function. Until this step that goal was the kernel's dispatch,
        // which is no relation goal and was not asked here. A PROGRAM's rule that writes the
        // same goal over a variable its head gives a function type IS refused, in a `where` block
        // and outside one (MEASURED 2026-12-24 on the build before this step: `rule
        // fill(wbox(?f)) :- SortDomainFill[T = () -> String @ {Clock}].fill(?f)`), so a program
        // cannot write what the load makes for `entity wbox(f: () -> String @ {Clock})`. Whether
        // it should be is not decided, and that refusal stands as it was.
        let made = rule_sym.is_some_and(|r| kb.is_made_domain_case_relation(r));
        if relation && !made {
            refuse_handed_functions(kb, env, &walked, rule_sym, mark, errors);
        }
    }
    let Some(shape) = shape else { return walked };
    // WI-1058 — a SUBGOAL is not a call and has no signature: it is an atom the
    // resolver proves against the clauses its functor heads. Nothing to dispatch, so
    // it never reaches `type_check_node`; what it gets is the check `check_apply_iter`
    // cannot make, which is whether any of those clauses could match it at all.
    let checked_not_typed = match shape {
        CallDispatch::Subgoal => Some(subgoal_shape_error(kb, &walked, rule_sym)),
        CallDispatch::DataTerm => Some(
            data_dotted_name_error(kb, env, &walked).or_else(|| data_functor_error(kb, &walked, rule_sym)),
        ),
        _ => None,
    };
    // WI-20260904-50B2K part (b) — `expected` IS DROPPED HERE, and that is not a lost
    // channel: neither of these two shapes ever reaches `type_check_node`, so there is
    // nothing to hand it to. A `Subgoal` has no signature to check against and a
    // `DataTerm` is name-checked only, both for the reasons at their own doc sites.
    if let Some(found) = checked_not_typed {
        if let Some(e) = found {
            if !already_reported(kb, &errors[mark..], &e) {
                errors.push(e);
            }
        }
        return walked;
    }
    // Everything below reads `walked`, never the parameter: for the recursing shape the
    // children may have been rewritten, and both the type-check and the node this returns
    // must see that tree. It is the same `Rc` for the two non-recursing shapes.
    //
    // A call is written as an operation body is (068 §3): an operation's application, a
    // dot, a spec operation's call in a value slot or as the goal it is. A comparison
    // goal is not one; its operands are the rule's own term.
    let a_call = match shape {
        CallDispatch::Fragment | CallDispatch::Checked => true,
        CallDispatch::BodyLessSpecOp => pos == BodyPos::Value,
        _ => false,
    };
    let fragment_env = a_call.then(|| env.as_fragment()).flatten();
    let env = fragment_env.as_ref().unwrap_or(env);
    // A goal `f(args, ?r)` is `?r <=> f(args)` (kernel-language §5.3): where an equation
    // rewrites the call, the goal is stored as that equation of its result.
    // The call is the goal's, so an error typing it is the goal's too, reported once with the
    // goal kept as written: typed as written instead, the goal met no equation, and a call
    // the equation rewrites into a refused one loaded in this spelling alone.
    if shape == CallDispatch::Fragment && node_pos_of(pos) == NodePos::RuleBodyGoal {
        match rewritten_functional_goal(kb, env, simp, &walked) {
            Some(Ok((goal, typed))) => {
                refuse_performed_effects(kb, env, &typed, &walked, rule_sym, mark, errors);
                return goal;
            }
            Some(Err(e)) => {
                let kept: Vec<TypeError> = e
                    .flatten()
                    .into_iter()
                    .filter(|leaf| !undecidable_by_this_typer(leaf))
                    .collect();
                if !kept.is_empty() {
                    errors.push(aggregate_errors(kept));
                    return walked;
                }
            }
            None => {}
        }
    }
    // WI-1104 — and it hands the typer THE POSITION. This walk is the only thing in the
    // language that knows it: it owns goal descent ([`child_body_positions`]), so by the
    // time a node reaches `type_check_node` the answer exists nowhere else. Everything
    // BENEATH the handed-over node is data, which is why [`NodePos`] has two values where
    // [`BodyPos`] has four — the typer never descends into a goal.
    match type_check_node_gated_at(
        kb,
        env,
        &walked,
        expected,
        simp.0,
        &simp.1,
        node_pos_of(pos),
        FlowEnv::empty(),
    ) {
        // `result.node` is the dispatched tree (method `Apply` / reflect
        // `field_access` / a pinned spec-op `Apply`), re-typed and redex-free —
        // the same form an op body's call rewrites to.
        //
        // WI-1058 — …for the two DISPATCH shapes only. `Call` was admitted to CHECK a
        // fact pattern's fields, not to rewrite it, and `result.node` is redex-free: a
        // goal `V1(v: ite(true, 10, 20))` would be stored as `V1(v: 10)` AT LOAD, which
        // is reason 3 of the three at [`data_functor_error`] — a check that changes what
        // a rule MEANS is not a check. It still returns `walked`, so a dot its children
        // dispatched is kept. Review-found.
        Ok(result) => {
            // WI-20260904-50B2K — AND THE HINT IS NOW CHECKED, not only supplied.
            //
            // Part (b) carried a callee's declared slot type down as an EXPECTATION and
            // stopped there, which left the rule-body spelling accepting a child whose
            // WHOLE TYPE contradicts the slot — measured by `/code-review` as a WRONG
            // VALUE, not a missing refusal: `apply1(lambda x -> "no", 2)` loaded and
            // answered a `String` from a call declared `-> Int64`, while its
            // operation-body twin was refused. The binder half was already closed (the
            // hint types the binder, so the body's own calls are checked); this is the
            // whole-arrow half, which in an operation body is the argument POSITION and
            // which a rule-body data term has no site for (WI-1058).
            //
            // A FRESH σ, AND THAT IS NOT A FAIL-OPEN — the objection this fix was first
            // filed as a ticket for, then measured. `validate_arg_against_param` GATES on
            // groundness ("everything above this line treats 'not ground' as 'not mine to
            // decide'"), so a generic callee whose declared param type is its own type
            // parameter reaches that gate unresolved and is WITHHELD, which is exactly the
            // subset a fresh σ can answer. Driven both ways: the concrete slot is refused
            // with "expected Function[A = Int64, B = Int64], got Int64 -> String", while
            // `pick[X](f: Function[A = X, B = X], v: X)` still loads.
            //
            // IT IS THIS FUNCTION AND NOT A BARE `types_compatible`, so the three
            // conversions an operation body's argument gets ACCEPT the same values here:
            // the reflect-`Term` escape, WI-408's some-coercion and the provider-admissible
            // carrier. A narrower comparison would refuse programs the op-body spelling
            // accepts — inventing the asymmetry this ticket exists to remove, and
            // `control_a_non_callable_slot_hints_a_rule_body_lambda_with_nothing` is the
            // row that measures it (a lambda in a reflect `Term` slot, which a bare
            // `types_compatible` would refuse).
            //
            // ONLY WHERE THE CALLEE DECLARED SOMETHING — `declared`, NOT the hint, and
            // that is the wider of the two lists on purpose. Gating the check on the HINT
            // left every slot `apply_arg_hints` correctly says nothing about unchecked: a
            // lambda in an `Int64` slot loaded in a rule body and was refused in an
            // operation body (`a_lambda_in_a_non_callable_slot_is_refused_in_both_bodies`).
            // A slot with no DECLARATION still gets no check.
            //
            // THE THIRD CONJUNCT IS REPORT-ONCE. If anything beneath this node already
            // complained, that complaint IS this slot's error said at the place the author
            // must look, and adding a second one makes the rule-body spelling report TWO
            // where the operation body reports one — measured on the first cut of the
            // wider version, `wi1056::the_rule_body_and_the_operation_body_report_the_same_error`.
            // `already_reported` cannot do it: it matches on (span, text), and these two
            // differ in both.
            //
            // THE CONTEXT NAMES THE RULE, NOT THE SLOT (`value.body (rule)` where the
            // op-body twin says `apply1.f (op-arg)`), and that is a known shortfall rather
            // than a decision: pairing each hint with its PARAM symbol means threading
            // `apply_arg_hints`' internal positional-to-field ranking (WI-20260827-1F0QP's
            // rank-among-NOT-named rule) out through this channel. The error locates the
            // same span either way.
            if let (Some(exp), Some(rs), true) = (declared.as_ref(), rule_sym, errors.len() == mark)
            {
                let mut sigma = Substitution::new();
                match validate_arg_against_param(
                    kb,
                    &mut sigma,
                    &result.ty,
                    exp,
                    Some(walked.span.span),
                    TypeErrorContext::rule(rs, RuleField::Body),
                    Some(&result.node),
                ) {
                    ArgValidation::Fail(e) => errors.push(e),
                    // The value is the slot's payload, and goes in as `some(…)` once the atom is
                    // walked ([`settle_option_slots`]).
                    ArgValidation::Ok | ArgValidation::WrapSome { .. } => {}
                }
            }
            // A fact pattern performs only what its arguments do, and each argument that
            // performs one is a call this walk typed and checked first.
            if shape != CallDispatch::Call {
                refuse_performed_effects(kb, env, &result, &walked, rule_sym, mark, errors);
                result.node
            } else {
                walked
            }
        }
        // Every failure is a REAL error — surface it, never a silent skip
        // (project principle: loud over silent; the `Err(_) => Rc::clone(occ)`
        // catch-all this replaced masked genuine errors — a member-not-found on
        // a KNOWN receiver [`?p.bogus`], a WI-602 DEFINITE value-precondition
        // violation [`?b.guarded(0)`], any type / arity / effect mismatch inside
        // the dispatched form). A rule-body FLOAT is NOT one of these: the
        // WI-557/602 gate skips it, so `check_apply_iter` returns `Ok` and the
        // call dispatches clean (`rule_body_value_precondition_dot_dispatches`).
        // The node is left in place so downstream still sees an un-rewritten one.
        //
        // …except [`undecidable_by_this_typer`], and — for the RECURSING shape —
        // what a descendant has already reported ([`already_reported`]).
        Err(e) => {
            match shape {
                // Owns its whole subtree and does not recurse, so `mark` is its own
                // start and there is nothing beneath it to have reported already.
                // WI-20260903-FC2X4 — `CompoundExpression` shares this arm and shares its reason:
                // it does not recurse either, so `mark` is its own start and there is
                // nothing beneath it to have reported already.
                CallDispatch::Checked | CallDispatch::CompoundExpression | CallDispatch::Fragment => {
                    debug_assert_eq!(
                        mark,
                        errors.len(),
                        "a non-recursing shape reported nothing yet"
                    );
                    // LEAF BY LEAF, then RE-AGGREGATED — not `undecidable_by_this_typer`
                    // asked of the whole error.
                    //
                    // WI-880 — this arm used to ask it of `e` itself, which matches only a
                    // BARE exempt error. `collect_arg_errors` hands back one failing
                    // argument's error unwrapped and TWO as a `Multiple`, so the exemption
                    // held for one exempt argument and silently lapsed for two. That was
                    // latent while the arithmetic ops had no default body: `?dx =
                    // ?p1.position.x - ?p2.position.x` over untyped `?p1` and `?p2`, exempt
                    // then, reached the BodyLessSpecOp arm, which flattens. Giving
                    // `Additive.sub` a default body moves `-` to THIS arm
                    // ([`call_dispatch_shape`] routes a defaulted spec op here).
                    //
                    // RE-AGGREGATED with `aggregate_errors` rather than pushed as leaves,
                    // so this shape keeps pushing ONE report per call where it has one to
                    // make: a lone survivor stays unwrapped (which is the case that always
                    // worked) and several stay one `Multiple`, which is what
                    // `already_reported` flattens for.
                    let kept: Vec<TypeError> = e
                        .flatten()
                        .into_iter()
                        .filter(|leaf| !undecidable_by_this_typer(leaf))
                        .collect();
                    if !kept.is_empty() {
                        errors.push(aggregate_errors(kept));
                    }
                }
                // WI-1056 — the widening. WI-1043 admitted this shape for a dispatch
                // VERDICT and reported only the two 058 ties of its own call, because
                // reporting the rest refused the corpus; the corpus is now clean (see
                // this function's doc for what had to be fixed to make it so), so the
                // shape reports what type-checking actually found. LEAF BY LEAF rather
                // than as one `Multiple`: this frame types a WHOLE ATOM whose parts were
                // decided separately, so the aggregate is not one call's diagnostic.
                //
                // WI-1058 — `Call` shares this arm, and shares it because it shares the
                // reason: it too recurses first (so a descendant may already have
                // reported the same leaf) and it too types a whole node whose parts were
                // decided separately. One arm rather than two identical ones, so a change
                // to the policy cannot reach one shape and miss the other.
                CallDispatch::BodyLessSpecOp | CallDispatch::Call => {
                    for leaf in e.flatten() {
                        if undecidable_by_this_typer(&leaf)
                            || already_reported(kb, &errors[mark..], &leaf)
                        {
                            continue;
                        }
                        errors.push(leaf);
                    }
                }
                // Returned early above — neither reaches `type_check_node`.
                CallDispatch::Subgoal | CallDispatch::DataTerm => {
                    unreachable!("a checked-not-typed shape is decided before this match")
                }
            }
            walked
        }
    }
}

/// WI-1058 — WHERE in a rule body a node sits, which decides HOW it is read. The
/// distinction the typer lacked until this ticket, and the whole of what made the
/// general `Expr::Apply` unwidenable: **one name answers two questions depending on the
/// position it is written in**, and a walk that cannot tell the positions apart must
/// take one reading for both.
///
/// The live case is `anthill.reflect.Expr.ho_apply`. In a rule body it is the
/// higher-order-application BUILTIN (`BuiltinTag::HoApply`, variadic: a predicate and
/// the arguments to apply it to) — the form the loader's synthesized `<Sort>.induction`
/// is written in, and the form `SearchStream::lower_ho_apply` reads. As a VALUE it is
/// the reflect IR entity `ho_apply(predicate: Term, args: List[Term], type_args: …)`,
/// the node an operation body's `?P(a, b)` reflects to. Typing the goal against the
/// entity checks the applied argument against `List[T = Term]` and refuses it: 271 of
/// the 323 reports a position-blind widening produced, all from one producer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum BodyPos {
    /// A goal the resolver proves or assumes — a rule's top-level body atom, and the
    /// `Proved` / `Assumed` slots of a connective beneath it. The [`GoalCommit`] says
    /// whether a DEAD goal here is a defect worth refusing.
    Goal(GoalCommit),
    /// A `tuple(…)` CONJUNCTION WRAPPER slot: the node here is the wrapper, and its
    /// positional children are the goals. A node in this position that is NOT a `tuple`
    /// is a single goal — the same defensive reading `KnowledgeBase::tuple_goal_children`
    /// takes, since the loader wraps every such body.
    ///
    /// A position rather than a name test at the node, and that is WI-1046's rule: a
    /// USER predicate locally named `tuple` is recognised as a wrapper only where the
    /// slot table put one, never by its spelling.
    GoalTuple(GoalCommit),
    /// Data — a goal's argument, and everything beneath it.
    Value,
    /// A term this typer does not type, and does not walk into. TWO producers, listed
    /// because the position is only as trustworthy as the list is complete:
    ///
    ///   * the variables a quantifier / discharge scopes ([`SlotReading::Binders`]) —
    ///     `forall_impl`'s `tuple(?f₁, …, ?fₙ)`;
    ///   * a binder form's pattern ([`pattern_child_indices`]).
    ///
    /// The interior of an arrow written in a rule body is not among them: it is data, as a
    /// tuple's components are ([`rule_body_type_term`]).
    Untyped,
}

/// WI-1104 — the [`NodePos`] the typer is handed for a node this walk reaches at `pos`.
///
/// The projection is total and deliberately COARSE: the typer's only question is
/// "may this call be written at the operation's arity + 1", which is the FUNCTIONAL-
/// RELATION view (§5.3, WI-938) and belongs to a goal. [`GoalCommit`] does not enter it
/// — a *tolerated* dead goal is still a goal, and the relational spelling is legal in a
/// bare `or` branch exactly as it is at the top level. `Untyped` never reaches the
/// typer at all ([`dispatch_calls_in_occ`] returns before the type-check), so its row
/// here is unreachable-but-total rather than a reading.
fn node_pos_of(pos: BodyPos) -> NodePos {
    match pos {
        BodyPos::Goal(_) | BodyPos::GoalTuple(_) => NodePos::RuleBodyGoal,
        BodyPos::Value | BodyPos::Untyped => NodePos::Value,
    }
}

/// WI-1058 — is a DEAD goal at this position a defect this walk refuses, or one it leaves
/// to resolution?
///
/// The question is WI-863's and the answer is WI-1034's, re-asked here because the two
/// checks must not disagree about one position. `KnowledgeBase::undefined_rule_body_goals`
/// REFUSES a goal that names nothing at the body's top level and anywhere inside a `not`,
/// and TOLERATES one in a bare `or` / `push_choice` branch, in a bounded-quantifier body,
/// and anywhere inside a hereditary-Harrop discharge — each for a reason that transfers
/// verbatim to a goal that no clause can match by SHAPE:
///
///   * a bare disjunction branch or a quantifier body may never need to answer, so a dead
///     one costs nothing and refusing it rejects a valid program;
///   * a discharge's antecedents DECLARE the predicates its consequent proves, so a
///     hypothesis has no clause anywhere and its shape is whatever the discharge says.
///
/// MEASURED, both of them, in review: without this, `(forall(?p), prop(?p) -: prop(?p))`
/// beside a `fact prop(1, 2)` was refused TWICE — a program §5.3 legislates — and
/// `(q(?a) | q(?a, ?a))` was refused while `(q(?a) | absent(?a))` loaded, two dead
/// branches decided oppositely by two checks.
///
/// The walk still DESCENDS everywhere (a dot inside a tolerated branch must still
/// dispatch, and a data slot there must still be name-checked); what this gates is the
/// subgoal SHAPE check alone.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum GoalCommit {
    /// A rule's own top-level body atom. Checked — and its goal children are NOT, unless
    /// it is a `not` (WI-863's descent rule exactly).
    Top,
    /// Reached through a `not`, or through a connective already inside one. Checked, and
    /// so are its goal children.
    UnderNot,
    /// Reached through a bare `or` / `push_choice` / quantifier, or through a discharge.
    /// Walked, never shape-checked.
    Tolerated,
}

impl GoalCommit {
    /// Is a goal at this position one whose deadness this walk refuses?
    pub(super) fn checked(self) -> bool {
        matches!(self, GoalCommit::Top | GoalCommit::UnderNot)
    }

    /// The commitment a GOAL CHILD of a node at `self` inherits, given what that node is.
    /// WI-1034's `collect_undefined_body_goals` gate, verbatim: a `not` opens the scope,
    /// a discharge closes it, and a bare connective leaves its branches to resolution.
    ///
    /// A CONJUNCTION PASSES ITS COMMITMENT THROUGH UNCHANGED, and that is not a fourth
    /// rule but the same one: the reason a bare `or` branch is tolerated is that it may
    /// never need to answer, and a CONJUNCT always does — if it is dead the whole
    /// conjunction is. `a, b` and `a & b` must therefore be equally committed, and
    /// before `push_and` gave `and` a goal reading (WI-20260822-J38JE) they were not:
    /// MEASURED, `l(?x), absent(?x)` was refused and `l(?x) & absent(?x)` loaded clean.
    pub(super) fn child(self, is_not: bool, is_discharge: bool, is_conjunction: bool) -> Self {
        if is_discharge {
            return GoalCommit::Tolerated;
        }
        if is_conjunction {
            return self;
        }
        if self == GoalCommit::UnderNot || is_not {
            GoalCommit::UnderNot
        } else {
            GoalCommit::Tolerated
        }
    }
}

/// WI-1058 — the [`BodyPos`] of each child of `expr`, parallel to
/// [`for_each_child`]'s order, for a node itself reached at `pos`.
///
/// Everything is `Value` unless the node is a GOAL-position application that the ONE
/// slot table ([`KnowledgeBase::goal_slot_readings`]) answers for — which is what keeps
/// a data constructor's fields, and every argument of an ordinary subgoal, out of goal
/// position. Read from that table rather than written here, so the typer is not a fourth
/// hand-written copy of "which arguments are goals" (WI-1034/WI-1046).
pub(super) fn child_body_positions(
    kb: &KnowledgeBase,
    expr: &Expr,
    pos: BodyPos,
    n_children: usize,
) -> SmallVec<[BodyPos; 8]> {
    if pos == BodyPos::Untyped {
        return smallvec::smallvec![BodyPos::Untyped; n_children];
    }
    let mut out: SmallVec<[BodyPos; 8]> = smallvec::smallvec![BodyPos::Value; n_children];
    // A BINDER'S PATTERN is not data. In an operation body these arrive as Pattern-kind
    // occurrences, which `as_expr` answers `None` for and the walk already skips; a RULE
    // body was materialized from a term, so the same pattern arrived as a structural
    // `Expr::Apply` on the parse-level meta-functor (`pattern_var`, `pattern_wildcard`,
    // …) — names the KB declares nothing under, by design. MEASURED on `rule all_pos(?xs)
    // :- all_match(?xs, lambda (x) -> is_pos(x))`, which reported `pattern_var` as an
    // unknown functor (`wi620_paren_lambda_param_test`).
    //
    // WI-20260903-FC2X4 — THE RULE-BODY HALF OF THAT IS HISTORY, and the marking is kept
    // for the reason it was written rather than for the shape it described. A rule's
    // compound expressions are now lowered by the walk that owns their layout, so a rule
    // body's binder pattern IS a `NodeKind::Pattern` and the `as_expr` skip above already
    // covers it. What still reaches here as an `Expr::Apply` on a marker functor is a
    // binder the delegation did not build — a reflect form the AUTHOR wrote, or a form
    // reached at a position the delegation declines — and for those the marking is the
    // only thing keeping a meta-functor out of the value walk.
    for i in pattern_child_indices(expr) {
        if let Some(p) = out.get_mut(i) {
            *p = BodyPos::Untyped;
        }
    }
    let (
        Expr::Apply {
            functor, pos_args, ..
        },
        BodyPos::Goal(commit) | BodyPos::GoalTuple(commit),
    ) = (expr, pos)
    else {
        return out;
    };
    // The wrapper: its positional children ARE the conjuncts, at the wrapper's own
    // commitment (a `tuple` is a punctuation node, not a connective that changes what a
    // dead goal costs). Asked only here, where the slot table said a wrapper belongs.
    if matches!(pos, BodyPos::GoalTuple(_)) && kb.local_name_of(*functor) == "tuple" {
        for p in out.iter_mut().take(pos_args.len()) {
            *p = BodyPos::Goal(commit);
        }
        return out;
    }
    // WI-1034's descent gate, re-asked per child (see [`GoalCommit::child`]).
    let child_commit = commit.child(
        kb.builtin_of(*functor) == Some(crate::kb::resolve::BuiltinTag::Not),
        kb.builtin_of(*functor) == Some(crate::kb::resolve::BuiltinTag::ForallImpl),
        kb.is_goal_conjunction(*functor, pos_args.len()),
    );
    // `for_each_child` yields `pos_args` first, so a slot index is a child index.
    for slot in kb.goal_slot_readings(*functor, pos_args.len()) {
        let Some(p) = out.get_mut(slot.index) else {
            continue;
        };
        *p = match (slot.reading, slot.tuple_wrapped) {
            (crate::kb::SlotReading::Binders, _) => BodyPos::Untyped,
            (_, true) => BodyPos::GoalTuple(child_commit),
            (_, false) => BodyPos::Goal(child_commit),
        };
    }
    out
}

/// WI-20260904-50B2K part (b) — the top-down TYPE HINT for each child of a rule-body
/// DATA term, in [`for_each_child`] order and of the same length as
/// [`child_body_positions`].
///
/// THE `None` THIS CLOSES. WI-1058 does not type-check a `DataTerm` node
/// ([`data_functor_error`] states the three measured reasons), so a child it walks into
/// was typed with `expected: None` — and for a LAMBDA that is the difference between
/// having a binder type and not. `?r <=> apply1(lambda x -> x, 2)` gives the binder no
/// evidence of its own; only `apply1`'s declared `f: Function[A = Int64, B = Int64]` says
/// what `x` is, and until now nothing carried it one level down. The same `None` decided
/// the binder LABELS: [`bind_and_label_pattern`] takes a tuple pattern's labels from the
/// expected type (WI-803), so `apply2(lambda (a, b) -> a - b, (b: 2, a: 1))` had none and
/// zipped its binders to the LITERAL's source order — a WRONG VALUE, not an absent one,
/// which is what
/// `wi_50b2k_binder_inference_test::part_b_a_permuted_named_tuple_binds_a_rule_body_lambdas_binders_by_name`
/// measures (it stood as a `known_gap_` row in `wi_qqpq2_tuple_carrier_test` until this
/// change closed it).
///
/// **NOT A TYPE-CHECK OF THE PARENT, and the distinction is exactly WI-1058's three
/// reasons.** Those are about handing the DATA NODE to `check_apply_iter`: it would lose
/// the node's own expectation, be typed outside its binders' scope, and have its subtree
/// REWRITTEN redex-free into the stored rule. None of that happens here — the parent is
/// still only name-checked, its children are still walked by this walk under the scoping
/// it already had, and nothing is rewritten that was not rewritten before. What crosses
/// is one DECLARED TYPE per slot, read off the callee's signature.
///
/// **ONE OWNER FOR "WHAT DOES THIS SLOT HINT".** The hints come from
/// [`apply_arg_hints`], the same function an OPERATION body's call uses, so a rule-body
/// and an operation-body spelling of one call cannot come to hint differently — which is
/// the asymmetry this ticket exists to remove. That also inherits its narrowness for
/// free: only a lambda / bare reference in a callable slot ([`hof_arg_hint`]), a call in
/// a ground slot, a sort name in a `Type` slot, and a constructor application in a
/// variant slot get anything at all; every other child still gets `None`.
///
/// **IT ADDS NO REWRITING, and that is worth saying because WI-1058's third reason is a
/// rewrite.** A hint is consumed only by a child this walk hands to `type_check_node_at`
/// — a `Checked` dot, a `BodyLessSpecOp`/`Call` atom, a `CompoundExpression` — and three of those
/// four already STORE the re-typed node ([`dispatch_calls_in_occ`]'s `Ok(result) if shape
/// != CallDispatch::Call`), hint or no hint. A `DataTerm` and a `Subgoal` never reach the
/// typer at all, so the hint computed for them is dropped. What an expectation can change
/// is therefore WHICH rewrite an already-rewriting shape produces — a WI-408 some-coercion
/// where the slot is `Option[T = …]`, say — and it changes it toward the reading the same
/// call written in an operation body already gets. `holds(ite(true, 10, 20))` becoming
/// `holds(10)` is the hazard that reason names, and it is a `@[simp]` REDEX fold on a shape
/// this hint cannot reach.
///
/// `known` is EMPTY here, and that is not a stub: it is the map of sibling argument types
/// [`check_apply_iter`] fills from typed results, and this walk has typed no siblings.
/// [`apply_arg_hints`] reads nothing off an empty map — no instantiation, no projection
/// receivers, no argument paths — so a hint that would need a sibling's type is simply not
/// made: the declared type rides through as written.
/// WI-20260904-50B2K — TWO LISTS, ONE SIGNATURE READ, and they answer DIFFERENT
/// questions about the same slots:
///
///   * `.0` THE HINT — what to IMPOSE on this child before typing it. Narrow on purpose
///     (see the paragraphs above): a top-down type is only correct at a handful of shapes.
///   * `.1` THE DECLARATION — what the callee DECLARED here, which every slot with a
///     signature has. This is the CHECK channel, and it is deliberately wider: gating the
///     check on the hint left a collection literal in an `Int64` slot unchecked, so
///     `?r <=> addI([], 1)` loaded where its operation-body twin was refused.
///
/// RETURNED TOGETHER rather than from two functions, which is a cost decision AND a
/// correctness one — /code-review. The `op_record` map lookup and the `params.clone()` are
/// paid ONCE per data term instead of twice on the rule-body hot path, and the two lists
/// cannot come to read a different signature or a different slot mapping, since there is
/// only one of each.
pub(super) fn data_slot_arg_hints(
    kb: &mut KnowledgeBase,
    shape: Option<CallDispatch>,
    expr: &Expr,
    n_children: usize,
) -> (SmallVec<[Option<Value>; 8]>, SmallVec<[Option<Value>; 8]>) {
    // Asked before anything is allocated: this runs at EVERY recursing node of every rule
    // body, and only a data term has a declaration to read.
    if shape != Some(CallDispatch::DataTerm) {
        return (
            smallvec::smallvec![None; n_children],
            smallvec::smallvec![None; n_children],
        );
    }
    let unhinted: SmallVec<[Option<Value>; 8]> = smallvec::smallvec![None; n_children];
    let nothing = || (unhinted.clone(), unhinted.clone());
    let Expr::Apply {
        functor,
        pos_args,
        named_args,
        ..
    } = expr
    else {
        return nothing();
    };
    // THE HINT READS AN OPERATION'S PARAMETERS AND DELIBERATELY NOT AN ENTITY'S FIELDS;
    // THE CHECK READS BOTH. Why the two lists part, and what measured it, is stated where
    // they actually part — at the `or_else` below.
    //
    // READ OFF THE CACHED SIGNATURE, NOT THROUGH [`lookup_operation_info_full`], and that
    // is a cost decision with teeth rather than a style one: that function's fast path is
    // the same `op_record` map read, but a symbol with NO record falls through to a
    // LINEAR SCAN of every `OperationInfo` fact — and "no record" is every data term
    // headed by an entity or a plain predicate, which is most of what a rule body is made
    // of. The map read is the gate `type_rule_bodies`' goal walk already calls "cheap map
    // lookup" at its own version of this question.
    let op_params: Option<Vec<(Symbol, Value)>> = kb
        .op_record(*functor)
        .and_then(|r| r.signature.as_ref())
        .map(|sig| sig.params.clone());
    // THE CHECK READS AN ENTITY'S FIELDS TOO; THE HINT DOES NOT — and the two lists part
    // here rather than sharing one `params`, which is the whole reason they are computed
    // together. A HINT imposes a type before the child is typed, and the constructor chain
    // has no lambda arm (`arrow_slot_arg_hint` reads a bare operation NAME), so hinting an
    // entity field would make a build behave differently from its operation-body twin —
    // this ticket's own asymmetry pointing the other way. A CHECK imposes nothing: it
    // compares what the child turned out to be against what the field DECLARES, which is
    // exactly what the operation-body spelling of the same build already does.
    //
    // THE HINT CHAINS ARE NOT THE SAME ONE, which is why only the CHECK widens: a
    // constructor's fields hint through [`arrow_slot_arg_hint`] and the `*_from_ctor`
    // readings, which have no lambda arm at all — [`hof_arg_hint`] is the operation
    // chain's. Running an entity's fields through THAT chain would hint a rule-body
    // constructor's lambda field where the operation-body spelling hints nothing, which is
    // this ticket's own asymmetry pointing the other way.
    //
    // MEASURED, and the row that pinned the old SYMMETRIC gap is what caught it: once the
    // arrow began reflecting its body (part (c)'s first slice),
    // `runit(holder(f: lambda x -> takes_str(x)), 2)` was refused in an operation body and
    // still LOADED in a rule body — that row failing on its `entop` arm alone, which is
    // precisely the "if only one does, an asymmetry has been created" its own message
    // warned about. Now pinned by `wi_50b2k_binder_inference_test::
    // an_entity_field_lambda_is_refused_in_both_bodies_once_its_body_pins_the_binder`.
    //
    // `op_params` IS CLONED ONCE MORE HERE and that is the cheap half of the trade: the
    // alternative is reading the signature twice, which this function exists to avoid.
    let Some(params) = op_params
        .clone()
        .or_else(|| kb.entity_field_types(*functor).map(|f| f.to_vec()))
    else {
        return nothing();
    };
    let (pos_hints, named_hints) = apply_arg_hints(
        kb,
        *functor,
        op_params.as_ref(),
        pos_args,
        named_args,
        &HashMap::new(),
        None,
        None,
    );
    let mut out: SmallVec<[Option<Value>; 8]> = pos_hints.into_iter().chain(named_hints).collect();
    // ASSERTED, NOT PADDED. `for_each_child` yields `pos_args` then `named_args` and
    // `apply_arg_hints` returns them in that order, so the two lists are aligned by
    // construction — and a `resize` here would keep them aligned by SLIDING, which is how
    // a hint silently lands on the wrong slot. If an `Expr::Apply` ever grows a child that
    // is not one of its arguments, this is where the walk must be told about it.
    // `assert_eq!`, NOT `debug_assert_eq!` — /code-review found the release hole. The
    // caller zips `children`, `child_pos` and this list, and a `zip` TRUNCATES to the
    // shortest: a short hint list would silently drop the tail children from the walk,
    // and a long one would reach `reassemble` and panic out of bounds inside
    // `ChildCursor::take` with nothing naming this site. Two `usize`s, once per data term.
    assert_eq!(
        out.len(),
        n_children,
        "WI-20260904-50B2K: a data term's hint list must be its child list, one per slot",
    );
    // A QUOTE's content is held as written, and an operation's name there is that name
    // (`check_bare_ref`'s quoted arm), whose `Term` this walk hands it as the operation-body
    // walk does ([`quoted_field_hint`]; proposal 068 §1.3, WI-20261128-XFD17). The one entity
    // field that is hinted: the operation-body twin hints it the same way, so the asymmetry
    // above does not arise. The check below reads the field's `Term` as for any entity.
    if kb.is_quote_functor(*functor) {
        for (slot, (label, arg)) in out[pos_args.len()..].iter_mut().zip(named_args.iter()) {
            if let Some(hint) = quoted_field_hint(kb, *functor, *label, arg) {
                *slot = Some(hint);
            }
        }
    }
    // AND THE DECLARATIONS, over the same `params` and through the CALL PATH'S OWN slot
    // owners — [`positional_param_indices`] (the rank-among-NOT-named rule,
    // WI-20260827-1F0QP) and [`match_named_arg_param`] (a written label against a
    // possibly-qualified parameter, by `same_label`). A raw index zip here was this
    // channel's first cut and was WRONG, driven: a named argument CONSUMES a parameter, so
    // in `f3(lambda x -> x, a: 1)` over `f3(a: Int64, b: Function[…])` the lambda is
    // parameter `b`, and reading `params[0]` compared it against `a: Int64` and REFUSED a
    // program its operation-body twin accepts — the exact asymmetry this ticket exists to
    // remove, created by the check meant to close one. `Symbol` equality for the named
    // lookup was the same defect quieter: it finds nothing and SKIPS the check.
    let slots = positional_param_indices(kb, &params, pos_args.len(), named_args);
    let declared: SmallVec<[Option<Value>; 8]> = slots
        .iter()
        .map(|slot| slot.and_then(|i| params.get(i)).map(|(_, t)| t.clone()))
        .chain(
            named_args
                .iter()
                .map(|(name, _)| match_named_arg_param(kb, &params, *name).map(|(_, t)| t.clone())),
        )
        .collect();
    assert_eq!(
        declared.len(),
        n_children,
        "WI-20260904-50B2K: a data term's declared-type list must be its child list, \
         one per slot"
    );
    (out, declared)
}

/// WI-1058 — the child indices of `expr` (in [`for_each_child`] order) that hold a
/// binding PATTERN rather than a value. Kept beside `for_each_child`'s arms in spirit:
/// every constructor that binds is listed, so a new binder form is a visible omission
/// here rather than a silent mis-typing of its pattern.
pub(super) fn pattern_child_indices(expr: &Expr) -> SmallVec<[usize; 4]> {
    let mut out = SmallVec::new();
    match expr {
        // `f(pattern)` / `f(pattern, body)` — the pattern is child 0. `LambdaWithin` is
        // the requirement-carrying form of the same binder (WI-222/WI-237) and binds
        // identically; review-found, and the reason this list is written out rather than
        // derived is that a missing row is silent.
        Expr::Lambda { .. } | Expr::Let { .. } | Expr::LambdaWithin { .. } => out.push(0),
        // `scrutinee`, then per branch: pattern, body, and a guard when present.
        Expr::Match { branches, .. } => {
            let mut i = 1;
            for b in branches.iter() {
                out.push(i);
                i += 2 + usize::from(b.guard.is_some());
            }
        }
        _ => {}
    }
    out
}

/// WI-1058 — is this rule-body node an ARROW TYPE written as a term?
///
/// A rule body's argument slots hold TERMS, and in this language a type IS a term with
/// logical variables in it — `?t <=> (?a -> ?b)`, `?t <=> (Int64 -> Int64 @ {})`. The
/// arrow family ([`crate::parse::pratt::is_arrow_functor`], the ONE owner of "which
/// spellings `->`/`@` mint") is minted by the pratt desugar and declared NOWHERE, so the
/// data-slot name check ([`data_functor_error`]) would report every arrow type as a name
/// that resolves to nothing. The node itself is therefore not dispatched.
///
/// WHAT IT HOLDS IS DATA, as a tuple's components are: a sort name there is the type value
/// the rule-body walk records it as, and a call is a call in a value slot — typed, and
/// refused, as any other (kernel-language §5.3). Its interior was [`BodyPos::Untyped`]
/// while the evaluator ran the calls in it: `?t <=> Int64 -> plus1("a")` and `?t <=> Int64 ->
/// stamp()` loaded, to fault and to be declined at run time, where their twins outside the
/// arrow are refused at load.
///
/// **NARROW ON PURPOSE, and the first cut was not.** It also answered `true` for any
/// `has_kind(Sort)` functor, to keep a parameterized type application (`Holder[T =
/// Int64]`) out of the walk. That was a real requirement of an earlier design — one that
/// TYPE-CHECKED a data slot — and it survived into a design that does not, where it was
/// no longer paying for anything and was silently WIDE: an eponymous `sort E { entity
/// E(…) }` and a free-standing `entity E(…)` both carry `Sort` (WI-926), so every
/// constructor written in a data slot switched the walk off for its whole subtree.
/// MEASURED by driving the two spellings side by side: `here1(V1(v: bogusA(?x)))` was
/// refused and `here1(K1(v: bogusB(?x)))` — differing only in that `K1` is free-standing
/// — loaded clean, and a `?p.bogusmember()` dot inside one stopped being dispatched at
/// all. Found in review; the sort reading it was standing in for now lives where it
/// belongs, as a GOAL-position rung in [`call_dispatch_shape`] (an instance CLAIM is not
/// a subgoal), and a sort-headed term in a data slot is an ordinary
/// [`CallDispatch::DataTerm`] whose functor resolves.
pub(super) fn rule_body_type_term(kb: &KnowledgeBase, expr: &Expr) -> bool {
    let Expr::Apply { functor, .. } = expr else {
        return false;
    };
    crate::parse::pratt::is_arrow_functor(kb.local_name_of(*functor))
}

/// WI-1056 — the deliberately-tolerated failure, asked at both places
/// [`dispatch_calls_in_occ`] can meet one: on a `Checked` shape's whole error, and on each
/// LEAF a recursing body-less atom's type-check produced. Two spellings of an exemption is
/// how an exemption silently stops applying — the leaf form is the one WI-1043's narrow
/// policy never had to ask, and it is exactly where the corpus lives.
///
/// It is a case the typer CANNOT decide rather than one it declines to report, and there is
/// one. (A dot whose receiver has no type was another since WI-282, left to the search as the
/// text it is. No part of the search decides a dot: `===`, `!==` and `<=>` compared it as data,
/// each a definite answer. It is refused since WI-20261105-MP9C8, and so is `Expr.dot_apply(…)`
/// written in a goal, which is the same dot.)
///
/// **An EQUATION-INTRODUCED functor applied in a rule body** (WI-898's question asked on
/// the rule-body side; see `check_apply_iter`'s arm for where it is raised and why it must
/// stay an `Err`). `ite` is the live case and it is not an accident of the stdlib:
/// `bool.anthill` argues that `ite` CANNOT be an operation, because an operation would
/// evaluate both branches. So there is no signature to check the call against, and its
/// `@[simp]` clauses give a type only per redex — the typer has no reading, and inventing
/// one is worse than having none (measured: a fresh type var unpinned the enclosing `=`
/// goal's carrier and refused the program for ambiguous dispatch instead). Reporting it
/// would refuse `rule clamp(?x, ?r) :- ?r = ite(gte(?x, 0), ?x, 0)`, a program smt-gen
/// lowers to `(ite …)` today, and whose twin in a rule HEAD this walk never even visits.
/// The exemption is on the RESOLVED functor: a bare `ite` with no `import
/// anthill.prelude.Bool.{ite}` interns bare, carries no kind, and is still refused —
/// correctly, since without the import it reaches none of the `@[simp]` rules either.
///
/// APPLIED TO BOTH SHAPES, and that was questioned in review as an unmeasured extension —
/// it is deliberate, and here is the case. `rule r(?v, ?c) :- ?v = Wv(n: 1).foo(ite(?c, 1,
/// 0))` puts the same untypeable functor in an argument of a DOT on a KNOWN receiver: that
/// dot is a `Checked` shape, `collect_arg_errors` hands back its one failing argument's
/// error unwrapped, and without the exemption on this side the program is refused for a
/// reason that is not about the dot. It is the same expression in the same position as the
/// body-less case, so one exemption covers it. What that costs is real and worth naming:
/// the enclosing call is then not checked or dispatched either, because its argument has
/// no type.
///
/// WHAT IT DOES NOT CHECK, stated rather than left to be discovered: nothing about the
/// call's TYPE survives. WI-1058 took the ARITY half, which this paragraph used to
/// concede as well ("`rule r(?x, ?r) :- ?r = ite(?x)` loads clean against a three-argument
/// functor") — a `@[simp]` rewrite fires by MATCHING a stored LHS, so a redex at an arity
/// no LHS has can never fire, and [`data_functor_error`] refuses it through the same
/// `unmatchable_shape_error` the subgoal check uses. What is still not derived is the
/// TYPE: the enclosing `=` goal's right-hand side stays unknown, which is why this
/// exemption stands and why the atom around it is still not decided. Deriving a type from
/// a functor's `@[simp]` clauses is what would retire it, and no ticket owns that yet.
fn undecidable_by_this_typer(e: &TypeError) -> bool {
    matches!(e, TypeError::UnreducedEquationFunctor { .. })
}

/// WI-1056 — is `leaf` a report `errors` already carries?
///
/// **A REGRESSION GUARD, not tidiness**, and it is the clause that replaces WI-1043's
/// `own_call_tie`. [`dispatch_calls_in_occ`] both RECURSES into a body-less atom and then
/// type-checks the whole atom, so every failure inside one is derived once by the
/// descendant that owns it and again by each body-less ancestor. `=` goals load as
/// `PartialEq.eq` calls and arithmetic loads as `Numeric` calls, so the ancestors nest:
/// MEASURED on `safety_common.anthill:277` (`?dx = ?p1.position.x - ?p2.position.x`), one
/// dot reported TWICE — once from the enclosing `-` and once from the enclosing `=`. That
/// is the same defect WI-1043 found for a nested TIE and fixed with an (op, span) identity
/// on this node's own call; the widened policy cannot use that identity, because a failure
/// belonging to a descendant that is NOT itself a decided shape has no other reporter and
/// must survive.
///
/// KEYED ON WHAT THE USER SEES — `(span, format)`, the rendered report — because that is
/// exactly the claim being deduplicated: two errors that print identically at one source
/// location ARE one report, whatever internal shape produced them. `TypeError` has no
/// `PartialEq` (it carries `Value`s), and a coarser key (the variant + span) would collapse
/// two genuinely different findings at one span.
///
/// FLATTENS the already-pushed errors, because a `Checked` shape pushes its `Multiple`
/// intact while this shape pushes leaves: without it a leaf inside a dot's aggregate would
/// not be recognised and the duplicate would come back.
///
/// O(n²) over the reports of ONE rule body, on the failure path only — a load that reaches
/// it is already being refused.
fn already_reported(kb: &KnowledgeBase, reported_beneath: &[TypeError], leaf: &TypeError) -> bool {
    let key = (leaf.span(kb), leaf.format(kb));
    reported_beneath.iter().any(|e| {
        e.clone()
            .flatten()
            .iter()
            .any(|l| (l.span(kb), l.format(kb)) == key)
    })
}

/// WI-1043 — WHICH shape [`dispatch_calls_in_occ`] is deciding: it governs whether the
/// walk RECURSES into the node before deciding it, whether it is type-checked at all, and
/// how a failure is reported. Five shapes reach `type_check_node` — `Checked` and
/// `BodyLessSpecOp` (WI-282 / WI-1026 / WI-1043), `Call` (WI-1058), `CompoundExpression`
/// (WI-20260903-FC2X4) and `Fragment` (068 C1c); the two WI-1058 added for a goal and a
/// data term do NOT reach it — they are CHECKED, not typed.
///
/// WI-1056 retired the third distinction this carried — `reports_every_failure`, WI-1043's
/// narrowing to the two 058 TIES of the deciding call. That clause was what let WI-1043
/// ship: an `=` goal loads as a call on the body-less `PartialEq.eq`, so this shape is
/// most of what a rule body is made of, and a rule body had never been type-checked
/// (`type_rule_bodies` decides dispatch; it does not check types). MEASURED PER LOAD at
/// the acting arm (2026-08-08): **133** newly decided body-less call sites on a
/// whole-corpus load — stdlib + host bindings + `examples/` + `anthill-todo` +
/// `anthill-testcases`, 28 of them on stdlib + bindings alone — whose failures were **19
/// leaf errors** (15 `DotDispatchNoMatch`, 2 `TypeMismatch`, 2 `UnknownApplyFunctor`,
/// **zero** dispatch verdicts), rendering as 7 load errors in 4 files, every one a program
/// that loaded and ran. WI-1056 decided all of them — see [`dispatch_calls_in_occ`]'s doc
/// for the three defects that had to be FIXED and the one exemption that stands — so the
/// narrowing has nothing left to withhold and the shape now reports what it finds.
///
/// WI-1058 added the last two, and with them the widening this enum's comment had been
/// promising since WI-1043: every `Expr::Apply` a rule body carries is now decided, as
/// a `Call` where it is DATA and as a `Subgoal` where it is a GOAL.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum CallDispatch {
    /// An `Expr::DotApply` (WI-282) or a direct call on a DEFAULTED spec op (WI-1026).
    /// Does NOT recurse: `type_check_node` owns its subtree and reports all of it.
    Checked,
    /// WI-1043 — a direct call on a BODY-LESS spec op. RECURSES first (see
    /// [`dispatch_calls_in_occ`]), then decides the whole atom.
    BodyLessSpecOp,
    /// WI-1058 — a FACT PATTERN at goal position: an entity-headed atom, whose shape is
    /// the entity's DECLARED field schema. Same policy as [`Self::BodyLessSpecOp`]:
    /// recurse, then type the node, reporting leaf by leaf.
    Call,
    /// WI-1058 — a GOAL whose functor heads clauses: an atom the resolver PROVES, not a
    /// call to type. Recurses into its arguments, then asks the one question a
    /// signature-directed check cannot: could any of those clauses match this atom at
    /// all ([`subgoal_shape_error`])? Never reaches `type_check_node` — a subgoal has no
    /// signature, and inventing one is what made every subgoal in the corpus die as
    /// `UnknownApplyFunctor`.
    Subgoal,
    /// WI-1058 — a compound term in a DATA slot. Checked for ONE thing, that its functor
    /// NAMES something ([`data_functor_error`]); never type-checked, for three measured
    /// reasons stated at [`call_dispatch_shape`].
    DataTerm,
    /// WI-20260903-FC2X4 — a COMPOUND EXPRESSION (`lambda` / `let` / `match` / `if`),
    /// typed whole as the operation body it is evaluated as. Same policy as
    /// [`Self::Checked`]: does NOT recurse — `type_check_node`'s own arms bind a binder's
    /// pattern into Γ (`bind_and_label_pattern`) and type the subtree under it, which is
    /// the one place in the typer that knows how — and reports leaf by leaf.
    CompoundExpression,
    /// An operation's application in a value slot, or the goal that is an operation's
    /// call: a fragment (068 §3), typed whole as an operation body is, equations on, and
    /// stored rewritten (068-implementation §6.2, decision 4). Same policy as
    /// [`Self::Checked`].
    Fragment,
}

/// The top-level goal `goal` of a clause's body, a query or a guard, with its calls dispatched
/// ([`walk_calls_in_occ`]) and what its `Option` slots hold settled ([`settle_option_slots`]).
pub(super) fn dispatch_calls_in_occ(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    simp: &(bool, Vec<RuleId>),
    goal: &Rc<NodeOccurrence>,
    rule_sym: Option<Symbol>,
    errors: &mut Vec<TypeError>,
) -> Rc<NodeOccurrence> {
    let mark = errors.len();
    let pos = BodyPos::Goal(GoalCommit::Top);
    // A top-level goal sits in no slot, so nothing hints or declares a type for it.
    let walked = walk_calls_in_occ(kb, env, simp, goal, pos, rule_sym, None, None, errors);
    if errors.len() > mark {
        return walked;
    }
    settle_option_slots(kb, env, &walked, None, pos, rule_sym, errors)
}

/// WI-20261227-0H77H — THE `some`-COERCION OF A COMPUTED VALUE (kernel-language §4.4), over the
/// atom `occ` as the dispatch walk leaves it: a value that is the payload of the `Option` slot it
/// stands in — a construction's field, a call's parameter — goes in as `some(…)`, as in an
/// operation body, and one that is an `Option` stays. A value whose type nothing gives is refused:
/// it may be the payload, which stored bare no clause would meet, with no message.
///
/// ONE PASS OVER WHAT IS STORED, and not a step of each shape the walk decides. What the typer
/// typed whole and the walk stored holds its `some(…)` already. The rest is stored as written — a
/// fact pattern and a data term, whose typing is redex-free and would change what the clause means
/// ([`CallDispatch::Call`]), and a call the typer has no reading of ([`undecidable_by_this_typer`])
/// — and what a slot of it holds is asked here, at any depth. A slot of a relation's goal takes
/// nothing: nothing types that goal as a call.
///
/// `payloads` is what the typing of the atom `occ` stands in found, where it types: the field a
/// construction fills may be what says that its own field holds options ([`option_payload_hint`]),
/// which its typing alone does not know.
fn settle_option_slots(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    payloads: Option<&OptionPayloads>,
    pos: BodyPos,
    rule_sym: Option<Symbol>,
    errors: &mut Vec<TypeError>,
) -> Rc<NodeOccurrence> {
    let Some(expr) = occ.as_expr() else {
        return Rc::clone(occ);
    };
    // Stamped, it is a typing's own node. A quote holds code as written.
    let quote = expr_call_parts(expr).is_some_and(|(functor, ..)| kb.is_quote_functor(functor));
    if quote
        || pos == BodyPos::Untyped
        || rule_body_type_term(kb, expr)
        || occ.inferred_type().is_some()
    {
        return Rc::clone(occ);
    }
    let written = children_of(occ);
    if written.is_empty() {
        return Rc::clone(occ);
    }
    let relation = matches!(
        call_dispatch_shape(kb, occ, pos),
        None | Some(CallDispatch::Subgoal)
    );
    let own = (payloads.is_none()
        && !relation
        && written
            .iter()
            .any(|c| fills_an_option_field_with_a_computed_value(kb, c)))
    .then(|| option_payloads_in(kb, env, occ))
    .flatten();
    let payloads = payloads.or(own.as_ref());
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(written.len());
    for (i, pos) in child_body_positions(kb, expr, pos, written.len())
        .into_iter()
        .enumerate()
    {
        children.push(settle_option_slots(
            kb,
            env,
            &written[i],
            payloads,
            pos,
            rule_sym,
            errors,
        ));
    }
    if !relation {
        put_computed_payloads_in_some(kb, env, occ, payloads, &mut children, rule_sym, errors);
    }
    if children.iter().zip(&written).all(|(a, b)| Rc::ptr_eq(a, b)) {
        return Rc::clone(occ);
    }
    crate::kb::simp_rewrite::reassemble(occ, &children)
}

/// The children of `node`, in [`for_each_child`]'s order.
pub(super) fn children_of(node: &Rc<NodeOccurrence>) -> Vec<Rc<NodeOccurrence>> {
    let mut children = Vec::new();
    if let Some(expr) = node.as_expr() {
        for_each_child(expr, |c| children.push(Rc::clone(c)));
    }
    children
}

/// [`settle_option_slots`] of the application `occ`'s own slots, its arguments in `children`.
/// Typed whole where it types (`payloads`, where what it stands in did): an argument beside the
/// value may be what fixes the slot's type. Otherwise each value is asked for its own.
fn put_computed_payloads_in_some(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    payloads: Option<&OptionPayloads>,
    children: &mut [Rc<NodeOccurrence>],
    rule_sym: Option<Symbol>,
    errors: &mut Vec<TypeError>,
) {
    let Some(functor) = head_of(occ) else { return };
    if is_reflect_syntax(kb, functor) {
        return;
    }
    let expr = occ.as_expr().expect("it has a functor");
    let (_, declared) = data_slot_arg_hints(kb, Some(CallDispatch::DataTerm), expr, children.len());
    let slots: Vec<(usize, Value)> = declared
        .into_iter()
        .enumerate()
        .filter_map(|(i, slot)| Some((i, slot?)))
        .filter(|(i, slot)| is_computed(kb, slot, &children[*i]))
        .collect();
    if slots.is_empty() {
        return;
    }
    // What was typed: `occ` as written, or as its arguments are now.
    let (typed, own) = match payloads {
        Some(_) => (children_of(occ), None),
        None => {
            let whole = crate::kb::simp_rewrite::reassemble(occ, children);
            (children_of(&whole), option_payloads_in(kb, env, &whole))
        }
    };
    if let Some(payloads) = payloads.or(own.as_ref()) {
        for (i, _) in slots {
            if let Some(slot) = payloads.slot_of(&typed[i]) {
                children[i] = synthesize_some_wrap(kb, &children[i], slot);
            }
        }
        return;
    }
    let calls = env.as_fragment();
    for (i, slot) in slots {
        match computed_at_option(kb, calls.as_ref().unwrap_or(env), &slot, &children[i]) {
            ComputedAtOption::Own => {}
            ComputedAtOption::Payload(_) => {
                children[i] = synthesize_some_wrap(kb, &children[i], &slot);
            }
            ComputedAtOption::Unknown => errors.push(TypeError::Other {
                site: TypeError::here(),
                span: Some(children[i].span.span),
                context: TypeErrorContext::rule(rule_sym.unwrap_or(functor), RuleField::Body),
                expected: type_display_name_value(kb, &slot),
                actual: undecided_payload("a value", GIVEN_BY_A_GOAL),
            }),
        }
    }
}

/// The functor `node` applies.
pub(super) fn head_of(node: &Rc<NodeOccurrence>) -> Option<Symbol> {
    node.as_expr()
        .and_then(expr_call_parts)
        .map(|parts| parts.0)
}

/// What the typing of `whole` in `env` puts in a `some(…)`, at any depth of it; `None` where it does
/// not type.
pub(super) fn option_payloads_in(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    whole: &Rc<NodeOccurrence>,
) -> Option<OptionPayloads> {
    let mut env = env.clone();
    env.collect_option_payloads();
    probed_typing(kb, &env, whole)?;
    Some(env.take_option_payloads())
}

/// Is `value`, written at a slot declared `slot`, one whose type says whether it is the payload of
/// an `Option` there? A variable is the slot's value, and so is an option written out
/// ([`asked_at_option`]); what the loader knows for data it has put in its `some(…)`, and a literal
/// it has not is held to the slot as it stands.
pub(super) fn is_computed(kb: &KnowledgeBase, slot: &Value, value: &Rc<NodeOccurrence>) -> bool {
    is_option_type(kb, slot)
        && asked_at_option(kb, slot, &Value::Node(Rc::clone(value))).is_some_and(
            |asked| match asked.value.head(kb) {
                ViewHead::Var(_) => false,
                ViewHead::Const(_) => asked.in_some && asked.holds_unknown,
                _ => true,
            },
        )
}

/// What a computed value is in the `Option` slot it stands in.
pub(super) enum ComputedAtOption {
    /// The slot's own value.
    Own,
    /// What the slot's `Option` holds, of this type.
    Payload(Value),
    /// Nothing gives its type, and it may be either.
    Unknown,
}

/// [`ComputedAtOption`] of `value` at `slot`, by its type in `env`; a call that does not type there
/// — `kindo(1, Int64)`, whose type argument a contract holds as a name — by its operation's
/// declared result.
pub(super) fn computed_at_option(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    slot: &Value,
    value: &Rc<NodeOccurrence>,
) -> ComputedAtOption {
    let gives = probed_typing(kb, env, value)
        .map(|typed| typed.ty)
        .or_else(|| declared_result(kb, value));
    at_option(kb, &Substitution::new(), slot, gives, value)
}

/// What the operation `call` calls is declared to give, where the declaration says it: not a type
/// that a type constructor computes from the call's arguments.
fn declared_result(kb: &KnowledgeBase, call: &Rc<NodeOccurrence>) -> Option<Value> {
    let result = lookup_operation_info_full(kb, head_of(call)?)?.return_type;
    let computed = return_reducible_ctors(kb, &result).contains(&true);
    (!computed).then_some(result)
}

/// [`ComputedAtOption`] of `value`, which `gives` this type, read under `subst`.
fn at_option(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    slot: &Value,
    gives: Option<Value>,
    value: &Rc<NodeOccurrence>,
) -> ComputedAtOption {
    match gives {
        Some(ty) if some_payload_slot(kb, subst, slot, &ty).is_some() => {
            ComputedAtOption::Payload(ty)
        }
        Some(ty) if !payload_is_undecided(kb, subst, slot, &ty) => ComputedAtOption::Own,
        _ => match payload_of_no_option(kb, subst, slot, value) {
            Some(payload) => ComputedAtOption::Payload(payload),
            None if written_for_the_slot(kb, subst, slot, value) => ComputedAtOption::Own,
            None => ComputedAtOption::Unknown,
        },
    }
}

/// Is `value`, which nothing gives a type, written `some(…)` where nothing says under `subst` that
/// `slot` holds options? It is read as written then, the slot's own: `some(ite(?c, 1, 2))` at the
/// `v: Option[T = E]` of a `bx`, whether or not the clause fixes `E`.
fn written_for_the_slot(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    slot: &Value,
    value: &Rc<NodeOccurrence>,
) -> bool {
    let slot = walk_type_deep_value(kb, subst, slot);
    asked_at_option(kb, &slot, &Value::Node(Rc::clone(value)))
        .is_none_or(|asked| asked.in_some && asked.holds_unknown)
}

/// Is `functor` a compound expression's: a `lambda`, a `let`, a `match` or an `if`?
fn is_compound_expression(kb: &KnowledgeBase, functor: Symbol) -> bool {
    let name = kb.qualified_name_of(functor);
    [dt::LAMBDA_EXPR, dt::LET_EXPR, dt::MATCH_EXPR, dt::IF_EXPR]
        .iter()
        .any(|form| name == dt::qualified(form))
}

/// `occ` typed in `env` for its typing alone: what that reports of a precondition, or parks or
/// queues for a later pass, is taken back, as for a contract typed ahead of its body
/// ([`type_contracts_ahead`]). The call `pos(n)`, whose `requires` the contract it is written in
/// guarantees, is no error of that contract. `None` where it does not type.
pub(super) fn probed_typing(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
) -> Option<TypeResult> {
    let mut env = env.clone();
    env.collect_deferred_preconditions();
    let parked = kb.unsuppliable_requirements.len();
    let waiting = kb.pending_citation_routes.len();
    let typed = type_check_node(kb, &env, occ, None);
    drop(env.take_deferred_preconditions());
    kb.unsuppliable_requirements.truncate(parked);
    kb.pending_citation_routes.truncate(waiting);
    typed.ok()
}

/// The goal `f(args, ?r)` on an operation, stored as `?r <=> <the call rewritten>` when an
/// equation rewrites `f(args)` — typed as the call is in a value slot, and returned with that
/// typing, or the error typing the call. `None` where the goal is not that spelling, no
/// equation's left side is headed by `f`, or the call keeps its operation: the goal is then
/// typed as written, with its result column.
fn rewritten_functional_goal(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    simp: &(bool, Vec<RuleId>),
    goal: &Rc<NodeOccurrence>,
) -> Option<Result<(Rc<NodeOccurrence>, TypeResult), TypeError>> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        type_args,
        recv_type,
    }) = goal.as_expr()
    else {
        return None;
    };
    let declared = kb.op_record(*functor)?.signature.as_ref()?.params.len();
    if !named_args.is_empty() || pos_args.len() != declared + 1 {
        return None;
    }
    // Only a call an equation may rewrite, one whose left side `functor` heads: for any other
    // the goal typed as written is the call's typing, and its result column is read there.
    let rewritable = simp.0
        && simp
            .1
            .iter()
            .any(|&rid| crate::kb::simp_rewrite::stored_lhs_functor(kb, rid) == Some(*functor));
    if !rewritable {
        return None;
    }
    let (result, args) = pos_args.split_last()?;
    let call = goal.rebuilt_expr(Expr::Apply {
        functor: *functor,
        pos_args: args.to_vec(),
        named_args: Vec::new(),
        type_args: type_args.clone(),
        recv_type: recv_type.clone(),
    });
    let typed = type_check_node_gated_at(
        kb,
        env,
        &call,
        None,
        simp.0,
        &simp.1,
        NodePos::Value,
        FlowEnv::empty(),
    );
    let typed = match typed {
        Ok(typed) => typed,
        Err(e) => return Some(Err(e)),
    };
    if matches!(typed.node.as_expr(), Some(Expr::Apply { functor: f, .. }) if f == functor) {
        return None;
    }
    let unify = kb.unify_functor();
    let stored = goal.rebuilt_expr(Expr::Apply {
        functor: unify,
        pos_args: vec![Rc::clone(result), Rc::clone(&typed.node)],
        named_args: Vec::new(),
        type_args: Vec::new(),
        recv_type: None,
    });
    Some(Ok((stored, typed)))
}

/// The effects a call typed in a rule body performs: its row masked as at an operation's
/// boundary, with the call's value for the operation's result, less `Error` and less an
/// open row variable, which names no effect — and whether the row holds one.
fn performed_in_a_rule_body(kb: &mut KnowledgeBase, result: &TypeResult) -> (Vec<Value>, bool) {
    let mut out = Vec::new();
    let mut open = false;
    let mut regions = None;
    // A write charged to a pool is performed as written: the rule body performs it.
    let mut charged =
        charge_local_writes(kb, &result.env, &None, ScopeEnd::Final, 0, &result.effects);
    charged.extend(result.env.take_pool_writes().into_iter().map(|w| w.label));
    for e in charged {
        if extract_effect_resource_sym(kb, &e)
            .is_some_and(|r| crate::kb::region::is_result_region_sym(kb, r))
        {
            let regions = regions.get_or_insert_with(|| crate::kb::region::region_sorts(kb));
            if !crate::kb::region::result_type_admits_region(kb, &result.ty, regions) {
                continue;
            }
        }
        let atoms = explode_incurred_effect_row(kb, &e).unwrap_or_else(|| vec![e]);
        for a in atoms {
            match row_member(kb, &a) {
                RowMember::Effect => out.push(a),
                RowMember::Open => open = true,
                RowMember::Error => {}
            }
        }
    }
    (out, open)
}

/// What a member of an incurred row is to a rule body.
enum RowMember {
    /// An effect it performs.
    Effect,
    /// `Error`, which a rule body propagates.
    Error,
    /// A row parameter or variable, which names no effect.
    Open,
}

fn row_member(kb: &KnowledgeBase, a: &Value) -> RowMember {
    if kb.effect_member_is_error(a) {
        RowMember::Error
    } else if kb.effect_member_is_parametric(a) || is_type_param_view(kb, a) {
        RowMember::Open
    } else {
        RowMember::Effect
    }
}

/// The row of a function type, as its members; `None` for a type that is no function.
fn function_row(kb: &mut KnowledgeBase, ty: &Value) -> Option<Vec<Value>> {
    if !type_is_callable(kb, ty) {
        return None;
    }
    let (_, _, row) = arrow_parts(kb, ty)?;
    Some(match row {
        Some(row) => explode_incurred_effect_row(kb, &row).unwrap_or_else(|| vec![row]),
        None => Vec::new(),
    })
}

/// The effects a function of type `ty` performs when it is applied — its row, less `Error`
/// and an open row variable — or `None` for a type that is no function.
fn performed_by_function(kb: &mut KnowledgeBase, ty: &Value) -> Option<Vec<Value>> {
    let row = function_row(kb, ty)?;
    Some(row.into_iter().filter(|a| matches!(row_member(kb, a), RowMember::Effect)).collect())
}

/// The effects a value of type `ty` can hand on in a function it holds: a function's own row,
/// and those of the functions a data sort's fields, a type's arguments or a tuple's fields
/// hold — `Error`, a parameter and an open row variable naming none. A field's row written over
/// the sort's own parameter is read at the argument the type gives it (`Box2[R = {Clock}]`'s
/// `f: () -> String @ {R}`). A function's own parameters and result are what its later caller
/// supplies and receives, not what it holds.
fn effects_held(kb: &mut KnowledgeBase, ty: &Value) -> Vec<Value> {
    fn push_effect(kb: &KnowledgeBase, a: Value, out: &mut Vec<Value>) {
        if matches!(row_member(kb, &a), RowMember::Effect)
            && !out.iter().any(|o| views_structurally_equal(kb, o, &a))
        {
            out.push(a);
        }
    }
    fn walk(
        kb: &mut KnowledgeBase,
        ty: &Value,
        args: &[(Symbol, Value)],
        visiting: &mut HashSet<Symbol>,
        out: &mut Vec<Value>,
    ) {
        if let Some(row) = function_row(kb, ty) {
            for a in row {
                // The parameter as the field names it: by its symbol, or as its canonical
                // variable.
                let bound = args
                    .iter()
                    .find(|(p, _)| {
                        view_ref_symbol(kb, &a) == Some(*p)
                            || kb
                                .canonical_type_param_var(*p)
                                .is_some_and(|v| views_structurally_equal(kb, &a, &Value::term(v)))
                    })
                    .map(|(_, v)| v.clone());
                match bound {
                    Some(bound) => {
                        for b in explode_incurred_effect_row(kb, &bound).unwrap_or_else(|| vec![bound]) {
                            push_effect(kb, b, out);
                        }
                    }
                    None => push_effect(kb, a, out),
                }
            }
            return;
        }
        let fields_of = |kb: &KnowledgeBase, sort: Symbol| -> Vec<Value> {
            kb.field_constructors_of_sort(sort)
                .into_iter()
                .filter_map(|c| kb.entity_field_types(c))
                .flat_map(|fields| fields.iter().map(|(_, t)| t.clone()))
                .collect()
        };
        match extract_type(kb, ty) {
            TypeExtractor::SortRef(sort) if !is_sort_param_symbol(kb, sort) => {
                if visiting.insert(sort) {
                    for t in fields_of(kb, sort) {
                        walk(kb, &t, &[], visiting, out);
                    }
                }
            }
            TypeExtractor::Parameterized { base, bindings } => {
                // Each argument at the parameter it binds, as the sort's fields name it.
                let declared = kb.type_param_syms_of(base);
                let at_params: Vec<(Symbol, Value)> = bindings
                    .iter()
                    .filter_map(|(label, v)| {
                        let name = kb.local_name_of(*label);
                        declared
                            .iter()
                            .find(|&&p| kb.local_name_of(p) == name)
                            .map(|&p| (p, v.clone()))
                    })
                    .collect();
                for (_, v) in &bindings {
                    walk(kb, v, args, visiting, out);
                }
                if visiting.insert(base) {
                    for t in fields_of(kb, base) {
                        walk(kb, &t, &at_params, visiting, out);
                    }
                }
            }
            TypeExtractor::NamedTuple(fields) => {
                for (_, t) in fields {
                    walk(kb, &t, args, visiting, out);
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(kb, ty, &[], &mut HashSet::new(), &mut out);
    out
}

/// The arguments of the call `node` of `op` that fill a parameter whose function the call
/// applies: one whose row names a row parameter of the operation's own row (`useVia`'s
/// `k: (…) -> Unit @ {Rho}` under `effects {Rho}`). Neither another parameter's function nor
/// the goal's result column.
fn applied_function_args(
    kb: &mut KnowledgeBase,
    op: Symbol,
    node: &Rc<NodeOccurrence>,
) -> Vec<Rc<NodeOccurrence>> {
    let (pos, named): (&[Rc<NodeOccurrence>], &[(Symbol, Rc<NodeOccurrence>)]) =
        match node.as_expr() {
            Some(Expr::Apply {
                pos_args,
                named_args,
                ..
            }) => (pos_args, named_args),
            Some(Expr::ApplyWithin {
                args, named_args, ..
            }) => (args, named_args),
            _ => return Vec::new(),
        };
    let Some(sig) = kb.op_record(op).and_then(|r| r.signature.clone()) else {
        return Vec::new();
    };
    let own_rows: Vec<&Value> = sig
        .effects
        .iter()
        .filter(|e| matches!(row_member(kb, e), RowMember::Open))
        .collect();
    let mut applied: Vec<bool> = Vec::with_capacity(sig.params.len());
    for (_, ty) in &sig.params {
        let row = function_row(kb, ty).unwrap_or_default();
        applied.push(
            row.iter()
                .any(|a| own_rows.iter().any(|own| views_structurally_equal(kb, a, *own))),
        );
    }
    let pos_params = positional_param_indices(kb, &sig.params, pos.len(), named);
    let mut out = Vec::new();
    for (arg, p) in pos.iter().zip(pos_params.iter()) {
        if p.is_some_and(|p| applied[p]) {
            out.push(Rc::clone(arg));
        }
    }
    for (name, arg) in named {
        let p = match_named_arg_param(kb, &sig.params, *name)
            .and_then(|(p, _)| sig.params.iter().position(|(q, _)| q == p));
        if p.is_some_and(|p| applied[p]) {
            out.push(Rc::clone(arg));
        }
    }
    out
}

/// The type a `<=>` goal expects of the side opposite a rule variable: the type the clause
/// gives the variable, where it is concrete or one of the clause's own type parameters. `rule
/// r(?t: Int64) :- ?t <=> Z.zz()` calls `zz` at `Int64`, as `operation o() -> Int64 = Z.zz()`
/// does, and `rule r[A](?t: A) :- Z[A], ?t <=> Z.zz()` at `A`, where its guard holds the
/// instance; a member that names its spec only in its result has no argument to fix the
/// instance at. Any other type with a variable or an unwritten slot in it says nothing the call
/// does not.
fn unify_side_hint(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    expr: &Expr,
    pos: BodyPos,
    expected: &mut [Option<Value>],
) {
    let (
        Expr::Apply {
            functor, pos_args, ..
        },
        BodyPos::Goal(_),
    ) = (expr, pos)
    else {
        return;
    };
    if pos_args.len() != 2 || kb.builtin_of(*functor) != Some(crate::kb::resolve::BuiltinTag::Unify) {
        return;
    }
    for (var, other) in [(0, 1), (1, 0)] {
        let Some(Expr::Var(v)) = pos_args[var].as_expr() else {
            continue;
        };
        if matches!(pos_args[other].as_expr(), Some(Expr::Var(_))) || expected[other].is_some() {
            continue;
        }
        let Some(ty) = env.lookup_clause_var(*v, &pos_args[var]) else {
            continue;
        };
        let concrete = type_is_ground(kb, &ty) && !holds_a_type_var(kb, &ty) && !leaves_a_slot_open(kb, &ty);
        if concrete || is_rule_type_variable(kb, env, &ty) {
            expected[other] = Some(ty);
        }
    }
}

/// Is `ty` the variable a type parameter the clause's head introduces stands for (`A` of
/// `rule r[A](?t: A) :- Z[A]`)?
fn is_rule_type_variable(kb: &KnowledgeBase, env: &TypingEnv, ty: &Value) -> bool {
    matches!(ty.head(kb), ViewHead::Var(Var::Global(g)) if env.rule_type_vars().contains(&g))
}

/// The type of a value written in a rule body: the clause's for a rule variable, else the
/// one this walk typed it at.
fn value_type_in_clause(env: &TypingEnv, value: &Rc<NodeOccurrence>) -> Option<Value> {
    match value.as_expr() {
        Some(Expr::Var(Var::DeBruijn(i))) => env.lookup_debruijn(*i),
        Some(Expr::Var(Var::Global(v))) => env.lookup_query_var(*v, value).or_else(|| value.inferred_type()),
        _ => value.inferred_type(),
    }
}

/// Is `expr`, at the goal position `pos`, a goal on a relation — an atom the resolver
/// proves against clauses — whether or not this walk checks its shape there?
fn relation_goal(kb: &KnowledgeBase, occ: &NodeOccurrence, pos: BodyPos) -> bool {
    let checked = match pos {
        BodyPos::GoalTuple(_) => BodyPos::GoalTuple(GoalCommit::Top),
        _ => BodyPos::Goal(GoalCommit::Top),
    };
    call_dispatch_shape(kb, occ, checked) == Some(CallDispatch::Subgoal)
}

/// A rule body hands no function that performs an effect to a relation: each value in the
/// goal's arguments, or built in one, that holds a function whose row holds an effect other
/// than `Error` ([`effects_held`]) is refused where it is written — but for an effect the
/// relation's own column already holds. A relation can apply no such function (its clause
/// would be refused), so a column of that type only receives what it gives:
/// `giveF(?f), applies(?f, ?r)` hands `giveF`'s function to `applies`, not to `giveF`.
fn refuse_handed_functions(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    goal: &Rc<NodeOccurrence>,
    rule_sym: Option<Symbol>,
    mark: usize,
    errors: &mut Vec<TypeError>,
) {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        ..
    }) = goal.as_expr()
    else {
        return;
    };
    let functor = *functor;
    // What the relation gives, a column with no written type too: a rule's variable has no type there,
    // and a goal that is typed as the relation's rows has the function's.
    let columns = rule_goal_columns_unopened(kb, functor, ColumnsOf::Row);
    let slots = pos_args
        .iter()
        .enumerate()
        .map(|(i, a)| (SlotKey::Pos(i), a))
        .chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), a)));
    let args: Vec<(SlotKey, Rc<NodeOccurrence>)> = slots.map(|(k, a)| (k, Rc::clone(a))).collect();
    for (slot, arg) in args {
        let column = columns.iter().flat_map(|c| c.iter()).find_map(|(k, c)| match (k, c) {
            (k, ColumnType::Of(t)) if *k == slot => Some(t.clone()),
            _ => None,
        });
        let given = column.map(|t| effects_held(kb, &t)).unwrap_or_default();
        let mut stack = vec![arg];
        while let Some(value) = stack.pop() {
            if let Some(ty) = value_type_in_clause(env, &value) {
                let held = effects_held(kb, &ty);
                if !held.is_empty() {
                    for effect in held {
                        if !given.iter().any(|g| views_structurally_equal(kb, g, &effect)) {
                            push_rule_body_effect(kb, &value, rule_sym, Some(functor), true, effect, mark, errors);
                        }
                    }
                    continue;
                }
            }
            if let Some(expr) = value.as_expr() {
                if pattern_child_indices(expr).is_empty() {
                    for_each_child(expr, |c| stack.push(Rc::clone(c)));
                }
            }
        }
    }
}

/// Push the refusal of `effect` at `at`, once: not where a call within `at`, typed and checked
/// first, already reported it — a call in an argument of `=` or of an arithmetic operation,
/// which this walk enters before it types the whole atom — or `at` itself did.
///
/// Not in an equation's guard: a `@[simp]` rule's body is refused for every
/// operation it names whose row holds any effect (`check_simp_effectful_ops`), and an
/// untagged equation's never runs.
#[allow(clippy::too_many_arguments)]
fn push_rule_body_effect(
    kb: &mut KnowledgeBase,
    at: &Rc<NodeOccurrence>,
    rule_sym: Option<Symbol>,
    call: Option<Symbol>,
    handed: bool,
    effect: Value,
    mark: usize,
    errors: &mut Vec<TypeError>,
) {
    if rule_sym.is_some_and(|r| kb.is_equality_connective_functor(r)) {
        return;
    }
    let within = |span: &Option<Span>| {
        span.is_some_and(|s| s.start >= at.span.span.start && s.end <= at.span.span.end)
    };
    let beneath = errors[mark..].iter().cloned().flat_map(TypeError::flatten).any(|e| {
        matches!(&e, TypeError::RuleBodyEffect { span, effect: reported, .. }
            if within(span) && views_structurally_equal(kb, reported, &effect))
    });
    if !beneath {
        errors.push(TypeError::RuleBodyEffect {
            span: Some(at.span.span),
            rule: rule_sym,
            call,
            handed,
            effect,
            site: TypeError::here(),
        });
    }
}

/// A rule body performs no effect (kernel-language §5.3): each effect `result` performs
/// ([`performed_in_a_rule_body`]) is refused at the call `at`, as an operation body's undeclared
/// effect is. Where the call's row is left open — a callback that writes its own parameter
/// binds no row parameter — a function at a parameter the call applies is held to its own
/// row ([`applied_function_args`]), as one handed to a relation is
/// ([`refuse_handed_functions`]); a rule variable's function names nothing.
fn refuse_performed_effects(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    result: &TypeResult,
    at: &Rc<NodeOccurrence>,
    rule_sym: Option<Symbol>,
    mark: usize,
    errors: &mut Vec<TypeError>,
) {
    // The call as written, and the operation a dot dispatched to, which it does not name.
    let call = match (at.as_expr(), result.node.as_expr()) {
        (Some(Expr::Apply { functor, .. } | Expr::ApplyWithin { functor, .. }), _)
        | (Some(Expr::DotApply { .. }), Some(Expr::Apply { functor, .. })) => Some(*functor),
        _ => None,
    };
    let (performed, open) = performed_in_a_rule_body(kb, result);
    for effect in performed {
        push_rule_body_effect(kb, at, rule_sym, call, false, effect, mark, errors);
    }
    let Some(op) = call.filter(|_| open) else {
        return;
    };
    for arg in applied_function_args(kb, op, &result.node) {
        let Some(ty) = value_type_in_clause(env, &arg) else {
            continue;
        };
        for effect in performed_by_function(kb, &ty).unwrap_or_default() {
            push_rule_body_effect(kb, &arg, rule_sym, call, true, effect, mark, errors);
        }
    }
}

/// Does `arg` hold a type written in the rule's own term — a dotted path (the `field_access`
/// chain a goal's argument keeps), or a bracket with an entry no type value? A goal's
/// arguments are built so, and the operation-body typer has no reading of them; a goal
/// holding one keeps the reading it has as a goal. A path that names an operation
/// (`S.twice`) is not one: the typer reads it as the operation's one-segment name
/// ([`dotted_citation_operation`], WI-20261030-4BXDW).
fn holds_a_type_as_the_rules_term(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![Rc::clone(arg)];
    while let Some(o) = stack.pop() {
        if o.is_dot_chain() {
            if dotted_operation_through(kb, &o).is_some() {
                continue;
            }
            return true;
        }
        match o.as_expr() {
            Some(Expr::TypeValue {
                pos_args,
                named_args,
                ..
            }) => {
                let entries = pos_args.iter().chain(named_args.iter().map(|(_, e)| e));
                if entries
                    .clone()
                    .any(|e| !matches!(e.as_expr(), Some(Expr::TypeValue { .. } | Expr::Spliced(_))))
                {
                    return true;
                }
                stack.extend(entries.cloned());
            }
            Some(expr) => for_each_child(expr, |c| stack.push(Rc::clone(c))),
            None => {}
        }
    }
    false
}

/// Is `functor` an operation, whose application in a value slot computes — not an entity
/// constructor, which builds, nor the chain a dotted name is written as (068-implementation
/// §5.1: a dotted name is not a call)?
fn operation_application(kb: &KnowledgeBase, functor: Symbol) -> bool {
    kb.op_record(functor).is_some()
        && !kb.is_entity_constructor(functor)
        && kb.builtin_of(functor) != Some(crate::kb::resolve::BuiltinTag::FieldAccess)
}

/// WI-282 / WI-1026 / WI-1043: is THIS node a call [`dispatch_calls_in_occ`] must decide
/// — an `Expr::DotApply`, or a direct call on a spec op (DEFAULTED, WI-1026; or
/// BODY-LESS, WI-1043)? Answers WHICH, since the error tail differs.
///
/// THE one predicate, asked by the walk's acting arm and by its pre-scan
/// ([`occ_needs_call_dispatch`]) alike. Two spellings of "which shapes we decide"
/// is the drift this ticket was created by: a shape walked but not acted on costs
/// a pass, a shape acted on but not walked is silent.
///
/// **WI-1043 — the spec-op arm is [`spec_op_call_parent`], BOTH halves.** WI-1026
/// admitted the defaulted half only, on the reasoning that a body-less op "has no default
/// to shadow, so `reduce_op_value` leaves it un-ground and the goal residualizes rather
/// than answering wrongly". Residualizing IS the wrong answer: MEASURED, `rule answer(?r)
/// :- Desc.describe(leaf(), ?r)` on a body-less `describe` loaded clean and answered `[]`
/// for EVERY supply shape — with one supplier, where the identical call in an operation
/// body answers the supplied value, and with two, where that call is REFUSED at load
/// (WI-1027). The half is admitted here so both reach `check_apply_iter`'s two blocks,
/// which is where the pin and the refusal already live.
///
/// **WI-1036 — the spec-op arm is [`defaulted_spec_op_parent`] AND NOTHING ELSE.** It was
/// that gate plus `!kb.is_builtin(f)`, excluding the `PartialOrd.{gt,gte,lt,lte}` family
/// (a defaulted spec op whose carrier implementations are host-mapped). WI-1026 gave that
/// exclusion two reasons and BOTH WERE FALSE, each refuted by driving
/// (`wi1036_builtin_defaulted_dispatch_test`):
///
///   1. "`reduce_op_value` returns early on a builtin before it reads a pin, so
///      classifying these sites changes nothing." It reads the pin FIRST — `op` comes
///      off `occ.apply_dispatch()` (WI-1037; `classified_apply_target().unwrap_or(functor)`
///      when this was measured) — and keys the builtin early-return on the PINNED
///      symbol. (2026-08-07 /code-review.)
///   2. "`req_insertion::run` emits a dispatch rewrite per classified occurrence, so
///      widening emits 60 new ones." It walks `kb.op_bodies_iter()`, and a RULE body is
///      not an operation body: the same classified call emits ONE rewrite from an
///      operation body and ZERO from a rule body. No rule-body classification has ever
///      produced a dispatch rewrite, builtin-mapped or not.
///
/// WHAT THE CLAUSE ACTUALLY WITHHELD — two things, both driven, neither about the pin:
///
///   * **The 058 §3.7 tie refusal.** A carrier supplying one of these ops TWICE (own
///     member + instance fact) was refused at load from an operation body and accepted
///     from a rule body — one program, two verdicts, decided by where the call is
///     written. Without the clause the rule body refuses at its own location, with the
///     same message.
///   * **§3.1 dispatch by value in OPERAND position.** A rule-body operand
///     `unify(?r, PartialOrd.gt(p, q))` on a carrier with a supplied override answered an
///     indefinite residual; classified, the pin names the override and
///     [`reduce_op_value`] runs it. The pin IS readable there — the carrier's own `gt`
///     is an ordinary bodied operation, not a builtin — so "both sides are builtin" was
///     only ever true of the STDLIB family, never of the population.
///
/// COST, measured at [`dispatch_calls_in_occ`]'s acting arm: FOUR newly decided sites on
/// a stdlib + host-bindings load (2 × `PartialOrd.gt`, 1 × `lt`, 1 × `gte`, all stdlib
/// rule bodies), five with `anthill-testcases`, none in `examples/github-todo` or
/// `anthill-todo`; the ticket's 60 does not reproduce. Those four are GOAL-position calls
/// whose pins name `Int64.gt` / `Float.gt`, both builtins, so `reduce_op_value` returns
/// early exactly as before — the corpus gets the refusal, not a dispatch change.
///
/// WHAT IS STILL BROKEN AND IS NOT THIS GATE'S: the same call in GOAL position on a
/// carrier with a supplied override still answers nothing. The goal takes
/// `BuiltinTag::Gt` off its SPELLED functor — no goal-position reader consults a pin —
/// and `builtin_cmp` fails silently on operands it cannot compare. Classifying it does
/// not help; **WI-879 owns it**, and its acceptance is exactly that such a comparison
/// "either answers correctly or raises, never silently fails".
///
/// # WI-1058 — the general `Expr::Apply`, and the POSITION that decides how to read it
///
/// The narrowing this function carried since WI-282 is gone, and what replaces it is
/// not "admit everything": it is that the walk now knows whether a node is a GOAL or
/// DATA ([`BodyPos`]), so one functor can answer differently in the two places it is
/// written. In a DATA position every application is a `Call` — that is the widening,
/// and it is what refuses a nested `p(bogus(?x))` whose functor names nothing (the
/// population WI-1034's goal walk does not reach, since it never descends into data).
/// In a GOAL position the ladder is four rungs, in this order and for these reasons:
///
///   1. **A CONNECTIVE is not a call.** `not` / `or` / `push_choice` / the scoping
///      markers, and the `tuple(…)` wrapper of a quantifier body — recognised by the
///      ONE slot table ([`KnowledgeBase::goal_slot_readings`]), never by spelling.
///      Their goal children are walked as goals; there is nothing at the node itself to
///      type.
///   2. **A SPEC OP keeps its two shapes**, unchanged — the `=` goal and the arithmetic
///      that most of a rule body is made of (WI-1026 / WI-1043 / WI-1056).
///   3. **A BUILTIN with no operation record is the BUILTIN**, whose arguments are goal
///      terms. One symbol is in this class and it is why the widening was blocked:
///      `anthill.reflect.Expr.ho_apply` is registered as `BuiltinTag::HoApply` *and*
///      declared as the reflect IR entity `ho_apply(predicate: Term, args: List[Term],
///      …)`. Read as the entity, `ho_apply(?P, Vec3(…))` checks a `Vec3` against
///      `List[T = Term]` and is refused. MEASURED (2026-08-09, stdlib + host bindings):
///      **271 of 323** reports a position-blind widening produced were this, every one
///      from ONE producer — the loader's synthesized `<Sort>.induction`
///      (`Loader::emit_induction_rule`), whose body is `ho_apply(?P, ctor(…))` by
///      construction. This clause is the exact twin of `check_apply_iter`'s WI-1056
///      rule-body arm, narrowed the same way and for the same reason: `SymbolKind` is a
///      SET, so an operation reading, if the symbol has one, WINS.
///   4. **Otherwise a `Subgoal`** — unless the functor carries a DECLARATION the typer
///      can check it against. An ENTITY-headed goal is a fact pattern whose shape comes
///      from the declared field schema (`check_constructor_iter`, which admits the
///      partial named-arg form the loader fresh-fills), and an OPERATION named as a goal
///      has a signature; both stay `Call`. Everything else is an atom the resolver
///      proves, checked against its own clauses ([`subgoal_shape_error`]).
///
/// **A GOAL IS NEVER REFUSED HERE FOR NAMING NOTHING**, and that is a division of
/// labour, not an omission. `subgoal_shape_error` says nothing when the functor heads no
/// clause, because absence in goal position is [`KnowledgeBase::undefined_rule_body_goals`]'s
/// (WI-1034) — and it is the only one of the two that holds the exemption a HYPOTHESIS
/// needs. A discharge's antecedent DECLARES its predicate (`(forall(?prev),
/// t4_property(?prev) -: t4_property(?prev))`), so `t4_property` heads no clause anywhere
/// and must not be refused; routing goal-position absence through `Call` refused exactly
/// that program. In DATA position there is no such tolerance and none is wanted — a
/// nested `p(bogus(?x))` is refused, which is the population WI-1034's walk never reaches.
pub(super) fn call_dispatch_shape(
    kb: &KnowledgeBase,
    occ: &NodeOccurrence,
    pos: BodyPos,
) -> Option<CallDispatch> {
    let expr = occ.as_expr()?;
    if pos == BodyPos::Untyped || rule_body_type_term(kb, expr) {
        return None;
    }
    match expr {
        Expr::DotApply { .. } => Some(CallDispatch::Checked),
        // TWO gate calls, and the second is [`defaulted_spec_op_parent`] rather than the
        // bare body probe it conjoins, deliberately: naming the half by re-asking the
        // OWNER is what makes a clause added there reach this site too — the WI-1042
        // drift. MEASURED rather than assumed to be cheap, as reaches of
        // [`sort_is_parametric`] per stdlib + host-bindings load: 1004 before this
        // ticket, 1170 with the union admitting, **1178** with the owner re-asked. (Each
        // reach was 51 µs, O(|symbols|), when that was measured; WI-954 made the leg an
        // O(1) owner-scope read, so the counts stand and the price does not.) The second
        // call costs 8, because it runs its body probe BEFORE
        // the parametric leg — so it returns early for exactly the population this arm
        // added, and pays the leg twice only for the handful of DEFAULTED spec-op call
        // sites (WI-1036 counted 4–5 of those).
        // WI-20260903-FC2X4 — A BINDER FORM IS DECIDED AS A UNIT, because its children
        // name something only it introduces. `lambda x -> x + 1`'s body names `x`, and
        // only the LAMBDA puts `x` in Γ; this walk has no Γ to extend, so descending
        // typed `plus(x, 1)` in an empty environment and reported the binder as an
        // unresolved NAME. Handing the whole node to `type_check_node` instead reuses the
        // binder scoping that already exists there.
        //
        // NOT REACHABLE BEFORE THIS TICKET, which is why the arm is new rather than
        // long-missing: a rule body's lambda was materialized from a POSITIONAL marker
        // term whose named keys `visit_fn` could not find, so its body was `⊥` and there
        // was no `x` to resolve. [`child_body_positions`]'s note about a binder's PATTERN
        // child records the same shape from the other side.
        //
        // Derived from [`pattern_child_indices`] rather than re-listing the forms: that
        // function is the one place every binding constructor is enumerated, and its own
        // doc says a missing row there is silent.
        //
        // An `if` binds nothing and is decided as a unit as well: a compound expression is
        // evaluated whole, as the operation body it is written as (kernel-language §5.9),
        // so it is typed as that body — its condition a `Bool`, its branches one type. Its
        // reflect constructor written as a call builds the same node and is data
        // ([`NodeOccurrence::is_compound_syntax`]).
        _ if !pattern_child_indices(expr).is_empty() || occ.is_compound_syntax() => {
            Some(CallDispatch::CompoundExpression)
        }
        Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        } => {
            let spec_op = || {
                spec_op_call_parent(kb, *functor).map(|_| {
                    if defaulted_spec_op_parent(kb, *functor).is_some() {
                        CallDispatch::Checked
                    } else {
                        CallDispatch::BodyLessSpecOp
                    }
                })
            };
            match pos {
                // Returned above.
                BodyPos::Untyped => None,
                BodyPos::Value => spec_op()
                    .or_else(|| operation_application(kb, *functor).then_some(CallDispatch::Fragment))
                    .or(Some(CallDispatch::DataTerm)),
                BodyPos::Goal(commit) | BodyPos::GoalTuple(commit) => {
                    // 1 — a connective (rung 1). The `tuple` wrapper is recognised only
                    // in the slot the table put one in, never by its name alone.
                    let wrapper = matches!(pos, BodyPos::GoalTuple(_))
                        && kb.local_name_of(*functor) == "tuple";
                    if wrapper || !kb.goal_slot_readings(*functor, pos_args.len()).is_empty() {
                        return None;
                    }
                    // A column named `result:` (proposal 069 §1.1) is the result of the call the
                    // other arguments write, whatever their count.
                    let named_result = named_args.iter().any(|(label, _)| is_result_label(kb, *label));
                    // 2 — the two spec-op shapes. The FUNCTIONAL VIEW — a result column past the
                    // parameter list, positional or `result:` — is a rule-less operation's
                    // (§5.3): on an operation a body or a host function defines and a clause
                    // defines too, that goal is the relation's, and the relation's arity check
                    // reads it. A goal at the parameter list is the call beside the clauses, which
                    // are alternatives of one search (`gte` and its laws).
                    let result_column = || {
                        named_result
                            || kb
                                .op_record(*functor)
                                .and_then(|r| r.signature.as_ref())
                                .is_some_and(|sig| {
                                    named_args.is_empty() && pos_args.len() == sig.params.len() + 1
                                })
                    };
                    match spec_op() {
                        Some(_)
                            if (op_has_runnable_body(kb, *functor)
                                || kb.is_host_mapped_op(*functor))
                                && kb.rules_by_functor_iter(*functor).next().is_some()
                                && result_column() => {}
                        Some(s) => return Some(s),
                        None => {}
                    }
                    // 3 — a resolver BUILTIN, which is read by the builtin.
                    if kb.builtin_of(*functor).is_some() {
                        return None;
                    }
                    // A goal on an operation no clause defines is that operation's call,
                    // where it is written as one of the two goals a call is (§5.3); any
                    // other is `check_rule_body_goal_readings`' to refuse.
                    if operation_application(kb, *functor)
                        && kb.rules_by_functor_iter(*functor).next().is_none()
                        && (named_result
                            || kb.operation_goal_reading(*functor, pos_args.len(), named_args.len()))
                        && !pos_args
                            .iter()
                            .chain(named_args.iter().map(|(_, a)| a))
                            .any(|a| holds_a_type_as_the_rules_term(kb, a))
                    {
                        return Some(CallDispatch::Fragment);
                    }
                    // 4 — a FACT PATTERN, whose shape is the entity's declared field
                    // schema. The one goal-position shape with a declaration to check
                    // against. ASKED BEFORE the sort rung below, because an eponymous
                    // `sort E { entity E(…) }` is ONE symbol carrying both kinds and
                    // WI-1056 settled that a rule-body `E(a: 1)` is a CONSTRUCTION.
                    //
                    // A BOOTSTRAP SCHEMA declares nothing to type the construction by: the
                    // reflect relations `register_prelude` defines (`MemberInfo`, `EntityInfo`,
                    // …) carry their field NAMES alone, so that a KB that never loads
                    // `reflect.anthill` reads the rows its loader emits (WI-834). Such a goal is
                    // the resolver's, as a builtin's is. MEASURED: typed as a construction, it was
                    // refused "expected known constructor" once a query was typed as a rule body
                    // is (077 S3.5c item 6; `parse_test::reflection_inventory_*`,
                    // `typing_test::entity_info_*`).
                    if kb.is_entity_constructor(*functor) {
                        return kb.entity_field_types(*functor).map(|_| CallDispatch::Call);
                    }
                    // 5 — a SORT-headed atom is a TYPE or an INSTANCE CLAIM (`rule r(?t)
                    // :- Modifiable[T = ?t]`, `fact Modifiable[T = Cell]`), never a
                    // subgoal. Its argument grammar is not a predicate's: WI-407 carrier
                    // slots and WI-431 op-bearing bindings both live here, so measuring it
                    // against the shapes of the facts asserted under it refuses the
                    // stdlib's own reflect rules (`Modifiable[?t]` against `Modifiable[T =
                    // Cell]`). Checked where it is BUILT, by `check_sort_type_args`
                    // (WI-710/WI-927).
                    if kb.has_kind(*functor, crate::intern::SymbolKind::Sort) {
                        return None;
                    }
                    // 6 — a SUBGOAL, shape-checked only where a dead one is a defect
                    // ([`GoalCommit`]). A tolerated position still WALKS — its dots
                    // dispatch and its data slots are name-checked — it just does not
                    // report the shape.
                    commit.checked().then_some(CallDispatch::Subgoal)
                }
            }
        }
        _ => None,
    }
}

/// WI-1058 — the SUBGOAL check: could ANY clause of this atom's functor match it?
///
/// A rule subgoal has no signature, so the question a call-site check asks ("do these
/// arguments fit the declared parameters") has no answer here. The question that DOES
/// have one is the resolver's own: a goal matches a clause by unifying with its head,
/// and a head of a different SHAPE — a different positional arity, or a different set of
/// named-argument labels — can never unify with it. A subgoal no clause can match is a
/// dead conjunct: the rule it sits in silently answers nothing, which reads exactly like
/// "no such fact". This is WI-1034's defect one step further in — that walk refuses a
/// goal whose functor names NOTHING; this one refuses a goal whose functor names
/// something that cannot be it.
///
/// **A PROOF OF IMPOSSIBILITY, not a shape preference**, and that is what decides the
/// two ways it declines to fire:
///
///   * A clause whose head is not a hash-consed `Term::Fn` (a `Value::Node` / entity
///     value fact — WI-348/WI-366) has no readable label set here, so no such proof
///     exists and nothing is reported. Stated rather than left to be found: this is a
///     limit on what can be PROVED, so widening it means reading those heads, not
///     loosening this.
///   * A functor with no indexed clause at all is not this check's — WI-1034's goal walk
///     owns absence, with the hypothesis exemption and the discrimination-tree backstop
///     an arity-0 proposition needs. Reporting it here too would say the same thing
///     twice about one defect.
///   * Nor is a namespace, whose one clause is the one its declaration files under its
///     name: the goal reading refuses it as no goal at all (`NamespaceAsGoal`,
///     WI-20261029-50361), and a shape against that clause would be a second report.
///
/// ENTITY-headed goals never arrive: [`call_dispatch_shape`] routes them to the
/// constructor reading, whose shape comes from the DECLARED field schema (and admits
/// the partial named-arg form the loader fresh-fills), not from the facts asserted under
/// it.
fn subgoal_shape_error(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    rule_sym: Option<Symbol>,
) -> Option<TypeError> {
    let Some(Expr::Apply { functor, .. }) = occ.as_expr() else {
        return None;
    };
    if kb.is_namespace_only(*functor) {
        return None;
    }
    let mut shapes: Vec<(usize, Vec<Symbol>)> = Vec::new();
    for rid in kb.rules_by_functor_iter(*functor) {
        // No readable shape ⇒ no proof; say nothing at all.
        let head = kb.fact_head_term(rid)?;
        let shape = match kb.get_term(head) {
            Term::Fn {
                pos_args,
                named_args,
                ..
            } => (pos_args.len(), named_args.iter().map(|(k, _)| *k).collect()),
            // `Ref(c) ≡ Fn{c}` at arity 0 (WI-436) — the canonical spelling of a
            // 0-ary application, and how a bare proposition is stored.
            Term::Ref(_) | Term::Ident(_) => (0, Vec::new()),
            _ => return None,
        };
        shapes.push(shape);
    }
    unmatchable_shape_error(kb, occ, &shapes, "a clause", rule_sym)
}

/// WI-1058 — the shared half of the two "could this ever match" checks
/// ([`subgoal_shape_error`], and the `@[simp]` REDEX arm of [`data_functor_error`]):
/// given every shape the name's clauses present, is this term's shape none of them?
///
/// ONE function because it is one question asked of two clause SOURCES — a predicate's
/// heads and an equation's LHSs — and the rendering, the label canonicalisation and the
/// "no clauses ⇒ no proof" rule must not differ between them. `subject` names the source
/// in the message ("a clause" / "a `@[simp]` equation"), which is the only difference.
fn unmatchable_shape_error(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    shapes: &[(usize, Vec<Symbol>)],
    subject: &str,
    rule_sym: Option<Symbol>,
) -> Option<TypeError> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        ..
    }) = occ.as_expr()
    else {
        return None;
    };
    if shapes.is_empty() {
        return None;
    }
    let canon = |n: usize, labels: &[Symbol]| (n, sorted_labels(labels.iter().copied()));
    let here = canon(
        pos_args.len(),
        &named_args.iter().map(|(k, _)| *k).collect::<Vec<_>>(),
    );
    let mut distinct: Vec<(usize, Vec<Symbol>)> = Vec::new();
    for (n, labels) in shapes {
        let s = canon(*n, labels);
        if s == here {
            return None;
        }
        if !distinct.contains(&s) {
            distinct.push(s);
        }
    }
    let render = |(n, labels): &(usize, Vec<Symbol>)| {
        let mut s = format!("{n} positional");
        for l in labels {
            s.push_str(&format!(" + `{}`", kb.local_name_of(*l)));
        }
        s
    };
    let alternatives: Vec<String> = distinct.iter().map(render).collect();
    Some(TypeError::Other {
        site: TypeError::here(),
        span: Some(occ.span.span),
        // The ENCLOSING rule, not the callee: the callee is already named in the message
        // body, and this field renders as "the rule this error is in" — which is the text
        // the author must edit.
        context: TypeErrorContext::rule(rule_sym.unwrap_or(*functor), RuleField::Whole),
        expected: format!(
            "a term {subject} of `{}` can match ({})",
            kb.qualified_name_of(*functor),
            alternatives.join(" or "),
        ),
        actual: render(&here),
    })
}

/// WI-1058 — the DATA-slot check: does this compound term's functor NAME anything?
///
/// The one question a rule body's data slot can be asked without an expectation and
/// without a scope, and it is the question WI-895 filed: an un-imported functor interns
/// bare, so `holds894(ite(true, 10, 20))` loads clean, never fires as a `@[simp]` redex,
/// and says nothing. WI-1034 closed the GOAL-position half of that; this is the other
/// half, asked with the SAME head test ([`KnowledgeBase::undefined_functor`]) so the two
/// positions cannot disagree about which names exist. That head test carries a
/// scoping-marker exemption; whether a data slot ever REACHES it is not claimed here (a
/// marker is a goal connective, so [`call_dispatch_shape`] answers for it first) — the
/// point of sharing is that the two positions ask one authority, not that both use every
/// clause of it.
///
/// **NOT a type-check, and that is measured rather than chosen for caution.** Handing a
/// data slot to `check_apply_iter` — the obvious reading of "widen the walk to every
/// `Expr::Apply`" — is wrong three separate ways, each found by driving the suite:
///
///   1. **It loses the EXPECTATION.** `check_apply_iter`'s readings are
///      expectation-directed: a sort name denotes a `Type` VALUE only in a slot that
///      expects one (`check_bare_ref`'s WI-206 arm). Typed standalone with `expected:
///      None`, `takes_type(Holder[T = Int64])`'s argument reported `unresolved name:
///      Int64` about a name that resolves — `wi927_bracket_surface_test`,
///      `wi710_rule_body_type_arg_test`, `wi839_call_bracket_channel_test`, and 24 more.
///   2. **It loses the SCOPE.** A node under a `lambda` / `let` is typed outside its
///      binder, so `all_match(?xs, lambda (x) -> is_pos(x))` reported `x` unresolved
///      twice (`wi620_paren_lambda_param_test`).
///   3. **It REWRITES the body.** `dispatch_calls_in_occ` stores `type_check_node`'s
///      result node, which is redex-free — so `holds(ite(true, 10, 20))` became
///      `holds(10)` AT LOAD and the rule answered under `ResolveConfig { simplify:
///      false }`, where its whole point is to answer nothing
///      (`wi884_sibling_backing_test`). A check that changes what a rule MEANS is not a
///      check.
///
/// Each is structural, not a missing case: a rule body's data slot holds a TERM, and the
/// typer's call ladder is about VALUES in a typed context. That is why WI-895 said this
/// half "needs its own predicate, not a wider walk", and this is that predicate.
fn data_functor_error(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    rule_sym: Option<Symbol>,
) -> Option<TypeError> {
    // Only a COMPOUND term: a bare name in a data slot is a nullary constructor or a
    // logic constant, and refusing those is a different, wider claim than this one
    // (WI-1034's goal walk makes it at goal position, with the discrimination-tree
    // backstop an arity-0 proposition needs).
    let Some(Expr::Apply { functor, .. }) = occ.as_expr() else {
        return None;
    };
    // WI-1058 — the ONE thing that IS checkable about an EQUATION-introduced functor's
    // redex, and the hole `undecidable_by_this_typer` handed here by name: a `@[simp]`
    // rewrite fires by MATCHING a stored LHS, so a call at an arity no LHS has can never
    // fire, whatever the tag says. That exemption's doc states the gap exactly — "nothing
    // about the call itself survives, ARITY INCLUDED — `rule r(?x, ?r) :- ?r = ite(?x)`
    // loads clean against a three-argument functor". It no longer does. The exemption
    // itself STANDS: deriving a redex's TYPE from its clauses is a different and much
    // larger reading, and this ticket did not deliver it.
    if kb.has_kind(*functor, crate::intern::SymbolKind::EquationFunctor) {
        if let Some(shapes) = crate::kb::simp_rewrite::equation_lhs_shapes(kb, *functor) {
            if let Some(e) =
                unmatchable_shape_error(kb, occ, &shapes, "a `@[simp]` equation", rule_sym)
            {
                return Some(e);
            }
        }
    }
    let sym = kb.undefined_functor(&Value::Node(Rc::clone(occ)))?;
    // NOT `UnknownApplyFunctor`, whose sentence is "expected a known operation or
    // arrow-typed variable" — advice about a CALL SITE, which a data slot is not. The
    // consequence here is that nothing can unify with the term and no `@[simp]` rule can
    // rewrite it; `UndefinedDataFunctor` says that, in the goal twin's voice.
    Some(TypeError::UndefinedDataFunctor {
        span: Some(occ.span.span),
        name: sym,
    })
}

/// The argument labels of a call / head, deduplicated and ordered, so two spellings of
/// one shape compare equal. Named arguments are canonicalized at load by DECLARED field
/// order where a schema exists and by interning order otherwise, so their stored order
/// is not a stable comparison key.
fn sorted_labels(labels: impl Iterator<Item = Symbol>) -> Vec<Symbol> {
    let mut v: Vec<Symbol> = labels.collect();
    v.sort_by_key(|s| s.to_bits());
    v.dedup();
    v
}

/// WI-282 / WI-1026: does `occ` CARRY, anywhere in its subtree, a node
/// [`call_dispatch_shape`] answers for? A cheap pre-scan so the dispatch walk
/// skips rule bodies with none. Explicit-stack walk (matching its sibling
/// [`occurrence_contains_functor`]) so a deeply-nested body can't overflow the host
/// stack.
///
/// The conditions share ONE pre-scan because they share one walk: a body with only
/// a spec-op call still needs the var-type env installed, which is what
/// `type_rule_bodies` builds around this gate. Still cheap after WI-1026 widened it
/// — see [`call_dispatch_shape`] for the measurement that says so.
///
/// WI-1058: the stack carries each node's [`BodyPos`], derived by the SAME
/// [`child_body_positions`] the acting walk uses. Without it the two walks would ask
/// [`call_dispatch_shape`] different questions about the same node — the exact drift
/// this shared predicate exists to prevent, one argument further along.
pub(super) fn occ_needs_call_dispatch(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>) -> bool {
    let mut stack: Vec<(Rc<NodeOccurrence>, BodyPos)> =
        vec![(Rc::clone(occ), BodyPos::Goal(GoalCommit::Top))];
    while let Some((o, pos)) = stack.pop() {
        if let Some(expr) = o.as_expr() {
            if call_dispatch_shape(kb, &o, pos).is_some() {
                return true;
            }
            let mut children: SmallVec<[Rc<NodeOccurrence>; 8]> = SmallVec::new();
            for_each_child(expr, |c| children.push(Rc::clone(c)));
            let child_pos = child_body_positions(kb, expr, pos, children.len());
            stack.extend(children.into_iter().zip(child_pos));
        }
    }
    false
}

/// WI-282 / WI-307: collect a rule's De Bruijn variable types from its head term
/// and body occurrences (op-argument / entity-field positions), returning the
/// `var id → type` map plus whether the constraints are contradictory. Head and
/// body are closed against the same De Bruijn vars, so their idx keys align.
///
/// A CLAUSE IS TYPED AS A WHOLE (068-implementation §6.2, decision 1): besides the
/// positions the walk reads where it meets them, the head's written bound, an operation
/// call's result, the result column of `f(args, ?r)`, a rule goal's columns and a dot's
/// value each type a variable ([`LatePosition`]). Those are read on a trial and pin nothing
/// where they do not fit; what did not fit is answered as [`ClauseTyping::disagreements`].
/// Before them the head's bound reached nothing in the body — `rule h1(?a: Int64, ?x) :- ?x
/// <=> ?a.abs()` bound `?x` to the term `-3.abs` — and a call's result typed nothing, so
/// `?c <=> Mk.mk4(), ?x <=> ?c.bump()` did the same.
///
/// The single collection per rule for [`type_rule_bodies`], which reports the
/// contradiction (sort-scoped), skips a contradictory rule's dispatch (the
/// receiver sort would be unreliable), and stamps the map onto the body's `Var`
/// leaves (WI-603). `var_types` is carried
/// carrier-agnostically as `Value` (WI-342 P3): today every entry is a
/// `Value::Term` from `OperationInfo` / entity-field metadata; it holds a
/// `Value::Node` type unchanged once those producers migrate in P4. WI-307: the
/// body-node slice is taken by reference (the caller clones it out first) so the
/// immutable borrow does not conflict with the inner `&mut kb` constraint pass.
pub(super) fn collect_rule_var_types(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    head: TermId,
    body_nodes: &[Rc<NodeOccurrence>],
) -> ClauseTyping {
    collect_types(kb, rid, head, body_nodes, ColumnsOf::Goal)
}

/// [`collect_rule_var_types`] of a clause whose columns an operation reads as the rows of a relation: a
/// column with no written type is at the type that the relation's clauses give it ([`ColumnsOf::Row`]).
pub(super) fn collect_row_types(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    head: TermId,
    body_nodes: &[Rc<NodeOccurrence>],
) -> ClauseTyping {
    collect_types(kb, rid, head, body_nodes, ColumnsOf::Row)
}

fn collect_types(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    head: TermId,
    body_nodes: &[Rc<NodeOccurrence>],
    of: ColumnsOf,
) -> ClauseTyping {
    let mut st = ClauseConstraints::new();
    st.columns_of = of;
    st.at = kb.rule_head_span(rid);
    walk_clause(kb, rid, head, body_nodes, &mut st);
    finish_clause_typing(kb, ClauseSite::Rule { rid, head }, st, Vec::new()).0
}

/// 077 S3.5c item 6 — A QUERY IS TYPED AS A CLAUSE WITH NO CALLER: [`collect_rule_var_types`] for
/// the goals `site` holds, with no head to walk. Each variable is free, as a rule's body-only
/// variable is, and is typed by its goals alone; a variable a quantifier binds is typed in its
/// scope, as in a rule body. Keyed by the variable's raw id, as a rule's is by its index.
pub(super) fn collect_query_var_types(kb: &mut KnowledgeBase, site: ClauseSite<'_>) -> ClauseTyping {
    let ClauseSite::Query { goals, constraint, .. } = site else {
        unreachable!("a rule's clause is typed with its head ([`collect_rule_var_types`])");
    };
    let mut st = ClauseConstraints::new();
    // Where a finding with no place of its own is reported: the constraint, or the query's
    // first goal.
    st.at = constraint.map(|c| c.site).or_else(|| goals.first().map(|g| g.span));
    for goal in goals {
        collect_occurrence_type_constraints(kb, goal, None, BodyPos::Goal(GoalCommit::Top), true, &mut st);
    }
    finish_clause_typing(kb, site, st, Vec::new()).0
}

/// The walk of a clause's head term and body goals that [`collect_rule_var_types`] reads its
/// typing off, the late positions included.
pub(super) fn walk_clause(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    head: TermId,
    body_nodes: &[Rc<NodeOccurrence>],
    st: &mut ClauseConstraints,
) {
    // 077 S3b — the frame a check's bracket reads, and what a bare `SortDomain.check(?x, [], ?)` in the
    // body tests.
    st.type_frame = clause_type_frame(kb, ClauseSite::Rule { rid, head });
    st.domain_guard = clause_domain_guard(kb, rid, &st.type_frame.clone());
    // An equation's head is a rewrite pattern, its sides the reflect terms that write them:
    // its constructions are not data. Its guard's are.
    st.checks_constructions = !is_equation(kb, rid);
    // A pattern at a column whose type the provision gives is a value of that type: `?v` of `rule
    // fill(lbox(?v)) :- …` in `sort LBox[E]` is at `E`.
    let columns = unproved_values::columns_by_provision(kb, rid).map(|(_, columns)| columns).unwrap_or_default();
    match kb.get_term(head).clone() {
        Term::Fn { pos_args, named_args, .. } if !columns.is_empty() => {
            for (i, &arg) in pos_args.iter().enumerate() {
                let at = columns.iter().find(|(c, _)| *c == i).map(|(_, ty)| ty);
                let at = at.filter(|_| !matches!(kb.get_term(arg), Term::Var(_)));
                collect_term_type_constraints(kb, arg, at, st);
            }
            for (_, arg) in named_args {
                collect_term_type_constraints(kb, arg, None, st);
            }
        }
        _ => {
            collect_term_type_constraints(kb, head, None, st);
        }
    }
    st.checks_constructions = true;
    for node in body_nodes {
        collect_occurrence_type_constraints(
            kb,
            node,
            None,
            BodyPos::Goal(GoalCommit::Top),
            true,
            st,
        );
    }
}

/// What the walk of a clause ([`walk_clause`]) gives once its late positions are read
/// ([`settle_late_positions`]): each variable's type, resolved to the end and with the rigids
/// a bound was read at let vary again, and `extra` — types of the clause's own the caller
/// added to the walk — read the same way.
pub(super) fn finish_clause_typing(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    mut st: ClauseConstraints,
    extra: Vec<Value>,
) -> (ClauseTyping, Vec<Value>) {
    // The walk's own contradiction: two declared positions of one variable that disagree. A
    // late position never sets it.
    let contradiction = st.subst.is_contradiction();
    let mut disagreements = Vec::new();
    let rigids = settle_late_positions(kb, site, &mut st, &mut disagreements);
    judge_construction_instances(kb, &mut st);
    judge_head_fields(kb, site.domain(kb), &mut st);
    // What the walk and the late positions found at a place of their own, once each.
    disagreements.extend(std::mem::take(&mut st.found));
    // Proposal 077.1 stage 3 — and a value that nothing proves, where no test can. Asked of a
    // clause whose types agree: the type that a value would be tested at is otherwise in dispute.
    if disagreements.is_empty() && !matches!(site, ClauseSite::Query { refuse: false, .. }) {
        disagreements = unproved_values(kb, site, &st, &rigids);
    }
    let disagreements: Vec<ClauseDisagreement> = found_once(disagreements)
        .into_iter()
        .map(|d| d.resolved(kb, &st.subst, &rigids))
        .collect();
    let mut var_types = std::mem::take(&mut st.var_types);
    let subst = st.subst;
    // WI-9C2PZ — RESOLVE THE MAP THROUGH THE SUBSTITUTION IT BUILT, which until now was
    // collected and dropped. `rule r(?x, ?y) :- eq(?x, ?y), parent(of: ?x, is: ?)`
    // records both variables at this call's instantiation of `PartialEq.T` and then
    // binds that variable to `String` from `parent.of` — so the answer for `?y` is in
    // the substitution and nowhere else, and without this step `?y` stays an unknown
    // though `eq` forces it equal to a `String`.
    //
    // WI-741 CALLED THIS EXACT STEP UNSOUND AND WAS RIGHT AT THE TIME: with the
    // parameter uninstantiated, the variable it bound was the ONE alias every `eq` in
    // the rule shared, so resolving through it typed an `Int64` variable `String`
    // (measured, in the `mix` shape of
    // `wi741_two_spec_calls_at_different_carriers_do_not_contradict`). Per-application
    // instantiation is what makes the binding local to the call that made it, and
    // therefore what makes this sound. The two halves ship together for that reason.
    //
    // UNCONDITIONAL, including for a contradictory rule. Skipping it there was the first
    // cut and /code-review caught the asymmetry it created: [`relation_clause_columns`]
    // publishes a clause's columns whether or not the rule is contradictory, so one clause
    // of a relation would publish RAW column types while its siblings published resolved
    // ones — the inheritance silently not applying to that clause alone. There is nothing
    // to protect against either: a failed unification records no binding, so what σ holds
    // is exactly the agreements that were reached.
    //
    // TO THE END, not one step: a binding is a type of its own and may hold a variable
    // bound after it was made. `?p <=> box(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)` binds
    // the `T` of `<=>` to `Box[T = t]` and only then `t` to `compare`'s own parameter, so
    // one step left `?p` at `Box[T = t]` and `?x` at the other variable — two names for
    // what the clause says is one, which a reader of the two types cannot rejoin. The
    // unifier's occurs check is what makes this end.
    let resolve = |kb: &mut KnowledgeBase, ty: &Value| -> Value {
        let mut ty = ty.clone();
        loop {
            let (resolved, changed) = crate::kb::node_occurrence::subst_value_type(kb, &ty, &subst);
            ty = resolved;
            if !changed {
                break;
            }
        }
        unrigidify_clause_types(kb, &rigids, &ty)
    };
    for ty in var_types.values_mut() {
        *ty = resolve(kb, ty);
    }
    let unread = st.unread.iter().map(|ty| resolve(kb, ty)).collect();
    let unread_vars = std::mem::take(&mut st.unread_vars);
    let some_typed = std::mem::take(&mut st.some_typed);
    let fact_keys = std::mem::take(&mut st.fact_keys);
    // In the terms `var_types` is in: walked to the end, with the rigids the parameters again.
    let column_types: Vec<GoalColumnTypes> = std::mem::take(&mut st.column_types)
        .into_iter()
        .map(|GoalColumnTypes { goal, columns, refused }| {
            let columns = resolve(kb, &Value::term(columns));
            let columns = crate::kb::node_occurrence::value_to_term(kb, &columns)
                .expect("a goal's column types are types, which have terms");
            GoalColumnTypes { goal, columns, refused }
        })
        .collect();
    let leaf_types = std::mem::take(&mut st.leaf_types).into_iter().map(|(leaf, ty)| (leaf, resolve(kb, &ty))).collect();
    // Each value the typing settled, at its position's type in the terms `var_types` is in.
    let settled = std::mem::take(&mut st.settled)
        .into_iter()
        .map(|mut settled| {
            settled.position = resolve(kb, &settled.position);
            settled
        })
        .collect();
    let extra = extra.iter().map(|ty| resolve(kb, ty)).collect();
    let at_own = open_copies_at_own(kb, &subst, &st.at_own);
    let for_fills = FillTypes { leaf_types, at_own };
    (
        ClauseTyping {
            var_types,
            contradiction,
            disagreements,
            unread,
            unread_vars,
            some_typed,
            fact_keys,
            column_types,
            for_fills,
            settled,
        },
        extra,
    )
}

/// WI-20261129-ZY2BQ — the instances a STORED call's bracket binds its callee's type
/// parameters to, as [`constrain_application`] takes a call's (`call_bracket_instances` reads
/// an occurrence's): `None` where `term` carries no bracket. An entry naming no parameter of
/// the callee, one positional entry too many, and a callee whose requirements do not resolve
/// at the bracket are each a finding of the clause, and the bracket is read without them.
fn stored_call_bracket_instances(
    kb: &mut KnowledgeBase,
    term: TermId,
    functor: Symbol,
    st: &mut ClauseConstraints,
) -> Option<Vec<(VarId, TermId)>> {
    let entries = crate::kb::node_occurrence::stored_call_bracket(kb, term)?;
    let span = kb.term_span(term).or(st.at);
    let context = TypeErrorContext::OperationTypeParams { op_name: functor };
    let Some(op) = lookup_operation_info_full(kb, functor) else {
        st.found.push(ClauseDisagreement {
            span,
            context,
            misfit: Misfit::Said {
                expected: "an operation, whose bracket binds its type parameters".to_string(),
                actual: format!("`{}`, which declares none", kb.qualified_name_of(functor)),
            },
        });
        return Some(Vec::new());
    };
    let declared = call_bracket_scopes(kb, &op, functor);
    let named_params: Vec<Var> = entries
        .iter()
        .filter_map(|(name, _)| *name)
        .filter_map(|name| declared.iter().find(|(p, _)| kb.local_name_of(*p) == kb.local_name_of(name)).map(|(_, v)| *v))
        .collect();
    let mut positional = declared.iter().map(|(_, v)| *v).filter(|v| !named_params.contains(v));
    let mut instances: Vec<(VarId, TermId)> = Vec::new();
    let mut misread = false;
    for (name, value) in &entries {
        let param = match name {
            Some(name) => declared
                .iter()
                .find(|(p, _)| kb.local_name_of(*p) == kb.local_name_of(*name))
                .map(|(_, v)| *v),
            None => positional.next(),
        };
        let (Some(Var::Global(vid)), Value::Term { id, .. }) = (param, value) else {
            let bound = match name {
                Some(name) => format!("`{}`, which names no type parameter of it", kb.local_name_of(*name)),
                None => "more types than it has type parameters".to_string(),
            };
            let params = bracket_param_names(kb, functor).join(", ");
            st.found.push(ClauseDisagreement {
                span,
                context: context.clone(),
                misfit: Misfit::Said {
                    expected: format!(
                        "a bracket binding `{}`'s type parameters ({params})",
                        kb.qualified_name_of(functor),
                    ),
                    actual: format!("one binding {bound}"),
                },
            });
            misread = true;
            continue;
        };
        instances.push((vid, *id));
    }
    // What the bracket names must be what the callee's requirements resolve at: `Hash[T =
    // K]` at `Map.empty[K = Float, …]` has no provider, and the map would be made with none.
    // Read with the call's arguments where they are literals, as the run reads it with its
    // evaluated ones (`reduce_op_value`), so a parameter an argument fixes is fixed here too;
    // a bracket already refused above is not read again.
    if misread {
        return Some(instances);
    }
    let args = stored_call_literal_args(kb, term, functor);
    let refused = match resolve_bridge_requirements_bracketed(kb, functor, &args, &entries) {
        BridgeRequirements::Unresolvable { detail } => Some(detail),
        BridgeRequirements::Ambiguous { requirement, candidates } => {
            Some(format!("`{requirement}` is answered by {}, and the bracket names none", candidates.join(", ")))
        }
        // The arguments pinned a goal no provider answers: a defect the bracket's types show.
        BridgeRequirements::Refused {
            spec_sort,
            why: why @ UnavailableWhy::NoProvider { .. },
        } => Some(refused_requirement_detail(kb, functor, spec_sort, &why)),
        // A slot the literal arguments leave undetermined — the others stand for a fresh
        // variable, which fixes no type — says nothing about the bracket: the run reads the
        // call with its evaluated arguments, and refuses it there if they leave it so too
        // (WI-20261216-N0XG2).
        BridgeRequirements::Refused { .. } | BridgeRequirements::NoneNeeded | BridgeRequirements::Resolved(..) => None,
    };
    if let Some(detail) = refused {
        st.found.push(ClauseDisagreement {
            span,
            context,
            misfit: Misfit::Said {
                expected: format!("a bracket at which `{}`'s requirements resolve", kb.qualified_name_of(functor)),
                actual: detail,
            },
        });
    }
    Some(instances)
}

/// The arguments of the stored call `term`, in `functor`'s parameter order, as the bridge
/// reads a call's ([`resolve_bridge_requirements_bracketed`]): a literal as itself, anything
/// else — a call, a construction, a variable — as a fresh variable, which fixes no type. Empty
/// where the arguments do not fill the parameters, which the call's own check reports.
fn stored_call_literal_args(kb: &mut KnowledgeBase, term: TermId, functor: Symbol) -> Vec<Value> {
    let Term::Fn { pos_args, named_args, .. } = kb.get_term(term).clone() else {
        return Vec::new();
    };
    let bracket_key = kb.try_resolve_symbol("anthill.reflect.type_arg");
    let params: Vec<Symbol> = kb.symbols.arg_places(functor).to_vec();
    let mut slots: Vec<Option<TermId>> = vec![None; params.len()];
    for (label, arg) in named_args.iter().filter(|(k, _)| Some(*k) != bracket_key) {
        match params.iter().position(|p| kb.local_name_of(*p) == kb.local_name_of(*label)) {
            Some(i) if slots[i].is_none() => slots[i] = Some(*arg),
            _ => return Vec::new(),
        }
    }
    let mut positional = pos_args.iter();
    for slot in slots.iter_mut().filter(|s| s.is_none()) {
        *slot = positional.next().copied();
    }
    if positional.next().is_some() || slots.iter().any(Option::is_none) {
        return Vec::new();
    }
    slots
        .into_iter()
        .flatten()
        .map(|arg| match kb.get_term(arg) {
            Term::Const(_) => Value::term(arg),
            _ => {
                let name = kb.intern("_");
                Value::Var(Var::Global(kb.fresh_var(name)))
            }
        })
        .collect()
}

/// WI-20261129-ZY2BQ — a stored call's bracket says the type it is made at, all of it: the
/// call's result at the bracket names no parameter the bracket left open (`Map.empty[K =
/// String]()` says no `V`), and it fits the position the call fills (a field of `Map[K =
/// String, V = Int64]` holds no `Map.empty[K = Int64, V = Int64]()`).
fn stored_bracket_call_fits(
    kb: &mut KnowledgeBase,
    term: TermId,
    functor: Symbol,
    position: Option<&Value>,
    result: Option<&CallResult>,
    st: &mut ClauseConstraints,
) {
    let Some(result) = result else { return };
    let span = kb.term_span(term).or(st.at);
    let walked = walk_type_deep_value(kb, &st.subst, &result.ty);
    if !kb.value_is_ground(&walked, &Substitution::new()) {
        let names = bracket_param_names(kb, functor);
        st.found.push(ClauseDisagreement {
            span,
            context: TypeErrorContext::OperationTypeParams { op_name: functor },
            misfit: Misfit::Said {
                expected: format!(
                    "a bracket that says every type `{}` is made at ({})",
                    kb.qualified_name_of(functor),
                    names.join(", ")
                ),
                actual: format!("one that leaves its result `{}` open", type_display_name_value(kb, &walked)),
            },
        });
        return;
    }
    let Some(position) = position else { return };
    let mut trial = st.subst.clone();
    if unify_types(kb, &mut trial, position, &result.ty) {
        st.subst = trial;
    } else {
        let misfit = Misfit::types(kb, &st.subst, position, &result.ty);
        st.found.push(ClauseDisagreement {
            span,
            context: TypeErrorContext::OperationReturn { op_name: functor, surface: None },
            misfit,
        });
    }
}

/// A computed value in a clause's head, at the type of the slot it fills ([`judge_head_fields`]).
pub(super) struct HeadField {
    term: TermId,
    slot: Value,
    /// What names it in a refusal: its functor, or a dotted name's last segment.
    name: Symbol,
    /// Is it a dotted name (`K.seven`)? A stored term does not tell one from a call of the
    /// projection it is stored as, so nothing is read of what it names.
    dotted: bool,
    /// What it gives where it is an operation's call; any other is typed as it is written.
    call: Option<CallResult>,
}

/// Hold what `term` gives in a slot declared `position` — `call`, where it is an operation's call —
/// for [`judge_head_fields`]: at a field that is an `Option`, whatever computes it; at a parameter
/// of a call (`of_a_call`), a call or a value that equations define (`ite(…)`).
pub(super) fn hold_head_field(
    kb: &KnowledgeBase,
    term: TermId,
    position: Option<&Value>,
    call: Option<CallResult>,
    of_a_call: bool,
    st: &mut ClauseConstraints,
) {
    let Some(slot) = position.filter(|slot| of_a_call || is_option_type(kb, *slot)) else {
        return;
    };
    if st.in_code {
        return;
    }
    let (functor, applied) = match kb.get_term(term) {
        Term::Fn { functor, .. } => (*functor, true),
        Term::Ref(name) | Term::Ident(name) => (*name, false),
        _ => return,
    };
    if crate::kb::load::is_written_option(kb, &term) {
        let asked = (!of_a_call).then(|| asked_at_option(kb, slot, &Value::term(term)));
        let Some(asked) = asked.flatten() else { return };
        let head = asked.value.head(kb);
        let undeclared = |name| kb.symbol_declares_nothing(name);
        if matches!(head, ViewHead::Var(_)) || head.functor_sym().is_some_and(undeclared) {
            return;
        }
        st.head_fields.push(HeadField {
            term,
            slot: slot.clone(),
            name: functor,
            dotted: false,
            call: None,
        });
        return;
    }
    let by_equations = kb.has_kind(functor, crate::intern::SymbolKind::EquationFunctor);
    // A construction is held to its field where the clause's constructions are.
    if of_a_call && call.is_none() && !by_equations
        || is_construction_functor(kb, functor)
        || applied && kb.symbol_declares_nothing(functor)
    {
        return;
    }
    let dotted = kb.qualified_name_of(functor) == dt::qualified(dt::FIELD_ACCESS);
    let member = match kb.get_term(term) {
        Term::Fn { pos_args, .. } if dotted => match pos_args.get(1).map(|m| kb.get_term(*m)) {
            Some(Term::Ref(name) | Term::Ident(name)) => Some(*name),
            _ => None,
        },
        _ => None,
    };
    let held = HeadField {
        term,
        slot: slot.clone(),
        name: member.unwrap_or(functor),
        dotted,
        call: call.filter(|_| !dotted),
    };
    if of_a_call {
        st.head_call_arguments.push(held);
    } else {
        st.head_fields.push(held);
    }
}

/// WI-20261227-0H77H — a call in a clause's head that gives the PAYLOAD of the `Option` field it
/// stands in is refused, naming the `some(…)` to write. A head is stored and matched as written
/// (proposal 068 §1.3): a call there is a pattern over the operation, and no `some` is put around
/// it, as one is around written data (the loader) and around a computed value in a body or a query
/// ([`dispatch_calls_in_occ`]). A call that gives an `Option` is stored as it stands. One whose type
/// the whole clause leaves open may be either and is refused, asking which: stored as the field's
/// value, `rule bx(id: 5, v: idE(?x)) :- bx(id: 6, v: some(?x))`, over `v: Option[T = E]` and
/// `idE(x: E) -> E`, held a bare payload that no goal met, with no message (MEASURED). In a body
/// such a call types the variables it holds, and a value that does not fit them is refused there.
///
/// AN EQUATION'S SIDES TOO, tagged `@[simp]` or not. A proof uses an equation as it is stored, and
/// its left side is matched as it is stored: `f(item(id: ?i, note: txt(?n))) <=> 0` would meet no
/// body, each of which holds `some(txt(…))`. Only where the replacement is spliced into a body is
/// it typed again, and the `some` put in there.
///
/// A VALUE THAT EQUATIONS DEFINE TOO (`ite(true, "x", "y")`), at the type of what they rewrite it
/// to; one they do not rewrite as it is written is refused, its type unknown.
///
/// NOR OF WHAT A COMPOUND EXPRESSION HOLDS, a `lambda`, `let`, `match` or `if` of the head
/// ([`is_compound_expression`]): no goal and no proof meets the form a head stores one in, a fact's
/// `lambda` is not applied, and an equation puts the occurrence of its right side into a body,
/// which is typed there and gets its `some(…)`: `renum(?i) <=> (match ?i case item(_, n) ->
/// item(id: 2, note: n))` gives `item(id: 2, note: some("q"))` (MEASURED).
///
/// NOR OF WHAT A QUOTE HOLDS, which is code as written, and is met by the same code.
///
/// NOT ASKED of a call an operation is given (`g(txt(?n))` over `g(o: Option[T = String])`): there
/// the loader puts no `some` around written data either, and a head holds `g("x")` for it.
///
/// Read once the clause is typed, whose body may be what types the call: `item(id: 5, note:
/// idt(?n)) :- named(id: 1, name: ?n)`, over `idt[A](a: A) -> A`, gives a `String`. So may a call
/// it holds, `idt(txt(1))`, each read here at the parameter it fills, on a copy: a head's call is
/// not typed as a body's is, and one that does not fit its parameter says nothing.
pub(super) fn judge_head_fields(
    kb: &mut KnowledgeBase,
    domain: Symbol,
    st: &mut ClauseConstraints,
) {
    let fields = std::mem::take(&mut st.head_fields);
    let arguments = std::mem::take(&mut st.head_call_arguments);
    if fields.is_empty() {
        return;
    }
    let mut typed = st.trial();
    let env = clause_typing_env(kb, domain, &typed);
    let gives = |kb: &mut KnowledgeBase, typed: &ClauseConstraints, held: &HeadField| {
        let gives = match &held.call {
            Some(call) => {
                let at = kb.term_span(held.term).or(typed.at);
                at.and_then(|at| computed_result_type(kb, domain, typed, call, at))
                    .unwrap_or_else(|| call.ty.clone())
            }
            None => {
                let written = head_occurrence(kb, held.term);
                probed_typing(kb, &env, &written)?.ty
            }
        };
        Some(walk_type_deep_value(kb, &typed.subst, &gives))
    };
    let meet =
        |kb: &mut KnowledgeBase, typed: &mut ClauseConstraints, slot: &Value, gives: &Value| {
            let mut met = typed.subst.clone();
            if unify_types(kb, &mut met, slot, gives) {
                typed.subst = met;
            }
        };
    for held in arguments {
        let Some(gives) = gives(kb, &typed, &held) else {
            continue;
        };
        let slot = some_payload_slot(kb, &typed.subst, &held.slot, &gives).unwrap_or(held.slot);
        meet(kb, &mut typed, &slot, &gives);
    }
    // The deepest in options first, as a body's are read ([`settle_in_rounds`]): `some(opt(1))`
    // says that the `Option[T = E]` fields of `bk(v: opt(1), w: some(opt(1)))` hold options, and
    // `opt(1)` is the payload of the other. Each judged alone, it was stored as the field's value
    // beside an option of options, with no message (MEASURED).
    let mut fields: Vec<_> = fields
        .into_iter()
        .map(|held| (gives(kb, &typed, &held), held))
        .collect();
    fields.sort_by_cached_key(|(gives, _)| {
        std::cmp::Reverse(
            gives
                .as_ref()
                .map_or(0, |ty| option_depth(kb, &typed.subst, ty)),
        )
    });
    for (gives, held) in fields {
        let written = head_occurrence(kb, held.term);
        let slot = walk_type_deep_value(kb, &typed.subst, &held.slot);
        let judged = at_option(kb, &typed.subst, &held.slot, gives.clone(), &written);
        let (expected, actual) = match judged {
            ComputedAtOption::Own => {
                if let Some(gives) = gives {
                    meet(kb, &mut typed, &held.slot, &gives);
                }
                continue;
            }
            ComputedAtOption::Unknown => {
                let actual = if held.dotted {
                    let name = kb.local_name_of(held.name);
                    undecided_payload("a dotted name", &format!("import it and write `{name}`"))
                } else {
                    undecided_payload("a value", GIVEN_BY_A_GOAL)
                };
                (type_display_name_value(kb, &slot), actual)
            }
            ComputedAtOption::Payload(gives) => {
                let applied = matches!(kb.get_term(held.term), Term::Fn { .. });
                let args = if applied { "(…)" } else { "" };
                let what = format!("{}{args}", kb.local_name_of(held.name));
                (
                    written_some(kb, &slot, &what, "a call in a clause's head"),
                    type_display_name_value(kb, &gives),
                )
            }
        };
        st.found.push(ClauseDisagreement {
            span: kb.term_span(held.term).or(st.at),
            context: TypeErrorContext::OperationReturn {
                op_name: held.name,
                surface: None,
            },
            misfit: Misfit::Said { expected, actual },
        });
    }
}

/// The term `term` of a clause's head as an occurrence, for the typer to read.
fn head_occurrence(kb: &mut KnowledgeBase, term: TermId) -> Rc<NodeOccurrence> {
    crate::kb::node_occurrence::value_as_occurrence(kb, &Value::term(term))
}

/// `what`, a computed value at an `Option` slot that nothing gives a type, as a refusal says it;
/// `own` is how to write it where it is the slot's own value.
pub(super) fn undecided_payload(what: &str, own: &str) -> String {
    format!(
        "{what} whose type is not known here: write `some(…)` around it where it is what the \
         option holds, and where it is an option itself {own}"
    )
}

/// [`undecided_payload`]'s `own` in a clause.
const GIVEN_BY_A_GOAL: &str =
    "write a variable in its place, which a goal of the clause's body gives (`?v = …`)";

/// What an `Option` field declared `slot` expects in place of `what`, its payload, where the clause
/// holds `whose` as written.
pub(super) fn written_some(kb: &KnowledgeBase, slot: &Value, what: &str, whose: &str) -> String {
    format!(
        "{}, written `some({what})` ({whose} is stored as written, so no `some` is put around it)",
        type_display_name_value(kb, slot)
    )
}

/// Collect type constraints from a term: for each variable in an operation/entity
/// argument position, record the expected type. `position` is the declared type of the
/// position `term` fills, as [`collect_occurrence_type_constraints`] takes it. Answers what `term`
/// gives where it is an operation's call, for [`judge_head_fields`].
pub(super) fn collect_term_type_constraints(
    kb: &mut KnowledgeBase,
    term: TermId,
    position: Option<&Value>,
    st: &mut ClauseConstraints,
) -> Option<CallResult> {
    match kb.get_term(term) {
        Term::Fn {
            functor,
            pos_args,
            named_args,
            ..
        } => {
            let functor = *functor;
            let pos_args = pos_args.clone();
            let mut named_args = named_args.clone();

            // WI-20261129-ZY2BQ — a call a fact stores with its bracket
            // (`Map.empty[K = String, V = Int64]()`) is made at what the bracket says.
            let bracket = stored_call_bracket_instances(kb, term, functor, st);
            if bracket.is_some() {
                if let Some(key) = kb.try_resolve_symbol("anthill.reflect.type_arg") {
                    named_args.retain(|(k, _)| *k != key);
                }
            }
            let instances = bracket.as_deref().unwrap_or(&[]);

            // Expected types from operation params or entity fields — the dispatch the
            // body walker applies to an occurrence, on the head's `TermId` arguments.
            let (nested, result) =
                constrain_application(kb, functor, &pos_args, &named_args, instances, position, st);

            let around = st.in_code;
            st.in_code =
                around || is_compound_expression(kb, functor) || kb.is_quote_functor(functor);

            // Recurse into subterms, positional then named — the order
            // [`NestedPositions`] counts in.
            let args = pos_args.iter().chain(named_args.iter().map(|(_, arg)| arg));
            for (index, &arg) in args.enumerate() {
                let position = nested_position(&nested, index);
                let call = collect_term_type_constraints(kb, arg, position, st);
                hold_head_field(kb, arg, position, call, result.is_some(), st);
            }
            st.in_code = around;
            // After the arguments: a parameter a nested call's result fixes is fixed by now.
            if bracket.is_some() {
                stored_bracket_call_fits(kb, term, functor, position, result.as_ref(), st);
                return None;
            }
            result
        }
        Term::Ref(name) | Term::Ident(name) => {
            let name = *name;
            constrain_constant_constructor(kb, name, position, st);
            // The name of an operation with no parameters is its call, and so is any operation's at
            // an `Option` field, where the loader puts a function's name in its `some(…)`.
            if !kb.has_kind(name, crate::intern::SymbolKind::Operation)
                || !(operation_is_nullary(kb, name)
                    || position.is_some_and(|slot| is_option_type(kb, slot)))
            {
                return None;
            }
            constrain_application::<TermId>(kb, name, &[], &[], &[], position, st).1
        }
        _ => None,
    }
}
