//! A body held to the guarded elements of its own effect row (kernel-language.md §5.5).
//!
//! `L :- g` in an operation's row says that after a call `L` is possible only where `g`
//! holds. The boundary's coverage check ([`undeclared_effects`]) reads a guarded element as
//! its label, so it cannot see where in the body `L` is incurred; the check is made at each
//! call instead, where Γ says what holds.

use super::*;

/// The elements of an operation's declared row that admit a label only under a guard,
/// beside those that admit one unconditionally: what each call in its body is held to
/// ([`hold_call_to_guarded_row`]). Read as the boundary's coverage check reads the row —
/// every projection eliminated, through the operation's rigidify and through aliases.
pub(crate) struct GuardedRow {
    op: Symbol,
    rigidify: Rc<Substitution>,
    unguarded: Vec<Value>,
    guarded: Vec<GuardedElement>,
}

struct GuardedElement {
    label: Value,
    /// `None` for a guard whose conjuncts cannot be read, which is then never shown to hold.
    conjuncts: Option<Vec<Value>>,
    /// The label as the row writes it, for the refusal.
    written: String,
}

impl GuardedRow {
    /// The row `effective_effects` of the operation `op`, or `None` where it holds no guarded
    /// element.
    pub(super) fn of(
        kb: &mut KnowledgeBase,
        op: Symbol,
        rigidify: &Rc<Substitution>,
        effective_effects: &[Value],
    ) -> Option<GuardedRow> {
        let guard_key = kb.intern("guard");
        let mut unguarded = Vec::new();
        let mut guarded = Vec::new();
        for e in effective_effects {
            if let Some(label) = guarded_effect_label(kb, e) {
                let conjuncts =
                    named_child_value(kb, e, guard_key).and_then(|g| guard_conjuncts(kb, &g));
                guarded.push(GuardedElement {
                    written: type_display_name_value(kb, &label),
                    label: in_body_vocabulary(kb, rigidify, &label),
                    conjuncts,
                });
                continue;
            }
            let Some((mut admitting, _absent)) = explode_declared_effect_row(kb, e) else {
                unguarded.push(in_body_vocabulary(kb, rigidify, e));
                continue;
            };
            // A row element flattens a guarded atom inside it to its label; one occurrence of
            // that label is the guarded atom's, as at a call's discharge.
            for (label, guard) in collect_guarded_atoms(kb, &Substitution::new(), e) {
                if let Some(at) = admitting
                    .iter()
                    .position(|a| views_structurally_equal(kb, a, &label))
                {
                    admitting.remove(at);
                }
                guarded.push(GuardedElement {
                    written: type_display_name_value(kb, &label),
                    label: in_body_vocabulary(kb, rigidify, &label),
                    conjuncts: guard_conjuncts(kb, &guard),
                });
            }
            for a in &admitting {
                unguarded.push(in_body_vocabulary(kb, rigidify, a));
            }
        }
        (!guarded.is_empty()).then(|| GuardedRow {
            op,
            rigidify: Rc::clone(rigidify),
            unguarded,
            guarded,
        })
    }
}

fn in_body_vocabulary(kb: &mut KnowledgeBase, rigidify: &Substitution, v: &Value) -> Value {
    let v = walk_type_deep_value(kb, rigidify, v);
    dealiased(kb, &v)
}

/// Does a row element with the label `declared` admit the incurred label `incurred`? As the
/// boundary's coverage check decides it: the same label, or an `Error` label a boundary at the
/// declared payload catches.
fn admits(
    kb: &mut KnowledgeBase,
    rigidify: &Substitution,
    declared: &Value,
    incurred: &Value,
) -> bool {
    views_structurally_equal(kb, incurred, declared)
        || error_label_admits(kb, rigidify, declared, incurred)
}

/// Hold the effects one call of an operation incurs (`kept`, each a label or a guarded atom of
/// the callee's row, after the call's own discharge) to the guarded elements of the enclosing
/// operation's row ([`hold_incurred`]), the callee's parameters substituted in its guards by
/// `sigma`. A refusal goes to `refusals` where it is given — a spec operation's own row at a
/// call a pin may yet charge another row ([`SpecRowVerdict`]) — and is made here otherwise.
#[allow(clippy::too_many_arguments)]
pub(super) fn hold_call_to_guarded_row(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    flow: &FlowEnv,
    sigma: &CallSigma,
    kept: &[Value],
    callee: Symbol,
    span: Option<Span>,
    refusals: Option<&mut Vec<TypeError>>,
) -> Result<(), TypeError> {
    if env.guarded_row().is_none() {
        return Ok(());
    }
    let guard_key = kb.intern("guard");
    let incurred: Vec<(Value, Option<Vec<Value>>)> = kept
        .iter()
        .map(|effect| match guarded_effect_label(kb, effect) {
            Some(label) => {
                let guard =
                    named_child_value(kb, effect, guard_key).and_then(|g| guard_conjuncts(kb, &g));
                (label, guard)
            }
            None => (effect.clone(), None),
        })
        .collect();
    hold_incurred(kb, env, flow, sigma, &incurred, callee, span, refusals)
}

/// Hold the application of a function value `f` (`callee`, of type `fn_type`) to the guarded
/// elements of the enclosing operation's row ([`hold_incurred`]). `labels` is the function's
/// row as its arrow writes it, flattened; a label a guarded element of that row flattened to keeps that
/// guard, its binders — the places of a callback parameter — substituted by the arguments. Each
/// label is held as the application incurs it, over the arguments' places: `at_call[i]` for
/// `labels[i]`.
#[allow(clippy::too_many_arguments)]
pub(super) fn hold_application_to_guarded_row(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    flow: &FlowEnv,
    fn_type: &Value,
    labels: &[Value],
    at_call: &[Vec<Value>],
    callee: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
    span: Option<Span>,
) -> Result<(), TypeError> {
    if env.guarded_row().is_none() {
        return Ok(());
    }
    // Each label takes one guarded atom of the row, the first not yet taken. TAKEN is its own
    // mark, not a guard read: a guard `guard_conjuncts` cannot read is `None`, never shown
    // to hold, and its label is taken all the same — read off the guard, the next atom of an
    // equal label would take it again and its guard stand on the wrong label
    // (WI-20261221-0H36M, review; such a guard read as `:- true` before). No program was
    // found to write one, so no row drives it.
    let mut incurred: Vec<(Value, Option<Vec<Value>>, bool)> =
        labels.iter().map(|l| (l.clone(), None, false)).collect();
    let row = arrow_parts(kb, fn_type).and_then(|(_, _, row)| row);
    for (label, guard) in row
        .map(|row| collect_guarded_atoms(kb, &Substitution::new(), &row))
        .unwrap_or_default()
    {
        if let Some((_, slot, taken)) = incurred
            .iter_mut()
            .find(|(l, _, taken)| !*taken && views_structurally_equal(kb, l, &label))
        {
            *slot = guard_conjuncts(kb, &guard);
            *taken = true;
        }
    }
    let incurred: Vec<(Value, Option<Vec<Value>>)> = incurred
        .into_iter()
        .zip(at_call)
        .flat_map(|((_, guard, _), labels)| labels.iter().map(move |l| (l.clone(), guard.clone())))
        .collect();
    // A guard in a function's row names a binder as it is written (`eq(x, 0)` reads `x`).
    let binders: Vec<Symbol> = kb
        .symbols
        .arg_places(callee)
        .to_vec()
        .into_iter()
        .map(|place| {
            let name = short_name_of(kb.local_name_of(place)).to_owned();
            kb.intern(&name)
        })
        .collect();
    let mut sigma = CallSigma::default();
    // Each positional argument fills the slot the call's ranking gives it.
    let slots = positional_param_indices(kb, &binders, pos_args.len(), named_args);
    for (i, (arg, slot)) in pos_args.iter().zip(slots).enumerate() {
        if let Some(binder) = slot.and_then(|p| binders.get(p)) {
            sigma.bind(kb, *binder, arg, result_at(pos_results, i));
        }
    }
    for (k, (label, arg)) in named_args.iter().enumerate() {
        let name = short_name_of(kb.local_name_of(*label)).to_owned();
        let binder = kb.intern(&name);
        if binders.contains(&binder) {
            sigma.bind(kb, binder, arg, result_at(named_results, k));
        }
    }
    hold_incurred(kb, env, flow, &sigma, &incurred, callee, span, None)
}

/// Where the enclosing operation's row admits a label `L` a call incurs only under guards, one
/// of them must be proved at the call: from Γ (`flow` — branch conditions, match arms, the
/// knowledge base's laws), with the callee's own guard for `L` as a hypothesis, its parameters
/// substituted by `sigma` ([`guard_at_call`]). A write through a local name is read as the memory it reaches at the
/// call (§5.6). Otherwise the call is refused, naming `L` and the guard — into `refusals` where
/// it is given ([`hold_call_to_guarded_row`]).
#[allow(clippy::too_many_arguments)]
fn hold_incurred(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    flow: &FlowEnv,
    sigma: &CallSigma,
    incurred: &[(Value, Option<Vec<Value>>)],
    callee: Symbol,
    span: Option<Span>,
    mut refusals: Option<&mut Vec<TypeError>>,
) -> Result<(), TypeError> {
    let Some(row) = env.guarded_row() else {
        return Ok(());
    };
    let row = Rc::clone(row);
    for (label, own_guard) in incurred {
        let reached = charge_local_writes(
            kb,
            env,
            &flow.branch,
            ScopeEnd::Arm,
            0,
            std::slice::from_ref(label),
        );
        for charged in reached {
            let key = in_body_vocabulary(kb, &row.rigidify, &charged);
            if row
                .unguarded
                .iter()
                .any(|d| admits(kb, &row.rigidify, d, &key))
            {
                continue;
            }
            let held: Vec<&GuardedElement> = row
                .guarded
                .iter()
                .filter(|g| admits(kb, &row.rigidify, &g.label, &key))
                .collect();
            // A label no element admits is the boundary's to report.
            let Some(first) = held.first() else {
                continue;
            };
            let mut at_call = flow.clone();
            for conjunct in own_guard.iter().flatten() {
                for hypothesis in guard_at_call(kb, callee, conjunct, sigma) {
                    at_call = at_call.assume(kb, hypothesis);
                }
            }
            let shown = held.iter().any(|g| {
                g.conjuncts.as_ref().is_some_and(|conjuncts| {
                    conjuncts.iter().all(|c| {
                        let goal = goal_form(kb, c.clone());
                        prove_from_gamma_over(kb, env, &at_call, &goal)
                    })
                })
            });
            if shown {
                continue;
            }
            let refusal = guarded_row_refusal(kb, row.op, first, callee, &charged, span);
            if let Some(refusals) = refusals.as_deref_mut() {
                refusals.push(refusal);
            } else if let Some(err) = env.defer_precondition(refusal) {
                return Err(err);
            }
        }
    }
    Ok(())
}

/// A conjunct of the callee's own guard as it reads at the call, `sigma` substituted
/// ([`CallSigma::clause_as_facts`]). Nothing where it names a parameter `sigma` does not bind.
/// That parameter is the callee's, and it is the caller's own where the call is recursive.
fn guard_at_call(
    kb: &mut KnowledgeBase,
    callee: Symbol,
    conjunct: &Value,
    sigma: &CallSigma,
) -> Vec<Value> {
    let placeholder = kb.alloc(Term::Const(Literal::Bool(true)));
    let bound: HashMap<Symbol, TermId> = sigma.params().map(|p| (p, placeholder)).collect();
    let probe = substitute_ref_terms(kb, conjunct, &bound);
    if kb.value_has_open_world_ref(&probe, &Substitution::new()) {
        return Vec::new();
    }
    // A function value's binders are at the types of the arguments they are given.
    let params = crate::kb::op_info::lookup_operation_info(kb, callee)
        .map(|op| op.params.clone())
        .unwrap_or_default();
    let env = sigma.clause_env(kb, &params);
    sigma.clause_as_facts(kb, &env, conjunct)
}

fn guarded_row_refusal(
    kb: &KnowledgeBase,
    op: Symbol,
    element: &GuardedElement,
    callee: Symbol,
    label: &Value,
    span: Option<Span>,
) -> TypeError {
    let label = type_display_name_value(kb, label);
    let guard = guard_display(kb, element.conjuncts.as_deref());
    TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::OperationEffects { op_name: op },
        expected: format!(
            "`{label}` only where `{guard}` holds, as the row declares `{} :- {guard}`",
            element.written
        ),
        actual: format!(
            "the call of `{}` incurs `{label}` where nothing shows `{guard}`",
            short_name_of(kb.local_name_of(callee))
        ),
    }
}

fn guard_display(kb: &KnowledgeBase, conjuncts: Option<&[Value]>) -> String {
    match conjuncts {
        Some(conjuncts) => conjuncts
            .iter()
            .map(|c| format_precondition_clause(kb, c))
            .collect::<Vec<_>>()
            .join(", "),
        None => "a guard that cannot be read".to_string(),
    }
}
