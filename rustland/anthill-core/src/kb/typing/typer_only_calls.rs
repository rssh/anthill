//! Proposal 077 S3b.6b++ (decided with the user 2026-12-14, "Yes, at the call") — AN OPERATION
//! THAT HANDS A PARAMETER TO A CLAUSE THAT RELIES ON IT, and the calls that fix the parameter.
//!
//! A clause of a sort relies on a parameter of its sort where it narrows a value of some type
//! only with a test at the parameter ([`KnowledgeBase::typer_only_reliance_routed`]), and a
//! citation that fixes such a parameter at a type with a part checked only at load is refused
//! where it is written (`rule_goal_routes::typer_only_citation_refusal`): the test there holds of
//! any value. An operation passes the parameter on where its body cites such a clause at a
//! parameter of its own, or of its sort — `operation cnt[X]() … = Fwd[A = X].go.takeN(5)
//! .length()`, `go.takeN(5).length()` in a member of `Fwd` — or calls an operation that relies on
//! one there. The operation relies on that parameter, and a call that fixes it at a type with a
//! part checked only at load is refused as the citation is: `cnt[X = Marker[T = Int64]]()` and
//! `Fwd[A = Marker[T = Int64]].cntIn()`. MEASURED before: both loaded and answered 3, every row
//! of `vals`, where `cnt[X = Int64]()` answers 1; at 6b+ they answered 1.
//!
//! A citation and a call are held to what their callee relies on once every body of the typer run
//! is typed: a clause relies on a parameter where the routing of every rule has found it, after the
//! rule bodies are typed, a call may be written before the body it calls, and an operation relies
//! on what the operations it calls rely on. So the run keeps what its bodies say ([`TyperOnlyRun`])
//! and judges it at its end ([`settle_typer_only_calls`]). A citation or a call typed outside a run
//! is judged where it is typed, against what the loads made so far found.

use super::*;

/// What the bodies a typer run types say of the parameters a clause or an operation relies on:
/// kept from the start of the run to the end of its typing ([`KnowledgeBase::typer_only_run`]).
#[derive(Default)]
pub(crate) struct TyperOnlyRun {
    notes: Vec<TyperOnlyNote>,
}

enum TyperOnlyNote {
    /// A citation of a relation in functional code.
    Cites(TyperOnlyCitation),
    /// A call of an operation, or a reference to one as a function value.
    Calls(TyperOnlyCall),
}

/// A citation of `relation` that fixes a parameter of its sort at a type naming a parameter of
/// its writer's, or with a part checked only at load.
struct TyperOnlyCitation {
    /// The operation whose body the citation is written in: `None` in a const's value.
    writer: Option<Symbol>,
    relation: Symbol,
    /// The parameter by its canonical variable, what the citation fixes it at, and the parameters
    /// of the writer's own or of its sort that names, each at the depth a test at it reads it.
    at: Vec<(VarId, Value, Vec<(VarId, TestDepth)>)>,
    span: Option<Span>,
    source: crate::span::SourceId,
}

struct TyperOnlyCall {
    /// The operation whose body the call is written in: `None` in a const's value, a clause's
    /// body or a query.
    caller: Option<Symbol>,
    callee: Symbol,
    at: Vec<CalledParam>,
    span: Option<Span>,
    source: crate::span::SourceId,
}

/// A parameter of a call's callee and what the call fixes it at.
struct CalledParam {
    /// The parameter by its variable: the callee's own as its signature holds it, its sort's the
    /// canonical one.
    var: VarId,
    value: Value,
    /// The parameters of the caller's own or of its sort that `value` names, each at the depth a
    /// test at `value` reads it.
    names: Vec<(VarId, TestDepth)>,
}

/// Begin a typer run's record; the record of a run this one is made inside, if any, to be handed
/// back by [`settle_typer_only_calls`].
pub(super) fn begin_typer_only_run(kb: &mut KnowledgeBase) -> Option<TyperOnlyRun> {
    kb.typer_only_run.replace(TyperOnlyRun::default())
}

/// How much the run in progress has recorded: a pass that types a body the run types again, or
/// one a sealed load typed, takes its record back to here ([`truncate_typer_only_run`]).
pub(super) fn typer_only_run_mark(kb: &KnowledgeBase) -> usize {
    kb.typer_only_run.as_ref().map_or(0, |run| run.notes.len())
}

/// Take back what the run recorded since `mark` ([`typer_only_run_mark`]).
pub(super) fn truncate_typer_only_run(kb: &mut KnowledgeBase, mark: usize) {
    if let Some(run) = kb.typer_only_run.as_mut() {
        run.notes.truncate(mark);
    }
}

/// A citation of the relation `sym` in functional code, typed inside a typer run, at `at`: what
/// it fixes each parameter of `sym`'s sort at, by the parameter's canonical variable. Recorded
/// where it fixes one at a type that names a parameter of the writer's own or of its sort, or at
/// one with a part checked only at load, to be judged once every body is typed
/// ([`settle_typer_only_calls`]).
pub(super) fn note_typer_only_citation(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    sym: Symbol,
    span: Option<Span>,
    source: crate::span::SourceId,
    at: Vec<(VarId, Value)>,
) {
    let at: Vec<(VarId, Value, Vec<(VarId, TestDepth)>)> = at
        .into_iter()
        .filter_map(|(canonical, value)| {
            let names = body_params_in(kb, env.param_rigids(), &value);
            (!names.is_empty() || typer_only_part(kb, &value).is_some()).then_some((canonical, value, names))
        })
        .collect();
    let citation = TyperOnlyCitation {
        writer: env.enclosing_op(),
        relation: sym,
        at,
        span,
        source,
    };
    if let (false, Some(run)) = (citation.at.is_empty(), kb.typer_only_run.as_mut()) {
        run.notes.push(TyperOnlyNote::Cites(citation));
    }
}

/// A call of the operation `callee`, or a reference to it as a function value, whose substitution
/// `subst` fixes the callee's parameters: its own, and its sort's. Inside a typer run the call is
/// recorded, to be judged once every body is typed ([`settle_typer_only_calls`]); outside one it
/// is judged here, against what the loads found.
pub(super) fn note_typer_only_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    callee: Symbol,
    span: Option<Span>,
    source: crate::span::SourceId,
) -> Result<(), TypeError> {
    // Outside a run, where no clause relies on a parameter no operation can, and nothing is
    // judged. Inside one the routing that finds the clauses that do has not run yet where the
    // rule bodies are typed.
    if kb.typer_only_run.is_none() && kb.typer_only_reliance_routed.is_empty() {
        return Ok(());
    }
    // Both callers typed the call against this signature: one missing is the typer's fault.
    let op = lookup_operation_info_full(kb, callee).unwrap_or_else(|| {
        panic!(
            "a call of `{}` was typed, and the operation has no signature",
            kb.qualified_name_of(callee)
        )
    });
    let mut vars: Vec<VarId> = op
        .type_params
        .iter()
        .filter_map(|(_, v)| match v {
            Var::Global(vid) => Some(*vid),
            _ => None,
        })
        .collect();
    if let Some(sort) = impl_parent_sort_of_op(kb, callee) {
        vars.extend(
            sort_type_params_as_pairs(kb, sort)
                .iter()
                .filter_map(|(q, _)| type_param_global_var(kb, *q)),
        );
    }
    let mut at = Vec::new();
    for var in vars {
        let value = resolve_type_deep_value(kb, subst, &Value::Var(Var::Global(var)));
        if resolved_var(kb, &value).is_some_and(|end| end.raw() == var.raw()) {
            continue;
        }
        let names = body_params_in(kb, env.param_rigids(), &value);
        if names.is_empty() && typer_only_part(kb, &value).is_none() {
            continue;
        }
        at.push(CalledParam { var, value, names });
    }
    if at.is_empty() {
        return Ok(());
    }
    let call = TyperOnlyCall {
        caller: env.enclosing_op(),
        callee,
        at,
        span,
        source,
    };
    match kb.typer_only_run.as_mut() {
        Some(run) => {
            run.notes.push(TyperOnlyNote::Calls(call));
            Ok(())
        }
        None => match call_refusal(kb, &call) {
            Some(refusal) => Err(refusal),
            None => Ok(()),
        },
    }
}

/// The end of a typer run's typing: the operations it typed (`typed`) rely on what their bodies
/// say, carried from callee to caller to a fixed point; each citation the run recorded is held to
/// what its clauses rely on ([`typer_only_functional_citation`]), and each call to what its callee
/// does. An operation the run did not type — a sealed load's — keeps what its own load found. The
/// record of the run this one was made inside, if any, is handed back (`outer`).
pub(super) fn settle_typer_only_calls(
    kb: &mut KnowledgeBase,
    outer: Option<TyperOnlyRun>,
    typed: &[Symbol],
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    let run = std::mem::replace(&mut kb.typer_only_run, outer)
        .expect("the typer run's record stands until its calls are settled");
    for op in typed {
        kb.typer_only_op_reliance.remove(op);
    }
    // No clause relies on a parameter: no operation does, and nothing is refused.
    if kb.typer_only_reliance_routed.is_empty() {
        return;
    }
    let (mut citations, mut calls) = (Vec::new(), Vec::new());
    for note in run.notes {
        match note {
            TyperOnlyNote::Cites(citation) => citations.push(citation),
            TyperOnlyNote::Calls(call) => calls.push(call),
        }
    }
    for citation in &citations {
        let Some(writer) = citation.writer else { continue };
        let relied = relation_relied_params(kb, citation.relation);
        for (canonical, _, names) in &citation.at {
            if let Some(&(_, depth)) = relied.iter().find(|(r, _)| r.raw() == canonical.raw()) {
                for &(named, within) in names {
                    relies_on(kb, writer, named, depth.then(within));
                }
            }
        }
    }
    loop {
        let mut grew = false;
        for call in &calls {
            let Some(caller) = call.caller else { continue };
            let Some(relied) = kb.typer_only_op_reliance.get(&call.callee).cloned() else {
                continue;
            };
            for param in &call.at {
                let Some(&(_, depth)) = relied.iter().find(|(r, _)| r.raw() == param.var.raw()) else {
                    continue;
                };
                for &(named, within) in &param.names {
                    grew |= relies_on(kb, caller, named, depth.then(within));
                }
            }
        }
        if !grew {
            break;
        }
    }
    sources.resize(errors.len(), None);
    for citation in &citations {
        let at: Vec<(VarId, Value)> = citation.at.iter().map(|(v, value, _)| (*v, value.clone())).collect();
        if let Err(refusal) = typer_only_functional_citation(kb, citation.relation, citation.span, &at) {
            errors.push(refusal);
            sources.push(Some(citation.source));
        }
    }
    for call in &calls {
        if let Some(refusal) = call_refusal(kb, call) {
            errors.push(refusal);
            sources.push(Some(call.source));
        }
    }
}

/// Record that `op` relies on `param`, read at `depth`, or at the stricter of it and the depth
/// it is read at already ([`TestDepth::stricter`]); `true` where that changed the record.
fn relies_on(kb: &mut KnowledgeBase, op: Symbol, param: VarId, depth: TestDepth) -> bool {
    let relied = kb.typer_only_op_reliance.entry(op).or_default();
    match relied.iter_mut().find(|(p, _)| p.raw() == param.raw()) {
        Some((_, at)) => {
            let stricter = at.stricter(depth);
            let changed = stricter != *at;
            *at = stricter;
            changed
        }
        None => {
            relied.push((param, depth));
            true
        }
    }
}

/// The refusal of `call` where it fixes a parameter its callee relies on at a type with a part
/// checked only at load.
fn call_refusal(kb: &KnowledgeBase, call: &TyperOnlyCall) -> Option<TypeError> {
    let relied = kb.typer_only_op_reliance.get(&call.callee)?;
    let (param, (part, depth)) = call.at.iter().find_map(|p| {
        let &(_, depth) = relied.iter().find(|(r, _)| r.raw() == p.var.raw())?;
        typer_only_part_found(kb, &p.value, depth).map(|found| (p, found))
    })?;
    // A parameter of a sort by its canonical variable, named with the sort that declares it;
    // else the callee's own.
    let (owner, name) = match kb.type_param_of_canonical_var(param.var) {
        Some(sym) => (
            kb.declaring_scope_symbol(sym)
                .expect("a sort's type parameter is declared in the sort's scope"),
            kb.local_name_of(sym).to_string(),
        ),
        None => (call.callee, kb.local_name_of(param.var.name()).to_string()),
    };
    Some(TypeError::Other {
        site: TypeError::here(),
        span: call.span,
        context: TypeErrorContext::OperationTypeParams { op_name: call.callee },
        expected: format!(
            "a type for `{}`'s `{name}` that a test can check when the program runs, where `{}` \
             passes `{name}` to a clause that reads a value of some type at it alone",
            kb.local_name_of(owner),
            kb.local_name_of(call.callee),
        ),
        actual: format!(
            "`{}`, whose part `{}` is checked only at load: {}",
            type_display_name_value(kb, &param.value),
            type_display_name_value(kb, &part),
            typer_only_part_words(depth),
        ),
    })
}

/// The parameters a clause of `sym` relies on ([`KnowledgeBase::typer_only_reliance_routed`]), by
/// their canonical variables, each at the stricter of the depths its clauses read it at.
fn relation_relied_params(kb: &KnowledgeBase, sym: Symbol) -> Vec<(VarId, TestDepth)> {
    let mut out: Vec<(VarId, TestDepth)> = Vec::new();
    for crid in kb.rules_by_functor_iter(sym) {
        for &(param, depth) in kb.typer_only_reliance_routed.get(&crid).into_iter().flatten() {
            let Some(var) = type_param_global_var(kb, param) else { continue };
            match out.iter_mut().find(|(v, _)| v.raw() == var.raw()) {
                Some((_, at)) => *at = at.stricter(depth),
                None => out.push((var, depth)),
            }
        }
    }
    out
}

/// The parameters of the body being typed that `ty` names, by their variables: a rigid of the
/// body's (`rigids`, [`TypingEnv::param_rigids`]) or the variable one stands for, each with the
/// depth a test at `ty` reads it at, as [`typer_only_part_at`] reads a type
/// ([`rule_constraints::params_in_type`]).
fn body_params_in(kb: &KnowledgeBase, rigids: &[(VarId, TermId)], ty: &Value) -> Vec<(VarId, TestDepth)> {
    let mut out: Vec<(VarId, TestDepth)> = Vec::new();
    super::rule_constraints::params_in_type(kb, ty, TestDepth::Value, &mut |kb, var, depth| {
        let param = match var {
            Var::Rigid(r) => rigids
                .iter()
                .find(|(_, rigid)| matches!(kb.get_term(*rigid), Term::Var(Var::Rigid(x)) if x.raw() == r.raw()))
                .map(|(param, _)| *param),
            Var::Global(g) => rigids.iter().find(|(param, _)| param.raw() == g.raw()).map(|(p, _)| *p),
            _ => None,
        };
        if let Some(param) = param {
            match out.iter_mut().find(|(p, _)| p.raw() == param.raw()) {
                Some((_, at)) => *at = at.stricter(depth),
                None => out.push((param, depth)),
            }
        }
    });
    out
}
