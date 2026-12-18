//! Tree-walking reducer — continuation-passing.
//!
//! The activation stack is the only recursion that grows with program
//! depth: `step()` does one small transition per call (either rewriting
//! the top frame in place or pushing a child), and `deliver()` loops over
//! cascades without calling back into `step()`. Host Rust call depth stays
//! O(1) for any program depth, so runaway recursion surfaces as
//! `EvalError::DepthExceeded` rather than as a native stack overflow.

use std::rc::Rc;

use smallvec::SmallVec;

use crate::intern::{is_positional_label_at, Symbol};
use crate::kb::call_form::{classify_application, slot_components_of_params, CallForm};
use crate::kb::node_occurrence::{Expr, MatchBranch, NodeKind, NodeOccurrence, Pattern};
use crate::kb::resolve::PositionalPlan;
use crate::kb::term::{Literal, Term, TermId};
use crate::kb::KnowledgeBase;

use super::closure::Closure;
use super::error::EvalError;
use super::frame::{AwaitState, ChildFrameContext, Frame};
use super::pattern::{constructor_pattern_name, match_pattern};
use super::value::{TupleComponents, Value};
use super::Interpreter;

pub enum StepOutcome {
    /// The run's base frame completed — the stack is back at the run's floor — and the
    /// run's computation produced a value. For a top-level run the floor is the empty
    /// stack; for a run a builtin started, it is the caller's frames (WI-20260913-2858G).
    Done(Value),
    /// Advance the driver: `step()` either pushed a child, transitioned a
    /// wait-state, or rewrote the top frame's expr in place.
    Continue,
    /// A value was produced and must be delivered to the parent frame. The
    /// `run()` trampoline picks it up and calls `deliver` on the next
    /// iteration. Returning this — rather than calling `self.deliver(v)`
    /// inline — is what keeps the value-cascade (`dispatch → deliver →
    /// dispatch`) on the heap activation stack instead of the native Rust
    /// stack, so host call depth stays O(1) for any program depth.
    Deliver(Value),
}

// Interpreter profiler, enabled by the `ANTHILL_PROFILE` env var. Exact
// (not sampled — a deterministic reducer can attribute every reduction
// precisely):
//  - OP_PROF:      op Symbol -> (calls, self-reductions). A reduction is
//    attributed to the op whose body the top frame is executing.
//  - BUILTIN_PROF: builtin Symbol -> (calls, wall nanos).
// Counters are dumped (top operations + builtins) and reset by
// `invoke_op_with_requirements` after each top-level call. When the env
// var is unset the only cost is one `var_os` check per `run()` plus a
// branch-predicted `if prof` per step — no measurable overhead.
thread_local! {
    pub(crate) static OP_PROF: std::cell::RefCell<std::collections::HashMap<Symbol, (u64, u64)>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
    pub(crate) static BUILTIN_PROF: std::cell::RefCell<std::collections::HashMap<Symbol, (u64, u128)>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
}

/// A resolved operation body: its body node, its params, and the frame slots its parameters
/// typed at a spec over a parameter fill (`instance_param_slots`, empty for nearly every
/// operation). `Rc<[…]>` (not `Vec`) so a `op_body_cache` hit is refcount bumps rather than a
/// per-call heap allocation.
pub(crate) type OpBody = (Rc<NodeOccurrence>, Rc<[(Symbol, Value)]>, Rc<[(usize, Symbol)]>);

impl Interpreter {
    /// Drive the activation stack until THIS RUN's base frame completes — back to the
    /// run's floor, which is the empty stack for a top-level run and the caller's frames
    /// for a run a builtin started (WI-20260913-2858G). Single loop, no native
    /// recursion. Enforces `EvalConfig::step_cap` per iteration so
    /// TCO'd infinite tail loops surface as `StepsExhausted` rather than
    /// hanging the host.
    /// The trampoline, wrapped so that an ERROR EXIT LEAVES THE STACK AS IT FOUND IT.
    ///
    /// `run_inner` drains its own frames on the success path, but an `Err` return abandons
    /// whatever was live — and until proposal 027.4 nothing could error with a SUSPENDED
    /// frame installed, because any boundary beneath a raise absorbed it. A DECLINED raise
    /// is an ordinary outcome now, so the leftovers became reachable: `deliver` then answered
    /// `Done` only on an empty stack, so the next call on the same interpreter popped past
    /// its own base into the stale frame and died `Internal("deliver: parent frame had no
    /// awaiting state")`. Measured on one interpreter, for a call that answered `ok(42)`
    /// when it was fresh. Since WI-20260913-2858G a run ends at its FLOOR, so a leftover
    /// frame no longer faults the next call — it is SILENT, and this truncate is the only
    /// thing keeping leftovers from accumulating (`Interpreter::activation_depth` sees one).
    ///
    /// HERE AND NOT AT THE DRIVER, because there are three drivers
    /// (`invoke_op_with_requirements`, `run_with_requirements`, `eval_node_isolated`) and
    /// repairing one leaves the others to rediscover it. Every
    /// present and future entry into the trampoline is covered by construction — each goes
    /// through [`Self::run_from`] — and `floor` — which this run already computes to bound
    /// the boundary scan — is exactly the depth to return to.
    ///
    /// The sweep is not optional on this path: releasing a scoped-KB layer only RETIRES
    /// the slot, and `LayerArenaRef::sweep` is what discards it (`eval::layer_arena`).
    /// Dropping abandoned frames drops their `Value::Kb` handles, so without the sweep the
    /// host is handed a KB that is still layered with `TermStore::pinned` non-zero — and
    /// `run_inner`'s own per-iteration sweep has stopped running by then.
    pub fn run(&mut self) -> Result<Value, EvalError> {
        // Proposal 027.4 — THE FLOOR of this run: the index of the bottom frame it owns,
        // every driver having pushed exactly ONE frame before calling here. Computed ONCE:
        // the success-path `Done`, the reify-boundary scan and this error truncate all read
        // it, and two copies of the expression could disagree.
        let floor = self.stack.depth().saturating_sub(1);
        self.run_from(floor, Ok(StepOutcome::Continue))
    }

    /// [`Self::run`] over a floor its driver computed, and the answer of the step taken
    /// before the loop: `Continue` for a driver that only pushed its frame. The one driver
    /// that takes a step of its own is the host entry ([`Self::invoke_op_with_requirements`]):
    /// its run's bottom frame is the one it pushed for the call, and dispatching the call
    /// from it is that step. So what the dispatch answers — a frame to reduce, a value to
    /// deliver, or an error — is read by the loop as every step's answer is: a raise from an
    /// `Error.reify` thunk the dispatch entered meets the boundary it installed, as it does in
    /// a body, and any other error leaves the run truncated to its floor.
    ///
    /// INLINED ALWAYS, because every bridged call runs through here and the bridge's native
    /// stack per eval↔SLD crossing is a measured budget (`BRIDGE_REENTRY_CAP`): this must not
    /// be a frame of its own, in an unoptimized build either.
    #[inline(always)]
    fn run_from(
        &mut self,
        floor: usize,
        first: Result<StepOutcome, EvalError>,
    ) -> Result<Value, EvalError> {
        let result = self.run_inner(floor, first);
        if result.is_err() {
            self.stack.truncate_to(floor);
            self.sweep_layers();
        }
        result
    }

    /// The host entry, shared by [`Self::call`] and the resolver's bridge
    /// ([`Self::call_op_bridged`]): the call is handed to the dispatch an operation body's call takes (`dispatch_resolved_operation`), so every route of that
    /// dispatch — a body, a builtin, a supplier found from the value, the `eq` bridge, the
    /// `Error.reify` boundary, the unrunnable classifier — is a route of this entry too,
    /// and `requirements` is the call's channel there as a caller's is in a body.
    ///
    /// The dispatch delivers a value into, or enters its operation in place of, the frame
    /// on top of the stack: here the one frame this run owns, pushed for the call, as a
    /// body's call is made from the frame of its `apply`. That frame holds no locals and
    /// no requirements, so a route that reads the caller's frame (a spec body's sibling,
    /// its receiver-less member) reads nothing of a caller the host does not have, and a
    /// host function calling back in from a body does not hand its caller's frame on.
    ///
    /// THE BRIDGE'S EVAL↔SLD CROSSING RUNS THROUGH HERE, and its native stack per crossing
    /// is a measured budget (`BRIDGE_REENTRY_CAP`, whose canary is
    /// `wi625…::eval_undecidable_instance_fact_eq_is_loud_not_false` under `RUST_MIN_STACK`):
    /// the dispatch returns before the run starts, so it is not on the stack while the call
    /// runs, and nothing on this path may re-enter it.
    pub(super) fn invoke_op_with_requirements(
        &mut self,
        sym: Symbol,
        args: &[Value],
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<Value, EvalError> {
        let top_level = self.begin_host_entry();
        let floor = self.stack.depth();
        self.stack.push(Frame {
            op: sym,
            expr: crate::kb::node_occurrence::bottom_node(),
            locals: SmallVec::new(),
            requirements: SmallVec::new(),
            awaiting: None,
            untyped: false,
        })?;
        self.note_dispatch(sym);
        let dispatched = match self.pair_host_arguments(sym, args) {
            // Proposal 073 §2 — an operation of a sort with abstract values called on one of
            // its values runs the member the instance's dictionary names, as a body's call on
            // an instance does.
            Ok(args) => match self.host_call_on_instance(sym, &args) {
                Some((abstract_sort, member)) => {
                    self.dispatch_on_instance(sym, abstract_sort, member, args, SmallVec::new())
                }
                None => {
                    let saved = std::mem::replace(&mut self.host_entry_dispatch, true);
                    let dispatched = self.dispatch_resolved_operation(sym, args, requirements);
                    self.host_entry_dispatch = saved;
                    dispatched
                }
            },
            Err(e) => Err(e),
        };
        let result = self.run_from(floor, dispatched);
        self.end_host_entry(top_level, sym);
        // Proposal 073 §2 — the host works on its own values: a result that is an instance is
        // handed back as the carrier's value, as a host operation is handed its arguments. The
        // resolver's bridge hands it to a rule, whose value at an abstract type is the instance.
        result.map(|v| if self.bridge_mode() { v } else { self.carried_for_host(sym, v) })
    }


    /// Proposal 073 §6.1, §6.2, STAGE 4'S — is the call being dispatched one with no typed
    /// caller: the resolver's bridge's own call (`Interpreter::call` is typed), or a call in
    /// text no typer saw (a query's compound expression, a rule's lambda:
    /// [`super::frame::Frame::untyped`])? The only calls whose
    /// implementation is still found from the argument values, until CBRD2.
    fn untyped_caller(&self) -> bool {
        self.host_entry_dispatch || self.stack.top().is_some_and(|f| f.untyped)
    }

    /// The sort with abstract values `op` belongs to, where the host calls it on one of that
    /// sort's values — its argument at `Self` an instance (`Stream.splitFirst(s)` with `s` a
    /// `Stream`); `None` for any other call. Read off the operation's signature: the instance
    /// is the argument's, nothing is chosen from its value. With the sort, its member for the call,
    /// as the typer chooses it for a body's call on an instance (`typing::instance_member`,
    /// `CallClass::OnInstance`'s `member`): the host's call is not typed, so it is chosen here.
    fn host_call_on_instance(&self, op: Symbol, args: &[Value]) -> Option<(Symbol, Symbol)> {
        let sort = crate::kb::typing::impl_parent_sort_of_op(&self.kb, op)?;
        if !crate::kb::typing::is_abstract_carrier_sort(&self.kb, sort) {
            return None;
        }
        let info = crate::kb::op_info::lookup_operation_info(&self.kb, op)?;
        let index = crate::kb::typing::self_receiver_param_index(&self.kb, &info.params, sort)?;
        self.open_instance(args.get(index)?)?;
        Some((sort, crate::kb::typing::instance_member(&self.kb, sort, op)?))
    }

    /// Proposal 073 §6.1, STAGE 4'S: a host call — `Interpreter::call`, the bridge a rule body's
    /// call reaches the evaluator through — passes values and no instances. Where the operation
    /// takes one at a sort whose values are instances (`Stream.isEmpty(s: Self)`), the value's
    /// own sort answers it here: the one place left where a value chooses a dictionary, until a
    /// host call passes the instances its callee reads, or is refused (WI-20261105-CBRD2).
    fn pair_host_arguments(&mut self, op: Symbol, args: &[Value]) -> Result<Vec<Value>, EvalError> {
        let Some(info) = crate::kb::op_info::lookup_operation_info(&self.kb, op) else {
            return Ok(args.to_vec());
        };
        let params = info.params.clone();
        let mut out = args.to_vec();
        for (i, (_, ty)) in params.iter().enumerate() {
            let Some(arg) = out.get_mut(i) else { continue };
            let raw = std::mem::replace(arg, Value::Unit);
            out[i] = self.pair_at_type(op, i, ty, raw)?;
        }
        Ok(out)
    }

    /// [`Self::pair_host_arguments`] for one argument `v` at its parameter's type `ty`: the
    /// instance of the abstract sort `ty` is at, or a value of a data sort whose arguments
    /// hold one (`List[T = Sp]`), its fields at those arguments paired in turn.
    fn pair_at_type(
        &mut self,
        op: Symbol,
        index: usize,
        ty: &Value,
        v: Value,
    ) -> Result<Value, EvalError> {
        use crate::kb::term_view::{TermView, ViewHead};
        let Some(head) = crate::kb::typing::sort_functor_of_view(&self.kb, ty) else {
            return Ok(v);
        };
        let head = self.kb.canonical_sort_sym(self.kb.type_arg_owner(head).unwrap_or(head));
        if crate::kb::typing::is_abstract_carrier_sort(&self.kb, head) {
            return self.pair_by_own_sort(op, index, head, ty, v);
        }
        // An instance handed to a parameter at its carrier's own sort (`Car.dflt(c: Car)`, the
        // member a clause's read of the instance dispatched to): the carrier's value.
        if !crate::kb::typing::is_sort_param_symbol(&self.kb, head) {
            if let Some((_, inner)) = self.open_instance(&v) {
                return Ok(inner);
            }
        }
        let Some((_, args)) = crate::kb::typing::parametric_view_parts(&self.kb, ty) else {
            return Ok(v);
        };
        if !args
            .iter()
            .any(|(_, a)| crate::kb::typing::type_names_abstract_carrier(&self.kb, a))
        {
            return Ok(v);
        }
        let ViewHead::Functor {
            functor,
            pos_arity,
            named_arity,
        } = v.head(&self.kb)
        else {
            return Ok(v);
        };
        // A collection literal a rule holds as its own term (`[car(n: 1), van(n: 2)]`): its
        // elements are at the collection's element type.
        if self.collection_literal_sort(functor).is_some() {
            let Some((_, elem)) = args.iter().find(|(p, _)| self.kb.local_name_of(*p) == "T")
            else {
                return Err(EvalError::Internal(format!(
                    "a collection literal passed to `{}` at `{}`, which has no element type",
                    self.kb.qualified_name_of(op),
                    crate::kb::typing::type_display_name_value(&self.kb, ty),
                )));
            };
            let elem = elem.clone();
            let mut pos: Vec<Value> = Vec::with_capacity(pos_arity);
            for i in 0..pos_arity {
                let child = v.pos_arg(&self.kb, i).map(|c| c.to_value()).ok_or_else(|| {
                    EvalError::Internal(format!("missing element {i} of a literal"))
                })?;
                pos.push(self.pair_at_type(op, index, &elem, child)?);
            }
            return Ok(Value::Entity {
                functor,
                pos: pos.into(),
                named: Vec::new().into(),
            });
        }
        let Some(fields) = self.kb.entity_field_types(functor).map(|f| f.to_vec()) else {
            return Ok(v);
        };
        let at = |kb: &crate::kb::KnowledgeBase, fty: &Value| -> Option<Value> {
            crate::kb::typing::field_type_at(kb, head, fty, ty, &args)
        };
        let mut pos: Vec<Value> = Vec::with_capacity(pos_arity);
        for i in 0..pos_arity {
            let child = v
                .pos_arg(&self.kb, i)
                .map(|c| c.to_value())
                .ok_or_else(|| EvalError::Internal(format!("missing field {i} of a value")))?;
            let child = match fields.get(i).and_then(|(_, fty)| at(&self.kb, fty)) {
                Some(at_ty) => self.pair_at_type(op, index, &at_ty, child)?,
                None => child,
            };
            pos.push(child);
        }
        let mut named: Vec<(Symbol, Value)> = Vec::with_capacity(named_arity);
        for key in v.named_keys(&self.kb) {
            let child = v
                .named_arg(&self.kb, key)
                .map(|c| c.to_value())
                .ok_or_else(|| EvalError::Internal("missing named field of a value".into()))?;
            let fty = fields
                .iter()
                .find(|(f, _)| self.kb.local_name_of(*f) == self.kb.local_name_of(key))
                .and_then(|(_, fty)| at(&self.kb, fty));
            let child = match fty {
                Some(at_ty) => self.pair_at_type(op, index, &at_ty, child)?,
                None => child,
            };
            named.push((key, child));
        }
        Ok(Value::Entity {
            functor,
            pos: pos.into(),
            named: named.into(),
        })
    }

    /// The instance of the abstract sort `head` a host passes `v` as: the dictionary of the
    /// value's own sort's provision ([`Self::pair_host_arguments`], stage 4's step).
    /// The collection a list or set literal held as a term builds (`List`, `Set`); `None` for
    /// any other functor.
    fn collection_literal_sort(&self, functor: Symbol) -> Option<Symbol> {
        let built = if Some(functor) == self.reflect.list_literal {
            "anthill.prelude.List"
        } else if Some(functor) == self.reflect.set_literal {
            "anthill.prelude.Set"
        } else {
            return None;
        };
        self.kb.try_resolve_symbol(built)
    }

    fn pair_by_own_sort(
        &mut self,
        op: Symbol,
        index: usize,
        head: Symbol,
        ty: &Value,
        v: Value,
    ) -> Result<Value, EvalError> {
        if self.open_instance(&v).is_some() {
            return Ok(v);
        }
        let Some(carrier) = runtime_carrier_sort(&self.kb, &v) else {
            // A value a guard is asked about while it still holds the rule's unknowns waits
            // for them; any other is a value no sort answers for.
            let what = format!(
                "the argument {} of `{}` at `{}`, which names no sort",
                index + 1,
                self.kb.qualified_name_of(op),
                self.kb.qualified_name_of(head),
            );
            return Err(if self.bridge_mode() {
                self.reads_unknown(&what)
            } else {
                EvalError::Internal(format!("a host call passes {what}"))
            });
        };
        // A collection literal a rule holds as its own term is the collection it builds.
        let carrier = self.collection_literal_sort(carrier).unwrap_or(carrier);
        let carrier = self.kb.canonical_sort_sym(carrier);
        if self.bridge_mode() {
            crate::kb::resolve::note_value_pairing();
        }
        let carrier_ty = Value::term(self.kb.make_sort_ref(carrier));
        let dict_term = crate::kb::typing::dictionary_at_in_scope(
            &mut self.kb,
            head,
            carrier,
            &carrier_ty,
            ty,
            &[],
            &crate::kb::typing::DictChain::empty(),
            &[],
        )
        .map_err(|why| {
            EvalError::Internal(format!(
                "a host call of `{}` passes no instance at its parameter {}: {why}",
                self.kb.qualified_name_of(op),
                index + 1
            ))
        })?;
        let occ = crate::kb::node_occurrence::materialize_from_handle(&self.kb, dict_term);
        let dict = self.eval_requirement_chain_node(&occ)?;
        self.make_instance(dict, v)
    }

    fn run_inner(
        &mut self,
        floor: usize,
        mut stepped: Result<StepOutcome, EvalError>,
    ) -> Result<Value, EvalError> {
        let prof = self.profiling;
        let mut pending: Option<Value> = None;
        // `stepped` is the answer of the last action, read at the top of each turn;
        // `pending` carries a produced value awaiting delivery to its parent
        // frame. The trampoline alternates between reducing the top frame
        // (`step`) and delivering a value (`deliver`); both return their next
        // action as a `StepOutcome` rather than calling each other natively, so
        // the value-cascade stays on the heap stack. `step_cap` is the single
        // runaway guard: EVERY iteration — a reduction OR a delivery — is one
        // tick, so a no-reduction dispatch/deliver cascade (a self-redispatching
        // spec op) is bounded too, not just `step()`-driven loops.
        // `floor` (from `run`): a `reify` boundary below it belongs to an outer
        // `run()` (a builtin's `interp.call` pushes onto the live stack), and
        // answering that one from here would hand an outer frame's `Result` back as
        // this call's value. See `ActivationStack::reify_boundaries`.
        loop {
            match stepped {
                Ok(StepOutcome::Done(v)) => return Ok(v),
                Ok(StepOutcome::Continue) => {}
                Ok(StepOutcome::Deliver(v)) => pending = Some(v),
                // Proposal 027.4 — a raise looks for the innermost `Error.reify`
                // boundary this run owns. Found, the stack unwinds to it and
                // `err(payload)` is delivered FROM it; not found — or not a
                // `Raised` at all — the error propagates untouched.
                Err(e) => pending = Some(self.recover_at_reify_boundary(e, floor)?),
            }
            if let Some(cap) = self.config.step_cap {
                if self.step_count >= cap {
                    return Err(EvalError::StepsExhausted {
                        cap,
                        chain: self.recent_dispatch_chain(),
                    });
                }
            }
            self.step_count = self.step_count.saturating_add(1);
            // WI-SPGBP — discard any scoped-KB layer whose last holder has gone.
            self.sweep_layers();
            stepped = match pending.take() {
                Some(v) => self.deliver(v, floor),
                None => {
                    // Profiling attributes a reduction to the executing op —
                    // only `step()` iterations are reductions, deliveries aren't.
                    if prof {
                        if let Some(op) = self.stack.top().map(|f| f.op) {
                            OP_PROF.with(|p| p.borrow_mut().entry(op).or_insert((0, 0)).1 += 1);
                        }
                    }
                    self.step()
                }
            };
        }
    }

    /// Do one evaluation step. Invariants:
    /// - `self.stack.top().awaiting` is always `None` here (waiting frames
    ///   have a child above them, so they can never be the top during step).
    /// - After `step()` returns `Continue` the stack's top is either fresh
    ///   (ready for the next `step()`) or empty (`Done`).
    pub fn step(&mut self) -> Result<StepOutcome, EvalError> {
        let occ = {
            let top = self
                .stack
                .top()
                .ok_or_else(|| EvalError::Internal("step() on empty stack".into()))?;
            debug_assert!(top.awaiting.is_none(), "top frame should be fresh");
            top.expr.clone()
        };
        self.reduce_node(&occ)
    }

    fn reduce_node(&mut self, occ: &Rc<NodeOccurrence>) -> Result<StepOutcome, EvalError> {
        // Proposal 073 §2 — a node whose value is converted where it is used (paired with
        // the dictionary of the instance it is) is reduced in a frame of its own, with this
        // one waiting to convert what it delivers; a `Dictionary.instance` call (074 §2)
        // delivers its dictionary in place of the call.
        if occ.has_instance_conversion() {
            if let Some(dict) = occ.built_dictionary() {
                return Ok(StepOutcome::Deliver(self.built_dictionary_value(dict)?));
            }
            if !self.take_armed_conversion(occ) {
                return self.suspend_for_conversion(occ);
            }
        }
        let expr = match &occ.kind {
            NodeKind::Expr { expr, .. } => expr,
            NodeKind::RuleHead { .. } => {
                return Err(EvalError::Internal(
                    "unexpected RuleHead occurrence in expression position".into(),
                ));
            }
            NodeKind::Pattern { .. } => {
                // Patterns are consumed by `match_pattern` at let/lambda/
                // match dispatch — they should never reach `reduce_node`
                // as a top-level expression target (WI-318).
                return Err(EvalError::Internal(
                    "unexpected Pattern occurrence in expression position".into(),
                ));
            }
            NodeKind::Type(_) | NodeKind::EffectExpr(_) => {
                // WI-342: Type/EffectExpr occurrences are type-level data,
                // never an evaluation target.
                return Err(EvalError::Internal(
                    "unexpected Type/EffectExpr occurrence in expression position".into(),
                ));
            }
        };
        match expr {
            Expr::Const(lit) => {
                let v = self.literal_to_value(lit.clone())?;
                Ok(StepOutcome::Deliver(v))
            }
            // WI-714: a macro-spliced pre-built value evaluates to itself verbatim.
            Expr::Spliced(v) => Ok(StepOutcome::Deliver(v.clone())),
            Expr::Ref(sym) | Expr::Ident(sym) => self.reduce_var(*sym, occ),
            Expr::VarRef { name } => self.reduce_var(*name, occ),
            // Proposal 055 §2 — a nominal type expression in value position, ALREADY
            // CLASSIFIED by the loader. This arm neither re-asks the name's kinds nor
            // consults the expected sort; it only assembles the value the recorded
            // denotation names. It is what the two sort arms below (`Expr::Apply`'s and
            // `reduce_var`'s, both `is_type_value_head`) become once every producer mints
            // this form — see their sites for which producers still do not.
            //
            // THE TWO FACES ARE ASSEMBLED BY THE TWO BUILDERS THEY BACK ONTO, and that
            // is proposal 055 §7 rather than an optimization: a bare reference is
            // `Ref(S)`, and routing it through the argument pump instead would finish
            // in `make_parameterized_type(S, [])` — an `Fn` head, which does NOT unify
            // with the `Ref(Cell)` a `fact Modifiable[T = Cell]` carries (the WI-206
            // lesson). An applied one runs the pump, which evaluates each type argument
            // and finishes through that same canonical builder.
            Expr::TypeValue {
                head,
                pos_args,
                named_args,
            } => {
                if pos_args.is_empty() && named_args.is_empty() {
                    // WI-20260919-N31XX — THE READ IS NOT SERVED HERE ANY MORE. Under
                    // proposal 065 §1 a value-position read of a rigid is lowered by the
                    // typer into `TypeValue[T = B].type_value()`, a dispatch through the
                    // requirement slot, so a type parameter never reaches this arm from
                    // checked source: it is either lowered, or refused at load for having
                    // no clause to lower against.
                    //
                    // WHAT REACHED HERE BEFORE was the WI-272/708 frame type-argument
                    // channel — `find_type_arg(&f.*head)`. It is gone; see
                    // that removal for the measurement.
                    //
                    // THE REFUSAL STAYS as the backstop for a KB built without the typer
                    // (`run_typer: false`), over which no load rule has passed.
                    self.refuse_unbound_type_param(*head)?;
                    let tid = self.kb.alloc(crate::kb::term::Term::Ref(*head));
                    Ok(StepOutcome::Deliver(Value::term(tid)))
                } else {
                    self.start_sort_type(*head, pos_args, named_args)
                }
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => self.start_if(condition, then_branch, else_branch),
            Expr::Let {
                pattern,
                value,
                body,
                ..
            } => self.start_let(Rc::clone(pattern), value, body),
            Expr::Match {
                scrutinee,
                branches,
            } => self.start_match(scrutinee, branches),
            Expr::Lambda { param, body } => {
                let relabel = lambda_relabel(&self.kb, occ, param);
                self.reduce_lambda(
                    Rc::clone(param),
                    body.clone(),
                    relabel,
                    occ.instance_binders(),
                    occ.inferred_type(),
                )
            }
            Expr::Proof { body, .. } => {
                // WI-538: an in-body proof is a static (type-level)
                // construct — it discharges an obligation at type-check
                // time and has no runtime effect. Continue evaluating
                // the continuation in place (no new frame).
                let body = body.clone();
                let top = self
                    .stack
                    .top_mut()
                    .ok_or_else(|| EvalError::Internal("proof: empty stack".into()))?;
                top.expr = body;
                Ok(StepOutcome::Continue)
            }
            Expr::Apply {
                functor,
                pos_args,
                named_args,
                ..
            } => {
                // WI-707: a SORT-headed application is a parameterized TYPE VALUE,
                // not a call — `Cell[V = Int64]` in `is_modifiable(Cell[V = Int64])`.
                // The application peer of `reduce_var`'s bare-sort arm (WI-206), and
                // reached as that one is: typed source records the application as an
                // `Expr::TypeValue` in both bodies (WI-20260824-JM6ZW retired the typer's
                // expectation-gated twin of this arm), so what arrives here is an
                // occurrence made from a term, or a KB loaded without the typer. A sort
                // names no operation, so such a node could only ever have died in
                // dispatch as `UnknownOperation`. Sits ahead of the classification match.
                //
                // A name that is ONLY a type (WI-974) — the loader's test for the same
                // application ([`KnowledgeBase::is_type_value_head`]). It asked for the
                // keyword written first, so the long spelling of a constructor (`sort Mk {
                // entity Mk(v) }`) built a type here where `entity Mk(v)` constructed, and a
                // sort beside a same-named operation was a type or a call by source order.
                // That pair is read by its FACE now (WI-20261022-7EXEY): its bracket, marked
                // or not, is headed by the sort's type face and builds the type here, and
                // its plain symbol applied is the operation's call, below.
                if self.kb.is_type_value_head(*functor) {
                    return self.start_sort_type(*functor, pos_args, named_args);
                }
                // WI-714 (proposal 052): a RULE-headed application (`queens(board)`,
                // `queryTwoParams(x: 3)`) is an APPLIED rule reference — a
                // `Relation[T]` value whose supplied arguments BIND head parameters
                // (subtracted from the free columns). The applied peer of
                // `reduce_var`'s bare rule arm, and — like the sort arm above —
                // re-derived from the functor (`cites_a_relation`) with no `CallClass` mark: the
                // typer has settled the reading (a rule name applied to args), and a
                // rule names no operation, so this could only ever have died in
                // dispatch as `UnknownOperation`.
                //
                // WI-898: `EquationFunctor` is NOT in the set — it owns no clauses, so
                // `start_relation_apply` would build a relation over nothing. The typer
                // refuses such a call outright (`UnreducedEquationFunctor`), so nothing
                // reaches here; falling through to `dispatch_call`'s `UnknownOperation`
                // is the correct backstop for a KB built without the typer.
                if self.kb.cites_a_relation(*functor) {
                    return self.start_relation_apply(occ, *functor, pos_args, named_args);
                }
                // An ENTITY-CONSTRUCTOR-headed application is a CONSTRUCTION. A rule's
                // text keeps a constructor applied to arguments as the structural
                // `Apply` a clause matches (`materialize_from_handle`), and that is the
                // node a fired `@[simp]` equation splices into an operation body:
                // `rule wrap(?v) <=> mk(?v) @[simp]` leaves `mk(4)` where `wrap(4)`
                // stood. The typer checks it as the construction it is
                // (`check_apply_iter`'s `is_entity_constructor` arm) and this is that
                // arm's eval twin, re-derived from the functor as the two arms above
                // are: a constructor names no operation, so such a node could only ever
                // have died in dispatch as `UnknownOperation` — and did, the program
                // having loaded clean.
                if self.kb.is_entity_constructor(*functor) {
                    return self.start_constructor(*functor, pos_args, named_args);
                }
                // WI-218: the typer may have classified this apply for
                // spec-op rewrite. PinNow redirects the call to the
                // impl op; ConcreteApplyWithin similarly redirects (the
                // requirements channel is empty for the bare-apply
                // form). Read the classification off the NodeOccurrence's
                // RefCell — written by `kb::typing::classify` (`kb/typing/build.rs`) during
                // type-checking.
                // WI-204 phase B1: DeferToRequirement classifications
                // resolve at runtime — pull the dispatching dict from
                // the caller's frame via the synthesized `__req_<spec>`
                // name, then dispatch the impl op with the dict's
                // sub-instances threaded into the callee's frame.
                let class = match &occ.kind {
                    NodeKind::Expr { classification, .. } => classification.borrow().clone(),
                    _ => None,
                };
                // WI-20260921-28TAT — the callee's OP-SCOPED evidence, off the
                // occurrence stamp rather than out of a `CallClass` field, and read
                // ONCE here so every arm below is handed the same thing. That is the
                // whole change: what a call CARRIES is now independent of where it
                // GOES, so the plain-apply arm — which owns `Error.reify`, a body-less
                // operation the interpreter installs by symbol and that no
                // classification describes — can be handed a dictionary too.
                let op_dicts = occ.op_dicts();
                use crate::kb::typing::CallClass;
                match class.as_deref() {
                    Some(CallClass::DeferToRequirement {
                        spec_op_sym,
                        slot,
                        proj_path,
                        enclosing_sort,
                        enclosing_op,
                        ..
                    }) => self.start_apply_deferred(
                        *spec_op_sym,
                        *slot,
                        proj_path,
                        *enclosing_sort,
                        *enclosing_op,
                        &op_dicts,
                        pos_args,
                        named_args,
                    ),
                    Some(CallClass::OnInstance {
                        spec_op_sym,
                        abstract_sort,
                        member,
                    }) => self.start_apply_on_instance(
                        *spec_op_sym,
                        *abstract_sort,
                        *member,
                        &op_dicts,
                        pos_args,
                        named_args,
                    ),
                    Some(CallClass::DeferToDictionary {
                        spec_op_sym, dict, ..
                    }) => self.start_apply_through_dictionary(
                        *spec_op_sym,
                        *dict,
                        &op_dicts,
                        pos_args,
                        named_args,
                    ),
                    Some(CallClass::ConcreteApplyWithin {
                        fn_target_sym,
                        spec_op_sym,
                        frame,
                        enclosing_op,
                        ..
                    }) => self.start_apply_same_sort(
                        *fn_target_sym,
                        *spec_op_sym,
                        *frame,
                        &op_dicts,
                        *enclosing_op,
                        pos_args,
                        named_args,
                        self.equality_call_law(class.as_deref()),
                    ),
                    // WI-1037 — EXHAUSTIVE, no `_` arm. The two classes above are
                    // routed to starts that install a requirements channel; every
                    // class named below is one this arm may honour with a plain
                    // apply, and `classified_apply_target` answers for exactly one of
                    // them (`PinNow`). A SIXTH `CallClass` is a compile error here
                    // rather than a silent plain-apply of the spelled spec op with no
                    // dictionary — the failure class WI-1037 exists to remove, which
                    // a catch-all would have re-admitted at the next variant.
                    None
                    | Some(CallClass::PinNow { .. })
                    | Some(CallClass::UnresolvedSpecOp { .. })
                    | Some(CallClass::EtaOpRef { .. }) => {
                        // WI-218/WI-1026: only `PinNow` names a target here, and
                        // that is all this arm can honour — the two classes that
                        // need a requirements channel (`ConcreteApplyWithin`,
                        // `DeferToRequirement`) are matched ABOVE and routed to the
                        // starts that install one. See
                        // `NodeOccurrence::apply_dispatch`.
                        let target = occ.classified_apply_target().unwrap_or(*functor);
                        // WI-20260921-28TAT: …and the callee's own op-scoped slots, if
                        // it declares any. See [`Self::start_apply_with_op_slots`].
                        //
                        // WI-20260929-6NMGQ: and an application of a lambda hands it the
                        // dictionaries its quantified type requires, evaluated here, where
                        // the application runs (`ho_apply_within`; the `closure_dicts`
                        // stamp).
                        let closure_dicts = occ.closure_dicts();
                        if !closure_dicts.is_empty() {
                            let mut handed: SmallVec<[(Symbol, super::value::Dictionary); 2]> =
                                SmallVec::new();
                            for (slot, tid) in &closure_dicts {
                                let dict_occ = crate::kb::node_occurrence::materialize_from_handle(
                                    &self.kb, *tid,
                                );
                                handed.push((*slot, self.eval_requirement_chain_node(&dict_occ)?));
                            }
                            return self.dispatch_apply_with_requirements(
                                target, handed, pos_args, named_args,
                            );
                        }
                        let law = self.equality_call_law(class.as_deref());
                        self.start_apply_with_op_slots(target, &op_dicts, pos_args, named_args, law)
                    }
                }
            }
            Expr::ApplyWithin {
                functor,
                args,
                named_args,
                requirements,
                ..
            } => {
                // WI-857: `apply_within(fn = …)` has TWO producers with OPPOSITE
                // conventions — `record_apply_within_rewrite` writes the SPEC op,
                // `record_apply_within_concrete` writes the IMPL member — so passing
                // `functor` twice is right only for the first. It holds here because
                // this arm is REBUILD-ONLY today: `term_view` keeps such an occurrence
                // an `Expr::Apply`, so a concrete-form term never reaches it. If that
                // changes, this must read the classification's `spec_op_sym` instead;
                // a concrete-form `fn` would make the layout measure a spec-instance
                // dict against the provider's chain alone.
                // A rule-body call woven with its clause's conditions for its dictionary
                // CHAIN, run inside a form the resolver handed over whole: one slot per entry,
                // not a dispatch.
                if crate::kb::typing::is_woven_slots_call(&self.kb, occ) {
                    return self.start_apply_with_woven_slots(*functor, args, named_args, requirements);
                }
                // WI-822 LEG 1: no op-scoped slots — the IR `apply_within` form carries
                // only the instance channel, and this arm is rebuild-only (see above).
                self.start_apply_within(*functor, *functor, args, named_args, requirements, &[], false)
            }
            Expr::Constructor {
                name,
                pos_args,
                named_args,
                ..
            } => self.start_constructor(*name, pos_args, named_args),
            Expr::RequirementAtSort { chain, slot } => {
                self.reduce_requirement_at_sort_node(chain, *slot)
            }
            Expr::Dictionary {
                impl_sort,
                subs,
                labels,
                at,
                ops,
            } => self.reduce_dictionary_node(*impl_sort, subs, labels.as_deref(), *at, ops),
            // `ListLit` / `SetLit` / `TupleLit` are the literal nodes of a rule's own
            // term. In an operation body, and in a lambda a rule body writes, the typer
            // has read one as the constructor written there
            // (`typing::literal_as_constructor`), which the `Constructor` arm above
            // constructs. One that reaches here was SPLICED in when a rule-body call was
            // evaluated — the binding of a rule variable the lambda captured (`h((1, 2),
            // ?r)` over `rule h(?e, ?r) :- callIt(lambda () -> okIt(?e), ?r)`) — and a
            // binding is already a value (068 §1.2): it is delivered as the term the rule
            // holds, so an identity callback hands back exactly what it was given. Built
            // again here it would be another value: a tuple with no functor, a set with its
            // duplicates dropped, a by-name `ListLiteral` turned into a `cons` spine — none
            // of which unifies with the rule's own literal.
            Expr::ListLit(_) | Expr::SetLit(_) | Expr::TupleLit { .. } => {
                Ok(StepOutcome::Deliver(Value::Node(Rc::clone(occ))))
            }
            // `DotApply` is a pre-dispatch form: the `@[simp]` dot rules must
            // have rewritten it to `Apply`/field-access before eval (WI-278).
            // Reaching here means it survived unresolved.
            Expr::HoApply { .. }
            | Expr::HoApplyWithin { .. }
            | Expr::ConstructorWithin { .. }
            | Expr::LambdaWithin { .. }
            | Expr::Instantiation { .. }
            | Expr::DotApply { .. } => Err(EvalError::Internal(format!(
                "unhandled Expr variant in eval: {:?}",
                std::mem::discriminant(expr),
            ))),
            // A `Global` var carries a name (WI-279: a value-receiver `?x` in a
            // dot form reaches eval as `Expr::Var(Global)` — the only op-body
            // var that isn't already a `Ref`/`VarRef`). Resolve it by name like
            // the other reference forms. `DeBruijn` (unopened param — frame setup
            // substitutes those away) and `Rigid` (a skolemized type-param,
            // type-level only) are never runnable values: a loud error.
            Expr::Var(crate::kb::term::Var::Global(vid)) => self.reduce_var(vid.name(), occ),
            Expr::Var(_) => Err(EvalError::Internal(
                "unexpected unopened / type-level variable in expression body".into(),
            )),
            Expr::Bottom => Err(EvalError::Internal(
                "unexpected Expr::Bottom in expression body".into(),
            )),
        }
    }

    /// Is the frame under the top one waiting to convert `occ`, pushed for it and not yet
    /// reduced? Disarms it: a later reduction of the same node in the frame above is another
    /// value (a tail call back into the operation holding it), and converts again.
    fn take_armed_conversion(&mut self, occ: &Rc<NodeOccurrence>) -> bool {
        let Some(below) = self.stack.below_top_mut() else {
            return false;
        };
        match &mut below.awaiting {
            Some(AwaitState::Convert {
                node: Some(node),
                armed,
                ..
            }) if *armed && Rc::ptr_eq(node, occ) => {
                *armed = false;
                true
            }
            _ => false,
        }
    }

    /// Suspend the top frame to convert the value `occ` delivers, and reduce `occ` above it.
    fn suspend_for_conversion(&mut self, occ: &Rc<NodeOccurrence>) -> Result<StepOutcome, EvalError> {
        let conversion = occ.instance_conversion().ok_or_else(|| {
            EvalError::Internal("a node to convert carries no conversion".into())
        })?;
        let top = self
            .stack
            .top_mut()
            .ok_or_else(|| EvalError::Internal("conversion on an empty stack".into()))?;
        top.awaiting = Some(AwaitState::Convert {
            conversion,
            node: Some(Rc::clone(occ)),
            armed: true,
            receiver: None,
        });
        let ctx = self.stack.top().unwrap().child_context();
        self.stack.push(child_frame(ctx, Rc::clone(occ)))?;
        Ok(StepOutcome::Continue)
    }

    /// WI-20260918-R541X (D) — the bare-head arms' guard: a head that is a TYPE
    /// PARAMETER and missed the frame channel is refused, not delivered as `Ref(head)`.
    ///
    /// Both arms that build a type value from a bare head (`Expr::TypeValue`'s and
    /// `reduce_var`'s WI-206 arm) ask the frame first and then took the head at face
    /// value — right for a genuine sort, and a silent wrong answer for a parameter, which
    /// denotes the CALLER's type and has none of its own. MEASURED before this guard: a
    /// spec default `valueOf() -> Type = T` entered through a requirement slot answered
    /// `T`, a sort-param read inside a generic caller answered `T`. The test is
    /// [`crate::kb::typing::is_sort_param_symbol`] — the scope's type-parameter name
    /// set, which holds an operation's `[P]` and a sort's `sort T = ?` alike, and is the
    /// half of [`crate::kb::typing::genuine_concrete_sort`] that `payload_sort_of`
    /// already relies on for the same question.
    ///
    /// WI-20260919-N31XX (proposal 065) — IT IS A BACKSTOP NOW, AND ONLY HALF OF IT IS
    /// STILL REACHED FROM CHECKED SOURCE. The load rule refuses a value-position read of
    /// a rigid unless `requires TypeValue[T = B]` stands in scope, and it refuses a
    /// caller that FORWARDS a rigid into an operation that inspects it — so a program
    /// that reaches here through the CHANNEL, with a parameter the call site simply
    /// failed to pin, is one the loader would already have rejected. That row
    /// (`wi_r541x_body_read_of_type_param_test`'s unbracketed `SHold.f()`) is now a LOAD
    /// refusal and is asserted as one.
    ///
    /// THE PROVIDER CASE NO LONGER REACHES IT EITHER, since 065 §1's lowering. A
    /// PROVIDER's or WITNESS's own parameter on a member entered through a requirement
    /// SLOT (`Box provides TypeTermB[T = Box[V = V]]`, whose member reads `V`) was the
    /// one shape no clause could repair, because the dictionary carries no type
    /// BINDINGS. It answers now — the read is a dispatch through `Box requires
    /// TypeValue[T = V]`, and the evidence that selected the provision IS the type — so
    /// R541X's two (C) rows assert `Box(V: Boom)` and `Crate(W: Boom)` rather than this
    /// fault. That is WI-20260919-891QP.
    ///
    /// SO WHAT KEEPS IT: a KB built WITHOUT the typer (`run_typer: false`), over which no
    /// load rule has passed at all. A backstop that fires on nothing from checked source
    /// is what an invariant looks like once it holds, and anything that makes it fire
    /// again from checked source is a new hole rather than a regression of this one.
    fn refuse_unbound_type_param(&self, head: Symbol) -> Result<(), EvalError> {
        if !crate::kb::typing::is_sort_param_symbol(&self.kb, head) {
            return Ok(());
        }
        let running = self.stack.top().map_or_else(
            || "<no frame>".to_string(),
            |f| self.kb.qualified_name_of(f.op).to_string(),
        );
        Err(EvalError::UnboundTypeParam {
            param: self.kb.qualified_name_of(head).to_string(),
            running,
        })
    }

    /// (D)'s other half: a channel HIT whose value is itself a bare reference to a type
    /// parameter is the same unbound parameter one hop later. The typer writes an
    /// enclosing parameter as `Ref(<its symbol>)` for `collect_closed_type_args` to
    /// ground against the calling frame; when that frame had no binding either, the
    /// `Ref` survives, and delivering it answered the parameter's name as a type.
    fn refuse_ungrounded_channel_value(
        &self,
        bound: crate::kb::term::TermId,
    ) -> Result<(), EvalError> {
        match self.kb.get_term(bound) {
            crate::kb::term::Term::Ref(s) => self.refuse_unbound_type_param(*s),
            _ => Ok(()),
        }
    }

    fn reduce_var(
        &mut self,
        sym: Symbol,
        occ: &Rc<NodeOccurrence>,
    ) -> Result<StepOutcome, EvalError> {
        let target_name = self.kb.local_name_of(sym).to_string();
        // Local binding first, then a frame requirement (a body reading
        // a `__req_*` param by name — WI-237 names model), then a
        // frame type-arg (a body reading a declared `T` from
        // `operation foo[T](...)` per WI-272), then dispatch.
        //
        // A reference to a DECLARATION reads no local ([`names_a_declaration`]).
        let local_name = (!names_a_declaration(&self.kb, sym)).then_some(target_name.as_str());
        let bound = {
            let top = self
                .stack
                .top()
                .ok_or_else(|| EvalError::Internal("reduce_var on empty stack".into()))?;
            local_name
                .and_then(|name| find_local(&self.kb, &top.locals, name))
                .cloned()
                .or_else(|| {
                    // WI-1045: no conversion — the dictionary IS this value.
                    find_requirement(&top.requirements, sym).map(|d| d.as_value().clone())
                })
        };
        if let Some(Value::Term { id, .. }) = &bound {
            self.refuse_ungrounded_channel_value(*id)?;
        }
        if let Some(v) = bound {
            return Ok(StepOutcome::Deliver(v));
        }
        // Proposal 039 / WI-084: a bare reference to a term-level constant
        // materializes its memoized value, folding the (pure, carrier-independent)
        // body on FIRST demand and caching it. A const is nullary by construction,
        // so there is no dispatch — just force + deliver. Sits before the
        // entity/constructor/operation arms; a `Const` symbol is none of those, so
        // ordering is moot, but resolving the value here keeps the const path self
        // contained.
        if self.kb.has_kind(sym, crate::intern::SymbolKind::Const) {
            let v = self.force_const(sym)?;
            return Ok(StepOutcome::Deliver(v));
        }
        // WI-206: likewise a bare reference to a SORT (e.g. `Cell` in
        // `is_modifiable(Cell)`) is the sort as a type value. NOT reached from typed
        // source: both bodies' walks record a sort written in a value position as an
        // `Expr::TypeValue` (proposal 055 §1), and the typer refuses a plain reference to
        // one (`TypeError::UnclassifiedTypeValue`, WI-20260824-JM6ZW). What reaches here
        // is an occurrence made from a TERM — `materialize_from_handle` does not carry the
        // classification (`Expr::TypeValue`'s doc) — and a KB loaded without the typer,
        // for which the symbol is the only record there is.
        // NOT a constructor (WI-20260902-JB6RS): an eponymous entity is a `Sort` too, and
        // its bare name is its instance, the arm below — as the typer reads it. The test is
        // the typer's own ([`KnowledgeBase::is_type_value_head`]); it asked for the keyword
        // written first, which missed a sort whose secondary entry was written above it
        // (WI-974).
        if self.kb.is_type_value_head(sym) {
            self.refuse_unbound_type_param(sym)?;
            let tid = self.kb.make_sort_ref(sym);
            return Ok(StepOutcome::Deliver(Value::term(tid)));
        }
        // WI-365: a bare reference to a NULLARY constructor — an enum variant
        // with no fields, e.g. `none` in `Option`'s `case nil() -> none` (and
        // `nil` itself) — is the *constructed value*, not an operation call.
        // Such a name reaches here as an `Expr::Ref` or, when it came through
        // the loader's `var_ref` form, an `Expr::VarRef` — both routed through
        // `reduce_var`, so this is the single reference→value resolution point
        // (the loader keeps the bare name as a reference; whether it denotes a
        // value or a call is settled here, exactly as the free-standing-entity
        // case above is). `is_free_standing_entity` covers only a top-level
        // `entity`; an enum variant like `Option.none` is a *constructor*
        // symbol, so without this it fell through to `dispatch_call` and failed
        // as `UnknownOperation { name: "none" }`. Latent until now: consuming a
        // `List` as a `Stream` is the first eval to reach `List.splitFirst`'s
        // empty case, which returns a bare `none`. The constructor registry is
        // fully populated by eval time (unlike mid-load), so the kind test is
        // reliable here. Constructors WITH fields are never referenced bare in
        // value position (the typer requires the application form), so gate on
        // nullary.
        //
        // A free-standing entity's bare name is its instance too (kernel-language.md §4.4,
        // WI-20260902-JB6RS) — `is_entity_constructor`, which counts it; its TYPE is
        // `WorkItem[]`, a type value the walks record where it is written.
        //
        // NULLARY means every field may be left out — none, or each an `Option`, read as
        // `none` — which is the typer's rule for a construction (`IncompleteConstruction`):
        // a bare name it accepts is one this builds.
        if self.kb.is_entity_constructor(sym)
            && self.kb.entity_field_types(sym).map_or(true, |fields| {
                fields
                    .iter()
                    .all(|(_, ty)| crate::kb::typing::is_option_type(&self.kb, ty))
            })
        {
            return self.start_constructor(sym, &[], &[]);
        }
        // WI-275: a bare reference to an operation of arity ≥ 1 in value position
        // is that operation as a first-class function value (eta), not a call —
        // the runtime counterpart of the typer's `operation_as_function_value`.
        // The `Function`-typed parameter it flows into applies it later via the
        // closure-dispatch path.
        //
        // WI-700: a NULLARY op is AMBIGUOUS — a bare `poke` can mean "call it now"
        // (→ its return value) or "eta" (→ a `() -> ret` thunk), and arity cannot
        // decide. The typer resolves it: it eta-lifts only in a function-typed slot
        // and MARKS that occurrence `CallClass::EtaOpRef`. So mint the `OpRef` when
        // the op has arity ≥ 1 (unambiguously a function value) OR the occurrence
        // carries the eta marker (the nullary case); otherwise fall through to the
        // zero-arg call. `spread_eta_args`/`enter_operation` handle the arity-0
        // apply (`f()`) with no indexing.
        if let Some((_, params, _)) = self.cached_operation_body(sym) {
            if !params.is_empty() || Self::occ_is_eta_marked(occ) {
                return Ok(StepOutcome::Deliver(self.eta_op_ref(sym, occ)?));
            }
        }
        // WI-714 (proposal 052): a bare reference to a RULE — its head functor
        // (`SymbolKind::Goal`, an unlabeled rule) or a rule label
        // (`SymbolKind::Rule`) — is a first-class `Relation` VALUE, not a call. This
        // is the eval twin of the typer's `check_bare_ref` `Relation[T]` arm
        // (parallel kind detection, like the free-standing-entity / sort arms
        // above). A rule head functor is neither an entity, sort, constructor, nor
        // operation, so it reaches here; without this it fell to `dispatch_call` →
        // `UnknownOperation`.
        //
        // WI-898: `EquationFunctor` is NOT in the set — same reason as the applied
        // twin, and same backstop (the typer refuses it; `UnknownOperation` catches a
        // typer-less KB).
        if self.kb.cites_a_relation(sym) {
            let requirements = self.citation_requirements(occ)?;
            return Ok(StepOutcome::Deliver(self.build_relation_value(
                sym,
                &[],
                &[],
                &requirements,
            )?));
        }
        self.dispatch_call(sym, Vec::new())
    }

    /// WI-714 (proposal 052) — build the `Relation` VALUE a rule reference denotes.
    /// Resolves `ref_sym` (a rule label or head functor) to the rule's clauses and
    /// opens the (shared) head into a `pattern_query(head(…))` goal atom, packaged as
    /// `Value::Relation { query, columns }`. Consuming it runs the query
    /// (`Relation.splitFirst`) and materializes each answer onto `columns`.
    ///
    /// A head VARIABLE slot NOT bound by a supplied argument opens to a FRESH global —
    /// a free COLUMN, named by the head parameter. The APPLIED citation position
    /// (`supplied_pos` / `supplied_named` non-empty) BINDS some COLUMNS instead: the
    /// supplied value is spliced verbatim into every slot of that column (a filter, not
    /// a column). Binding is over the relation's dedup'd COLUMN names — the SAME
    /// [`rule_head_var_slots`] enumeration + [`resolve_relation_arg_columns`] plan the
    /// typer used — so a nonlinear head column binds as ONE parameter (all its slots
    /// spliced) and the runtime columns match the typed schema exactly.
    ///
    /// All clauses of a multi-clause relation share one head interface, so the
    /// first clause's head fixes the columns; the column TYPE lub across clauses is
    /// a typing concern (C3), not a runtime one.
    fn build_relation_value(
        &mut self,
        ref_sym: Symbol,
        supplied_pos: &[Value],
        supplied_named: &[(Symbol, Value)],
        // WI-20260911-5G28A S2 — the relation's implicit arguments as
        // [`Self::citation_requirements`] evaluated them, `UNROUTED_READ` where a read has
        // none. Empty for every relation whose clauses read no requirement, and for a
        // citation the typer did not route.
        requirements: &[Value],
    ) -> Result<Value, EvalError> {
        use crate::kb::term::{Var, VarId};
        use crate::kb::typing::{resolve_relation_arg_columns, rule_head_var_slots, SlotKey};
        let qn = self.kb.qualified_name_of(ref_sym).to_string();
        let rids = self.kb.rule_ids_by_qn(&qn);
        let rid = *rids.first().ok_or_else(|| {
            EvalError::Internal(format!("WI-714: no rule clause for reference `{qn}`"))
        })?;
        let head_tid = match self.kb.rule_head_value(rid) {
            Value::Term { id, .. } => *id,
            other => {
                return Err(EvalError::Internal(format!(
                    "WI-714: rule `{qn}` has a non-term head carrier ({})",
                    other.type_name()
                )))
            }
        };
        let (functor, pos_args, named_args) = match self.kb.get_term(head_tid) {
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => (*functor, pos_args.clone(), named_args.clone()),
            // A nullary head (`Ref(f)`) — a 0-column membership relation.
            Term::Ref(f) | Term::Ident(f) => (*f, SmallVec::new(), SmallVec::new()),
            other => {
                return Err(EvalError::Internal(format!(
                    "WI-714: rule `{qn}` head is not an atom: {other:?}"
                )))
            }
        };

        // The head's free-variable slots (the SAME enumeration the typer's schema
        // used) and the ordered dedup'd column names binding operates on.
        let var_slots = rule_head_var_slots(&self.kb, rid);
        let mut seen: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
        let column_names: Vec<Symbol> = var_slots
            .iter()
            .map(|(_, n, _)| *n)
            .filter(|n| seen.insert(*n))
            .collect();
        let named_keys: Vec<Symbol> = supplied_named.iter().map(|(k, _)| *k).collect();
        let bound = resolve_relation_arg_columns(&column_names, supplied_pos.len(), &named_keys)
            .map_err(|e| EvalError::Internal(format!("WI-714: {}", e.message(&self.kb))))?;
        // `bound[i]` is the column NAME the i-th supplied argument (positionals first,
        // then named) binds — resolve a column name to its supplied value.
        let bound_value = |name: Symbol| -> Option<Value> {
            bound.iter().position(|n| *n == name).map(|i| {
                if i < supplied_pos.len() {
                    supplied_pos[i].clone()
                } else {
                    supplied_named[i - supplied_pos.len()].1.clone()
                }
            })
        };
        // A head slot's column name if it is a free variable (looked up in the shared
        // enumeration), so var-ness and naming match the typer exactly.
        let slot_name = |slot: SlotKey| -> Option<Symbol> {
            var_slots
                .iter()
                .find(|(s, _, _)| *s == slot)
                .map(|(_, n, _)| *n)
        };

        let mut pos: Vec<Value> = Vec::with_capacity(pos_args.len());
        let mut named: Vec<(Symbol, Value)> = Vec::with_capacity(named_args.len());
        let mut columns: Vec<(Symbol, VarId)> = Vec::new();
        // Fill one head slot: a bound column splices its supplied value (a filter); a
        // free column opens a fresh global (a materialized column); a ground slot opens
        // a fresh ANONYMOUS global, no column; a compound slot mentioning a variable is
        // rejected loudly (its raw DeBruijn would unify reflexively-only → silent 0
        // solutions — the typer rejects this at LOAD, this guards a programmatically-built
        // reference).
        //
        // A ground slot is the FIRST clause's constant, and each clause pins it to its
        // own: riding verbatim, it filtered every clause by the first one's, so over
        // `rule mixed(1, ?y) :- ?y <=> 10` and `rule mixed(2, ?y) :- ?y <=> 20` the
        // citation read one row, and over `fact holds(1)`, `fact holds(2)` one proof.
        // Each clause's head still pins the anonymous variable to its own constant.
        let fill = |me: &mut Self,
                    slot: SlotKey,
                    arg: TermId,
                    columns: &mut Vec<(Symbol, VarId)>|
         -> Result<Value, EvalError> {
            match slot_name(slot) {
                Some(name) => match bound_value(name) {
                    Some(v) => Ok(v),
                    None => {
                        let fresh = me.kb.fresh_var(name);
                        columns.push((name, fresh));
                        Ok(Value::term(me.kb.alloc(Term::Var(Var::Global(fresh)))))
                    }
                },
                None => {
                    if me.kb.term_mentions_debruijn(arg) {
                        return Err(EvalError::Internal(
                            "WI-714: a relation reference with a compound head argument \
                             (e.g. `some(?x)`) is not yet supported"
                                .into(),
                        ));
                    }
                    let anon = me.kb.intern("_");
                    let fresh = me.kb.fresh_var(anon);
                    Ok(Value::term(me.kb.alloc(Term::Var(Var::Global(fresh)))))
                }
            }
        };
        for (i, arg) in pos_args.into_iter().enumerate() {
            let v = fill(self, SlotKey::Pos(i), arg, &mut columns)?;
            pos.push(v);
        }
        for (key, arg) in named_args {
            let v = fill(self, SlotKey::Named(key), arg, &mut columns)?;
            named.push((key, v));
        }
        // Dedup columns by NAME (a nonlinear head variable `twin(?n, ?n)` fills two
        // slots but is ONE logical column) so the materialized row matches the typer
        // schema's collapsed column set. The goal atom keeps both slots (distinct
        // fresh vars unified by the rule head), so the resolver still enforces the
        // equality; only the projection targets dedup.
        {
            let mut seen: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
            columns.retain(|(name, _)| seen.insert(*name));
        }

        let goal_atom = Value::Entity {
            functor,
            pos: pos.into(),
            named: named.into(),
        };
        // WI-20260911-5G28A S2 — THE IMPLICIT ARGUMENTS RIDE THE GOAL, CAPTURED HERE. A
        // relation outlives the frame that built it — it is returned, composed, consumed
        // after that frame pops — so the dictionaries its clauses are owed are captured in
        // the value now rather than read from a frame at run time (op-to-rule-requirement-
        // channel.md §5.1). They travel as the goal's own marker, so a relation composed
        // from several citations needs no rule: each leaf's goal carries its own. The
        // resolver unwraps it and binds the reads when it opens a clause
        // ([`crate::kb::resolve::WITHIN_REQUIREMENTS`]).
        //
        // 077 S3b step 3 — a TRUSTED slot (`citation_requirements`) runs the callee's guard and
        // fill of its column as no goal, and the fill is what generates an unbound part. A value
        // an operation is handed through the bridge may hold its caller's unknowns (068 §2), and
        // nothing after the citation fills them. So where an argument holds anything unbound,
        // every slot of the citation is handed on plain, and the callee checks and fills.
        let all_ground = supplied_pos
            .iter()
            .chain(supplied_named.iter().map(|(_, v)| v))
            .all(|v| self.kb.value_is_ground_no_subst(v));
        let requirements: Vec<Value> = if all_ground {
            requirements.to_vec()
        } else {
            requirements
                .iter()
                .map(|r| crate::kb::resolve::without_trust(&self.kb, r.clone()))
                .collect()
        };
        let goal_atom = if requirements
            .iter()
            .any(|r| !crate::kb::resolve::is_unrouted_read(&self.kb, r))
        {
            crate::kb::resolve::within_requirements_goal(&mut self.kb, goal_atom, ref_sym, requirements)
        } else {
            goal_atom
        };
        // 077 S3.5c (question 4 (a)) — THE CITATION'S TYPING TRAVELS WITH IT. The citation
        // was typed where its body was: the requirements it passes are captured above, at
        // this call's values. Its goal is handed on so, and run as it is; it is not typed
        // again from the value (`tag3(e)` at `e = []` would leave its `T` open there).
        let typed = crate::kb::TypedQuery::from_typing(vec![goal_atom.clone()]);
        // Wrap as `pattern_query(term: <goal atom>)` — the arbitrary-goal-atom
        // LogicalQuery constructor `execute_logical_query` lowers to one goal.
        let query = self.build_logical_query_value("pattern_query", vec![("term", goal_atom)])?;
        Ok(Value::Relation {
            query: Rc::new(query),
            columns: columns.into(),
            typed: Some(typed),
        })
    }

    /// WI-20260911-5G28A S2 — a citation's IMPLICIT ARGUMENTS, evaluated in the CITING
    /// frame: one per requirement read of the cited relation (the typer's routes, stamped on
    /// the citation by `citation_requirement_routes`), each the dictionary its route names,
    /// or [`crate::kb::resolve::UNROUTED_READ`] where the typer routed nothing and the read
    /// derives its own.
    ///
    /// NOW, AND IN THIS FRAME, because a route names the caller's own slots
    /// (`var_ref(__req_…)`), and the argument pump that follows pushes child frames. A route
    /// this frame cannot answer is `UNROUTED_READ` in place, as an operation's op-scoped slot
    /// stays unfilled ([`Self::eta_op_scoped_reqs`]): position is which read it is owed to.
    fn citation_requirements(&mut self, occ: &Rc<NodeOccurrence>) -> Result<Vec<Value>, EvalError> {
        let routes = occ.op_dicts();
        let mut out: Vec<Value> = Vec::with_capacity(routes.len());
        for route in routes.iter() {
            let dict = match route {
                // 077 S3b step 3 — a typed column the citation's argument binds: the dictionary
                // of the route inside, handed on as TRUSTED. Where this frame cannot build it,
                // the read derives its own and the column is checked.
                Some(tid) => match crate::kb::typing::trusted_route_inner(&self.kb, *tid) {
                    Some(inner) => {
                        let node = crate::kb::node_occurrence::materialize_from_handle(&self.kb, inner);
                        self.try_eval_requirement_chain_node(&node)?
                            .map(|d| crate::kb::resolve::trusted_slot_value(&mut self.kb, d.into_value()))
                    }
                    // 077 S3.5b — a type with no domain, passed as it is.
                    None => match crate::kb::typing::passed_type_of_route(&self.kb, *tid) {
                        Some(ty) => Some(Value::term(ty)),
                        None => {
                            let node = crate::kb::node_occurrence::materialize_from_handle(&self.kb, *tid);
                            self.try_eval_requirement_chain_node(&node)?.map(|d| d.into_value())
                        }
                    },
                },
                None => None,
            };
            out.push(match dict {
                Some(d) => d,
                None => crate::kb::resolve::unrouted_read(&mut self.kb),
            });
        }
        Ok(out)
    }

    /// Build a `LogicalQuery` constructor VALUE (WI-714 / proposal 052). This is the
    /// single query-builder shared by BOTH `build_relation_value` (the `pattern_query`
    /// leaf, above) and the relational-algebra ops (`negation` / `disjunction` /
    /// `conjunction` / `guarded` / … each wrapping operand queries — `Relation.negate`
    /// etc. in `builtins.rs`), so the two cannot drift. `ctor` is the short
    /// constructor name (resolved to `anthill.reflect.LogicalQuery.<ctor>`); `fields`
    /// its named args. Every algebra op COMBINES QUERIES this way — the result stays a
    /// `LogicalQuery`, so a `Relation` stays composable and never collapses to a
    /// materialized stream. Fields are stored in canonical (field-name) order per the
    /// repo convention; the resolver reads them by name (`lower_query_with`) so order
    /// never affects resolution, and reification (`alloc_from_value`) re-canonicalizes.
    pub(crate) fn build_logical_query_value(
        &mut self,
        ctor: &str,
        fields: Vec<(&str, Value)>,
    ) -> Result<Value, EvalError> {
        let functor = self
            .kb
            .try_resolve_symbol(&format!("anthill.reflect.LogicalQuery.{}", ctor))
            .ok_or_else(|| {
                EvalError::Internal(format!("WI-714: LogicalQuery.{} unresolved", ctor))
            })?;
        let mut fields = fields;
        fields.sort_by(|a, b| a.0.cmp(b.0));
        let mut named = Vec::with_capacity(fields.len());
        for (key, value) in fields {
            let key = self.kb.intern(key);
            named.push((key, value));
        }
        Ok(Value::Entity {
            functor,
            pos: Vec::new().into(),
            named: named.into(),
        })
    }

    /// WI-714 (proposal 052) — begin an APPLIED rule reference `ref_sym(args…)`
    /// (`queens(board)`, `queryTwoParams(x: 3)`). Mirrors
    /// [`Interpreter::start_sort_type`]'s one-argument-at-a-time evaluation pump (see
    /// [`AwaitState::RelationArgs`]); when the last argument arrives,
    /// [`Interpreter::build_relation_value`] assembles the `Value::Relation` with the
    /// supplied values bound into the query's goal atom. An argument-less `queens()`
    /// is exactly the bare reference (no bound slots).
    fn start_relation_apply(
        &mut self,
        occ: &Rc<NodeOccurrence>,
        ref_sym: Symbol,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> Result<StepOutcome, EvalError> {
        // S2: read NOW, while the citing frame is the top one — see
        // [`Self::citation_requirements`]. The argument pump below pushes child frames.
        let requirements = self.citation_requirements(occ)?;
        let mut remaining: Vec<(Option<Symbol>, Rc<NodeOccurrence>)> =
            Vec::with_capacity(pos_args.len() + named_args.len());
        for a in pos_args.iter() {
            remaining.push((None, a.clone()));
        }
        for (n, a) in named_args.iter() {
            remaining.push((Some(*n), a.clone()));
        }

        if remaining.is_empty() {
            return Ok(StepOutcome::Deliver(self.build_relation_value(
                ref_sym,
                &[],
                &[],
                &requirements,
            )?));
        }

        let (first_name, first_expr) = remaining.remove(0);
        let placeholder = first_expr.clone();
        let top = self
            .stack
            .top_mut()
            .ok_or_else(|| EvalError::Internal("start_relation_apply with no parent".into()))?;
        top.awaiting = Some(AwaitState::RelationArgs {
            ref_sym,
            buffered_pos: Vec::new(),
            buffered_named: Vec::new(),
            remaining: std::iter::once((first_name, placeholder))
                .chain(remaining.into_iter())
                .collect(),
            requirements,
        });
        let ctx = self.stack.top().unwrap().child_context();
        self.stack.push(child_frame(ctx, first_expr))?;
        Ok(StepOutcome::Continue)
    }

    /// Proposal 039 / WI-084 — produce a term-level constant's value, memoized.
    /// First demand folds the anthill body (or fetches the host value via a
    /// registered reflect builtin) and caches it; every later demand returns the
    /// cache. The `Forcing` sentinel makes a dependency cycle (`const A = B + 1;
    /// const B = A + 1`) a loud `ConstCycle` error rather than an infinite fold.
    pub(crate) fn force_const(&mut self, sym: Symbol) -> Result<Value, EvalError> {
        match self.const_cache.get(&sym) {
            Some(super::ConstCacheEntry::Cached(v)) => return Ok(v.clone()),
            Some(super::ConstCacheEntry::Forcing) => {
                return Err(EvalError::ConstCycle {
                    name: self.kb.qualified_name_of(sym).to_string(),
                });
            }
            None => {}
        }
        // Host-supplied value source: a registered nullary reflect builtin. Takes
        // precedence — a host const is constant by construction, so caching its
        // first fetch is trivially safe.
        if let Some(builtin) = self.builtins.get(&sym).cloned() {
            self.const_cache
                .insert(sym, super::ConstCacheEntry::Forcing);
            // On an error, drop the Forcing entry, as the body path below does: a value
            // source that raises (an unrunnable binding raises at every force) is reported
            // again by the next demand, not read as an in-progress cycle.
            let v = match self.call_host(sym, &builtin, &[], SmallVec::new()) {
                Ok(v) => v,
                Err(e) => {
                    self.const_cache.remove(&sym);
                    return Err(e);
                }
            };
            self.const_cache
                .insert(sym, super::ConstCacheEntry::Cached(v.clone()));
            return Ok(v);
        }
        // Anthill-bodied: fold the stored body lazily, under the shared step_cap.
        // Bodyless with no registered builtin → the value is unavailable in this
        // build (it still type-checked: the declared type is known).
        //
        // WI-20261117-8J8NG: a value a typer run has not typed is typed first, as a body is
        // ([`Self::runnable_operation_body`]), or not read.
        if crate::kb::typing::body_readiness(&mut self.kb, sym)
            == crate::kb::typing::BodyReadiness::NotTyped
        {
            return Err(EvalError::BodyNotTyped {
                name: self.kb.qualified_name_of(sym).to_string(),
            });
        }
        let body = match self.kb.const_body_node(sym) {
            Some(node) => Rc::clone(node),
            None => {
                return Err(EvalError::ConstValueUnavailable {
                    name: self.kb.qualified_name_of(sym).to_string(),
                });
            }
        };
        self.const_cache
            .insert(sym, super::ConstCacheEntry::Forcing);
        // On a fold error, drop the Forcing entry so the const isn't poisoned —
        // a later demand re-attempts (and re-reports) rather than masquerading as
        // an in-progress cycle.
        match self.eval_node_isolated(sym, &body, false) {
            Ok(v) => {
                self.const_cache
                    .insert(sym, super::ConstCacheEntry::Cached(v.clone()));
                Ok(v)
            }
            Err(e) => {
                self.const_cache.remove(&sym);
                Err(e)
            }
        }
    }

    /// Proposal 039 / WI-084 — evaluate a node to a value on a FRESH activation
    /// stack, leaving the in-flight stack untouched. A const reference is reduced
    /// mid-evaluation (the parent's frames are live). A nested `run()` on the shared
    /// stack USED to drain those parents; since WI-20260913-2858G it stops at its own
    /// floor, so that reason is gone. The fresh stack still confines this body — its
    /// frames, its reify-boundary scan and its depth cap never see the parent's. The shared `step_count` / `step_cap`
    /// still bound the work, so a non-terminating const body surfaces as
    /// `StepsExhausted`. The depth cap is carried over from the live config.
    pub(crate) fn eval_node_isolated(
        &mut self,
        op: Symbol,
        node: &Rc<NodeOccurrence>,
        // The text is a query's or a rule's compound expression, which no typer saw
        // ([`Frame::untyped`]).
        untyped: bool,
    ) -> Result<Value, EvalError> {
        let fresh = match self.config.depth_cap {
            Some(cap) => super::frame::ActivationStack::with_cap(cap),
            None => super::frame::ActivationStack::with_cap(usize::MAX),
        };
        let saved = std::mem::replace(&mut self.stack, fresh);
        let pushed = self.stack.push(Frame {
            op,
            expr: Rc::clone(node),
            locals: SmallVec::new(),
            requirements: SmallVec::new(),
            awaiting: None,
            untyped,
        });
        let result = match pushed {
            Ok(()) => self.run(),
            Err(e) => Err(e),
        };
        // Restore the caller's stack whether the fold succeeded or errored.
        self.stack = saved;
        result
    }

    /// The `OpRef` an eta occurrence of `op` denotes, what the typer attached at it read IN
    /// THE CURRENT FRAME, the eta site's.
    fn eta_op_ref(&mut self, op: Symbol, occ: &Rc<NodeOccurrence>) -> Result<Value, EvalError> {
        // WI-420: if the typer attached a dispatching dict to this eta
        // occurrence, evaluate it IN THE CURRENT (eta-site) FRAME — so
        // an abstract requirement reads the enclosing `__req_*` and a
        // concrete one builds from its `fact` — and capture it on the
        // OpRef for the apply path to install into the callee frame.
        let dict = self.eta_dispatch_dict(occ)?;
        // WI-1091: and the OPERATION's own slots, evaluated in this same frame
        // for the same reason. `List.member` needs exactly this and no sort
        // half at all — `List` declares no `requires`.
        let op_reqs = self.eta_op_scoped_reqs(occ)?;
        // WI-857: an eta captures its OWN parent's bundle, so the named op
        // and the target are the same — `named: None`.
        Ok(Value::OpRef {
            op,
            dict: dict.map(Rc::new),
            named: None,
            // WI-1087: captured at MINT for the same reason `dict` is — the
            // apply site cannot re-derive which of `A`'s components each
            // parameter wants.
            spread_labels: Self::eta_spread_labels(occ),
            op_reqs,
        })
    }

    /// WI-700: the eta marker on an occurrence, if any. `Some(dict)` when the typer
    /// classified it `CallClass::EtaOpRef` — the inner `dict` is `None` at a
    /// requires-free / nullary eta site (marker-only, forward the caller's reqs) and
    /// `Some(tid)` for a requires-carrying one. `None` (outer) when unclassified.
    /// Shared by `occ_is_eta_marked` (`.is_some()`) and `eta_dispatch_dict`
    /// (`.flatten()`), so the classification read lives in one place.
    fn eta_marker(occ: &Rc<NodeOccurrence>) -> Option<Option<TermId>> {
        Self::eta_classification(occ).map(|(dict, _)| dict)
    }

    /// WI-1087: the whole `EtaOpRef` payload — `(dict, spread_labels)`. The read that
    /// [`Self::eta_marker`] and [`Self::eta_spread_labels`] share, so the halves of one
    /// classification are never fetched by two different matches.
    ///
    /// WI-20260921-28TAT: the op half is NO LONGER PART OF IT — it is a stamp on the
    /// occurrence, which [`Self::eta_op_scoped_reqs`] reads directly. What stays here is
    /// what the classification genuinely records: that this occurrence is an eta at all,
    /// and the sort-half dictionary to mint it with.
    fn eta_classification(
        occ: &Rc<NodeOccurrence>,
    ) -> Option<(Option<TermId>, Option<Rc<[crate::intern::Symbol]>>)> {
        match &occ.kind {
            NodeKind::Expr { classification, .. } => match classification.borrow().as_deref() {
                Some(crate::kb::typing::CallClass::EtaOpRef {
                    dict,
                    spread_labels,
                }) => Some((*dict, spread_labels.clone())),
                _ => None,
            },
            _ => None,
        }
    }

    /// WI-1087: the slot's `A`-component labels the typer attached at this eta site, if
    /// any — captured on the minted `OpRef` so the apply path can spread by NAME. See
    /// `Value::OpRef::spread_labels`.
    fn eta_spread_labels(occ: &Rc<NodeOccurrence>) -> Option<Rc<[crate::intern::Symbol]>> {
        Self::eta_classification(occ).and_then(|(_, labels)| labels)
    }

    /// WI-1091 — the OPERATION's own `requires` slots the typer built at this eta site,
    /// EVALUATED IN THE CURRENT (eta-site) FRAME, exactly as [`Self::eta_dispatch_dict`]
    /// evaluates the sort half: a forwarded slot is a `var_ref` into THIS frame's channel
    /// and there is no other moment at which it can be read — the `OpRef` escapes to a
    /// stranger's apply frame.
    ///
    /// `None` when the operation writes no `requires` of its own (the universal case).
    /// A slot whose expression is `None`, or whose forward this frame cannot answer,
    /// stays `None` IN PLACE rather than being dropped: position is which requirement the
    /// slot answers (the apply site zips it against `op_dict_entries`' tail), and a
    /// shorter list would mis-name every slot after the gap.
    fn eta_op_scoped_reqs(
        &mut self,
        occ: &Rc<NodeOccurrence>,
    ) -> Result<Option<Rc<[Option<super::value::Dictionary>]>>, EvalError> {
        // STILL GATED ON THE ETA MARKER, though the evidence now hangs on the
        // occurrence: an APPLY occurrence carries the same stamp, and its dictionaries
        // are installed by the apply path (`push_op_scoped_slots`). Reading the stamp
        // ungated would mint an `OpRef` carrying a second copy of them.
        if Self::eta_classification(occ).is_none() {
            return Ok(None);
        }
        let op_dicts = occ.op_dicts();
        if op_dicts.is_empty() {
            return Ok(None);
        }
        let mut out: Vec<Option<super::value::Dictionary>> = Vec::with_capacity(op_dicts.len());
        for supplied in op_dicts.iter() {
            let Some(tid) = supplied else {
                out.push(None);
                continue;
            };
            let slot_occ = crate::kb::node_occurrence::materialize_from_handle(&self.kb, *tid);
            out.push(self.try_eval_requirement_chain_node(&slot_occ)?);
        }
        Ok(Some(out.into()))
    }

    /// WI-700: true iff the typer marked this occurrence as an eta-lift. `reduce_var`
    /// uses it to mint an `OpRef` for a NULLARY op — which arity alone cannot
    /// distinguish from a zero-arg call. An arity-≥1 bare ref does not consult this
    /// (it is unambiguously a function value).
    fn occ_is_eta_marked(occ: &Rc<NodeOccurrence>) -> bool {
        Self::eta_marker(occ).is_some()
    }

    /// WI-420: read the `CallClass::EtaOpRef` dict the typer attached to an eta
    /// occurrence (if any) and evaluate it to a [`Dictionary`] in the
    /// CURRENT frame (so an abstract requirement reads the enclosing `__req_*`).
    /// `None` when the occ carries no such classification — a requires-free or
    /// same-sort eta, for which the apply path forwards the caller's reqs.
    fn eta_dispatch_dict(
        &self,
        occ: &Rc<NodeOccurrence>,
    ) -> Result<Option<super::value::Dictionary>, EvalError> {
        // WI-700: `.flatten()` collapses "not eta" and "eta with no dict" — both mean
        // "no dispatch dict, forward the caller's reqs".
        let dict_tid = Self::eta_marker(occ).flatten();
        match dict_tid {
            Some(tid) => {
                let dict_occ = crate::kb::node_occurrence::materialize_from_handle(&self.kb, tid);
                Ok(Some(self.eval_requirement_chain_node(&dict_occ)?))
            }
            None => Ok(None),
        }
    }

    fn reduce_lambda(
        &mut self,
        param: Rc<NodeOccurrence>,
        body: Rc<NodeOccurrence>,
        relabel: Option<Rc<[Symbol]>>,
        // Proposal 073 §2 — the parameters that are instances, and the slot each fills.
        instance_binders: Option<Rc<[(Symbol, Symbol)]>>,
        // 077 S3b step 6a — the type the typer stamped on the lambda (`Closure::lambda_type`).
        lambda_type: Option<Value>,
    ) -> Result<StepOutcome, EvalError> {
        // WI-511: `param` is a Pattern-kind Rc<NodeOccurrence>, stored
        // directly on the closure and read by `match_pattern` on the Pattern
        // enum — no `pattern_to_term` bridge.
        // Any pattern is legal as a lambda param; match_pattern unpacks it
        // at call time. `lambda (a, b) -> body` is a tuple pattern against
        // a single tuple arg; `lambda _` ignores the arg; `lambda x` is
        // the common identifier case.
        let env = self
            .stack
            .top()
            .map(|f| f.locals.clone())
            .unwrap_or_default();
        // WI-223: snapshot the enclosing frame's requirements so the
        // closure restores them on invocation (lexical scope at lambda
        // creation, not invocation site). Frame-side SmallVec is sized 2,
        // closure-side is sized 1 (most lambdas hold 0–1 reqs); collect
        // across the size boundary.
        let requirements: SmallVec<[(Symbol, super::value::Dictionary); 1]> = self
            .stack
            .top()
            .map(|f| f.requirements.iter().cloned().collect())
            .unwrap_or_default();
        // WI-20260919-N31XX — NO TYPE-ARGUMENT SNAPSHOT. A lambda used to capture the
        // creating frame's type-argument channel so a body read of an enclosing `T`
        // resolved at invocation. Since proposal 065 §1 that read is a dispatch through a
        // requirement slot, and `requirements` above is the channel that carries it.
        // MEASURED before removing: with the snapshot emptied, `wi_tests` is 4824/4824.
        let handle = self.closures.alloc(Closure {
            param_pattern: param,
            body,
            env,
            requirements,
            written_in: self.stack.top().map(|f| f.op),
            relabel,
            result_conversion: None,
            instance_binders,
            lambda_type,
        });
        Ok(StepOutcome::Deliver(Value::Closure(handle)))
    }

    // ── Requirement-typed value reductions (WI-223) ────────────────
    //
    // The grammar in `docs/design/operation-call-model.md` §"Two
    // primitives" restricts these to chains rooted at `var_ref` (a
    // named frame-requirement read), so reduction is direct (no
    // AwaitState dance — the chain is statically resolvable to arena
    // handles).

    /// WI-857 — project sub-requirement `k` out of `parent`, as an `EvalError` rather
    /// than the arena's `panic!`: an out-of-range index. A dictionary always names a
    /// provider (WI-20261216-N0XG2), so no parent bundles nothing for want of one.
    fn project_requirement(
        &self,
        parent: &super::value::Dictionary,
        k: usize,
        what: &str,
    ) -> Result<super::value::Dictionary, EvalError> {
        parent.sub(k).ok_or_else(|| {
            EvalError::Internal(format!(
                "requirement_at_sort: index {k} out of range for {what} \
             (it bundles {} sub-requirement(s))",
                parent.arity()
            ))
        })
    }

    fn reduce_requirement_at_sort_node(
        &mut self,
        chain: &Rc<NodeOccurrence>,
        slot: i64,
    ) -> Result<StepOutcome, EvalError> {
        let parent = self.eval_requirement_chain_node(chain)?;
        let projected = self.project_requirement(&parent, slot as usize, "this chain")?;
        Ok(StepOutcome::Deliver(projected.into_value()))
    }

    fn reduce_dictionary_node(
        &mut self,
        impl_sort: Symbol,
        sub_occs: &[Rc<NodeOccurrence>],
        labels: Option<&[Symbol]>,
        at: Option<crate::kb::term::TermId>,
        ops: &super::dictionary::DictionaryOps,
    ) -> Result<StepOutcome, EvalError> {
        let mut subs: SmallVec<[super::value::Dictionary; 1]> = SmallVec::new();
        for occ in sub_occs.iter() {
            subs.push(self.eval_requirement_chain_node(occ)?);
        }
        Ok(StepOutcome::Deliver(
            self.build_dictionary_at(impl_sort, subs, labels, at, ops.clone())?.into_value(),
        ))
    }

    /// Synchronously reduce a requirement-typed NodeOccurrence to a
    /// [`Dictionary`]. Walks the chain per the design grammar:
    /// bottoms out at `var_ref(name)`; intermediate nodes are
    /// `RequirementAtSort` (projection) or `Dictionary`
    /// (construction). No AwaitState — the grammar is closed under direct
    /// recursion.
    pub(super) fn eval_requirement_chain_node(
        &self,
        occ: &Rc<NodeOccurrence>,
    ) -> Result<super::value::Dictionary, EvalError> {
        let expr = match &occ.kind {
            NodeKind::Expr { expr, .. } => expr,
            _ => {
                return Err(EvalError::Internal(
                    "requirement chain must be an Expr-kind occurrence".into(),
                ))
            }
        };
        match expr {
            // A typed rewrite binds an ordinary dictionary Value and splices it
            // into the RHS. Read it through the same validated structural view
            // used by reflected dictionaries; no eval-only representation is made.
            Expr::Spliced(value) => super::value::Dictionary::from_view(&self.kb, value)
                .ok_or_else(|| {
                    EvalError::Internal("a spliced requirement is not a complete dictionary".into())
                }),
            Expr::RequirementAtSort { chain, slot } => {
                let parent = self.eval_requirement_chain_node(chain)?;
                self.project_requirement(&parent, *slot as usize, "this chain")
            }
            Expr::Dictionary {
                impl_sort,
                subs: sub_occs,
                labels,
                at,
                ops,
            } => {
                let mut subs: SmallVec<[super::value::Dictionary; 1]> = SmallVec::new();
                for r in sub_occs.iter() {
                    subs.push(self.eval_requirement_chain_node(r)?);
                }
                self.build_dictionary_at(*impl_sort, subs, labels.as_deref(), *at, ops.clone())
            }
            Expr::VarRef { name } => {
                let top = self.stack.top().ok_or_else(|| {
                    EvalError::Internal("requirement chain var_ref on empty stack".into())
                })?;
                find_requirement(&top.requirements, *name)
                    .cloned()
                    .ok_or_else(|| {
                        // WI-822: the ONE spelling of this failure, shared with the
                        // best-effort reader ([`Self::try_eval_requirement_chain_node`]),
                        // which needs the same sentence when it decides to raise.
                        self.unbound_requirement_error(*name)
                    })
            }
            other => Err(EvalError::Internal(format!(
                "expected requirement-chain Expr, got {:?}",
                std::mem::discriminant(other),
            ))),
        }
    }

    /// WI-822 — the unbound-`var_ref` message, one owner (the strict reader raises
    /// it, the best-effort one re-raises it when its caller decides to).
    ///
    /// NAMES THE FRAME, for the reason its sibling in `start_apply_deferred` does:
    /// "unbound" alone cannot tell a frame built from a DIFFERENT chain from one that
    /// was never given requirements at all, and the message named neither the running
    /// operation nor what the frame does hold. The two unbound-requirement messages
    /// this mechanism can raise say the same things.
    fn unbound_requirement_error(&self, name: Symbol) -> EvalError {
        // In the resolver's bridge a call is handed what the rule world can give, and an
        // instance a body reads but the bridge could not build (a guard asked about a symbolic
        // argument) is read where it is not yet known: the read waits (proposal 073 §6.1 —
        // what the host entry builds from a value is stage 4's).
        if self.bridge_mode() {
            return self.reads_unknown(&format!(
                "the requirement `{}`",
                self.kb.local_name_of(name)
            ));
        }
        let Some(top) = self.stack.top() else {
            return EvalError::Internal(format!(
                "var_ref({}) unbound in requirement position (no current frame)",
                self.kb.local_name_of(name),
            ));
        };
        let bound: Vec<&str> = top
            .requirements
            .iter()
            .map(|(n, _)| self.kb.local_name_of(*n))
            .collect();
        EvalError::Internal(format!(
            "var_ref({}) unbound in requirement position (running `{}`; frame binds {:?})",
            self.kb.local_name_of(name),
            self.kb.qualified_name_of(top.op),
            bound,
        ))
    }

    /// WI-822 LEG 1 — [`Self::eval_requirement_chain_node`] for a supply that is
    /// allowed NOT to exist: `Ok(None)` iff some `var_ref` in the chain names a slot
    /// this frame does not bind. Every other failure is still an `Err`.
    ///
    /// Its one caller is the op-scoped frame push, and the tolerance is the same
    /// decision WI-822 LEG 2 recorded for the same channel, one step earlier. A
    /// forwarded op-scoped slot (`var_ref(__req_eq)`, emitted because the CALLER's own
    /// chain covers the callee's dep) is only readable if the caller's own slot was
    /// itself filled — and several routes into an operation legitimately fill none:
    /// an eta'd `OpRef` escapes to a foreign apply frame, a host `interp.call` has no
    /// call site at all, a dictionary-directed dispatch fills only the sort half.
    /// MEASURED: `wi420_eta_concrete_member_evals` — `List.member` eta'd into a HOF,
    /// whose body's recursive self-call forwards `member`'s own `__req_eq`, died
    /// `var_ref(__req_eq) unbound` in a frame that had never been given one, on a
    /// program whose `eq` is served by value-direction and needs no dictionary.
    ///
    /// Not a silent skip: the slot is left ABSENT, so a body that actually reads it
    /// raises the frame-naming error above at the read — which is where it is a
    /// failure. `ANTHILL_TRACE_REQ` prints what was dropped, exactly as the LEG 2
    /// unsupplied trace does.
    pub(super) fn try_eval_requirement_chain_node(
        &self,
        occ: &Rc<NodeOccurrence>,
    ) -> Result<Option<super::value::Dictionary>, EvalError> {
        let expr = match &occ.kind {
            NodeKind::Expr { expr, .. } => expr,
            _ => {
                return Err(EvalError::Internal(
                    "requirement chain must be an Expr-kind occurrence".into(),
                ))
            }
        };
        match expr {
            // A typed rewrite binds an ordinary dictionary Value and splices it
            // into the RHS. Read it through the same validated structural view
            // used by reflected dictionaries; no eval-only representation is made.
            Expr::Spliced(value) => super::value::Dictionary::from_view(&self.kb, value)
                .map(Some)
                .ok_or_else(|| {
                    EvalError::Internal("a spliced requirement is not a complete dictionary".into())
                }),
            Expr::RequirementAtSort { chain, slot } => {
                let Some(parent) = self.try_eval_requirement_chain_node(chain)? else {
                    return Ok(None);
                };
                self.project_requirement(&parent, *slot as usize, "this chain")
                    .map(Some)
            }
            Expr::Dictionary {
                impl_sort,
                subs: sub_occs,
                labels,
                at,
                ops,
            } => {
                let mut subs: SmallVec<[super::value::Dictionary; 1]> = SmallVec::new();
                for r in sub_occs.iter() {
                    // A construction whose SUB is unreadable is itself unreadable —
                    // half a dictionary is not a dictionary.
                    let Some(s) = self.try_eval_requirement_chain_node(r)? else {
                        return Ok(None);
                    };
                    subs.push(s);
                }
                self.build_dictionary_at(*impl_sort, subs, labels.as_deref(), *at, ops.clone()).map(Some)
            }
            // No frame binds nothing: the bridge reads a call's stamps before it pushes
            // one, and a stamp that forwards the caller's own slot names a frame it has not
            // got (`Interpreter::call_op_bridged_stamped`).
            Expr::VarRef { name } => Ok(self
                .stack
                .top()
                .and_then(|top| find_requirement(&top.requirements, *name).cloned())),
            other => Err(EvalError::Internal(format!(
                "expected requirement-chain Expr, got {:?}",
                std::mem::discriminant(other),
            ))),
        }
    }

    /// Spec-op dispatch through the dispatching dictionary: the implementation its `ops` holds
    /// for `fn_sym`, chosen where the dictionary was built (WI-20261216-P0R3N,
    /// [`crate::kb::typing::dictionary_implementation`]) — the provider's own member, a
    /// provision's binding, a witness sort's member, or `fn_sym` itself, whose default or
    /// builtin answers. Nothing is selected here (`operation-call-model.md` §3), and the
    /// reflect `Dictionary.resolveOp` reads the same entry.
    fn dispatch_via_sort_ops_table(
        &self,
        fn_sym: Symbol,
        dispatching_dict: &super::value::Dictionary,
    ) -> Result<Symbol, EvalError> {
        crate::kb::typing::dictionary_implementation(&self.kb, dispatching_dict, fn_sym).map_err(EvalError::Internal)
    }

    /// WI-350 — value-directed dispatch for a body-less spec op the typer
    /// left un-rewritten. That happens for an *abstract-receiver* call: the
    /// receiver's static type was the spec sort itself (`s : Stream[T]`), so
    /// no concrete impl was pinnable at type-check and the call types through
    /// the spec op's interface. At runtime the receiver is a concrete value
    /// that names its own carrier — resolve the impl from it: the self-
    /// receiver argument's entity functor → its parent sort → that sort's
    /// operation for this spec op's short name (the same `(impl_sort,
    /// op_short)` table the requirement-dict path uses). Mirrors the typer's
    /// `receiver_carrier`: the self-receiver parameter is the one declared
    /// with the spec sort itself. Returns `Ok(None)` when the op has no self-
    /// receiver parameter, the receiver carries no sort, or that sort
    /// provides no impl — the caller then reports `UnknownOperation`.
    ///
    /// WI-842 (proposal 058 §4.9) — the three supply routes (the carrier's OWN
    /// member, a WI-431 instance fact's op-valued binding, a WI-450 witness sort's
    /// member) are COLLECTED by [`crate::kb::typing::spec_op_suppliers_for_carrier`]
    /// rather than `or_else`-chained here. Two reasons, in order of weight:
    ///
    ///   * a chain cannot see past its first hit, and what LICENSED first-match was
    ///     the load-time coherence refusal — which proposal 058 phase 3b deletes for
    ///     nameable providers. So a SECOND candidate is
    ///     [`EvalError::AmbiguousSpecOpDispatch`], raised HERE, at the read: this is
    ///     a bracket-less site, so nothing later can name a selection for it.
    ///   * the chain was the THIRD enumeration of the same three routes (the load-time
    ///     eq index and WI-664's boundary classifier being the others, already sharing
    ///     one owner as of WI-837). It now shares that owner too, so a fourth supply
    ///     route cannot reach two of the three and be silently missed by the rest.
    ///
    /// The OWN leg is thereby `carrier_own_op` (the impl's parent sort must BE the
    /// carrier) rather than this chain's older `sort_ops_lookup(…) != spec_op`, which
    /// also admitted a table entry inherited from elsewhere. MEASURED equal on every
    /// value-directed dispatch the `anthill-core` suite performs (592, no divergence),
    /// so unifying on the stricter reader is a same-answer change here and closes the
    /// gap WI-837's doc recorded.
    pub(super) fn resolve_spec_op_target_by_value(
        &self,
        spec_op: Symbol,
        arg_values: &[Value],
    ) -> Result<Option<Symbol>, EvalError> {
        self.sole_supplier_by_value(
            spec_op,
            arg_values,
            crate::kb::typing::spec_op_suppliers_for_carrier,
        )
    }

    /// The body BOTH value-directed readers share: classify the runtime carrier, ask
    /// `suppliers` who implements `spec_op` for it, and answer only if the answer is
    /// unique — `Ok(None)` when nothing supplies it (the caller's fallback runs),
    /// `Err(AmbiguousSpecOpDispatch)` on a second candidate, per proposal 058 §4.9's
    /// rule that a bracket-less read goes loud rather than picking by route order.
    ///
    /// Written once because the two readers differ ONLY in which supplier reader they
    /// pass ([`Self::resolve_spec_op_target_by_value`] the body-less one,
    /// [`Self::resolve_carrier_override_by_value`] the runnable-only one). WI-1010
    /// created that twin — before it, the override reader was four lines and shared
    /// nothing — so a copy would mean the refusal's wording, fields and candidate
    /// rendering had to be edited in two places with a half-edit compiling clean.
    /// `provision_supplier`'s doc names that shape as what produced WI-838's blind spot.
    ///
    /// WI-1012 — this is now the tree's only VALUE-DIRECTED construction of
    /// `AmbiguousSpecOpDispatch`, not its only construction: the typer raises the same
    /// refusal at LOAD for a statically concrete carrier, and a dictionary dispatch raises
    /// it for a provider's two (WI-20261025-ZAWX9; both eval faces build it through
    /// [`EvalError::ambiguous_spec_op_dispatch`]). What kept that third site
    /// from re-introducing the copy is that the parts a half-edit would desynchronize
    /// moved to owners both call —
    /// [`crate::kb::typing::render_suppliers`] for the candidate list,
    /// [`crate::kb::typing::supplier_tie_repair`] for which repair applies, and
    /// [`crate::kb::typing::ambiguous_spec_op_dispatch_message`] for the wording.
    /// The `repair` field is why the last of those takes an argument: the two readers
    /// here disagree about it, since only a BODY-LESS op has a dispatch slot a
    /// `[Spec = Witness]` bracket could bind.
    /// WI-1044 — the `EvalError` FACE of [`spec_op_dispatch_by_value`], which is the
    /// owner. Eval is one of three readers now (the resolver's unstamped-call
    /// classification and the query-term refusal are the others), and it is the only
    /// one with an error channel to raise the tie on.
    fn sole_supplier_by_value(
        &self,
        spec_op: Symbol,
        arg_values: &[Value],
        suppliers: SupplierReader,
    ) -> Result<Option<Symbol>, EvalError> {
        match spec_op_dispatch_by_value(&self.kb, spec_op, arg_values, suppliers) {
            ValueDirectedDispatch::NoSupplier => Ok(None),
            ValueDirectedDispatch::Sole(target) => Ok(Some(target)),
            ValueDirectedDispatch::Tie {
                carrier,
                candidates,
            } => Err(EvalError::ambiguous_spec_op_dispatch(
                &self.kb,
                spec_op,
                carrier,
                &candidates,
            )),
        }
    }

    /// WI-444 — the RUNNABLE implementation of a (possibly defaulted) spec op
    /// supplied for the runtime receiver's own carrier, or `None` when the carrier
    /// merely inherits the spec default. Stricter than
    /// [`Self::resolve_spec_op_target_by_value`] — it never dispatches to another
    /// spec's same-short-name default, nor to a member the interpreter cannot run —
    /// so the eval step-3 override path runs a genuine implementation or the spec's
    /// OWN default, nothing in between.
    ///
    /// WI-1010 — "supplied" is all three routes
    /// ([`crate::kb::typing::carrier_override_suppliers`]), not the carrier's own
    /// member alone. A WI-431 instance fact's op-valued binding is an implementation
    /// the author wrote and the loader validated, and reading only route 1 here ran
    /// the default over it. `Err` is the same second-candidate refusal
    /// [`Self::resolve_spec_op_target_by_value`] raises, for the same reason and in
    /// the same words: this is a bracket-less site, so nothing later can name a
    /// selection for it.
    fn resolve_carrier_override_by_value(
        &self,
        spec_op: Symbol,
        arg_values: &[Value],
    ) -> Result<Option<Symbol>, EvalError> {
        self.sole_supplier_by_value(
            spec_op,
            arg_values,
            crate::kb::typing::carrier_override_suppliers,
        )
    }

    // ── Binder starts: update top.awaiting, push child frame. ──────

    fn start_if(
        &mut self,
        condition: &Rc<NodeOccurrence>,
        then_branch: &Rc<NodeOccurrence>,
        else_branch: &Rc<NodeOccurrence>,
    ) -> Result<StepOutcome, EvalError> {
        self.suspend_and_push(
            AwaitState::ChooseBranch {
                then_branch: then_branch.clone(),
                else_branch: else_branch.clone(),
            },
            condition.clone(),
        )
    }

    fn start_let(
        &mut self,
        pattern: Rc<NodeOccurrence>,
        value: &Rc<NodeOccurrence>,
        body: &Rc<NodeOccurrence>,
    ) -> Result<StepOutcome, EvalError> {
        // WI-511: pattern is a Pattern-kind occurrence, stored directly on the
        // LetBind AwaitState and read by `match_pattern` — no bridge.
        self.suspend_and_push(
            AwaitState::LetBind {
                pattern,
                body: body.clone(),
            },
            value.clone(),
        )
    }

    fn start_match(
        &mut self,
        scrutinee: &Rc<NodeOccurrence>,
        branches: &[MatchBranch],
    ) -> Result<StepOutcome, EvalError> {
        let branches_cloned: Vec<MatchBranch> = branches
            .iter()
            .map(|b| MatchBranch {
                pattern: Rc::clone(&b.pattern),
                guard: b.guard.clone(),
                body: b.body.clone(),
                span: b.span,
            })
            .collect();
        self.suspend_and_push(
            AwaitState::MatchDispatch {
                branches: branches_cloned,
                scrutinee_occ: scrutinee.clone(),
            },
            scrutinee.clone(),
        )
    }

    /// `law`: an equality call the law `eq_refl` answers on identical operands
    /// ([`AwaitState::ApplyArgs`]).
    fn start_apply(
        &mut self,
        functor: Symbol,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        law: bool,
    ) -> Result<StepOutcome, EvalError> {
        // WI-218: if this apply's functor has a typer-recorded dispatch
        // rewrite via the legacy term-keyed map, redirect to the impl op.
        // The rewrite map is populated by `kb::typing::record_apply_*`
        // during requirement-insertion; while the post-WI-247 substrate
        // keeps the same map, the eval looks up by the apply's functor
        // for now via `dispatch_call`'s callee resolution path.
        let target = functor;

        if pos_args.is_empty() && named_args.is_empty() {
            return self.dispatch_call(target, Vec::new());
        }

        // Build the per-arg occurrence stream. Positional args come
        // first (matching legacy source-order behavior), then named
        // args. The eval currently evaluates all args by position; the
        // typer is responsible for ordering named args to align with
        // the callee's params.
        let mut remaining: Vec<Rc<NodeOccurrence>> =
            Vec::with_capacity(pos_args.len() + named_args.len());
        for arg in pos_args.iter() {
            remaining.push(arg.clone());
        }
        for (_, arg) in named_args.iter() {
            remaining.push(arg.clone());
        }
        let first = remaining.remove(0);
        self.suspend_and_push(
            AwaitState::ApplyArgs {
                target,
                buffered: Vec::new(),
                remaining,
                law,
            },
            first,
        )
    }

    /// A rule-body call carrying its clause's conditions for `functor`'s dictionary chain —
    /// one dictionary per slot, in chain order ([`crate::kb::typing::op_dict_entries`]) — under
    /// a form the resolver hands the evaluator whole (a `let`, `match`, `if`, or a `lambda`'s
    /// body where it is applied). The frame is the one the bridge builds for the same call at
    /// goal position (`call_op_bridged`): the sort's stand-in, then each slot under its name.
    fn start_apply_with_woven_slots(
        &mut self,
        functor: Symbol,
        args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        slots: &[Rc<NodeOccurrence>],
    ) -> Result<StepOutcome, EvalError> {
        let chain = crate::kb::typing::op_dict_entries(&mut self.kb, functor);
        let names = chain.names(&mut self.kb);
        if names.len() != slots.len() {
            return Err(EvalError::Internal(format!(
                "a woven call of `{}` carries {} slot(s), and its chain has {}",
                self.kb.qualified_name_of(functor),
                slots.len(),
                names.len(),
            )));
        }
        let mut requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]> = SmallVec::new();
        for (name, slot) in names.iter().zip(slots) {
            requirements.push((*name, self.eval_requirement_chain_node(slot)?));
        }
        // WI-20261216-N0XG2 — the frame's own sort's dictionary over the slots it was handed, laid
        // out for the provision the operation is a member of, as its chain is.
        if let Some(parent) = crate::kb::typing::impl_parent_of_op(&self.kb, functor) {
            let own: Vec<super::value::Dictionary> = requirements.iter().map(|(_, d)| d.clone()).collect();
            let provision = crate::kb::typing::op_owner_provision(&self.kb, functor);
            let self_slot = self.own_sort_dictionary(parent, provision, &own).map_err(|detail| {
                EvalError::Internal(format!("a woven call of `{}`: {detail}", self.kb.qualified_name_of(functor)))
            })?;
            requirements.insert(0, (self.fields.req_self, self_slot));
        }
        self.dispatch_apply_with_requirements(functor, requirements, args, named_args)
    }

    /// WI-223 / WI-234 (Model 1): reduce `apply_within(fn, args,
    /// requirements)`. The requirements channel has at most one entry —
    /// the dispatching dictionary; when present, its functor selects
    /// the impl op for a spec-op `fn`, and its sub-tree is expanded
    /// into the callee's `frame.requirements` at frame push.
    fn start_apply_within(
        &mut self,
        functor: Symbol,
        // WI-857: the op the CALL named, whose parent sort is the dictionary's SPEC.
        // Distinct from `functor` on the WI-415 route, where `functor` is already the
        // resolved impl member while the dict is the callee PARENT's own bundle — the
        // two agree there because that classification records the callee itself as its
        // `spec_op_sym`. `functor` alone got the layout wrong for a WI-829 spec-instance
        // dict, whose functor is the impl member and whose spec is the spec sort.
        spec_op: Symbol,
        args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        requirements_occ: &[Rc<NodeOccurrence>],
        // WI-822 LEG 1: the callee's OP-SCOPED slot expressions, appended to the frame
        // after the dictionary's half. Empty for every operation that writes no
        // `requires` of its own, and for the rebuild-only `Expr::ApplyWithin` arm,
        // whose IR form carries only the instance channel.
        op_dicts: &[Option<TermId>],
        // An equality call whose class says the law answers identical operands.
        law: bool,
    ) -> Result<StepOutcome, EvalError> {
        if requirements_occ.len() > 1 {
            return Err(EvalError::Internal(format!(
                "apply_within requirements channel has {} entries; v0 Model 1 \
                 expects 0 or 1",
                requirements_occ.len(),
            )));
        }
        let dispatching_dict: Option<super::value::Dictionary> =
            if let Some(first) = requirements_occ.first() {
                Some(self.eval_requirement_chain_node(first)?)
            } else {
                None
            };

        // Proposal 073 §1 — where the typer stamped a member other than the operation the call
        // names (`Leaf2.conv` for `Conv.conv` through `W3`'s provision), that member is what
        // the call runs, decided at load; the dictionary lays out its frame. Re-dispatched
        // through the dictionary's sort table it was `W3`'s inherited default.
        let target = match &dispatching_dict {
            Some(dict) if functor == spec_op => self.dispatch_via_sort_ops_table(functor, dict)?,
            _ => functor,
        };

        // Names model (WI-237): expand the dispatching dict into
        // name-keyed frame requirements (`__req_self` → the dict,
        // `__req_<spec>` → each positional sub-instance). Same name
        // synthesis as the typer's IR emitter, so the callee body's
        // `var_ref(__req_*)` reads resolve against this frame.
        let mut requirements = match &dispatching_dict {
            Some(dict) => self.expand_dispatching_dict(spec_op, target, dict)?,
            None => SmallVec::new(),
        };
        // WI-822 LEG 1: the OP-SCOPED tail, evaluated in THIS (the caller's) frame —
        // a forwarded slot is a `var_ref` into the caller's own channel, so it has to
        // be read before the callee's frame is pushed.
        self.push_op_scoped_slots(target, functor, op_dicts, &mut requirements)?;
        // Proposal 073 §2 — the call was typed at `functor`'s parameters; where the
        // dictionary sends it to a default body of a sort with abstract values, the receiver
        // that body reads as an instance is paired with the dictionary.
        let pair_at = match dispatching_dict {
            Some(dict) => self
                .positions_to_pair(functor, target)
                .map(|positions| Box::new((dict, positions))),
            None => None,
        };
        self.dispatch_apply_pairing(target, requirements, args, named_args, pair_at, law)
    }

    /// WI-822 LEG 1 — append `target`'s OP-SCOPED requirement slots (the tail of
    /// [`op_dict_entries`], after its parent sort's) to a frame channel under
    /// construction, evaluating each supplied expression IN THE CALLER'S FRAME.
    ///
    /// A slot whose expression is `None` — the call site could not project it — is
    /// simply not placed. That is the WI-822 LEG 2 decision applied to the same
    /// channel: "has a chain" and "needs it" are different questions, only the body
    /// answers the second, and a body that does read an unplaced slot raises the
    /// frame-naming `DeferToRequirement: … not bound` rather than running on a
    /// dictionary nobody could justify. Nothing mis-indexes, because these slots are
    /// keyed by NAME.
    ///
    /// The count check is not decoration: `op_dicts` was built by the TYPER from the
    /// callee's op chain and the names are re-derived HERE from the same chain, so a
    /// disagreement means the two read different chains — the WI-869 desync class,
    /// one channel over.
    fn push_op_scoped_slots(
        &mut self,
        target: Symbol,
        // WI-822 LEG 1: the operation the TYPER built `op_dicts` for. Normally `target`
        // itself, but `dispatch_via_sort_ops_table` may redirect a classified callee to
        // another member, and a supply built for one operation is not evidence for
        // another — its slots range over a different `requires` clause under names that
        // can coincide. Placed only when the two agree.
        built_for: Symbol,
        op_dicts: &[Option<TermId>],
        out: &mut SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<(), EvalError> {
        // EMPTY IS NOT CHECKED against the callee's slot count, and the asymmetry is
        // deliberate: it is both "this operation writes no `requires`" (the universal
        // case, which must cost nothing) and "this classification had no call-site
        // substitution to build from" — the σ-less route in `resolve.rs`, which says so
        // at its own site. Both mean "place nothing", which the read reports if the
        // body needs it. A NON-empty list that disagrees is a producer/consumer desync
        // and is caught below.
        if op_dicts.is_empty() {
            return Ok(());
        }
        if built_for != target {
            // Loud rather than placed: the count check below cannot tell two
            // operations' chains apart when they happen to be the same length, and a
            // dictionary keyed to the wrong clause is the one outcome this channel
            // must never produce. Nothing in tree reaches this — a WI-415 parent-bundle
            // dict and a WI-829 spec-instance dict both resolve back to the member the
            // classification named — so it is an internal disagreement, not a program.
            //
            // RE-DERIVED (WI-1092 review), which proposed that a `provides Spec[…,
            // member = other]` binding makes the redirect an ordinary program shape and
            // this raise a program-killer. It does not reach here, for two reasons that
            // have to BOTH hold: `op_dicts` is non-empty only where the TYPER
            // classified the call, and the classified routes are the two named above —
            // the deferred route (`start_apply_deferred`), which is where a provision's
            // op binding actually redirects, carries no op half at all; and a provision
            // binding that rivals a member the carrier declares itself is a supplier tie
            // refused before it runs (WI-842/WI-1010), so the table cannot hold both.
            // Examined, not driven: no fixture reaches this arm in either direction, and
            // the neighbouring "place nothing, let the read complain" policy is what it
            // should become if one ever does.
            return Err(EvalError::Internal(format!(
                "op-scoped frame push: the call site supplied {} slot(s) for `{}`, but \
                 dispatch landed on `{}`",
                op_dicts.len(),
                self.kb.qualified_name_of(built_for),
                self.kb.qualified_name_of(target),
            )));
        }
        let chain = crate::kb::typing::op_dict_entries(&mut self.kb, target);
        let sort_len = chain.sort_len();
        let names = chain.names(&mut self.kb);
        let op_names = &names[sort_len.min(names.len())..];
        if op_names.len() != op_dicts.len() {
            return Err(EvalError::Internal(format!(
                "op-scoped frame push: `{}` reads {} op-scoped requirement slot(s) but \
                 the call site supplied {}",
                self.kb.qualified_name_of(target),
                op_names.len(),
                op_dicts.len(),
            )));
        }
        for (name, supplied) in op_names.iter().copied().zip(op_dicts.iter()) {
            let Some(tid) = supplied else { continue };
            let occ = crate::kb::node_occurrence::materialize_from_handle(&self.kb, *tid);
            match self.try_eval_requirement_chain_node(&occ)? {
                Some(dict) => out.push((name, dict)),
                None => {
                    if self.trace_requirements {
                        eprintln!(
                            "[req] op-scoped slot `{}` of `{}` NOT placed: its supply \
                             forwards a caller slot this frame does not bind",
                            self.kb.local_name_of(name),
                            self.kb.qualified_name_of(target),
                        );
                    }
                }
            }
        }
        Ok(())
    }

    /// WI-1091 — the eta twin of [`Self::push_op_scoped_slots`]: place slots ALREADY
    /// EVALUATED (at the eta site, in the frame that could still read them) rather than
    /// expressions to evaluate here.
    ///
    /// The two differ only in WHEN the value was computed, so they must not differ in
    /// which slot each one names. Both derive the names from `op_dict_entries(target)`'s
    /// tail — one chain, one order — and both refuse a length disagreement rather than
    /// place a dictionary against a name it does not answer.
    ///
    /// `None` (or an empty list) means the operation writes no `requires` of its own,
    /// which is nearly every operation and costs one `is_none()`.
    fn push_captured_op_scoped_slots(
        &mut self,
        target: Symbol,
        captured: Option<&[Option<super::value::Dictionary>]>,
        out: &mut SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<(), EvalError> {
        let Some(captured) = captured else {
            return Ok(());
        };
        if captured.is_empty() {
            return Ok(());
        }
        let chain = crate::kb::typing::op_dict_entries(&mut self.kb, target);
        let sort_len = chain.sort_len();
        let names = chain.names(&mut self.kb);
        let op_names = &names[sort_len.min(names.len())..];
        if op_names.len() != captured.len() {
            // The same producer/consumer desync `push_op_scoped_slots` refuses, reached
            // the other way: the `OpRef` was minted for one operation and applied at
            // another whose chain is a different length. Loud, because a dictionary
            // keyed to the wrong clause is the one outcome this channel must not produce.
            return Err(EvalError::Internal(format!(
                "op-scoped eta push: `{}` reads {} op-scoped requirement slot(s) but the \
                 eta site captured {}",
                self.kb.qualified_name_of(target),
                op_names.len(),
                captured.len(),
            )));
        }
        for (name, slot) in op_names.iter().copied().zip(captured.iter()) {
            match slot {
                Some(dict) => out.push((name, dict.clone())),
                None => {
                    if self.trace_requirements {
                        eprintln!(
                            "[req] op-scoped slot `{}` of eta'd `{}` NOT placed: the eta \
                             site could not project it",
                            self.kb.local_name_of(name),
                            self.kb.qualified_name_of(target),
                        );
                    }
                }
            }
        }
        Ok(())
    }

    /// WI-822 LEG 1 — drop the CALLER's own op-scoped slots from a channel the callee
    /// INHERITS. A same-sort sibling call inherits the frame verbatim, which is right
    /// for the sort's slots (the two members read the same ones) and wrong for the
    /// operation's: `f requires Desc[FT]` and `g requires Desc[GT]` name one slot
    /// `__req_desc` at two instantiations, so an inherited channel would hand `g` the
    /// dictionary built for `f` — silently, since the names match. The callee's own
    /// are placed afterwards by [`Self::push_op_scoped_slots`]; a slot the call site
    /// could not project is then ABSENT and raises at the read, which is the outcome
    /// this strip exists to prefer over a wrong one.
    fn strip_caller_op_slots(
        &mut self,
        caller_op: Option<Symbol>,
        reqs: &mut SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<(), EvalError> {
        let Some(caller_op) = caller_op else {
            return Ok(());
        };
        let chain = crate::kb::typing::op_dict_entries(&mut self.kb, caller_op);
        let sort_len = chain.sort_len();
        let names = chain.names(&mut self.kb);
        if sort_len >= names.len() {
            // The overwhelmingly common caller: no `requires` of its own, nothing to
            // strip, and not even a scan.
            return Ok(());
        }
        let strip = &names[sort_len..];
        reqs.retain(|(n, _)| !strip.contains(n));
        Ok(())
    }

    /// Dispatch a `CallClass::ConcreteApplyWithin` into a sort with
    /// non-empty `requires`, supplying the callee's frame requirements one
    /// of three ways:
    ///
    /// 1. **Same-sort inherit** — when the callee's parent sort matches the
    ///    caller's enclosing sort, the callee inherits the caller's
    ///    `frame.requirements` as-is (same chain shape, same names). The
    ///    common case for multi-op bundles like anthill-todo's `Main`.
    ///    WI-841: **unless the typer supplied a dict anyway**, which on a same-sort
    ///    call means the call site EXPLICITLY SELECTED a provider (058 §4.1 tier 1 —
    ///    inheriting is a forward, and explicit outranks a forward).
    ///    Measured before: `S.inner[Monoid = AnyM](a, b)` inside `S` inherited and
    ///    computed the SEARCHED answer with no diagnostic.
    ///    WI-20261001-80ZV8: **and only at the caller's INSTANCE**, which the typer
    ///    decides and the class states ([`CalleeFrame::Inherited`]). This arm used to
    ///    infer it — no dictionary, and the callee's parent is the enclosing sort —
    ///    and that cannot tell `Box[T = B]` from the `Box[T = A]` the caller runs at:
    ///    MEASURED, `tagIn(other)` over an `other` of another instance ran the
    ///    caller's `Tag` dictionary on it. Such a call now arrives with the dictionary
    ///    of its own instance (2), or with none and no inherit (3).
    /// 2. **WI-415 compile-built dict** — a cross-sort / no-enclosing-sort
    ///    call (`member(2, [1,2,3])` from a plain namespace) cannot inherit;
    ///    when the typer pinned the callee parent's type params concretely it
    ///    built the parent-bundle dispatching dict at compile stage. Install
    ///    it via the SAME path an explicit `apply_within` dict takes
    ///    (materialize → reduce to a handle → expand into named `__req_*`
    ///    slots). No requirement is resolved here — the dict is pre-built.
    /// 3. **Plain apply** — no dict (an abstract call with no covering
    ///    requirement); fall through with no requirements channel.
    fn start_apply_same_sort(
        &mut self,
        target: Symbol,
        // WI-857: the classification's `spec_op_sym` — the spec op for a spec-op
        // dispatch, and the callee itself on the WI-415 direct-call route. See
        // `start_apply_within`.
        spec_op: Symbol,
        frame: crate::kb::typing::CalleeFrame,
        // WI-822 LEG 1: the callee's own op-scoped slots, and the CALLER's operation
        // whose slots must not be inherited in their place. See
        // [`Self::push_op_scoped_slots`] / [`Self::strip_caller_op_slots`].
        op_dicts: &[Option<TermId>],
        enclosing_op: Option<Symbol>,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        // An equality call whose class says the law answers identical operands.
        law: bool,
    ) -> Result<StepOutcome, EvalError> {
        use crate::kb::typing::CalleeFrame;
        match frame {
            CalleeFrame::Inherited => {
                let mut caller_reqs = self
                    .stack
                    .top()
                    .ok_or_else(|| {
                        EvalError::Internal("start_apply_same_sort with no current frame".into())
                    })?
                    .requirements
                    .clone();
                // WI-822 LEG 1: the SORT's slots are shared by every member and inherit
                // correctly; the caller OPERATION's are its own and must not ride along.
                self.strip_caller_op_slots(enclosing_op, &mut caller_reqs)?;
                self.push_op_scoped_slots(target, target, op_dicts, &mut caller_reqs)?;
                self.dispatch_apply_pairing(target, caller_reqs, pos_args, named_args, None, law)
            }
            // WI-415: cross-sort / no-enclosing-sort call — install the
            // compile-stage-built dispatching dict through the existing
            // apply_within machinery.
            CalleeFrame::Dict(dict_tid) => {
                let dict_occ =
                    crate::kb::node_occurrence::materialize_from_handle(&self.kb, dict_tid);
                self.start_apply_within(
                    target,
                    spec_op,
                    pos_args,
                    named_args,
                    std::slice::from_ref(&dict_occ),
                    op_dicts,
                    law,
                )
            }
            CalleeFrame::Absent => {
                self.start_apply_with_op_slots(target, op_dicts, pos_args, named_args, law)
            }
        }
    }

    /// The frame slot names of `op`'s OWN requirements — the tail of its frame chain,
    /// after its sort's. Empty for nearly every operation, off the chain's own memo.
    fn own_slot_names(&mut self, op: Symbol) -> SmallVec<[Symbol; 2]> {
        if crate::kb::typing::op_requires_chain_rc(&mut self.kb, op).is_empty() {
            return SmallVec::new();
        }
        let chain = crate::kb::typing::op_dict_entries(&mut self.kb, op);
        let sort_len = chain.sort_len();
        let names = chain.names(&mut self.kb);
        names[sort_len.min(names.len())..].iter().copied().collect()
    }

    /// WI-822 LEG 1 — a call with NO instance dictionary whose callee may still have
    /// op-scoped slots of its own: the `Holder.probe requires Zeroable[HT]` shape, whose
    /// sort declares nothing. [`Self::start_apply`] installs NO channel at all, so such a
    /// call goes through the requirements-passing dispatch with the op-scoped slots
    /// alone. Note the absence of `__req_self`: this frame had none before and gains
    /// none, so only the new slots are new.
    ///
    /// WI-20260921-28TAT LIFTED IT OUT of [`Self::start_apply_same_sort`]'s tail so the
    /// PLAIN-APPLY arm shares it. That arm — `PinNow`, and `None`, i.e. no
    /// classification at all — is where a call that needs no dispatch rewrite lands, and
    /// a call needing no rewrite may still OWE its callee an op-scoped input.
    /// `Error.reify` is the first operation to be exactly that: body-less on purpose
    /// (the boundary is a FRAME the interpreter installs by symbol), so nothing
    /// classifies it, and `requires TypeValue[T = T1]` is the evidence that tells the
    /// boundary which payload sort it discharges. Before this it reached `start_apply`
    /// and its dictionary was dropped on the floor with no diagnostic.
    fn start_apply_with_op_slots(
        &mut self,
        target: Symbol,
        op_dicts: &[Option<TermId>],
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        law: bool,
    ) -> Result<StepOutcome, EvalError> {
        if !op_dicts.is_empty() {
            let mut reqs: SmallVec<[(Symbol, super::value::Dictionary); 2]> = SmallVec::new();
            self.push_op_scoped_slots(target, target, op_dicts, &mut reqs)?;
            if !reqs.is_empty() {
                return self.dispatch_apply_pairing(target, reqs, pos_args, named_args, None, law);
            }
        }
        self.start_apply(target, pos_args, named_args, law)
    }

    /// Runtime path for `CallClass::DeferToRequirement`: resolve the
    /// dispatching dict from the caller frame's `__req_<spec>` slot,
    /// optionally descend a `proj_path` into its bundled sub-requirements
    /// (WI-239 nested case), then dispatch the impl op with the dict's
    /// sub-instances expanded into the callee's frame requirements.
    /// Equivalent to evaluating `apply_within(fn = spec_op_sym, args = …,
    /// requirements = [requirement_at_sort(…var_ref(__req_<spec>)…)])`
    /// directly against the original `Apply` NodeOccurrence (no IR
    /// rewrite). `proj_path` is empty for a direct require (read the slot
    /// as-is), non-empty when the spec is nested inside a direct
    /// requirement's tree-shaped value.
    fn start_apply_deferred(
        &mut self,
        spec_op_sym: Symbol,
        slot: usize,
        proj_path: &[usize],
        enclosing_sort: Option<Symbol>,
        // WI-822 LEG 1: the operation whose frame `slot` indexes. `slot` counts the
        // sort's dictionary chain FIRST and that operation's own `requires` after it,
        // so a sort alone cannot name a slot past the first half.
        enclosing_op: Option<Symbol>,
        // The slots the call filled for the SPEC operation's own requirements. The member
        // is chosen below, so the typer built them for the operation the call names.
        op_dicts: &[Option<TermId>],
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> Result<StepOutcome, EvalError> {
        // WI-861 (found by review) — WI-822 LEG 1 gave this path a SECOND chain owner and
        // the `enclosing_sort` demand stayed in front of BOTH, so an op-scoped
        // classification whose operation has no enclosing sort (a NAMESPACE-level
        // `operation … requires Spec[…]`, where `impl_parent_of_op` answers `None`) would
        // raise `Internal(… missing enclosing_sort)` for a value the `Some` arm never
        // reads. The demand belongs in the arm that reads it, and the OWNER rides out of
        // the match so the slot-range message names the chain it actually indexed rather
        // than always the sort.
        //
        // NOT DRIVEN, and said so rather than claimed: the namespace-level op-scoped
        // program was BUILT (`operation probe[PT](x: PT) … requires Desc[T = PT]` called
        // at a concrete carrier) and it RUNS — with one provider the goal resolves
        // `Unique` and never defers, and with two the call site's pinned carrier is
        // refused at load before any classification defers. So this is a correctness-
        // preserving relocation with no behaviour change on any path measured reachable;
        // the WI-857 precedent for that is its `debug_assert!(false)` on a branch counted
        // ZERO times across the suite.
        let (owner, caller_names) = match enclosing_op {
            Some(op) => (
                op,
                crate::kb::typing::op_dict_entries(&mut self.kb, op).names(&mut self.kb),
            ),
            None => {
                let encl = enclosing_sort.ok_or_else(|| {
                    EvalError::Internal(
                        "DeferToRequirement classification missing enclosing_sort".into(),
                    )
                })?;
                // No enclosing operation: the sort-level chain (proposal 066 §7).
                (
                    encl,
                    crate::kb::typing::provider_dict_entries(&mut self.kb, encl, None)
                        .names(&mut self.kb),
                )
            }
        };
        let name_sym = *caller_names.get(slot).ok_or_else(|| {
            EvalError::Internal(format!(
                "DeferToRequirement slot {slot} out of range for {} (chain len {})",
                self.kb.local_name_of(owner),
                caller_names.len()
            ))
        })?;
        let mut dispatching_dict = {
            let top = self.stack.top().ok_or_else(|| {
                EvalError::Internal("start_apply_deferred without a current frame".into())
            })?;
            // WI-822: NAME THE FRAME. The unbound-slot message used to say only
            // which `__req_*` name was missing, so the failure could not be
            // attributed to a caller without re-deriving it by hand — WI-822's
            // own investigation had to establish, by probe, that the frame at
            // fault was the value-directed-dispatched IMPL's (`WrapDesc.describe`),
            // not the op-scoped caller's (`Holder.probe`). The running op and its
            // requires-chain owner are both in hand here; print them.
            //
            // TICKET WI-1102 — THIS IS STILL AN `Internal`, AND FOR ONE POPULATION IT
            // SHOULD NOT BE. A concrete carrier that provides no `Eq` reaches here
            // through `List.contains`'s `requires Eq[T]`, and that is a PROGRAM
            // condition, not a compiler-invariant violation: it wants a LOAD refusal
            // naming the carrier sort and the missing provision. WI-1098 derives the
            // provision for every TOTAL composite and so removed the common case, but
            // three classes remain and all land here with this same text — a composite
            // with a parametric field, a carrier whose `eq` is dispatched from a
            // witness (the provision files under the WITNESS, not the carrier), and a
            // `Float` composite for which the requirement is UNSATISFIABLE. The carrier
            // is not reachable from this frame — only the spec is, via
            // `op_dict_entries`' `RequiresEntry.required_sort` — which is why WI-1102
            // puts the refusal at the CALL, at load, where the typer has both.
            find_requirement(&top.requirements, name_sym)
                .ok_or_else(|| {
                    // Built INSIDE the closure: this is the per-deferred-dispatch path,
                    // and the strings are read only on the error edge. (`running_op` was
                    // eager too; WI-869 moved both rather than adding a third.)
                    let running_op = self.kb.qualified_name_of(top.op);
                    // WI-869: the frame's ACTUAL slot names, because "not bound" alone
                    // cannot distinguish a frame built from a DIFFERENT chain — the shape
                    // a conditional provision introduces, where a producer bundled the
                    // sort's `requires` while the callee reads the dictionary chain —
                    // from a frame that was never given requirements at all. That is the
                    // distinction that located three of this ticket's four missed
                    // producers.
                    // 068 §2: with the caller's unknowns in the arguments, an absent slot
                    // is one their types would have decided — a read that waits.
                    if !self.bridge_unknowns.is_empty() {
                        return self.reads_unknown("a requirement its arguments' types decide");
                    }
                    let bound: Vec<&str> = top
                        .requirements
                        .iter()
                        .map(|(n, _)| self.kb.local_name_of(*n))
                        .collect();
                    EvalError::Internal(format!(
                        "DeferToRequirement: requirement param `{}` not bound in caller \
                         frame (running `{running_op}`, requires-chain owner `{}`; frame \
                         binds {:?})",
                        self.kb.local_name_of(name_sym),
                        self.kb.qualified_name_of(owner),
                        bound,
                    ))
                })?
                .clone()
        };
        // WI-239: descend into the direct requirement's bundled value for
        // a nested spec (`requirement_at_sort` semantics). A bounds check
        // before each projection keeps a producer/consumer mismatch a
        // clean `EvalError` rather than the arena's `project` panic.
        for &k in proj_path {
            // WI-857: through the shared owner, so this and the two
            // `requirement_at_sort` reductions cannot drift on either failure. The
            // `what` names the frame slot, which is what locates the read.
            let what = format!("requirement `{}`", self.kb.local_name_of(name_sym));
            dispatching_dict = self.project_requirement(&dispatching_dict, k, &what)?;
        }
        self.apply_through_dictionary(
            spec_op_sym,
            dispatching_dict,
            op_dicts,
            pos_args,
            named_args,
        )
    }

    /// Runtime path for `CallClass::OnInstance` (proposal 073 §2): a call on a value of an
    /// abstract type. The arguments are evaluated first, the receiver among them; the call's
    /// evidence for the operation's own `requires` is evaluated here, in the caller's frame.
    fn start_apply_on_instance(
        &mut self,
        spec_op: Symbol,
        abstract_sort: Symbol,
        member: Symbol,
        op_dicts: &[Option<TermId>],
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> Result<StepOutcome, EvalError> {
        let mut filled: SmallVec<[(Symbol, super::value::Dictionary); 2]> = SmallVec::new();
        if !op_dicts.is_empty() {
            self.push_op_scoped_slots(spec_op, spec_op, op_dicts, &mut filled)?;
        }
        let mut remaining: Vec<Rc<NodeOccurrence>> =
            pos_args.iter().chain(named_args.iter().map(|(_, a)| a)).cloned().collect();
        if remaining.is_empty() {
            return Err(EvalError::Internal(format!(
                "a call of `{}` on an instance has no arguments, so no receiver",
                self.kb.qualified_name_of(spec_op)
            )));
        }
        let first = remaining.remove(0);
        self.suspend_and_push(
            AwaitState::InstanceApplyArgs {
                spec_op,
                abstract_sort,
                member,
                buffered: Vec::new(),
                remaining,
                filled,
            },
            first,
        )
    }

    /// The call of `spec_op` on the instance its receiver is (073 §2). The abstract sort's own
    /// member for the call (`spec_op` itself, or the member the sort writes for another spec's
    /// operation — `Iterable.find` on a `Stream` is `Stream.find`) names the receiver; its
    /// pair's dictionary names the member that runs. That member is entered with the
    /// dictionary's frame, as any call through a dictionary is. A default body of the abstract
    /// sort keeps the receiver as the pair it is, every value typed at the sort being one; a
    /// provider's own member takes the carrier's value, and its result is converted to the type
    /// the call was typed at ([`crate::kb::typing::member_result_conversion`]).
    fn dispatch_on_instance(
        &mut self,
        spec_op: Symbol,
        abstract_sort: Symbol,
        // The abstract sort's member for the call, chosen where it was typed
        // (`CallClass::OnInstance`, WI-20261216-P0R3N).
        at_abstract: Symbol,
        mut args: Vec<Value>,
        filled: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<StepOutcome, EvalError> {
        // The receiver: the member's parameter at the abstract sort, or — where the sort
        // writes no member of a spec over a carrier parameter and the spec's own body answers
        // (`FiniteCollection.size`) — the operation's parameter at that carrier.
        let receiver = crate::kb::op_info::lookup_operation_info(&self.kb, at_abstract)
            .and_then(|info| {
                crate::kb::typing::self_receiver_param_index(&self.kb, &info.params, abstract_sort)
                    .or_else(|| {
                        let spec = crate::kb::typing::impl_parent_sort_of_op(&self.kb, at_abstract)?;
                        crate::kb::typing::receiver_param_index(&self.kb, &info.params, spec)
                    })
            })
            .ok_or_else(|| {
                EvalError::Internal(format!(
                    "`{}` of `{}` takes no parameter at the sort, so a call on an instance has \
                     no receiver",
                    self.kb.qualified_name_of(at_abstract),
                    self.kb.qualified_name_of(abstract_sort),
                ))
            })?;
        let held = args.get(receiver).ok_or_else(|| {
            EvalError::Internal(format!(
                "a call of `{}` on an instance passes no argument at its receiver",
                self.kb.qualified_name_of(at_abstract)
            ))
        })?;
        let (dict, carried) = self.expect_instance(held, abstract_sort)?;
        let target = self.dispatch_via_sort_ops_table(at_abstract, &dict)?;
        let mut requirements = self.expand_dispatching_dict(at_abstract, target, &dict)?;
        self.hand_spec_op_slots(spec_op, target, &filled, &mut requirements);
        self.note_dispatch(target);
        // A default body of a sort with abstract values — this sort's, or one its provision
        // goes through (`Peek.peek` on a `Holder` reaching `Mid.peek`) — reads its receiver as
        // the instance it is.
        let abstract_default = target == at_abstract
            || (self.cached_operation_body(target).is_some()
                && crate::kb::typing::impl_parent_sort_of_op(&self.kb, target)
                    .is_some_and(|s| crate::kb::typing::is_abstract_carrier_sort(&self.kb, s)));
        if abstract_default {
            return self.dispatch_resolved_operation(target, args, requirements);
        }
        args[receiver] = carried;
        // The conversion is decided where the provision is checked
        // (`check_member_result_at_instance`, a load refusal); read here once per pair.
        let key = (at_abstract, target);
        let conversion = match self.member_result_conversions.get(&key) {
            Some(c) => c.clone(),
            None => {
                let c = crate::kb::typing::member_result_conversion(&mut self.kb, at_abstract, target)
                    .map_err(|why| {
                        EvalError::Internal(format!(
                            "the result of `{}` for `{}`: {why}",
                            self.kb.qualified_name_of(target),
                            self.kb.qualified_name_of(at_abstract),
                        ))
                    })?;
                self.member_result_conversions.insert(key, c.clone());
                c
            }
        };
        if let Some(conversion) = conversion {
            self.suspend_and_push(
                AwaitState::Convert {
                    conversion,
                    node: None,
                    armed: false,
                    receiver: Some(dict),
                },
                crate::kb::node_occurrence::bottom_node(),
            )?;
        }
        self.dispatch_resolved_operation(target, args, requirements)
    }

    /// Runtime path for `CallClass::DeferToDictionary` (WI-20260929-6NMGQ): the call in a
    /// lambda's body at the type of its parameter, through the dictionary `dict` evaluates
    /// to in this frame — a slot an application of the lambda handed it, or the dictionary
    /// at the one type the parameter has.
    fn start_apply_through_dictionary(
        &mut self,
        spec_op_sym: Symbol,
        dict: TermId,
        op_dicts: &[Option<TermId>],
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> Result<StepOutcome, EvalError> {
        let dict_occ = crate::kb::node_occurrence::materialize_from_handle(&self.kb, dict);
        let dispatching_dict = self.eval_requirement_chain_node(&dict_occ)?;
        self.apply_through_dictionary(
            spec_op_sym,
            dispatching_dict,
            op_dicts,
            pos_args,
            named_args,
        )
    }

    /// The call of the spec operation `spec_op_sym` through `dispatching_dict`: the member
    /// the dictionary's provider answers it with, entered with the dictionary's
    /// sub-instances and the call's own op-scoped slots.
    fn apply_through_dictionary(
        &mut self,
        spec_op_sym: Symbol,
        dispatching_dict: super::value::Dictionary,
        op_dicts: &[Option<TermId>],
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> Result<StepOutcome, EvalError> {
        let target = self.dispatch_via_sort_ops_table(spec_op_sym, &dispatching_dict)?;
        let mut requirements =
            self.expand_dispatching_dict(spec_op_sym, target, &dispatching_dict)?;
        // Read in THIS (the caller's) frame, as every op-scoped slot is: a forwarded one
        // is a `var_ref` into the caller's own channel. Not read at all for a member that
        // states no requirement.
        if !op_dicts.is_empty()
            && (target == spec_op_sym
                || !crate::kb::typing::member_slots_at_spec_op(&mut self.kb, spec_op_sym, target)
                    .is_empty())
        {
            let mut filled: SmallVec<[(Symbol, super::value::Dictionary); 2]> = SmallVec::new();
            self.push_op_scoped_slots(spec_op_sym, spec_op_sym, op_dicts, &mut filled)?;
            self.hand_spec_op_slots(spec_op_sym, target, &filled, &mut requirements);
        }
        let pair_at = self
            .positions_to_pair(spec_op_sym, target)
            .map(|positions| Box::new((dispatching_dict, positions)));
        self.dispatch_apply_pairing(target, requirements, pos_args, named_args, pair_at, false)
    }

    /// Proposal 073 §2 — where `target`, reached through a dictionary for a call of `spec_op`,
    /// is a default body of a sort with abstract values, the parameters it reads as values of
    /// that sort whose argument the call made at another type (`Iterable.iterator(c: C)` reaching
    /// `Stream.iterator(s: Self)`): the call's dictionary is the instance they are. `None` where
    /// nothing is paired.
    pub(super) fn positions_to_pair(&mut self, spec_op: Symbol, target: Symbol) -> Option<SmallVec<[usize; 2]>> {
        if let Some(cached) = self.pair_positions.get(&(spec_op, target)) {
            return cached.clone();
        }
        let answer = (|| {
            let sort = crate::kb::typing::impl_parent_sort_of_op(&self.kb, target)?;
            if !crate::kb::typing::is_abstract_carrier_sort(&self.kb, sort) {
                return None;
            }
            self.cached_operation_body(target)?;
            let member = crate::kb::op_info::lookup_operation_info(&self.kb, target)?;
            let called = crate::kb::op_info::lookup_operation_info(&self.kb, spec_op)?;
            let sort = self.kb.canonical_sort_sym(sort);
            let head = |kb: &crate::kb::KnowledgeBase, ty: &Value| {
                crate::kb::typing::sort_functor_of_view(kb, ty)
                    .map(|h| kb.canonical_sort_sym(kb.type_arg_owner(h).unwrap_or(h)))
            };
            let positions: SmallVec<[usize; 2]> = member
                .params
                .iter()
                .enumerate()
                .filter(|(i, (_, ty))| {
                    head(&self.kb, ty) == Some(sort)
                        && !called.params.get(*i).is_some_and(|(_, cty)| {
                            head(&self.kb, cty).is_some_and(|h| {
                                crate::kb::typing::is_abstract_carrier_sort(&self.kb, h)
                            })
                        })
                })
                .map(|(i, _)| i)
                .collect();
            (!positions.is_empty()).then_some(positions)
        })();
        self.pair_positions.insert((spec_op, target), answer.clone());
        answer
    }

    /// The slots a call filled for a SPEC operation's own requirements, placed in the
    /// frame of the operation that answers it, under the names that operation reads
    /// them by.
    ///
    /// Where the member is chosen as the call runs, the call was stamped for the spec
    /// operation and `filled` is under that operation's slot names. A member states the
    /// same requirements under names of its own
    /// ([`crate::kb::typing::member_slots_at_spec_op`]), and reads only those: a slot it
    /// has no requirement for is not placed. Where the spec operation's own body answers,
    /// the names are its own already.
    ///
    /// What the call said for a slot stands: no route fills one from the argument values.
    fn hand_spec_op_slots(
        &mut self,
        spec_op: Symbol,
        target: Symbol,
        filled: &[(Symbol, super::value::Dictionary)],
        out: &mut SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) {
        if filled.is_empty() {
            return;
        }
        if target == spec_op {
            out.extend(filled.iter().cloned());
            return;
        }
        let slots = crate::kb::typing::member_slots_at_spec_op(&mut self.kb, spec_op, target);
        for (ours, theirs) in slots.iter() {
            if let Some((_, dict)) = filled.iter().rev().find(|(n, _)| n == theirs) {
                out.push((*ours, dict.clone()));
            }
        }
    }

    /// WI-20261217-R4G9V — kernel-language §5.1: `Cmp provides Rel[T = T, rel = Cmp.above]`
    /// holds at `Pt` because `Pt` provides `Cmp`, and `rel` there is the call `Cmp.above(a, b)`
    /// at `Pt`. So a dispatch through `Rel`'s dictionary at `Pt` that lands on `Cmp.above`, an
    /// operation of the provider, runs on `Pt`'s `Cmp`, which the dictionary carries
    /// (`DictLayout::provider_instance_slot`): that instance. `None` for every other dispatch.
    ///
    /// `Cmp.above` itself, and not a member of `Pt`'s that the instance would choose: a `Pt`
    /// writing its own `above` is refused at load until WI-20261216-P0R3N chooses it where the
    /// dictionary is built (`typing::check_members_a_spec_provision_passes_over`).
    fn through_provider_instance(
        &mut self,
        dispatched_from: Symbol,
        target: Symbol,
        dict: &super::value::Dictionary,
    ) -> Result<Option<super::value::Dictionary>, EvalError> {
        let provider = dict.impl_sort();
        let Some(owner) = crate::kb::typing::impl_parent_of_op(&self.kb, target) else {
            return Ok(None);
        };
        if self.kb.canonical_sort_sym(owner) != self.kb.canonical_sort_sym(provider) {
            return Ok(None);
        }
        // An operation of the spec itself, not a member of one of its provisions' `where`
        // blocks: such a member runs in its provision's own frame, which holds the provision's
        // conditions — `Mark.tag` of `Mark provides Tag[T = T] :- Mark[T = T] where …` reads
        // `Mark[T]` there (`wi_dnx0e_…::a_condition_naming_its_own_sort_at_its_own_parameter_
        // is_that_sort_there`, MEASURED: entered through the instance it read a frame it does
        // not have).
        if crate::kb::typing::op_owner_provision(&self.kb, target).is_some() {
            return Ok(None);
        }
        let spec =
            crate::kb::typing::dispatch_spec_of_op(&self.kb, dispatched_from).or_provider(provider);
        let layout = crate::kb::typing::dict_layout(&mut self.kb, spec, provider, None);
        let Some(i) = layout.provider_instance_slot(&mut self.kb) else {
            return Ok(None);
        };
        let instance = dict.sub(i).ok_or_else(|| {
            EvalError::Internal(format!(
                "deferred dispatch frame-push: the dictionary ({}) has no slot {i} for the \
                 instance `{}` runs on",
                layout.describe(&self.kb),
                self.kb.qualified_name_of(target),
            ))
        })?;
        Ok(Some(instance))
    }

    /// Build the callee's `frame.requirements` from a resolved dispatching
    /// dict: `__req_self` plus the slice of sub-instances the TARGET's own parent
    /// sort reads, keyed by that sort's synthesized `__req_<spec>` chain names.
    /// Mirrors `start_apply_within`'s names-model expansion.
    ///
    /// WI-857 — `dispatched_from` is the op the CALL named, before
    /// `dispatch_via_sort_ops_table` picked `target`. Its parent sort is the dict's
    /// SPEC (for a spec-op dispatch) or the frame owner itself (for a WI-415
    /// parent-bundle dict, where the two coincide), which together with the dict's
    /// own functor — the PROVIDER — determines the layout
    /// ([`crate::kb::typing::DictLayout`]). The frame then gets exactly the half
    /// `target`'s parent owns: the spec half when dispatch landed on the spec's own
    /// op (no impl member), the provider half when it landed on the provider's. This
    /// pair used to be read as ONE chain — the target's parent's — which agreed with
    /// what the producer bundled only when the provider was a chain-free witness.
    pub(super) fn expand_dispatching_dict(
        &mut self,
        dispatched_from: Symbol,
        target: Symbol,
        dict: &super::value::Dictionary,
    ) -> Result<SmallVec<[(Symbol, super::value::Dictionary); 2]>, EvalError> {
        let provider = dict.impl_sort();
        // A tuple's dictionary holds one sub-dictionary per component, however many the tuple
        // has, and its member reads them off the dictionary itself.
        if self.kb.is_named_tuple_sort(provider) {
            return Ok(smallvec::smallvec![(self.fields.req_self, dict.clone())]);
        }
        // WI-866 — the dictionary's SPEC, DECIDED. The `impl_parent_of_op(..)
        // .unwrap_or(provider)` this replaced folded three answers into one, and the
        // comment over it named the one shape that never reached it: a NAMESPACE-level
        // `dispatched_from` resolves, so it arrived as `Some(namespace)` and a
        // namespace was named as a dictionary's spec — harmless arithmetically (it
        // declares no `requires`, so the half counts 0 and every slice lands where the
        // one-list reading puts it) and wrong in `DictLayout::describe`, which is the
        // one thing a reader has when the arity guard below fires.
        //
        // BOTH SPEC-LESS SHAPES STILL TAKE THE ONE-LIST READING, including the one the
        // ticket expected to raise. See [`DispatchSpec::UnresolvableParent`]: it is the
        // WI-234 Model 1 dispatch form, not an inconsistent KB, and it cannot be told
        // from one HERE. What tells them apart is downstream and already loud — a spec
        // that really did contribute a half makes the dictionary longer than this
        // layout counts, which is the `arity != layout.arity()` raise immediately
        // below; and a frame owner this layout says nothing about is the `slots_for`
        // raise after it. The collapse itself has ONE owner
        // ([`DispatchSpec::or_provider`]), so this site and the value-directed one
        // cannot drift on it.
        let spec =
            crate::kb::typing::dispatch_spec_of_op(&self.kb, dispatched_from).or_provider(provider);
        // Proposal 066 §7: a parent bundle (spec == provider) is the TARGET's frame, laid
        // out for the provision the target is a member of.
        let self_provision = crate::kb::typing::op_owner_provision(&self.kb, target);
        let layout = crate::kb::typing::dict_layout(&mut self.kb, spec, provider, self_provision);
        let arity = dict.arity();
        if arity != layout.arity() {
            return Err(EvalError::Internal(format!(
                "deferred dispatch frame-push: dispatching dict for {} has \
                 arity {arity} but its requires chain wants {}",
                self.kb.qualified_name_of(target),
                layout.describe(&self.kb),
            )));
        }
        let mut reqs: SmallVec<[(Symbol, super::value::Dictionary); 2]> =
            SmallVec::with_capacity(arity + 1);
        reqs.push((self.fields.req_self, dict.clone()));
        let Some(owner) = crate::kb::typing::impl_parent_of_op(&self.kb, target) else {
            // A target with NO owner to read a chain from — `__req_self` alone.
            //
            // WI-866: and a NAMESPACE-level target is not what reaches here, though
            // this comment used to say so — the same misattribution the `DictLayout`
            // derivation 30 lines up was carrying, and measured false by
            // `wi866_dispatch_spec_of_op_answers_by_shape`: a namespace RESOLVES, so
            // `impl_parent_of_op` answers `Some(<the namespace>)` for it and the arm
            // that actually covers it is `names.is_empty()` below, where a namespace's
            // empty chain names no slots. What reaches HERE is a dot-less canonical
            // name (a `_global` operation) or a dotted one whose parent segment
            // resolves to nothing — [`crate::kb::typing::DispatchSpec`]'s `NoSpec` and
            // `UnresolvableParent`, the same two shapes, asked of the TARGET rather
            // than of the op the call named.
            return Ok(reqs);
        };
        // WI-20261217-R4G9V — a member of the PROVIDER, where the provider is a spec whose
        // provision holds only where it does (`Cmp provides Rel[T = T, rel = Cmp.above]`, held
        // at `Pt` under `Cmp[T = Pt]`, kernel-language §5.1): it runs on the carrier's own
        // instance of that spec, which the dictionary carries — `__req_self` is `Pt`'s `Cmp`, so
        // `Cmp.above`'s call of `Cmp.cmp` reaches `Pt.cmp`. It was entered with `Rel`'s.
        if let Some(instance) = self.through_provider_instance(dispatched_from, target, dict)? {
            return self.expand_dispatching_dict(target, target, &instance);
        }
        // WI-20261217-R4G9V — an operation of a THIRD SPEC the provision binds runs on that
        // spec's instance at the provision's types, which the dictionary carries
        // (`BoundMemberKind::SpecOperation`): `Pt`'s `Rel` dictionary, from `Cmp provides
        // Rel[T = T, rel = Cmp.above]`, holds `Cmp[T = Pt]`'s. Its frame is then that of a
        // dispatch of the member through that dictionary — `__req_self` is `Cmp`'s, so the
        // member's call of `Cmp.cmp` reaches `Pt.cmp`. It was entered with `Rel`'s.
        if layout.slots_for(&self.kb, owner).is_none() {
            if let Some(crate::kb::typing::BoundMemberFrame::Instance(i)) =
                layout.bound_member_slots(&mut self.kb, target)
            {
                let instance = dict.sub(i).ok_or_else(|| {
                    EvalError::Internal(format!(
                        "deferred dispatch frame-push: the dictionary ({}) has no slot {i} for \
                         the instance `{}` runs on",
                        layout.describe(&self.kb),
                        self.kb.qualified_name_of(target),
                    ))
                })?;
                return self.expand_dispatching_dict(target, target, &instance);
            }
        }
        // Proposal 066 §7: the target's OWN frame — its sort's chain under its provision.
        let names =
            crate::kb::typing::op_owner_dict_entries(&mut self.kb, target).names(&mut self.kb);
        let at: Vec<usize> = match layout.slots_for(&self.kb, owner) {
            // The slice IS `owner`'s own chain, so its length is `synth_req_names(owner)`'s
            // by construction — unless `owner` and the layout's spec/provider are two
            // interned copies of one sort whose `SortRequiresInfo` differs, which
            // `same_sort_canonical` would bridge for identity while the two chain reads
            // disagreed. Checked rather than `debug_assert`ed because the alternative is
            // a frame silently short of the slots its body reads.
            //
            // AT LEAST, not exactly (proposal 066 §7): a dispatch through a provision lays
            // the provider half out for that provision, and a target written outside every
            // block reads only its sort-level PREFIX — whose names every chain of the
            // carrier shares, so binding the first `names.len()` slots is exact for it.
            Some(slots) => {
                if slots.len() < names.len() {
                    return Err(EvalError::Internal(format!(
                        "deferred dispatch frame-push: `{}` reads {} requirement slot(s) but \
                         the dictionary layout gives it {} ({})",
                        self.kb.qualified_name_of(owner),
                        names.len(),
                        slots.len(),
                        layout.describe(&self.kb),
                    )));
                }
                slots.take(names.len()).collect()
            }
            // `resolve_op_target` can land on a THIRD sort — a same-short-name
            // default the provider merely inherits, or an instance-fact binding
            // whose target lives in another sort. The dictionary of a provision that
            // binds the member carries its frame, built at load where the provision's
            // dictionary is (`bound_member_requirements_of_row`); for any other such owner
            // it carries nothing: fine when it declares no `requires`, and a loud
            // internal error when it does, rather than a frame silently short of
            // the slots its body reads.
            None if names.is_empty() => return Ok(reqs),
            None => match layout.bound_member_slots(&mut self.kb, target) {
                Some(crate::kb::typing::BoundMemberFrame::Chain(at)) if at.len() == names.len() => at,
                _ => {
                    return Err(EvalError::Internal(format!(
                        "deferred dispatch frame-push: dispatch of `{}` landed on `{}`, whose \
                         parent `{}` is neither the spec nor the provider of the dictionary \
                         ({}), so its {} requirement slot(s) cannot be filled",
                        self.kb.qualified_name_of(dispatched_from),
                        self.kb.qualified_name_of(target),
                        self.kb.qualified_name_of(owner),
                        layout.describe(&self.kb),
                        names.len(),
                    )))
                }
            },
        };
        for (name, i) in names.iter().zip(at) {
            reqs.push((
                *name,
                dict.sub(i).ok_or_else(|| {
                    EvalError::Internal(format!(
                        "deferred dispatch frame-push: the dictionary for `{}` has no slot {i}",
                        self.kb.qualified_name_of(owner),
                    ))
                })?,
            ));
        }
        self.push_spec_body_slots(target, dict, &layout, &mut reqs)?;
        Ok(reqs)
    }

    /// The slots of a body written in a spec, entered through a dictionary of a provider that
    /// takes it: what the provision owes for the body's `requires`, built from the provision
    /// (`kb::typing::spec_body_supply`) and read out of the dictionary's provider half where the
    /// provision's own frame answers it. Nothing is read off the call's arguments (proposal 073
    /// §6.3): `PartialOrd.gt` entered through `Point`'s dictionary runs on `WeakOrd[T = Point]`.
    fn push_spec_body_slots(
        &mut self,
        target: Symbol,
        dict: &super::value::Dictionary,
        layout: &crate::kb::typing::DictLayout,
        reqs: &mut SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<(), EvalError> {
        use crate::kb::typing::SpecBodySupply;
        let takes = match self.spec_body_ops.get(&target) {
            Some(takes) => *takes,
            None => {
                let takes =
                    crate::kb::typing::spec_body_requires_are_the_provisions(&mut self.kb, target);
                self.spec_body_ops.insert(target, takes);
                takes
            }
        };
        if !takes {
            return Ok(());
        }
        let provider = dict.impl_sort();
        let slots = match crate::kb::typing::spec_body_supply(&mut self.kb, target, provider) {
            SpecBodySupply::Nothing => return Ok(()),
            SpecBodySupply::Slots(slots) => slots,
            SpecBodySupply::Refused(why) => return Err(EvalError::Internal(why)),
        };
        let Some(base) = layout.slots_for(&self.kb, provider).map(|r| r.start) else {
            return Err(EvalError::Internal(format!(
                "`{}` entered through a dictionary of `{}` with no provider half ({})",
                self.kb.qualified_name_of(target),
                self.kb.qualified_name_of(provider),
                layout.describe(&self.kb),
            )));
        };
        for (name, tree) in &slots {
            let built = self.dictionary_of_tree_in(tree, dict, base).ok_or_else(|| {
                EvalError::Internal(format!(
                    "`{}` entered through a dictionary of `{}`: its slot `{}` names a slot the \
                     dictionary does not hold ({})",
                    self.kb.qualified_name_of(target),
                    self.kb.qualified_name_of(provider),
                    self.kb.local_name_of(*name),
                    layout.describe(&self.kb),
                ))
            })?;
            reqs.push((*name, built));
        }
        Ok(())
    }

    /// A resolved tree as a dictionary, a `FromScope` leaf read out of `dict` at slot `base +`
    /// its index, then down its projection.
    fn dictionary_of_tree_in(
        &mut self,
        tree: &crate::kb::typing::ResolvedRequiresNode,
        dict: &super::value::Dictionary,
        base: usize,
    ) -> Option<super::value::Dictionary> {
        use crate::kb::typing::ResolvedRequiresNode;
        match tree {
            ResolvedRequiresNode::FromScope {
                scope_index,
                projection,
                ..
            } => {
                let mut d = dict.sub(base + scope_index)?;
                for &k in projection {
                    d = d.sub(k)?;
                }
                Some(d)
            }
            ResolvedRequiresNode::Leaf { impl_sort, .. } => {
                let at = crate::kb::typing::dictionary_application_view(&mut self.kb, tree);
                let ops = crate::kb::typing::dictionary_operations(&self.kb, *impl_sort, tree.spec_sort(), at).ok()?;
                super::value::Dictionary::build_at(&self.kb, *impl_sort, Vec::new(), None, at, ops)
            }
            ResolvedRequiresNode::Conditional {
                impl_sort,
                sub_resolutions,
                labels,
                ..
            } => {
                let subs = sub_resolutions
                    .iter()
                    .map(|s| self.dictionary_of_tree_in(s, dict, base))
                    .collect::<Option<Vec<_>>>()?;
                let at = crate::kb::typing::dictionary_application_view(&mut self.kb, tree);
                let ops = crate::kb::typing::dictionary_operations(&self.kb, *impl_sort, tree.spec_sort(), at).ok()?;
                super::value::Dictionary::build_at(&self.kb, *impl_sort, subs, labels.as_deref(), at, ops)
            }
        }
    }

    /// Suspend the current frame with `ApplyWithinArgs` (or dispatch
    /// immediately when there are no args) given a pre-built requirements
    /// channel. Shared tail of every code path that needs the
    /// requirements-passing variant of `start_apply`.
    fn dispatch_apply_with_requirements(
        &mut self,
        target: Symbol,
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> Result<StepOutcome, EvalError> {
        self.dispatch_apply_pairing(target, requirements, pos_args, named_args, None, false)
    }

    /// [`Self::dispatch_apply_with_requirements`] with the argument positions `pair_at` names
    /// paired with its dictionary before the call (073 §2).
    fn dispatch_apply_pairing(
        &mut self,
        target: Symbol,
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        pair_at: Option<Box<(super::value::Dictionary, SmallVec<[usize; 2]>)>>,
        // An equality call whose class says the law answers identical operands
        // ([`AwaitState::ApplyWithinArgs`]).
        law: bool,
    ) -> Result<StepOutcome, EvalError> {
        let total_args = pos_args.len() + named_args.len();
        if total_args == 0 {
            return self.dispatch_call_with_requirements(target, Vec::new(), requirements);
        }
        let mut remaining: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(total_args);
        for a in pos_args.iter() {
            remaining.push(a.clone());
        }
        for (_, a) in named_args.iter() {
            remaining.push(a.clone());
        }
        let first = remaining.remove(0);
        self.suspend_and_push(
            AwaitState::ApplyWithinArgs {
                target,
                buffered: Vec::new(),
                remaining,
                requirements,
                pair_at,
                law,
            },
            first,
        )
    }

    fn start_constructor(
        &mut self,
        name: Symbol,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> Result<StepOutcome, EvalError> {
        let is_tuple_literal = Some(name) == self.reflect.tuple_literal;
        let mut remaining: Vec<(Option<Symbol>, Rc<NodeOccurrence>)> =
            Vec::with_capacity(pos_args.len() + named_args.len());
        for a in pos_args.iter() {
            remaining.push((None, a.clone()));
        }
        for (n, a) in named_args.iter() {
            remaining.push((Some(*n), a.clone()));
        }

        if remaining.is_empty() {
            return self.finish_constructor(name, is_tuple_literal, Vec::new(), Vec::new());
        }

        let (first_name, first_expr) = remaining.remove(0);
        let placeholder = first_expr.clone();
        let top = self
            .stack
            .top_mut()
            .ok_or_else(|| EvalError::Internal("start_constructor with no parent".into()))?;
        top.awaiting = Some(AwaitState::ConstructorArgs {
            ctor_sym: name,
            is_tuple_literal,
            buffered_pos: Vec::new().into(),
            buffered_named: Vec::new().into(),
            // Prepend the currently-in-flight name so the delivery logic
            // knows which slot to place the next value into.
            remaining: std::iter::once((first_name, placeholder))
                .chain(remaining.into_iter())
                .collect(),
        });
        let ctx = self.stack.top().unwrap().child_context();
        self.stack.push(child_frame(ctx, first_expr))?;
        Ok(StepOutcome::Continue)
    }

    /// Suspend the top frame with the given await state and push a child
    /// frame for the sub-expression.
    fn suspend_and_push(
        &mut self,
        state: AwaitState,
        child_expr: Rc<NodeOccurrence>,
    ) -> Result<StepOutcome, EvalError> {
        let top = self
            .stack
            .top_mut()
            .ok_or_else(|| EvalError::Internal("suspend_and_push with no parent".into()))?;
        top.awaiting = Some(state);
        let ctx = self.stack.top().unwrap().child_context();
        self.stack.push(child_frame(ctx, child_expr))?;
        Ok(StepOutcome::Continue)
    }

    // ── Dispatch and delivery ──────────────────────────────────

    fn dispatch_call(
        &mut self,
        target: Symbol,
        arg_values: Vec<Value>,
    ) -> Result<StepOutcome, EvalError> {
        self.dispatch_call_with_requirements(target, arg_values, SmallVec::new())
    }

    /// Records each dispatch into the recent-dispatch ring (for the
    /// `StepsExhausted` diagnostic) before delegating to the inner dispatch.
    /// The runaway guard itself is `step_cap`, enforced by the `run()`
    /// trampoline — the dispatch value-cascade is iterative, so a
    /// self-redispatching op ticks `step_cap` like any other loop; this
    /// wrapper only feeds the ring that names the looping ops on exhaustion.
    fn dispatch_call_with_requirements(
        &mut self,
        target: Symbol,
        arg_values: Vec<Value>,
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<StepOutcome, EvalError> {
        self.note_dispatch(target);
        self.dispatch_call_with_requirements_inner(target, arg_values, requirements)
    }

    /// Push `target` onto the bounded recent-dispatch ring (newest at the
    /// back). Skipped entirely when no `step_cap` is set — the ring's only
    /// reader is `StepsExhausted`, which cannot fire without a cap, so the
    /// per-dispatch bookkeeping would be pure waste on the uncapped hot path.
    fn note_dispatch(&mut self, target: Symbol) {
        if self.config.step_cap.is_none() {
            return;
        }
        const RING: usize = 32;
        if self.recent_dispatches.len() == RING {
            self.recent_dispatches.pop_front();
        }
        self.recent_dispatches.push_back(target);
    }

    /// The recent-dispatch ring as qualified operation names, oldest-first —
    /// surfaced in `StepsExhausted` so the looping source is easy to locate
    /// (a loop repeats its operations, so they fill the ring).
    fn recent_dispatch_chain(&self) -> Vec<String> {
        self.recent_dispatches
            .iter()
            .map(|s| self.kb.qualified_name_of(*s).to_string())
            .collect()
    }

    /// Dispatch a call whose `target` is a source-level NAME — so a local holding
    /// a callable (a lambda; a WI-275 eta'd operation reference) may shadow the
    /// operation of that name, and wins. That shadowing is the whole point here,
    /// and it is why this entry is distinct from `dispatch_resolved_operation`:
    /// a *name* is subject to scope, an already-resolved operation Symbol is not
    /// (WI-455). A name the loader resolved to a declaration is that declaration
    /// ([`names_a_declaration`]); a local shadows it under its binder's own symbol.
    fn dispatch_call_with_requirements_inner(
        &mut self,
        target: Symbol,
        arg_values: Vec<Value>,
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<StepOutcome, EvalError> {
        // 0. Proposal 027.4 — THE REIFY BOUNDARY, ABOVE the lookup below, because
        //    that lookup matches by SHORT NAME (`find_local`). Without this a local
        //    or parameter merely NAMED `reify` and holding a callable captures a
        //    qualified `Error.reify(...)` call and the boundary is never installed
        //    — the WI-455 name-capture class, and here it is a soundness hole
        //    rather than a wrong answer: MEASURED, the raise then escapes an
        //    operation the typer certified effect-free, because the DISCHARGE was
        //    granted on the resolved signature while the CALL went elsewhere.
        //    (`dispatch_resolved_operation` keeps its own copy of this test — that
        //    is the arm an `OpRef` denoting `reify` and a host call arrive at, which
        //    never pass through here.)
        if Some(target) == self.error_layer.as_ref().map(|l| l.reify) {
            return self.enter_reify_boundary(&arg_values, &requirements);
        }

        // 1. Local binding to target — a closure, or (WI-275) an eta'd
        //    operation reference. Clone out the callable value (a handle/Symbol
        //    copy) so the `self.stack` borrow is released before dispatch.
        let target_name = self.kb.local_name_of(target).to_string();
        let local_callable = {
            let top = self
                .stack
                .top()
                .ok_or_else(|| EvalError::Internal("dispatch_call with no parent".into()))?;
            // A name the loader resolved to a declaration is not a local's
            // ([`names_a_declaration`]): a local that shadows it is its own binder there.
            let local = if names_a_declaration(&self.kb, target) {
                None
            } else {
                find_local(&self.kb, &top.locals, &target_name)
            };
            // 068 §2: a call THROUGH a local that holds one of the caller's unknowns reads it.
            if local.is_some_and(|v| self.is_unknown(v)) {
                return Err(self.reads_unknown("a call through a function value"));
            }
            local.and_then(|v| match v {
                Value::Closure(_) | Value::OpRef { .. } => Some(v.clone()),
                // WI-20260903-FC2X4 — …AND A LAMBDA THE RESOLVER PROVED, which rides on
                // the OCCURRENCE carrier. See [`Self::closure_of_applied_lambda_node`].
                Value::Node(o) if occurrence_is_lambda(o) => Some(v.clone()),
                // …and an operation's name a rule passed as data
                // ([`Self::op_ref_of_applied_name`]).
                _ if applied_operation_name(&self.kb, v).is_some() => Some(v.clone()),
                _ => None,
            })
        };
        // WI-20260903-FC2X4 — a `Value::Node(Expr::Lambda)` local becomes a closure HERE,
        // where it is being APPLIED, and nowhere earlier; an operation's name becomes its
        // `OpRef` here too. See the methods' docs.
        let local_callable = match local_callable {
            Some(v @ (Value::Closure(_) | Value::OpRef { .. })) => Some(v),
            Some(v) => Some(self.callable_of_applied_value(&v)?),
            None => None,
        };
        if let Some(callable) = local_callable {
            return self.apply_callable_value(callable, arg_values, requirements);
        }

        self.dispatch_resolved_operation(target, arg_values, requirements)
    }

    /// Apply a CALLABLE VALUE — a closure or an `OpRef` — to `args`.
    ///
    /// Two callers, and they reach a callable by different routes: a name that
    /// a LOCAL binds to one ([`Self::dispatch_call_with_requirements_inner`], an
    /// ordinary HOF's `f(x)`), and an ARGUMENT that is one
    /// ([`Self::enter_reify_boundary`], where the thunk arrives as a value and
    /// no name binds it). Shared so the `OpRef` half — eta spread, captured
    /// dictionary, op-scoped slots — is not written twice and cannot drift.
    ///
    /// Both arms ENTER A FRAME by replacing the top one (TCO), so the caller
    /// must have made the frame it wants replaced the top of the stack.
    fn apply_callable_value(
        &mut self,
        callable: Value,
        args: Vec<Value>,
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<StepOutcome, EvalError> {
        match callable {
            Value::Closure(handle) => {
                // A closure runs with the requirements captured where it was built (the
                // HO-call exception, `docs/design/operation-call-model.md` §"Closures"),
                // and with those this application hands it under the slots of its
                // quantified type's context (WI-20260929-6NMGQ, `ho_apply_within`).
                // Nothing else hands a closure any.
                self.enter_closure(handle, args, requirements)
            }
            Value::OpRef {
                op,
                dict,
                named,
                spread_labels,
                op_reqs,
            } => {
                // WI-275: applying an eta'd operation reference dispatches to the
                // operation itself, spreading a single tuple argument across its
                // parameters (`cmp((x, y))` ⇒ `op(x, y)`) — the runtime mirror of
                // the typer's `Function[(A, B), R]` ⇒ `op(a, b)` eta convention.
                let spread = self.spread_eta_args(op, args, spread_labels.as_deref())?;
                // WI-420: a `requires`-carrying op captured its dispatching dict
                // at mint (evaluated in the eta-site frame). Install THAT into
                // the callee frame — not the caller's (empty / wrong-scope)
                // requirements. A dict-less OpRef (requires-free, or a same-sort
                // eta that inherits) forwards the caller's requirements.
                let (op, mut requirements) = match dict {
                    Some(d) => {
                        drop(requirements);
                        // WI-857: `op` is the RESOLVED target; the op the call NAMED
                        // is `named` when the minter recorded a different one
                        // (`Dictionary.resolveOp`), else `op` itself (an eta, whose
                        // captured dict is its own parent's bundle — WI-420).
                        // Proposal 073 §3 — an eta of a spec operation in a body run at
                        // an instance (`via(rank, x)` in `Sp`'s default `ranked`) runs
                        // the member that instance's dictionary names, as a call
                        // through the dictionary does.
                        let target = match named {
                            Some(_) => op,
                            None => self.dispatch_via_sort_ops_table(op, &d)?,
                        };
                        let requirements =
                            self.expand_dispatching_dict(named.unwrap_or(op), target, &d)?;
                        (target, requirements)
                    }
                    None => (op, requirements),
                };
                // WI-1091: the OPERATION's own slots ride BESIDE the sort half — the
                // eta captured them at mint in its own frame, and this is where they
                // enter the callee's. Named entries, so they neither depend on nor
                // disturb the sort half's layout-indexed positions.
                self.push_captured_op_scoped_slots(op, op_reqs.as_deref(), &mut requirements)?;
                // WI-455: an `OpRef` DENOTES the operation `op`. It is an already-
                // resolved reference, not a name to be looked up again — so go
                // straight to resolved dispatch, bypassing the shadowing lookup
                // above. Re-entering that lookup would re-resolve `op`'s SHORT NAME
                // against the caller's locals (this frame is still on top — an
                // OpRef hop pushes nothing), letting a caller-local that merely
                // SHARES `op`'s name hijack the call: `apply_it(f, double)` called
                // as `apply_it(double, triple)` ran `triple`, a silent wrong answer.
                // Two such locals pointing at each other made it worse — an
                // unbounded redispatch chain that grew on the host Rust stack,
                // where no `step_cap` could see it, until the process aborted.
                // Resolving here settles both: one hop, and no chain to grow.
                //
                // Note `op` explicitly: going straight to resolved dispatch skips
                // the `dispatch_call_with_requirements` wrapper, and with it the
                // ring that names the ops in `StepsExhausted`. Without this, an op
                // reached through an OpRef (i.e. every HOF call) would be invisible
                // to the one diagnostic that locates a runaway loop. The `_inner`
                // tail needs no such call — the wrapper already noted its target.
                self.note_dispatch(op);
                self.dispatch_resolved_operation(op, spread, requirements)
            }
            // LOUD, not a fall-through. `dispatch_call_with_requirements_inner`
            // pre-filters its local to the two callable carriers, so this is
            // unreachable from there; `enter_reify_boundary` hands over an
            // ARGUMENT, where a non-callable is a real (if typer-refused)
            // possibility and must say so rather than evaluate to nothing.
            other => Err(EvalError::TypeMismatch {
                expected: "a callable value (a lambda or an operation reference)",
                got: other.type_name().to_string(),
            }),
        }
    }

    /// Dispatch to an operation Symbol that is already RESOLVED — one no local
    /// may shadow. Two callers: the tail of `dispatch_call_with_requirements_inner`
    /// (a source-level name that no local shadowed) and its `OpRef` arm (a
    /// first-class reference that denotes its operation outright).
    ///
    /// INVARIANT (WI-455): this must never re-enter `dispatch_call*`. Every arm
    /// either delivers a value (builtin, eq-bridge) or enters a frame
    /// (`enter_operation`), so one dispatch costs O(1) host stack and cannot chain.
    /// Keep it so. A redispatch added here would grow the NATIVE stack — the one
    /// place `step_cap` cannot see, because ticking it requires returning to
    /// `run()` — and a cycle would abort the process rather than raise.
    fn dispatch_resolved_operation(
        &mut self,
        target: Symbol,
        arg_values: Vec<Value>,
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<StepOutcome, EvalError> {
        // 1b. Proposal 027.4 — THE REIFY BOUNDARY, ahead of every other route
        // because `Error.reify` is none of them: it has no body (the prelude
        // declares it and stops) and it cannot be a builtin, `BuiltinFn` being
        // `Fn(&mut Interpreter, &[Value]) -> Result<Value, EvalError>` — it
        // returns a VALUE and has no way to enter a closure. Re-entering `run()`
        // from a builtin is what 047 §4 rejects for a HANDLER. (It is no longer
        // UNSAFE: since WI-20260913-2858G `deliver` stops at the run's floor, which is
        // what lets a host function call back into anthill at all.)
        //
        // Keyed by SYMBOL, resolved once at construction (WI-897: an operation's
        // meaning is its symbol, never its name), so this costs one
        // `Option<Symbol>` comparison per dispatch.
        if Some(target) == self.error_layer.as_ref().map(|l| l.reify) {
            return self.enter_reify_boundary(&arg_values, &requirements);
        }

        // The `eq` of a carrier that provides `Eq`, entered on identical operands: equal by the
        // law `eq_refl`, and not asked (kernel-language.md §8.3) — as the resolver's semantic
        // equality answers before it reaches the member. Read off the member alone: a member
        // with type parameters of its own keeps the law only at an equality call, whose class
        // carries it to where the operands are in ([`Self::equality_call_law`]).
        if self.equal_by_the_law_at(target, &arg_values, false) {
            return Ok(StepOutcome::Deliver(Value::Bool(true)));
        }

        // 1c. WI-20260921-R10KC — A SPEC DEFAULT BODY REACHES ITS OWN SPEC'S MEMBERS
        // THROUGH THE DICTIONARY IT WAS ENTERED WITH. See
        // [`Self::spec_instance_for_sibling_call`].
        //
        // ABOVE THE BUILTIN ARM, not below it, and that placement is load-bearing (found
        // by /code-review): step 2 seeds `builtin_dispatch_dict` from THIS channel and
        // returns, so a sibling that happens to be HOST-backed rather than body-backed
        // would otherwise reach its builtin with the dictionary unset — and for a nullary
        // one like `TypeValue.type_value()` the dictionary is its whole answer (WI-HXGXF).
        // One source construct must not behave two ways on that distinction.
        let requirements = self.spec_instance_for_sibling_call(target, &arg_values, requirements)?;

        // 2. Registered Rust builtin?
        if let Some(builtin) = self.builtins.get(&target).cloned() {
            // WI-20260919-HXGXF — HAND THE BUILTIN ITS DISPATCHING DICTIONARY. A builtin
            // gets no `Frame`, so the `requirements` `expand_dispatching_dict` just built
            // for it would otherwise be dropped here. `TypeValue.type_value[X]()` takes no
            // argument and its whole answer lives in that dictionary. Saved and RESTORED, not
            // assigned: a builtin may call back into anthill, and the dispatch that
            // returns must see its own again.
            let saved_dict = self.builtin_dispatch_dict.take();
            self.builtin_dispatch_dict =
                find_requirement(&requirements, self.fields.req_self).cloned();
            // And the whole channel, for a host function that raises (proposal 071 §1.3).
            let result = if self.profiling {
                let t0 = std::time::Instant::now();
                let r = self.call_host(target, &builtin, &arg_values, requirements);
                let dt = t0.elapsed().as_nanos();
                BUILTIN_PROF.with(|p| {
                    let mut m = p.borrow_mut();
                    let e = m.entry(target).or_insert((0, 0));
                    e.0 += 1;
                    e.1 += dt;
                });
                r
            } else {
                self.call_host(target, &builtin, &arg_values, requirements)
            };
            self.builtin_dispatch_dict = saved_dict;
            return Ok(StepOutcome::Deliver(result?));
        }

        // 2b. `PartialEq.eq` reached with no member. In a body of `PartialEq` itself — `neq`'s
        // `eq(a, b)`, at the spec's own `T`, entered with the dictionary of the carrier its
        // caller was typed at — it is that dictionary's member, as a receiver-less sibling's is
        // (step 3c). Not in another spec's body: an `eq` there may be at another type than the
        // carrier its dictionary is for. Otherwise a call no type reaches: the spec declares no
        // implementation, and the call is an error, as the resolver's `SemEq` goal no type
        // reaches is (WI-20261105-CBRD2).
        if self.is_eq_spec_op(target) {
            let in_its_spec = self.stack.top().is_some_and(|frame| {
                crate::kb::typing::impl_parent_sort_of_op(&self.kb, frame.op)
                    == crate::kb::typing::impl_parent_sort_of_op(&self.kb, target)
            });
            if let Some(member) = in_its_spec.then(|| self.dictionary_resolved_sibling(target)).flatten() {
                if self.equal_by_the_law_at(member, &arg_values, true) {
                    return Ok(StepOutcome::Deliver(Value::Bool(true)));
                }
                if let Some(outcome) =
                    self.enter_dictionary_resolved_sibling(member, target, &arg_values, &requirements)?
                {
                    return Ok(outcome);
                }
            }
            return Err(self.eq_with_no_member(&arg_values));
        }

        // 3. Anthill-defined operation body.
        if let Some((body_node, params, slots)) = self.cached_operation_body(target) {
            // WI-444: a DEFAULTED spec op must not SHADOW a carrier's own member
            // (typeclass default-method semantics — defaults fill GAPS, they do
            // not shadow). When `target` is a spec op and the receiver value's
            // runtime sort declares its OWN impl of it, dispatch to that override
            // instead of running the spec's default body. This is the dynamic
            // dual of the typer's static PinNow: it fires for an abstract-receiver
            // call the typer could not pin (the concrete-carrier call is already
            // rewritten to the impl op, whose `target` is not a spec op so this
            // resolves `None`). The STRICT resolver returns only a GENUINE carrier
            // override — a member declared in the carrier sort itself, or (WI-1010)
            // an implementation a provision SUPPLIES for that carrier — never
            // another spec's same-short-name default. So a carrier that merely
            // inherits the default runs it, unchanged; a normal (non-spec) op
            // resolves `None` and runs its body directly.
            if let Some(impl_target) = self
                .untyped_caller()
                .then(|| self.resolve_carrier_override_by_value(target, &arg_values))
                .transpose()?
                .flatten()
            {
                if impl_target != target {
                    crate::kb::resolve::note_value_dispatch();
                    // WI-455: name the op we actually RUN. The ring was fed with
                    // `target` (the spec op) by the dispatch wrapper; the override
                    // below is a different op, so without this a runaway loop
                    // through a carrier override would name only the spec op and
                    // never the impl doing the looping. Noted at each dispatch
                    // point rather than up front: an `impl_target` with neither a
                    // builtin nor a body falls through to the spec's own body, and
                    // must not leave a ring entry for a call that never happened.
                    if let Some(builtin) = self.builtins.get(&impl_target).cloned() {
                        self.note_dispatch(impl_target);
                        let result =
                            self.call_host(impl_target, &builtin, &arg_values, requirements)?;
                        return Ok(StepOutcome::Deliver(result));
                    }
                    if let Some((impl_body, impl_params, impl_slots)) =
                        self.runnable_operation_body(impl_target)?
                    {
                        self.note_dispatch(impl_target);
                        let requirements = self.requirements_for_value_directed_impl(
                            impl_target,
                            target,
                            &arg_values,
                            requirements,
                        )?;
                        return self.enter_operation(
                            impl_target,
                            impl_body,
                            &impl_params,
                            &impl_slots,
                            arg_values,
                            requirements,
                        );
                    }
                }
            }
            // Proposal 073 §6.1, STAGE 4'S — a host call of a spec's own body, which the host
            // hands no dictionary: the body runs at the instance the arguments' sorts give,
            // where the channel holds only the spec's stand-in (`Coll.viaHelper(l(3))`).
            //
            // WI-20261117-8J8NG: the body that runs is asked for here, past the override that
            // would run instead — typed first where a typer run has not reached it.
            let (body_node, params, slots) =
                self.runnable_operation_body(target)?.unwrap_or((body_node, params, slots));
            return self.enter_operation(target, body_node, &params, &slots, arg_values, requirements);
        }

        // 3b. WI-350 — a body-less spec op left un-rewritten by the typer
        // (abstract-receiver call). Resolve the impl from the receiver
        // value's own runtime sort and dispatch to it. Purely additive: it
        // only fires where step 3 found no body, turning what would be an
        // `UnknownOperation` on a spec op into a concrete impl call.
        //
        // The resolved impl is entered with the spec call's own `type_args`
        // channel and — WI-822 LEG 2 — with the impl's OWN `requires` chain
        // resolved at the runtime argument types
        // ([`Self::requirements_for_value_directed_impl`]). Before that, the impl
        // was entered with the SPEC call's channel (empty for the plain abstract
        // call reaching here via `start_apply`), which covered only leaf impls
        // whose bodies are self-contained: a CONDITIONAL impl
        // (`WrapDesc requires Desc[T = E]`) died on its first dictionary read.
        //
        // Resolves an impl the *operation interpreter* can run: a carrier-
        // defined body, or a builtin-backed declaration (e.g. the body-less
        // `LogicalStream.splitFirst`, registered as a builtin). A spec op whose
        // only definition is law rules is evaluated by the SLD resolver, not
        // here — the interpreter has no equational-rewrite fallback.
        // (`Stream.head` was the example until WI-818 gave it a default body;
        // the shape now arises only in a KB the load-time backing check did
        // not cover.) Such an op has no own `sort_ops` entry, so the inherited
        // entry points back at the body-less spec op (`impl_target ==
        // target`); the guard below skips it and it falls through to the
        // WI-818 classifier — `OperationBodyMissing` for a declared op,
        // `UnknownOperation` otherwise.
        if let Some(impl_target) = self
            .untyped_caller()
            .then(|| self.resolve_spec_op_target_by_value(target, &arg_values))
            .transpose()?
            .flatten()
        {
            if impl_target != target {
                crate::kb::resolve::note_value_dispatch();
                // WI-455: same as the carrier-override arm above — the ring must
                // name the impl that runs, not just the body-less spec op the call
                // was written against.
                if let Some(builtin) = self.builtins.get(&impl_target).cloned() {
                    self.note_dispatch(impl_target);
                    let result =
                        self.call_host(impl_target, &builtin, &arg_values, requirements)?;
                    return Ok(StepOutcome::Deliver(result));
                }
                if let Some((body_node, params, slots)) = self.runnable_operation_body(impl_target)? {
                    self.note_dispatch(impl_target);
                    let requirements = self.requirements_for_value_directed_impl(
                        impl_target,
                        target,
                        &arg_values,
                        requirements,
                    )?;
                    return self.enter_operation(
                        impl_target,
                        body_node,
                        &params,
                        &slots,
                        arg_values,
                        requirements,
                    );
                }
            }
        }

        // 3c. WI-20260921-R10KC — the RECEIVER-LESS sibling, which no value can direct.
        // Runs only after step 3b found no supplier, so every call it serves is one that
        // raised a moment ago. See [`Self::dictionary_resolved_sibling`].
        if let Some(impl_target) = self.dictionary_resolved_sibling(target) {
            if let Some(outcome) =
                self.enter_dictionary_resolved_sibling(impl_target, target, &arg_values, &requirements)?
            {
                return Ok(outcome);
            }
        }

        // WI-625 (the eval→SLD bridge): a body-less carrier `eq` op invoked
        // directly (a typer PinNow-pinned `Set.eq`/`Map.eq`, WI-210/WI-350 gap 6;
        // or a dictionary-resolved `Set.eq`, gap 4) has no host body for the
        // interpreter to run — but the SLD resolver CAN prove it. Prove the goal
        // in a closed bounded sub-resolution and deliver the Bool verdict, the
        // exact evaluator the resolver's semantic `eq` dispatches through, so
        // eval and SLD agree.
        if let Some(pred) = self.eq_bridge_target(target, &arg_values) {
            return self
                .prove_rule_predicate_value(pred, &arg_values)
                .map(StepOutcome::Deliver);
        }

        // WI-818: a DECLARED op reaching this fall-through has a signature but
        // no executable backing (no body, no builtin, no resolvable impl) —
        // e.g. a spec op dispatched through `requires` in a KB whose provider
        // set the load-time backing check never covered. Classified by the
        // shared helper so this path and the host-entry direct path report the
        // SAME verdict for the same target.
        Err(self.unrunnable_target_error(target))
    }

    /// WI-20260921-R10KC — THE CHANNEL A SPEC'S DEFAULT BODY HANDS ITS SIBLINGS.
    ///
    /// A body-less spec operation IS a dictionary entry, so a default body calling one
    /// resolves its EVIDENCE out of the dictionary its own frame was entered with —
    /// [`Self::expand_dispatching_dict`], the same projection the `DeferToRequirement`
    /// route already performs. What was missing is that the sibling call's channel
    /// carried no `__req_self`, so the dispatch fell to value-direction and then tried to
    /// RECONSTRUCT the requirement from the argument data.
    ///
    /// THE SLOT THAT CANNOT BE RECONSTRUCTED. A `Value::Entity` names its carrier sort
    /// and none of its type arguments. Most of them are recoverable from the data anyway
    /// — the elements of a `MySet[T = String]` are strings — and that is why the rebuild
    /// SUCCEEDS wherever the reconstructed goal has a unique answer. A NAMED requirement
    /// slot (`MySet requires O: WeakOrd[T]`) is the one type argument with no footprint
    /// in the data: it is a SELECTION the construction site made, two `WeakOrd[String]`
    /// providers are equally consistent with every element, and the rebuild records the
    /// absence (`NamedSlotNotCarried`) rather than guessing. Both routes find the same
    /// implementation; only this one brings the evidence.
    ///
    /// WHAT THIS DOES **NOT** DO, stated because an earlier draft of this comment claimed
    /// it: it does not choose the TARGET. `Dictionary.resolveOp` is
    /// [`Self::dispatch_via_sort_ops_table`] plus the projection above, and only the
    /// projection is here — the callee is still selected by value-direction in the arms
    /// below. [`Self::dictionary_resolved_sibling`] is the one place the dictionary picks
    /// a target, and it fires only where value-direction cannot: a RECEIVER-LESS sibling,
    /// which no argument can classify.
    ///
    /// **THE LICENCE, ASKED DIRECTLY.** WI-456 tried frame inheritance UNGUARDED and
    /// backed it out because "a dictionary does not record which spec it witnesses" (it
    /// broke `wi435_iterable_op_on_map_handle_value_dispatches`). It still does not; what
    /// it records is the PROVIDER. An earlier draft of this function INFERRED the spec
    /// from the running frame's `op` — and that is unsound, DRIVEN by /code-review:
    /// [`Self::enter_closure`] deliberately pairs the CALLER's `op` with the LAMBDA's
    /// captured `requirements` ("the closure inherits its caller's `op` for
    /// error-reporting purposes"), so on any frame running a lambda the two describe
    /// different things and a foreign `__req_self` was installed. The invariant the prose
    /// wanted is asked of the dictionary instead:
    ///
    ///  1. the frame HOLDS an instance (the cheapest gate, and the one that excludes
    ///     nearly every dispatch);
    ///  2. `target`'s parent is a SORT ([`impl_parent_sort_of_op`], not the dotted
    ///     parent — a namespace is never `provided`, and a free operation must not
    ///     acquire a `__req_self` it never carried);
    ///  3. the dictionary's provider PROVIDES that sort
    ///     ([`crate::kb::typing::sort_provides`]) and is not that sort — which is what
    ///     distinguishes an INSTANCE from a WI-415 parent bundle, whose projection would
    ///     resolve back to `target` and buy nothing;
    ///  4. the dictionary is the SHAPE that pair lays out
    ///     ([`crate::kb::typing::dict_layout`]);
    ///  5. it COVERS the op that will actually RUN after a value-directed redirect —
    ///     asked of the resolver the selected arm will itself ask, so a `Some` here is
    ///     the callee the dispatch enters.
    ///
    /// A dictionary that fails any of them is not evidence for this call, and the call
    /// keeps the route it has today. That is not the silent skip the loud-error rule
    /// guards against: value-direction still runs and is still loud at its own read.
    ///
    /// FILLS ONLY A CHANNEL WITH NO `__req_self`, and MERGES rather than replaces. Not
    /// "only an EMPTY channel", which is what a first cut tested: a channel built by
    /// [`Self::start_apply_with_op_slots`] carries OP-SCOPED slots and no self slot ("this
    /// frame had none before and gains none"), so an emptiness test silently skipped every
    /// callee with a `requires` of its own. [`Self::requirements_for_value_directed_impl`]
    /// was refined to the same reading by WI-1091 and this is now its twin.
    fn spec_instance_for_sibling_call(
        &mut self,
        target: Symbol,
        // WI-20260921-R10KC — the call's arguments, for gate (5).
        arg_values: &[Value],
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<SmallVec<[(Symbol, super::value::Dictionary); 2]>, EvalError> {
        if find_requirement(&requirements, self.fields.req_self).is_some() {
            return Ok(requirements);
        }
        // (1) the frame HOLDS an instance.
        let Some(dict) = self
            .stack
            .top()
            .and_then(|top| find_requirement(&top.requirements, self.fields.req_self).cloned())
        else {
            return Ok(requirements);
        };
        // (2) `target`'s parent is a SORT.
        let Some(spec) = crate::kb::typing::impl_parent_sort_of_op(&self.kb, target) else {
            return Ok(requirements);
        };
        // (3) the provider PROVIDES it, and is not it.
        let provider = dict.impl_sort();
        if crate::kb::typing::same_sort_canonical(&self.kb, provider, spec)
            || !crate::kb::typing::sort_provides(&self.kb, provider, spec)
        {
            return Ok(requirements);
        }
        // (4) the shape this pair lays out.
        if crate::kb::typing::dict_layout(&mut self.kb, spec, provider, None).arity() != dict.arity()
        {
            return Ok(requirements);
        }
        // (5) …AND IT COVERS THE OP THAT WILL ACTUALLY RUN. `target` is only where the
        // call POINTS: the arms below redirect it from the receiver VALUE, and a redirect
        // can land on a THIRD sort's member (`Iterable.isEmpty` on a `List` lands on
        // `Stream.isEmpty`), which this dictionary carries nothing for.
        //
        // ASKED OF THE RESOLVER THE SELECTED ARM WILL ASK, which is decided by whether
        // `target` has a body: step 3 consults ONLY `resolve_carrier_override_by_value`
        // and, on `None`, enters `target` itself with no redirect at all; step 3b (the
        // body-less arm) consults only `resolve_spec_op_target_by_value`. Asking both
        // would consult a reader the dispatch never asks — whose candidate set is filtered
        // differently — and could withhold the channel from a call that has no redirect.
        //
        // AN `Err` PROPAGATES. It is the same resolver, with the same arguments, that the
        // arm below raises on, so surfacing it here reports the identical tie one call
        // earlier rather than swallowing a verdict the arm might never reach (step 3's
        // `None` path returns before step 3b, so a dropped tie would be dropped for good).
        //
        // AND IT IS ASKED ONLY WHERE A REDIRECT CAN HAPPEN, which excludes a HOST-BACKED
        // target (found by `/code-review`). The argument above holds for a BODY-backed
        // target, where step 3 or 3b really does consult the same resolver. It does not
        // hold for a builtin: this function runs BEFORE step 2, and step 2 dispatches
        // `self.builtins.get(&target)` DIRECTLY — no redirect of any kind — so "does this
        // dictionary cover the op that will actually run" has the trivial answer that the
        // op that will run IS `target`. Consulting a redirect resolver for it asks a
        // question the dispatch never asks, and propagating that resolver's tie ABORTS a
        // call the builtin would have served.
        //
        // NOT PURELY SUBTRACTIVE, and the direction is stated rather than left implicit:
        // where the resolver would have answered `Some(other)` for a builtin target, gate
        // (5) used to DECLINE and withhold the dictionary; it is now installed. That is
        // right for the same reason — gates (2)–(4) have already established that the
        // dictionary is for `target`'s spec, at a provider that provides it, with a
        // matching layout, and `target` is precisely what step 2 runs — and it is what
        // `WI-20260919-HXGXF` wants, since a nullary host-backed member's whole answer
        // lives in that dictionary.
        //
        // EXAMINED AND NOT DRIVEN: no fixture here reaches it. Driving it needs a
        // host-backed SPEC member with a self-receiver whose value-directed resolution
        // ties, and the attempts all died earlier — `PartialEq`'s two-supplier case is
        // refused at load by the semantic-equality coherence rule, and `TypeValue`'s
        // member is nullary, so it has no receiver to resolve from. Recorded as a bound
        // rather than closed; the whole workspace is the evidence that it regresses
        // nothing.
        //
        // STRUCTURAL, not a reachability claim. A first cut of this comment argued the
        // hole was unreachable because the host-backed spec members were `PartialEq`'s,
        // whose two-supplier case is refused at load by the semantic-equality coherence
        // rule — that was wrong twice over: `anthill.reflect.TypeValue` and
        // `anthill.realization.runtime.OpRef` carry host-backed members too, and a gate
        // belongs to the SHAPE of the dispatch rather than to whichever sorts the stdlib
        // happens to register. The skip below is correct because a builtin has no
        // redirect, and would remain correct if the builtin set were empty.
        //
        // WITHOUT GATE (5) such a call would not fall back to the route it has today:
        // [`Self::requirements_for_value_directed_impl`] re-expands a non-empty channel
        // only where it COVERS the redirected op and otherwise passes it through
        // UNCHANGED (WI-1091) — right for a channel a caller really built, wrong for this
        // synthesized one, whose pre-R10KC alternative was `resolve_bridge_requirements`
        // REBUILDING the third sort's own chain from the argument values.
        let redirect = if self.builtins.contains_key(&target) {
            None
        } else if self.cached_operation_body(target).is_some() {
            self.resolve_carrier_override_by_value(target, arg_values)?
        } else {
            self.resolve_spec_op_target_by_value(target, arg_values)?
        };
        if let Some(running) = redirect {
            if running != target
                && !crate::kb::typing::dictionary_covers_target(
                    &mut self.kb,
                    spec,
                    provider,
                    running,
                )
            {
                return Ok(requirements);
            }
        }
        let mut out = self.expand_dispatching_dict(target, target, &dict)?;
        // MERGE: an op-scoped slot the caller filled is this call's own evidence and is
        // not replaced by the sort half above. Names cannot collide — the op half of
        // `op_dict_entries` is laid out past the sort half's `sort_len`.
        out.extend(requirements);
        Ok(out)
    }

    /// WI-20260921-R10KC — `Dictionary.resolveOp`'s OTHER half: pick the sibling out of
    /// the frame's instance when NO VALUE CAN.
    ///
    /// Value-direction classifies the carrier from a self-receiver ARGUMENT
    /// (`spec_call_runtime_carrier`), so a RECEIVER-LESS spec op — `operation zero() -> T`,
    /// `Sp.mark()` — has nothing to classify and answers `NoSupplier`. Before this the
    /// call then fell through every arm to `unrunnable_target_error` with the dictionary
    /// that names its answer sitting unread in the channel
    /// ([`Self::spec_instance_for_sibling_call`] had just put it there).
    ///
    /// ONLY WHERE THE DICTIONARY IS FOR THIS TARGET'S SPEC, and that gate is the whole
    /// difference between restoring a dispatch and inventing one.
    ///
    /// "Strictly additive" was the first cut's justification — it runs only after step 3
    /// found no body and step 3b found no supplier, so every call it serves is one that
    /// raised a moment ago — and it is true about the PREVIOUS outcome and says nothing
    /// about the new one. [`crate::kb::typing::resolve_op_target`] keys on the target's
    /// SHORT NAME alone (`sort_ops_lookup(provider, short)`), so an unrelated spec's
    /// member reached while the frame happens to hold some instance dictionary was
    /// redirected into that dictionary's provider by name. MEASURED: `Other.mark()`,
    /// body-less and receiver-less, called from `Marked`'s default body at a carrier
    /// `Box` that provides `Marked` and NOT `Other`, answered `99` out of `Box.mark` —
    /// where the pre-WI-20260921-R10KC behaviour was a loud `unrunnable_target_error`.
    /// Turning an error into a wrong answer is the one trade this route must not make.
    ///
    /// SO IT ASKS GATES (2) AND (3) OF [`Self::spec_instance_for_sibling_call`], the same
    /// two, in the same order: the target's parent is a SORT, and the dictionary's
    /// provider PROVIDES it and is not it. Failing either returns `None`, which falls
    /// through to the `unrunnable_target_error` this route was added to avoid — so the
    /// gate can only restore the old loud failure, never break a call that works.
    /// R10KC's own shape passes it: there the provider is the CARRIER (`MySet`) and the
    /// target's parent is the SPEC (`Searchable`), which the carrier provides.
    ///
    /// `resolve_op_target` additionally refuses a marker functor, so an
    /// absence-carrying dictionary still raises rather than dispatching.
    /// Are `args` two identical operands of a call of `member`, an `eq` whose carrier provides
    /// `Eq`, so that the law `eq_refl` answers `true` without entering it (kernel-language.md
    /// §8.3)? Read off the member, never off the operands. A member with type parameters of its
    /// own keeps the law where it is entered for an equality call (`at_an_eq_call`), which is at
    /// one of its carriers; called at another type, `Eq` says nothing. A member derived field by
    /// field is entered: it compares each field at the field's own member, whose law is its
    /// own, so its answer on identical operands is the law's.
    fn equal_by_the_law_at(&self, member: Symbol, args: &[Value], at_an_eq_call: bool) -> bool {
        let law = match self.kb.eq_law_of_member(member) {
            crate::kb::EqLaw::Always => true,
            crate::kb::EqLaw::AtItsCarriers => at_an_eq_call,
            crate::kb::EqLaw::Never | crate::kb::EqLaw::ByItsFields => false,
        };
        law && self.identical_operands(args)
    }

    /// Does the law `eq_refl` answer the call classified `class` on identical operands: an
    /// equality call pinned at load or entered through the dictionary the typer built, where
    /// its class says the law holds ([`crate::kb::KnowledgeBase::eq_call_law`])? Read off the
    /// class, not the member it enters: a member with type parameters of its own is called at
    /// other types too, where `Eq` says nothing.
    fn equality_call_law(&self, class: Option<&crate::kb::typing::CallClass>) -> bool {
        use crate::kb::typing::CallClass;
        match class {
            Some(
                c @ (CallClass::PinNow { spec_op_sym, .. } | CallClass::ConcreteApplyWithin { spec_op_sym, .. }),
            ) if self.is_eq_spec_op(*spec_op_sym) => self.kb.eq_call_law(c),
            _ => false,
        }
    }

    /// Are `args` two structurally identical operands?
    fn identical_operands(&self, args: &[Value]) -> bool {
        matches!(args, [a, b] if crate::kb::term_view::views_structurally_equal(&self.kb, a, b))
    }

    /// Enter `impl_target`, the member [`Self::dictionary_resolved_sibling`] found for a call
    /// of `target`: a host member with the dictionary handed to it, a bodied one with its own
    /// `requires` resolved at the arguments' types. `None` for a member with neither.
    fn enter_dictionary_resolved_sibling(
        &mut self,
        impl_target: Symbol,
        target: Symbol,
        arg_values: &[Value],
        requirements: &SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<Option<StepOutcome>, EvalError> {
        if let Some(builtin) = self.builtins.get(&impl_target).cloned() {
            self.note_dispatch(impl_target);
            let saved_dict = self.builtin_dispatch_dict.take();
            self.builtin_dispatch_dict =
                find_requirement(requirements, self.fields.req_self).cloned();
            let result = self.call_host(impl_target, &builtin, arg_values, requirements.clone());
            self.builtin_dispatch_dict = saved_dict;
            return Ok(Some(StepOutcome::Deliver(result?)));
        }
        if let Some((body_node, params, slots)) = self.runnable_operation_body(impl_target)? {
            self.note_dispatch(impl_target);
            let requirements = self.requirements_for_value_directed_impl(
                impl_target,
                target,
                arg_values,
                requirements.clone(),
            )?;
            return self
                .enter_operation(
                    impl_target,
                    body_node,
                    &params,
                    &slots,
                    arg_values.to_vec(),
                    requirements,
                )
                .map(Some);
        }
        Ok(None)
    }

    fn dictionary_resolved_sibling(&mut self, target: Symbol) -> Option<Symbol> {
        let dict = find_requirement(&self.stack.top()?.requirements, self.fields.req_self)?.clone();
        let spec = crate::kb::typing::impl_parent_sort_of_op(&self.kb, target)?;
        let provider = dict.impl_sort();
        if crate::kb::typing::same_sort_canonical(&self.kb, provider, spec)
            || !crate::kb::typing::sort_provides(&self.kb, provider, spec)
        {
            return None;
        }
        // NOT A DISPATCH THROUGH THE DICTIONARY: `target` is an operation of `spec`, and `dict`
        // the frame's own, a dictionary of another spec its provider provides beside it, whose
        // `ops` hold its own spec's operations (WI-20261216-P0R3N). Which member of the provider
        // answers `target` is asked of the provider, as this value-directed route always asked
        // it (WI-20260921-R10KC) — a selection at run time, which WI-20261127-DAPCN's S4 removes
        // with the route.
        let application = dict.application_for(&self.kb, target);
        let impl_target =
            crate::kb::typing::resolve_op_target_at(&self.kb, provider, target, application.as_ref()).ok()?;
        (impl_target != target).then_some(impl_target)
    }

    /// WI-822 LEG 2 — the frame requirements for an impl reached by VALUE-DIRECTED
    /// dispatch (the two arms above: the WI-444 carrier override and the WI-350
    /// abstract-receiver resolution).
    ///
    /// Both arms resolve the impl from a runtime RECEIVER VALUE, precisely because
    /// the typer could not pin it — so no call site built the impl a dictionary and
    /// no caller slot names it. They used to enter the impl's frame with the SPEC
    /// call's own channel, empty for the ordinary abstract call. That is adequate
    /// only while every reachable impl is a LEAF: the moment the value selects a
    /// CONDITIONAL impl — one whose own sort declares `requires` — its body's first
    /// dictionary read hit an empty frame and died
    /// `Internal(DeferToRequirement: requirement param __req_… not bound)`, blaming
    /// a frame the author never wrote (WI-817's outcome-(c) pins: `Desc.describe`
    /// on a `wrap(leaf())` selects `WrapDesc.describe`, whose `requires Desc[T = E]`
    /// was never supplied).
    ///
    /// At dispatch the receiver's type IS concrete, so the chain is resolvable here:
    /// [`crate::kb::typing::resolve_bridge_requirements`] unifies each argument's
    /// runtime type against the impl op's declared parameter types (pinning the impl
    /// sort's own params — `WrapDesc.E := Leaf`), substitutes them into the chain,
    /// and SLD-resolves each slot with an EMPTY scope. Shared verbatim with WI-625's
    /// resolver→eval bridge, which faced the identical "concrete op, real argument
    /// values, no caller dictionary" problem; the two differ only in what an
    /// unresolvable requirement means, and each maps that itself.
    ///
    /// WHY THIS AND NOT A CALL-SITE SUPPLY CHANNEL (WI-822 records the choice): an
    /// op-scoped requirement (WI-448/WI-562) is served by VALUE-DIRECTION, not by a
    /// dictionary, and demonstrably serves it correctly
    /// (`op_scoped_relay_chain_correct_via_value_direction` computes its 551 with no
    /// dictionary anywhere). The defect was never that value-direction is the wrong
    /// channel; it was that the channel stopped at the impl's door.
    ///
    /// WI-822 LEG 1 then built the channel for the one blind spot value-direction
    /// HAS — a spec op with NO receiver argument (`operation zero() -> T`), which no
    /// value can select, so its two providers tie with nothing to break the tie — and
    /// left every other op-scoped call on this route. An op's own `requires` now names
    /// frame slots after its sort's (`op_dict_entries`), a call site fills them, and a
    /// body defers to them only where dispatch ties
    /// (`kb::typing::op_scoped_defer_location`, which records why that placement is
    /// measured rather than preferred). The receiver-less program that used to be
    /// REFUSED AT LOAD while its sort-level twin computed 5 now computes 5 too —
    /// `receiverless_spec_op_op_scoped_rejected_sort_level_correct`.
    ///
    /// This resolve reads the COMPOSED chain for the same reason (see
    /// `resolve_bridge_requirements`): a value-directed dispatch has no call site, so
    /// if the impl it lands on has op-scoped slots, nothing else would fill them.
    ///
    /// WHEN THE CHAIN CANNOT BE RESOLVED at these argument types, this ENTERS THE
    /// FRAME UNSUPPLIED (the pre-WI-822 behaviour) rather than raising — with ONE
    /// exception, an AMBIGUOUS verdict, which raises here (WI-855, last paragraph
    /// below). WI-822 specified a loud dispatch error here; MEASURED, that broke 29
    /// previously green stdlib tests (the Stream / Iterable / FiniteCollection
    /// families — `wi435`, `wi439`, `wi492`, `wi588`, `wi614`, …). The shape is
    /// ordinary: `Map.iterator` is reached
    /// value-directed on a `Value::Map` HANDLE, which names its carrier sort but
    /// carries no element type, so `Map`'s `requires Eq[T = Map.K]` cannot be
    /// pinned — and `iterator`'s body never reads that dictionary, so it runs
    /// correctly with none. "Has an unpinnable chain" and "needs it" are different
    /// questions, and only the body answers the second.
    ///
    /// This is not the silent skip the loud-error rule guards against: the failure
    /// stays LOUD, at the point where it is actually a failure. A body that DOES
    /// read a dictionary it was not given raises
    /// `Internal(DeferToRequirement: … not bound …)` from `start_apply_deferred`,
    /// which now NAMES the running operation and the requires-chain owner — the
    /// attribution whose absence forced WI-822 to establish its own failing frame
    /// by probe. Raising at dispatch would move that error EARLIER at the cost of
    /// making it fire for bodies that never had a problem.
    ///
    /// What must never happen — entering with a WRONG dictionary — cannot: the
    /// resolution's fully-pinned gate rejects an abstract element BEFORE
    /// candidate matching, so an unpinnable chain yields no dictionary at all
    /// rather than one built against a wildcard.
    ///
    /// WI-855 — THE ONE CAUSE THAT RAISES HERE IS A TIE. WI-822's measurement is
    /// about a chain that CANNOT BE PINNED at these types, where "has a chain" and
    /// "needs it" genuinely differ and only the body answers the second. An
    /// AMBIGUOUS verdict is not that: the chain IS pinned, a dictionary IS
    /// constructible, and two providers cover it with no rule to choose — and
    /// deferring to the read gains nothing because the read can only report a
    /// MISSING dictionary, naming neither the tie nor the candidates (MEASURED: the
    /// pre-WI-855 failure for a genuine tie was
    /// `Internal(DeferToRequirement: … __req_desc not bound …)`). It cannot be
    /// waved through as "the body may not need it" either: the tie is a runtime
    /// finding with no earlier owner. It had none before WI-843 because the
    /// load-time coherence checks exempt a CONCRETE provider by design, and it has
    /// none after for a second and now larger reason — 058 tier 3 lets NAMEABLE
    /// providers coexist on purpose, so a tie reaching a route with no bracket
    /// channel is exactly the case that must go loud where it is found. Raised as
    /// `EvalError::AmbiguousRequirement`, which the resolver bridge residualizes
    /// like any other non-`Internal` eval error.
    pub(super) fn requirements_for_value_directed_impl(
        &mut self,
        impl_target: Symbol,
        // WI-1091 — the operation the incoming channel was BUILT FOR. Every caller today
        // reaches this AFTER a redirect, so it is the pre-redirect op and differs from
        // `impl_target`; it is named rather than assumed because the WI-822 LEG 2
        // short-circuit is about whether the caller knew THIS callee, and that is a
        // question the callee's symbol alone cannot answer. See the short-circuit below.
        built_for: Symbol,
        arg_values: &[Value],
        incoming: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<SmallVec<[(Symbol, super::value::Dictionary); 2]>, EvalError> {
        // An incoming channel was built FOR THIS CALL by a caller that knew the
        // callee (an `apply_within` dict, a same-sort inherit). It is the more
        // specific supply; leave it. Only the empty channel — the abstract call
        // that reached value-direction precisely because nothing was known
        // statically — is the one this fills.
        //
        // WI-1091 — EXCEPT AFTER A REDIRECT, where that premise is false. The caller
        // knew `built_for`; the value then chose `impl_target`, a DIFFERENT operation
        // whose `requires` clause is a different clause under names that can coincide. So
        // the channel is not "the more specific supply" for this callee, it is another
        // operation's — and running on it is how a carrier's own member came to read a
        // slot the SPEC's half never carried.
        //
        // RE-EXPANDED, NOT REBUILT, and that is the whole of it: the channel already
        // leads with `__req_self`, the dictionary this dispatch came through
        // ([`Self::expand_dispatching_dict`] puts it there), and the redirected impl's
        // own slots are sub-dictionaries OF THAT SAME INSTANCE — they are what a
        // conditional provision's `:- goals` resolved to. Rebuilding from the argument
        // VALUES instead would lose them: a bare entity value names its carrier sort and
        // carries no type arguments, so `Wrap`'s `Sp[T = E]` condition cannot be pinned
        // from `wrap(inner: leaf(7))` at all.
        //
        // MEASURED, on `wi1093_defaulted_call_instance_dict_test`'s tower: `Sp.ranked`'s
        // default body eta-lifts its sibling `rank`, the `OpRef` carries the `Sp[Wrap]`
        // instance out, and `dispatch_resolved_operation` redirects to `Wrap.rank` —
        // whose receiver-less `Sp.mark()` reads the `Sp[E]` condition slot and died
        // `__req_sp not bound … frame binds ["__req_self", "__req_base"]`, the SPEC's
        // half. With this it reads the ELEMENT's dictionary and answers 10.
        if !incoming.is_empty() {
            // EVERY CALLER IS ALREADY PAST A REDIRECT — both sites are inside
            // `if impl_target != target`. So this equality never holds
            // today (found by /code-review, whose objection to the comment was right:
            // it read as though a same-op path were covered here). It is kept as the
            // statement of WHEN the WI-822 LEG 2 short-circuit is legitimate — a caller
            // that knew THIS callee — so that a future non-redirect caller gets the
            // pass-through rather than a re-expansion built for someone else.
            if built_for == impl_target {
                return Ok(incoming);
            }
            // …AND ONLY WHERE THE DICTIONARY SPEAKS ABOUT THE REDIRECTED OPERATION. A
            // redirect can land on a THIRD sort's member — `Iterable.isEmpty` on a `List`
            // lands on `Stream.isEmpty`, whose `Stream` is neither the spec the dictionary
            // witnesses nor the provider it names — and that instance carries nothing for
            // it. Re-expanding there is not a more precise supply, it is
            // `expand_dispatching_dict`'s WI-857 raise one call early
            // ([`dictionary_covers_target`] is the same question, asked once, by both).
            // Where it does not speak, the incoming channel stands exactly as it did
            // before WI-1091: the pre-existing answer for a redirect this ticket has no
            // evidence to change, and the body's own read stays the judge.
            // WI-866 — the same spec derivation `expand_dispatching_dict` makes at the
            // frame push, and it must be the same one: this asks that function's own
            // question one call early ([`dictionary_covers_target`]). Hoisted out of the
            // `filter` because it does not depend on the dictionary, only on the op.
            let spec_of_built_for = crate::kb::typing::dispatch_spec_of_op(&self.kb, built_for);
            let covered = find_requirement(&incoming, self.fields.req_self)
                .cloned()
                .filter(|dict| {
                    let provider = dict.impl_sort();
                    let spec = spec_of_built_for.or_provider(provider);
                    crate::kb::typing::dictionary_covers_target(
                        &mut self.kb,
                        spec,
                        provider,
                        impl_target,
                    )
                });
            // THE SLOTS THE CALL FILLED FOR `built_for`'S OWN REQUIREMENTS ARE THE
            // MEMBER'S, under the member's names ([`Self::hand_spec_op_slots`]). They are
            // in `incoming` under `built_for`'s: the re-expansion below rebuilds the frame
            // from the dictionary and drops them, and passed on as they are they reach
            // only a member that happens to call its requirement what the spec operation
            // does. Either way the member then resolved the requirement from its argument
            // values, where a provider the call selected is not known.
            let own = self.own_slot_names(built_for);
            let filled: SmallVec<[(Symbol, super::value::Dictionary); 2]> = incoming
                .iter()
                .filter(|(n, _)| own.contains(n))
                .cloned()
                .collect();
            // A `__req_self` whose provider is `built_for`'s own sort is no instance of it but
            // that sort's frame's own dictionary (`Interpreter::own_sort_dictionary`; an entry's,
            // `seed_entry_requirements`; a same-sort inherit of one): it says nothing about a
            // member of another sort, and
            // the channel it heads was laid out for the spec's frame. So the member's frame is
            // built from the values, as for an empty channel. Passed through, the member read
            // the placeholder's names and found none of its own: a host call of
            // `Desc.describe(wrap(leaf()))` reaching `WrapDesc.describe` died `__req_desc not
            // bound` where the same call in an operation body answers 12.
            let own_sort = covered.is_none()
                && find_requirement(&incoming, self.fields.req_self).is_some_and(|dict| {
                    crate::kb::typing::impl_parent_sort_of_op(&self.kb, built_for).is_some_and(
                        |sort| crate::kb::typing::same_sort_canonical(&self.kb, dict.impl_sort(), sort),
                    )
                });
            let mut out = match covered {
                Some(dict) => self.expand_dispatching_dict(built_for, impl_target, &dict)?,
                None if own_sort => self.requirements_at_the_values(impl_target, arg_values)?,
                None => {
                    let mut rest = incoming;
                    rest.retain(|(n, _)| !own.contains(n));
                    rest
                }
            };
            self.hand_spec_op_slots(built_for, impl_target, &filled, &mut out);
            return Ok(out);
        }
        self.requirements_at_the_values(impl_target, arg_values)
    }

    /// The frame of `impl_target`, a member value-direction landed on, built from the
    /// argument values ([`crate::kb::typing::resolve_bridge_requirements`]): empty where it
    /// has no chain or the values cannot pin it, entered unsupplied then, and an error for a
    /// tie (see [`Self::requirements_for_value_directed_impl`]).
    pub(super) fn requirements_at_the_values(
        &mut self,
        impl_target: Symbol,
        arg_values: &[Value],
    ) -> Result<SmallVec<[(Symbol, super::value::Dictionary); 2]>, EvalError> {
        use crate::kb::typing::BridgeRequirements;
        match crate::kb::typing::resolve_bridge_requirements(
            &mut self.kb,
            impl_target,
            arg_values,
            // WI-456 — this route enters the frame and runs the body; a named-slot tie is
            // an absence the body may never read. See `NamedSlotTies`.
            crate::kb::typing::NamedSlotTies::Refuse,
        ) {
            // No chain to supply: the pre-WI-822 behaviour for every leaf impl,
            // which is the overwhelming majority of value-directed dispatches.
            BridgeRequirements::NoneNeeded => Ok(SmallVec::new()),
            // Unpinnable at these argument types — enter unsupplied, deliberately
            // (see the doc comment: measured against the stdlib, and still loud at
            // the read). Traced, not swallowed: `ANTHILL_TRACE_REQ` prints what
            // could not be built, so the deferred unbound error further in can be
            // tied back to its cause without a source edit.
            BridgeRequirements::Unresolvable { detail } => {
                if self.trace_requirements {
                    eprintln!(
                        "[req] value-directed dispatch to `{}` entered UNSUPPLIED: {detail}",
                        self.kb.qualified_name_of(impl_target),
                    );
                }
                Ok(SmallVec::new())
            }
            // WI-855 — a TIE is the one unresolvable cause that does NOT enter
            // unsupplied: see the doc comment's last paragraph.
            // WI-1091: BOTH halves raise here — this function supplies both, so a tie
            // in either is its verdict.
            BridgeRequirements::Ambiguous { requirement, candidates } => Err(EvalError::AmbiguousRequirement {
                op: self.kb.qualified_name_of(impl_target).to_string(),
                requirement,
                candidates,
            }),
            // WI-20261216-N0XG2 — refused before the frame is entered, naming the requirement.
            BridgeRequirements::Refused { spec_sort, why } => Err(EvalError::UnpinnedRequirement {
                detail: crate::kb::typing::refused_requirement_detail(&self.kb, impl_target, spec_sort, &why),
                unprovided: matches!(why, crate::kb::typing::UnavailableWhy::NoProvider { .. }),
            }),
            BridgeRequirements::Resolved(parent, trees) => {
                let p = crate::kb::typing::op_owner_provision(&self.kb, impl_target);
                self.frame_requirements_from_trees(parent, p, &trees)
                    .map_err(|f| {
                        if let super::FrameReqFailure::Refused(detail) = f {
                            return EvalError::DictionaryRefused { detail };
                        }
                        EvalError::Internal(match f {
                            super::FrameReqFailure::Refused(_) => unreachable!("returned above"),
                            super::FrameReqFailure::OwnSort(detail) => {
                                format!("value-directed dispatch to `{}`: {detail}", self.kb.qualified_name_of(impl_target))
                            }
                            // `resolve_bridge_requirements` resolves with an EMPTY
                            // scope, so `FromScope` cannot arise.
                            super::FrameReqFailure::CallerScopeSlot(name) => format!(
                                "value-directed dispatch to `{}`: requirement `{}` \
                             resolved to a caller-scope slot, but the resolution \
                             ran with no scope",
                                self.kb.qualified_name_of(impl_target),
                                self.kb.local_name_of(name),
                            ),
                            super::FrameReqFailure::NoDictionarySort => format!(
                                "value-directed dispatch to `{}`: cannot build any \
                             requirement dictionary — this KB never loaded \
                             `anthill.realization.runtime.Dictionary`",
                                self.kb.qualified_name_of(impl_target),
                            ),
                        })
                    })
            }
        }
    }

    /// WI-275: adapt the arguments of an eta'd operation reference (a `Value::OpRef`) applied
    /// as a function value to the operation's own parameters. Nothing here is decided: the
    /// typer hands every application ONE value — the POSITIONAL tuple of `A`'s components in
    /// `A`'s order (`gather_args_into_tuple`, kernel-language §4.4), or the one value of a
    /// non-tuple `A` — and recorded, where the value was minted, how this operation takes it
    /// (`spread_labels`, `Value::OpRef`):
    ///
    /// * SEVERAL parameters: the slot's `A` labels in `A`'s order. Parameter `j` takes the
    ///   component rule 6 of proposal 002 maps it to — by label where the parameter names are
    ///   those labels, by position otherwise ([`slot_components_of_params`], the owner the typer
    ///   read too). A positional tuple is read at that component's position; a name-keyed one —
    ///   the value of a type parameter's instance, which no application gathers — by its label.
    /// * ONE parameter: the labels its type reads the tuple by, which a positional tuple takes,
    ///   by position ([`Value::at_tuple_labels`]).
    ///
    /// A HOST call (a builtin applying the value to as many arguments as it has parameters)
    /// arrives with them in the slot's order, and takes the same mapping.
    fn spread_eta_args(
        &mut self,
        op: Symbol,
        arg_values: Vec<Value>,
        spread_labels: Option<&[crate::intern::Symbol]>,
    ) -> Result<Vec<Value>, EvalError> {
        // Eta-expansion (`reduce_var`) mints an `OpRef` for a body-having op, so its parameters
        // come from the body. WI-577's reflect `Dictionary.resolveOp` / `ops` additionally mint
        // an OpRef for a native-builtin-backed op (no anthill body, e.g. `PartialEq.eq`), which
        // must stay callable — so fall back to the parameters declared in the op's SIGNATURE
        // (`OperationInfo.params`) when there is no body. `UnknownOperation` only when the op
        // has no signature at all — genuinely unknown, surfaced loudly rather than mis-applied.
        let arity = match self.cached_operation_body(op) {
            Some((_, params, _)) => params.len(),
            None => match crate::kb::op_info::lookup_operation_info(&self.kb, op) {
                Some(info) => info.params.len(),
                None => {
                    return Err(EvalError::UnknownOperation {
                        name: self.kb.local_name_of(op).to_string(),
                    })
                }
            },
        };
        let mismatch = || EvalError::ArityMismatch {
            op: "function-value application",
            expected: arity,
            got: arg_values.len(),
        };
        // The slot's component each parameter takes; `None` where the value carries no slot.
        let takes: Option<Vec<usize>> = match spread_labels {
            Some(labels) if arity != 1 => {
                let params: Vec<crate::intern::Symbol> = match self.cached_operation_body(op) {
                    Some((_, params, _)) => params.iter().map(|(p, _)| *p).collect(),
                    None => crate::kb::op_info::lookup_operation_info(&self.kb, op)
                        .expect("the arity above was read off this record")
                        .params
                        .iter()
                        .map(|(p, _)| *p)
                        .collect(),
                };
                let short = |s: &crate::intern::Symbol| {
                    crate::kb::typing::short_name_of(self.kb.local_name_of(*s))
                };
                let own: Vec<&str> = params.iter().map(short).collect();
                let slot: Vec<&str> = labels.iter().map(short).collect();
                Some(slot_components_of_params(&own, &slot).ok_or_else(mismatch)?)
            }
            _ => None,
        };
        match classify_application(arity, arg_values.len()) {
            CallForm::AsWritten if arity == 1 => {
                let relabelled = match spread_labels {
                    Some(labels) => arg_values[0]
                        .at_tuple_labels(&self.kb, labels)
                        .map_err(|got| EvalError::TypeMismatch {
                            expected: "the tuple an operation of one parameter was typed at",
                            got,
                        })?,
                    None => None,
                };
                Ok(match relabelled {
                    Some(v) => vec![v],
                    None => arg_values,
                })
            }
            CallForm::AsWritten => match takes {
                Some(takes) => Ok(takes.iter().map(|&i| arg_values[i].clone()).collect()),
                None => Ok(arg_values),
            },
            CallForm::Spread => {
                // `Spread`'s dynamic obligation, discharged here against the VALUE (the typer
                // discharged it against `A`). WI-787: through `Value::tuple_components`, which
                // owns the `pos ++ named` invariant, so a name-keyed tuple — a relation ROW is
                // built all-named — presents its components.
                let Some(components) = arg_values[0].tuple_components(&self.kb) else {
                    return Err(mismatch());
                };
                if components.len() != arity {
                    return Err(mismatch());
                }
                let (Some(labels), Some(takes)) = (spread_labels, takes) else {
                    return Ok(components.iter().cloned().collect());
                };
                // A name-keyed value is read by the labels it was typed with (WI-803, WI-1087:
                // `<:` on a data tuple is order-free, so its components may stand in another
                // order); a positional one, and any value at a positional slot, by position.
                let by_label = components.is_name_keyed()
                    && !TupleComponents::labels_are_positional(&self.kb, labels);
                // THROUGH `by_label_index`, NOT `by_label`, so two parameters resolving to the
                // SAME component — equal labels, or qualified ones sharing a last segment — are
                // caught rather than one fed twice and another never read.
                let mut taken: Vec<usize> = Vec::with_capacity(arity);
                let mut out = Vec::with_capacity(arity);
                for &i in &takes {
                    let idx = if by_label {
                        let name = self.kb.local_name_of(labels[i]).to_string();
                        components.by_label_index(&self.kb, &name).ok_or_else(|| {
                            EvalError::Internal(format!(
                                "spread_eta_args: the argument has no component '{name}' to \
                                 fill this operation's parameter — the slot's `A` and the \
                                 value disagreed after conformance accepted them (WI-1087)"
                            ))
                        })?
                    } else {
                        i
                    };
                    if taken.contains(&idx) {
                        return Err(EvalError::Internal(format!(
                            "spread_eta_args: two of this operation's parameters take the same \
                             component of the argument (index {idx}), so one parameter would be \
                             fed twice and another never read (WI-1087)"
                        )));
                    }
                    taken.push(idx);
                    out.push(
                        components
                            .component_at(idx)
                            .expect("an in-range component")
                            .clone(),
                    );
                }
                Ok(out)
            }
            // A gather needs the component LABELS, which live in the static `A` and are gone
            // by now; the typer gathered every application it typed. Reaching here means no
            // static type said what the labels were, so raise rather than guess.
            CallForm::Gather | CallForm::Mismatch => Err(mismatch()),
        }
    }

    /// WI-784: gather an N-argument application into the ONE value a closure's
    /// param pattern destructures — the dual of `spread_eta_args`, which
    /// spreads a single tuple across an OPERATION's parameter list. A
    /// multi-binder lambda is one TUPLE pattern (proposal 018 §"Lambda always
    /// takes _one_ argument. Multiple parameters use tuple destructuring"), so
    /// the `f(init, h)` convention the stdlib is written against
    /// (`prelude/list.anthill` foldLeft/foldRight, whose callbacks are declared
    /// `(acc: Acc, x: xs.T) -> Acc`) has to re-gather its two arguments into
    /// that tuple; `lambda () -> a` (`prelude/delay.anthill`, forced by `t()`)
    /// is the 0-component case of the same rule. Without this a lambda and a
    /// named operation were NOT interchangeable as function values: the
    /// operation spelling of the identical call went through `spread_eta_args`
    /// and worked, the lambda spelling trapped.
    ///
    /// A SINGLE argument always passes through untouched — it is handed to the
    /// pattern as-is, so `f((3, 10))`, where the CALLER built the tuple, keeps
    /// destructuring exactly as before. That pass-through is load-bearing, not a
    /// fast path: it is the whole reason both spellings of a 2-binder call work,
    /// and it is why the arity comparison below only governs counts other than 1.
    ///
    /// The binder count comes from `Pattern::binder_arity` — the SAME rule the
    /// typer records in the lambda's arrow type. They must not drift; see that
    /// method's doc.
    fn gather_closure_arg(
        param_pattern: &Rc<NodeOccurrence>,
        args: Vec<Value>,
    ) -> Result<Value, EvalError> {
        // `as_pattern` is None only for a param occurrence that is not a Pattern
        // at all — a reflectively-built lambda whose param is an Expr-kind
        // meta-var (WI-511). Reading it as one binder is not a silent skip: such
        // an occurrence names nothing bindable, so `match_pattern` refuses it
        // immediately after and the call raises through `raise_match_failed`.
        let arity = param_pattern
            .as_pattern()
            .map(Pattern::binder_arity)
            .unwrap_or(1);
        // WI-801: on `classify_application`, the rule `spread_eta_args` also reads.
        match classify_application(arity, args.len()) {
            // ONE value goes to the pattern untouched: at arity 1 it IS the binder's
            // value, and at arity n it is the tuple the binder list destructures
            // (`match_tuple_pattern`). The typer spreads one tuple argument of an
            // operation body's application into the argument list (kernel-language
            // §4.4), so arity n meets one value where no such rewrite ran: a rule
            // body's `f((3, 10))` (`spread_one_tuple_argument` leaves rule bodies).
            // The guard is load-bearing only for `AsWritten` (`Spread` already implies
            // one value).
            CallForm::AsWritten | CallForm::Spread if args.len() == 1 => {
                Ok(args.into_iter().next().unwrap())
            }
            CallForm::AsWritten => Ok(Value::Tuple {
                pos: args.into(),
                named: Vec::new().into(),
            }),
            // WI-801: see `spread_eta_args` on why a gather cannot be performed
            // here. The typer gathers every application it types into one tuple.
            CallForm::Spread | CallForm::Gather | CallForm::Mismatch => {
                Err(EvalError::ArityMismatch {
                    op: "closure",
                    expected: arity,
                    got: args.len(),
                })
            }
        }
    }

    /// Operation-body lookup, memoized. `lookup_operation_body` linear-scans
    /// every `OperationInfo` fact, so calling it per dispatch makes every
    /// operation call O(num_operations) — the dominant cost in interpreted
    /// programs that make many calls. `OperationInfo` facts are static across
    /// a run (only data facts get persisted/retracted), so caching by op
    /// `Symbol` is sound. See `Interpreter::op_body_cache`.
    ///
    /// WI-20261117-8J8NG: inside a typer run, a body the run has not typed is read as stored and
    /// not kept, and nothing is typed here; a caller that RUNS the body asks
    /// [`Self::runnable_operation_body`].
    pub(crate) fn cached_operation_body(&mut self, target: Symbol) -> Option<OpBody> {
        if let Some(cached) = self.op_body_cache.get(&target) {
            return Some(cached.clone());
        }
        let (node, params) = lookup_operation_body(&self.kb, target)?;
        let slots = instance_param_slots(&mut self.kb, target);
        let entry: OpBody = (node, params.into(), slots);
        if crate::kb::typing::body_is_typed(&self.kb, target) {
            self.op_body_cache.insert(target, entry.clone());
        }
        Some(entry)
    }

    /// WI-20261117-8J8NG — the body of `target` to RUN ([`Self::cached_operation_body`]), typed
    /// first where the typer run in progress has not begun it, or [`EvalError::BodyNotTyped`]
    /// where it has and the body did not come out typed ([`crate::kb::typing::body_readiness`]).
    pub(crate) fn runnable_operation_body(&mut self, target: Symbol) -> Result<Option<OpBody>, EvalError> {
        if crate::kb::typing::body_readiness(&mut self.kb, target)
            == crate::kb::typing::BodyReadiness::NotTyped
        {
            return Err(EvalError::BodyNotTyped {
                name: self.kb.qualified_name_of(target).to_string(),
            });
        }
        Ok(self.cached_operation_body(target))
    }

    /// WI-625 — the eval→SLD bridge's Site-B gate: if `target` is a carrier `eq` written as
    /// clauses ([`crate::kb::typing::eq_member_written_as_clauses`]) invoked over two GROUND
    /// operands, return the symbol its clauses are filed under as the resolvable predicate.
    /// This is the `Set.eq` / `TotalFloat.eq` / `ceq` a typed `=` is pinned to
    /// (`typing::pins_an_equality_member`), and the op a dictionary yields for an `Eq[Set]`
    /// witness (gap 4). The interpreter has no equational-rewrite engine; the resolver
    /// evaluates the rule clauses.
    ///
    /// The member is the one the call was typed or dispatched at, and is not confirmed off the
    /// operands' values (WI-20261105-CBRD2: the equality index is no run-time reader of a
    /// typed call). Returned as `target`, or its canonical image where the caller holds another
    /// interning whose goal would match no clause. Ground-gated because `=` is a test that must
    /// not bind (a sub-proof over a non-ground operand could enumerate bindings — the resolver
    /// Delays there). Any other body-less op, or a non-ground pair, is not bridged — a loud
    /// `UnknownOperation` / `OperationBodyMissing`.
    ///
    /// WI-20261011-CR6GD — THE ONE OPERATION A CALL RUNS BY ITS CLAUSES, and it stays the
    /// one. Any other operation with clauses and nothing else is defined relationally:
    /// its clauses answer a goal, a call of it is refused where an operation body writes
    /// it (`typing::clause_defined_own_operation`, which reads this gate as
    /// `KnowledgeBase::is_eq_dispatch_target`), and what still arrives here — through a
    /// dictionary, a host entry, a rule body's bridge — is told so by
    /// `unrunnable_target_error`.
    pub(crate) fn eq_bridge_target(&self, target: Symbol, args: &[Value]) -> Option<Symbol> {
        if args.len() != 2 || !crate::kb::typing::eq_member_written_as_clauses(&self.kb, target) {
            return None;
        }
        let dispatched = if self.kb.has_clauses_under(target) { target } else { self.kb.canonical_sym(target) };
        let empty = crate::kb::subst::Substitution::new();
        if !self.kb.value_deep_ground(&args[0], &empty)
            || !self.kb.value_deep_ground(&args[1], &empty)
        {
            return None;
        }
        Some(dispatched)
    }

    /// WI-625 — prove a rule-backed Bool predicate `pred(args)` via the eval→SLD
    /// bridge ([`KnowledgeBase::prove_rule_predicate`]) and deliver its Bool
    /// verdict. Callers gate on [`Self::eq_bridge_target`] first. An UNDECIDED
    /// proof (truncation / flounder — not reachable for the ground operands eval
    /// always has) surfaces loudly rather than guessing.
    pub(crate) fn prove_rule_predicate_value(
        &mut self,
        pred: Symbol,
        args: &[Value],
    ) -> Result<Value, EvalError> {
        match self.kb.prove_rule_predicate(pred, args.to_vec()) {
            crate::kb::resolve::PredicateProof::Proved => Ok(Value::Bool(true)),
            crate::kb::resolve::PredicateProof::Refuted => Ok(Value::Bool(false)),
            // THE SUB-SEARCH'S OWN WORDS WHERE IT HAS ANY — the sibling of
            // `builtins.rs`'s semantic-eq face, which reads the same field. A `..` here
            // absorbed the new `fault` silently and kept emitting "proof truncated or
            // floundered" for a goal the resolver can now name precisely: a no-order
            // comparison never came near a depth limit, and this face HAS an error
            // channel to say so on.
            // Under the resolver's bridge an undecided proof is a delay, as every undecided
            // comparison there is (`Self::reads_unknown`): the rule waits for a binding.
            // `wi625_sld_eval_bridge_test::bridge_mode_suspends_on_buried_override` fails
            // without it: the typed `eq` at `Option[T = Set[…]]` reaches `Set.eq` here.
            crate::kb::resolve::PredicateProof::Undecided { fault: None, truncated } if self.bridge_mode() => {
                Err(EvalError::Blocked {
                    detail: format!(
                        "bridge: rule-backed predicate `{}` is undecided at these arguments",
                        self.kb.local_name_of(pred)
                    ),
                    truncated,
                })
            }
            crate::kb::resolve::PredicateProof::Undecided { fault, .. } => {
                let name = self.kb.local_name_of(pred).to_string();
                Err(EvalError::Internal(match fault {
                    Some(err) => format!(
                        "rule-backed predicate `{name}` could not be decided at eval: {}",
                        err.message
                    ),
                    None => format!(
                        "rule-backed predicate `{name}` could not be decided at eval \
                         (proof truncated or floundered)"
                    ),
                }))
            }
            // WI-1092 — the bridge resolved a target nothing defines. Both eval faces
            // reach this through the same helper, and both hand it to the WI-818
            // classifier, so a definitionless target reports `OperationBodyMissing`
            // whether the call was dispatched through a dictionary, spelled in a body,
            // or entered from the host — the same verdict those paths already give a
            // target the eq bridge declines to take at all.
            crate::kb::resolve::PredicateProof::Undefined => {
                Err(self.unrunnable_target_error(pred))
            }
        }
    }

    /// Proposal 073 §2 — the instance a parameter typed at a spec over a parameter holds: its
    /// argument, a dictionary. An argument handed over as the node it was written as — a rule
    /// body's, which writes no `Dictionary.instance[…]()` until WI-20261024-TC54R reads a
    /// bracket there — is read as the dictionary the typer stamped on it, and `v` becomes
    /// that dictionary. `what` names the parameter where the argument is no instance.
    fn instance_of_argument(
        &mut self,
        v: &mut Value,
        what: impl Fn(&KnowledgeBase) -> String,
    ) -> Result<super::value::Dictionary, EvalError> {
        let stamped = match &*v {
            Value::Node(occ) => occ.built_dictionary(),
            _ => None,
        };
        if let Some(dict) = stamped {
            *v = self.built_dictionary_value(dict)?;
        }
        super::value::Dictionary::from_view(&self.kb, v).ok_or_else(|| {
            EvalError::Internal(format!(
                "{} is typed at a spec over a parameter, and its argument is a {}, not the \
                 instance",
                what(&self.kb),
                v.type_name(),
            ))
        })
    }

    fn enter_operation(
        &mut self,
        target: Symbol,
        body_node: Rc<NodeOccurrence>,
        params: &[(Symbol, Value)],
        // Proposal 073 §2 — the slots `params` typed at a spec over a parameter fill
        // ([`instance_param_slots`]).
        instance_slots: &[(usize, Symbol)],
        arg_values: Vec<Value>,
        requirements: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<StepOutcome, EvalError> {
        if arg_values.len() != params.len() {
            return Err(EvalError::ArityMismatch {
                op: "operation call",
                expected: params.len(),
                got: arg_values.len(),
            });
        }
        if self.profiling {
            OP_PROF.with(|p| p.borrow_mut().entry(target).or_insert((0, 0)).0 += 1);
        }
        // Proposal 073 §2 — a parameter typed at a spec over a parameter is the instance its
        // slot holds: the argument, whatever the call supplied there; one handed over as the
        // node it was written as is read as the dictionary the typer stamped on it.
        let mut arg_values = arg_values;
        let mut requirements = requirements;
        for &(i, slot) in instance_slots {
            let pname = params[i].0;
            let dict = self.instance_of_argument(&mut arg_values[i], |kb| {
                format!(
                    "`{}`'s parameter `{}`",
                    kb.qualified_name_of(target),
                    kb.local_name_of(pname)
                )
            })?;
            match requirements.iter_mut().find(|(s, _)| *s == slot) {
                Some(entry) => entry.1 = dict,
                None => requirements.push((slot, dict)),
            }
        }
        let mut locals: SmallVec<[(Symbol, Value); 4]> = SmallVec::new();
        for (i, (pname, _ptype)) in params.iter().enumerate() {
            locals.push((*pname, arg_values[i].clone()));
        }
        // TCO: the current frame has nothing left to do — its expr has
        // already been fully consumed (either it WAS the apply node whose
        // args are now collected, or a var_ref that resolved to this op).
        // Replace the frame in-place instead of pushing + waiting on
        // OperationResult. This is the standard CEK-machine TCO: drop the
        // trivial continuation frame. Preserves constant activation-stack
        // depth for tail-recursive programs.
        let top = self
            .stack
            .top_mut()
            .ok_or_else(|| EvalError::Internal("enter_operation with no parent".into()))?;
        // WI-223 / WI-237: callee's frame.requirements come from
        // apply_within's expanded requirements channel. Plain `apply`
        // calls install an empty channel — a generic body's
        // `var_ref(__req_*)` read then surfaces a clear "unbound in
        // requirement position" error rather than being silently wrong.
        // type_args sequence after the sort-level requirements per
        // `operation-call-model.md` §"Operation type arguments"
        // (WI-272).
        *top = Frame {
            op: target,
            expr: body_node,
            locals,
            requirements,
            awaiting: None,
            untyped: false,
        };
        Ok(StepOutcome::Continue)
    }


    /// WI-20260903-FC2X4 — a LAMBDA THE RESOLVER PROVED, as the closure this apply can
    /// enter. Anything else is returned unchanged.
    ///
    /// A lambda written in an OPERATION body is reduced at its own site
    /// ([`Self::reduce_lambda`]) and reaches a frame as a `Value::Closure`. A lambda
    /// written in a RULE is proved by the resolver, which has no closure arena — it walks
    /// the atom's occurrence and hands `bridge_op_to_eval` a
    /// `Value::Node(Expr::Lambda { … })`. The lookup above then found a local that was
    /// neither a `Closure` nor an `OpRef`, fell through to operation resolution, and
    /// reported `unknown operation: apply1.f` — which is why
    /// `rule d(1) :- apply1(lambda (x: Int64) -> x + 1, 2) = 3` answered nothing while the
    /// same call written in an operation body answered 3.
    ///
    /// CONVERTED AT THE APPLY, NOT AT THE BRIDGE, and the difference is measured. The
    /// first cut converted every lambda argument at [`Self::call_op_bridged`], gated on
    /// the callee's declared parameter type; two things went wrong with that and both are
    /// closed by moving the conversion here:
    ///
    ///  * A `@[simp]` MACRO reaches that same entry and reads its lambda argument as
    ///    SYNTAX — `guarded_of(r: NodeOccurrence, cond: NodeOccurrence)` compiles the row
    ///    lambda into a query. Converting on the way in felled 85 rows across the whole
    ///    relation algebra. A macro never APPLIES its argument, so it never reaches here.
    ///  * A `Function`-typed parameter the callee RETURNS rather than applies
    ///    (`operation idf(f: Function[…]) -> Function[…] = f`) handed the resolver back an
    ///    opaque `Value::Closure` — not unifiable, not deep-ground, not printable — where
    ///    it had had a `Value::Node` it could carry. Nothing is converted on a
    ///    pass-through path now, so that rule binds the occurrence it always did.
    ///
    /// The captured environment is EMPTY, and that is right rather than a simplification
    /// of `reduce_lambda`'s frame snapshot: this lambda was written in a RULE, so its free
    /// names are the rule's variables, and `bridge_op_to_eval` applied σ to the occurrence
    /// and refused the call unless every argument came back deep-ground. Requirements and
    /// type arguments are empty for the same reason — a rule body carries no enclosing
    /// sort or requirement frame.
    fn closure_of_applied_lambda_node(&mut self, v: &Value) -> Value {
        let Value::Node(occ) = v else {
            return v.clone();
        };
        let Some(Expr::Lambda { param, body }) = occ.as_expr() else {
            return v.clone();
        };
        let relabel = lambda_relabel(&self.kb, occ, param);
        let handle = self.closures.alloc(super::closure::Closure {
            param_pattern: Rc::clone(param),
            body: Rc::clone(body),
            env: SmallVec::new(),
            requirements: SmallVec::new(),
            // A rule wrote it: no operation holds its source (`Closure::written_in`).
            written_in: None,
            relabel,
            result_conversion: None,
            instance_binders: occ.instance_binders(),
            lambda_type: occ.inferred_type(),
        });
        Value::Closure(handle)
    }

    /// A value being APPLIED as a function, as the callable it denotes: a lambda the
    /// resolver proved becomes a closure ([`Self::closure_of_applied_lambda_node`]), an
    /// operation's name its `OpRef` ([`Self::op_ref_of_applied_name`]). Anything else is
    /// returned unchanged.
    fn callable_of_applied_value(&mut self, v: &Value) -> Result<Value, EvalError> {
        match v {
            Value::Node(o) if occurrence_is_lambda(o) => Ok(self.closure_of_applied_lambda_node(v)),
            _ => self.op_ref_of_applied_name(v),
        }
    }

    /// An OPERATION'S NAME a rule passed as data, as the `OpRef` this apply can enter.
    /// Anything else is returned unchanged.
    ///
    /// An operation body evaluates the name where it is written ([`Self::reduce_var`]) and
    /// hands on an `OpRef`. A rule does not: `apply1(pureOp, 4, ?r)` hands `apply1` the
    /// name, on the occurrence carrier — or on the term carrier, when a fact holds it or a
    /// rule's column carries it to `?p(…)` — and the lookup above fell through to operation
    /// resolution and reported `unknown operation: apply1.f`. Converted where it is
    /// applied, as a lambda is, for the reasons [`Self::closure_of_applied_lambda_node`]
    /// gives: a macro reads its argument as syntax, and a callee that returns the function
    /// hands the resolver back the name it can carry.
    ///
    /// What the typer attached at the name (`CallClass::EtaOpRef`'s dictionary, the
    /// operation's own slots, the spread labels) is read as an operation body's eta reads
    /// it, but in a frame that binds nothing: the name was written in a rule, which has no
    /// requirement frame, and the frame on top here is the callee's — a slot it forwards
    /// would be read from the callee's channel. No program reaches one: the typer refuses a
    /// rule's reference whose dictionary would forward a slot (measured, a rule in a
    /// `requires` sort passing its sibling), so this frame makes a forward an error naming
    /// the slot rather than a read of another operation's.
    fn op_ref_of_applied_name(&mut self, v: &Value) -> Result<Value, EvalError> {
        let Some(op) = applied_operation_name(&self.kb, v) else {
            return Ok(v.clone());
        };
        let Value::Node(occ) = v else {
            return Ok(Value::OpRef {
                op,
                dict: None,
                named: None,
                spread_labels: None,
                op_reqs: None,
            });
        };
        let saved = std::mem::replace(&mut self.stack, super::frame::ActivationStack::with_cap(1));
        let op_ref = self
            .stack
            .push(Frame {
                op,
                expr: Rc::clone(occ),
                locals: SmallVec::new(),
                requirements: SmallVec::new(),
                awaiting: None,
                untyped: false,
            })
            .and_then(|()| self.eta_op_ref(op, occ));
        self.stack = saved;
        op_ref
    }

    fn enter_closure(
        &mut self,
        handle: super::value::ClosureHandle,
        args: Vec<Value>,
        // WI-20260929-6NMGQ: the dictionaries the application hands the lambda; each in
        // place of a captured one under the same slot.
        handed: SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    ) -> Result<StepOutcome, EvalError> {
        // WI-223: closure invocation overrides the uniform
        // `frame.requirements = apply_within.requirements` rule with the
        // requirements snapshotted at lambda construction. Preserves
        // lexical scope of the lambda's creation site. See
        // `docs/design/operation-call-model.md` §"Closure invocation:
        // the one runtime exception". The closure-side SmallVecs have
        // inline size 1 (most lambdas need 0–1 reqs/type-args), the
        // frame-side has 2; collect across the size boundary. Single
        // arena borrow grabs param/body/both channels at once.
        let (
            param_pattern,
            body,
            mut requirements,
            written_in,
            relabel,
            result_conversion,
            instance_binders,
        ) = handle.with(|c| {
            let reqs: SmallVec<[(Symbol, super::value::Dictionary); 2]> =
                c.requirements.iter().cloned().collect();
            (
                c.param_pattern.clone(),
                c.body.clone(),
                reqs,
                c.written_in,
                c.relabel.clone(),
                c.result_conversion.clone(),
                c.instance_binders.clone(),
            )
        });
        for (slot, dict) in handed {
            match requirements.iter_mut().find(|(s, _)| *s == slot) {
                Some(entry) => entry.1 = dict,
                None => requirements.push((slot, dict)),
            }
        }
        let arg = Self::gather_closure_arg(&param_pattern, args)?;
        // A lambda of ONE binder whose type is a labelled tuple takes the positional tuple an
        // application hands it at those labels (`Closure::relabel`, recorded from its type
        // where it was built), as an operation of one parameter does ([`Self::spread_eta_args`]).
        let arg = match &relabel {
            Some(labels) => match arg.at_tuple_labels(&self.kb, labels) {
                Ok(relabelled) => relabelled.unwrap_or(arg),
                Err(got) => {
                    return Err(EvalError::TypeMismatch {
                        expected: "the tuple a lambda of one binder was typed at",
                        got,
                    })
                }
            },
            None => arg,
        };
        let bindings = match self.match_or_wait(&param_pattern, &arg, "a lambda parameter")? {
            Some(b) => b,
            // WI-610: route the match failure through the Error handler so an
            // installed `Error[MatchFailed]` handler catches it; occurrence is
            // the closure's parameter pattern, scrutinee the argument value.
            None => return Err(self.raise_match_failed(param_pattern.clone(), arg.clone())),
        };
        let mut locals: SmallVec<[(Symbol, Value); 4]> = handle.clone_env();
        for (sym, v) in bindings {
            locals.push((sym, v));
        }
        // Proposal 073 §2 — a parameter typed at a spec over a parameter is the instance its
        // slot holds, as an operation's is ([`Self::enter_operation`]): the argument.
        for (binder, slot) in instance_binders.iter().flat_map(|b| b.iter()) {
            let Some(i) = locals.iter().rposition(|(s, _)| s == binder) else {
                return Err(EvalError::Internal(format!(
                    "a lambda's parameter `{}` is typed at a spec over a parameter, and its \
                     pattern bound no value to it",
                    self.kb.local_name_of(*binder),
                )));
            };
            let binder = *binder;
            let dict = self.instance_of_argument(&mut locals[i].1, |kb| {
                format!("a lambda's parameter `{}`", kb.local_name_of(binder))
            })?;
            match requirements.iter_mut().find(|(s, _)| s == slot) {
                Some(entry) => entry.1 = dict,
                None => requirements.push((*slot, dict)),
            }
        }
        // Proposal 073 §2 — a closure used at a type whose result is an instance: its body's
        // value is converted where it is delivered, by a frame beneath the body's.
        if let Some((conversion, receiver)) = result_conversion {
            self.suspend_and_push(
                AwaitState::Convert {
                    conversion,
                    node: None,
                    armed: false,
                    receiver,
                },
                crate::kb::node_occurrence::bottom_node(),
            )?;
        }
        // TCO: same rationale as enter_operation. A closure call in any
        // position is a tail call relative to its own apply frame. The frame
        // reports the operation that WROTE the lambda (WI-20261017-JRHZ0,
        // `Closure::written_in`), and a rule's lambda, which no operation wrote,
        // its caller's — `op` is for error reporting and profiling only.
        let top = self
            .stack
            .top_mut()
            .ok_or_else(|| EvalError::Internal("enter_closure with no parent".into()))?;
        let op = written_in.unwrap_or(top.op);
        *top = Frame {
            op,
            expr: body,
            locals,
            requirements,
            awaiting: None,
            // A lambda a rule wrote runs text no operation body holds.
            untyped: written_in.is_none(),
        };
        Ok(StepOutcome::Continue)
    }

    /// Proposal 027.4 — enter an `Error.reify` boundary: run `body` with a marker
    /// beneath it that a raise unwinds to.
    ///
    /// THE FRAME IS THE MECHANISM (047 §4, *"`reset` is a frame"*). The frame on
    /// top here is the one that collected this call's arguments, and it has
    /// nothing left to reduce — which is exactly why [`Self::enter_operation`]
    /// REPLACES it (TCO). `reify` is the one dispatch that must not: the frame is
    /// suspended on [`AwaitState::ReifyBoundary`] instead, and the thunk runs
    /// ABOVE it, so `run()` has something to find. What that costs is one ordinary
    /// suspension — [`Self::suspend_and_push`], the same call five other await
    /// states make — and no more: no activation-stack snapshot and no
    /// continuation, because `Error` is 047 §5's degenerate fragment, abort or
    /// return, never resume.
    ///
    /// The two exits meet again immediately. A normal delivery wraps the value as
    /// `ok(v)` ([`Self::deliver`]'s `ReifyBoundary` arm); a raise truncates to
    /// this frame and delivers `err(payload)` ([`Self::recover_at_reify_boundary`]).
    /// Both then pop the boundary and hand a `Result` to its parent.
    ///
    /// WHAT IS DELIBERATELY DROPPED: the call's `requirements`. The channel is keyed by
    /// `Error.reify`'s own op-scoped symbols and the thunk is a separate operation with its
    /// own, so FORWARDING it to the thunk would install the wrong parameters. Its one slot,
    /// `requires TypePattern[T = T1]`, is KEPT on the boundary instead — it is the pattern
    /// the boundary catches by.
    fn enter_reify_boundary(
        &mut self,
        arg_values: &[Value],
        requirements: &[(Symbol, super::value::Dictionary)],
    ) -> Result<StepOutcome, EvalError> {
        // EVERYTHING THAT CAN REFUSE THIS CALL RUNS BEFORE ANYTHING IS INSTALLED,
        // so a bad call is a plain error over an untouched stack. Both refusals
        // are reachable from source: a row-polymorphic arrow slot does not refuse
        // a non-callable argument at load, so `Error.reify(42)` reaches here.
        let [body] = arg_values else {
            return Err(EvalError::ArityMismatch {
                op: "Error.reify",
                expected: 1,
                got: arg_values.len(),
            });
        };
        // WI-20260903-FC2X4 — a lambda the RESOLVER proved rides on the
        // occurrence carrier; it becomes a closure where it is applied, as it
        // does for an ordinary HOF argument — and an operation's name its `OpRef`.
        let body = self.callable_of_applied_value(body)?;
        if !matches!(body, Value::Closure(_) | Value::OpRef { .. }) {
            return Err(EvalError::TypeMismatch {
                expected: "a callable value (a lambda or an operation reference)",
                got: body.type_name().to_string(),
            });
        }
        // THE PATTERN THIS BOUNDARY CATCHES BY — the DICTIONARY `Error.reify`'s own
        // `requires TypePattern[T = T1]` put in this call's requirement channel (proposal
        // 071 §1.4). No grounding walk and no per-frame type-argument channel: the evidence
        // travels the way every other requirement does, which is what lets it cross a
        // GENERIC caller — `catchIt[P]` declares `requires TypePattern[T = P]` and its own
        // call sites fill that slot, one hop per level. It is KEPT, not read: a raise asks
        // its `admits` ([`Self::boundary_admits`]), the API of the spec the boundary
        // requires, so no sub-dictionary is read by position and whichever row of
        // `TypePattern` the dictionary is answers for itself.
        //
        // KEYED BY THE SLOT THE LAYER RESOLVED ONCE (`reify_payload_slot`), never by
        // spelling `__req_typepattern` or `0` here. Read by name or position, a clause
        // renamed in `effects.anthill` would read as a call that handed no evidence, and
        // every boundary in the program would refuse to run naming its caller. Resolved at
        // layer construction it is a missing symbol, the layer is `None`, and `Error.reify`
        // fails loudly as a body-less operation instead.
        //
        // A TYPED CALL ARRIVES WITH ITS EVIDENCE: a `reify` whose `T1` has no `TypePattern`
        // evidence is a LOAD ERROR naming the clause to add — in an operation body, and in a
        // rule body (`build_op_scoped_dicts`, whose rule-body gate refuses a slot of a spec
        // with an abstract member that the provider facts do not determine); and a tuple or
        // arrow payload, which has no instance, is refused at the call in both
        // (`former_carrier`). What is refused below is evidence no typer built.
        let Some((slot, admits, pattern_provider, target)) = self
            .error_layer
            .as_ref()
            .map(|l| (l.reify_payload_slot, l.admits, l.pattern_provider, l.admits_member))
        else {
            return Err(EvalError::Internal(
                "enter_reify_boundary: entered with no error layer".into(),
            ));
        };
        // NO EVIDENCE IS NO BOUNDARY. Each way the pattern can be missing is refused here,
        // before anything is installed, and none is read as "cannot narrow", which would
        // catch every payload, including a label the thunk's row leaves to the caller.
        //
        // TWO ROUTES ARRIVE WITH NONE, and the account names both: a host entry that hands
        // none, and a call entered from its argument VALUES — the SLD bridge running a
        // generic catcher a rule body cites — whose arguments do not pin the payload, so
        // nothing derived the slot and the catcher forwarded none. (Until WI-20261016-YM8HD
        // the bridge kept that slot as an absence marker, read by a gate keyed on the spec
        // `ErrorTag`; the boundary's own refusal is what remains.)
        let Some((_, pattern)) = requirements.iter().find(|(n, _)| *n == slot) else {
            return Err(EvalError::ReifyPayloadUnread {
                detail: "`anthill.prelude.Error.reify` was entered with no `TypePattern` \
                         evidence of the payload type it catches: its caller had none to \
                         hand — a host entry, or a call whose arguments do not pin the \
                         payload. Call it from an operation, or with arguments that pin the \
                         payload"
                    .to_owned(),
            });
        };
        // THE EVIDENCE MUST BE A `TypePattern` INSTANCE, and that is asked HERE, before the
        // thunk runs: asked only at the first raise, the refusal would come after the thunk
        // had done its work.
        //
        // The `impl` is asked: the one row's provider, `TypeValuePattern`, for no other row of
        // `TypePattern` may be written (071 §1.2). (A dictionary always names a provider,
        // WI-20261216-N0XG2: no marker is asked about first.) MEASURED, two things that are
        // not: a host entry into an operation of a sort that declares `requires TypePattern[T =
        // P]` handed the sort's own dictionary for the sort's chain (then a stand-in), and the
        // raise died `OperationBodyMissing: anthill.reflect.TypePattern.admits` past
        // a thunk that had run; and where that sort also writes `provides
        // TypeValuePattern[T = P]`, so that it provides `TypePattern` through it, its own
        // `admits` was dispatched to and decided every catch (found by /code-review). The
        // member the row's dictionary dispatches `admits` to is the layer's, resolved once.
        //
        // WHAT IS NOT ASKED HERE is the evidence beneath the `impl` — the `TypeValue` of `T`
        // the row's member reads. It is read when a raise asks.
        let provider = pattern.impl_sort();
        if self.kb.canonical_sort_sym(provider) != self.kb.canonical_sort_sym(pattern_provider) {
            return Err(EvalError::ReifyPayloadUnread {
                detail: format!(
                    "`anthill.prelude.Error.reify` was handed `{}`'s dictionary as its \
                     `TypePattern` evidence, which is no instance of `TypePattern`, so it is no \
                     pattern to catch by — the sort's own dictionary a host entry hands for a \
                     sort-level `requires`. Call it from an operation, which hands the evidence \
                     its caller built",
                    self.kb.qualified_name_of(provider),
                ),
            });
        }
        if self.builtins.contains_key(&target) || self.cached_operation_body(target).is_none() {
            return Err(EvalError::Internal(format!(
                "enter_reify_boundary: `{}` answers `TypePattern.admits` with no anthill body; \
                 the boundary enters it as an operation",
                self.kb.qualified_name_of(target)
            )));
        }
        let pattern = super::frame::BoundaryPattern {
            admits: target,
            requirements: self.expand_dispatching_dict(admits, target, pattern)?,
        };

        // The profiler counts this the way `enter_operation` counts an ordinary
        // entry; without it `Error.reify` appears in neither `ANTHILL_PROFILE`
        // table, and the boundary and thunk frames carry the PARENT's `op`, so
        // their reductions are attributed to the enclosing operation and the one
        // tool for locating a boundary's cost cannot see it.
        if self.profiling {
            if let Some(layer) = self.error_layer.as_ref() {
                let sym = layer.reify;
                OP_PROF.with(|p| p.borrow_mut().entry(sym).or_insert((0, 0)).0 += 1);
            }
        }
        // The pushed frame is a PLACEHOLDER the entry below REPLACES in place —
        // both `enter_closure` and `enter_operation` rewrite the top frame — so
        // the thunk's body ends up one frame above the boundary. `Expr::Bottom`
        // because it must never reduce: if a future callable arm ever entered a
        // frame by PUSHING instead of replacing, that surfaces as a loud
        // `Internal` rather than as a boundary answering its own placeholder.
        self.suspend_and_push(
            AwaitState::ReifyBoundary { pattern },
            crate::kb::node_occurrence::bottom_node(),
        )?;
        self.apply_callable_value(body, Vec::new(), SmallVec::new())
    }

    /// The `Type` a raise carries, built for the boundaries that ask
    /// ([`Self::recover_at_reify_boundary`]): the type its evidence names. For a raise whose
    /// type is not known ([`super::RaisedType::Unknown`]), a type pattern's open slot
    /// (`KnowledgeBase::pattern_slot`), which the pattern test reads as a type not known
    /// where it is asked about: only a pattern open there, `?`, admits it (proposal 071
    /// §1.6).
    pub(super) fn raised_type_value(&mut self, raised_type: &super::RaisedType) -> Result<Value, EvalError> {
        match raised_type {
            super::RaisedType::Evidence(evidence) => {
                let t = super::builtins::type_of_dictionary(self, evidence)?;
                Ok(Value::term(t))
            }
            super::RaisedType::Unknown => match self.error_layer.as_ref() {
                Some(layer) => Ok(Value::term(layer.open_slot)),
                None => Err(EvalError::Internal(
                    "raised_type_value: a raise reached a boundary with no error layer".into(),
                )),
            },
        }
    }

    /// Proposal 027.4 — build one arm of the `Result` a boundary delivers.
    ///
    /// Through [`Self::finish_constructor`], the same producer a source-written
    /// `ok(x)` goes through, because an entity's SHAPE IS ITS IDENTITY
    /// (WI-20260827-T2470): the positional→named desugar and the declared-field
    /// canonicalization are what let `case ok(v)` destructure this value and what
    /// make it hash-cons and discrim-match as the one the constructor syntax
    /// builds. Rebuilding the `Value::Entity` here would be a second copy of that
    /// rule, free to drift from it.
    fn build_result_arm(&mut self, ctor: Symbol, v: Value) -> Result<Value, EvalError> {
        match self.finish_constructor(ctor, false, vec![v], Vec::new())? {
            StepOutcome::Deliver(value) => Ok(value),
            _ => Err(EvalError::Internal(
                "finish_constructor did not deliver a value for a Result arm".into(),
            )),
        }
    }

    /// Proposal 027.4 — the raise half of the boundary: catch `err` at the
    /// innermost `reify` this `run()` owns, or hand the error back untouched.
    ///
    /// ONLY [`EvalError::Raised`] is caught. `Internal`, `StepsExhausted`,
    /// `UnhandledEffect`, `HandlerError` and the rest propagate — a
    /// reify boundary handles the `Error` EFFECT, not interpreter faults.
    ///
    /// AND IT CATCHES ONLY WHAT THE BOUNDARY IS TYPED AT. A body declaring
    /// `{Error[Boom], Error[Other]}` reified at `T1 = Boom` has the second label left in
    /// the CALLER's row by the typer, and this is where the runtime says the same: the
    /// scan takes the innermost boundary whose pattern ADMITS the payload
    /// ([`Self::boundary_admits`]), and a raise no boundary admits propagates out of the
    /// run carrying its own payload. Every boundary judges: one with no pattern is refused
    /// where it would be installed ([`super::frame::AwaitState::ReifyBoundary`]'s
    /// `pattern`).
    ///
    /// On success the boundary frame is left on TOP and no longer awaiting, so
    /// the caller delivers the returned `err(payload)` FROM it: `deliver` pops
    /// the boundary and cascades to its parent, which is the same last step the
    /// success path takes.
    fn recover_at_reify_boundary(
        &mut self,
        e: EvalError,
        floor: usize,
    ) -> Result<Value, EvalError> {
        let EvalError::Raised {
            payload,
            raised_type,
        } = &e
        else {
            return Err(e);
        };
        let Some(err_ctor) = self.error_layer.as_ref().map(|l| l.result_err) else {
            return Err(e);
        };
        // The innermost boundary that ADMITS this payload — not simply the innermost.
        // A `reify` typed at `Boom` does not discharge `Error[Other]`; the row says so
        // (the label stays in the caller's, and the typer refuses a caller that omits
        // it), and this is where the runtime says the same. A raise the boundary
        // declines travels past it, exactly as it would past a frame that is not a
        // boundary at all.
        //
        // The candidates' indices are collected before any is asked: asking runs anthill
        // code (`admits`) on this stack — where the raise's frames were, those discarded
        // first — and the scan must not hold the stack while it does.
        //
        // THE TYPE ASKED ABOUT IS THE ONE THE RAISE CARRIES (071 §1.3), built only where some
        // boundary may ask — once per run the raise crosses, a host call back into anthill
        // being a run of its own: the type its `TypeValue` evidence names,
        // arguments and all, so a boundary at `Box[V = Int64]` declines a raised
        // `Box[V = String]` (WI-20260911-3MV2C). Until stage (d) it was the raised value's
        // head sort, arguments left out — a value records the sort its constructor belongs to
        // and none of the type arguments it was built at — and a pattern at any arguments
        // admitted it.
        //
        // A RAISE OF THE UNKNOWN TYPE (a bare `Error` row's host function, a host handler's
        // throw) IS CAUGHT ONLY BY A BOUNDARY WHOSE PATTERN IS `?` — the one the typer builds
        // over a thunk whose only `Error` label is the bare one (071 §1.6) — and every other
        // boundary lets it pass outward. Catching it at a boundary typed otherwise was measured WRONG in
        // the shape it had before stage (d), a raised value whose sort could not be read: a
        // boundary has been told what it discharges, and the row told the OUTER boundary
        // about everything else.
        // On a fixture that loaded clean at the time — `innerAtBoom` at `T1 = Boom` declaring
        // a tuple label as escaping, wrapped in a `reify` typed at that tuple — catching gave
        // `ok` at the outer boundary and `err(Tuple{…})` at the inner: the inner stole a label
        // the row had assigned to the outer. No row discharges a bare `Error` label either,
        // so such a raise leaves the run as the raise it is, which is what its row says.
        let boundaries = self.stack.reify_boundaries(floor);
        if boundaries.is_empty() {
            return Err(e);
        }
        let raised = payload.clone();
        let raised_type = self.raised_type_value(raised_type)?;
        let mut accepted = None;
        for idx in boundaries {
            let Some(pattern) = self.stack.boundary_pattern(idx).cloned() else {
                return Err(EvalError::Internal(format!(
                    "recover_at_reify_boundary: frame {idx} is no boundary"
                )));
            };
            // The frames above this boundary are the raise's, dead whichever boundary takes
            // it; they go before the question, which runs anthill code on this stack.
            self.stack.discard_above_boundary(idx);
            if self.boundary_admits(pattern, &raised_type)? {
                accepted = Some(idx);
                break;
            }
        }
        let Some(idx) = accepted else {
            return Err(e);
        };
        let caught = self.build_result_arm(err_ctor, raised)?;
        self.stack.unwind_to_boundary(idx);
        Ok(caught)
    }

    /// Does the boundary whose pattern is `pattern` admit `raised_type`? Proposal 071 §1.4:
    /// the boundary asks `TypePattern.admits` of the dictionary it requires — the member and
    /// frame resolved from it where the boundary was installed
    /// (`Interpreter::enter_reify_boundary`), the dispatch a body's
    /// `TypePattern.admits[T = T1](t)` makes — so the answer is the API's, and no
    /// sub-dictionary is read by position. `TypePattern`'s one row is `TypeValuePattern`'s,
    /// whose `admits` asks `anthill.reflect.type_admits` with `T` read as a value.
    ///
    /// A WIDER BOUNDARY ADMITS A NARROWER RAISE: `type_admits` climbs what a sort refines
    /// through `requires`, which is the direction `labels_match_by_subsumption` applies to
    /// the ROW, `Error`'s payload being declared `Covariant` (`anthill.reflect.typing`).
    /// If the runtime declined such a raise it would escape an operation the typer has
    /// already typed effect-free.
    ///
    /// An `admits` that does not answer — a pair `type_admits` does not judge — is that
    /// error, propagated: a raise that no boundary can be asked about is not one a boundary
    /// declined.
    fn boundary_admits(
        &mut self,
        pattern: super::frame::BoundaryPattern,
        raised_type: &Value,
    ) -> Result<bool, EvalError> {
        let answer = self.invoke_op_with_requirements(
            pattern.admits,
            std::slice::from_ref(raised_type),
            pattern.requirements,
        )?;
        crate::kb::term_view::TermView::literal_bool(&answer, &self.kb).ok_or_else(|| {
            EvalError::Internal(format!(
                "boundary_admits: `{}` answered `{}`, not a Bool",
                self.kb.qualified_name_of(pattern.admits),
                answer.type_name(),
            ))
        })
    }

    /// [`match_pattern`] with 068 §2's third answer: a pattern that would TEST one of the
    /// caller's unknowns ([`Interpreter::bridge_unknowns`]) neither matches nor fails — the
    /// evaluation suspends, and the resolver asks again once the variable is bound. Read
    /// as a failure, `match` went on to the next arm and `let` raised `match_failed`.
    fn match_or_wait(
        &self,
        pattern: &Rc<NodeOccurrence>,
        value: &Value,
        what: &str,
    ) -> Result<Option<super::pattern::Bindings>, EvalError> {
        self.pattern_read_unknown.set(false);
        match match_pattern(self, pattern, value) {
            Some(b) => Ok(Some(b)),
            None if self.pattern_read_unknown.get() => Err(self.reads_unknown(what)),
            None => Ok(None),
        }
    }

    /// WI-20260907-0QV5A — the ARM SCAN of a `match`, shared by the two states
    /// that enter it: [`AwaitState::MatchDispatch`], when the scrutinee has just
    /// been computed, and [`AwaitState::MatchGuard`], when a guarded arm's guard
    /// answered `false` and the scan must resume at the arms AFTER it. One
    /// function rather than two because a fallthrough is the same scan over a
    /// shorter list — written twice, the resumed half would be free to drift from
    /// the first on the pre-filter, on the binding install, and on where the
    /// `MatchFailed` anchor comes from.
    ///
    /// `branches` is CONSUMED: the arm that matches is taken out of it and the
    /// arms after it become the `rest` a guard's fallthrough resumes at, so the
    /// resumed scan cannot re-offer an arm that already declined.
    ///
    /// Callers must have already popped the frame that delivered `scrutinee`, so
    /// `self.stack.top()` is the frame owning the `match`.
    fn scan_match_arms(
        &mut self,
        mut branches: Vec<MatchBranch>,
        scrutinee_occ: Rc<NodeOccurrence>,
        scrutinee: Value,
    ) -> Result<StepOutcome, EvalError> {
        let scrutinee_functor = value_functor(&self.kb, &scrutinee);
        for i in 0..branches.len() {
            // WI-511: branch.pattern is a Pattern-kind occurrence, read directly
            // by `match_pattern` / `constructor_pattern_name` — no
            // `pattern_to_term` bridge. Cheap pre-filter: a constructor-pattern
            // functor mismatch skips the full match attempt. `functor_matches`
            // collapses short vs. qualified — `wis(_, _)` patterns compare equal
            // to host-built `…FileBasedWorkitemStore.wis` values.
            if let (Some(pat_name), Some(scr_name)) = (
                constructor_pattern_name(&branches[i].pattern),
                scrutinee_functor,
            ) {
                if !super::pattern::functor_matches(&self.kb, pat_name, scr_name) {
                    continue;
                }
            }
            let Some(bindings) =
                self.match_or_wait(&branches[i].pattern, &scrutinee, "a `match` arm")?
            else {
                continue;
            };
            // The tail is split only on the GUARDED path, which is the only one
            // that reads it. Splitting unconditionally would MOVE every remaining
            // arm into a fresh `Vec` on the ordinary path that never looks at it,
            // and `match` is this interpreter's hot form — `case some(x) -> …
            // case none -> …` takes a non-final arm on every call.
            let Some(guard) = branches[i].guard.take() else {
                let body = Rc::clone(&branches[i].body);
                let top = self.stack.top_mut().unwrap();
                for (sym, val) in bindings {
                    top.locals.push((sym, val));
                }
                top.expr = body;
                return Ok(StepOutcome::Continue);
            };
            let rest = branches.split_off(i + 1);
            let body = branches
                .pop()
                .expect("split_off(i + 1) leaves arm i last")
                .body;
            // The guard runs in a CHILD frame whose locals are this frame's plus
            // the arm's own pattern bindings — they are what a guard reads
            // (`case x | eq(x, 1)` reads `x`) — and putting them ONLY on the child
            // is what makes a false guard's fallthrough discard them for free:
            // delivery pops that frame, and the arms in `rest` are then scanned
            // against a frame that never saw `x`.
            let mut ctx = self.stack.top().unwrap().child_context();
            ctx.locals.extend(bindings.iter().cloned());
            let top = self.stack.top_mut().unwrap();
            top.awaiting = Some(AwaitState::MatchGuard {
                bindings,
                body,
                rest,
                scrutinee,
                scrutinee_occ,
            });
            self.stack.push(child_frame(ctx, guard))?;
            return Ok(StepOutcome::Continue);
        }
        // WI-610: no arm matched — route through the Error handler with the
        // scrutinee occurrence and the failing value. Reached both when no
        // PATTERN fit and when every arm that fit was guarded and declined, which
        // is the same exhaustion and must not quietly fall into the last arm.
        Err(self.raise_match_failed(scrutinee_occ, scrutinee))
    }

    /// Deliver a computed value to the frame beneath `top` (or finish the
    /// computation when the pop reaches this run's `floor`). Loops internally to
    /// cascade through `OperationResult` pass-throughs and through builtin
    /// dispatches that themselves produce values.
    ///
    /// WI-20260913-2858G — THE RUN ENDS AT ITS OWN FLOOR, NOT AT AN EMPTY STACK. A
    /// builtin's `interp.call` pushes onto the LIVE stack (027.4's `floor` note), so
    /// the frames beneath its base belong to the run that invoked the builtin — a
    /// caller mid-`step`, awaiting nothing. Ending only on an empty stack popped past
    /// the nested run's base and delivered into that caller: `Internal("deliver:
    /// parent frame had no awaiting state")` for every host function that calls back
    /// into anthill from inside a body. For a top-level run the floor is 0, and
    /// reaching it IS the empty stack, so nothing changes there.
    fn deliver(&mut self, mut v: Value, floor: usize) -> Result<StepOutcome, EvalError> {
        loop {
            // LOUD, NOT SILENT, when there is nothing of this run left to pop: popping
            // anyway would discard a frame that belongs to the CALLER and still answer
            // `Done`, and the lost frame would surface somewhere unrelated.
            if self.stack.depth() <= floor {
                return Err(EvalError::Internal(
                    "deliver: no frame of this run is left to deliver from".into(),
                ));
            }
            self.stack.pop();
            if self.stack.depth() == floor {
                return Ok(StepOutcome::Done(v));
            }
            let top = self.stack.top_mut().expect("a stack above its floor has a top frame");
            let state = top.awaiting.take().ok_or_else(|| {
                EvalError::Internal("deliver: parent frame had no awaiting state".into())
            })?;
            match state {
                AwaitState::ChooseBranch {
                    then_branch,
                    else_branch,
                } => {
                    // WI-20260827-3ZNBC — the condition is read for WHAT IT DENOTES,
                    // not which variant carries it. This used to be `Value::as_bool`,
                    // an INHERENT accessor that saw `Value::Bool` alone, so an `if`
                    // over a condition that arrived on a handle — a relation column
                    // typed `Bool`, a bridged operand — died `TypeMismatch { expected:
                    // "Bool", got: "Term" }` on a value that plainly denoted one.
                    // (WI-20260827-14EV6 has since DELETED that accessor and its two
                    // siblings, so the narrow read cannot be written back here by
                    // accident; `literal_bool` is now the only spelling.)
                    //
                    // The `top` borrow is dropped before `self.kb` is read and the
                    // frame re-acquired after — the same shape `AwaitState::LetBind`
                    // below already uses to call `match_pattern(self, …)`.
                    let cond = {
                        use crate::kb::term_view::TermView;
                        v.literal_bool(&self.kb)
                    };
                    let chosen = match cond {
                        Some(true) => then_branch,
                        Some(false) => else_branch,
                        None if self.is_unknown(&v) => {
                            return Err(self.reads_unknown("an `if` condition"))
                        }
                        None => {
                            return Err(EvalError::TypeMismatch {
                                expected: "Bool",
                                got: v.type_name().to_string(),
                            })
                        }
                    };
                    let top = self
                        .stack
                        .top_mut()
                        .expect("the frame awaiting a branch is still on the stack");
                    top.expr = chosen;
                    return Ok(StepOutcome::Continue);
                }
                AwaitState::LetBind { pattern, body } => {
                    // Hoist the pattern-match result out of the borrow so we
                    // don't hold a `&self` while we mutate `top.locals`.
                    // WI-610: a `let` pattern that doesn't match routes through
                    // the Error handler (occurrence = the let pattern).
                    let bindings = match self.match_or_wait(&pattern, &v, "a `let` pattern")? {
                        Some(b) => b,
                        None => return Err(self.raise_match_failed(pattern.clone(), v.clone())),
                    };
                    let top = self.stack.top_mut().unwrap();
                    for (sym, val) in bindings {
                        top.locals.push((sym, val));
                    }
                    top.expr = body;
                    return Ok(StepOutcome::Continue);
                }
                AwaitState::MatchDispatch {
                    branches,
                    scrutinee_occ,
                } => {
                    return self.scan_match_arms(branches, scrutinee_occ, v);
                }
                // WI-20260907-0QV5A: the guard of an arm whose pattern already
                // matched has answered. See [`AwaitState::MatchGuard`].
                AwaitState::MatchGuard {
                    bindings,
                    body,
                    rest,
                    scrutinee,
                    scrutinee_occ,
                } => {
                    // Read for WHAT IT DENOTES, not which carrier holds it — the
                    // same `literal_bool` the `if` condition uses two arms up, and
                    // for the same reason (WI-20260827-3ZNBC): a guard whose value
                    // arrived on a handle denotes a `Bool` as plainly as a
                    // `Value::Bool` does.
                    let held = {
                        use crate::kb::term_view::TermView;
                        v.literal_bool(&self.kb)
                    };
                    match held {
                        Some(true) => {
                            let top = self.stack.top_mut().unwrap();
                            for (sym, val) in bindings {
                                top.locals.push((sym, val));
                            }
                            top.expr = body;
                            return Ok(StepOutcome::Continue);
                        }
                        // FALLTHROUGH: this arm declined after its pattern fit, so
                        // the scan resumes at the NEXT arm — and `bindings` are
                        // dropped here rather than installed, which is what keeps
                        // them out of a later arm's environment. Running out of
                        // arms raises `MatchFailed` inside `scan_match_arms`, the
                        // same exhaustion an unmatched scrutinee gets.
                        Some(false) => return self.scan_match_arms(rest, scrutinee_occ, scrutinee),
                        // A non-`Bool` guard is a LOAD error for a source `match`
                        // since WI-20260824-Q0093 (`typing.rs`'s
                        // `boolean_position_error` checks the guard's destination
                        // through the predicate an argument gets). Reported as the
                        // user-facing mismatch the `if` condition gets rather than
                        // as an `Internal`, because not every match that reaches
                        // eval came through that check: `term_to_occurrence`
                        // rebuilds an `Expr::Match` from a reflect `Term`
                        // (`node_occurrence.rs`'s `BuildFrame::Match`), and a rule
                        // body lowered by `convert_term` never visits the
                        // operation-expression typing path at all.
                        None if self.is_unknown(&v) => {
                            return Err(self.reads_unknown("a `match` guard"))
                        }
                        None => {
                            return Err(EvalError::TypeMismatch {
                                expected: "Bool",
                                got: v.type_name().to_string(),
                            })
                        }
                    }
                }
                AwaitState::ApplyArgs {
                    target,
                    mut buffered,
                    mut remaining,
                    law,
                } => {
                    buffered.push(v);
                    if remaining.is_empty() {
                        if law && self.identical_operands(&buffered) {
                            return Ok(StepOutcome::Deliver(Value::Bool(true)));
                        }
                        return self.dispatch_call(target, buffered);
                    }
                    let next_expr = remaining.remove(0);
                    let top = self.stack.top_mut().unwrap();
                    top.awaiting = Some(AwaitState::ApplyArgs {
                        target,
                        buffered,
                        remaining,
                        law,
                    });
                    let ctx = self.stack.top().unwrap().child_context();
                    self.stack.push(child_frame(ctx, next_expr))?;
                    return Ok(StepOutcome::Continue);
                }
                AwaitState::InstanceApplyArgs {
                    spec_op,
                    abstract_sort,
                    member,
                    mut buffered,
                    mut remaining,
                    filled,
                } => {
                    buffered.push(v);
                    if remaining.is_empty() {
                        return self.dispatch_on_instance(spec_op, abstract_sort, member, buffered, filled);
                    }
                    let next_expr = remaining.remove(0);
                    let top = self.stack.top_mut().unwrap();
                    top.awaiting = Some(AwaitState::InstanceApplyArgs {
                        spec_op,
                        abstract_sort,
                        member,
                        buffered,
                        remaining,
                        filled,
                    });
                    let ctx = self.stack.top().unwrap().child_context();
                    self.stack.push(child_frame(ctx, next_expr))?;
                    return Ok(StepOutcome::Continue);
                }
                AwaitState::ApplyWithinArgs {
                    target,
                    mut buffered,
                    mut remaining,
                    requirements,
                    pair_at,
                    law,
                } => {
                    buffered.push(v);
                    if remaining.is_empty() {
                        if law && self.identical_operands(&buffered) {
                            return Ok(StepOutcome::Deliver(Value::Bool(true)));
                        }
                        if let Some(pair) = pair_at {
                            let (dict, positions) = *pair;
                            for i in positions {
                                if let Some(slot) = buffered.get_mut(i) {
                                    let raw = std::mem::replace(slot, Value::Unit);
                                    *slot = self.pair_with(dict.clone(), raw)?;
                                }
                            }
                        }
                        return self.dispatch_call_with_requirements(
                            target,
                            buffered,
                            requirements,
                        );
                    }
                    let next_expr = remaining.remove(0);
                    let top = self.stack.top_mut().unwrap();
                    top.awaiting = Some(AwaitState::ApplyWithinArgs {
                        target,
                        buffered,
                        remaining,
                        requirements,
                        pair_at,
                        law,
                    });
                    let ctx = self.stack.top().unwrap().child_context();
                    self.stack.push(child_frame(ctx, next_expr))?;
                    return Ok(StepOutcome::Continue);
                }
                AwaitState::ConstructorArgs {
                    ctor_sym,
                    is_tuple_literal,
                    mut buffered_pos,
                    mut buffered_named,
                    mut remaining,
                } => {
                    // First entry in `remaining` names the arg we just evaluated.
                    let (current_name, _placeholder_occ) = remaining.remove(0);
                    classify_ctor_arg(
                        &self.kb,
                        ctor_sym,
                        is_tuple_literal,
                        &self.reflect,
                        current_name,
                        v,
                        &mut buffered_pos,
                        &mut buffered_named,
                    );
                    if remaining.is_empty() {
                        return self.finish_constructor(
                            ctor_sym,
                            is_tuple_literal,
                            buffered_pos,
                            buffered_named,
                        );
                    }
                    let (next_name, next_expr) = remaining[0].clone();
                    // The currently-in-flight entry's placeholder is the
                    // occurrence we're about to push. The name flows with
                    // the value when it comes back.
                    let pushed_expr = next_expr.clone();
                    remaining[0] = (next_name, next_expr);
                    let top = self.stack.top_mut().unwrap();
                    top.awaiting = Some(AwaitState::ConstructorArgs {
                        ctor_sym,
                        is_tuple_literal,
                        buffered_pos,
                        buffered_named,
                        remaining,
                    });
                    let ctx = self.stack.top().unwrap().child_context();
                    self.stack.push(child_frame(ctx, pushed_expr))?;
                    return Ok(StepOutcome::Continue);
                }
                AwaitState::SortTypeArgs {
                    sort_sym,
                    mut buffered_pos,
                    mut buffered_named,
                    mut remaining,
                } => {
                    // WI-707: same one-at-a-time pump as `ConstructorArgs` — the
                    // first entry of `remaining` names the argument just evaluated.
                    // No `classify_ctor_arg`: a type argument is placed by its own
                    // name/position, with no declared-field lookup to reconcile
                    // against (a sort's type params are not entity fields).
                    let (current_name, _placeholder_occ) = remaining.remove(0);
                    match current_name {
                        Some(n) => buffered_named.push((n, v)),
                        None => buffered_pos.push(v),
                    }
                    if remaining.is_empty() {
                        return self.finish_sort_type(sort_sym, buffered_pos, buffered_named);
                    }
                    let (next_name, next_expr) = remaining[0].clone();
                    let pushed_expr = next_expr.clone();
                    remaining[0] = (next_name, next_expr);
                    let top = self.stack.top_mut().unwrap();
                    top.awaiting = Some(AwaitState::SortTypeArgs {
                        sort_sym,
                        buffered_pos,
                        buffered_named,
                        remaining,
                    });
                    let ctx = self.stack.top().unwrap().child_context();
                    self.stack.push(child_frame(ctx, pushed_expr))?;
                    return Ok(StepOutcome::Continue);
                }
                AwaitState::RelationArgs {
                    ref_sym,
                    mut buffered_pos,
                    mut buffered_named,
                    mut remaining,
                    requirements,
                } => {
                    // WI-714: same one-at-a-time pump as `SortTypeArgs` — the first
                    // entry of `remaining` names the argument just evaluated.
                    let (current_name, _placeholder_occ) = remaining.remove(0);
                    match current_name {
                        Some(n) => buffered_named.push((n, v)),
                        None => buffered_pos.push(v),
                    }
                    if remaining.is_empty() {
                        return Ok(StepOutcome::Deliver(self.build_relation_value(
                            ref_sym,
                            &buffered_pos,
                            &buffered_named,
                            &requirements,
                        )?));
                    }
                    let (next_name, next_expr) = remaining[0].clone();
                    let pushed_expr = next_expr.clone();
                    remaining[0] = (next_name, next_expr);
                    let top = self.stack.top_mut().unwrap();
                    top.awaiting = Some(AwaitState::RelationArgs {
                        ref_sym,
                        buffered_pos,
                        buffered_named,
                        remaining,
                        requirements,
                    });
                    let ctx = self.stack.top().unwrap().child_context();
                    self.stack.push(child_frame(ctx, pushed_expr))?;
                    return Ok(StepOutcome::Continue);
                }
                // Proposal 073 §2 — the node this frame waited on has its value; convert it
                // and deliver it on, as the node's own value.
                AwaitState::Convert {
                    conversion,
                    receiver,
                    ..
                } => {
                    v = self.apply_instance_conversion(&conversion, v, receiver.as_ref())?;
                    continue;
                }
                AwaitState::OperationResult => {
                    // Body produced a value — that's this apply's result.
                    // Cascade: loop again to pop this frame and deliver `v`
                    // further.
                    continue;
                }
                // Proposal 027.4 — the thunk returned WITHOUT raising, so the
                // boundary's value is `ok(v)`. Then cascade exactly as
                // `OperationResult` does: pop the boundary and hand the `Result`
                // to its parent. The raise path
                // ([`Self::recover_at_reify_boundary`]) rejoins at that same
                // step with `err(payload)`, so the boundary is answered once and
                // in one shape either way.
                AwaitState::ReifyBoundary { .. } => {
                    // The layer is all-or-nothing and `reify` could not have been
                    // dispatched without it, so this frame cannot exist without an
                    // `ok`. Loud rather than assumed, per the house rule.
                    let ok_ctor = self.error_layer.as_ref().map(|l| l.result_ok).ok_or_else(|| {
                        EvalError::Internal(
                            "a reify boundary is on the stack but the Error layer is not resolved"
                                .into(),
                        )
                    })?;
                    v = self.build_result_arm(ok_ctor, v)?;
                    continue;
                }
            }
        }
    }

    /// WI-707: begin evaluating a SORT-headed application's type arguments —
    /// `Cell[V = Int64]`, `Map[K = String, V = Cell]`. Mirrors
    /// [`Interpreter::start_constructor`]'s one-arg-at-a-time pump (see
    /// [`AwaitState::SortTypeArgs`] for why the arguments are evaluated rather than
    /// read off the syntax); [`Interpreter::finish_sort_type`] assembles the result.
    ///
    /// A bare sort carrying no arguments never reaches here — `reduce_var`'s WI-206
    /// arm already delivers it — but an argument-less application (`Cell[]`) finishes
    /// straight away, and `make_parameterized_type` maps it to the bare `Ref(Cell)`,
    /// so `Cell[]` and `Cell` are the same type term.
    fn start_sort_type(
        &mut self,
        sort_sym: Symbol,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
    ) -> Result<StepOutcome, EvalError> {
        let mut remaining: Vec<(Option<Symbol>, Rc<NodeOccurrence>)> =
            Vec::with_capacity(pos_args.len() + named_args.len());
        for a in pos_args.iter() {
            remaining.push((None, a.clone()));
        }
        for (n, a) in named_args.iter() {
            remaining.push((Some(*n), a.clone()));
        }

        if remaining.is_empty() {
            return self.finish_sort_type(sort_sym, Vec::new(), Vec::new());
        }

        let (first_name, first_expr) = remaining.remove(0);
        let placeholder = first_expr.clone();
        let top = self
            .stack
            .top_mut()
            .ok_or_else(|| EvalError::Internal("start_sort_type with no parent".into()))?;
        top.awaiting = Some(AwaitState::SortTypeArgs {
            sort_sym,
            buffered_pos: Vec::new(),
            buffered_named: Vec::new(),
            remaining: std::iter::once((first_name, placeholder))
                .chain(remaining.into_iter())
                .collect(),
        });
        let ctx = self.stack.top().unwrap().child_context();
        self.stack.push(child_frame(ctx, first_expr))?;
        Ok(StepOutcome::Continue)
    }

    /// WI-707: assemble the parameterized type value from its evaluated type
    /// arguments — `Cell` + `{V: Int64}` ⇒ the type term for `Cell[V = Int64]`.
    ///
    /// Built through `make_parameterized_type`, the SAME canonical builder the loader
    /// lowers a written type with (`load.rs`'s `TypeExpr::Parameterized` arm), so an
    /// evaluated type and a written one hash-cons to ONE term and every type reader
    /// (`extract_type`, the discrimination tree, unification) sees them as equal.
    /// Hand-rolling the `Term::Fn` here would silently diverge from it three ways:
    /// the builder canonicalizes named-arg ORDER (`canonicalize_record_named_args` —
    /// declared-field order, not the spelling order), and it maps EMPTY bindings to a
    /// bare `Ref(S)` rather than a degenerate no-arg `Fn{S}`, which `type_head`
    /// classifies as `Error` (losing the base sort entirely).
    ///
    /// POSITIONAL type arguments bind the sort's declared type params in order
    /// (`Cell[Int64]` ≡ `Cell[V = Int64]`), again mirroring the loader — otherwise the
    /// two spellings of one type would build structurally different terms, and the
    /// positional binding would be invisible to `extract_type_param`.
    ///
    /// Every argument must itself be a TYPE value, and a positional must have a
    /// declared param to bind: both are loud errors rather than silent drops, per
    /// CLAUDE.md's loud-over-silent rule — a type term quietly carrying a scalar, or
    /// quietly missing an argument, would resurface far away as an unmatchable type.
    ///
    /// WI-709: the type ARGUMENTS are checked against the sort's declared params by the
    /// shared [`KnowledgeBase::check_sort_type_args`] — the same rule the typer applies
    /// to this call at load, and the loader to the same type written in TYPE position, so
    /// the written and the evaluated spelling admit the SAME arguments (without which
    /// they would build different terms for one source text, defeating WI-707's
    /// hash-consing identity). This replaced a LOCAL over-application guard that stated
    /// the rule a second, weaker way (it never saw an undeclared NAME).
    ///
    /// For loaded source the typer now rejects the same call first, so this is a backstop
    /// — for a synthesized occurrence, which never went through the typer. (A rule-body
    /// occurrence does NOT reach here at all: `convert_term` builds it as a plain term at
    /// load, a third lowering path this check does not cover — WI-710.)
    fn finish_sort_type(
        &mut self,
        sort_sym: Symbol,
        pos: Vec<Value>,
        named: Vec<(Symbol, Value)>,
    ) -> Result<StepOutcome, EvalError> {
        // WI-709: the arguments must FIT the sort's declared params — the SAME rule the
        // typer applies to this call at load and the loader applies to the type written
        // in TYPE position, so one written type is admissible in one set of spellings
        // wherever it appears. Kept here (rather than deleted as "the typer already
        // checked") because not every occurrence reaches the typer: a RULE BODY is not
        // type-checked, so eval is where its type arguments are heard — loud, not a
        // silently-built term carrying a parameter the sort never declared.
        //
        // A CONSTRUCTOR HEAD'S ARGUMENTS BIND ITS SORT'S PARAMETERS
        // ([`KnowledgeBase::type_arg_owner`]): `Pair.left[R = String]` is checked against,
        // and its positionals bound to, `Pair`'s.
        let owner = self.kb.type_arg_owner(sort_sym).unwrap_or(sort_sym);
        let declared = self.kb.type_params_of_sort(owner);
        let named_keys: Vec<Symbol> = named.iter().map(|(s, _)| *s).collect();
        if let Err(problem) =
            self.kb
                .check_sort_type_args(owner, &declared, &named_keys, pos.len())
        {
            return Err(EvalError::TypeMismatch {
                expected: "type arguments matching the sort's declared type parameters",
                got: problem.describe(&self.kb, sort_sym),
            });
        }

        let mut bindings: Vec<(Symbol, Value)> = Vec::with_capacity(pos.len() + named.len());
        for (n, v) in named {
            self.expect_type_arg(sort_sym, &v)?;
            bindings.push((n, v));
        }

        // Each positional binds the next declared param not already given by name —
        // `KnowledgeBase::positional_param_slots`, the loader's rule, so `Cell[V = Int64]`
        // and `Cell[Int64]` agree. The check above admitted this many positionals, so every
        // one has a slot.
        let slots = crate::kb::KnowledgeBase::positional_param_slots(
            &declared,
            |d| bindings.iter().any(|(n, _)| self.kb.local_name_of(*n) == d),
            pos.len(),
        );
        for (v, slot) in pos.into_iter().zip(slots) {
            self.expect_type_arg(sort_sym, &v)?;
            let Some(i) = slot else {
                return Err(EvalError::Internal(format!(
                    "finish_sort_type: `{}` ran out of declared type params for a \
                     positional that `check_sort_type_args` admitted",
                    self.kb.qualified_name_of(sort_sym),
                )));
            };
            let param = self.kb.intern(&declared[i]);
            bindings.push((param, v));
        }

        // A sort with no argument is the sort itself (`List[]` is `List`).
        if bindings.is_empty() {
            return Ok(StepOutcome::Deliver(Value::term(self.kb.make_sort_ref(sort_sym))));
        }
        // The application holds each argument on the carrier it arrived on, its keys in
        // the order the interned twin takes (`make_parameterized_type`), so it reads as
        // that type on every reading; nothing is interned.
        let functor = self.kb.type_context_face(sort_sym);
        self.kb.canonicalize_record_named_args(functor, &mut bindings);
        Ok(StepOutcome::Deliver(Value::Entity {
            functor,
            pos: Rc::from(Vec::new()),
            named: Rc::from(bindings),
        }))
    }

    /// WI-707: a type argument must denote a TYPE. Loud (never a silent drop) so a
    /// `Cell[V = <not a type>]` cannot quietly build a malformed type.
    ///
    /// Read through the view, whatever carries it: a type a substitution rebuilt — a rule
    /// body's `Box[V = (?a) -> Int64]` once `?a` is bound — is a transient spine, and is
    /// the type it reads as.
    fn expect_type_arg(&self, sort_sym: Symbol, v: &Value) -> Result<(), EvalError> {
        use crate::kb::typing::{extract_type, TypeExtractor};
        if !matches!(extract_type(&self.kb, v), TypeExtractor::Error) {
            return Ok(());
        }
        Err(EvalError::TypeMismatch {
            expected: "Type (a type argument)",
            got: format!(
                "{} (in a type argument of `{}[…]`)",
                v.type_name(),
                self.kb.qualified_name_of(sort_sym),
            ),
        })
    }

    fn finish_constructor(
        &mut self,
        ctor_sym: Symbol,
        is_tuple_literal: bool,
        mut pos: Vec<Value>,
        mut named: Vec<(Symbol, Value)>,
    ) -> Result<StepOutcome, EvalError> {
        // WI-20260827-T2470 — DESUGAR POSITIONAL → NAMED for a declared entity. There
        // are SIX boundaries where user-written positional constructor arguments cross
        // into a value whose SHAPE IS ITS IDENTITY; four already did this and cite
        // WI-500/WI-433 for it — the loader's fact/rule path
        // (`convert_term_with_expected`), the loader's QUERY path, the runtime
        // value→term lowerings (`alloc_from_value`, `value_to_term`), and the case-arm
        // PATTERN path (`fresh_pattern_occ`). THIS one and `anf_flatten` (the unfold's
        // arm-BODY residual, `kb/resolve.rs`) did not. So an operation body's `some(x)`
        // evaluated to `Entity{some, pos:[x], named:[]}` where every other producer
        // builds `Entity{some, pos:[], named:[value: x]}` — and the four consumers that
        // key on literal shape (`unify_concrete`'s arity fail-fast,
        // `sem_eq_values`/`views_structurally_equal`, the discrimination tree's
        // `DiscrimKey`, hash-consing) then read the two as different values. The
        // operation answered NOTHING, and since that is a REFUTATION rather than a
        // suspension, NAF over it PROVED the falsehood.
        //
        // It must run BEFORE `canonicalize_record_named_args` below, which sorts
        // `named` into declared-field order: args promoted out of `pos` afterwards
        // would sit unsorted at the tail and re-diverge from the canonical form.
        //
        // WHAT THIS DOES NOT DO, said here because the sentence above claims agreement
        // with the loader and this is where that claim stops: the loader's canonical
        // form is this desugar PLUS the absent-field expansion (`load.rs`; a rule body's
        // `two(a: 1)` indexes as `two(a: 1, b: ?)`, and WI-716 fills an absent OPTIONAL
        // field with `none()` in a value position). This site does only the desugar, so
        // an UNDER-APPLIED constructor still keeps a smaller `named_arity` than its
        // loader-canonical twin and `unify_concrete`'s `na != nb` fail-fast decides it
        // FALSE. MEASURED, and it is a DIFFERENT axis from this ticket: the NAMED
        // spelling `two(a: 1)` answers nothing too, and it never enters this block at
        // all (`pos` is empty). WI-20260827-XFB56 owns it.
        //
        // Through `positional_to_named_plan` — the same owner `alloc_from_value` and
        // `value_to_term` desugar with, so all three agree by construction rather than
        // by three copies of the rank-among-not-named rule. It is also what keeps the
        // LITERAL forms below untouched: `ListLiteral` / `SetLiteral` / `TupleLiteral`
        // are reflect FORM meta-ctors, whose positional shape IS the encoding, and the
        // plan Skips them (as it does any functor with no declared field schema).
        // `a_tuple_and_a_list_literal_keep_their_positional_shape` is the control that
        // measures that, since a tuple's positional order is its identity.
        if !pos.is_empty() {
            let named_syms: SmallVec<[Symbol; 2]> = named.iter().map(|(s, _)| *s).collect();
            match self
                .kb
                .positional_to_named_plan(ctor_sym, &named_syms, pos.len())
            {
                PositionalPlan::Skip => {}
                PositionalPlan::Assign(fields) => {
                    for (i, pv) in std::mem::take(&mut pos).into_iter().enumerate() {
                        named.push((fields[i], pv));
                    }
                }
                // NO TEST DRIVES THIS ARM, and the reason is a neighbouring gate rather
                // than an omission: the LOADER already refuses an over-arity positional
                // constructor ("constructor 'two' given 3 positional argument(s) but has
                // 2 unfilled field(s)" — MEASURED), so no source program reaches it. It
                // is a loud error rather than a silent `Skip` for the reason its two
                // siblings (`alloc_from_value`, `value_to_term`) raise
                // `LowerError::OverArityConstructor`, which no test drives either:
                // leaving the surplus in `pos` would build an entity that matches
                // nothing anywhere, which is the exact failure mode this ticket is
                // about. Reaching it means a broken invariant, and it should say so.
                PositionalPlan::OverArity { declared, unfilled } => {
                    return Err(EvalError::OverArityConstructor {
                        functor: self.kb.local_name_of(ctor_sym).to_string(),
                        given: pos.len(),
                        unfilled,
                        declared: self.kb.render_field_list(&declared),
                    });
                }
            }
        }
        // Shared with the Term-side builders (WI-299): `KnowledgeBase::canonicalize_record_named_args`
        // is generic over the arg value type, so Value- and Term-carried entities
        // canonicalize to the SAME declared-field order (else they'd hash-cons /
        // discrim-match as distinct shapes).
        self.kb.canonicalize_record_named_args(ctor_sym, &mut named);
        let value = if Some(ctor_sym) == self.reflect.list_literal {
            self.build_list_value(pos, &named)?
        } else if is_tuple_literal {
            // A tuple reads as its rule twin, a positional component under its `_N`
            // label (`term_view`): the label is a symbol of the KB the value is read in.
            self.kb.intern_positional_labels(pos.len());
            Value::Tuple {
                pos: pos.into(),
                named: named.into(),
            }
        } else if Some(ctor_sym) == self.reflect.set_literal {
            // SetLiteral has set semantics: dedup by structural equality so
            // nested tuples/entities compare by shape, not identity. Opaque
            // handles (Closure/Stream) still compare as distinct.
            // WI-511: carrier-aware via `views_structurally_equal` so a 0-ary
            // constructor dedups across carriers (`Entity{c}` vs `Term(Ref(c))`),
            // matching the `eq`/`neq` builtins.
            let kb: &KnowledgeBase = &self.kb;
            let mut deduped: Vec<Value> = Vec::with_capacity(pos.len());
            for v in pos {
                if !deduped.iter().any(|existing| {
                    crate::kb::term_view::views_structurally_equal(kb, existing, &v)
                }) {
                    deduped.push(v);
                }
            }
            Value::Entity {
                functor: ctor_sym,
                pos: deduped.into(),
                named: named.into(),
            }
        } else {
            Value::Entity {
                functor: ctor_sym,
                pos: pos.into(),
                named: named.into(),
            }
        };
        Ok(StepOutcome::Deliver(value))
    }

    /// Build a `cons(head, tail)` chain ending in `nil()`. A `tail` named
    /// arg overrides the default `nil` terminator.
    pub fn build_list_value(
        &self,
        elements: Vec<Value>,
        named: &[(Symbol, Value)],
    ) -> Result<Value, EvalError> {
        let cons_sym = self.reflect.cons.ok_or_else(|| {
            EvalError::Internal("cons not loaded — stdlib missing anthill.prelude.List.cons".into())
        })?;
        let nil_sym = self.reflect.nil.ok_or_else(|| {
            EvalError::Internal("nil not loaded — stdlib missing anthill.prelude.List.nil".into())
        })?;
        let tail_seed = named
            .iter()
            .find(|(s, _)| *s == self.fields.tail)
            .map(|(_, v)| v.clone())
            .unwrap_or(Value::Entity {
                functor: nil_sym,
                pos: Vec::new().into(),
                named: Vec::new().into(),
            });

        let mut acc = tail_seed;
        for elem in elements.into_iter().rev() {
            acc = Value::Entity {
                functor: cons_sym,
                pos: Vec::new().into(),
                named: vec![(self.fields.head, elem), (self.fields.tail, acc)].into(),
            };
        }
        Ok(acc)
    }

    fn literal_to_value(&self, lit: Literal) -> Result<Value, EvalError> {
        Ok(Value::from_literal(lit))
    }
}

// ── helpers ─────────────────────────────────────────────────────

/// Whether `sym` is the symbol of a DECLARATION — a constant, an operation, a constructor,
/// a sort, a relation — rather than of a local. A frame local is bound under its binder's symbol (a
/// parameter's place, a `let` / lambda / `match` binder's own), and a body's reference to a
/// local is to that symbol: the loader resolves a name to a local where one is in scope,
/// so a reference it resolved to a declaration was written where none is. Read by name
/// ([`find_local`]), such a reference was captured by a local of its spelling wherever
/// text is spliced into another body: a parameter default at a caller holding a local of a
/// name the default writes (proposal 069 §3), a `@[simp]` right-hand side at its redex.
fn names_a_declaration(kb: &KnowledgeBase, sym: Symbol) -> bool {
    use crate::intern::SymbolKind;
    !kb.has_kind(sym, SymbolKind::Param)
        && (kb.has_kind(sym, SymbolKind::Const)
            || kb.has_kind(sym, SymbolKind::Operation)
            || kb.has_kind(sym, SymbolKind::Sort)
            || kb.has_kind(sym, SymbolKind::Entity)
            || kb.has_kind(sym, SymbolKind::Goal)
            || kb.has_kind(sym, SymbolKind::Rule)
            || kb.is_constructor_symbol(sym))
}

/// Short-name-aware local lookup. See the note in reduce_var for why we
/// compare by name rather than by interned `Symbol`.
fn find_local<'a>(
    kb: &KnowledgeBase,
    locals: &'a SmallVec<[(Symbol, Value); 4]>,
    target_name: &str,
) -> Option<&'a Value> {
    for (bound, val) in locals.iter().rev() {
        if kb.local_name_of(*bound) == target_name {
            return Some(val);
        }
    }
    None
}

/// Find a frame-level requirement by its synthesized `__req_*` name.
/// Synth names are interned once (see `kb::typing::synth_req_names`), so
/// Symbol equality suffices — unlike `find_local`, which must compare
/// resolved short names. Reverse order: last binding wins (shadowing).
pub(super) fn find_requirement<'a>(
    reqs: &'a SmallVec<[(Symbol, super::value::Dictionary); 2]>,
    name: Symbol,
) -> Option<&'a super::value::Dictionary> {
    reqs.iter().rev().find(|(s, _)| *s == name).map(|(_, h)| h)
}


/// Assemble a fresh child frame from a snapshotted parent context
/// plus the sub-expression to reduce. Centralises the otherwise-
/// fivefold expansion in `start_constructor` / `suspend_and_push` /
/// the `AwaitState::*Args` delivery branches.
fn child_frame(ctx: ChildFrameContext, expr: Rc<NodeOccurrence>) -> Frame {
    Frame {
        op: ctx.op,
        expr,
        locals: ctx.locals,
        requirements: ctx.requirements,
        awaiting: None,
        untyped: ctx.untyped,
    }
}

/// The sort / constructor a value REFERENCES: an entity, a `Fn` term, or a bare
/// `Ref` (a nullary reference, e.g. a free-standing entity used as a type value).
/// `pub` (re-exported as `anthill_core::eval::value_functor`) so the reflect host
/// bridge (`anthill-stl`) reads an entity reference's functor through the SAME
/// single source the interpreter uses (WI-551), instead of a hand-maintained twin.
///
/// WI-1024 — TWO SEPARATE CHANGES, and conflating them is what the ticket got
/// wrong.
///
/// **The three pre-existing naming carriers route through the view.** `Entity` /
/// `Term` / `SymbolRef` all present "a name, or an application of one" as
/// [`ViewHead::functor_sym`], so reading the head is one statement of the question
/// instead of three spellings of the answer. Answer-for-answer identical to the
/// match it replaces, including `Term::Ident → None`.
///
/// **The `_ => None` catch-all is gone, and THAT is the anti-drift fix.** The
/// problem was never that this is a by-carrier match — [`runtime_carrier_sort`]
/// ninety lines below is one too, deliberately, and says why. The problem was the
/// catch-all: `SymbolRef` fell into it silently until WI-1016 noticed, and
/// `OpRef` / `Requirement` fell into it again when WI-1019 gave them structural
/// heads. Every variant is listed now, so the next one is a compile error here.
///
/// **READ THE HEAD WHEN THE CARRIER HAS A FAITHFUL TERM FORM; REFUSE WHEN THE HEAD
/// IS VIEW-ONLY.** That is the rule (WI-1025), and it replaces the
/// "encoding-vs-referent" one WI-1024 reached for, which did not survive contact
/// with the term carrier.
///
/// `Term` / `Entity` / `SymbolRef` / `Node` all lower — they are the carriers
/// [`crate::kb::node_occurrence::value_to_term`] accepts whose head can name a
/// functor at all — so their head is a head some stored term also has, and reading
/// it answers the same for every carrier of one thing. (That reader accepts the
/// scalars and `Var` too; they are listed with the refusals below only because
/// `functor_sym` answers `None` for a `Const`/`Var` head either way, so routing
/// them would change nothing. And an `Entity` can still fail to lower —
/// `OverArityConstructor` — so "lowers" is a partition of CARRIERS, not a promise
/// about every value.) `OpRef` / `Requirement` do NOT lower:
/// [`KnowledgeBase::alloc_from_value`] and `value_to_term` both answer
/// `UnsupportedVariant`, so the `Functor{OpRef}` / `Functor{Dictionary}` head
/// WI-1019 gave them is a presentation invented for unification with no stored
/// term behind it. Routing those through `functor_sym` turns
/// `facts_of(kb, <a dictionary>)` from a LOUD `TypeMismatch` into
/// `rules_by_functor(Dictionary)` — a silently empty answer to a type error.
///
/// **WHY "ENCODING VS REFERENT" WAS THE WRONG LINE.** WI-1024 excluded
/// `Value::Node` because `occ_head` answers `Functor{Some(<reflect ctor>)}` for a
/// `Lambda` / `Arrow` / `Denoted` occurrence, and called that an encoding rather
/// than a referent. But the TERM carrier has always answered `Some(Arrow)` for
/// `Fn{Arrow, …}` — a reflect constructor IS a real constructor symbol, and no
/// consumer treats that as wrong. So the exclusion made the two carriers of ONE
/// thing disagree, which is the defect this reader exists to prevent, not the fix.
/// Reachable, not theoretical: `facts_of(kb, Cell[V = …])` rides as
/// `TypeNode::Parameterized`, whose head IS the base sort (WI-361) — its term twin
/// `Fn{Cell, bindings}` answered `Some(Cell)` while the occurrence answered `None`.
///
/// **THE ONE SHAPE THAT NEEDS CARE IS THE CARRIER ALGEBRA.** `occ_head` reads
/// THROUGH a top-level `Expr::Spliced`, so a raw `Value::Node(Spliced(<a
/// dictionary>))` would present the excluded carrier's head. [`Value::carried`]
/// cancels exactly that, and the paired reader below cancels at the same place
/// — a first draft cancelled only HERE, which left `constructor_sub_values` seeing
/// `Expr::Spliced` and declining a value this function had just accepted: the very
/// accept-then-decline pair the change exists to avoid.
///
/// The ticket also claimed a widening here would reach dynamic dispatch: it cannot,
/// for `OpRef` — [`runtime_carrier_sort`] gives that a fixed answer BEFORE it calls
/// this. **WI-1044 MADE IT FALSE FOR `Node`**: that function's `Node` arm now falls
/// through to this one (the WI-1016 rule that both carriers must key alike — its own
/// `Node` exclusion was an asymmetry with this reader, not a decision), so a
/// node-carried receiver DOES arrive here from the dispatch consumer. What it can
/// name is bounded by the consumer's next step, `sort_of_constructor`: an un-reduced
/// `Expr::Apply` or a variable still answers nothing. See that arm for the one
/// consequence worth knowing — a reflect-WRAPPED form heads as a real constructor of
/// `anthill.reflect.Expr`.
///
/// ADMITTING A CARRIER OBLIGES ITS PAIRED READERS (the rule WI-1016 wrote at
/// `eval/pattern.rs`): `constructor_sub_values` must be able to destructure it, or
/// `MatchDispatch`'s pre-filter promises an arm that then declines. It gained a
/// `Value::Node` arm with this change. (So did the standard `Modify` handler's cycle
/// walk, the other paired reader then, retired with the handler by WI-200.)
pub fn value_functor(kb: &KnowledgeBase, value: &Value) -> Option<Symbol> {
    use crate::kb::term_view::TermView;
    // Carrier algebra first, so an occurrence WRAPPING an excluded carrier cannot
    // present that carrier's head — see [`Value::carried`], and note that the
    // reader paired with this one cancels at the same place, or one would accept
    // what the other cannot destructure.
    let value = value.carried();
    match value {
        // The carriers that reference a name or apply one. One view read, so
        // `Term::Ref(s)`, `Value::SymbolRef(s)` and a nullary-constructor
        // `Entity{s}` cannot answer differently for one symbol.
        Value::Entity { .. } | Value::Term { .. } | Value::SymbolRef(_) => {
            value.head(kb).functor_sym()
        }
        // An occurrence lowers too, so its head is read the same way.
        Value::Node(_) => value.head(kb).functor_sym(),
        // No faithful term form — the head is a view-only presentation, so it names
        // nothing this reader may answer with. See the note above. (A DICTIONARY is
        // not here any more: WI-1045 made it an ordinary `Value::Entity`, so it
        // answers `Dictionary` through the arm above — the same answer its σ-built
        // twin already gave, which is what one representation means.)
        Value::OpRef { .. } => None,
        // No name to give: a scalar, a tuple (whose `TupleLiteral` head is its
        // representation, not a sort's constructor), an opaque runtime handle, a logic
        // variable. Listed rather than defaulted so a new `Value`
        // variant must decide here (the `runtime_carrier_sort` discipline).
        Value::Int(_)
        | Value::BigInt(_)
        | Value::Float(_)
        | Value::Bool(_)
        | Value::Str(_)
        | Value::Unit
        | Value::Tuple { .. }
        | Value::Closure(_)
        | Value::Stream(_)
        | Value::Substitution(_)
        | Value::Map(_)
        | Value::Cell(_)
        // WI-SPGBP — a scoped-KB layer handle. Opaque, like its arena siblings.
        | Value::Kb(_)
        | Value::FactRef(_)
        | Value::Var(_)
        | Value::Relation { .. } => None,
    }
}

/// WI-20260902-JB6RS — the DECLARATION a by-reference type argument names: the
/// [`value_functor`] of a `Type` value, read as the sort or entity it denotes. An
/// entity's type is written with its type face (`WorkItem[]`, [`KnowledgeBase::make_sort_ref`]),
/// and a reader keyed by declaration — `rules_by_functor`, an extent's `covers`, a sort
/// query's trigger sort — wants the declaration the face stands for: `value_functor`
/// hands the face on, and a lookup by it finds nothing, in silence. Not for an INSTANCE's
/// head, where no face occurs, nor for a reader that must tell a type from an instance
/// (`match`, the dispatch carrier), which keeps `value_functor`.
pub fn type_value_decl(kb: &KnowledgeBase, value: &Value) -> Option<Symbol> {
    value_functor(kb, value).map(Symbol::plain)
}

/// The supplier-set reader a value-directed dispatch is asked WITH — the one thing
/// its two spec-op populations differ in. [`crate::kb::typing::carrier_override_suppliers`]
/// for the DEFAULTED half (runnable-only: running the spec's own default beats
/// selecting a member the interpreter cannot call, WI-876), and
/// [`crate::kb::typing::spec_op_suppliers_for_carrier`] for the BODY-LESS half, whose
/// ≥2 arm is a COHERENCE refusal and so must not change answer with the host backend.
pub(crate) type SupplierReader = fn(
    &KnowledgeBase,
    Symbol,
    Symbol,
    Symbol,
    Symbol,
) -> SmallVec<[crate::kb::typing::SpecOpSupplier; 2]>;

/// WI-1044 — the verdict of a VALUE-DIRECTED spec-op dispatch, as data rather than
/// as one reader's error type.
///
/// [`spec_op_dispatch_by_value`] used to exist only inside eval's
/// `sole_supplier_by_value`, which folded the verdict straight into an
/// [`EvalError`]. That was fine while eval was the only value-directed reader; it is
/// not, since a resolver goal and a QUERY TERM ask the identical question and neither
/// has an `EvalError` to raise. Returning the verdict lets each reader say what a tie
/// costs THERE — eval raises, the resolver declines to reduce, the query refuses —
/// while the walk that produces it stays one function.
pub(crate) enum ValueDirectedDispatch {
    /// The carrier is unclassifiable, or supplies nothing: the caller's own fallback
    /// runs (for a DEFAULTED op that is the spec's default body — the gap a default
    /// exists to fill).
    NoSupplier,
    /// Exactly one supplier — the implementation to dispatch to.
    Sole(Symbol),
    /// Two or more (058 §4.9): a bracket-less site has no way to name a selection, so
    /// every reader must refuse rather than pick by route order. `carrier` and
    /// `candidates` are what the shared wording
    /// ([`crate::kb::typing::render_suppliers`] /
    /// [`crate::kb::typing::supplier_tie_repair`]) needs.
    Tie {
        carrier: Symbol,
        candidates: SmallVec<[crate::kb::typing::SpecOpSupplier; 2]>,
    },
}

/// WI-1044 — THE value-directed dispatch walk: classify the runtime carrier of
/// `spec_op`'s receiver among `arg_values`, ask `suppliers` who implements the op for
/// it, and report how many answered.
///
/// Three readers, and the reason they must share this rather than each ask their own
/// way is WI-1044's own defect: `reduce_op_value` folded `op_body_node(spec_op)` — the
/// spec's DEFAULT — for a call the typer had never classified, so ONE goal text
/// answered `7` as a rule body and `1` as a top-level query. Whatever decides a
/// supplied implementation must decide it the same whether the question arrives as a
/// value at eval, as a σ-walked argument at the resolver, or as a ground query term.
///
/// `arg_values` is in the callee's DECLARATION order (the typer reorders named args),
/// because [`crate::kb::typing::self_receiver_param_index`] and
/// [`crate::kb::typing::carrier_param_receiver_for_values`] index it positionally.
pub(crate) fn spec_op_dispatch_by_value(
    kb: &KnowledgeBase,
    spec_op: Symbol,
    arg_values: &[Value],
    suppliers: SupplierReader,
) -> ValueDirectedDispatch {
    let Some((spec_sort, carrier)) = spec_call_runtime_carrier(kb, spec_op, arg_values) else {
        return ValueDirectedDispatch::NoSupplier;
    };
    let op_short = crate::kb::typing::short_name_of(kb.qualified_name_of(spec_op));
    let Some(op_short_sym) = kb.lookup_symbol(op_short) else {
        return ValueDirectedDispatch::NoSupplier;
    };
    let mut cands = suppliers(kb, spec_sort, carrier, spec_op, op_short_sym);
    // WI-20260926-Y6ZCD — a supplier found by the carrier at the spec's carrier parameter
    // answers only where its provision binds the call's other carriers, the typer's question
    // ([`crate::kb::typing::supplier_answers_at`]) asked of the argument values. Asked at load
    // too, so a call the typer pinned to the spec's own body is not redirected here to a
    // supplier at other bindings: `Conv.conv(leaf(v: 1), "s")` beside `W provides Conv[A =
    // Leaf, B = Int64]` and `WS provides Conv[A = Leaf, B = String]` ran `W.conv`.
    if !cands.is_empty() {
        if let Some(carriers) = crate::kb::typing::call_carriers(kb, spec_op, spec_sort, |i| {
            arg_values.get(i).and_then(|v| runtime_carrier_sort(kb, v))
        })
        .filter(|c| c.at_several_parameters)
        {
            cands.retain(|s| {
                crate::kb::typing::supplier_answers_at(
                    kb,
                    spec_sort,
                    spec_op,
                    op_short_sym,
                    carrier,
                    s,
                    &carriers,
                )
            });
        }
    }
    match cands.as_slice() {
        [] => ValueDirectedDispatch::NoSupplier,
        [only] => ValueDirectedDispatch::Sole(only.target),
        // WI-861 (058 §3.2 RUNG 2a) — a tie the DEFAULT breaks is not a tie. Asked through
        // [`crate::kb::typing::default_among_suppliers`], the same owner the two typer
        // guards ask, so a program cannot be refused at load and answered here (or the
        // reverse). The carrier is the value's own runtime sort, which is a base with no
        // element type — see `CarrierKey`'s note on why a base-only lookup can only
        // DECLINE where a term-carrying one would decide.
        many => match crate::kb::typing::default_among_suppliers(kb, spec_sort, carrier, many) {
            Some(i) => ValueDirectedDispatch::Sole(many[i].target),
            None => ValueDirectedDispatch::Tie {
                carrier,
                candidates: cands,
            },
        },
    }
}

/// Does the receiver choice of [`spec_call_runtime_carrier`] read an argument `unknown`
/// answers for? The same choice, asked with a carrier reader that notes the read.
pub(crate) fn spec_call_reads(
    kb: &KnowledgeBase,
    spec_op: Symbol,
    arg_values: &[Value],
    unknown: &dyn Fn(&Value) -> bool,
) -> bool {
    use crate::kb::typing::{
        carrier_param_receiver_for_values, self_receiver_param_index, spec_op_parent_sort,
    };
    let Some(spec_sort) = spec_op_parent_sort(kb, spec_op) else {
        return false;
    };
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, spec_op) else {
        return false;
    };
    let read = std::cell::Cell::new(false);
    let carrier_of = |i: usize| -> Option<Symbol> {
        let v = arg_values.get(i)?;
        if unknown(v) {
            read.set(true);
            return None;
        }
        runtime_carrier_sort(kb, v)
    };
    match self_receiver_param_index(kb, &rec.params, spec_sort) {
        Some(idx) => {
            carrier_of(idx);
        }
        None => {
            carrier_param_receiver_for_values(kb, &rec.params, spec_sort, &carrier_of);
        }
    }
    read.get()
}

/// WI-350/WI-444 — the `(spec_sort, carrier_sort)` a spec-op call names at
/// runtime: the spec op's parent sort (body-agnostic — WI-444 admits a
/// DEFAULTED op so its carrier can still override), and the receiver
/// argument value's own carrier sort. Mirrors the typer's `receiver_carrier`
/// / `carrier_param_receiver` classification so the static and dynamic paths
/// never disagree about which argument names the carrier.
///
/// WI-1044 lifted this off `Interpreter` — it only ever read `self.kb`, and the
/// resolver and the query-term walk need the same classification without one.
pub(crate) fn spec_call_runtime_carrier(
    kb: &KnowledgeBase,
    spec_op: Symbol,
    arg_values: &[Value],
) -> Option<(Symbol, Symbol)> {
    use crate::kb::typing::{
        carrier_param_receiver_for_values, self_receiver_param_index, spec_op_parent_sort,
    };
    let spec_sort = spec_op_parent_sort(kb, spec_op)?;
    let rec = crate::kb::op_info::lookup_operation_info(kb, spec_op)?;
    // The carrier sort a runtime argument value names. Entity/Term values
    // derive it from their constructor's parent sort; HANDLE / SCALAR values
    // (a stream cursor, a `Map`, a `Cell`, a closure, a boxed scalar) carry no
    // constructor functor, so they map to a FIXED prelude sort. Since WI-385
    // widened consumer params from concrete handle types to the SPEC (e.g.
    // `LogicalStream` → `Stream`), the typer no longer statically rewrites those
    // calls, so THIS dynamic path must classify the handle's carrier or every
    // spec op consuming one dies `UnknownOperation` — the regression that
    // silently broke `next` on a stream, and `isEmpty`/`find` on a `Map`
    // (WI-435 generalized the WI-009 `Value::Stream` special-case into
    // `runtime_carrier_sort`). Classifying handle receivers also closes the
    // WI-424 "non-receiver slot steals dispatch" gap: a receiver that returned
    // `None` here was skipped, so a later carrier-typed arg won the first-passing
    // `carrier_param_receiver_for_values` loop; now the receiver classifies and
    // wins, matching the typer's `carrier_param_receiver` index.
    let carrier_of = |i: usize| -> Option<Symbol> { runtime_carrier_sort(kb, arg_values.get(i)?) };
    // Same self-receiver classification the typer's `receiver_carrier`
    // uses, so the two never disagree about which argument names the
    // carrier. `arg_values` is in callee-parameter order here (the typer
    // reorders named args), so the declaration index reads the receiver.
    // WI-424: a spec may name its carrier through its own type-param
    // (`Iterable.iterator(c: C)`) instead of the spec sort — fall back to
    // the carrier-param receiver, gated on the SAME provision check the
    // typer's classification applies (the value's sort must provide the
    // spec with that param bound to the carrier), so an element-typed
    // param never dispatches (`iterator` on a `List` value → `List.iterator`).
    let carrier = match self_receiver_param_index(kb, &rec.params, spec_sort) {
        Some(idx) => carrier_of(idx)?,
        None => carrier_param_receiver_for_values(kb, &rec.params, spec_sort, &carrier_of)?.1,
    };
    Some((spec_sort, carrier))
}

/// Declares [`HostCarrier`] and [`HostCarrier::ALL`] from ONE list, so that no carrier can be a
/// variant and be missing from the list the load reads.
macro_rules! host_carriers {
    ($($variant:ident => $qualified:literal,)*) => {
        /// WI-20261201-TX62Q — the sorts whose values the HOST makes: each a `Value` variant
        /// of its own, which [`runtime_carrier_sort`] names by it — save `NamedTuple`, whose
        /// values (`Value::Tuple`) are compared by the member its provision binds, through
        /// the tuple's dictionary. Such a value is no provider's, so a comparison of two of
        /// them reaches the sort's OWN `eq` whatever provides the sort, and the declaration
        /// check (`load::check_operations_have_a_definition`) refuses that `eq` left
        /// undefined, where a member of any other sort that may be provided is left to its
        /// providers.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum HostCarrier {
            $($variant,)*
        }
        impl HostCarrier {
            /// Every host carrier.
            pub(crate) const ALL: &'static [HostCarrier] = &[$(HostCarrier::$variant,)*];
            /// The carrier sort's qualified name.
            pub(crate) const fn qualified_name(self) -> &'static str {
                match self {
                    $(HostCarrier::$variant => $qualified,)*
                }
            }
        }
    };
}

host_carriers! {
    LogicalStream => "anthill.prelude.LogicalStream",
    Map => "anthill.prelude.Map",
    Cell => "anthill.prelude.Cell",
    Kb => "anthill.reflect.KB",
    FactRef => "anthill.reflect.FactRef",
    Function => "anthill.prelude.Function",
    Int64 => "anthill.prelude.Int64",
    BigInt => "anthill.prelude.BigInt",
    Float => "anthill.prelude.Float",
    Str => "anthill.prelude.String",
    Bool => "anthill.prelude.Bool",
    Relation => "anthill.prelude.Relation",
    NamedTuple => "anthill.prelude.NamedTuple",
}

/// Is `sort` one of [`HostCarrier::ALL`]? Each is resolved by qualified name exactly as
/// [`runtime_carrier_sort`] resolves a value's carrier; a KB without the library has none.
pub(crate) fn is_host_valued_carrier(kb: &KnowledgeBase, sort: Symbol) -> bool {
    let sort = kb.canonical_sort_sym(sort);
    HostCarrier::ALL.iter().any(|c| {
        kb.try_resolve_symbol(c.qualified_name())
            .is_some_and(|s| kb.canonical_sort_sym(s) == sort)
    })
}

/// The prelude carrier sort a runtime VALUE names, for dynamic spec-op
/// dispatch — the runtime twin of the typer's `carrier_sort_of_value` (which
/// keys on a TYPE). `Entity` / `Term` values derive the carrier from their
/// constructor's parent sort; HANDLE and SCALAR values carry no constructor
/// functor, so each maps to a FIXED prelude sort (a stream cursor → `LogicalStream`,
/// a `Map` → `Map`, a `Cell` → `Cell`, a closure / op-ref → `Function`, a boxed
/// scalar → its primitive sort, on the NATIVE variant or on a handle that denotes
/// one — see the WI-20260827-3ZNBC row below the match).
///
/// The match is EXHAUSTIVE over `Value` (mirrors [`Value::type_name`], no `_`
/// arm) so a new variant must declare its carrier here rather than silently
/// fall through to `None` and dispatch as `UnknownOperation` — the exact
/// WI-385-widening regression class WI-435 closes (the WI-009 `Value::Stream →
/// LogicalStream` patch generalized to every handle). A value that never names a
/// spec receiver (unit, tuple, lazy thunk, substitution, logic var) maps to `None`.
/// An OCCURRENCE is not in that list since WI-1044 — it reads through to the
/// constructor route below, like the `Entity` / `Term` carriers of the same datum.
pub(crate) fn runtime_carrier_sort(kb: &KnowledgeBase, value: &Value) -> Option<Symbol> {
    use crate::kb::term_view::{TermView, ViewHead};
    // WI-1044 — CANCEL THE CARRIER ALGEBRA FIRST, exactly as [`value_functor`] does
    // three lines into its own body, and for the same reason: an occurrence WRAPPING
    // another carrier (`Value::Node(Expr::Spliced(…))`) must answer what the wrapped
    // value answers. Without it the fixed-carrier rows below are simply unreachable
    // through a splice — a spliced `Value::Map` fell to the `Node` arm, where
    // `value_functor` cancels the splice and then answers `None` for a `Map`, so one
    // map named `anthill.prelude.Map` raw and NO carrier wrapped. That is the WI-1016
    // rule this function's `Node` arm was widened to obey, applied to the other half.
    let value = value.carried();
    // Handle / scalar values: a FIXED prelude carrier sort per variant.
    let host: Option<HostCarrier> = match value {
        Value::Stream(_) => Some(HostCarrier::LogicalStream),
        Value::Map(_) => Some(HostCarrier::Map),
        Value::Cell(_) => Some(HostCarrier::Cell),
        // WI-SPGBP — a `KB.loaded` layer value IS an `anthill.reflect.KB`, which is what
        // lets `execute(loaded(sources), q)` typecheck against the declared signature.
        Value::Kb(_) => Some(HostCarrier::Kb),
        Value::FactRef(_) => Some(HostCarrier::FactRef),
        Value::Closure(_) | Value::OpRef { .. } => Some(HostCarrier::Function),
        Value::Int(_) => Some(HostCarrier::Int64),
        Value::BigInt(_) => Some(HostCarrier::BigInt),
        Value::Float(_) => Some(HostCarrier::Float),
        Value::Str(_) => Some(HostCarrier::Str),
        Value::Bool(_) => Some(HostCarrier::Bool),
        // Structured values: the carrier is the constructor's parent sort (below).
        // `SymbolRef` rides with them, not with the fixed-carrier handles: it is
        // the twin of a `Value::Term{Term::Ref(c)}`, which reaches the
        // `sort_of_constructor` route below, and a bare constructor reference
        // must dispatch the same through either carrier.
        //
        // WI-1044 — `Value::Node` RIDES WITH THEM TOO, and its absence was an
        // asymmetry with this function's own callee, not a decision: `value_functor`
        // (three lines of which are "an occurrence lowers too, so its head is read the
        // same way") answers for a Node, and this listed it among the values that
        // "never name a spec receiver". So one entity named its carrier through
        // `Value::Entity`/`Value::Term` and named NOTHING through the occurrence
        // carrier the resolver hands the same entity in — the WI-1016 rule that both
        // carriers must key alike, unapplied here.
        //
        // A Node whose head is an OPERATION (an un-reduced `Expr::Apply`) or a bare
        // variable still answers `None` exactly as it did — the route below is
        // `sort_of_constructor`. What answers now is a Node whose head is a
        // CONSTRUCTOR, which is the case where it IS the entity.
        //
        // "CONSTRUCTOR" IS WIDER THAN "an entity the user wrote", and the first draft
        // of this comment said otherwise. `occ_head` routes the reflect-WRAPPED forms
        // through `wrapped_expr_head`, so a node-carried `Expr::Lambda` / `If` / `Let` /
        // `Match` / `DotApply` / `VarRef` heads as `anthill.reflect.Expr.lambda_expr`
        // and friends — real constructors — and this therefore names
        // `anthill.reflect.Expr` as their dispatch carrier, where the SAME lambda
        // carried as a `Value::Closure` names `anthill.prelude.Function`. Harmless
        // today because `anthill.reflect.Expr` provides no spec, so every supplier
        // walk over that carrier is empty; it stops being harmless the day it does,
        // and the two carriers of one lambda would then select different impls.
        // WI-342 keeps an effectful lambda as a `Value::Node`, so the pair is real.
        // Recorded here rather than pre-emptively excluded: excluding reflect by name
        // would be the identity-by-name read §8.6 refuses, and the honest fix when it
        // matters is for `Value::Closure` and its node twin to name one carrier.
        Value::Entity { .. } | Value::Term { .. } | Value::SymbolRef(_) | Value::Node(_) => None,
        // WI-714 (proposal 052): a `Relation` value's carrier IS the `Relation`
        // sort — so `splitFirst`/`head`/`map`/… dispatch to `Relation.splitFirst`
        // (the query-running host builtin) and, via `provides LogicalStream`, the
        // inherited Stream API. Without this it would fall to `None` and dispatch
        // as `UnknownOperation` (the WI-435 widening class this exhaustive match
        // closes).
        Value::Relation { .. } => Some(HostCarrier::Relation),
        // Values that never name a spec receiver — no carrier sort. Listed
        // explicitly (no `_` arm) so a new `Value` variant forces a decision.
        Value::Unit | Value::Tuple { .. } | Value::Substitution(_) | Value::Var(_) => return None,
    };
    if let Some(host) = host {
        return kb.try_resolve_symbol(host.qualified_name());
    }
    // WI-20260827-3ZNBC — A HANDLE THAT DENOTES A SCALAR NAMES THE SAME CARRIER ITS
    // NATIVE TWIN DOES. The five scalar rows above key on the `Value` VARIANT, so a
    // literal riding as a hash-consed `Value::Term` or a `Value::Node` occurrence
    // named NO carrier: `value_functor` below answers `None` for a `Const` head (it
    // asks "which constructor", and a literal has none), so the value reached dispatch
    // with no receiver sort and died `UnknownOperation` / `OperationBodyMissing` — the
    // WI-435 widening class this function's exhaustive match exists to close, reappearing
    // one level down as a CARRIER gap rather than a variant gap.
    //
    // MEASURED as `vec3_ops_test::every_member_answers_relationally`: `vec_scale(c: Float,
    // v: Vec3) = Vec3(x: c * v.x, …)` called from a rule body gets `c` as
    // `Value::Node(Const(2.0))`, and `*` — a `Numeric` spec op — had no carrier to
    // dispatch on, so the goal residualized. The bare literal is the case the field
    // reads (`v.x`) do not cover, which is why `vec_sub` passed and `vec_scale` did not.
    //
    // Placed AFTER the variant rows so the native path costs no `head()` (which clones
    // a `String`/`BigInt` payload), and GATED on the two handle carriers so the ENTITY
    // dispatch path — the hot one — does not build a head here only to have
    // `value_functor` build it again below. An `Entity` / `SymbolRef` cannot head as a
    // `Const`, so the gate loses nothing.
    if matches!(value, Value::Term { .. } | Value::Node(_)) {
        if let ViewHead::Const(lit) = value.head(kb) {
            let host = match lit {
                Literal::Int(_) => HostCarrier::Int64,
                Literal::BigInt(_) => HostCarrier::BigInt,
                Literal::Float(_) => HostCarrier::Float,
                Literal::String(_) => HostCarrier::Str,
                Literal::Bool(_) => HostCarrier::Bool,
            };
            return kb.try_resolve_symbol(host.qualified_name());
        }
    }
    // Entity / Term: the carrier is the sort the constructor BELONGS TO — the
    // TOTAL [`KnowledgeBase::sort_of_constructor`], whose doc owns the strict-vs-
    // total rule; the WI-937 twin at `eval/builtins.rs`'s entity materializer is
    // the same correction for the same reason.
    //
    // WI-942 measured what the STRICT view cost here: a §6.3 eponymous /
    // free-standing entity has `entity_parent[E] == E`, so it answered `None` and
    // every `Vec3` value reached dispatch with NO carrier —
    // `resolve_spec_op_target_by_value` returned before it ever looked for a
    // supplier and `VectorSpace.vec_add(a, a)` over two `Vec3`s died
    // `OperationBodyMissing`.
    let functor = value_functor(kb, value)?;
    kb.sort_of_constructor(functor)
        .or_else(|| dictionary_carrier(kb, functor))
}

/// WI-1045 — the `Dictionary` row of [`runtime_carrier_sort`]'s value→carrier map,
/// relocated rather than dropped.
///
/// It used to be a FIXED row keyed on the `Value::Requirement` variant. With one
/// representation a dictionary is a `Value::Entity` whose functor is the
/// `Dictionary` SORT — and `sort_of_constructor` is the belongs-to index, which a
/// constructor-less sort is deliberately absent from (`register_self_sort` runs
/// per entity, and `Dictionary` declares none). So the reflexive answer is stated
/// here, where it costs nothing: reached ONLY after the index misses, never on
/// the per-dispatch path for an ordinary entity.
///
/// WI-577's reading of the row is unchanged and still holds: this is the
/// value→carrier map for uniform typing, NOT a live dynamic-dispatch path —
/// `Dictionary` provides no spec, so the typer never binds a dictionary into a
/// spec-op receiver slot, and the `spec_call_runtime_carrier` route (whose
/// `resolve_spec_op_target_by_value` matches by short name) is unreachable for
/// it. If `Dictionary` ever provides a spec, that route would need
/// `carrier_override_op`'s runnable-body gate to avoid a short-name collision
/// (`sub` ↔ `Numeric.sub`).
fn dictionary_carrier(kb: &KnowledgeBase, functor: Symbol) -> Option<Symbol> {
    let (ctor, _) = crate::kb::term_view::dictionary_view_syms(kb)?;
    (functor == ctor).then_some(ctor)
}

/// Decide whether a constructor arg with optional auto-name goes into the
/// positional or named slot of the emerging value. Tuple literals' `_N`
/// auto-names are unwrapped back to positional; everything else goes named
/// iff it has a name.
///
/// WI-786: the tuple-literal unwrap is narrow on purpose, and both conditions
/// are load-bearing.
///
///  * The label must be EXACTLY the synthetic name for this component's source
///    index — not merely `_`-prefixed ([`is_positional_label_at`], WI-790's
///    shared predicate). Identifiers may begin with `_`, so a plain prefix test
///    also caught user labels like `_id`; those were re-slotted into `pos`, which
///    carries no labels, DISCARDING the name and scrambling source order.
///  * Nothing may have gone to `named` yet, so `pos` stays a source-order
///    PREFIX. The reachable case is an all-named literal whose LATER label is
///    the synthetic name for `pos.len()`: in `(a: 3, _1: 10)`, `a` goes to
///    `named`, and without this condition `_1` would match index `pos.len() ==
///    0` and hoist into `pos`, so `pos ++ named` would read `[10, 3]`.
///    (`(a: 1, 2)` cannot reach here at all — the parser rejects mixing
///    positional and named in a tuple literal.)
///
/// Together they give every consumer the invariant that **`pos ++ named` is
/// source order** — making a named tuple an ordered product in its runtime
/// carrier, not just in its type. `match_tuple_pattern` (eval/pattern.rs) relies
/// on it to bind a destructuring binder list; `validate_projection_labels`
/// (parse/convert.rs) previously had to defend WI-639 projections against the
/// old behaviour at the producer instead.
fn classify_ctor_arg(
    kb: &KnowledgeBase,
    _ctor_sym: Symbol,
    is_tuple_literal: bool,
    _reflect: &super::ReflectSymbols,
    name: Option<Symbol>,
    value: Value,
    pos: &mut Vec<Value>,
    named: &mut Vec<(Symbol, Value)>,
) {
    match name {
        // `named.is_empty()` makes `pos.len()` this component's source index.
        Some(sym)
            if is_tuple_literal
                && named.is_empty()
                && is_positional_label_at(kb.local_name_of(sym), pos.len()) =>
        {
            pos.push(value);
        }
        Some(sym) => named.push((sym, value)),
        None => pos.push(value),
    }
}

/// Walk OperationInfo facts for a functor, return (body node, params).
/// Thin wrapper over `kb::op_info::lookup_operation_info`. Returns
/// `None` for body-less ops (specs) and for ops whose `op_body_node`
/// the loader didn't populate.
pub fn lookup_operation_body(
    kb: &KnowledgeBase,
    functor: Symbol,
) -> Option<(
    std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    Vec<(Symbol, Value)>,
)> {
    let rec = crate::kb::op_info::lookup_operation_info(kb, functor)?;
    let body = rec.body_node?;
    Some((body, rec.params))
}

/// WI-20260903-FC2X4 — is this occurrence an `Expr::Lambda`?
///
/// A free function because it is read inside a `match` GUARD over a borrowed `Value`,
/// where a `&mut self` method cannot go. See
/// [`Interpreter::closure_of_applied_lambda_node`], which owns the reason.
fn occurrence_is_lambda(occ: &std::rc::Rc<NodeOccurrence>) -> bool {
    matches!(occ.as_expr(), Some(Expr::Lambda { .. }))
}

/// The operation a value names, read through the view on any carrier: a bare reference
/// whose symbol is an operation, or the reference the typer stored where a rule's nullary
/// operation name is the function value (`applyThunk(seven, ?r)`). A free function for the
/// reason [`occurrence_is_lambda`] is. See [`Interpreter::op_ref_of_applied_name`].
fn applied_operation_name(kb: &KnowledgeBase, v: &Value) -> Option<Symbol> {
    use crate::kb::term_view::{TermView, ViewHead};
    if let Value::Node(o) = v {
        if let Some(&Expr::VarRef { name }) = o.as_expr() {
            return kb.has_kind(name, crate::intern::SymbolKind::Operation).then_some(name);
        }
    }
    match TermView::head(v, kb) {
        ViewHead::Functor {
            functor,
            pos_arity: 0,
            named_arity: 0,
        } if kb.has_kind(functor, crate::intern::SymbolKind::Operation) => Some(functor),
        _ => None,
    }
}

/// What a lambda of ONE binder reads the positional tuple an application hands it by
/// (`Closure::relabel`): the labels of its parameter type, read off the type the typer stamped
/// on the lambda (its arrow's `A`) where that is a tuple naming its components. `None` for a
/// lambda of several binders, which takes the components by slot, and where the typer stamped
/// no such type.
fn lambda_relabel(kb: &KnowledgeBase, lambda: &Rc<NodeOccurrence>, param: &Rc<NodeOccurrence>) -> Option<Rc<[Symbol]>> {
    if param.as_pattern().map(Pattern::binder_arity) != Some(1) {
        return None;
    }
    use crate::kb::typing::{extract_type, TypeExtractor};
    let TypeExtractor::Arrow { param: a, .. } = extract_type(kb, &lambda.inferred_type()?) else {
        return None;
    };
    match extract_type(kb, &a) {
        TypeExtractor::NamedTuple(fields)
            if !fields.is_empty()
                && !TupleComponents::labels_are_positional(
                    kb,
                    &fields.iter().map(|(l, _)| *l).collect::<Vec<_>>(),
                ) =>
        {
            Some(fields.into_iter().map(|(l, _)| l).collect())
        }
        _ => None,
    }
}

/// Proposal 073 §2 — `op`'s parameters typed at a spec over a parameter, each with the frame
/// slot its value holds: the op-scoped entries the typer synthesized for them
/// (`SupplySource::Instance`), named as the frame names them. Read once per operation, into
/// the op-body cache.
fn instance_param_slots(kb: &mut crate::kb::KnowledgeBase, op: Symbol) -> Rc<[(usize, Symbol)]> {
    let chain = crate::kb::typing::op_dict_entries(kb, op);
    if !chain
        .op_entries()
        .iter()
        .any(|e| matches!(e.supply, crate::kb::typing::SupplySource::Instance { .. }))
    {
        return Rc::from([]);
    }
    let names = chain.names(kb);
    let params: Vec<Symbol> = crate::kb::op_info::lookup_operation_info(kb, op)
        .map(|rec| rec.params.iter().map(|(p, _)| *p).collect())
        .unwrap_or_default();
    let mut slots: Vec<(usize, Symbol)> = Vec::new();
    for (j, entry) in chain.op_entries().iter().enumerate() {
        if let crate::kb::typing::SupplySource::Instance { param } = entry.supply {
            let index = params
                .iter()
                .position(|p| *p == param)
                .expect("an instance slot is synthesized from one of the operation's parameters");
            slots.push((index, names[chain.sort_len() + j]));
        }
    }
    slots.into()
}
