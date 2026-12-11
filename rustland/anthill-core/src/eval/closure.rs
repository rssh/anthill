//! Closures + closure arena.
//!
//! A closure captures the lexical environment at the lambda site and the
//! body term. When applied, it pushes a fresh frame with the captured env
//! extended by the parameter binding.
//!
//! The handle (`ClosureHandle`) is a refcounted smart pointer: cloning bumps
//! the arena slot's refcount; dropping decrements and frees the slot at
//! zero. This lets `Value::clone`/`Value::drop` maintain closure lifetime
//! without threading the interpreter through every clone site. See WI-055
//! (and WI-058 for the eventual mark-sweep GC that handles cycles).

use std::cell::RefCell;
use std::rc::Rc;

use smallvec::SmallVec;

use crate::intern::Symbol;
use crate::kb::node_occurrence::NodeOccurrence;

use super::value::Value;

/// Closure-side operation type-argument snapshot — inline capacity 1
/// since most lambdas need 0–1 type args. Frame-side uses
/// `super::frame::FrameTypeArgs` (capacity 2); collecting between the

pub struct Closure {
    /// The full param pattern (var / tuple / constructor / literal / wildcard).
    /// Matched against the arg at call time via `pattern::match_pattern`, so
    /// `lambda (a, b) -> ...` works naturally — the caller passes a tuple
    /// and the closure destructures it on entry. WI-511: a `NodeKind::Pattern`
    /// occurrence read directly by `match_pattern` (no `pattern_to_term` bridge).
    pub param_pattern: Rc<NodeOccurrence>,
    pub body: Rc<NodeOccurrence>,
    pub env: SmallVec<[(Symbol, Value); 4]>,
    /// WI-223: requirement scope to install in `frame.requirements` when
    /// the closure is invoked. Snapshotted at lambda construction time —
    /// restored on call to preserve the lexical scope where the lambda
    /// was *created*, not where it's *invoked*. The HO-call exception in
    /// §"Closure invocation: the one runtime exception" of
    /// `docs/design/operation-call-model.md`. Name-keyed (WI-237 names
    /// model): each entry is `(synthesized __req_* name, handle)`.
    pub requirements: SmallVec<[(Symbol, crate::eval::value::Dictionary); 1]>,
    /// WI-20261017-JRHZ0 — the operation whose body WROTE the lambda: the frame that
    /// reduced it, which for a lambda nested in another is that lambda's own. The
    /// closure's frame reports it as its `op`, so an error raised in the lambda's body —
    /// a `todo()` hole above all — names the declaration its source is in, not whichever
    /// operation applied it (`List.map`, `Error.reify`). `None` for a lambda a RULE wrote
    /// (`closure_of_applied_lambda_node`): no operation holds it, and its frame reports the
    /// operation that applied it.
    pub written_in: Option<Symbol>,
    /// The labels a lambda of ONE binder whose type is a labelled tuple reads the positional
    /// tuple an application hands it by (kernel-language §4.4: an application hands its callable
    /// `A`'s components positionally, and a callable of one parameter takes them as the tuple its
    /// own type is). Recorded where the closure is built, from the type the typer stamped on the
    /// lambda; `None` for every other lambda.
    pub relabel: Option<std::rc::Rc<[Symbol]>>,
    /// Proposal 073 §2 — what the closure's result becomes where it is applied: the function
    /// was used at a type whose result is an abstract type its own is a carrier of
    /// ([`crate::kb::typing::InstanceConversion::Function`]), with the dictionary of the
    /// instance a call was made on for a result typed at it. `None` for every other closure.
    pub result_conversion: Option<(
        crate::kb::typing::InstanceConversion,
        Option<crate::eval::value::Dictionary>,
    )>,
    /// Proposal 073 §2 — the lambda's parameters typed at a spec over a parameter, each with
    /// the frame slot its argument fills where the closure is applied (the typer's stamp on the
    /// lambda, [`NodeOccurrence::instance_binders`]). `None` for every other closure.
    pub instance_binders: Option<Rc<[(Symbol, Symbol)]>>,
    /// 077 S3b step 6a — the type the typer stamped on the lambda the closure was made from
    /// ([`NodeOccurrence::inferred_type`]), its effects included: what a type test reads the
    /// closure at (`typing::value_type`'s `closure_value_type`), since nothing else on it says.
    /// `None` for a lambda no typer ran over (a load with `run_typer: false`).
    pub lambda_type: Option<Value>,
}

struct Slot {
    value: Option<Closure>,
    refcount: u32,
}

/// Internal storage: slot array + free-list. `ClosureArenaRef` wraps this
/// behind `Rc<RefCell<...>>` so clones/drops of `ClosureHandle` can bump
/// the refcount without threading the interpreter through every site.
pub(crate) struct ClosureArena {
    slots: Vec<Slot>,
    free_list: Vec<u32>,
}

impl ClosureArena {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            free_list: Vec::new(),
        }
    }

    fn alloc_raw(&mut self, c: Closure) -> u32 {
        if let Some(reused) = self.free_list.pop() {
            self.slots[reused as usize] = Slot {
                value: Some(c),
                refcount: 1,
            };
            reused
        } else {
            let raw = self.slots.len() as u32;
            self.slots.push(Slot {
                value: Some(c),
                refcount: 1,
            });
            raw
        }
    }

    fn get_raw(&self, raw: u32) -> &Closure {
        self.slots[raw as usize]
            .value
            .as_ref()
            .expect("closure arena slot already released")
    }

    fn get_raw_mut(&mut self, raw: u32) -> &mut Closure {
        self.slots[raw as usize]
            .value
            .as_mut()
            .expect("closure arena slot already released")
    }

    fn retain_raw(&mut self, raw: u32) {
        self.slots[raw as usize].refcount += 1;
    }

    /// Decrement refcount; if it hits zero, take the `Closure` out and return
    /// it so the caller can drop it **after** releasing the arena borrow.
    /// Dropping in-place would recursively drop any `Value::Closure` in the
    /// env, and those drops would try to reborrow the arena → panic.
    fn release_and_take(&mut self, raw: u32) -> Option<Closure> {
        let slot = &mut self.slots[raw as usize];
        debug_assert!(slot.refcount > 0, "release on freed closure slot {raw}");
        slot.refcount -= 1;
        if slot.refcount == 0 {
            self.free_list.push(raw);
            slot.value.take()
        } else {
            None
        }
    }

    /// Number of currently-live slots (occupied, not in the free-list).
    /// Exposed for reclamation observability — diagnostics and tests.
    fn live(&self) -> usize {
        self.slots.iter().filter(|s| s.value.is_some()).count()
    }
}

/// Shared reference to a closure arena. Cheap to clone (refcount bump on
/// the underlying `Rc`). Held by `Interpreter` and by every `ClosureHandle`.
#[derive(Clone)]
pub struct ClosureArenaRef(Rc<RefCell<ClosureArena>>);

impl ClosureArenaRef {
    pub fn new() -> Self {
        Self(Rc::new(RefCell::new(ClosureArena::new())))
    }

    /// Store a closure, returning an owning handle (initial refcount = 1).
    pub fn alloc(&self, c: Closure) -> ClosureHandle {
        let raw = self.0.borrow_mut().alloc_raw(c);
        ClosureHandle {
            raw,
            arena: self.clone(),
        }
    }

    /// Live-slot count — for reclamation observability.
    pub fn live(&self) -> usize {
        self.0.borrow().live()
    }
}

impl Default for ClosureArenaRef {
    fn default() -> Self {
        Self::new()
    }
}

/// Refcounted handle. Clone increments the slot refcount, Drop decrements.
/// Not `Copy` by design: every copy must go through `Clone` so the refcount
/// stays correct. Cycles are not collected — see WI-058.
pub struct ClosureHandle {
    raw: u32,
    arena: ClosureArenaRef,
}

impl ClosureHandle {
    pub fn raw(&self) -> u32 {
        self.raw
    }

    // WI-20260923-9R5HN — the reads are methods on the HANDLE, reading the arena it
    // carries, for `MapHandle::with_body`'s reason (WI-20260922-BRT4Y): an arena handed
    // a handle it did not mint indexes the wrong slot table. The rule-body operand gate
    // reduces each call in its own scratch bridge interpreter, so a closure bound by one
    // call (`adder(10) <=> ?f`) reaches the next (`apply1(?f, 1)`) from another arena —
    // MEASURED, `enter_closure` panicked `index out of bounds` reading `self.closures`.

    /// Read a closure via a scoped borrow; the closure `f` runs while the
    /// arena's borrow is held, so `f` must not trigger further arena
    /// operations (no closure alloc/retain/release within it). Use this for
    /// extracting `Copy` fields only — to snapshot non-Copy data like the
    /// env, go through [`Self::clone_env`] which drops the borrow before
    /// the `Clone` impls run.
    pub fn with<R>(&self, f: impl FnOnce(&Closure) -> R) -> R {
        let borrow = self.arena.0.borrow();
        f(borrow.get_raw(self.raw))
    }

    /// Clone a closure's captured env without holding the arena borrow
    /// across the clone. `Value::clone` for a `Value::Closure` needs
    /// `borrow_mut` (to bump the slot refcount), which panics if any other
    /// borrow is already held. We swap the env out under a brief
    /// `borrow_mut`, clone it with no borrow held, then swap it back.
    ///
    /// Safe because the interpreter is single-threaded and synchronous:
    /// nothing else runs during the swap-out-swap-in window, so observers
    /// never see an empty env.
    pub fn clone_env(&self) -> SmallVec<[(Symbol, Value); 4]> {
        let mut stolen = {
            let mut arena = self.arena.0.borrow_mut();
            let c = arena.get_raw_mut(self.raw);
            std::mem::take(&mut c.env)
        };
        let cloned = stolen.clone();
        {
            let mut arena = self.arena.0.borrow_mut();
            std::mem::swap(&mut arena.get_raw_mut(self.raw).env, &mut stolen);
        }
        cloned
    }
}

impl Clone for ClosureHandle {
    fn clone(&self) -> Self {
        self.arena.0.borrow_mut().retain_raw(self.raw);
        Self {
            raw: self.raw,
            arena: self.arena.clone(),
        }
    }
}

impl Drop for ClosureHandle {
    fn drop(&mut self) {
        // Defer the dying `Closure`'s own drop until after the arena borrow
        // is released — its env may contain further `Value::Closure`s whose
        // drops need to reacquire `borrow_mut`, which a stacked borrow on
        // this thread would refuse.
        let freed = self.arena.0.borrow_mut().release_and_take(self.raw);
        drop(freed);
    }
}

impl std::fmt::Debug for ClosureHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ClosureHandle({})", self.raw)
    }
}

impl PartialEq for ClosureHandle {
    fn eq(&self, other: &Self) -> bool {
        self.raw == other.raw && Rc::ptr_eq(&self.arena.0, &other.arena.0)
    }
}
impl Eq for ClosureHandle {}

impl std::hash::Hash for ClosureHandle {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.raw.hash(state);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dummy_closure() -> Closure {
        use crate::kb::node_occurrence::{Expr, Pattern};
        use crate::span::{SourceId, SourceSpan};
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 0);
        Closure {
            param_pattern: NodeOccurrence::new_pattern(Pattern::Wildcard, span, None),
            body: NodeOccurrence::new_expr(Expr::Bottom, span, None),
            env: SmallVec::new(),
            requirements: SmallVec::new(),
            written_in: None,
            relabel: None,
            result_conversion: None,
            instance_binders: None,
            lambda_type: None,
        }
    }

    #[test]
    fn alloc_get_drop_reclaims() {
        let arena = ClosureArenaRef::new();
        let h = arena.alloc(dummy_closure());
        assert_eq!(arena.live(), 1);
        drop(h);
        assert_eq!(arena.live(), 0);
    }

    #[test]
    fn clone_bumps_refcount() {
        let arena = ClosureArenaRef::new();
        let h = arena.alloc(dummy_closure());
        let h2 = h.clone();
        drop(h);
        assert_eq!(arena.live(), 1, "slot still alive while h2 holds a ref");
        drop(h2);
        assert_eq!(arena.live(), 0);
    }

    #[test]
    fn free_list_reuses_slot() {
        let arena = ClosureArenaRef::new();
        let h1 = arena.alloc(dummy_closure());
        let raw1 = h1.raw();
        drop(h1);
        let h2 = arena.alloc(dummy_closure());
        assert_eq!(h2.raw(), raw1);
    }

    #[test]
    fn with_reads_closure() {
        use crate::kb::node_occurrence::{Expr, Pattern};
        use crate::span::{SourceId, SourceSpan};
        let arena = ClosureArenaRef::new();
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 0);
        let param = NodeOccurrence::new_pattern(Pattern::Wildcard, span, None);
        let h = arena.alloc(Closure {
            param_pattern: Rc::clone(&param),
            body: NodeOccurrence::new_expr(Expr::Bottom, span, None),
            env: SmallVec::new(),
            requirements: SmallVec::new(),
            written_in: None,
            relabel: None,
            result_conversion: None,
            instance_binders: None,
            lambda_type: None,
        });
        let pat = h.with(|c| c.param_pattern.clone());
        assert!(Rc::ptr_eq(&pat, &param));
    }

    /// WI-20260923-9R5HN — a handle reads the arena that MINTED it. Two arenas each hold
    /// a closure at slot 0, with different parameter patterns; the handle from `a` must
    /// answer `a`'s. The arena-receiver form this replaced (`b.with(&h, …)`) indexed
    /// whichever arena it was called on — the bridge-interpreter shape, where
    /// `enter_closure` read `self.closures` for a closure another interpreter minted.
    #[test]
    fn a_handle_reads_the_arena_that_minted_it() {
        use crate::kb::node_occurrence::{Expr, Pattern};
        use crate::span::{SourceId, SourceSpan};
        let span = SourceSpan::new(SourceId::from_raw(0), 0, 0);
        let closure_over = |param: &Rc<NodeOccurrence>| Closure {
            param_pattern: Rc::clone(param),
            body: NodeOccurrence::new_expr(Expr::Bottom, span, None),
            env: SmallVec::new(),
            requirements: SmallVec::new(),
            written_in: None,
            relabel: None,
            result_conversion: None,
            instance_binders: None,
            lambda_type: None,
        };
        let pa = NodeOccurrence::new_pattern(Pattern::Wildcard, span, None);
        let pb = NodeOccurrence::new_pattern(Pattern::Wildcard, span, None);
        let (a, b) = (ClosureArenaRef::new(), ClosureArenaRef::new());
        let in_b = b.alloc(closure_over(&pb));
        let in_a = a.alloc(closure_over(&pa));
        assert_eq!(
            in_a.raw(),
            in_b.raw(),
            "both at slot 0 — the case that aliases"
        );
        assert!(Rc::ptr_eq(&in_a.with(|c| c.param_pattern.clone()), &pa));
        assert!(in_a.clone_env().is_empty());
        assert!(Rc::ptr_eq(&in_b.with(|c| c.param_pattern.clone()), &pb));
    }
}
