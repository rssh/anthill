//! Which operation a call reaches (`resolve_op_target`, spec-op parents, carrier
//! overrides), the `CallClass` handed to requirement insertion, and requires-slot location.

use super::*;

/// The sort that declares `op_sym`, where a sort may be provided: a call of `op_sym` is
/// answered by the member of its CARRIER, REGARDLESS of whether the operation has a
/// default body. `None` when `op_sym` is not a member of a sort, and for a sort with
/// constructors ([`sort_may_be_provided`]), whose operations are its own.
///
/// EVERY SORT PROVIDES ITSELF, BY ITS OWN OPERATIONS, and no sort is a spec more than
/// another (kernel-language.md §5.3; WI-20261003-4DYR6). A call `S.op(…)` has a carrier —
/// the sort of the argument standing at `S`, or the type bound to the parameter of `S`
/// the operation receives on, or `S` where the operation names neither — and the carrier
/// provides `S`: it is `S` ([`sort_provides`] answers so), or it declares the provision.
/// So nothing is read off the declaring sort here but the one thing a load fixes for
/// good: nothing provides a sort with constructors.
///
/// IT WAS "DECLARES A TYPE PARAMETER", and that read a sort's KIND off its declaration.
/// With `sort Sp { operation size(s: Sp) -> Int64 }` and `sort Car { entity car(n:
/// Int64); provides Sp; operation size(c: Car) -> Int64 = 42 }`, `Sp.size(car(n: 1))`
/// loaded clean and died `OperationBodyMissing`: the operation was `Sp`'s own to every
/// reader, typer and eval alike. With a default body on `Sp.size` it answered the
/// default, in silence. One unused `sort T = ?` in `Sp` made both run to 42.
///
/// AND IT DOES NOT ASK WHETHER A SORT PROVIDES IT YET. A load may declare a sort that a
/// later load provides, a sealed load too; the answer of a declaration must not move
/// with what is loaded after it (`wi_4dyr6_every_sort_provides_itself_test`, the rows
/// about a later load). Where the carrier turns out to be the sort itself the readers
/// find no other supplier and the sort's own operation answers.
///
/// WI-444: this is the body-agnostic core. [`lookup_spec_op_dispatch`] layers
/// the body-less gate on top (a body-less operation is the call-site dispatch
/// target via `SortProvidesInfo`); a DEFAULTED one (with its own body) is
/// not a body-less dispatch target but is still an operation whose carrier may
/// OVERRIDE it (typeclass default-method semantics — defaults fill gaps, they
/// do not shadow), so the override paths gate on this instead.
///
/// WI-958 — and THE one reader of "the sort that declares this op, where a sort may be
/// provided": [`self_receiver_spec_sort`] is this plus a self-receiver gate, so the two
/// cannot disagree about which sorts those are. The owner AND its kind gate come from
/// [`impl_parent_sort_of_op`] (WI-956, which took that gate's `has_kind` — stated
/// there — and gave it to this reader's four siblings).
pub fn spec_op_parent_sort(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    let parent_sym = impl_parent_sort_of_op(kb, op_sym)?;
    sort_may_be_provided(kb, parent_sym).then_some(parent_sym)
}

/// Nothing provides a sort with constructors (kernel-language.md §5.1), with a type
/// parameter or without: its parameters are its content, its operations are its own, and
/// the loader refuses a provision of it. Every other sort may be provided.
pub(super) fn sort_may_be_provided(kb: &KnowledgeBase, sort_sym: Symbol) -> bool {
    !sort_is_data(kb, kb.canonical_sort_sym(sort_sym))
}

/// WI-1042 — "declares at least one `sort <Param> = ?`": what [`spec_op_call_parent`]
/// asks beside a provider, and what says a requirement or a selection can name a
/// provider through a parameter.
///
/// IT WAS THE EXPENSIVE LEG, AND WI-954 MADE IT O(1). `type_params_of_sort` used to
/// `format!` a prefix, scan ALL of `by_qualified_name` without short-circuiting and
/// deep-clone a `Vec<String>` — 51 µs/call, O(|symbols|). It now reads the owner's own
/// scope. Callers that place this last for cost may stop bothering; nothing here needs
/// them to move.
///
/// WI-1042 CALLED THAT REWRITE "NOT A DROP-IN", on the measurement that the scope-based
/// spelling `load.rs`'s `enclosing_is_spec` uses disagreed with `type_params_of_sort` on
/// 24 of 2755 symbols. RE-MEASURED under WI-954, the 24 are real and all of one shape:
/// CALLBACK-PARAMETER symbols (`anthill.prelude.List.foldLeft.f`), which the child scan
/// gave their OPERATION's parameters because `register_callback_places` defines
/// `…foldLeft.f.a` in the op scope and the scan took an arbitrary direct child's
/// `declaring_scope`. `["Acc", "EffP"]` for a callback parameter was the wrong answer;
/// `[]` is the right one, and no caller passes such a symbol. Shielding it was the right
/// call on what WI-1042 could measure, and the shield is no longer what makes it safe.
pub(super) fn sort_is_parametric(kb: &KnowledgeBase, sort_sym: Symbol) -> bool {
    !kb.type_param_syms_of(sort_sym).is_empty()
}

/// WI-1042 — THE defaulted-spec-op gate: `op_sym` is a member of a sort that may be
/// provided ([`sort_may_be_provided`]) and HAS a runnable body, i.e. the DEFAULT a
/// carrier may override. Returns the declaring sort.
///
/// WI-20261003-4DYR6 — the sort was "a parametric one". Over `sort Sp { operation size(s:
/// Sp) -> Int64 = 7 }` and `sort Car { entity car(n: Int64); provides Sp; operation
/// size(c: Car) -> Int64 = 42 }`, `Sp.size(car(n: 1))` answered 7: the default ran where
/// the carrier supplies a member, in silence. And a bodied operation of a parametric DATA
/// sort was asked for an override nothing can supply.
///
/// ONE OWNER, because three sites asked this and two of them spelled it differently:
///
///   * [`check_apply_iter`]'s WI-444 carrier-override block, which pins the call to the
///     carrier's supplied implementation or refuses a tie;
///   * [`dot_member_dispatch_decision`]'s DEFAULTED leg, the same decision reached by
///     the dot spelling (WI-1035);
///   * [`call_dispatch_shape`], the WI-1026 rule-body walk trigger — this gate and
///     nothing else since WI-1036 deleted its `!is_builtin` clause. WI-1043 turned that
///     site's ADMISSION into [`spec_op_call_parent`] (both halves) and left this gate
///     naming WHICH half, which is what its error tail is keyed on.
///
/// The drift this closes is not hypothetical: the equivalence of the two spellings was
/// held by a doc comment 30k lines away, so a clause added to the WI-444 block would
/// have silently diverged the rule-body FIRE population from the op-body PIN/REFUSAL
/// population with no test moving — the corpus population of the third spelling is
/// ZERO, so nothing could observe it. `wi1042_defaulted_gate_test` drives the
/// agreement over a real corpus load instead of asserting it in prose.
///
/// THE TWO SPELLINGS IT UNIFIES ARE NOT EQUIVALENT, AND THIS IS THE NARROWING. The
/// WI-444 block read `lookup_spec_op_dispatch(..).is_none() && spec_op_parent_sort(..)
/// .is_some()`, whose body test is `!operation_has_no_body` — TRUE for a symbol with no
/// `OperationInfo` at all. This reads [`op_has_runnable_body`], which requires one. So
/// they differ on exactly one population: a symbol parented by a parametric sort that is
/// not an operation — `anthill.prelude.Option.some`, an entity constructor declared
/// inside `Option`, is one, and the old spelling calls it a defaulted spec op.
///
/// WHAT MAKES THE NARROWING SAFE IS A PRECONDITION AT EACH SITE, not a coincidence, and
/// NOT the corpus agreement test — that test walks `all_operation_params`, one entry per
/// `OperationInfo` FACT, which is precisely the population where the two cannot differ.
/// It measures the rest of the gate; it cannot see this case. The preconditions:
///
///   * `check_apply_iter`'s WI-444 block sits inside `if let Some(mut op) =
///     lookup_operation_info_full(kb, fn_sym)`, which IS the `OperationInfo` probe;
///   * [`dot_member_dispatch_decision`] reaches its leg only through
///     `find_spec_op_for_provided_sort` → `find_operation_in_scope`, which finds symbols
///     BY WALKING the `OperationInfo` facts;
///   * [`call_dispatch_shape`] is asked per `Expr::Apply` functor, where a symbol
///     with no `OperationInfo` must answer `false` — the strict read IS the requirement
///     there, not a precondition (see the measurement below). Since WI-1043 the
///     admission is [`spec_op_call_parent`], which carries that same probe as its own
///     clause for exactly this reason; this gate is asked BEHIND it.
///
/// THE STRICT READ IS NOT MERELY THE STRONGER ONE — IT IS REQUIRED, and that was MEASURED
/// after this ticket's review called the first justification here vacuous. Give this gate
/// the old body test and **15 tests across 5 suites fail** (`wi936`, `wi618`,
/// `parameterized_provides_block`, `sql_store_example`, and this ticket's own). FOURTEEN
/// of them come from [`call_dispatch_shape`]: the rule-body walk then fires
/// `type_check_node` on an entity constructor declared inside a parametric sort — which
/// is what `operation_has_no_body`'s doc means by "so non-operation symbols are not
/// misclassified" — and re-conjoining [`op_has_runnable_body`] at that site alone restores
/// all fourteen (driven, both halves). RE-MEASURED after WI-1036 deleted that site's
/// `!is_builtin` clause: the same 15 tests, unchanged. The fifteenth is
/// `wi1042_defaulted_gate_test::a_non_operation_functor_is_not_a_defaulted_spec_op`, the
/// one test that pins THIS function's answer rather than one site's use of it.
///
/// At the dot site the swap is not conjunctive either: a misclassified symbol would not
/// merely be admitted, it would take the DEFAULTED refusal predicate (a bare count over
/// the interpretability-filtered supplier list) where the old spelling took the BODY-LESS
/// one (arbitration-narrowed, unfiltered). Those reject different programs in both
/// directions. No corpus program reaches it — the precondition above — but the failure
/// would be a silently different refusal, not a louder one.
///
/// CLAUSE ORDER IS LOAD-BEARING AND IS NOT THE ORDER OF THE CONJUNCTION IT REPLACES.
/// [`impl_parent_sort_of_op`] runs FIRST — a name split plus an O(1) kind probe — and it
/// is the cheap NON-OPERATION early-out this gate previously lacked: a relational atom
/// head (dot-less, or parented by a NAMESPACE) leaves HERE, before
/// [`op_has_runnable_body`] can fall through `lookup_operation_info`'s record miss into
/// its O(N_ops) fact scan, and before [`sort_is_parametric`]'s parametric leg — which
/// WI-954 made an O(1) owner-scope read, so that last consideration no longer applies;
/// the early-out is still what keeps the FACT SCAN off a relational atom head.
///
/// MEASURED over a stdlib + host-bindings load (counters on each leg, 2026-08-07): the
/// gate is asked 523 times; the name split answers for 244 of them, 279 reach the body
/// probe and 55 the parametric leg. Applying the OLD conjunct order (`!is_builtin`, then
/// `op_has_runnable_body`, then the parent+parametric probe bundled inside
/// `spec_op_parent_sort`) to the same 523 calls: 466 reach the body probe and 80 the
/// parametric leg. Read it as an ordering comparison and not as history — the three call
/// sites did not previously share one gate, so nothing ever ran the old order over this
/// exact call set. [`call_dispatch_shape`]'s own doc carries the per-site count for
/// the walk trigger (~745 per load on examples/github-todo); WI-1036 deleted the
/// `!is_builtin` clause that used to shield it, so every one of those calls now reaches
/// this gate's own legs.
pub fn defaulted_spec_op_parent(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    let parent_sym = impl_parent_sort_of_op(kb, op_sym)?;
    if !op_has_runnable_body(kb, op_sym) {
        return None;
    }
    sort_may_be_provided(kb, parent_sym).then_some(parent_sym)
}

/// WI-1043 — THE WALK TRIGGER'S gate: `op_sym` is an OPERATION of a sort that may be
/// provided, or of a parametric data sort. Returns the declaring sort.
///
/// IT READS THE DECLARATION ALONE (WI-20261013-RYDNV): that the sort has no constructors, or
/// takes a parameter — nothing a later load can add. It asked for a provider until then, so a
/// rule body's call of `sort Util`'s operation was typed one way before a provision of `Util`
/// was loaded and another way after. What the call needs is the call's own question, put to
/// it where it is typed: a member of a sort that requires carries its chain's slots, and the
/// weave marks it ([`woven_call_dispatches`], `is_woven_slots_call`).
///
/// It is the union of the two halves — [`defaulted_spec_op_parent`]'s (a runnable default a
/// carrier may override) and [`lookup_spec_op_dispatch`]'s (body-less, resolved by call-site
/// dispatch) — AND OF AN OPERATION OF A PARAMETRIC DATA SORT, which is in neither half
/// (WI-20261011-RM247 for the body-less one, WI-20261003-4DYR6 for the bodied): its sort is
/// the only carrier a call of it can have. Its call in a rule body is still typed — its
/// arguments checked at the sort's parameters, its `@[simp]` equation fired.
///
/// ITS FIRST READER is [`call_dispatch_shape`], and it is the union because
/// [`check_apply_iter`] decides both halves in the same frame: the WI-444 block pins
/// or refuses a defaulted call, the WI-210 block dispatches a body-less one and
/// [`arbitrate_unarbitrated_supplier_tie`] refuses ITS tie. WI-1026 admitted only the
/// defaulted half, so a rule body naming a BODY-LESS spec op reached no dispatch
/// decision at all: MEASURED, `rule answer(?r) :- Desc.describe(leaf(), ?r)` on a
/// body-less `describe` loaded CLEAN and answered `[]` for every supply shape — one
/// supplier, two suppliers, own member or instance fact alike — while the identical
/// call in an operation body pins the supplied impl and refuses the tie at load
/// (WI-1027). Same program, two verdicts, decided by where the call is written.
///
/// THE OPERATION-HOOD LEG IS NOT DECORATION and is the one clause a reader will try to
/// drop, since [`spec_op_parent_sort`] already spells "member of a sort".
/// That predicate is operation-AGNOSTIC: `anthill.prelude.Option.some`, an entity
/// constructor declared inside a parametric sort, passes it. WI-1042 measured what
/// admitting that population at THIS site costs — 14 tests across 4 suites, the walk
/// firing `type_check_node` on entity-constructor calls. Both halves' own gates carry
/// the same leg (`op_has_runnable_body` / `operation_has_no_body` each require an
/// `OperationInfo`), so asking for one directly is what makes this their union — with the
/// data sort's operations, above — and not a wider reading still.
/// `wi1043_bodyless_rule_body_test::the_walk_gate_is_the_two_halves_and_a_data_sorts_-
/// operations` drives that equality over the corpus.
///
/// IT NO LONGER SPLITS A WOVEN CALL (WI-20261013-RYDNV): the weave marks a call carrying its
/// callee's slots (`is_woven_slots_call`), and the resolver reads the mark; which calls the
/// inference gives slots is [`woven_call_dispatches`]' question.
///
/// CLAUSE ORDER as [`defaulted_spec_op_parent`] measured it: the name split first (the
/// cheap non-operation early-out — every relational atom head leaves here), then the
/// `OperationInfo` probe, then the sort's own legs last. Since WI-954 the parameter leg
/// is an O(1) owner-scope read and the provider leg is one probe of an index; the order
/// is kept because the `OperationInfo` probe's fact-scan fallback is still the expensive
/// one to shield.
pub fn spec_op_call_parent(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    let parent_sym = impl_parent_sort_of_op(kb, op_sym)?;
    crate::kb::op_info::lookup_operation_info(kb, op_sym)?;
    (sort_may_be_provided(kb, parent_sym) || sort_is_parametric(kb, parent_sym))
        .then_some(parent_sym)
}

/// An operation ANOTHER sort answers for: one of a sort with a type parameter or a provider.
/// The question [`crate::kb::load::spec_operation_short_names`] asks — `Float.pow` is `Float`'s
/// own while nothing provides `Float` — and not the walk's ([`spec_op_call_parent`]), which
/// reads the declaration alone.
pub fn answered_by_another_sort(kb: &KnowledgeBase, op_sym: Symbol) -> bool {
    impl_parent_sort_of_op(kb, op_sym).is_some_and(|parent| {
        crate::kb::op_info::lookup_operation_info(kb, op_sym).is_some()
            && (sort_is_parametric(kb, parent) || spec_has_any_providers(kb, parent))
    })
}

/// Is a woven call of `op_sym` DISPATCHED — does it carry one dictionary of its sort, which
/// selects the member — rather than the slots of its chain, its sort's `requires` and then its
/// own? A body-less operation of a sort that may be provided ([`lookup_spec_op_dispatch`]), and a
/// defaulted one that owes an instance — of a sort with an abstract member or one something
/// provides, an interface its providers implement ([`defaulted_spec_op_parent`],
/// [`defaulted_member_owes_an_instance`]). A member of a sort whose every operation has a body and
/// that nothing provides — `sort Util`, `sort Holder { sort A = ?; requires WeakOrd[T = A];
/// operation hsign(…) = … }` — is the sort's own, and its call carries slots.
///
/// The inference declines a slot demand on what this answers. It asked
/// [`spec_op_call_parent`] until WI-20261013-RYDNV — "a type parameter or a provider" — so
/// `Holder.hsign`, a parametric sort's own member, was read as dispatched and woven with
/// nothing. The resolver does not ask it: the weave marks a call it gives slots
/// (`is_woven_slots_call`), a `require[X]` weaving a defaulted member of `X` with one
/// dictionary whatever `X` declares.
pub fn woven_call_dispatches(kb: &KnowledgeBase, op_sym: Symbol) -> bool {
    lookup_spec_op_dispatch(kb, op_sym).is_some()
        || defaulted_spec_op_parent(kb, op_sym).is_some_and(|s| defaulted_member_owes_an_instance(kb, s))
}

/// WI-210 — `op_sym` is a body-less operation of a sort that may be provided
/// ([`spec_op_parent_sort`]): a call of it is dispatched to the member its carrier
/// supplies, via `SortProvidesInfo` lookup, and is the sort's own where the carrier is
/// the sort.
///
/// Returns the declaring sort when `op_sym` qualifies; `None` otherwise.
///
/// NOT AN OPERATION OF A DATA SORT (WI-20261011-RM247), and that is the shared leg's
/// answer. A sort with constructors is a data sort and nothing provides one
/// (kernel-language.md §5.1), so a body-less operation it declares has no provider to be
/// dispatched to, with a parameter or without: it is the sort's own, run by its host
/// mapping, its rules or the `@[simp]` equation that defines it. Read as a dispatch
/// placeholder, `Box.open` in `sort Box { sort V = ?; entity mk(v: V); operation open(b:
/// Box[V]) -> V; rule open(?b) <=> peek(?b) @[simp] }` was held to `Box` providing `Box`
/// by every reader of this answer. The equation's guard never held: the program loaded
/// clean and the call died `OperationBodyMissing`, where the same sort without its
/// parameter ran. A caller generic in `V`, and a rule body, were refused for a `requires
/// Box[…]` or a `provides Box[…]` that no program can write.
pub fn lookup_spec_op_dispatch(kb: &KnowledgeBase, op_sym: Symbol) -> Option<Symbol> {
    // The op must be body-less (declaration only): a DEFAULTED spec op is a
    // normal-bodied op the runtime can run directly, not a call-site dispatch
    // placeholder. (Its carrier-override path is the body-agnostic
    // [`spec_op_parent_sort`] — WI-444.)
    let parent_sym = spec_op_parent_sort(kb, op_sym)?;
    operation_has_no_body(kb, op_sym).then_some(parent_sym)
}

/// WI-20261011-CR6GD — the declared operation `op_sym` has ONE definition, its clauses,
/// and no call of it can run: clauses are indexed under it, nothing executable backs it
/// (no body, no host mapping, no builtin), no provider can supply it, and it is not the
/// `eq` a carrier's equality is dispatched to.
///
/// CLAUSES ANSWER A GOAL, NOT A CALL (kernel-language.md §5.3). `operation open(b: Box) ->
/// Int64` beside `rule open(mk(v: ?v), ?v) :- true` is one definition written
/// relationally: the goal `open(mk(4), ?x)` resolves through the clause, and an expression
/// call `Box.open(Box.mk(4))` names the operation, which has nothing for eval to enter.
/// Such a call loaded clean and died `OperationBodyMissing`; [`check_apply_iter`] refuses
/// it where an operation body writes it.
///
/// NO PROVIDER CAN SUPPLY IT is asked of the OWNER and of the operation's own signature,
/// not of [`lookup_spec_op_dispatch`], and not of the knowledge base: a load may declare a
/// sort that a LATER load provides (WI-20261003-4DYR6), so "nothing provides it yet" says
/// nothing of a call whose receiver is typed at the sort. What no later load can change:
/// a namespace's operation is its own; so is a data sort's (§5.1); and so is an operation
/// of a sort with no type parameter that names no carrier
/// ([`signature_names_no_carrier`]) — no argument stands at another sort, and a sort with
/// no parameter has no witness a call could select. Any other call of a sort's operation
/// is left to the dispatch, which has the carrier in hand.
///
/// THE `eq` LEG is eval's `eq_bridge_target` read at load: a carrier's `eq` written as
/// clauses is the one operation a call does run by proving it, so `TotalFloat.eq(a, b)`
/// in an operation body stays a call.
///
/// ASKED OF A DECLARED OPERATION — its one caller holds the operation's record — and of
/// the symbol as the call resolved it. The clause index first: it is the leg nearly every
/// call leaves by, and it is two probes of a map keyed by symbol.
pub(super) fn clause_defined_own_operation(kb: &KnowledgeBase, op_sym: Symbol) -> bool {
    kb.has_clauses_under(op_sym)
        && !op_is_executable(kb, op_sym)
        && impl_parent_sort_of_op(kb, op_sym).is_none_or(|sort| {
            sort_is_data(kb, sort)
                || (!sort_is_parametric(kb, sort) && signature_names_no_carrier(kb, op_sym, sort))
        })
        && !kb.is_carrier_eq_member(op_sym)
}

/// WI-20260909-M8QWJ — a call of `op_sym`, in an operation body, that NOTHING CAN RUN
/// although its operation may be provided: `Some(Unselectable)` when it is one.
///
/// `op_sym` is a member of a sort that may be provided ([`spec_op_parent_sort`]), and the
/// call reaches, at the sort ITSELF, an operation with nothing of its own a call runs — no
/// body, host mapping or builtin, not the `eq` a carrier's equality dispatches to, and not
/// `Error.reify`'s frame. That is `op_sym` when it has no body; when it has one, it is a
/// member of the same sort its body calls, at any depth ([`sibling_reached_unrunnable`]):
/// a default body run at the sort itself dispatches its siblings to the sort's own members
/// (MEASURED by review: `sort Util { operation helper(x: Int64) -> Int64; operation
/// other(x: Int64) -> Int64 = helper(x) }` and `Util.other(1)` loaded and died at eval). A
/// `@[simp]` equation does not count: the build frame tries the rewrite before this call is
/// typed, so a call that reaches here is one no equation rewrote (MEASURED by review: with
/// `rule ping() <=> 3 @[simp]` blocked by the sort's parameter and a provider,
/// `MySpec.ping()` loaded and died at eval). A provider could still answer, through the
/// carrier a call brings — and THIS call brings none:
///
///   * its signature names no carrier ([`signature_names_no_carrier`]): no argument,
///     result or effect stands at the sort or at a parameter of it, so neither the typer
///     nor a runtime value can say which provider is meant — and it is GROUND
///     ([`signature_is_ground`]), so no parameter the first reader does not see can carry
///     one either. A higher-kinded carrier is such a parameter: `sort Monad[M[T]]`'s
///     `map(m: M[A], …)` stands at `M` in no form [`signature_names_no_carrier`] reads, and
///     the value of `m` directs the dispatch (MEASURED: without this leg, every
///     `Monad.map` over a `Result` was refused). Only an argument at such a parameter
///     directs it, and only to a provider, so a signature applying none, or a sort nothing
///     provides, is held to this whatever the signature's own type parameters: a user
///     effect's `Err2.reify[Rho, X, T1](body: () -> X @ {Err2[T1], Rho})` loaded and died
///     `OperationBodyMissing`, with a provider of `Err2` declared and without;
///   * or its signature names the sort in its result alone, as the sort itself
///     ([`SignatureCarrier::ResultOnly`]): `Mon.unit(x: Int64) -> Self` in a `sort Mon`
///     with no parameter. `Self` in a sort is that sort, so the result names no provider
///     (kernel-language.md §5.4): MEASURED on the tree before (WI-20261017-CK7PP), with a
///     provider `Box`, `Mon.unit(7)` loaded and died `OperationBodyMissing`. Ground here
///     too: where the sort has parameters the type expected of the result binds them, and
///     a provision at that binding answers (`IntBag provides Bag[T = Int64]` answers
///     `Bag.empty()` at `Bag[T = Int64]`, MEASURED), which only the dispatch can see — it
///     refuses such a call where it finds nothing (`check_apply_iter`, after the
///     dispatch). A site that does not dispatch (`dispatched` false: the bare zero-arg
///     reading `empty`) never reaches a provision that way — MEASURED, the bare `empty` at
///     `Bag[T = Int64]` died beside `IntBag` — and asks this of every result-only member;
///   * no requirement in scope reaches the sort — the enclosing operation's own
///     `requires`, the enclosing frame's chain, or a requirement either of them requires
///     in turn ([`requires_tree`]: `User requires Mid` and `Mid requires Deep` puts `Deep`
///     in `User`'s reach) — and the enclosing sort neither is the sort (a sibling call
///     runs at the instance its body was entered at, which this call's own caller decides)
///     nor, having no constructors, provides it;
///   * the call writes no bracket and no receiver type (`selects`) — `Sp.op[…](…)`, or
///     the dot on a type value `Desc[T = Leaf].label()`, whose bracket rides the call as
///     its receiver type — either of which may name the carrier.
///
/// So the call runs at the sort itself and dies `OperationBodyMissing` — MEASURED for
/// `sort MySpec { sort T = ?; operation ping() -> Int64 }` with `MySpec.ping()` in a body,
/// with and without a provider `W provides MySpec[T = Int64]` that implements `ping`, and
/// for the clause-defined twin `sort Util { sort T = ?; operation open(b: Int64) -> Int64;
/// rule open(?v, ?v) :- true }` that [`clause_defined_own_operation`] leaves to the
/// dispatch because the parameter could name a provider through a requirement.
///
/// THE ABSTRACT CASE IS NOT THIS ONE. `operation g[A](x: A) -> Int64 requires Sp[T = A] =
/// Sp.name()` names no carrier either, and answers the provider its caller supplies —
/// that is what a `requires` licenses (WI-325), and the requirement leg is what keeps it.
pub(super) fn unselectable_spec_operation_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    op_sym: Symbol,
    selects: bool,
    dispatched: bool,
) -> Option<Unselectable> {
    if selects {
        return None;
    }
    let spec = spec_op_parent_sort(kb, op_sym)?;
    let result_only = match signature_carrier(kb, op_sym, spec)? {
        SignatureCarrier::Named => return None,
        SignatureCarrier::NamesNone => false,
        SignatureCarrier::ResultOnly => true,
    };
    let provided = spec_has_any_providers(kb, spec);
    // Proposal 074 stage 3: a provided sort with a dictionary and no parameter has its provider
    // chosen at load ([`parameterless_provider_call`]).
    if provided && !result_only && is_parameterless_dictionary_sort(kb, spec) {
        return None;
    }
    let directed = if result_only {
        dispatched
    } else {
        provided && applies_higher_kinded_param(kb, op_sym, spec)
    };
    if directed && !signature_is_ground(kb, op_sym) {
        return None;
    }
    let spec_canon = kb.canonical_sort_sym(spec);
    let reached = if kb.op_body_node(op_sym).is_some() {
        sibling_reached_unrunnable(kb, op_sym, spec_canon, &mut SmallVec::new())?
    } else if runs_nothing_of_its_own(kb, op_sym) {
        op_sym
    } else {
        return None;
    };
    if !nothing_in_scope_selects(kb, env, spec) {
        return None;
    }
    let reached_canon = kb.canonical_sym(reached);
    Some(Unselectable {
        spec,
        reached,
        clauses: kb.has_clauses_under(reached_canon) || kb.has_clauses_under(reached),
        result_only,
        provided,
    })
}

/// Does a parameter or the result of `op` apply a higher-kinded parameter of `sort` — one with
/// parameters of its own, `M` of `sort Monad[M[T]]` — anywhere in its type (`m: M[A]`, `ms:
/// List[T = M[A]]`, `-> M[A]`), so that an argument's value, or the type expected of the
/// result, can direct the call to a provider? MEASURED: `Cnt.count([some(1)])` over
/// `count[A](ms: List[T = M[A]])` answers through `Option`'s provision.
fn applies_higher_kinded_param(kb: &KnowledgeBase, op: Symbol, sort: Symbol) -> bool {
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, op) else {
        return false;
    };
    let higher_kinded = |head: Symbol| {
        let head = kb.canonical_sym(head);
        kb.type_param_syms_of(sort).iter().any(|param| {
            kb.canonical_sym(*param) == head && !kb.type_param_syms_of(*param).is_empty()
        })
    };
    let probe = |te: &TypeExtractor| match te {
        TypeExtractor::Parameterized { base, .. } | TypeExtractor::SortRef(base)
            if higher_kinded(*base) =>
        {
            Some(true)
        }
        _ => None,
    };
    let applies = |ty: &Value| type_any_part(kb, ty, &probe);
    rec.params.iter().any(|(_, ty)| applies(ty)) || applies(&rec.return_type)
}

/// WI-20260909-M8QWJ — nothing where a call of a member of `spec` is written supplies
/// `spec`: the enclosing sort neither is it nor, without constructors, provides it, and no
/// requirement in scope reaches it — the enclosing operation's own `requires`, the
/// enclosing frame's chain, or a requirement either of them requires in turn
/// ([`requirement_reaches`]).
///
/// A member of the sort, or of a sort without constructors that provides it, is entered at
/// the instance of the value it was dispatched on, and a call there reaches that instance's
/// member (`Mid provides Sp` with `operation other(m: Self) -> Int64 = Sp.name()`, entered
/// at a `W`, answers `W.name`). A member of a sort WITH constructors runs at that sort,
/// which is no instance of the called one: MEASURED on the tree before (WI-20261017-CK7PP),
/// `Sp.name()` in a member of `W provides Sp` loaded and died `OperationBodyMissing`, though
/// `W` declares `name`.
pub(super) fn nothing_in_scope_selects(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    spec: Symbol,
) -> bool {
    if entered_at_an_instance_of(kb, env, spec) {
        return false;
    }
    let spec_canon = kb.canonical_sort_sym(spec);
    let in_scope: SmallVec<[Symbol; 4]> = env
        .op_requires()
        .iter()
        .chain(env.enclosing_frame_chain().entries())
        .map(|entry| entry.required_sort)
        .collect();
    let mut visited: SmallVec<[Symbol; 8]> = SmallVec::new();
    !in_scope
        .into_iter()
        .any(|required| requirement_reaches(kb, required, spec_canon, &mut visited))
}

/// The body being typed is a member of `spec` itself, or of a sort without constructors
/// that provides it, and so runs at the instance of `spec` it was entered with: a call of a
/// member of `spec` there is that instance's member, taken from the frame's dictionary where
/// no argument directs it (kernel-language.md §5.2, "A spec's default body is not such a
/// dispatch").
pub(super) fn entered_at_an_instance_of(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    spec: Symbol,
) -> bool {
    env.enclosing_sort().is_some_and(|enclosing| {
        same_sort_canonical(kb, enclosing, spec)
            || (sort_provides(kb, enclosing, spec)
                && !sort_is_data(kb, kb.canonical_sort_sym(enclosing)))
    })
}

/// WI-20260909-M8QWJ — what [`unselectable_spec_operation_call`] found: the sort that may
/// be provided, the operation the call reaches at that sort itself and that runs nothing
/// (the called operation, or a member its body calls), whether clauses are indexed under
/// that operation, and whether the called operation names the sort in its result alone —
/// each changes the repair the refusal names.
#[derive(Clone, Copy, Debug)]
pub(super) struct Unselectable {
    pub(super) spec: Symbol,
    pub(super) reached: Symbol,
    pub(super) clauses: bool,
    pub(super) result_only: bool,
    /// Some sort provides `spec`: where none does, no bracket names an instance either.
    pub(super) provided: bool,
}

/// A CALL THAT NOTHING ELSE NAMES THE INSTANCE OF NAMES IT ITSELF (user, 2026-10-17):
/// `Some(refusal)` for a call, in an operation body, of a member of a sort that may be
/// provided ([`spec_op_parent_sort`]) whose signature names nothing of that sort — no
/// argument, result or effect stands at the sort or at a parameter of it, and it is ground
/// ([`signature_names_no_carrier`], [`signature_is_ground`]) — whose bracket fixes none of
/// the sort's parameters, that selects no provider, and where some sort provides it.
///
/// THE CALL'S BRACKET IS THE ONE PLACE LEFT TO SAY IT. A member whose argument, result or
/// effect names the sort has its instance inferred from the call's types (a carrier only in
/// the result is read off the type expected of it, WI-508); one whose signature names
/// nothing of it does not, and a `requires` in scope does not stand in: it supplies the
/// evidence for the instance a call names and says nothing of which instance that is.
/// `Stamp.stamp()` under `requires Stamp[T = A]` ran at `A`, and now advises
/// `Stamp.stamp[T = A]()`; `TypeValue.type_value()` under `requires TypeValue[T = B]`
/// advises `TypeValue.type_value[T = B]()`. Read from the clause, the call answered the
/// clause's instance whatever it meant: a member of `Box` writing `type_value()` under
/// `requires TypeValue[T = V]` answered `V` and not `Box[V = V]`.
///
/// NOR DOES A LONE PROVIDER. Inferring the call's instance from the one sort that provides
/// the sort would read past the clause the author wrote: `pick(x: Box) requires Desc[T =
/// x.E] = Desc.tag()`, with `Red` the only provider, answered `Red`'s tag at a box of `Blue`,
/// whose requirement no provider answers. With NO provider there is no instance to choose
/// and the sort's own operation runs (`Error.reify`, whose boundary the interpreter
/// installs); where that runs nothing, [`unselectable_spec_operation_call`] refuses it.
///
/// NOT REFUSED: a sibling call in a member of the sort itself, which is at the instance its
/// body was entered at (`place_sibling_call_at_callers_instance`); a sort that declares no
/// parameter, which has no instance to name; and a rule body, whose calls the rule-body walk
/// and the requirement weave decide. A member of a sort that PROVIDES the callee's is refused
/// as any other caller is: every sort provides `TypeValue`, and exempted, `type_value()` in a
/// member of `Box` under `requires TypeValue[T = V]` still answered `V`.
pub(super) fn receiver_less_call_names_no_instance(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    fn_sym: Symbol,
    selections: &[InstanceSelection],
    span: Option<Span>,
) -> Option<TypeError> {
    if env.in_rule_body() || !selections.is_empty() {
        return None;
    }
    let spec = spec_op_parent_sort(kb, fn_sym)?;
    // The spec's own static operation, which no provider overrides, in a spec no sibling of
    // whose needs an instance: it runs at no instance ([`static_call_owes_no_instance`]).
    if static_call_owes_no_instance(kb, fn_sym, spec) {
        return None;
    }
    if !signature_names_no_carrier(kb, fn_sym, spec) || !signature_is_ground(kb, fn_sym) {
        return None;
    }
    if env
        .enclosing_sort()
        .is_some_and(|enclosing| same_sort_canonical(kb, enclosing, spec))
    {
        return None;
    }
    if kb.type_params_of_sort(spec).is_empty() || call_fixes_a_sort_param(kb, subst, spec) {
        return None;
    }
    // A SUB-INTERFACE answers at no instance of its own — a provider without constructors
    // whose row forwards its own parameters (`Mid provides Base[T = T]`): its values are its
    // providers' values. Where only such rows provide the sort, nothing provides it, and the
    // sort's own operation runs (`Mid.f()`, reaching `Base.f` through the provision).
    // `TypeValue` has no row: every declared sort provides it, made from its type. Read off the
    // rows, `type_value()` under `requires TypeValue[T = A]` loaded (MEASURED: two tests of
    // `wi_9wvt7_type_value_bracket_test` and `wi_64272 …h5_no_other_spec_answers_at_an_open_slot`).
    if !provided_by_every_sort(kb, spec) {
        let rows: Vec<ProvidesRow> = provides_rows_of_spec(kb, spec).collect();
        rows.iter().find(|row| {
            sort_is_data(kb, row.provider)
                || !is_param_forwarding(kb, row.provider, row.spec_base, &row.bindings(kb))
        })?;
    }
    // The bracket to write: the bindings of the one clause over the sort in scope, where
    // there is one — the instance it holds evidence for — and the sort's parameters left for
    // the author to fill otherwise.
    let bindings = sole_chain_entry_over_spec(kb, env.enclosing_frame_chain(), spec)
        .and_then(|entry| goal_from_requires_entry(kb, &entry))
        .map(|goal| {
            goal.bindings
                .iter()
                .map(|(k, v)| format!("{} = {}", kb.local_name_of(*k), binding_as_the_caller_writes(kb, v)))
                .collect::<Vec<_>>()
                .join(", ")
        })
        .filter(|b| !b.is_empty())
        .unwrap_or_else(|| {
            kb.type_params_of_sort(spec)
                .iter()
                .map(|p| format!("{p} = …"))
                .collect::<Vec<_>>()
                .join(", ")
        });
    let args = match crate::kb::op_info::lookup_operation_info(kb, fn_sym) {
        Some(rec) if rec.params.is_empty() => "()",
        _ => "(…)",
    };
    Some(TypeError::CallNamesNoInstance {
        span,
        op: fn_sym,
        spec,
        suggestion: format!("{}[{bindings}]{args}", kb.qualified_name_of(fn_sym)),
    })
}

/// A binding of a clause in scope as the caller writes it in a bracket: a type parameter of
/// the enclosing declaration by its own name (`P`, where the clause holds the parameter's
/// symbol, printed `tagOfP.P` by the goal's renderer), anything else as written.
fn binding_as_the_caller_writes(kb: &KnowledgeBase, v: &Value) -> String {
    let param = match v.head(kb) {
        ViewHead::Ident(s) => Some(s),
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            ..
        } if v.named_keys(kb).is_empty() => Some(s),
        ViewHead::Var(Var::Global(var)) => kb.type_param_of_canonical_var(var),
        _ => None,
    };
    match param.filter(|s| is_sort_param_symbol(kb, *s)) {
        Some(s) => type_param_display_name(kb, s),
        None => format_value_for_goal(kb, v),
    }
}

/// Does the call's substitution bind one of `sort`'s own type parameters — what a bracket, an
/// argument or the expected type fixed of the instance the call is at.
pub(super) fn call_fixes_a_sort_param(kb: &KnowledgeBase, subst: &Substitution, sort: Symbol) -> bool {
    sort_type_params_as_pairs(kb, sort)
        .iter()
        .any(|(_, t)| matches!(kb.get_term(*t), Term::Var(Var::Global(v)) if subst.resolve_as_value(*v).is_some()))
}

/// WI-20260909-M8QWJ — `op` has nothing of its own a call runs: no body, no host mapping
/// or builtin ([`op_is_executable`], spelled with the side tables — its body leg builds the
/// whole operation record, and this runs on every call of a sort's member with no
/// receiver), it is not the `eq` a carrier's equality dispatches to, and not
/// `Error.reify`'s frame.
pub(super) fn runs_nothing_of_its_own(kb: &KnowledgeBase, op: Symbol) -> bool {
    kb.op_body_node(op).is_none()
        && !kb.is_builtin(op)
        && !kb.is_host_mapped_op(op)
        && !kb.is_carrier_eq_member(op)
        && !kb.is_reify_operation(kb.canonical_sym(op))
}

/// Proposal 073 §1 (WI-20261105-CBRD2) — no call of `op` can run in this knowledge base: it
/// runs nothing of its own ([`runs_nothing_of_its_own`]), and no provider of the sort it is a
/// member of supplies one the running interpreter runs (`runs_here`), so no dispatch finds a
/// member at any carrier. Its run ends where the dispatch does, `OperationBodyMissing`
/// (`Interpreter::unrunnable_target_error`), which the resolver reads as unreduced
/// (kernel-language §8.3): `Set.insert(Set.empty(), 1)`, which nothing implements, and
/// `Shape.area(sq(n: 2))` where `Sq.area` is a mapping in another language only. The
/// resolver's bridge answers such a call so before it would derive, from the argument values,
/// the dictionaries nothing would be entered with, or find from the value a member it cannot
/// run (`call_op_bridged`).
pub(crate) fn no_call_of_it_runs(
    kb: &KnowledgeBase,
    op: Symbol,
    runs_here: impl Fn(&KnowledgeBase, Symbol) -> bool,
) -> bool {
    runs_nothing_of_its_own(kb, op)
        && impl_parent_sort_of_op(kb, op).is_none_or(|sort| {
            // A provider whose resolution is refused is left to the dispatch, which reports it.
            provides_rows_of_spec(kb, sort).all(|row| {
                resolve_op_target(kb, row.provider, op)
                    .is_ok_and(|member| member == op || !runs_here(kb, member))
            })
        })
}

/// WI-20260909-M8QWJ — the first member of `spec_canon`, or of a sort it provides, that
/// `op`'s BODY reaches through calls of such members, at any depth, and that runs nothing
/// at the sort itself. A provided sort's member is reached as a sibling is: a body of a sort
/// without constructors is entered at a value's instance ([`nothing_in_scope_selects`]),
/// and one run at the sort itself has none — MEASURED (WI-20261017-CK7PP): `sort Mid {
/// provides Sp; operation other() -> Int64 = Sp.name() }` and `Mid.other()` loaded and died
/// at `Sp.name`. Running nothing is:
/// [`runs_nothing_of_its_own`], no `@[simp]` equation (the rewrite may have fired inside the
/// body, which this walk does not see, so one counts as a definition here), and a ground
/// signature naming no carrier, or the sort in its result alone — a member a value or a type
/// could direct to a provider is not this sort's to answer. MEASURED for the second
/// (WI-20261017-CK7PP): `sort Mon { operation unit(x: Int64) -> Self; operation two() ->
/// Self = unit(2) }` with a provider `Box`, and `Mon.two()` loaded and died at `Mon.unit`.
/// A call carrying its dictionary (`ApplyWithin`) is not followed:
/// the dictionary is the selection. `visited` ends a recursion between members.
fn sibling_reached_unrunnable(
    kb: &KnowledgeBase,
    op: Symbol,
    spec_canon: Symbol,
    visited: &mut SmallVec<[Symbol; 8]>,
) -> Option<Symbol> {
    let canon = kb.canonical_sym(op);
    if visited.contains(&canon) {
        return None;
    }
    visited.push(canon);
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(kb.op_body_node(op)?)];
    while let Some(occ) = stack.pop() {
        let Some(expr) = occ.as_expr() else {
            continue;
        };
        let callee = match expr {
            Expr::Apply { functor, .. } => Some(*functor),
            Expr::VarRef { name } => Some(*name),
            _ => None,
        };
        let sibling = callee.and_then(|c| {
            spec_op_parent_sort(kb, c)
                .filter(|&parent| sort_provides(kb, spec_canon, parent))
                .map(|parent| (c, parent))
        });
        if let Some((sibling, parent)) = sibling {
            if kb.op_body_node(sibling).is_some() {
                if let Some(found) = sibling_reached_unrunnable(kb, sibling, spec_canon, visited)
                {
                    return Some(found);
                }
            } else if runs_nothing_of_its_own(kb, sibling)
                && crate::kb::simp_rewrite::equation_clause_census(kb, kb.canonical_sym(sibling))
                    .simp_tagged
                    == 0
                && matches!(
                    signature_carrier(kb, sibling, parent),
                    Some(SignatureCarrier::NamesNone | SignatureCarrier::ResultOnly)
                )
                && signature_is_ground(kb, sibling)
            {
                return Some(sibling);
            }
        }
        crate::kb::node_occurrence::for_each_child(expr, |child| stack.push(Rc::clone(child)));
    }
    None
}

/// WI-20260909-M8QWJ — is `spec_canon` the requirement `required`, or one it requires in
/// turn, at any depth ([`requires_tree`])? `visited` holds the sorts already walked, so a
/// requirement cycle ends.
fn requirement_reaches(
    kb: &mut KnowledgeBase,
    required: Symbol,
    spec_canon: Symbol,
    visited: &mut SmallVec<[Symbol; 8]>,
) -> bool {
    let required = kb.canonical_sort_sym(required);
    if required == spec_canon {
        return true;
    }
    if visited.contains(&required) {
        return false;
    }
    visited.push(required);
    fn in_tree(kb: &KnowledgeBase, nodes: &[RequiresNode], spec_canon: Symbol) -> bool {
        nodes.iter().any(|node| {
            kb.canonical_sort_sym(node.entry.required_sort) == spec_canon
                || in_tree(kb, &node.sub_requires, spec_canon)
        })
    }
    let tree = requires_tree(kb, required);
    in_tree(kb, &tree, spec_canon)
}

/// WI-20260909-M8QWJ — every type `op_sym`'s declaration writes — each parameter's, the
/// result and the effect row — is ground: no type variable and no sort parameter anywhere
/// ([`type_is_ground`]). `false` for a symbol with no operation record.
fn signature_is_ground(kb: &KnowledgeBase, op_sym: Symbol) -> bool {
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, op_sym) else {
        return false;
    };
    rec.params.iter().all(|(_, ty)| type_is_ground(kb, ty))
        && type_is_ground(kb, &rec.return_type)
        && rec.effects.iter().all(|e| type_is_ground(kb, e))
}

/// How the goal of a clause-defined operation of `arity` parameters is spelled, read off
/// the clauses written under it: with the result as one more column where a clause's head
/// has one argument more than the operation declares, at the operation's own arity
/// otherwise. The column is positional and last (§5.3). The refusal names the spelling
/// that answers, so it is the written heads that say which — a `Bool` operation may be
/// given its result as a column too.
pub(super) fn clause_defined_operation_goal(
    kb: &KnowledgeBase,
    op_sym: Symbol,
    arity: usize,
) -> String {
    let short = short_name_of(kb.qualified_name_of(op_sym));
    let result_column = kb.rules_by_functor_iter(op_sym).any(|rid| {
        matches!(
            kb.rule_head_value(rid).head(kb),
            ViewHead::Functor { pos_arity, .. } if pos_arity == arity + 1
        )
    });
    match (result_column, arity) {
        (true, 0) => format!("{short}(?result)"),
        (true, _) => format!("{short}(…, ?result)"),
        (false, 0) => format!("{short}()"),
        (false, _) => format!("{short}(…)"),
    }
}

/// WI-20261025-ZAWX9 — why a dictionary's provider gives a spec operation no single
/// implementation ([`resolve_op_target`]).
pub(crate) enum ProviderSupplyRefusal {
    /// TWO SUPPLIERS at the application `carrier`: the provider's own member and its
    /// provision's binding (`provides Desc[T = Leaf, name = otherName]` beside a runnable
    /// `Leaf.name`), each one the interpreter can run.
    ///
    /// The call by name refuses the same pair at load (WI-1012, `supplier_tie_error`), and
    /// nothing breaks it there: 058 §3.2's rung 2a names a PROVIDER, and every candidate
    /// here is the one provider's ([`SpecOpSupplier::provider`] maps an own member and a
    /// binding to the carrier — WI-861's "one provider saying two things"). So no rung can
    /// break it here either, and it is not asked.
    Tie {
        carrier: Symbol,
        candidates: SmallVec<[SpecOpSupplier; 2]>,
    },
    /// The provider provides the spec at several applications and supplies the operation
    /// differently at them ([`ProviderSupply::PerApplication`]); a dictionary names the
    /// provider alone, so which of them it is cannot be read off it.
    PerApplication {
        provider: Symbol,
        applications: SmallVec<[ProvisionApplication; 2]>,
    },
    /// The provider's provision of the spec at `application` is derived through two specs
    /// that write the operation differently ([`member_of_the_derivation`]): each route, the
    /// spec it goes through and the member it writes. `V provides Mid1[T = Int64]` beside
    /// `V provides Mid2[T = Int64]`, each forwarding to `Sp2` with a `name` of its own.
    Routes {
        provider: Symbol,
        application: Option<SpecApplication>,
        routes: DerivedRoutes,
    },
}

impl ProviderSupplyRefusal {
    /// The refusal as the typer raises it at a call it types: the supplier tie in the words
    /// the call by name uses for it ([`supplier_tie_error`]), and the per-application case in
    /// its own.
    pub(crate) fn type_error(
        self,
        kb: &KnowledgeBase,
        spec_op: Symbol,
        span: Option<Span>,
    ) -> TypeError {
        self.rendered(kb, spec_op).type_error(spec_op, span, None)
    }

    /// The refusal with its suppliers rendered, as a dispatch carries it.
    pub(crate) fn rendered(self, kb: &KnowledgeBase, spec_op: Symbol) -> UnsuppliedDispatch {
        match self {
            ProviderSupplyRefusal::Tie {
                carrier,
                candidates,
            } => UnsuppliedDispatch::Tie {
                carrier,
                candidates: render_suppliers(
                    kb,
                    &candidates,
                    short_name_of(kb.qualified_name_of(spec_op)),
                ),
                repair: supplier_tie_repair(kb, spec_op, &candidates),
            },
            ProviderSupplyRefusal::PerApplication {
                provider,
                applications,
            } => UnsuppliedDispatch::PerApplication {
                detail: per_application_supply(kb, spec_op, provider, &applications),
            },
            ProviderSupplyRefusal::Routes {
                provider,
                application,
                routes,
            } => UnsuppliedDispatch::Routes {
                detail: routes_supply(kb, spec_op, provider, application.as_ref(), &routes),
            },
        }
    }
}

/// WI-20261025-7K84M — a [`ProviderSupplyRefusal`] rendered, which is what
/// [`DispatchOutcome::Unsupplied`] carries: the provider the dispatch resolved gives the called
/// operation two implementations, or one per application where the instance names none.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnsuppliedDispatch {
    /// Two suppliers at `carrier`, each rendered by its route ([`render_suppliers`]).
    Tie {
        carrier: Symbol,
        candidates: Vec<String>,
        repair: SupplierTieRepair,
    },
    /// [`per_application_supply`]'s sentence.
    PerApplication { detail: String },
    /// [`routes_supply`]'s sentence.
    Routes { detail: String },
}

impl UnsuppliedDispatch {
    /// The refusal as one sentence, where it is met building a dictionary a call asked for
    /// (`Dictionary.instance[…]()`), in the words its other faces use.
    pub(crate) fn sentence(self, kb: &KnowledgeBase, spec_op: Symbol) -> String {
        match self {
            UnsuppliedDispatch::Tie {
                carrier,
                candidates,
                repair,
            } => ambiguous_spec_op_dispatch_message(
                kb.qualified_name_of(spec_op),
                kb.qualified_name_of(carrier),
                &candidates,
                repair,
                None,
            ),
            UnsuppliedDispatch::PerApplication { detail } | UnsuppliedDispatch::Routes { detail } => format!(
                "a call of `{}` that no dictionary can answer: {detail}",
                kb.qualified_name_of(spec_op),
            ),
        }
    }

    /// The refusal at the call of `spec_op`, or at a call building the dictionary of the
    /// requirement `in_dictionary` names.
    pub(crate) fn type_error(
        self,
        spec_op: Symbol,
        span: Option<Span>,
        in_dictionary: Option<String>,
    ) -> TypeError {
        match self {
            UnsuppliedDispatch::Tie {
                carrier,
                candidates,
                repair,
            } => TypeError::AmbiguousSpecOpDispatch {
                span,
                op: spec_op,
                carrier,
                candidates,
                repair,
                in_dictionary,
            },
            UnsuppliedDispatch::PerApplication { detail } | UnsuppliedDispatch::Routes { detail } => {
                TypeError::DictionaryCannotAnswer {
                    span,
                    op: spec_op,
                    detail,
                }
            }
        }
    }
}

/// The per-application refusal's sentence, shared by its load face
/// ([`ProviderSupplyRefusal::type_error`]) and its eval face (`EvalError::dispatch_refused`).
pub(crate) fn per_application_supply(
    kb: &KnowledgeBase,
    spec_op: Symbol,
    provider: Symbol,
    applications: &[ProvisionApplication],
) -> String {
    let op_qn = kb.qualified_name_of(spec_op);
    let short = short_name_of(op_qn);
    let spec_sym = impl_parent_of_op(kb, spec_op);
    let spec = spec_sym.map_or(op_qn, |s| kb.qualified_name_of(s));
    let each: Vec<String> = applications
        .iter()
        .map(|app| {
            let what = if app.suppliers.is_empty() {
                format!("nothing — `{op_qn}`'s default")
            } else {
                render_suppliers(kb, &app.suppliers, short).join(" and ")
            };
            let at = app
                .application
                .display_of(kb, spec_sym)
                .unwrap_or_else(|| kb.qualified_name_of(app.about).to_string());
            format!("at `{at}`, {what}")
        })
        .collect();
    format!(
        "`{p}` provides `{spec}` at {n} applications and supplies `{short}` differently at them \
         ({}), and a dictionary names its provider, not the application it is for. Supply \
         `{short}` alike at every application of `{spec}` `{p}` provides, or as a member of `{p}`",
        each.join("; "),
        p = kb.qualified_name_of(provider),
        n = applications.len(),
    )
}

/// The sentence of a provision reached through two specs that write `spec_op` differently,
/// shared by its load face ([`ProviderSupplyRefusal::type_error`]) and its eval face
/// (`EvalError::dispatch_refused`).
pub(crate) fn routes_supply(
    kb: &KnowledgeBase,
    spec_op: Symbol,
    provider: Symbol,
    application: Option<&SpecApplication>,
    routes: &[(Symbol, Symbol)],
) -> String {
    let op_qn = kb.qualified_name_of(spec_op);
    let short = short_name_of(op_qn);
    let spec_sym = impl_parent_of_op(kb, spec_op);
    let spec = application
        .and_then(|application| application.display_of(kb, spec_sym))
        .unwrap_or_else(|| spec_sym.map_or(op_qn, |s| kb.qualified_name_of(s)).to_string());
    let through: Vec<String> = routes
        .iter()
        .map(|(origin, _)| format!("`{}`", kb.qualified_name_of(*origin)))
        .collect();
    let each: Vec<String> = routes
        .iter()
        .map(|(origin, member)| {
            format!("`{}` through `{}`", kb.qualified_name_of(*member), kb.qualified_name_of(*origin))
        })
        .collect();
    format!(
        "`{p}` provides `{spec}` through {}, and they write `{short}` differently ({}). Two routes \
         to one provision must agree: write `{short}` on `{p}`, which answers before them",
        through.join(" and through "),
        each.join(", "),
        p = kb.qualified_name_of(provider),
    )
}

/// Resolve `spec_op` against a dispatching impl sort to its concrete target op: the one
/// implementation the provider supplies for it — its own member, a provision's binding
/// (`fact HasZero[T = Tag, zero = tagZero]`, WI-431) or a witness's member — `Err` where it
/// supplies two, and where it supplies none, the member of the spec its row of the spec is
/// derived through ([`member_of_the_derivation`]), else the spec's default for a defaulted
/// operation and what the provider's table inherits (WI-240) for a body-less one — `spec_op`
/// itself when that is nothing (a builtin, or a Pin-now / already-concrete op the dict carries
/// no row for).
///
/// The single source for dict-threaded op resolution: [`dictionary_operations`] asks it once
/// per operation where a dictionary is BUILT, and every dispatch reads the answer off the
/// dictionary (WI-20261216-P0R3N) — the interpreter's `Interpreter::dispatch_via_sort_ops_table`
/// and the reflect `Dictionary.resolveOp` / `Dictionary.ops` faces read the same entry, so they
/// cannot drift. `spec_op` is expected to be a RESOLVED (canonical) symbol.
///
/// AN OPERATION WHOSE ANSWER IS ITS DICTIONARY (`TypeValue.type_value`,
/// [`crate::kb::resolve::BuiltinTag::answers_from_its_dictionary`]) is its builtin at every
/// provider. Its instances are the loader's, none may be written (065 §2), and a carrier's
/// own operation of the same name is no member of one: taken here, `sort Boom { … operation
/// type_value() -> Type = Other }` answered `TypeValue.type_value[T = Boom]()` with `Other`,
/// and a boundary at `Boom` admitted what it named (MEASURED), and one of another signature
/// died at the call.
///
/// WI-20261025-ZAWX9 — A DEFAULTED `spec_op` IS RESOLVED AS ITS CALL BY NAME IS: the
/// suppliers the provider writes, narrowed to what the interpreter can run
/// ([`provider_override_suppliers`] — the provider dual of the by-name
/// [`carrier_override_suppliers`]), the default body only where none is left, and
/// `Err` where two are ([`ProviderSupplyRefusal`]). It used to take the raw table entry
/// whatever it was, and to reach the binding only for a BODY-LESS op: through a
/// `requires` dictionary a provision's `name = otherName` ran the default (a silent 1
/// where the call by name answered 7), and an own member written as clauses was
/// entered and died `OperationBodyMissing`. MEASURED on 724492e6, the three shapes of
/// `wi_zawx9_defaulted_dictionary_dispatch_test`.
///
/// "DEFAULTED" IS ASKED OF `spec_op`, and the readers hand this either a spec operation
/// or a member already chosen — a supplier the typer pinned (`threads_instance`'s
/// `impl_op`, eval's WI-415 route) or a raw table row (`Dictionary.ops`). A member of a
/// data sort is no spec operation and keeps the table's answer, itself. A member of a
/// sort that may be provided reads as a defaulted operation of THAT sort, whose
/// provisions write none of it, so it answers itself as well — or, where the
/// dictionary's provider is another sort that declares a member of that name of its own,
/// that member ([`carrier_own_op`]). Eval cannot tell the two kinds of
/// symbol apart on the WI-415 route, whose call records the member as the operation it
/// named, so the rule is one for both. `Dictionary.ops` asks an own-member row by the spec
/// operation it backs where the member is not that operation's answer, so the two reflect
/// faces agree (`dict_ops`).
///
/// A SAME-NAMED OPERATION OF ANOTHER SORT IS NOT A SUPPLIER: the provider's own member is
/// [`carrier_own_op`]'s, whose owner must be the provider. A short-name table's row could be
/// another spec's operation the provider inherited (WI-1042: one of two specs with one short
/// name; WI-1091: `FiniteCollection.filter` at a carrier whose row is `Iterable.filter`), and
/// that row is what a dictionary call used to enter — an operation of another contract,
/// chosen by the order the provisions were read in. A defaulted operation runs its default,
/// as the call by name does, and since WI-20261216-70TBJ a BODY-LESS one the provider
/// supplies nothing for answers itself: a provider inherits nothing by name.
///
/// COST, MEASURED (optimized build, 20 000 dictionary calls against a plain call in the
/// same process, four runs of each build at CPU_Speed_Limit 100): a defaulted dispatch's
/// overhead went from 3.7–5.3 µs to 5.0–6.5 µs — the provider walk, which the old table
/// read skipped on its first hit — and a body-less one stayed at 3.5–4.1 µs. WI-20261025-7K84M
/// gave the body-less one the walk too: MEASURED, the anthill-core build the gate runs, 200 000
/// calls through `requires` of a body-less operation the provider's own member answers,
/// against the call by name, four runs each, the overhead went from about 1.65 µs to 2.5 µs.
/// That cost is paid where a dictionary is built now, once per (provider, spec, application)
/// ([`dictionary_operations`]' memo), and a dispatch pays a read of the dictionary's entry.
///
/// What the walk reads is declarations the load computes BEFORE its typer runs, which is where
/// dictionaries are built (`load_phase_inner`): the provisions and their bindings, the derived
/// provisions, the members that supply nothing, the bodies and the host mappings. So a dictionary built while typing holds what a dispatch at run time would
/// have chosen. (This comment said, 2026-10-25, that the provider's supply "depends on bodies
/// and host mappings a load is still setting while its typer asks this"; the load order no
/// longer does.)
pub(crate) fn resolve_op_target(
    kb: &KnowledgeBase,
    impl_sym: Symbol,
    spec_op: Symbol,
) -> Result<Symbol, ProviderSupplyRefusal> {
    resolve_op_target_at(kb, impl_sym, spec_op, None)
}

/// [`resolve_op_target`] for a reader that knows which application the dictionary is FOR —
/// the typer, which holds the instance it resolved ([`tree_application`]); a dictionary does
/// not say. Where the provider supplies a defaulted operation differently at the
/// applications it provides the spec at ([`ProviderSupply::PerApplication`]), `application`
/// names the one whose suppliers answer; with none, or one the provider does not provide the
/// spec at, that is the refusal. Where the named application supplies nothing the answer is
/// the default — which eval, dispatching it through the provider's dictionary again, cannot
/// reach: the caller enters it without that dictionary (`defaulted_call_target`).
pub(crate) fn resolve_op_target_at(
    kb: &KnowledgeBase,
    impl_sym: Symbol,
    spec_op: Symbol,
    application: Option<&SpecApplication>,
) -> Result<Symbol, ProviderSupplyRefusal> {
    SUPPLIER_WALKS.with(|c| c.set(c.get() + 1));
    if answered_by_its_dictionary(kb, spec_op) {
        return Ok(spec_op);
    }
    // Proposal 073 §2 — a carrier with no provision of the spec of its own, whose instance of
    // it is the one a sort with abstract values gives its carriers (`Box provides Mid`, `Mid
    // provides Top[C = Self, get = fetch]`): that provision decides the member, and the
    // carrier's operations of the same name are not the spec's (`Box.get` is no `Top.get`).
    if !provides_spec_itself(kb, impl_sym, spec_op) {
        if let Some(member) = member_through_abstract_provision(kb, impl_sym, spec_op) {
            return Ok(member);
        }
    }
    let fn_qn = kb.qualified_name_of(spec_op);
    let Some((_, op_short)) = fn_qn.rsplit_once('.') else {
        return Ok(spec_op);
    };
    let Some(op_short_sym) = kb.lookup_symbol(op_short) else {
        return Ok(spec_op);
    };
    // The body read first: it is one map probe, and it is false for every body-less
    // operation, which is most of what a dictionary dispatches. `defaulted_spec_op_parent`
    // reads the same body through a whole `OpInfoRecord`.
    let defaulted = kb
        .op_body_node(spec_op)
        .and_then(|_| defaulted_spec_op_parent(kb, spec_op));
    let (spec_sort, supply) = match defaulted {
        Some(spec_sort) => (
            spec_sort,
            provider_override_suppliers(kb, spec_sort, impl_sym, spec_op, op_short_sym),
        ),
        // WI-20261025-7K84M — A BODY-LESS OPERATION IS RESOLVED BY THE SAME SUPPLIERS: the
        // provider's own member, its provisions' bindings, a witness's member — two of them
        // a tie — where this used to take the first of `own.or_else(binding)`, so a carrier's
        // member beside its provision's `describe = other` ran through a dictionary where
        // every other route refused the pair. With no default to fall back on, a member the
        // interpreter cannot run is still a supplier ([`carrier_override_suppliers`] has
        // why), and a provider writing none answers what it inherits, as before.
        None => match lookup_spec_op_dispatch(kb, spec_op) {
            Some(spec_sort) => (
                spec_sort,
                spec_op_suppliers_of_provider(kb, spec_sort, impl_sym, spec_op, op_short_sym, &|_| true),
            ),
            // No spec declares it — a member already chosen, handed in with the dictionary of
            // a provider (eval's WI-415 route): the provider's own member of that name, else
            // the operation itself. Never another operation the provider has by name.
            None => return Ok(carrier_own_op(kb, impl_sym, spec_op, op_short_sym).unwrap_or(spec_op)),
        },
    };
    let (carrier, suppliers) = match supply {
        ProviderSupply::Uniform { carrier, suppliers } => (carrier, suppliers),
        ProviderSupply::PerApplication(mut applications) => {
            match application.and_then(|asked| {
                applications
                    .iter()
                    .position(|a| a.application.binds_any() && a.application.same(kb, asked))
            }) {
                Some(at) => {
                    let app = applications.swap_remove(at);
                    (app.about, app.suppliers)
                }
                None => {
                    return Err(ProviderSupplyRefusal::PerApplication {
                        provider: impl_sym,
                        applications,
                    })
                }
            }
        }
    };
    match suppliers.as_slice() {
        // What the provision the provider's row is derived through supplies comes before the
        // default. A provider inherits nothing by name (WI-20261216-70TBJ): where nothing is
        // written the spec's default answers — a default body, or the builtin or host function
        // the spec operation has itself — and never another spec's operation of the same short
        // name. Where the spec has no default either, the entry is the spec operation: a
        // provision that owes it is refused at load (`check_provider_operations`), and a
        // provider that reaches the spec only through another spec's provision has its entry
        // read again in that instance ([`dispatch_entry`]).
        [] => match member_of_the_derivation(kb, impl_sym, spec_sort, spec_op, op_short_sym, application) {
            Err(routes) => Err(ProviderSupplyRefusal::Routes {
                provider: impl_sym,
                application: application.cloned(),
                routes,
            }),
            Ok(member) => Ok(member
                .filter(|&member| defaulted.is_none() || op_is_interpretable(kb, member))
                .unwrap_or(spec_op)),
        },
        [only] => Ok(only.target),
        _ => Err(ProviderSupplyRefusal::Tie {
            carrier,
            candidates: suppliers,
        }),
    }
}

thread_local! {
    static SUPPLIER_WALKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// WI-20261216-P0R3N — how many times the supplier walk ([`resolve_op_target_at`]) has run ON
/// THIS THREAD, ever. An instrument for what a result cannot show, that a dispatch through a
/// dictionary chose nothing: a test reads it before and after a run of dispatches and asserts
/// on the difference; a libtest thread runs one test.
pub fn supplier_walks_by_this_thread() -> u64 {
    SUPPLIER_WALKS.with(|c| c.get())
}

/// Kernel-language §5.1 — what a provision DERIVED THROUGH A SPEC'S PROVISION supplies for
/// `spec_op`: the member of that name the spec writes. `Mid provides Sp2[T = T]`, beside
/// `Mid.name(x: T) = …`, gives `V`, which provides `Mid[T = Int64]`, the derived row `V provides
/// Sp2[T = Int64]` (`derive_forwarded_provisions`), and `name` there is `Mid.name`, as it is at
/// `Mid`'s own row. Asked only where the provider supplies nothing itself: its own member, a
/// binding or a witness's member answers first, so `V` writing its own `name` runs that.
///
/// Before, the row was read as one `V` wrote with nothing in it. Where `Sp2.name` had a default
/// body, `Sp2.name(3)` ran it and answered 1, where without `V` it answered `Mid.name`'s 60; where
/// it had none, the walk landed on `Mid.name` only through `V`'s short-name table, and a dispatch
/// through `V`'s dictionary had no frame for it ([`derived_members_of_row`] lays one out).
///
/// A spec that writes no such member but whose own row of the spec is derived in turn passes on
/// what that row supplies: under `Top provides Mid2[T = T]` and `Mid2 provides Sp2[T = T]` with
/// `Mid2.name`, the derivation gives `Top` the row `Top provides Sp2[T = T]` and `V`, providing
/// `Top[T = Int64]`, a row derived through it, and `name` there is `Mid2.name` — or `Top`'s own,
/// where `Top` writes one. A derived row is made from rows of an earlier round, so the walk back
/// ends.
///
/// A ROW REACHED THROUGH TWO SPECS reads both (`KnowledgeBase::derived_provision_routes_of`):
/// `V provides Mid1[T = Int64]` beside `V provides Mid2[T = Int64]`, each forwarding to `Sp2`,
/// give `V` one row of `Sp2[T = Int64]`. Where the two write `name` differently, that is `Err`
/// with each route, the spec it goes through and the member it writes: kernel-language §8.7,
/// "Two routes to `A[X]` agree unless a call site deliberately says otherwise", and nothing at
/// a call names one route of one provider. Before, the derivation kept the route it met first,
/// and the order the two `provides` are written in chose: `Sp2.name(3)` answered 60 written one
/// way and 510 the other (MEASURED 2026-12-18). Where they write one member (`Left` and `Right`
/// both forwarding to `Base`, which writes `name`), that member answers. A route that writes
/// nothing for `spec_op` says nothing, and does not contradict one that writes it: the spec's
/// default is what a provision answers where no member is written, and one is.
///
/// `Ok(None)` where the provider's row of the spec is not derived, where it is the provision a
/// sort with abstract values makes for its carriers ([`read_at_the_carrier`]: proposal 073 §2's
/// route answers that one), where no spec on the way writes a member that supplies `spec_op`
/// ([`carrier_own_op`]), and where the provider's rows give two at two applications and
/// `application` names neither. Several rows are read at `application` where one is named.
pub(crate) fn member_of_the_derivation(
    kb: &KnowledgeBase,
    provider: Symbol,
    spec_sort: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
    application: Option<&SpecApplication>,
) -> Result<Option<Symbol>, DerivedRoutes> {
    let spec = kb.canonical_sort_sym(spec_sort);
    let rows: SmallVec<[ProvidesRow; 2]> = provides_rows_of_provider(kb, provider)
        .filter(|row| kb.canonical_sort_sym(row.spec_base) == spec)
        .collect();
    let at_application = |row: &ProvidesRow| match application {
        Some(asked) if rows.len() > 1 => SpecApplication::of_view(kb, spec, &row.spec_view).same(kb, asked),
        _ => true,
    };
    let mut found: Option<Symbol> = None;
    for row in rows.iter().filter(|row| at_application(row)) {
        let routes = kb.derived_provision_routes_of(row.rid);
        if routes.is_empty() || read_at_the_carrier(kb, row) {
            return Ok(None);
        }
        // What each route writes: its spec's own member, or what that spec's own derived row
        // supplies in turn. Each member once.
        let mut written: DerivedRoutes = SmallVec::new();
        for &origin in routes {
            let member = match carrier_own_op(kb, origin, spec_op, op_short_sym) {
                Some(member) => Some(member),
                None => member_of_the_derivation(kb, origin, spec_sort, spec_op, op_short_sym, None)?,
            };
            if let Some(member) = member {
                if !written.iter().any(|&(_, m)| kb.canonical_sym(m) == kb.canonical_sym(member)) {
                    written.push((origin, member));
                }
            }
        }
        let member = match written.as_slice() {
            [] => return Ok(None),
            [(_, member)] => *member,
            _ => return Err(written),
        };
        match found {
            Some(other) if kb.canonical_sym(other) != kb.canonical_sym(member) => return Ok(None),
            _ => found = Some(member),
        }
    }
    Ok(found)
}

/// The routes of a provision derived through two specs that write an operation differently:
/// each the spec the route goes through and the member it writes ([`member_of_the_derivation`]).
pub(crate) type DerivedRoutes = SmallVec<[(Symbol, Symbol); 2]>;

/// Does `provider` provide `spec_op`'s spec by a provision of its own, or is it that spec?
fn provides_spec_itself(kb: &KnowledgeBase, provider: Symbol, spec_op: Symbol) -> bool {
    let Some(spec) = impl_parent_sort_of_op(kb, spec_op) else {
        return true;
    };
    // A row derived from a provision a sort with abstract values makes for its carriers
    // (`Rewrap provides Stream`, derived from `Rewrap provides FiniteStream`) is that sort's
    // provision read at the carrier, not one of the carrier's own ([`read_at_the_carrier`]).
    same_sort_canonical(kb, provider, spec)
        || provides_rows_of_provider(kb, provider).any(|row| {
            same_sort_canonical(kb, row.spec_base, spec) && !read_at_the_carrier(kb, &row)
        })
}

/// Proposal 073 §2 — the member a sort with abstract values gives `spec_op` for its carriers,
/// where `provider` is such a sort's carrier and that sort provides `spec_op`'s spec for them
/// (`Stream provides Iterable[C = Self]`): `Iterable.find` through `List`'s instance is
/// `Stream.find`, the dictionary being `List`'s `Stream` (`carrier_own_instance_goal`).
/// `None` where no such sort gives one.
fn member_through_abstract_provision(
    kb: &KnowledgeBase,
    provider: Symbol,
    spec_op: Symbol,
) -> Option<Symbol> {
    let spec = impl_parent_sort_of_op(kb, spec_op)?;
    for row in provides_rows_of_provider(kb, provider) {
        let abstract_sort = row.spec_base;
        if same_sort_canonical(kb, abstract_sort, spec)
            || same_sort_canonical(kb, abstract_sort, provider)
            || !is_abstract_carrier_sort(kb, abstract_sort)
            || !sort_provides(kb, abstract_sort, spec)
        {
            continue;
        }
        if let Ok(member) = resolve_op_target_at(kb, abstract_sort, spec_op, None) {
            if member != spec_op {
                // …as the carrier gives it: its own member for the abstract sort's operation
                // (`Deep` writing `steps` over `Mid`'s default), or the default.
                return Some(resolve_op_target_at(kb, provider, member, None).unwrap_or(member));
            }
        }
    }
    None
}

/// WI-20261025-7K84M — an operation a provider in the instance `tree` gives no single
/// implementation, where the dictionary built from it is built: its operations
/// ([`dictionary_operations`], WI-20261216-P0R3N), asked at each node — the instance's own
/// provider, and each one an instance its conditions resolved to — at the application the node
/// is for. A call that builds such a dictionary is refused there, at load (§8.7): the provider
/// is chosen, a default names a provider and so cannot choose between two texts of one
/// (WI-861), and the call by name refuses the same pair. It is refused whichever operation the
/// call dispatches: the dictionary holds every operation of its spec
/// (`operation-call-model.md` §5.3).
///
/// Asked of every operation the dictionary holds ([`dictionary_operations`]): a tie between two
/// suppliers, or a provision derived through two specs that write an operation differently
/// ([`ProviderSupplyRefusal::Routes`]), is refused where the dictionary is built. Before P0R3N
/// this asked only the operations a provision of the provider BINDS, and a provider supplying
/// an operation apart at its applications, where a node names none, was the dispatch's to
/// refuse when the call ran.
pub(crate) fn instance_supplier_tie(
    kb: &mut KnowledgeBase,
    tree: &ResolvedRequiresNode,
) -> Option<(Symbol, UnsuppliedDispatch)> {
    supplier_tie_beneath(kb, tree, &mut HashSet::new())
}

/// [`instance_supplier_tie`], each part of the tree asked once (`asked`,
/// [`ResolvedRequiresNode::part_key`]).
fn supplier_tie_beneath(
    kb: &mut KnowledgeBase,
    tree: &ResolvedRequiresNode,
    asked: &mut HashSet<(Symbol, *const ResolvedRequiresNode)>,
) -> Option<(Symbol, UnsuppliedDispatch)> {
    if tree.part_key().is_some_and(|key| !asked.insert(key)) {
        return None;
    }
    let (provider, subs) = match tree {
        ResolvedRequiresNode::Leaf { impl_sort, .. } => (*impl_sort, &[][..]),
        ResolvedRequiresNode::Conditional {
            impl_sort,
            sub_resolutions,
            ..
        } => (*impl_sort, &sub_resolutions[..]),
        ResolvedRequiresNode::FromScope { .. } => return None,
    };
    let at = dictionary_application_view(kb, tree);
    if let Err((op, refusal)) = dictionary_operations(kb, provider, tree.spec_sort(), at) {
        // Said at the tree's application, which names the provision the refusal is about
        // (`V provides Sp2[T = Int64] through …`), as the walk says it at a call by name; `at`
        // is written only where the provider provides the spec at several.
        let application = tree_application(kb, tree);
        return Some(match resolve_op_target_at(kb, provider, op, application.as_ref()) {
            Err(at_application) => (op, at_application.rendered(kb, op)),
            Ok(_) => (op, refusal),
        });
    }
    subs.iter().find_map(|sub| supplier_tie_beneath(kb, sub, asked))
}

/// WI-20261025-ZAWX9 — the application an instance `tree` is FOR: its head's binding of every
/// type-var of the spec ([`SpecApplication::of_bindings`]), which is what
/// [`resolve_op_target_at`] is told. `None` for one read from scope.
///
/// WI-20261122-CXR5B: it was the head's binding at the spec's single carrier parameter, which
/// the suppliers were grouped by too, so one provider's two provisions at `C = Foo` that differ
/// in `Elem` were one application, and a call that fixed `Elem` had no way to say which
/// (decision 1 of `docs/design/spec-carrier-set.md`, its d5).
pub(crate) fn tree_application(kb: &KnowledgeBase, tree: &ResolvedRequiresNode) -> Option<SpecApplication> {
    let (ResolvedRequiresNode::Leaf { bindings, .. } | ResolvedRequiresNode::Conditional { bindings, .. }) =
        tree
    else {
        return None;
    };
    Some(SpecApplication::of_bindings(kb, tree.spec_sort(), bindings))
}

/// WI-20261122-CXR5B — the application the dictionary built from `tree` carries under its `at`
/// key (`eval::dictionary::Dictionary::build_at`): the spec view `SortView(Spec, K = V, …)` of
/// its head's binding of every type-var of the spec, where the provider provides the spec at
/// more than one application. A dictionary names its provider, and such a provider's operations
/// may be supplied apart at its applications ([`ProviderSupply::PerApplication`]); without the
/// application, a dispatch through the dictionary of `W provides Tag[T = Foo, tag = tagFoo]` and
/// `Tag[T = Bar, tag = tagBar]` could not say which `tag` to run, and refused at run. `None` for
/// a provider that provides the spec at one application — its dictionary says which it is for —
/// for a tree read from scope, and for a binding that is no ground term.
///
/// Only the producers over a resolved tree set it (the term emission, the value and eval
/// walks, a clause's dictionary). A dictionary built from a head alone — a data sort's domain
/// route, a derived `fill` clause, `TypeValue` evidence, a host's unchecked build — carries
/// none: none of those heads is a provider of one spec at two applications.
///
/// THE PROVISIONS, NOT THE SUPPLY: whether a provider provides the spec at several applications
/// is a question its provisions answer, asked of the declarations alone.
pub(crate) fn dictionary_application_view(kb: &mut KnowledgeBase, tree: &ResolvedRequiresNode) -> Option<TermId> {
    let (ResolvedRequiresNode::Leaf {
        impl_sort,
        spec_sort,
        bindings,
    }
    | ResolvedRequiresNode::Conditional {
        impl_sort,
        spec_sort,
        bindings,
        ..
    }) = tree
    else {
        return None;
    };
    // 077 S3b.6b++ — a value's one-value provider is for the value: its `at`
    // (`relation::one_value_provider_term`).
    if kb.is_one_value_provider(*impl_sort) {
        let [(_, value)] = bindings.as_slice() else {
            return None;
        };
        return crate::kb::node_occurrence::value_to_term(kb, value).ok();
    }
    if !provides_spec_at_several_applications(kb, *impl_sort, *spec_sort) {
        return None;
    }
    let view = kb.try_resolve_symbol("anthill.reflect.SortView")?;
    let canon = kb.canonical_sort_sym(*spec_sort);
    let mut named: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
    for tv in sort_carrier(kb, canon).type_vars.clone() {
        let short = short_name_of(kb.local_name_of(tv)).to_owned();
        let Some((_, value)) = bindings
            .iter()
            .find(|(p, _)| *p == tv || short_name_of(kb.local_name_of(*p)) == short)
        else {
            continue;
        };
        // A dictionary is ground after the typing pass (`requirement-channel.md` §9), and so is
        // what it carries: a binding naming a clause variable or a caller's type parameter would
        // ride the `at` child unopened. Such a dictionary carries none, and a dispatch needing
        // the application refuses as it did.
        //
        // The binding on whichever carrier it rides: read off a term alone, one written through
        // an alias (an occurrence, `TypeNode::Aliased`) left the dictionary with no `at`, and a
        // provider at two applications was refused at run (WI-20261128-X3HW2).
        let id = crate::kb::node_occurrence::value_to_term(kb, value)
            .expect("a dictionary's binding at a type-var is a type, which has a term");
        if !type_value_is_ground(kb, id) {
            return None;
        }
        named.push((kb.intern(&short), id));
    }
    kb.canonicalize_record_named_args(view, &mut named);
    let name = kb.make_name_term_from_sym(canon);
    Some(kb.alloc(Term::Fn {
        functor: view,
        pos_args: SmallVec::from_elem(name, 1),
        named_args: named,
    }))
}

/// Does `provider` provide `spec` at more than one application ([`SpecApplication::same`])?
fn provides_spec_at_several_applications(kb: &KnowledgeBase, provider: Symbol, spec: Symbol) -> bool {
    let spec_canon = kb.canonical_sort_sym(spec);
    let mut first: Option<SpecApplication> = None;
    for row in provides_rows_of_provider(kb, provider) {
        if kb.canonical_sort_sym(row.spec_base) != spec_canon {
            continue;
        }
        let application = SpecApplication::of_view(kb, spec, &row.spec_view);
        match &first {
            None => first = Some(application),
            Some(seen) if !seen.same(kb, &application) => return true,
            Some(_) => {}
        }
    }
    false
}

/// WI-20261122-CXR5B — the application of `spec_op`'s spec a dictionary's `at` view names
/// ([`dictionary_application_view`]), as [`resolve_op_target_at`] is told one. `None` where the
/// view is of another spec: its type-vars are not the operation's spec's.
pub(crate) fn application_of_view_for_op(kb: &KnowledgeBase, view: TermId, spec_op: Symbol) -> Option<SpecApplication> {
    let spec = impl_parent_sort_of_op(kb, spec_op)?;
    let named = match TermIdView(view).pos_arg(kb, 0)?.head(kb) {
        ViewHead::Ident(s) => s,
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            ..
        } => s,
        _ => return None,
    };
    (kb.canonical_sort_sym(named) == kb.canonical_sort_sym(spec))
        .then(|| SpecApplication::of_view(kb, spec, &Value::term(view)))
}

/// WI-20261025-MS797 — what eval's dispatch of `spec_op` through the dictionary built from `tree`
/// runs: the entry its `ops` holds (WI-20261216-P0R3N, [`dictionary_operations`]), at the
/// provider the tree names, for the application that dictionary carries
/// ([`dictionary_application_view`]). The typer asks it of a call it hands the dictionary to,
/// and reads what the dictionary will hold. `None` for a tree that names no provider, and for
/// an operation that is no operation of the tree's spec; `Err` where the provider gives one of
/// its spec's operations no single implementation, which refuses the dictionary.
pub(crate) fn resolve_op_through_tree(
    kb: &mut KnowledgeBase,
    tree: &ResolvedRequiresNode,
    spec_op: Symbol,
) -> Option<Result<Symbol, (Symbol, UnsuppliedDispatch)>> {
    let provider = tree.impl_sort()?;
    let at = dictionary_application_view(kb, tree);
    match dictionary_operations(kb, provider, tree.spec_sort(), at) {
        Ok(ops) => ops
            .implementation_of(spec_op)
            .or_else(|| ops.implementation_of(kb.canonical_sym(spec_op)))
            .map(Ok),
        Err(refusal) => Some(Err(refusal)),
    }
}

/// WI-20261216-P0R3N — the implementation a dispatch of `spec_op` through `dict` runs: the entry
/// `dict`'s `ops` holds for it, chosen where `dict` was built ([`dictionary_operations`]). Every
/// dispatch reader asks this — eval's dispatch, the reflect `resolveOp`, the SLD crossing, the
/// resolver's bridge and its `neq` — and nothing is resolved here (`operation-call-model.md`
/// §3). `Err` where `spec_op` is no operation of `dict`'s spec: the typer built `dict` for a
/// spec the call does not dispatch, an evaluator invariant broken and never a program's error.
pub(crate) fn dictionary_implementation(
    kb: &KnowledgeBase,
    dict: &crate::eval::value::Dictionary,
    spec_op: Symbol,
) -> Result<Symbol, String> {
    dict.implementation_of(spec_op)
        .or_else(|| {
            let canon = kb.canonical_sym(spec_op);
            (canon != spec_op).then(|| dict.implementation_of(canon)).flatten()
        })
        .ok_or_else(|| {
            format!(
                "a dispatch of `{}` through a dictionary of `{}` that holds no such operation \
                 (its operations: {})",
                kb.qualified_name_of(spec_op),
                kb.qualified_name_of(dict.impl_sort()),
                dict.ops()
                    .pairs()
                    .map(|(op, _)| kb.qualified_name_of(op).to_string())
                    .collect::<Vec<_>>()
                    .join(", "),
            )
        })
}

/// WI-20261216-P0R3N — what a dispatch of `spec_op` through `dict` runs, and the dictionary its
/// frame is laid out from (kernel-language §5.1; `operation-call-model.md` §1.2 step 3). The entry
/// `dict` holds ([`dictionary_implementation`]), read again in an instance `dict` carries where
/// the entry is an operation the dictionary enters through one:
///
/// * an operation of its provider, a spec whose provision holds only where it does (`Cmp.above`
///   through `Rel`'s dictionary at `Pt`, from `Cmp provides Rel[T = T, rel = Cmp.above]`): the
///   provider's instance at the type (`DictLayout::provider_instance_slot`) holds its
///   implementation there — `Pt`'s own `above` where `Pt` writes one, the default where not,
///   which runs on that instance;
/// * an operation of the dictionary's own spec that such a provider passes over, the spec's
///   default (`PartialOrd.gt` through `WeakOrd provides PartialOrd`): read in the same instance,
///   which holds the operations of the specs its spec provides where it holds
///   ([`instance_specs`]) — `Pw`'s own `gt` where `Pw` writes one; where it is the default
///   still, the default is entered through `dict`, whose spec it is;
/// * an operation of a third spec a provision binds (`Leaf provides Rel[T = Leaf, rel =
///   Cmp.above]`): that spec's instance at the provision's types (`BoundMemberFrame::Instance`).
///
/// Read entry by entry, chosen nowhere: each instance's entries were chosen where it was built,
/// at the type the dictionary that carries it is for — before the caller of a dictionary over
/// a caller's slot knows that type. `Err` where an entry is missing
/// ([`dictionary_implementation`]).
pub(crate) fn dispatch_entry(
    kb: &mut KnowledgeBase,
    spec_op: Symbol,
    dict: &crate::eval::value::Dictionary,
) -> Result<DispatchEntry, String> {
    let mut spec = dispatch_spec_of_op(kb, spec_op).or_provider(dict.impl_sort());
    let mut through = dict.clone();
    let mut target = dictionary_implementation(kb, &through, spec_op)?;
    loop {
        let provider = through.impl_sort();
        let Some(owner) = impl_parent_of_op(kb, target) else {
            break;
        };
        let layout = dict_layout(kb, spec, provider, None);
        let own_of_provider = same_sort_canonical(kb, owner, provider) && op_owner_provision(kb, target).is_none();
        let default_of_spec = same_sort_canonical(kb, owner, spec) && !same_sort_canonical(kb, owner, provider);
        let instance = if own_of_provider || default_of_spec {
            layout.provider_instance_slot(kb).map(|i| (i, provider))
        } else if layout.slots_for(kb, owner).is_none() {
            match layout.bound_member_slots(kb, target) {
                Some(BoundMemberFrame::Instance(i)) => Some((i, owner)),
                _ => None,
            }
        } else {
            None
        };
        let Some((slot, instance_spec)) = instance else {
            break;
        };
        let held = through.sub(slot).ok_or_else(|| {
            format!(
                "the dictionary ({}) has no slot {slot} for the instance `{}` is read in",
                layout.describe(kb),
                kb.qualified_name_of(target),
            )
        })?;
        let next = dictionary_implementation(kb, &held, target)?;
        if next == target && default_of_spec {
            break;
        }
        target = next;
        through = held;
        spec = instance_spec;
    }
    Ok(DispatchEntry { target, through, spec })
}

/// What [`dispatch_entry`] answers: the operation that runs, and the dictionary — with its spec,
/// for the layout — its frame is read from.
pub(crate) struct DispatchEntry {
    /// The operation that runs.
    pub(crate) target: Symbol,
    /// The dictionary its frame is laid out from: the one dispatched through, or the instance the
    /// entry was read in.
    pub(crate) through: crate::eval::value::Dictionary,
    /// The spec `through` is a dictionary of.
    pub(crate) spec: Symbol,
}

/// WI-20261216-P0R3N — what a dictionary of `spec` over `provider`, for the application `at`
/// names, runs for each operation of `spec` (`docs/design/operation-call-model.md` §2.1, §5.2):
/// [`resolve_op_target_at`] asked once per operation, where the dictionary is BUILT, its
/// answers the dictionary's `ops`. Every builder asks this — the typer's and eval's, the term
/// emission, a clause's fetch — and every dispatch reads the answer off the dictionary, so the
/// walk runs here and nowhere at run time (§3). `Err` names the first operation the provider
/// gives no single implementation (a supplier tie, or one supplied apart at applications `at`
/// does not choose between): the dictionary is refused where it is built, whichever operation
/// its call dispatches (§5.3).
///
/// AN INSTANCE OF A SORT WITH ABSTRACT VALUES (proposal 073 §2) holds the operations of every
/// spec that sort provides for its carriers too ([`instance_specs`]): `List`'s `Stream` is the
/// instance a `Stream` value pairs with and the dictionary of `Iterable` at `List` alike, and a
/// call of `Stream.splitFirst` and one of `Iterable.find` both dispatch through it.
///
/// Memoized per key ([`KnowledgeBase::dictionary_ops_cache`]): a dictionary is built for every
/// call the typer types through one.
pub(crate) fn dictionary_operations(
    kb: &mut KnowledgeBase,
    provider: Symbol,
    spec: Symbol,
    at: Option<TermId>,
) -> Result<crate::eval::dictionary::DictionaryOps, (Symbol, UnsuppliedDispatch)> {
    let key = (kb.canonical_sort_sym(provider), kb.canonical_sort_sym(spec), at);
    if let Some(known) = kb.dictionary_ops_cache.borrow().get(&key) {
        return known.clone();
    }
    let mut pairs: Vec<(Symbol, Symbol)> = Vec::new();
    let mut answer = Ok(());
    let own = key.1;
    let ops = instance_specs(kb, key.0, key.1)
        .into_iter()
        .flat_map(|s| crate::kb::op_requirements::operations_of_sort(kb, s).into_iter().map(move |op| (s, op)));
    for (of, op) in ops {
        let op = kb.canonical_sym(op);
        if pairs.iter().any(|&(seen, _)| seen == op) {
            continue;
        }
        let application = at.and_then(|view| application_of_view_for_op(kb, view, op));
        match resolve_op_target_at(kb, provider, op, application.as_ref()) {
            Ok(implementation) => pairs.push((op, implementation)),
            // The dictionary's own spec: refused, whichever operation its call dispatches.
            Err(refusal) if of == own => {
                answer = Err((op, refusal.rendered(kb, op)));
                break;
            }
            // An operation of a spec the dictionary's provides, which the provider gives no single
            // implementation — supplied apart at its applications of that spec, which `at`, an
            // application of the dictionary's own spec, does not choose between: no entry. A
            // dispatch of it through this dictionary is refused, naming it
            // ([`dictionary_implementation`]); the dictionary stays the instance of its own spec.
            Err(_) => {}
        }
    }
    let built = answer.map(|()| crate::eval::dictionary::DictionaryOps::from_pairs(kb, &pairs));
    kb.dictionary_ops_cache.borrow_mut().insert(key, built.clone());
    built
}

/// The operations every dictionary built so far holds, by (provider, spec, application) —
/// [`dictionary_operations`]' memo, read for [`assert_dictionary_operations_unchanged`].
#[cfg(debug_assertions)]
pub(crate) type ChosenOperations = Vec<(
    (Symbol, Symbol, Option<TermId>),
    Result<crate::eval::dictionary::DictionaryOps, (Symbol, UnsuppliedDispatch)>,
)>;

/// See [`ChosenOperations`].
#[cfg(debug_assertions)]
pub(crate) fn dictionary_operations_chosen(kb: &KnowledgeBase) -> ChosenOperations {
    kb.dictionary_ops_cache
        .borrow()
        .iter()
        .map(|(key, ops)| (*key, ops.clone()))
        .collect()
}

/// WI-20261216-P0R3N — a pass that runs after dictionaries were built changed none of the
/// implementations they hold: each key of `before` is chosen again, from what the knowledge base
/// declares now, and must answer what it answered. Panics naming the first that differs, and
/// `after` (the pass).
#[cfg(debug_assertions)]
pub(crate) fn assert_dictionary_operations_unchanged(
    kb: &mut KnowledgeBase,
    before: ChosenOperations,
    after: &str,
) {
    kb.dictionary_ops_cache.borrow_mut().clear();
    for ((provider, spec, at), was) in before {
        let now = dictionary_operations(kb, provider, spec, at);
        assert!(
            now == was,
            "{after} changed what a dictionary of `{}` over `{}` holds, after dictionaries of it were \
             built: {was:?} became {now:?}",
            kb.qualified_name_of(spec),
            kb.qualified_name_of(provider),
        );
    }
}

/// The specs a dictionary of `spec` over `provider` is the instance of — `spec` itself, and every
/// spec it provides at the same types (decided with the user 2026-12-18, "spec + provided"), in
/// the dictionary's own spec first, then as reached:
///
/// * where the dictionary is an instance of a sort with abstract values (proposal 073 §2) —
///   `spec` is such a sort, or `provider` reaches `spec` through one's provision for its
///   carriers ([`spec_reached_through_abstract_provision`]: `Iterable` at `List`, through
///   `Stream`) — that sort and every spec it provides (`Stream` provides `Iterable`). A value of
///   the abstract sort is paired with that one dictionary, and a call of an operation of any of
///   them on it dispatches through it;
/// * every spec one of them provides where it holds ([`specs_provided_where_it_holds`]:
///   `WeakOrd provides PartialOrd`), whose dictionary carries this one as its provider's instance
///   and reads the implementation of its operations here, where the type is known:
///   `Pw`'s `WeakOrd` holds `PartialOrd.gt` as `Pw`'s own `gt`, where `Pw` writes one.
///
/// Transitively. A provider that provides two specs independently (`WT` of `Tag` and `Other`) is
/// none of these: a dictionary of `Tag` holds `Tag`'s operations.
pub(crate) fn instance_specs(kb: &KnowledgeBase, provider: Symbol, spec: Symbol) -> Vec<Symbol> {
    let mut specs: Vec<Symbol> = vec![kb.canonical_sort_sym(spec)];
    let mut next = 0;
    if let Some(abstract_sort) = spec_reached_through_abstract_provision(kb, spec, provider) {
        specs.push(kb.canonical_sort_sym(abstract_sort));
    }
    while next < specs.len() {
        let sort = specs[next];
        next += 1;
        let mut provided = specs_provided_where_it_holds(kb, sort);
        if is_abstract_carrier_sort(kb, sort) {
            provided.extend(provides_rows_of_provider(kb, sort).map(|row| kb.canonical_sort_sym(row.spec_base)));
        }
        for s in provided {
            if !specs.contains(&s) {
                specs.push(s);
            }
        }
    }
    specs
}

/// Does `spec_op` answer from the dictionary of the instance its call is handed
/// (`TypeValue.type_value`)? Then its builtin answers at every provider, and no carrier
/// member of the same name does — so none overrides it or owes it a contract. The rule
/// dispatch reads ([`resolve_op_target`], the typer's `resolve_at_goal`), the override and
/// member checks read (`check_override_refinement`, `check_provider_operations`), and
/// [`host_implements`] reads.
pub(super) fn answered_by_its_dictionary(kb: &KnowledgeBase, spec_op: Symbol) -> bool {
    kb.builtin_of(spec_op)
        .is_some_and(|tag| tag.answers_from_its_dictionary())
}

/// WI-616 — the carrier sort's OWN member for a spec op's short name,
/// REGARDLESS of how it is backed (a runnable body, or SLD rules only — the
/// `Set.eq`/`Map.eq` membership instances are bodyless rule-backed ops). The
/// body-agnostic core [`carrier_override_op`] layers its runnable-body gate on.
/// Read from the carrier's scope ([`member_declared_under`]): an operation of another spec
/// the carrier provides is never its own member, whatever its short name
/// (operation-call-model.md §5.4).
pub(crate) fn carrier_own_op(
    kb: &KnowledgeBase,
    carrier: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
) -> Option<Symbol> {
    member_declared_under(kb, carrier, spec_op, op_short_sym)
        // WI-20261020-NNQ1S / WI-20260930-FB53M — and a member that SUPPLIES `spec_op`: where
        // the operation has an implementation of its own, a member that does not fit it at
        // this carrier is another operation of the same name, and the implementation runs.
        // Decided once per load ([`record_members_that_supply_nothing`]); every reader of a
        // carrier's own member is behind this function, so none of them takes it.
        .filter(|_| !kb.own_member_supplies_nothing(carrier, spec_op))
}

/// The member `sort` itself declares under `spec_op`'s short name, whatever it supplies, read
/// from `sort`'s scope ([`KnowledgeBase::operation_declared_in`]); not the spec operation, where
/// `sort` is the spec. No verdict is read. [`carrier_own_op`] reads the one for
/// `sort`'s own values, [`witness_own_op`] the one for a carrier `sort` witnesses; a reader that
/// asks which member a NAME reaches, whatever it supplies, reads this.
pub(crate) fn member_declared_under(
    kb: &KnowledgeBase,
    sort: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
) -> Option<Symbol> {
    kb.operation_declared_in(sort, kb.local_name_of(op_short_sym))
        .filter(|&o| kb.canonical_sym(o) != kb.canonical_sym(spec_op))
}

/// WI-20261126-Q1WE9 — a WITNESS's own member for a spec op's short name, as it supplies the
/// witness provision `row`: the member the witness declares ([`member_declared_under`]), passed
/// over where it does not fit the operation AT THAT PROVISION
/// (`record_members_that_supply_nothing`). Per provision, not per carrier witnessed: two
/// provisions dispatch files at one carrier may be two applications (WI-20261126-QG6ZR).
///
/// NOT through [`carrier_own_op`] (WI-20261126-DHB0C): that verdict is the witness's about its
/// OWN values, and its witness provisions are not read there. `W.eq(a: Other, b: Other)` supplies
/// `W` nothing and `Other` its `eq`; read through it, a witness with no values of its own gave
/// `Other` no `eq`.
pub(crate) fn witness_own_op(
    kb: &KnowledgeBase,
    witness: Symbol,
    row: crate::kb::RuleId,
    spec_op: Symbol,
    op_short_sym: Symbol,
) -> Option<Symbol> {
    member_declared_under(kb, witness, spec_op, op_short_sym)
        .filter(|_| !kb.witness_member_supplies_nothing(witness, spec_op, row))
}

/// `provider`'s own member for a spec op's short name as it supplies ONE of its provisions:
/// [`witness_own_op`] where the provision `witness_row` witnesses a sort other than the
/// provider, and [`carrier_own_op`] where it is about the provider's own values (`None`). Every
/// reader that walks a provider's provisions and asks what its member puts at each goes through
/// here: the two verdicts answer different questions (WI-20261126-DHB0C).
pub(crate) fn provision_own_op(
    kb: &KnowledgeBase,
    provider: Symbol,
    witness_row: Option<crate::kb::RuleId>,
    spec_op: Symbol,
    op_short_sym: Symbol,
) -> Option<Symbol> {
    match witness_row {
        Some(row) => witness_own_op(kb, provider, row, spec_op, op_short_sym),
        None => carrier_own_op(kb, provider, spec_op, op_short_sym),
    }
}

/// WI-444 — the carrier sort's OWN member backing a (possibly defaulted) spec
/// op, when it genuinely OVERRIDES the spec rather than merely inheriting it —
/// [`carrier_own_op`] narrowed to a RUNNABLE impl (the eval-side gate: a
/// bodyless rule-backed member is not invocable by the interpreter).
/// Returns the override op symbol, or `None` (run the spec's default body).
///
/// WI-1010 — THE TWO WI-444 SITES NO LONGER READ THIS: they read
/// [`carrier_override_suppliers`], which is this predicate's rule applied to all three
/// supply routes instead of route 1 alone. The one remaining caller is WI-606's
/// [`concrete_self_receiver_override`], whose doc records why it stays route-1. Kept
/// as its own function because that caller narrows the result further, and because
/// `carrier_own_op` + this filter is the definition `carrier_override_suppliers`
/// preserves bit-for-bit for route 1.
///
/// WI-876 widened "runnable" from a BODY to executability — a body-less
/// member whose implementation is the HOST's is runnable too, and rejecting it here
/// meant the spec's default body ran INSTEAD of the carrier's own host code.
/// MEASURED once `Float` declared its own IEEE `gt`: `gt(nan, 1.0)` fell through to
/// `PartialOrd`'s `compare`-based default and died `OperationBodyMissing
/// {Ord.compare}` — `Float` provides no `Ord` — and a `String` comparison
/// inside a witness ordering fell through the same way into an
/// `AmbiguousSpecOpDispatch` between `String`'s own `compare` and the program's two
/// witnesses. Both are the carrier's own implementation not being seen.
///
/// The gate still excludes what it was built to exclude: a member that is merely
/// DECLARED, or backed only by rules, which the interpreter cannot invoke (and which
/// a same-short-name collision — `sub` ↔ `Numeric.sub` — would otherwise capture).
/// A `@[simp]` equation is such a rule: it rewrites a call that names the member and
/// gives a dispatch nothing to invoke. A member defined by one ALONE does not reach
/// this gate — the provision that would make it an override is refused at load
/// (WI-885, `check_provider_operations`) — so excluding it is never what makes the
/// spec's default run in its place.
/// The predicate is [`op_is_interpretable`], not the `op_is_executable` this paragraph
/// named before WI-886 split the two: a cpp `operation_map` entry is a real
/// implementation that THIS interpreter cannot call, so counting it would select a
/// member eval then fails to find.
pub(crate) fn carrier_override_op(
    kb: &KnowledgeBase,
    carrier: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
) -> Option<Symbol> {
    carrier_own_op(kb, carrier, spec_op, op_short_sym).filter(|&o| op_is_interpretable(kb, o))
}

/// WI-1010 — every RUNNABLE implementation of a DEFAULTED spec op that reaches
/// `carrier`, from ALL THREE supply routes.
///
/// [`carrier_override_op`] answers the same question for route 1 alone, and that
/// was the defect: a spec op with a default body consumed on a carrier whose impl
/// arrives through a WI-431 instance fact resolved to `None` here, so the DEFAULT
/// ran and the written binding meant nothing — a silent wrong answer, since the
/// loader had already validated the binding's signature
/// ([`check_instance_fact_op_signatures`]) and counted it as backing. WI-444's rule
/// is that defaults fill GAPS and do not SHADOW; a written binding is not a gap,
/// whichever syntax writes it.
///
/// This is [`spec_op_suppliers_for_carrier`] — the SAME owner the body-less path
/// reads (WI-842 / proposal 058 §4.9) — narrowed to what the interpreter can run.
/// Sharing it is the point: the alternative, `carrier_override_op(…).or_else(fact)`,
/// would have been a FOURTH enumeration of the three routes and a first-match chain
/// of exactly the shape WI-842 deleted, blind to the second candidate again.
///
/// THE INTERPRETABILITY FILTER IS THIS READER'S OWN, and MUST NOT be pushed down into
/// [`spec_op_suppliers_for_carrier`], for two independent reasons. It is HANDED to the
/// shared walk ([`spec_op_suppliers_for_carrier_where`]) rather than applied to its result
/// since WI-20261025-ZAWX9, because one leg of the classification decides by it: a
/// witness's own member is read before its provision's binding, and a member this reader
/// cannot use must not hide the binding ([`provision_supplier`]). The body-less reader
/// still hands the walk a test that holds of everything, so its count is what it was.
///
/// WHY IT IS NEEDED HERE: this question has a fallback and the body-less one does not.
/// WI-876 measured that running the spec's default beats selecting a member the
/// interpreter cannot call — the latter turns a working call into
/// `OperationBodyMissing`. So an unrunnable candidate is not a supplier at all for
/// this question, and is dropped BEFORE the count: a rules-only member beside a fact
/// binding leaves ONE supplier, not an ambiguity between a live impl and one nothing
/// can call. DRIVEN by `an_unrunnable_own_member_is_not_a_supplier`.
///
/// WHY IT MUST NOT MOVE DOWN — the load-bearing one, and the reason the shared owner
/// is left alone rather than "improved": [`op_is_interpretable`] is BACKEND-RELATIVE.
/// WI-886 made its mapping leg `is_interpreter_mapped_op` (rust only), so a
/// cpp-`operation_map`ped member answers `false` here. The other consumer of the
/// shared owner is eval's body-less `resolve_spec_op_target_by_value`, whose ≥2 arm is
/// a COHERENCE refusal — "did the author supply two implementations?" — and that
/// question must not change answer with the host backend, which is exactly what
/// filtering inside the owner would do. Note this is NOT what the test above pins:
/// moving the filter down keeps the whole suite green, because the tree has no
/// cpp-mapped rival to make the two counts diverge. The argument is the guard.
///
/// Route 1's answer is preserved bit-for-bit — `carrier_own_op` + `op_is_interpretable`
/// is [`carrier_override_op`] spelled out — so a carrier with no provision-supplied
/// impl resolves exactly what it resolved before.
pub(crate) fn carrier_override_suppliers(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carrier: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
) -> SmallVec<[SpecOpSupplier; 2]> {
    spec_op_suppliers_for_carrier_where(kb, spec_sort, carrier, spec_op, op_short_sym, &|op| {
        op_is_interpretable(kb, op)
    })
}

/// WI-20260926-Y6ZCD — does `supplier`, one of [`carrier_override_suppliers`] at `carrier`,
/// answer a call whose carriers stand at several of the spec's parameters
/// ([`CallCarriers::at_several_parameters`])? The suppliers are found by `carrier`, the
/// carrier at the spec's carrier parameter, alone; a supplier answers only at the carriers its
/// provision binds.
///
///   * A witness's member or a provision's binding answers where its own provision binds the
///     call's carriers ([`row_admits_carriers`]).
///   * The carrier's own member answers the carrier's provisions and a witness's that supplies
///     none of its own ([`provision_supplier`]), so no one row is its; its own signature is
///     what it admits.
///
/// MEASURED on 3a8f34a3, `Conv[A, B]`'s `conv(a: A, b: B) -> Int64 = 0`: beside `W provides
/// Conv[A = Leaf, B = Int64]` with `W.conv` answering `9` and `WS provides Conv[A = Leaf, B =
/// String]` writing no member, `Conv.conv(leaf(v: 1), "s")` answered `9`, `W.conv` run with a
/// `String` in its `Int64` parameter, where `WS` takes the spec's body; and with `Leaf`'s own
/// `conv(a: Leaf, b: Int64)` answering `7` in place of `W`'s, `7`.
pub(crate) fn supplier_answers_at(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
    carrier: Symbol,
    supplier: &SpecOpSupplier,
    carriers: &CallCarriers,
) -> bool {
    match supplier.route {
        SupplyRoute::Own => {
            let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, supplier.target) else {
                // A supplier is a runnable member: it has a signature.
                unreachable!(
                    "own member `{}` supplies `{}` with no signature",
                    kb.qualified_name_of(supplier.target),
                    kb.qualified_name_of(spec_op),
                );
            };
            carriers.known.iter().all(|&(i, _, at)| {
                rec.params
                    .get(i)
                    .is_some_and(|(_, ty)| type_head_admits_carrier(kb, ty, at))
            })
        }
        SupplyRoute::Witness(_) | SupplyRoute::Fact => {
            let bindings = carriers.known_bindings();
            let carrier = kb.canonical_sort_sym(carrier);
            let target = kb.canonical_sym(supplier.target);
            // Every supplier of the row, runnable or not: the readers filter differently
            // (`carrier_override_suppliers` by what the interpreter runs, the body-less
            // coherence walk not at all), and the question is only whose `supplier` is.
            provides_rows_of_spec(kb, spec_sort).any(|row| {
                let (at, suppliers) =
                    provision_supplier(kb, spec_sort, spec_op, op_short_sym, &row, &|_| true);
                at == carrier
                    && suppliers
                        .iter()
                        .any(|s| kb.canonical_sym(s.target) == target)
                    && row_admits_carriers(kb, &row, &bindings)
            })
        }
    }
}

/// WI-20261126-QG6ZR — the provisions that answer a call: the resolver's candidates for its goal
/// (`collect_provides_candidates`), each as its provider and the application it is
/// ([`SpecApplication`]). By application and not by row, because the resolver takes two
/// provisions of one provider that say the same thing for ONE candidate, read off the first
/// (WI-1032): `Leaf`'s `provides Desc[T = Leaf]` and a `namespace Leaf` entry's `provides Desc[T =
/// Leaf, describe = otherDescribe]` are one dictionary, and the binding is the second row's.
/// Read by row, the binding was no answer and the tie between it and `Leaf.describe` went
/// unrefused (MEASURED, `wi1012_static_supplier_tie_test` and twelve more).
pub(crate) struct AnsweringProvisions {
    /// Every row of the spec at a candidate's provider and application, read once.
    rows: Vec<ProvidesRow>,
}

impl AnsweringProvisions {
    pub(crate) fn of_rows(kb: &KnowledgeBase, spec_sort: Symbol, rows: &[crate::kb::RuleId]) -> Self {
        let all: Vec<(ProvidesRow, Symbol, SpecApplication)> = provides_rows_of_spec(kb, spec_sort)
            .map(|row| {
                let provider = kb.canonical_sort_sym(row.provider);
                let application = SpecApplication::of_view(kb, spec_sort, &row.spec_view);
                (row, provider, application)
            })
            .collect();
        let candidates: Vec<(Symbol, &SpecApplication)> = all
            .iter()
            .filter(|(row, ..)| rows.contains(&row.rid))
            .map(|(_, p, a)| (*p, a))
            .collect();
        let held: Vec<bool> = all
            .iter()
            .map(|(_, p, a)| candidates.iter().any(|(q, b)| q == p && b.same(kb, a)))
            .collect();
        AnsweringProvisions {
            rows: all.into_iter().zip(held).filter(|(_, h)| *h).map(|((row, ..), _)| row).collect(),
        }
    }
}

/// WI-20261126-QG6ZR — does `supplier`, one of [`carrier_override_suppliers`], answer a call
/// that the provisions `answering` answer ([`AnsweringProvisions`])? A witness's member or a
/// provision's binding answers where one of them supplies it ([`provision_supplier`]); the
/// carrier's own member is no provision's and answers by its own verdict, as
/// [`supplier_answers_at`] reads it.
///
/// The suppliers are found by the sort dispatch files a provision at — its binding of the
/// spec's ONE dispatch parameter, by its head — and a call is at every type-var of the spec,
/// whole (decision 1 of `docs/design/spec-carrier-set.md`). MEASURED before: beside `W provides
/// Sp[A = Other, B = Int64]` over `count(xs: List[T = A], b: B) -> Int64 = 0`,
/// `Sp.count([w(n: 1)], 1)` ran `W.count`, written for `Other`'s lists, on a list of `W`s, and
/// beside `WB provides Show[T = Box[E = Int64]]` `Show.show(box(v: "s"))` ran `WB.show(x:
/// Box[E = Int64])` on a `Box[E = String]`, each answering 7 where nothing provides the spec at
/// what the call fixes.
pub(crate) fn supplier_answers_goal(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
    supplier: &SpecOpSupplier,
    answering: &AnsweringProvisions,
) -> bool {
    if matches!(supplier.route, SupplyRoute::Own) {
        return true;
    }
    let target = kb.canonical_sym(supplier.target);
    answering.rows.iter().any(|row| {
        let (_, suppliers) = provision_supplier(kb, spec_sort, spec_op, op_short_sym, row, &|_| true);
        suppliers.iter().any(|s| kb.canonical_sym(s.target) == target)
    })
}

/// WI-20261025-ZAWX9 — [`carrier_override_suppliers`] for a reader that holds a
/// DICTIONARY: the suppliers its provider writes ([`spec_op_suppliers_of_provider`]),
/// under the same interpretability filter and for the same reason — a default is this
/// question's fallback, so a member the interpreter cannot call is no supplier. The one
/// reader is [`resolve_op_target`].
pub(crate) fn provider_override_suppliers(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    provider: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
) -> ProviderSupply {
    spec_op_suppliers_of_provider(kb, spec_sort, provider, spec_op, op_short_sym, &|op| {
        op_is_interpretable(kb, op)
    })
}

/// WI-876 — can the INTERPRETER run `op`? A runnable body, or a HOST
/// implementation: a resolver builtin, or an `operation_map` binding
/// ([`KnowledgeBase::is_host_mapped_op`]).
///
/// The third leg is what a binding block's `operation_map` buys. Before it existed a
/// host implementation had nowhere to be keyed per carrier, so it was registered on
/// the SPEC op — where `is_builtin` answered `true` for EVERY carrier, including ones
/// the implementation could not handle. Keyed per carrier, this predicate answers for
/// the carrier that actually has an implementation, and for no other.
///
/// TWO PREDICATES, because there are two questions and they have different answers.
/// This one is the LOAD CHECK's — "does an implementation exist anywhere?" — and its
/// `kb.is_builtin` leg reads the RESOLVER's `BuiltinTag` registry, which is a real
/// implementation for the SLD world even when the interpreter has none. Eval must not
/// ask it: see [`op_is_interpretable`].
///
/// The two HOST legs are asked FIRST: both are `HashMap`/`HashSet` hits, whereas
/// `op_has_runnable_body` goes through `lookup_operation_info`, which builds a whole
/// `OpInfoRecord` (cloning params, return type, effects, type params, requires,
/// ensures) to read one `is_some()`. The order is pure short-circuiting — all three
/// legs are side-effect-free predicates — and every carrier this ticket introduces
/// (`Int64.gt`, `Float.lte`, …) answers from a host leg.
pub(crate) fn op_is_executable(kb: &KnowledgeBase, op: Symbol) -> bool {
    kb.is_builtin(op) || kb.is_host_mapped_op(op) || op_has_runnable_body(kb, op)
}

/// WI-876 — can the INTERPRETER run `op`? [`op_is_executable`] MINUS the resolver
/// builtin leg: a runnable body, or an `operation_map` host implementation THIS
/// runtime registers.
///
/// The two registries are DIFFERENT MAPS and this ticket made them maximally
/// divergent — `anthill.prelude.PartialOrd.gt` is in the resolver's (`kb.builtins`,
/// `BuiltinTag::Gt`) and NOT in the interpreter's, its eval registration having moved
/// per carrier. So `kb.is_builtin` answers "yes, an implementation exists" for four
/// operations the interpreter cannot call, and an eval-side gate that trusted it would
/// SELECT such a member as a carrier's override and skip the spec default that would
/// have worked. Nothing routes through that today — every carrier-keyed resolver tag
/// is also `operation_map`ped — but the gate must not depend on that coincidence, and
/// WI-880's migration of the remaining families is exactly where it would stop holding.
///
/// WI-886 — the LANGUAGE is part of "can this runtime run it", and the mapping leg
/// therefore reads [`KnowledgeBase::is_interpreter_mapped_op`] (rust only) rather than
/// the program-wide `is_host_mapped_op` that [`op_is_executable`] wants. The same
/// argument, one axis over: a cpp `operation_map` entry is a real implementation of
/// the operation and NOT one this interpreter has registered, so counting it here
/// would select a carrier override eval cannot find. Live as of WI-886, which gives
/// cpp-gen the first non-rust `operation_map` blocks in the tree.
pub(crate) fn op_is_interpretable(kb: &KnowledgeBase, op: Symbol) -> bool {
    kb.is_interpreter_mapped_op(op) || op_has_runnable_body(kb, op)
}

/// Is the call of `fn_sym` dispatched to `impl_op` an equality, whose member is pinned though it
/// has no body or host implementation? Left the spec operation, an `eq` is compared by its
/// operands' values (eval's step 2b), a comparison with no member. Pinned, a member written as
/// clauses is proved through them ([`eq_member_written_as_clauses`]), and one nothing defines
/// raises `OperationBodyMissing` where the call is dispatched, as it does through a dictionary.
pub(crate) fn pins_an_equality_member(kb: &KnowledgeBase, fn_sym: Symbol, impl_op: Symbol) -> bool {
    impl_op != fn_sym && is_semantic_equality(kb, fn_sym)
}

/// Is `op` a carrier's `eq` written as clauses (`provides PartialEq[T = Color, eq = ceq]` over
/// `rule ceq(red, red) :- true`, `Set.eq`, `TotalFloat.eq`)? The one operation the interpreter
/// runs by proving its clauses (eval's `eq_bridge_target`): a typed `=` at such a carrier is
/// pinned to it ([`pins_an_equality_member`]) and proved there.
pub(crate) fn eq_member_written_as_clauses(kb: &KnowledgeBase, op: Symbol) -> bool {
    !op_has_runnable_body(kb, op)
        && (kb.has_clauses_under(op) || kb.has_clauses_under(kb.canonical_sym(op)))
        && kb.is_carrier_eq_member(op)
}

/// WI-20261001-80ZV8 — WHERE A [`CallClass::ConcreteApplyWithin`] CALLEE'S FRAME COMES
/// FROM: the sort-level requirement dictionaries its body reads by `__req_*` name.
///
/// ONE VALUE, THREE ANSWERS, because they exclude one another. It was a `dispatch_dict:
/// Option<TermId>` field with the inherit INFERRED at eval — "no dictionary, and the
/// callee's parent is the enclosing sort" — and that inference cannot tell an instance
/// from its sort: MEASURED inside `sort Box requires Tag[T = T]`, a sibling call
/// `tagIn(other)` over an `other: Box[T = B]` was handed the dictionaries of the `Box[T =
/// A]` it was made from and answered with `A`'s `Tag`. The typer has the call's
/// substitution and decides; eval matches.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalleeFrame {
    /// THE CALLER'S OWN FRAME: a call into the caller's sort, at the instance the caller
    /// runs at, that carries no dictionary of its own. The callee's `__req_*` slots are
    /// the caller's (WI-418) — same chain, same names, same instance. The common case
    /// for multi-op bundles like anthill-todo's `Main`.
    Inherited,
    /// WI-415: the parent-bundle dispatching dict (`Dictionary(<resolved sub-reqs>, impl:
    /// callee_parent)`), built at COMPILE stage by the typer where the call-site
    /// substitution pinned what the callee's `requires` are about — a cross-sort /
    /// no-enclosing-sort direct call such as `member(2, [1,2,3])` from a plain namespace,
    /// a sibling call at ANOTHER instance of the sort, a call that selected a provider
    /// (WI-841), or a dispatched call whose resolved tree constructs one (WI-829). Eval
    /// installs it into the callee's frame via the same path an explicit `apply_within`
    /// dict takes, with no requirement re-resolution at runtime.
    Dict(TermId),
    /// NOTHING IS HANDED OVER: no dictionary was built and the caller's frame is not the
    /// callee's. The callee is entered with its op-scoped slots alone, and a slot of its
    /// sort it reads is resolved from the value where a value can direct it, or raises.
    Absent,
}

impl CalleeFrame {
    /// The dictionary the typer built, where it built one. This is what the class's
    /// `dispatch_dict: Option<TermId>` field was, and the name the notes across the
    /// typer and eval still use for it.
    pub fn dispatch_dict(self) -> Option<TermId> {
        match self {
            CalleeFrame::Dict(dict) => Some(dict),
            CalleeFrame::Inherited | CalleeFrame::Absent => None,
        }
    }
}

/// A rule-body call's requirement left to its clause — requirement-channel.md §5.2's
/// conditional class: an element of the instance is open and something grounds it at run
/// time. What the typer decided, and what [`infer_rule_body_requirements`] weaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClauseCondition {
    /// The dictionary of `spec`, through which the call is dispatched.
    Dispatch { spec: Symbol },
    /// The slots of the callee's chain, its sort's `requires` and then its own.
    Slots,
    /// The dictionary of `spec` that the sort the rule is written in requires, for a call with
    /// no argument at the spec's carrier: the citation fixes the sort's parameters, and so the
    /// instance (`Builds.fromList([…])` in `sort Sat[C] requires Builds[C = C]`).
    SortRequires { spec: Symbol },
}

/// Is `op` the semantic equality, `PartialEq.eq`? Its call is its carrier's member, and owes the
/// carrier's instance as any member's does (kernel-language.md §5.3): a resolver builtin answers
/// its goal ([`crate::kb::resolve::BuiltinTag::SemEq`]), but at the member the typer pinned or the one the
/// dictionary its clause hands it names, never at every carrier.
pub(super) fn is_semantic_equality(kb: &KnowledgeBase, op: Symbol) -> bool {
    matches!(kb.builtin_of(op), Some(crate::kb::resolve::BuiltinTag::SemEq))
}

/// Is `op` a comparison a goal reads at its carrier's `eq`: `eq` itself, or `neq`, whose goal is
/// `not(eq(…))` at the `eq` its body calls ([`KnowledgeBase::neq_as_not_eq`])?
pub(super) fn is_equality_comparison(kb: &KnowledgeBase, op: Symbol) -> bool {
    is_semantic_equality(kb, op) || kb.is_neq_op(op)
}

/// Does a goal read `class`, the member the typer gave a comparison `op`, where the comparison is
/// a goal's (a contract's, an in-body proof's): any of an `eq`'s, and a `neq`'s where it enters
/// its body through a dictionary or is deferred to a requirement, which the goal reads its `eq`
/// through ([`KnowledgeBase::neq_as_not_eq`]).
pub(super) fn goal_reads_comparison_member(kb: &KnowledgeBase, op: Symbol, class: &CallClass) -> bool {
    is_semantic_equality(kb, op)
        || (kb.is_neq_op(op) && (class.enters_spec_body_through_dictionary() || class.at_a_requirement()))
}

/// Is a goal of `op` with `arity` arguments one a contract clause or an effect guard writes as
/// the call of a body-less spec member — `requires Pred.ok(x)`, `effects { Boom :- Pred.ok(x)
/// }`, `requires Desc.describe(x, 3)` — read through the `Bool` view
/// ([`KnowledgeBase::body_less_bool_relation`]) or the result-column view
/// ([`KnowledgeBase::body_less_relation_arity`])?
pub(super) fn is_contract_member_goal(kb: &KnowledgeBase, op: Symbol, arity: usize) -> bool {
    !is_equality_comparison(kb, op)
        && (kb.body_less_bool_relation(op) || kb.body_less_relation_arity(op).is_some_and(|n| arity == n + 1))
}

/// Is a goal of `op` with `arity` arguments one a contract clause or an effect guard writes as
/// the call of a spec operation with a default body, read through the `Bool` view
/// ([`KnowledgeBase::bare_bodied_bool_relation`]) — `effects { E :- isEmpty(xs) }` over
/// `Iterable.isEmpty(c: C) -> Bool = Stream.isEmpty(iterator(c))` (WI-20261105-CBRD2)? Not one a
/// resolver builtin answers (`PartialOrd.gt`), which no dispatch reaches, nor one of a sort whose
/// values are instances (`Stream.isEmpty(s: Self)`), whose receiver is the instance a call makes
/// (`CallSigma::instances_paired_at_the_call`).
pub(super) fn is_contract_default_goal(kb: &KnowledgeBase, op: Symbol, arity: usize) -> bool {
    !is_equality_comparison(kb, op)
        && !kb.is_builtin(op)
        && defaulted_spec_op_parent(kb, op).is_some_and(|sort| !is_abstract_carrier_sort(kb, sort))
        && kb.bare_bodied_bool_relation(op)
        && kb.op_record(op).and_then(|r| r.signature.as_ref()).is_some_and(|sig| sig.params.len() == arity)
}

/// Does a goal of `op` with `arity` arguments the typer classified `class` keep the class when a
/// proof reads it: a comparison's member ([`goal_reads_comparison_member`]), the member a
/// contract's goal of a body-less spec member is pinned to ([`is_contract_member_goal`]), which
/// the resolver's views read off the pin, or, for a goal of a spec operation with a default body
/// ([`is_contract_default_goal`]), the pin or the dictionary the call enters its member through,
/// which the resolver's reduction hands its bridge (`KnowledgeBase::classified_entry`).
pub(super) fn goal_reads_member(kb: &KnowledgeBase, op: Symbol, arity: usize, class: &CallClass) -> bool {
    goal_reads_comparison_member(kb, op, class)
        || (is_contract_member_goal(kb, op, arity) && matches!(class, CallClass::PinNow { .. }))
        || (is_contract_default_goal(kb, op, arity)
            && matches!(
                class,
                CallClass::PinNow { .. } | CallClass::ConcreteApplyWithin { frame: CalleeFrame::Dict(_), .. }
            ))
}

/// Is a call of `functor` at the type `ty` `=` at a tuple, whose equality is its components'
/// (kernel-language §8.3)? It owes no instance at the tuple, which carries no provision.
pub(super) fn equality_at_a_tuple(kb: &KnowledgeBase, functor: Symbol, ty: &Value) -> bool {
    is_semantic_equality(kb, functor) && matches!(type_head(kb, ty), TypeHead::NamedTuple)
}

/// [`equality_at_a_tuple`] read off a typed call's arguments: one of them typed by a tuple.
pub(super) fn equality_by_components(
    kb: &KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
) -> bool {
    pos_args
        .iter()
        .any(|a| a.inferred_type().is_some_and(|t| equality_at_a_tuple(kb, functor, &t)))
}

/// Record that the typer left `occ`'s requirement to its clause — unless the callee compares
/// values itself (a resolver builtin other than the semantic equality, a host implementation),
/// reading no dictionary.
pub(super) fn leave_to_the_clause(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    callee: Symbol,
    condition: ClauseCondition,
) {
    if (kb.is_builtin(callee) && !is_semantic_equality(kb, callee)) || host_implements(kb, callee) {
        return;
    }
    occ.set_clause_condition(condition);
}

/// A call dispatched through the dictionary of `spec`, its instance open, in a rule's own
/// term: the clause's condition ([`leave_to_the_clause`]) where something can supply it — a
/// provider of `spec`, the library's instances of it, a guard of the clause at `spec`, the sort
/// the rule is written in where that is `spec` (a law of every carrier) or `requires` it, whose
/// citation supplies it — and refused
/// where nothing can ([`TypeError::ConditionAtUnprovidedSpec`]). A host's spec that nothing
/// provides by design (`Stream`, `Map`) is resolved by the value where the call runs, and
/// takes no condition ([`spec_warrants_abstract_check`]).
///
/// The guard is the clause's own requirement, as an operation's `requires` is its own: `rule
/// linked[A](?x: A, ?y: A) :- Relatable[T = A], related(?x, ?y)` loads where nothing provides
/// `Relatable`, as `operation linkedOp[A](x: A, y: A) -> Bool requires Relatable[T = A] =
/// related(x, y)` does (077 S3.4: a rule is held to what an operation is held to). It was
/// refused, the guard read as no supplier — the `require[…]` it replaced (060.1 §5) was one.
pub(super) fn dispatch_to_the_clause(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    callee: Symbol,
    spec: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    if (kb.is_builtin(callee) && !is_semantic_equality(kb, callee)) || host_implements(kb, callee) {
        return Ok(());
    }
    let sort_requires = env.rule_domain().is_some_and(|d| {
        transitive_required_sorts(kb, d)
            .iter()
            .any(|s| same_sort_canonical(kb, *s, spec))
    });
    // A call with no argument at the spec's carrier has no witness for a read to take: where
    // the clause's sort requires the spec, the citation fixes its instance; a guard of the spec
    // supplies it; with neither it was refused before this (`open_result_only_call`).
    if !op_has_spec_carrier_param(kb, callee, spec) {
        if sort_requires {
            leave_to_the_clause(kb, occ, callee, ClauseCondition::SortRequires { spec });
        }
        return Ok(());
    }
    let guarded = env
        .rule_held_specs()
        .iter()
        .any(|held| sort_functor_of_view(kb, held).is_some_and(|s| same_sort_canonical(kb, s, spec)));
    let supplied = spec_has_any_providers(kb, spec)
        || library_instances(kb, spec).is_some()
        || sort_requires
        || guarded
        || env.rule_domain().is_some_and(|d| same_sort_canonical(kb, d, spec));
    if !supplied && !spec_warrants_abstract_check(kb, spec) {
        return Ok(());
    }
    if !supplied {
        return Err(TypeError::ConditionAtUnprovidedSpec {
            span,
            op: callee,
            spec,
        });
    }
    leave_to_the_clause(kb, occ, callee, ClauseCondition::Dispatch { spec });
    Ok(())
}

/// WI-231 — per-call-site classification produced by the typer for
/// consumption by the requirement-insertion pass (`kb/req_insertion.rs`).
/// Each tagged apply site carries its `CallClass` on the apply
/// occurrence's `OccurrenceEntry`; `req_insertion::run` walks the
/// classified occurrences and emits the corresponding rewrite into
/// `kb.dispatch_rewrites`.
///
/// External codegen targets (Rust monomorphization, reflection
/// tooling, alternative elaborations) can read these classifications
/// directly (via `node_occurrence::visit_classifications`) and
/// choose to emit their own elaboration rather than invoking the
/// standard pass.
///
/// Reference: docs/design/operation-call-model.md §"Pass structure:
/// typer first, requirement-insertion separate".
#[derive(Clone, Debug)]
pub enum CallClass {
    /// Pin-now rewrite from a spec op to a concrete impl op (WI-218).
    /// The impl's parent sort has no `requires`, so the call becomes
    /// a plain `apply(fn = Ref(impl_op_sym), args)` — no apply_within
    /// wrap, no requirements channel.
    PinNow {
        spec_op_sym: Symbol,
        impl_op_sym: Symbol,
    },
    /// Pin-now to an impl whose parent sort has `requires`, OR a
    /// Direct call to a non-spec op whose parent has `requires`
    /// (WI-222 Phase E (i)). Emits `apply_within(fn = Ref(fn_target),
    /// args, requirements = …)`. `resolved_tree` is `Some` for the
    /// Pin-now path (WI-228 tree-threaded projection); `None` for
    /// Direct (falls back to per-dep search against `caller_requires`
    /// derived from `enclosing_sort`).
    ///
    ConcreteApplyWithin {
        fn_target_sym: Symbol,
        callee_spec_sort: Symbol,
        spec_op_sym: Symbol,
        enclosing_sort: Option<Symbol>,
        resolved_tree: Option<ResolvedRequiresNode>,
        /// Where the callee's frame of sort-level dictionaries comes from — the
        /// typer's decision, which eval follows. See [`CalleeFrame`].
        frame: CalleeFrame,
        /// WI-822 LEG 1 — one entry per OP-SCOPED `requires` slot of
        /// `fn_target_sym` (WI-448/WI-562), in op-chain order, each the
        /// dictionary expression that fills it: a constructed
        /// `Dictionary(…, impl: P)` for a call-site-pinned element, or a caller-frame
        /// `var_ref(__req_*)` forward for one the caller's own chain covers. `None`
        /// at a slot that could not be projected here — the callee is entered
        /// WITHOUT it and a body that reads it raises (see
        /// [`build_op_scoped_dicts`]). EMPTY for an operation that declares no
        /// `requires` of its own, which is nearly all of them.
        ///
        /// SEPARATE from the [`CalleeFrame::Dict`] above, not folded into it: that one is a spec
        /// INSTANCE and these are this CALL's evidence for this OPERATION. Eval
        /// appends them to the frame AFTER the sort half, matching the slot order
        /// [`op_dict_entries`] lays out.
        ///
        /// WI-20260921-28TAT MOVED IT OUT, onto `NodeOccurrence`'s own `op_dicts`
        /// stamp; this paragraph stays because it is still what the stamp holds. What
        /// changed is only WHERE: a dispatch class records where a call GOES, and the
        /// callee's op-scoped input is owed whether or not the call goes anywhere.
        /// WI-822 LEG 1 — the CALLER's operation, whose chain the `var_ref` forwards
        /// above read at eval. Recorded beside `enclosing_sort` because a forward may
        /// now name an OP slot, which no sort alone can name.
        enclosing_op: Option<Symbol>,
    },
    /// Defer-to-requirement (WI-222 Phase C+D): dispatch deferred to
    /// runtime via `apply_within(fn = requirement_at_current(slot,
    /// op = some(op_short)), args, requirements = …)`. The impl is
    /// determined at dispatch time by reading `frame.requirements[slot]`.
    ///
    /// WI-232: `resolved_spec` is the matched requires entry from the
    /// caller's chain — `enclosing_requires[slot]` at classification
    /// time. Embedding it eliminates the slot→entry re-indexing in
    /// `req_insertion::run`; `resolved_spec.required_sort` replaces the
    /// previous parallel `spec_sort` field.
    ///
    /// WI-239: `slot` is always a DIRECT requirement slot. `proj_path`
    /// descends into that direct requirement's tree-shaped value: empty
    /// when the spec *is* the direct requirement (read the frame slot
    /// directly — the original WI-222 case), non-empty when the spec is
    /// reached transitively, by applying one `requirement_at_sort`
    /// projection per index. The pre-WI-239 flat `requires` chain made
    /// every transitive spec a top-level slot, so `proj_path` was always
    /// empty; the direct-chain ABI moves transitive specs inside their
    /// direct parent's bundled value.
    ///
    /// WI-822 LEG 1: `slot` indexes the ENCLOSING OPERATION's chain — its sort's
    /// slots then its own op-scoped ones ([`op_dict_entries`]) — so a slot at or past
    /// the sort half is an op-scoped requirement, which only `enclosing_op` can name.
    /// The sort half's indices are unchanged, which is what keeps every pre-existing
    /// classification pointing at the slot it always did.
    DeferToRequirement {
        spec_op_sym: Symbol,
        op_short_sym: Symbol,
        resolved_spec: RequiresEntry,
        slot: usize,
        proj_path: SmallVec<[usize; 2]>,
        enclosing_sort: Option<Symbol>,
        /// WI-822 LEG 1 — the operation whose frame `slot` indexes. `None` outside an
        /// operation body (the rule-body dot-dispatch sweep), where only a sort slot
        /// can be named.
        enclosing_op: Option<Symbol>,
    },
    /// WI-20260929-6NMGQ — a call in a lambda's body at the type of the lambda's
    /// unannotated parameter, dispatched through the dictionary `dict` evaluates to where
    /// the call runs. For a lambda the walk generalized, `dict` reads the slot each
    /// application of the lambda hands it (`var_ref(__ctx_…)`, the `closure_dicts`
    /// stamp); for one whose parameter the walk solved to one type, it is the dictionary
    /// at that type, a forward of the enclosing frame's slot or a construction.
    DeferToDictionary {
        spec_op_sym: Symbol,
        op_short_sym: Symbol,
        dict: TermId,
    },
    /// Proposal 073 §2 — a call on a value of an abstract type (`Mergeable.merge(x, y)` over
    /// `x: Mergeable`, `takeN(rest, …)` over a `rest: Stream`). The value is an instance: the
    /// call runs the member the instance's dictionary names, taken out of the receiver's pair
    /// where the call runs (`eval::dispatch_on_instance`). `abstract_sort` is the receiver's
    /// static sort, whose member answers `spec_op_sym` and names the receiver among its
    /// parameters. Nothing is chosen from a value: the dictionary is the one fixed where the
    /// value was made.
    ///
    /// `member` is `abstract_sort`'s own operation for the call — `spec_op_sym` itself, or the
    /// member the sort writes for another spec's operation (`Iterable.find` on a `Stream` is
    /// `Stream.find`) — chosen where the call is typed (WI-20261216-P0R3N): the instance's
    /// dictionary is read for it when the call runs, and nothing is resolved then.
    OnInstance {
        spec_op_sym: Symbol,
        abstract_sort: Symbol,
        member: Symbol,
    },
    /// WI-325: dispatch returned `NoCandidates` AND the call's per-call
    /// substitution leaves at least one of the spec's type parameters
    /// abstract (`is_type_param_value`). The typer detects the abstract
    /// case here (where the subst is still in scope) and tags the
    /// occurrence; `req_insertion::run` translates the tag into a
    /// `MissingRequiresForSpecOp` error. Concrete-binding `NoCandidates`
    /// is **not** classified: in an operation body a carrier that is no
    /// instance of the spec is refused outright (WI-883,
    /// `unprovided_spec_at_carrier`), and what passes through is a
    /// host-implemented callee or a carrier that IS an instance by a route
    /// the dispatch goal did not match.
    ///
    /// `abstract_params` lists the spec's short type-param names
    /// (e.g. `T`) that the call left abstract. `enclosing_sort` is
    /// `Some(spec_sort_sym)` only for self-recursive calls inside the
    /// spec's own body — `req_insertion::run` filters those out.
    UnresolvedSpecOp {
        spec_op_sym: Symbol,
        spec_sort_sym: Symbol,
        abstract_params: SmallVec<[Symbol; 2]>,
        span: Option<Span>,
        enclosing_sort: Option<Symbol>,
    },
    /// WI-420: a bare operation reference eta-lifted to a `Value::OpRef` whose
    /// op needs a requirement dictionary. `dict` is the dispatching-dict
    /// expression, built at the eta site: a caller-frame `var_ref(__req_self)`
    /// for a SAME-SORT eta (the op's own sort dict), or — for a cross-sort eta —
    /// `Dictionary(…, impl: callee_parent)` for a concrete dep / a
    /// caller-frame `var_ref` projection for an abstract one (via
    /// `build_concrete_dispatch_dict` from the expected arrow's pinning). Eval
    /// evaluates it IN THE ETA-SITE FRAME at mint and stores the resulting
    /// requirement on the `OpRef`, then installs it into the callee frame at
    /// apply. A requires-carrying eta (INCLUDING a same-sort eta, which cannot
    /// inherit because an eta'd `OpRef` escapes to a foreign apply frame) carries
    /// `dict = Some(...)`; a requires-free or namespace-level op carries
    /// `dict = None` and forwards the caller's requirements. WI-700: the marker is
    /// now set at EVERY eta site (not only requires-carrying ones), because a
    /// NULLARY eta needs it to disambiguate "mint the `OpRef`" from "zero-arg
    /// call" at eval — an arity-≥1 bare ref is unambiguously a function value, but
    /// a bare `poke` is not, so `None` here is the load-bearing "this occurrence
    /// is an eta, not a call" signal.
    EtaOpRef {
        dict: Option<TermId>,
        /// The labels of the slot's `A` this reference met, in `A`'s order, where that `A` is
        /// a tuple (rule 6 of proposal 002, [`callable_at_slot`]) — see
        /// [`Value::OpRef`](crate::eval::Value)'s field of the same name for what the runtime
        /// does with them and why the value cannot re-derive them.
        spread_labels: Option<std::rc::Rc<[Symbol]>>,
        // WI-1091's op half — the OPERATION'S OWN `requires` slots, built at the eta
        // site by the very `build_op_scoped_dicts` a written call site uses — LIVED
        // HERE until WI-20260921-28TAT moved it to `NodeOccurrence`'s `op_dicts` stamp.
        // It is still the whole supply for the shape that needed it (`List.member`
        // carries `requires Eq[T]` on the OPERATION while `List` requires nothing, so
        // `dict` above is `None`); what changed is that the evidence no longer depends
        // on this variant being the one that got written.
    },
}

/// The call of a spec's operation that a call entering the spec's own body through a dictionary
/// reads it at ([`CallClass::sibling_through_dictionary`]).
pub(crate) enum SiblingCall {
    /// The dictionary's member, entered through it.
    Member(CallClass),
    /// The spec's own operation: the instance has no member of its own, and the typer leaves
    /// such a call unclassified too.
    SpecsOwn,
    /// The provider supplies the operation twice, or apart at its applications
    /// ([`ProviderSupplyRefusal`]): running the body raises it.
    Refused,
}

impl CallClass {
    /// The provider of the dictionary this call enters its spec's own body through: a call of
    /// `neq` typed at an instance, whose body is in `PartialEq`. `None` for a call that enters a
    /// member, enters with no dictionary, or reads the dictionary from the caller's scope.
    pub(super) fn spec_body_provider(&self) -> Option<Symbol> {
        match self {
            CallClass::ConcreteApplyWithin {
                fn_target_sym,
                spec_op_sym,
                resolved_tree: Some(tree),
                frame: CalleeFrame::Dict(_),
                ..
            } if fn_target_sym == spec_op_sym => tree.impl_sort(),
            _ => None,
        }
    }

    /// Does this call enter its spec's own body through a dictionary of a provider
    /// ([`Self::spec_body_provider`])?
    pub(crate) fn enters_spec_body_through_dictionary(&self) -> bool {
        self.spec_body_provider().is_some()
    }

    /// Is this call deferred to a requirement — the slot of the frame's (`DeferToRequirement`)
    /// or a dictionary evaluated where it runs (`DeferToDictionary`)? Its member is the one that
    /// requirement holds, which the typer chose without naming it.
    pub(crate) fn at_a_requirement(&self) -> bool {
        matches!(self, CallClass::DeferToRequirement { .. } | CallClass::DeferToDictionary { .. })
    }

    /// The call of `sibling` (whose short name is `sibling_short`), another operation of the
    /// spec, at the requirement this call is deferred to: `neq`'s body `Bool.not(eq(a, b))` at
    /// `requires Eq[T = A]` calls `eq` at that requirement. `None` for a call deferred to none.
    pub(crate) fn sibling_at_requirement(&self, sibling: Symbol, sibling_short: Symbol) -> Option<CallClass> {
        match self {
            CallClass::DeferToRequirement {
                resolved_spec,
                slot,
                proj_path,
                enclosing_sort,
                enclosing_op,
                ..
            } => Some(CallClass::DeferToRequirement {
                spec_op_sym: sibling,
                op_short_sym: sibling_short,
                resolved_spec: resolved_spec.clone(),
                slot: *slot,
                proj_path: proj_path.clone(),
                enclosing_sort: *enclosing_sort,
                enclosing_op: *enclosing_op,
            }),
            CallClass::DeferToDictionary { dict, .. } => Some(CallClass::DeferToDictionary {
                spec_op_sym: sibling,
                op_short_sym: sibling_short,
                dict: *dict,
            }),
            _ => None,
        }
    }

    /// The call of `sibling`, another operation of the spec, that a call entering the spec's
    /// body through a dictionary reads through it: `neq`'s body `Bool.not(eq(a, b))` calls `eq`
    /// at the instance the `neq` was typed at, the dictionary's member. `None` for any other
    /// call.
    pub(crate) fn sibling_through_dictionary(&self, kb: &KnowledgeBase, sibling: Symbol) -> Option<SiblingCall> {
        let provider = self.spec_body_provider()?;
        let CallClass::ConcreteApplyWithin {
            callee_spec_sort,
            enclosing_sort,
            resolved_tree,
            frame,
            enclosing_op,
            ..
        } = self
        else {
            unreachable!("a spec body's provider is read off a `ConcreteApplyWithin`");
        };
        // WI-20261025-MS797 — ASKED OF THE DICTIONARY THE BODY IS ENTERED WITH, as eval asks it
        // ([`dictionary_implementation`], its `ops`, WI-20261216-P0R3N), so a provider
        // supplying `sibling` apart at the applications it provides the spec at answers here as
        // the body would. Asked of the provider alone, this was `Refused` there, and the
        // resolver kept the body as a function, which reads a proof's eigenvariable as a value:
        // `ensures PartialEq.neq(x, x)` over such a provider's `eq` was discharged.
        //
        // The dictionary is the typer's own, so it reads as one; a frame that does not is a broken
        // invariant, and asking the provider alone in its place would be the unsound route back.
        let CalleeFrame::Dict(dict) = frame else {
            unreachable!("a spec body's provider is entered through a dictionary (`spec_body_provider`)");
        };
        let dict = crate::eval::value::Dictionary::from_view(kb, dict).unwrap_or_else(|| {
            unreachable!(
                "the dictionary `{}` enters its spec's body through is the typer's, and reads as a dictionary",
                kb.qualified_name_of(provider)
            )
        });
        let Ok(member) = dictionary_implementation(kb, &dict, sibling) else {
            return Some(SiblingCall::Refused);
        };
        if kb.canonical_sym(member) == kb.canonical_sym(sibling) {
            return Some(SiblingCall::SpecsOwn);
        }
        Some(SiblingCall::Member(CallClass::ConcreteApplyWithin {
            fn_target_sym: member,
            callee_spec_sort: *callee_spec_sort,
            spec_op_sym: sibling,
            enclosing_sort: *enclosing_sort,
            resolved_tree: resolved_tree.clone(),
            frame: *frame,
            enclosing_op: *enclosing_op,
        }))
    }
}

/// WI-210 — dispatch result for a spec-op call.
///
/// WI-843: no longer `Copy`. `Ambiguous` carries the candidates that tied, because
/// under 058 tier 3 it is the ONLY refusal the author gets — the load-time
/// two-witness one that used to name them is gone. Dropping `Copy` is deliberate:
/// the alternative was to re-derive the candidate list at the diagnostic site from
/// the goal, which is a second walk that can disagree with the one that actually
/// tied.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DispatchOutcome {
    /// No `SortProvidesInfo` records exist for this spec at all.
    /// Dispatch is opt-in per spec: with zero candidates, the call
    /// type-checks against the spec's signature (legacy semantics)
    /// — no impl is required. Stdlib specs like `Numeric` and `Map`
    /// rely on this to be called without explicit impl declarations.
    NoCandidates,
    /// Exactly one candidate's bindings match the per-call subst.
    /// Carries the impl operation symbol for the runtime to call.
    Unique(Symbol),
    /// Candidates exist but none match the inferred bindings.
    /// User likely forgot to declare an impl at the right binding.
    ///
    /// WI-869 — `unmet` is the failure the SEARCH observed, verbatim from it (the
    /// reason WI-828 gives one level over: a second walk can disagree with the one that
    /// failed). For a conditional provision the goal it names is a CONDITION and not the
    /// call's own goal, which is the whole diagnostic.
    ///
    /// A STRUCT and not a bare `String`, because the first cut was a bare one and it
    /// silently dropped `ResolutionResult::NoMatch.hint` — the actionable half ("add
    /// `fact X[…]` or `requires X[…]` in scope") at the one site whose purpose is
    /// actionability. `InstanceTie`'s doc records the same lesson from the other side:
    /// pre-rendering what the emitter should render is how a message loses what it was
    /// added to carry.
    NoMatch { unmet: Option<Box<DispatchFailure>> },
    /// Two or more candidates match and the call selected none — 058 §4.1 tier 3.
    /// The payload is the tie itself, forwarded from the level that observed it.
    Ambiguous(InstanceTie),
    /// WI-20261025-7K84M — one candidate, whose provider gives the operation no single
    /// implementation: two suppliers (its own member and its provision's binding), or one
    /// per application. The provider is chosen, so no bracket breaks it (§8.7).
    Unsupplied(UnsuppliedDispatch),
    /// WI-221 (defer-to-requirement, open-bound trigger): spec sort
    /// reached via the enclosing sort's `requires` chain. Impl varies
    /// per requirement value at runtime, so Pin-now rewrite is skipped.
    /// See `docs/design/operation-call-model.md` §"Defer-to-requirement
    /// detection".
    Deferred,
}

/// WI-221/WI-222 — defer-to-requirement detection (open-bound trigger).
/// Returns the **slot index** (position in `chain`) of the matching requires
/// entry, or `None` if the spec sort isn't reached via this chain. WI-222 needs
/// the slot to populate `requirement_at_current(slot = N)` in the rewritten
/// `apply_within`. The chain is cached on `TypingEnv` (see `set_enclosing_sort`)
/// to avoid re-walking `SortRequiresInfo` per apply check.
///
/// WI-613: when MORE THAN ONE entry wildcard-covers the call — a sort with two
/// `requires` of the SAME spec over distinct element params (`requires Eq[A],
/// Eq[B]`) — a blind first-match attributes the call to the wrong slot and reads
/// the wrong `__req_*` dictionary at runtime. `disambig` (the σ context) breaks
/// the tie by element identity: the unique covering entry whose element shares a
/// σ-class with the per-call value. A `None` `disambig` keeps first-match — the
/// `.is_some()` defer-trigger caller (`dispatch_spec_op_cached`) only needs
/// whether ANY entry covers, not which.
pub fn find_requires_slot(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    chain: &[RequiresEntry],
    disambig: Option<&SigmaCtx>,
) -> Option<usize> {
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    // Each coarse-covering chain entry paired with its σ verdict (`Vacuous` with
    // no σ context). WI-829: a `Refutes` cover (a compound whose parts name another
    // type parameter than the call's) is dropped — NO cover — the flat-chain twin
    // of [`find_requires_location`] and of the forwarding dual (`entries_cover`,
    // which gates a σ-disagreeing cover at every arity). Among the survivors the
    // WI-613 soft tie-break picks the first σ-precise, else the first: slot
    // attribution names the frame's OWN dictionary for a body call and does not
    // forward across a call boundary, so a genuinely-ambiguous (non-refuting)
    // cover set keeps the softer policy. No σ context ⇒ all `Vacuous` ⇒ nothing
    // refutes and none is precise ⇒ the first covering index (pre-WI-613).
    let survivors: SmallVec<[(usize, SigmaVerdict); 2]> = chain
        .iter()
        .enumerate()
        .filter_map(|(i, entry)| {
            if !entry_matches_subst(kb, subst, spec_sort, &spec_qn, entry) {
                return None;
            }
            let v = disambig.map_or(SigmaVerdict::Vacuous, |ctx| {
                entry_sigma_verdict(kb, ctx, spec_sort, &spec_qn, entry)
            });
            (v != SigmaVerdict::Refutes).then_some((i, v))
        })
        .collect();
    let idxs: SmallVec<[usize; 2]> = (0..survivors.len()).collect();
    pick_precise(&idxs, |k| survivors[k].1 == SigmaVerdict::Precise).map(|k| survivors[k].0)
}

/// WI-613 — resolve `entry`'s type-param bindings against the per-call `subst`,
/// yielding one `(per_call_value, entry_value)` pair per CONSTRAINING binding
/// (a spec param `subst` binds — read by [`spec_param_binding`], on the carrier the type
/// rides).
/// Non-constraining bindings are dropped, exactly as the pre-WI-613
/// `entry_matches_subst` per-binding `continue` did:
///   * an unbound spec param — the OPEN-T defer trigger (impl picked at runtime
///     from the caller's requirement value);
///   * a non-type-param binding (an auto-bound op like `eq`/`neq`), or an
///     unresolvable alias.
///
/// `None` iff `entry` is not a `requires` for `spec_sort`, or its spec term is
/// malformed (the structural reject — a coarse non-match). `Some(empty)` is a
/// VACUOUS match: a plain bindingless `requires` (e.g. `requires Paintable`), or
/// a spec whose every binding is non-constraining.
///
/// The post-`resolve_requires_bindings` SortView carries bindings for both
/// type-params (`T`) and auto-bound operations (`eq`, `neq`); only the type-param
/// bindings constrain the substitution, detected via SortAlias resolution (only a
/// spec param produces a `Term::Var` alias target). Shared by
/// [`entry_matches_subst`] (wildcard cover) and [`entry_sigma_verdict`]
/// (σ-class verdict) so the two agree on which bindings constrain the call.
fn entry_type_param_bindings(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    spec_qn: &str,
    entry: &RequiresEntry,
) -> Option<SmallVec<[(Value, Value); 2]>> {
    if !same_sort_canonical(kb, entry.required_sort, spec_sort) {
        return None;
    }
    // ONE READ FOR EVERY CARRIER, each binding on the carrier it rides: a plain sort
    // (`requires Paintable`) binds nothing, a `SortView` binds what it names, and a bare
    // application is not the shape an entry has here — the structural reject.
    let bindings: SmallVec<[(Symbol, Value); 2]> = match entry.spec.head(kb) {
        ViewHead::Functor {
            functor,
            pos_arity,
            named_arity,
        } => {
            if pos_arity == 0 && named_arity == 0 {
                SmallVec::new()
            } else if is_sort_view_functor(kb, functor) {
                view_named_children(kb, &entry.spec)
            } else {
                return None;
            }
        }
        ViewHead::Ident(_) => SmallVec::new(),
        _ => return None,
    };
    let mut out: SmallVec<[(Value, Value); 2]> = SmallVec::new();
    for (binding_short_sym, entry_value) in &bindings {
        let binding_short = kb.local_name_of(*binding_short_sym);
        let param_qn = format!("{spec_qn}.{binding_short}");
        let Some(param_qn_sym) = kb.try_resolve_symbol(&param_qn) else {
            continue;
        };
        let Some(alias_target) = resolve_sort_alias(kb, param_qn_sym) else {
            continue;
        };
        let vid = match kb.get_term(alias_target) {
            Term::Var(Var::Global(v)) => *v,
            _ => continue,
        };
        // A type on another carrier (`State ↦ Buf[T = Int64, N = 4]`, which holds a value)
        // is compared as the dispatch goal compares it, through the view. It was dropped
        // here once (a WI-348 "Phase C" `debug_assert`), which left the pair nothing to
        // refute: MEASURED, a call on a `Buf` deferred to `requires Store[State = Other]`
        // and ran `Other`'s provider on it (WI-20260929-WBHTM).
        let Some(per_call_value) = spec_param_binding(kb, subst, vid) else {
            // Unbound spec param — the OPEN-T defer trigger; no constraint.
            continue;
        };
        out.push((per_call_value, entry_value.clone()));
    }
    Some(out)
}

/// WI-221/WI-222 — true iff `entry` is a `requires` for `spec_sort` whose
/// bindings are consistent with the per-call substitution `subst` (the
/// wildcard-tolerant defer-to-requirement cover). Drives both the flat-chain slot
/// search (`find_requires_slot`) and the tree walk in `find_requires_location`.
/// `spec_qn` is `qualified_name_of(spec_sort)`, hoisted by callers that test many
/// entries.
///
/// Wildcard-tolerant by design: either side may be a type-param (the entry uses
/// the enclosing open `T`, or the call is on an abstract param). WI-613 layers a
/// σ-class verdict ([`entry_sigma_verdict`]) ON TOP for when two entries
/// both cover — this predicate stays the coarse candidate filter.
fn entry_matches_subst(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    spec_qn: &str,
    entry: &RequiresEntry,
) -> bool {
    let Some(pairs) = entry_type_param_bindings(kb, subst, spec_sort, spec_qn, entry) else {
        return false;
    };
    // A slot the requirement leaves unwritten is any type, its instance's unknown (§5.4): a
    // call that fixes it at a type of its own is not a call through that instance. `useB[P](a:
    // WIS, b: P) requires Spec2[B = P] = Spec2.both(a, b)` hands `both` a `WIS` where the
    // instance it was given has an `A` the body does not know — the instance `Both2` at `A =
    // Int64` answers the requirement — so the call is no cover, as a concrete value at an open
    // parameter is not (below), and is answered as any call at its types is.
    if slot_the_call_fixes_and_the_entry_leaves(kb, subst, spec_sort, entry).is_some() {
        return false;
    }
    for (per_call_value, entry_value) in &pairs {
        // WI-414: a CONCRETE per-call value (e.g. `Eq.T := Int` from `eq(i: Int,
        // 0)`) must NOT defer to an OPEN-T requirement entry (`requires Eq[T]`,
        // the enclosing sort's abstract element) — such a call dispatches
        // concretely to the available `fact Eq[Int]`. Without this the wildcard
        // match below treated `Int` vs the open `T` as a match, deferring a
        // concretely-dispatchable call to a `__req` slot an external caller never
        // binds. An ABSTRACT per-call value (the enclosing T) still defers — its
        // impl IS the requirement; a concrete call to a CONCRETE requirement
        // (`requires Eq[T=Int]`) still defers via the dispatch match (not a
        // wildcard).
        if !is_type_param_view(kb, per_call_value) && is_type_param_view(kb, entry_value) {
            return false;
        }
        // Either side may be a wildcard, and a compound is compared by its parts — the
        // coarse rule of the one pair verdict.
        if !binding_pair_covers(kb, None, per_call_value, entry_value) {
            return false;
        }
    }
    true
}

/// The parameter of `spec_sort` that `entry` leaves unwritten and the call binds at a type no
/// parameter of the caller is, with that type — the first such ([`entry_matches_subst`]).
pub(super) fn slot_the_call_fixes_and_the_entry_leaves(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    entry: &RequiresEntry,
) -> Option<(Symbol, Value)> {
    if kb.canonical_sort_sym(entry.required_sort) != kb.canonical_sort_sym(spec_sort) {
        return None;
    }
    let written: SmallVec<[Symbol; 2]> = match entry.spec.head(kb) {
        ViewHead::Functor { functor, .. } if is_sort_view_functor(kb, functor) => {
            view_named_children(kb, &entry.spec).into_iter().map(|(k, _)| k).collect()
        }
        _ => return None,
    };
    let params = sort_type_params_as_pairs(kb, spec_sort).to_vec();
    for (param, _) in &params {
        let Some(vid) = type_param_global_var(kb, *param) else {
            continue;
        };
        if written.iter().any(|k| type_param_vid_in_sort(kb, spec_sort, *k) == Some(vid)) {
            continue;
        }
        let Some(per_call) = spec_param_binding(kb, subst, vid) else {
            continue;
        };
        if type_is_ground(kb, &per_call) && !is_type_param_view(kb, &per_call) {
            return Some((*param, per_call));
        }
    }
    None
}

/// WI-613 / WI-829 — the σ verdict for a coarse-covering `entry` against the
/// per-call substitution, computed in ONE pass over its constraining bindings
/// (each pair judged by [`sigma_pair_verdict`], which owns the mixed / concrete /
/// compound rules). The three states drive the two same-spec DIRECT
/// attribution decisions:
///   * `Precise` — ≥1 constraining pair, ALL σ-precise: the entry pins the SAME
///     element the call has, so among several covers it is the WI-613 tie-break
///     winner (the [`find_requires_slot`] / [`find_requires_location`] survivor
///     pick, via [`pick_precise`]).
///   * `Refutes` — ≥1 constraining pair is two different types: a shallow-vs-deep
///     compound, an arrow or a tuple that differs in a part. WI-829 treats it as
///     NO cover, so the caller constructs the call's own dictionary instead of
///     reading the frame's.
///   * `Vacuous` — nothing said either way: no constraining binding (a bindingless
///     `requires Paintable`, or all-non-constraining), or a pair that differs only
///     where a part is not determined yet ([`part_verdict`]). Neither a precise
///     disambiguator NOR a refusal, so a vacuous sole cover still defers. A
///     structural non-match (`None` pairs) can't reach a covering entry, but maps
///     here too.
/// Mirrors [`entries_cover`]'s σ mode (the entry-vs-entry forwarding analog, which
/// takes `Precise` alone) but reads the per-call element from the substitution.
pub(super) fn entry_sigma_verdict(
    kb: &mut KnowledgeBase,
    ctx: &SigmaCtx,
    spec_sort: Symbol,
    spec_qn: &str,
    entry: &RequiresEntry,
) -> SigmaVerdict {
    let Some(pairs) = entry_type_param_bindings(kb, ctx.subst, spec_sort, spec_qn, entry) else {
        return SigmaVerdict::Vacuous;
    };
    if pairs.is_empty() {
        return SigmaVerdict::Vacuous;
    }
    let mut whole = SigmaVerdict::Precise;
    for (pc, ev) in &pairs {
        whole = whole.and(|| sigma_pair_verdict(kb, ctx, pc, ev));
    }
    whole
}

/// WI-239 — locate the spec a deferred call needs within `sort_sym`'s
/// `requires` **tree** (substitution-composed). Pre-order DFS; returns
/// the path of child indices to the first node whose entry matches
/// `subst` at `spec_sort`, or `None` if unreachable. The path is always
/// non-empty on `Some`: its head is the DIRECT (frame-slot) index, and
/// any tail indices are the `requirement_at_sort` projection path into
/// that direct requirement's bundled value (empty tail = the spec *is*
/// the direct requirement).
///
/// Reproduces — on the DIRECT chain plus its tree — the reachability the
/// pre-WI-239 flat `requires_chain` gave `find_requires_slot` for free
/// (the flat chain spliced transitive entries inline as top-level slots).
/// Under the tree-native ABI a transitive entry is no longer a frame
/// slot, so the typer's classification consults this to recover the
/// `(slot, proj_path)` encoding for `CallClass::DeferToRequirement`.
///
/// WI-613: when MORE THAN ONE node covers the call — a sort with two `requires`
/// of the SAME spec over distinct element params — first-match (pre-order) reads
/// the wrong requirement. `disambig` (the σ context) prefers a σ-precise covering
/// node — one whose element shares a σ-class with the per-call value — via the
/// shared [`pick_precise`] policy (first σ-precise, else first pre-order match). A
/// `None` `disambig`, or no σ-precise node, keeps the first pre-order match.
pub fn find_requires_location(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    sort_sym: Symbol,
    disambig: Option<&SigmaCtx>,
) -> Option<SmallVec<[usize; 2]>> {
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let tree = requires_tree(kb, sort_sym);
    let mut path: SmallVec<[usize; 2]> = SmallVec::new();
    // Each coarse cover paired with its σ verdict (`Vacuous` with no σ context).
    let mut matches: Vec<(SmallVec<[usize; 2]>, SigmaVerdict)> = Vec::new();
    collect_requires_matches(
        kb,
        subst,
        disambig,
        spec_sort,
        &spec_qn,
        &tree,
        &mut path,
        &mut matches,
    );
    // WI-829: drop `Refutes` covers (a cover the coarse rule admits and σ tells
    // from the call is NO cover), then pick among the survivors — the same
    // "σ-disagreement is not a cover" rule the forwarding dual (`entries_cover`)
    // applies at every arity, and the flat-chain [`find_requires_slot`] mirrors.
    // A sole survivor is returned; zero survivors refuse (→ construct the deeper
    // dict); ≥2 keep the WI-613 soft `pick_precise` tie-break (first σ-precise,
    // else first). A vacuous / σ-agreeing cover survives; no σ context ⇒ all
    // `Vacuous` ⇒ nothing refutes, none is precise ⇒ the first pre-order match.
    let survivors: SmallVec<[usize; 2]> = (0..matches.len())
        .filter(|&i| matches[i].1 != SigmaVerdict::Refutes)
        .collect();
    pick_precise(&survivors, |i| matches[i].1 == SigmaVerdict::Precise)
        .map(|i| matches[i].0.clone())
}

/// WI-1091 — classify a body call onto the enclosing OPERATION's own `requires` slot,
/// when its chain has one. `true` iff it did.
///
/// THE ONE PLACE the op-scoped deferral is decided, shared by the three dispatch
/// outcomes that can reach it: `Ambiguous` (nothing else can answer — WI-822's
/// original and only caller) and the two arms where [`op_requires_covers`] LICENSES
/// the call (`NoCandidates`, `NoMatch`). WI-822 wired only the first, on the measured
/// grounds that value-direction already served the rest; WI-1091 widened it because
/// being served by value-direction is exactly what makes a call-site SELECTION
/// unreachable — value-directed dispatch never sees `selections`, so WI-841 had to
/// REFUSE `probe[Monoid = AddM](2, 3)` rather than let it compute `AnyM`'s 99. The
/// slot's supply DOES honour the bracket ([`build_op_scoped_dicts`] threads `selected`
/// into [`build_dep_projection`]), so reading it is what makes the pin land.
///
/// A PIN AT THIS CALL still outranks the forward (058 §4.1 tier 1, the same gate the
/// three sort-level defer sites keep): deferring says "the enclosing frame answers
/// this", and an explicit witness on THIS call says otherwise.
pub(super) fn defer_to_op_scoped_slot(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    subst: &Substitution,
    spec_sort: Symbol,
    fn_sym: Symbol,
    op_short_sym: Symbol,
    pinned_spec: bool,
) -> bool {
    let Some(class) =
        op_scoped_defer_class(kb, env, subst, spec_sort, fn_sym, op_short_sym, pinned_spec)
    else {
        return false;
    };
    classify(kb, occ, class);
    true
}

/// [`defer_to_op_scoped_slot`]'s deferral, not yet recorded on the call.
fn op_scoped_defer_class(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    spec_sort: Symbol,
    fn_sym: Symbol,
    op_short_sym: Symbol,
    pinned_spec: bool,
) -> Option<CallClass> {
    if pinned_spec {
        return None;
    }
    let sigma_ctx = SigmaCtx {
        subst,
        param_rigids: env.param_rigids(),
    };
    let chain = env.enclosing_frame_chain().clone();
    let (slot, proj_path) =
        op_scoped_defer_location(kb, subst, spec_sort, &chain, Some(&sigma_ctx))?;
    Some(deferral_to_frame_slot(
        kb,
        env,
        &chain,
        fn_sym,
        op_short_sym,
        slot,
        proj_path,
    ))
}

/// A body call of the spec operation `fn_sym` deferred to slot `slot` of the frame `chain`,
/// read at `proj_path` beneath it. A slot an operation or its sort declares is read by its
/// place in that operation's chain (`DeferToRequirement`); a lambda's own (proposal 073 §2,
/// [`DictChain::local_name_at`]), which no operation's chain holds, by its name, as the
/// dictionary `var_ref(name)` is where the call runs (`DeferToDictionary`).
fn deferral_to_frame_slot(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    chain: &DictChain,
    fn_sym: Symbol,
    op_short_sym: Symbol,
    slot: usize,
    proj_path: SmallVec<[usize; 2]>,
) -> CallClass {
    if let Some(name) = chain.local_name_at(slot) {
        let syms = ProjectionSyms::resolve(kb)
            .expect("a lambda's instance slot is named only where `anthill.reflect` is loaded");
        let mut dict = build_req_var_ref(kb, &syms, name);
        for k in proj_path {
            dict = build_req_at_sort(kb, &syms, dict, k);
        }
        return CallClass::DeferToDictionary {
            spec_op_sym: fn_sym,
            op_short_sym,
            dict,
        };
    }
    CallClass::DeferToRequirement {
        spec_op_sym: fn_sym,
        op_short_sym,
        resolved_spec: chain.entries()[slot].clone(),
        slot,
        proj_path,
        enclosing_sort: env.enclosing_sort(),
        enclosing_op: env.enclosing_op(),
    }
}

/// The deferral of a body call of the spec operation `fn_sym` to a requirement of the
/// enclosing frame, not yet recorded on the call: the sort's `requires` tree first
/// (WI-239, [`find_requires_location`]), then the operation's own (WI-1091,
/// [`op_scoped_defer_class`]). `None` when neither covers the call at `subst`, or the
/// call pins the spec (058 §4.1 tier 1: a pin outranks the forward).
///
/// A class and not a verdict on the call, because the one place the call's element is
/// not known yet — a lambda's unannotated parameter — asks it again at every use of the
/// lambda ([`WalkSolutions::hold_requirement_cover`]).
pub(super) fn requirement_defer_class(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    spec_sort: Symbol,
    fn_sym: Symbol,
    op_short_sym: Symbol,
    pinned_spec: bool,
) -> Option<CallClass> {
    let enclosing_sort = env.enclosing_sort();
    if !pinned_spec && !env.enclosing_requires().is_empty() {
        let sigma_ctx = SigmaCtx {
            subst,
            param_rigids: env.param_rigids(),
        };
        if let Some(path) = enclosing_sort
            .and_then(|encl| find_requires_location(kb, subst, spec_sort, encl, Some(&sigma_ctx)))
        {
            // `path` is non-empty on `Some`. Head = direct frame slot; tail = projection
            // path into its bundled value.
            let slot = path[0];
            // WI-232: the matched direct-require entry rides on the class, so
            // req_insertion::run can read it without re-indexing.
            return Some(CallClass::DeferToRequirement {
                spec_op_sym: fn_sym,
                op_short_sym,
                resolved_spec: env.enclosing_requires()[slot].clone(),
                slot,
                proj_path: path[1..].iter().copied().collect(),
                enclosing_sort,
                enclosing_op: env.enclosing_op(),
            });
        }
    }
    op_scoped_defer_class(kb, env, subst, spec_sort, fn_sym, op_short_sym, pinned_spec)
}

/// WI-20261013-50ZMN — a body's call of the spec operation `fn_sym`, READ FROM THE
/// ENCLOSING FRAME BY NAME: `Mon.combine[Mon = Plus](a, b)` — which `Plus.combine(a, b)`
/// is — where the declaration the call is written in states `requires Plus: Mon[T]`.
/// `true` iff the call named a requirement and is classified to read it.
///
/// THE READ BY THE GOAL CANNOT REACH ONE OF TWO. The locating walks below
/// ([`find_requires_location`], [`op_scoped_defer_location`]) ask which entry of the
/// frame covers the call's goal, and a declaration that states `requires Plus: Mon[T]`
/// and `requires Times: Mon[T]` has two that cover `Mon[T = T]` alike: MEASURED before
/// the two were two entries, the body `Mon.combine(Mon.combine(a, b), c)` ran every
/// call through the one dictionary there was. So a call that names its requirement is
/// classified here, at the entry that carries the name
/// ([`enclosing_requirement_index`]), and never reaches a walk.
///
/// THE NAME SAYS WHICH REQUIREMENT, NOT THAT IT FITS. The entry is held to the call's
/// bindings by the cover the walks ask ([`entry_matches_subst`], and no σ refusal): a
/// call at `Int64` under `requires Plus: Mon[T]` is not `Plus`'s, as it is not the
/// goal-read's (WI-414).
///
/// AND A CALL THAT NAMES NONE, where two requirements told apart by their names alone
/// both answer it, is refused ([`TypeError::RequirementReadTie`]) — the first written is
/// an answer by the order of two lines. Only such a pair
/// ([`named_apart_at_one_goal`]): two requirements at two bindings keep the walks'
/// reading, the σ-precise one first.
///
/// A REQUIREMENT ANSWERS A CALL IT COVERS, OR THAT ITS DICTIONARY HOLDS A COVER FOR:
/// under `requires A: Ord[T]` and `requires B: Ord[T]`, `WeakOrd.compare(x, y)` is in
/// neither entry and in the chain of both (`Ord` provides `WeakOrd`), and the walks
/// would descend the first. So the frame is read as the walks read it — each entry over
/// the chain of the sort it requires ([`frame_tree`], [`collect_requires_matches`]) —
/// and a name locates the call beneath its own entry. The pair compared is the two
/// ENTRIES OF THE FRAME, the sort's and the operation's own together; two such
/// requirements beneath ONE entry — a pair in the chain of a sort the frame requires —
/// are not looked for here.
///
/// A WITNESS the call selected outranks all of it (058 §3.2 tier 1), as it outranks the
/// walks: `Mon.combine[Mon = Sum](a, b)` reads no requirement at all.
pub(super) fn read_requirement_by_name(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    subst: &Substitution,
    spec_sort: Symbol,
    fn_sym: Symbol,
    selections: &[InstanceSelection],
    span: Option<Span>,
) -> Result<bool, TypeError> {
    // Asked at every call of a spec operation, and nearly every one leaves here: it
    // names no requirement, and its frame holds no two under two names that state one.
    let named = enclosing_selection_for(kb, selections, spec_sort);
    if named.is_none() {
        let entries = env.enclosing_frame_chain().entries();
        let unpinned = pinned_witness_for(kb, selections, spec_sort).is_none();
        let named_tie = names_two_requirements(entries)
            && unpinned
            && entries.iter().enumerate().any(|(i, a)| {
                entries[i + 1..]
                    .iter()
                    .any(|b| named_apart_at_one_goal(kb, a, b))
            });
        // Two with no name that reach the spec (the user, 2026-11-19): `requires Conv[A = T,
        // B = Int64]` beside `requires Conv[A = T, B = Bool]`.
        let unnamed_pair = unpinned
            && entries
                .iter()
                .filter(|e| {
                    e.binder.is_none()
                        && (same_sort_canonical(kb, e.required_sort, spec_sort)
                            || transitive_required_sorts(kb, e.required_sort)
                                .iter()
                                .any(|s| same_sort_canonical(kb, *s, spec_sort)))
                })
                .nth(1)
                .is_some();
        let may_tie = named_tie || unnamed_pair;
        if !may_tie {
            return Ok(false);
        }
    }
    let chain = env.enclosing_frame_chain().clone();
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let sigma_ctx = SigmaCtx {
        subst,
        param_rigids: env.param_rigids(),
    };
    // Where the frame answers the call, as the walks find it: each a path whose head is
    // the frame's entry, with its σ verdict, a refuted cover left out.
    let nodes = frame_tree(kb, &chain);
    let mut found: Vec<(SmallVec<[usize; 2]>, SigmaVerdict)> = Vec::new();
    collect_requires_matches(
        kb,
        subst,
        Some(&sigma_ctx),
        spec_sort,
        &spec_qn,
        &nodes,
        &mut SmallVec::new(),
        &mut found,
    );
    found.retain(|(_, verdict)| *verdict != SigmaVerdict::Refutes);
    let Some(binder) = named else {
        // What the walks would choose among: the σ-precise answers where there are any.
        let precise = found.iter().any(|(_, v)| *v == SigmaVerdict::Precise);
        let pool: SmallVec<[usize; 2]> = found
            .iter()
            .filter(|(_, v)| !precise || *v == SigmaVerdict::Precise)
            .map(|(path, _)| path[0])
            .collect();
        for (n, &i) in pool.iter().enumerate() {
            for &j in &pool[n + 1..] {
                if let (true, Some(first), Some(second)) = (
                    i != j && named_apart_at_one_goal(kb, &chain[i], &chain[j]),
                    chain[i].binder,
                    chain[j].binder,
                ) {
                    // The two require one sort ([`named_apart_at_one_goal`]), so what
                    // one name reaches the other does.
                    let member = short_name_of(kb.qualified_name_of(fn_sym)).to_string();
                    let by_name = crate::kb::load::operation_through_requirement_name(
                        kb,
                        chain[i].required_sort,
                        &member,
                    ) == Some(fn_sym);
                    return Err(TypeError::RequirementReadTie {
                        span,
                        op: fn_sym,
                        spec: spec_sort,
                        first,
                        second,
                        by_name,
                    });
                }
            }
        }
        // Two with no name the call reaches at two instances of the spec it does not tell apart
        // (`Conv.conv(x)` under `Conv[A = T, B = Int64]` and `Conv[A = T, B = Bool]`): read from
        // neither, as two names are not. Two at one instance, or one restating a named line, are
        // one requirement (§5.2), and a call whose own element tells two apart reaches one.
        let unnamed: Vec<RequiresEntry> = found
            .iter()
            .filter(|(path, v)| (!precise || *v == SigmaVerdict::Precise) && chain[path[0]].binder.is_none())
            .filter_map(|(path, _)| node_at(&nodes, path).map(|n| n.entry.clone()))
            .collect();
        for (n, a) in unnamed.iter().enumerate() {
            for b in &unnamed[n + 1..] {
                // The two entries one dictionary PARAMETER lends — at its members and at the
                // types its type writes (`d: Additive[T = U]` is `Additive[T = d.T]` and
                // `Additive[T = U]`, proposal 074 stage 9) — are one dictionary, the one it is
                // handed: no tie (proposal 074 stage 8, G2). MEASURED before: `zero[U](d:
                // Additive[T = U]) -> U = let z = Additive.zero() …` was refused, "two
                // requirements … both cover, `Additive[T = d.T]` and `Additive[T = U]`".
                if matches!(
                    (&a.supply, &b.supply),
                    (SupplySource::Instance { param: p }, SupplySource::Instance { param: q }) if p == q
                ) {
                    continue;
                }
                let apart = requirement_bindings_apart(kb, spec_sort, &a.spec, &b.spec);
                if apart.is_empty() {
                    continue;
                }
                return Err(TypeError::UnnamedRequirementTie {
                    span,
                    op: fn_sym,
                    spec: spec_sort,
                    first: render_requires_entry(kb, a),
                    second: render_requires_entry(kb, b),
                    apart,
                });
            }
        }
        return Ok(false);
    };
    let slot = enclosing_requirement_index(&chain, binder);
    let beneath: SmallVec<[usize; 2]> = (0..found.len())
        .filter(|&m| Some(found[m].0[0]) == slot)
        .collect();
    let Some(at) = pick_precise(&beneath, |m| found[m].1 == SigmaVerdict::Precise) else {
        return Err(TypeError::NamedRequirementNotAtCall {
            span,
            op: fn_sym,
            spec: spec_sort,
            binder,
            held: slot.map(|slot| render_requires_entry(kb, &chain[slot])),
        });
    };
    let path = &found[at].0;
    let op_short_sym = {
        let op_qn = kb.qualified_name_of(fn_sym).to_string();
        kb.intern(short_name_of(&op_qn))
    };
    let class = deferral_to_frame_slot(
        kb,
        env,
        &chain,
        fn_sym,
        op_short_sym,
        path[0],
        path[1..].iter().copied().collect(),
    );
    classify(kb, occ, class);
    Ok(true)
}

/// The parameters of `spec` (by local name) two of its requirements, `a` and `b`, bind to two
/// types. Empty where they are one instance, however each is spelled, and where one leaves a
/// parameter out that the other binds: an omitted binding restricts nothing.
pub(super) fn requirement_bindings_apart(kb: &KnowledgeBase, spec: Symbol, a: &Value, b: &Value) -> Vec<String> {
    sort_type_params_as_pairs(kb, kb.canonical_sort_sym(spec))
        .iter()
        .map(|(p, _)| kb.local_name_of(*p).to_owned())
        .filter(|name| match (spec_binding_value(kb, a, name), spec_binding_value(kb, b, name)) {
            (Some(x), Some(y)) => !views_structurally_equal(kb, &x, &y),
            _ => false,
        })
        .collect()
}

/// The node of `nodes` at `path`, a path [`collect_requires_matches`] reports.
fn node_at<'a>(nodes: &'a [RequiresNode], path: &[usize]) -> Option<&'a RequiresNode> {
    let (first, rest) = path.split_first()?;
    let mut node = nodes.get(*first)?;
    for &k in rest {
        node = node.sub_requires.get(k)?;
    }
    Some(node)
}

/// WI-20261013-50ZMN — a frame's entries, each over the chain of the sort it requires:
/// the tree [`requires_tree`] gives a sort's own requirements, built for the WHOLE
/// frame — the sort's half and the operation's own alike ([`op_scoped_defer_location`]
/// builds the second half so). A path into it is `[frame slot, projection…]`, the
/// coordinates [`CallClass::DeferToRequirement`] reads a dictionary by.
fn frame_tree(kb: &mut KnowledgeBase, chain: &DictChain) -> Vec<RequiresNode> {
    chain
        .entries()
        .iter()
        .map(|entry| requires_node(kb, entry))
        .collect()
}

/// WI-20260919-H20YY — ROUTE A DEFAULTED SPEC MEMBER THROUGH THE SAME SLOT A BODY-LESS
/// ONE TAKES, when the call names no carrier of its own. `true` iff it did.
///
/// THE DEFECT, measured on the R541X delivery commit (c3fe68ab):
///
/// ```text
/// sort TypeTerm { sort T = ?  operation valueOf() -> Type = T }        -- a DEFAULT body
/// sort Box { sort V = ?  entity box(v: V)  provides TypeTerm[T = Box[V = V]]
///            operation valueOf() -> Type = Option[T = V] }             -- Box's OVERRIDE
/// operation tagOfP[P](x: P) -> Type requires TypeTerm[T = P] = TypeTerm.valueOf()
/// tagOfP(box(boom("x")))   -- answered `Box(V: Boom)`, the DEFAULT's `T`
/// ```
///
/// It LOADED CLEAN and answered the spec's default, never the provider's override, with
/// no diagnostic. CONTROL, measured at the same time: the identical member made BODY-LESS
/// DOES dispatch to the provider through the slot (R541X's (C) fixtures,
/// `TypeTermB.valueOfB`). One declaration, two meanings, decided by whether the spec op
/// happens to carry a default body — which is WI-20260917-NR6FJ DEFECT B's sentence
/// verbatim, one binding-shape over. Since 2026-10-17 the call names that instance in its
/// bracket (`TypeTerm.valueOf[T = P]()`) and a clause in scope only supplies its evidence:
/// a concrete one is a carrier the call binds ([`carrier_the_call_binds`]), and over a type
/// PARAMETER, which pins no static carrier, the slot this route defers to.
///
/// WHY A DEFERRAL AND NOT A CARRIER. Over `requires TypeTerm[T = P]` there is no carrier
/// to name at load: which provider `P` stands for is settled per call, and the evidence
/// that settles it is the dictionary the caller already passes. So the repair is the
/// dictionary-passing reading 058 gives a spec op — classify
/// [`CallClass::DeferToRequirement`] and let eval walk the slot — and NOT a static pin.
/// Eval's `dispatch_via_sort_ops_table` then asks [`resolve_op_target`] for the
/// dictionary's own member: the provider's override when it has one, and `fn_sym` ITSELF
/// when it does not, which runs the spec's default body exactly as before. That
/// fall-through is what keeps a provider WITHOUT an override on the default — defaults
/// fill GAPS, they do not SHADOW (WI-444's rule, read from the other end).
///
/// THE TWO ROUTES ARE THE BODY-LESS BLOCK'S, IN ITS ORDER, and calling them here is the
/// whole change: the sort-level [`find_requires_location`] pre-check (WI-239) first, then
/// the operation's own [`defer_to_op_scoped_slot`] (WI-822/1091) as its fallback. Both are
/// needed and neither subsumes the other — MEASURED: `tagOfP` is a FREE operation, so
/// `enclosing_sort` is `None` and only the op-scoped route can serve it, while
/// `SHold.f()`'s sort-level `requires TypeTerm[T = E]` is reached only by the first.
///
/// A PIN AT THIS CALL STILL OUTRANKS THE FORWARD — 058 §4.1 tier 1, the same
/// `pinned_witness_for` gate all three sort-level defer sites keep. Deferring says "the
/// enclosing frame answers this"; an explicit witness on THIS call says otherwise.
///
/// GATED ON [`call_names_no_carrier`], which is the one clause a reader will try to drop
/// since the enclosing block already failed to pin a carrier. Failing to pin is NOT the
/// same question: [`statically_pinned_carrier`] answers `None` both for a call that names
/// no carrier at all and for one whose carrier ARGUMENT is merely abstract here, and the
/// second owes the instance at its argument's type (proposal 073 §6.2), which a slot at
/// another type is not. Deferring those to the slot is precisely the wrong answer NR6FJ
/// measured — `viaop[U](x: U) requires Desc[T = Rich] = Desc.describe(x)` computing
/// `Rich`'s 7 for a `plain()` — so the gate is shared with that route rather than
/// re-derived here.
pub(super) fn defaulted_call_defer_class(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    spec_sort: Symbol,
    fn_sym: Symbol,
    op_short_sym: Symbol,
    selections: &[InstanceSelection],
    carrier_licensed: bool,
) -> Option<CallClass> {
    // WI-841 tier 1 — A PIN AT THIS CALL OUTRANKS THE FORWARD, the same gate all three
    // sort-level defer sites keep. Not an early return: it is the gate on the SORT half
    // below and is handed to the op half, which asks it in its own words, so the two
    // halves refuse a pinned call for one reason rather than two.
    let pinned_spec = pinned_witness_for(kb, selections, spec_sort).is_some();
    // FOR A RECEIVER-LESS CALL: THE CALL NAMES THE INSTANCE, OR NOTHING IS DIRECTED. A clause
    // in scope is found by the σ-precise walks below at the instance the call's bracket or
    // expected type fixes (`Stamp.stamp[T = B]()` beside `requires Stamp[T = A], Stamp[T =
    // B]` takes the second); a call that fixes nothing was refused already
    // ([`receiver_less_call_names_no_instance`]), and where that refusal does not run — a rule
    // body — the walks' soft first-match tie-break is not let pick a clause for it.
    // DF0TS: a clause at this receiver's rigid carrier is instance-precise evidence too.
    if !carrier_licensed && !call_fixes_a_sort_param(kb, subst, spec_sort) {
        return None;
    }
    requirement_defer_class(kb, env, subst, spec_sort, fn_sym, op_short_sym, pinned_spec)
}

/// WI-822 LEG 1 — the frame slot of the enclosing OPERATION's OWN `requires` chain
/// that answers `spec_sort` at this call's bindings, as `(slot, proj_path)` in the
/// COMPOSED chain's numbering (`chain.sort_len()` is added, so the answer indexes the
/// same list [`CallClass::DeferToRequirement::slot`] does).
///
/// THE ONE READER OF THE OP HALF, reached through [`op_scoped_defer_class`].
///
/// WI-822 called it from the `Ambiguous` arm ALONE — the route where nothing else can
/// answer: a spec op with NO receiver argument (`zero() -> T`), whose providers tie
/// with nothing to break the tie, since §4.4 check 3 refuses an explicit
/// `[Zeroable = Pebble]` over concrete providers. That was a LOAD REFUSAL while the
/// sort-level twin of the same program loaded and was right.
///
/// WI-1091 WIDENED IT to the two licensing arms as well, and the widening is what
/// makes a call-site SELECTION reach an op-scoped slot at all. It cost four routes a
/// supply they had never needed — see [`defer_to_op_scoped_slot`] and the ticket.
///
/// Reuses [`collect_requires_matches`] over a tree built from the op's own entries,
/// so a TRANSITIVE op-scoped requirement (`requires Ord[T]` answering an `Eq` call)
/// is located with its `requirement_at_sort` projection path exactly as the sort
/// half's is — one walk, one σ policy, one tie-break.
pub(super) fn op_scoped_defer_location(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    spec_sort: Symbol,
    chain: &DictChain,
    disambig: Option<&SigmaCtx>,
) -> Option<(usize, SmallVec<[usize; 2]>)> {
    let op_entries = chain.op_entries();
    if op_entries.is_empty() {
        return None;
    }
    // The op half AS A TREE: each entry, then the required spec's own chain beneath
    // it — the same `build_requires_tree` descent `requires_tree` does for a sort's
    // direct entries, seeded from the entry's own bindings.
    let nodes: Vec<RequiresNode> = op_entries
        .iter()
        .map(|entry| requires_node(kb, entry))
        .collect();
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    let mut path: SmallVec<[usize; 2]> = SmallVec::new();
    let mut matches: Vec<(SmallVec<[usize; 2]>, SigmaVerdict)> = Vec::new();
    collect_requires_matches(
        kb,
        subst,
        disambig,
        spec_sort,
        &spec_qn,
        &nodes,
        &mut path,
        &mut matches,
    );
    let survivors: SmallVec<[usize; 2]> = (0..matches.len())
        .filter(|&i| matches[i].1 != SigmaVerdict::Refutes)
        .collect();
    let winner = pick_precise(&survivors, |i| matches[i].1 == SigmaVerdict::Precise)?;
    let found = &matches[winner].0;
    Some((
        chain.sort_len() + found[0],
        found[1..].iter().copied().collect(),
    ))
}

/// WI-239 / WI-613 / WI-829 — pre-order DFS collector for
/// [`find_requires_location`]. Pushes each node's index onto `path`, and for
/// every node whose entry `entry_matches_subst` (the coarse cover) records
/// `(path, σ_verdict)`. Preserves the original DFS short-circuit: a matching
/// entry does NOT descend into its own `sub_requires` (the entry IS the target;
/// its sub-requires are the required spec's OWN transitive requires — a different
/// spec). The [`SigmaVerdict`] is computed only when a σ context is present (else
/// `Vacuous`), so with none nothing refutes and the caller falls back to the
/// first pre-order match. `nodes` comes from the substitution-composed
/// `requires_tree`, so it does not alias `kb`.
fn collect_requires_matches(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    disambig: Option<&SigmaCtx>,
    spec_sort: Symbol,
    spec_qn: &str,
    nodes: &[RequiresNode],
    path: &mut SmallVec<[usize; 2]>,
    out: &mut Vec<(SmallVec<[usize; 2]>, SigmaVerdict)>,
) {
    for (i, node) in nodes.iter().enumerate() {
        path.push(i);
        if entry_matches_subst(kb, subst, spec_sort, spec_qn, &node.entry) {
            let verdict = disambig.map_or(SigmaVerdict::Vacuous, |ctx| {
                entry_sigma_verdict(kb, ctx, spec_sort, spec_qn, &node.entry)
            });
            out.push((path.clone(), verdict));
        } else {
            collect_requires_matches(
                kb,
                subst,
                disambig,
                spec_sort,
                spec_qn,
                &node.sub_requires,
                path,
                out,
            );
        }
        path.pop();
    }
}

/// Proposal 074 stage 3 — a call of a body-less operation of a sort with a dictionary and no
/// parameter (`Ticker.now()`) that nothing in scope hands a provider of the sort — no parameter
/// typed at it, no `requires` of it — and whose bracket names none: its provider is chosen at
/// load, as any provider at one type is (the one provider with no conditions, else the
/// default), and the call runs through that provider (`CallClass::DeferToDictionary`, the
/// dictionary built at load). `Ok(None)` for any other call, and for a module — a sort nothing
/// provides — whose own operation the call runs as it always did.
///
/// Refused where no provider is chosen — two and no default — naming the providers and the
/// bracket that names one, `Ticker.now[Ticker = P]()`.
pub(super) fn parameterless_provider_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    spec_sort: Symbol,
    fn_sym: Symbol,
    op_short_sym: Symbol,
    span: Option<Span>,
) -> Result<Option<CallClass>, TypeError> {
    let spec = kb.canonical_sort_sym(spec_sort);
    if !is_parameterless_dictionary_sort(kb, spec) || provides_rows_of_spec(kb, spec).next().is_none() {
        return Ok(None);
    }
    // A member of a sort with values of its own that provides the spec runs at the instance it
    // was entered with (`Mid.other(m: Self) = Sp.name()`, kernel-language §5.2): that instance's
    // member, which the dispatch below takes.
    if env.enclosing_sort().is_some_and(|enclosing| {
        sort_class(kb, enclosing) == SortClass::OwnValues && entered_at_an_instance_of(kb, env, spec)
    }) {
        return Ok(None);
    }
    let Some(syms) = ProjectionSyms::resolve(kb) else {
        return Err(TypeError::DictionaryCannotAnswer {
            span,
            op: fn_sym,
            detail: "no dictionary can be built in this knowledge base: it holds no `anthill.reflect`"
                .into(),
        });
    };
    let chain = env.enclosing_frame_chain().clone();
    let goal = SortGoal {
        spec_sort: spec,
        bindings: SmallVec::new(),
        carrier: None,
        left_open: SmallVec::new(),
    };
    let scope = ResolutionScope {
        available_requires: chain.entries(),
        sigma: None,
        pin: None,
        sub_goal_requires: &[],
    };
    match resolve_with_rung(kb, &goal, &scope, DefaultRung::Consult) {
        ResolutionResult::Resolved(tree) => {
            // WI-20261216-P0R3N — a provider giving an operation of the spec no single
            // implementation builds no dictionary: refused here, naming the operation.
            if let Some((op, tie)) = instance_supplier_tie(kb, &tree) {
                let dep = kb.qualified_name_of(spec).to_string();
                return Err(tie.type_error(op, span, Some(dep)));
            }
            let dict = emit_tree_as_projection(kb, &chain, &tree, &syms).ok_or_else(|| {
                TypeError::DictionaryCannotAnswer {
                    span,
                    op: fn_sym,
                    detail: format!(
                        "the provider of `{}` chosen for it has no dictionary this scope can build",
                        kb.qualified_name_of(spec)
                    ),
                }
            })?;
            Ok(Some(CallClass::DeferToDictionary {
                spec_op_sym: fn_sym,
                op_short_sym,
                dict,
            }))
        }
        failure => {
            let spec_short = short_name_of(kb.qualified_name_of(spec)).to_string();
            let member = short_name_of(kb.qualified_name_of(fn_sym)).to_string();
            Err(TypeError::DictionaryCannotAnswer {
                span,
                op: fn_sym,
                detail: format!(
                    "{}; name the provider in the call's bracket, \
                     `{spec_short}.{member}[{spec_short} = …](…)`, or hand it one",
                    describe_resolution_failure(kb, &failure)
                ),
            })
        }
    }
}

/// Proposal 074 stage 3 (§2, "Which dictionary a call uses") — a call of an operation of a sort
/// with a dictionary and no parameter is refused where the operation is handed two providers of
/// that sort, two parameters typed at it or a parameter and a clause (`stamps(a: Ticker, b:
/// Ticker) = Ticker.now()`): nothing in the call says which, and the first written answering is
/// the scope-directed choice §8.7 rejects. The way out is a helper handed one (`nowOf(c:
/// Ticker) = Ticker.now()`) or a bracket naming the provider.
pub(super) fn handed_providers_tie(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    spec_sort: Symbol,
    fn_sym: Symbol,
    span: Option<Span>,
) -> Result<(), TypeError> {
    match handed_dictionaries_at_call(kb, env, subst, spec_sort) {
        None => Ok(()),
        Some((first, second)) => Err(TypeError::HandedProvidersTie {
            span,
            op: fn_sym,
            spec: kb.canonical_sort_sym(spec_sort),
            first,
            second,
        }),
    }
}

/// Proposal 074 stage 9 (WI-20261113-0FTHQ; kernel-language §8.2, "Which dictionary a call
/// uses") — the first two dictionaries the operation is handed that answer a call of an
/// operation of `spec_sort` at the call's bindings `subst`, described, where one of them at
/// least is handed — a parameter typed at the sort, or a lambda's binder — and the other a
/// second such or a clause in scope; `None` otherwise. For a sort with no parameter it is
/// stage 3's count ([`handed_providers_pair`]), which needs no bindings.
///
/// THE PARAMETERS ARE READ OFF THE SIGNATURE, one at a time ([`param_instance_entries`]), and
/// the clauses and a lambda's binders off the frame: the chain keeps one entry per spec, so two
/// parameters of one type are one entry there, and the call read the first in silence —
/// MEASURED before the stage, `two(a: Tag[T = Leaf], b: Tag[T = Leaf]) = Tag.tag(leaf(k: 0))`
/// answered `a`'s. An entry answers the call where the call's own walk would take it
/// ([`collect_requires_matches`], a precise match), through its chain as well: `o: Strict[T =
/// Big]` answers `Cmp.cmp` through `Strict provides Cmp[T = T]`.
///
/// TWO CLAUSES ARE NOT THIS COUNT'S: a call two clauses answer is WI-20261013-50ZMN's
/// ([`read_requirement_by_name`]), and a clause and its own refinement (`requires Ord[T = X],
/// WeakOrd[T = X]`) are no two dictionaries the operation is handed.
pub(super) fn handed_dictionaries_at_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    spec_sort: Symbol,
) -> Option<(String, String)> {
    let chain = env.enclosing_frame_chain().clone();
    let caller_op = env.enclosing_op();
    let spec = kb.canonical_sort_sym(spec_sort);
    if is_parameterless_dictionary_sort(kb, spec) {
        return handed_providers_pair(kb, &chain, caller_op, spec_sort);
    }
    let sigma_ctx = SigmaCtx {
        subst,
        param_rigids: env.param_rigids(),
    };
    let spec_qn = kb.qualified_name_of(spec_sort).to_string();
    handed_answering(kb, &chain, caller_op, |kb, entry| {
        let node = requires_node(kb, entry);
        let mut path: SmallVec<[usize; 2]> = SmallVec::new();
        let mut matches: Vec<(SmallVec<[usize; 2]>, SigmaVerdict)> = Vec::new();
        collect_requires_matches(
            kb,
            subst,
            Some(&sigma_ctx),
            spec_sort,
            &spec_qn,
            std::slice::from_ref(&node),
            &mut path,
            &mut matches,
        );
        matches.iter().any(|(_, v)| *v == SigmaVerdict::Precise)
    })
}

/// [`handed_dictionaries_at_call`] for a requirement `dep` of a CALLEE the frame `chain`
/// would answer (`f(d: Additive[T = Meters], …) = sum2(a, b)`, `sum2`'s `requires Additive[T
/// = X]` at `Meters`), under the call's σ `disambig`: an entry answers it as the forward
/// takes one, directly or through its chain ([`held_for`]). Without a σ — the diagnostic
/// path — nothing is counted for a sort with a parameter, the forward there being the coarse
/// first match.
pub(super) fn handed_dictionaries_for_dep(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    dep: &RequiresEntry,
    disambig: Option<&SigmaCtx>,
) -> Option<(String, String)> {
    let spec = kb.canonical_sort_sym(dep.required_sort);
    if is_parameterless_dictionary_sort(kb, spec) {
        return handed_providers_pair(kb, chain, chain.op, dep.required_sort);
    }
    let ctx = disambig?;
    handed_answering(kb, chain, chain.op, |kb, entry| held_for(kb, dep, entry, Some(ctx)).is_some())
}

/// The first two of what the frame `chain` of `caller_op` is handed and holds that `covers`
/// takes, described, where one at least is handed: the operation's parameters typed at a sort
/// with a dictionary, read off its signature one at a time (a parameter answers where one of
/// its entries does, [`param_instance_entries`]), then the frame's clauses and a lambda's
/// binders ([`handed_dictionaries_at_call`]).
fn handed_answering(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    caller_op: Option<Symbol>,
    mut covers: impl FnMut(&mut KnowledgeBase, &RequiresEntry) -> bool,
) -> Option<(String, String)> {
    // `(description, handed)`: a parameter or a binder is handed, a clause is not.
    let mut answering: Vec<(String, bool)> = Vec::new();
    let params: Vec<(Symbol, Value)> = caller_op
        .and_then(|op| crate::kb::op_info::lookup_operation_info(kb, op))
        .map(|rec| rec.params.clone())
        .unwrap_or_default();
    let mut op_params: Vec<Symbol> = Vec::new();
    for (p, ty) in params {
        let entries = caller_op
            .map(|op| param_instance_entries(kb, op, p, &ty))
            .unwrap_or_default();
        if entries.is_empty() {
            continue;
        }
        op_params.push(p);
        let mut answers = false;
        for entry in entries {
            let entry = normalize_op_requires_entry(kb, &entry);
            answers = answers || covers(kb, &entry);
        }
        if answers {
            answering.push((format!("the parameter `{}`", kb.local_name_of(p)), true));
        }
    }
    for entry in chain.entries().to_vec() {
        let described = match entry.supply {
            SupplySource::Instance { param } if op_params.contains(&param) => continue,
            SupplySource::Instance { param } => {
                (format!("the lambda's parameter `{}`", kb.local_name_of(param)), true)
            }
            // A named slot a parameter's carrier holds is the value's own choice, made where it
            // was built, and the argument's slot outranks a clause that covers its goal
            // (WI-1094): no dictionary the operation is handed, and not counted.
            SupplySource::FromParam { .. } => continue,
            SupplySource::Required | SupplySource::SelfSupplied => (
                format!("the clause `requires {}`", render_requires_entry(kb, &entry)),
                false,
            ),
            // A provision's slot condition (WI-20261130-C77F3), in the frame of a member of the
            // provision's `where` block: a condition the frame holds, as a clause is.
            SupplySource::SlotWitness { slot } => (
                format!(
                    "the condition `{}: {}`",
                    short_name_of(kb.local_name_of(slot)),
                    render_requires_entry(kb, &entry)
                ),
                false,
            ),
        };
        if covers(kb, &entry) {
            answering.push(described);
        }
    }
    if answering.len() < 2 || !answering.iter().any(|(_, handed)| *handed) {
        return None;
    }
    Some((answering[0].0.clone(), answering[1].0.clone()))
}

/// The first two providers of the sort with no parameter `spec_sort` that the frame `chain` of
/// `caller_op` is handed, described (`the parameter `a``, `the clause `requires Ticker``);
/// `None` where it is handed fewer, or the sort has a parameter.
pub(super) fn handed_providers_pair(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    caller_op: Option<Symbol>,
    spec_sort: Symbol,
) -> Option<(String, String)> {
    let spec = kb.canonical_sort_sym(spec_sort);
    if !is_parameterless_dictionary_sort(kb, spec) {
        return None;
    }
    // Counted off the operation's parameters and the frame's entries, not the entries alone:
    // the chain keeps one entry per spec it states (`op_requires_chain_rc`), and two parameters
    // at a sort with no parameter state it the same.
    let typed_at_spec = |kb: &KnowledgeBase, ty: &Value| match extract_type(kb, ty) {
        TypeExtractor::SortRef(s) | TypeExtractor::Parameterized { base: s, .. } => {
            same_sort_canonical(kb, s, spec)
        }
        _ => false,
    };
    let params: Vec<Symbol> = caller_op
        .and_then(|op| crate::kb::op_info::lookup_operation_info(kb, op))
        .map(|rec| {
            rec.params
                .iter()
                .filter(|(_, ty)| typed_at_spec(kb, ty))
                .map(|(p, _)| *p)
                .collect()
        })
        .unwrap_or_default();
    let mut handed: Vec<String> = params
        .iter()
        .map(|p| format!("the parameter `{}`", kb.local_name_of(*p)))
        .collect();
    for entry in chain.entries().to_vec() {
        if !same_sort_canonical(kb, entry.required_sort, spec) {
            continue;
        }
        match entry.supply {
            SupplySource::Instance { param } if params.contains(&param) => {}
            SupplySource::Instance { param } => {
                handed.push(format!("the parameter `{}`", kb.local_name_of(param)))
            }
            // WI-20261130-C77F3 — a provision's slot condition, in a `where` member's frame.
            SupplySource::SlotWitness { slot } => handed.push(format!(
                "the condition `{}: {}`",
                short_name_of(kb.local_name_of(slot)),
                kb.local_name_of(spec)
            )),
            SupplySource::Required | SupplySource::SelfSupplied | SupplySource::FromParam { .. } => handed.push(match entry.binder {
                Some(name) => format!(
                    "the clause `requires {}: {}`",
                    kb.local_name_of(name),
                    kb.local_name_of(spec)
                ),
                None => format!("the clause `requires {}`", kb.local_name_of(spec)),
            }),
        }
    }
    if handed.len() < 2 {
        return None;
    }
    let second = handed.swap_remove(1);
    let first = handed.swap_remove(0);
    Some((first, second))
}
