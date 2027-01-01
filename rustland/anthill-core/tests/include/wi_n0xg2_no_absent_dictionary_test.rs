//! WI-20261216-N0XG2 — no absent dictionary (docs/design/operation-call-model.md §2.5): a
//! dictionary always names a provider that provides its substituted sort, and where none can be
//! built the program is refused there.
//!
//! ## A call a written condition covers, at a row that condition makes empty
//!
//! The one program in the suites that reached the bridge's absent slot (the ticket's census):
//! `genSize[M](?x: M, ?n) :- MapReadable[M = M, K = String, V = Int64, E = {}],
//! MapReadable.size(?x, ?n)`. `size` is declared `effects E`, and the weave took only a call
//! declared with no row, so the SLD bridge ran `MapReadable.size` with nothing supplied and built
//! its frame from the argument values — where `size(m: M)` fixes no `K`, and `MapReadable`'s
//! `Eq[T = K]` was recorded absent. Typed as the same call in an operation body under the same
//! `requires`, its row is `E` at `E = {}`: it performs nothing, and it is woven onto the
//! condition's dictionary, which holds that `Eq`.
//!
//! BACKED OUT (`row_is_empty_at_requirement` answering `false`): the rows keep their answers —
//! the value route reached `Assoc.size` too — and fail on the count, one derivation per call.
//!
//! ## The three producers
//!
//! Each place that made an absence marker refuses now, a row each: (1) the bridge's slot its
//! argument values leave undetermined — the call is refused where its frame is built; (2) the
//! own-sort dictionary `__req_self` of a bridged frame — built from the frame's own dictionaries;
//! (3) 077 S3.3's citation at every instance of a column's type variable — refused at load. The
//! rows of 077 S3.3, S3.5, SHED7, S2 and WF14Z that passed an absence assert (3) too.
//!
//! BACKED OUT, MEASURED (2026-12-17): the rows run on the tree before the change, every one of
//! them, with the rewritten rows of those five files. Thirteen fail: (1), (3), the weave, and
//! the ten rows of the five files that assert (3). (2) passes, as its row says why.

use anthill_core::kb::resolve::bridge_derivations_by_this_thread;

use crate::common::{load_kb_with, load_stdlib_kb, pattern_answer_counts};

const WEAVE: &str = r#"
namespace test.n0xg2.weave
  import anthill.prelude.{MapReadable, Int64, String, Bool, Option, List, Pair, Stream}
  import anthill.prelude.Option.{some, none}
  import anthill.prelude.List.{nil, cons}
  import anthill.prelude.Pair.{pair}

  sort Assoc
    entity Assoc(items: List[T = Pair[A = String, B = Int64]])
    provides MapReadable[M = Assoc, K = String, V = Int64, E = {}]
    operation find(xs: List[T = Pair[A = String, B = Int64]], key: String) -> Option[T = Int64] =
      match xs
        case nil() -> none()
        case cons(p, rest) -> if p.fst = key then some(p.snd) else find(rest, key)
    operation keysOf(xs: List[T = Pair[A = String, B = Int64]]) -> List[T = String] =
      match xs
        case nil() -> nil()
        case cons(p, rest) -> cons(head: p.fst, tail: keysOf(rest))
    operation valuesOf(xs: List[T = Pair[A = String, B = Int64]]) -> List[T = Int64] =
      match xs
        case nil() -> nil()
        case cons(p, rest) -> cons(head: p.snd, tail: valuesOf(rest))
    operation get(m: Assoc, key: String) -> Option[T = Int64] = find(m.items, key)
    operation contains(m: Assoc, key: String) -> Bool = Option.nonEmpty(get(m, key))
    operation size(m: Assoc) -> Int64 = List.length(m.items)
    operation keys(m: Assoc) -> List[T = String] = keysOf(m.items)
    operation values(m: Assoc) -> List[T = Int64] = valuesOf(m.items)
    operation entries(m: Assoc) -> List[T = Pair[A = String, B = Int64]] = m.items
  end
  operation a() -> Assoc = Assoc(items: [pair(fst: "a", snd: 7), pair(fst: "b", snd: 8)])

  rule genSize[M](?x: M, ?n: Int64) :- MapReadable[M = M, K = String, V = Int64, E = {}], MapReadable.size(?x, ?n)
  rule genHas[M](?x: M, ?k: String) :- MapReadable[M = M, K = String, V = Int64, E = {}], MapReadable.contains(?x, ?k)
  rule sizeOfA(?n: Int64) :- genSize(a(), ?n)
  rule hasB(1) :- genHas(a(), "b")
  rule hasQ(1) :- genHas(a(), "q")
end
"#;

/// `f`'s result and the derivations from argument values it made, the shared base loaded first.
fn counting<R>(f: impl FnOnce() -> R) -> (R, usize) {
    drop(load_stdlib_kb());
    let before = bridge_derivations_by_this_thread();
    let r = f();
    (r, bridge_derivations_by_this_thread() - before)
}

/// `size` and `contains` under the condition answer as `Assoc`'s own, through the condition's
/// dictionary: nothing is derived from the argument values. FAILS backed out on the count.
#[test]
fn a_call_a_written_condition_covers_at_an_empty_row_is_woven() {
    let mut kb = load_kb_with(WEAVE);
    let (rows, derived) = counting(|| {
        [
            pattern_answer_counts(&mut kb, "test.n0xg2.weave.sizeOfA(2)"),
            pattern_answer_counts(&mut kb, "test.n0xg2.weave.sizeOfA(3)"),
            pattern_answer_counts(&mut kb, "test.n0xg2.weave.hasB(?r)"),
            pattern_answer_counts(&mut kb, "test.n0xg2.weave.hasQ(?r)"),
        ]
    });
    assert_eq!(rows, [(1, 1), (0, 0), (1, 1), (0, 0)], "size 2, not 3; `b` held, `q` not");
    assert_eq!(derived, 0, "the condition's dictionary, not one derived from the values");
}

// ── (1) the bridge's slot its argument values leave undetermined ─────────────────────────────

/// A covered call the weave does not take: `count` is declared `effects E`, and the condition
/// writes `E = {Error}`, a row that performs something, so the SLD bridge runs `Keyed.count` with
/// nothing supplied and builds its frame from the argument values. `count(c: C)` fixes `C` at
/// `Bag[K = String]` and no `K` — a `Bag` value carries none — so no dictionary of `Keyed`'s
/// `Eq[T = K]` can be built.
const BRIDGE: &str = r#"
namespace test.n0xg2.bridge
  import anthill.prelude.{Int64, String, Error, Eq}

  sort Keyed
    sort C = ?
    sort K = ?
    effects E = ?
    requires Eq[T = K]
    operation count(c: C) -> Int64 effects E
  end

  sort Bag[K]
    entity bag(n: Int64)
    provides Keyed[C = Bag[K = K], K = K, E = {Error}] :- Eq[T = K]
    operation count(c: Bag[K = K]) -> Int64 effects {Error} = c.n
  end
  operation b() -> Bag[K = String] = Bag.bag(n: 3)

  rule countOf[C](?x: C, ?n: Int64) :- Keyed[C = C, K = String, E = {Error}], Keyed.count(?x, ?n)
  rule viaBag(?n: Int64) :- countOf(b(), ?n)
end
"#;

/// PRODUCER (1). The bridge refuses the call where it builds the frame, naming the requirement
/// it cannot build: the goal is a fault, and no answer is definite. Until N0XG2 the slot was
/// recorded absent and the call went ahead; nothing read the slot, and `viaBag` answered `3`.
/// FAILS BACKED OUT (measured): no fault.
#[test]
fn a_call_the_bridge_cannot_build_a_requirement_for_is_refused_naming_it() {
    let (solutions, faults) = crate::common::resolve_with_messages(BRIDGE, "test.n0xg2.bridge.viaBag(?n)");
    assert!(solutions.iter().all(|s| !s.is_definite()), "no definite answer through a refused call");
    assert!(
        faults.iter().any(|f| f.contains(
            "`test.n0xg2.bridge.Keyed.count` is refused: no dictionary of its requirement \
             `anthill.prelude.Eq` can be built at these arguments"
        )),
        "the refusal names the call and the requirement: {faults:?}",
    );
}

// ── (2) the own-sort dictionary of a bridged frame ───────────────────────────────────────────

/// A bridged call (`E = {Error}`, as above) of a spec's default body, `viaSibling`, which calls
/// the sibling `hasKey` at the carrier its argument is: dispatched to `Bag.hasKey`, which
/// compares through `Bag`'s `Eq[T = K]`. `k: K` fixes `K` at `String`, so the bridge builds the
/// frame's one slot, `Eq[T = String]`.
const SELF: &str = r#"
namespace test.n0xg2.self
  import anthill.prelude.{Int64, String, Bool, Error, Eq, PartialEq}

  sort Keyed
    sort C = ?
    sort K = ?
    effects E = ?
    requires Eq[T = K]
    operation hasKey(c: C, k: K) -> Bool effects E
    operation viaSibling(c: C, k: K) -> Bool effects E = hasKey(c, k)
  end

  sort Bag[K]
    requires Eq[T = K]
    entity bag(n: Int64)
    provides Keyed[C = Bag[K = K], K = K, E = {Error}]
    operation hasKey(c: Bag[K = K], k: K) -> Bool effects {Error} = PartialEq.eq(k, k)
  end
  operation b() -> Bag[K = String] = Bag.bag(n: 3)

  rule viaS[C](?x: C, ?k: String, ?r: Bool) :- Keyed[C = C, K = String, E = {Error}], Keyed.viaSibling(?x, ?k, ?r)
  rule top(?r: Bool) :- viaS(b(), "s", ?r)
end
"#;

/// PRODUCER (2). The bridged frame's `__req_self` is `Keyed`'s dictionary over the frame's own
/// slot, which the bridge built (`Interpreter::own_sort_dictionary`), and the sibling call runs
/// from it, dispatching nothing off a value. It was a stand-in, `Keyed` over a marker.
///
/// PASSES BACKED OUT, BY MEASUREMENT (the whole change backed out, 2026-12-17: `true`, no
/// dispatch off a value): no reader tells the two apart. A member of another sort a call
/// reaches from that frame is given a frame built from the argument values, the call's own
/// sort's dictionary being no instance of the member's spec
/// (`requirements_for_value_directed_impl`), so its sub-dictionaries are read by nothing; the
/// census found no program that read a stand-in's. What changed is what the value IS: a
/// dictionary over the frame's dictionaries, naming no marker. The row is the guard that the
/// frame still runs with it.
#[test]
fn a_bridged_frames_own_sort_dictionary_is_built_from_its_slots() {
    let mut kb = load_kb_with(SELF);
    drop(load_stdlib_kb());
    let before = anthill_core::kb::resolve::value_dispatches_by_this_thread();
    let rows = crate::common::shown_rows(&mut kb, "test.n0xg2.self.top");
    let dispatched = anthill_core::kb::resolve::value_dispatches_by_this_thread() - before;
    assert_eq!(rows, vec![("true".to_string(), true)], "`hasKey` holds of `\"s\"`");
    assert_eq!(dispatched, 0, "nothing dispatched off a value");
}

// ── (3) a citation at every instance ─────────────────────────────────────────────────────────

/// A typed column's variable a citation's argument is at every instance of: `ok(value: "s")` is a
/// `Result` of every `E`, and `n2`'s column reads the `SortDomain` of its `?e`.
const EVERY: &str = r#"
namespace test.n0xg2.every
  import anthill.prelude.{Int64, String, Result, Error}
  import anthill.prelude.Result.{ok}

  rule n2(?r: Result[T = String, E = ?e]) :- true
  rule inRule(1) :- n2(ok(value: "s"))
  sort Driver
    operation inOperation() -> Int64 effects {Error} = n2(ok(value: "s")).takeN(1).length()
  end
end
"#;

/// PRODUCER (3). Each citation is refused at load — the rule's goal and the operation body's —
/// naming the variable and what to write, though nothing reads that `SortDomain` (a fill of `ok`
/// reads only `T`'s). Until N0XG2 each passed WI-857's absence, and the program loaded. FAILS
/// BACKED OUT (measured): it loads.
#[test]
fn a_citation_at_every_instance_is_refused_at_load() {
    let errs = crate::common::load_errors_of(EVERY);
    assert_eq!(errs.len(), 2, "{errs:?}");
    crate::common::assert_refused_naming(
        &errs,
        &[
            "inRule.body (rule): expected a `SortDomain` at a type the goal of `test.n0xg2.every.n2` fixes",
            "n2.rule (rule): expected a type this citation fixes for each `SortDomain` its columns read",
            "at every instance of `n2`'s `?e`",
            "through a variable the clause's head types",
            "with a `let` that writes it",
        ],
        "the rule's goal and the operation's citation",
    );
}
