//! WI-20261204-41GH9 — PROPOSAL 078 S1: PROVIDERS ORDERED BY PREFERENCE FACTS, AND A CALL WITH
//! NO VALUE OF ITS SPEC ANSWERED BY THE LADDER (docs/proposals/078-conditional-default-providers.md
//! §3, §3.2–§3.4).
//!
//! `fact PreferredProvider(spec: S, provider: A, over: B)` (`anthill.reflect.typing`, read by
//! `kb/preferences.rs`) orders two providers of `S` where both are candidates and neither
//! specificity nor the default chooses. The ladder at an unselected dispatch is: a written
//! bracket; the candidates (S0); specificity; 058's default rung, asked PER CANDIDATE at the
//! place its own provision is for, a default preferred over a candidate that is not one; then
//! the facts — ranked above unranked, the facts' transitive order among ranked ones — by a
//! WINNER TEST: the one candidate above every other and below none, else the call's error
//! naming two it could not order (`synth::silence_chooses`).
//!
//! A call with no value of its spec (`Set.empty()`) is answered by that ladder: `SortedSet`'s
//! `O`, which the call leaves out, is filled against every requirement bearing on it
//! (`synth::fill_silent_slots`); the call is typed at the INTERFACE (`Set[T = Int64]`), its
//! provider held in the value's instance; and an inner silent call takes what the enclosing
//! call's other arguments fix (`arg_hints::silent_spec_call_hint`).
//!
//! HashSet keeps the order its elements were inserted in and SortedSet ascends, so inserting
//! 30, 10, 20 and reading the first element tells which provider a `Set` value is: 30 a
//! `HashSet`, 10 a `SortedSet`.

use crate::common::{assert_refused_naming, load_errors_of, run_int64};

/// The first element of a list of `Int64`s, `0` for none.
const FIRST: &str = r#"
  operation first(xs: List[T = Int64]) -> Int64 =
    match xs
      case nil() -> 0
      case cons(h, _) -> h
"#;

fn set_program(ns: &str, decls: &str, drive: &str) -> String {
    format!(
        "namespace {ns}\n  \
         import anthill.prelude.{{Int64, String, List, Set, HashSet, SortedSet, Bool, Eq, PartialEq, Hash, Ord, WeakOrd, PartialOrd}}\n  \
         import anthill.prelude.List.{{nil, cons}}\n{FIRST}{decls}\n  operation drive() -> Int64 = {drive}\nend\n"
    )
}

/// 30, 10, 20 inserted into `s`.
fn filled(s: &str) -> String {
    format!("Set.insert(Set.insert(Set.insert({s}, 30), 10), 20)")
}

// ── `Set.empty()` answered by the ladder ─────────────────────────────────────────────────────

/// At `Int64`, which has `Hash` and a full `Ord`, both providers of `Set` are candidates, each
/// the default at its own carrier, and the stdlib's `fact PreferredProvider(spec: Set, provider:
/// HashSet, over: SortedSet)` gives `HashSet`. The control in the same program: a `SortedSet`
/// built by name reads ascending. FAILS with the stdlib's fact removed (refused as the
/// ambiguity between the two, naming the fact that would order them); before S1 it was refused
/// at `SortedSet`'s `O`. The default rung asked per candidate keeps both here, each the default
/// at its own carrier; asked once at the call it names neither, and both go to the facts alike
/// — MEASURED, no row of this file moves with it (078 §3.2: "where the call says its place …
/// nothing changes", and for a self-representing spec the two readings keep the same set).
#[test]
fn set_empty_at_int64_is_a_hash_set() {
    let src = set_program(
        "p41.int",
        "",
        &format!(
            "first(Set.elements({})) * 100 + first(Set.elements({}))",
            filled("Set.empty[T = Int64]()"),
            filled("SortedSet.empty[T = Int64]()"),
        ),
    );
    assert_eq!(run_int64(&src, "p41.int.drive"), Ok(3010));
}

/// An element sort with a full `Ord` of its own and no `Hash`: `HashSet`'s condition is not
/// available, and `SortedSet` answers alone, its `O` the sort's own `Ord`. Ascending.
#[test]
fn set_empty_at_an_ord_only_sort_is_a_sorted_set() {
    let src = set_program(
        "p41.ord",
        r#"
  enum Rank
    import anthill.prelude.{Int64, Bool, Eq, PartialEq, PartialOrd, Ord}
    import anthill.prelude.Numeric.{sub}
    entity rank(n: Int64)
    provides PartialEq[T = Self]
    provides Eq[T = Self]
    provides PartialOrd[T = Self, partialCompare = anthill.prelude.WeakOrd.partialCompareByCompare]
    provides Ord[T = Self]
    operation eq(a: Self, b: Self) -> Bool = PartialEq.eq(a.n, b.n)
    operation compare(a: Self, b: Self) -> Int64 = sub(a.n, b.n)
  end
  operation ns(xs: List[T = Rank]) -> List[T = Int64] =
    match xs
      case nil() -> nil()
      case cons(h, t) -> cons(h.n, ns(t))
"#,
        "first(ns(Set.elements(Set.insert(Set.insert(Set.insert(Set.empty[T = Rank](), \
         rank(n: 30)), rank(n: 10)), rank(n: 20)))))",
    );
    assert_eq!(run_int64(&src, "p41.ord.drive"), Ok(10));
}

/// An element sort with neither: no provision of `Set` holds, and the refusal names each with
/// its unmet condition — `HashSet`'s `Hash` and `SortedSet`'s `Ord` at its `O`.
#[test]
fn set_empty_at_neither_is_refused_naming_both_conditions() {
    let src = set_program(
        "p41.none",
        r#"
  enum Plain
    import anthill.prelude.{Int64, Bool, Eq, PartialEq}
    entity plain(n: Int64)
    provides PartialEq[T = Self]
    provides Eq[T = Self]
    operation eq(a: Self, b: Self) -> Bool = PartialEq.eq(a.n, b.n)
  end
  operation mk() -> Set[T = Plain] = Set.empty[T = Plain]()
"#,
        "0",
    );
    assert_refused_naming(
        &load_errors_of(&src),
        &[
            "anthill.prelude.HashSet",
            "anthill.prelude.Hash[T = p41.none.Plain]",
            "anthill.prelude.SortedSet",
            "anthill.prelude.Ord[T = p41.none.Plain]",
        ],
        "Set.empty at a sort with neither Hash nor Ord",
    );
}

/// `Set.insert(Set.empty(), 1)`: the inner call is answered at what the enclosing call's other
/// arguments fix — `T = Int64`, from the element — so it is a `HashSet` (078 §3, the user,
/// 2026-12-04). FAILS with the sibling staging backed out: the inner call is typed before the
/// element, and refused as the ambiguity of an open `T`.
#[test]
fn set_insert_of_set_empty_is_answered_at_the_enclosing_calls_element() {
    let src = set_program("p41.inner", "", &format!("first(Set.elements({}))", filled("Set.empty()")));
    assert_eq!(run_int64(&src, "p41.inner.drive"), Ok(30));
}

/// A LATER use is not the same call (spec-carrier-set d10): `let s = Set.empty()` fixes no `T`
/// where it is typed, and stays refused; the repair is `Set.empty[T = Int64]()`. Passes either
/// way, by design.
#[test]
fn a_later_use_does_not_reach_back() {
    let src = set_program(
        "p41.later",
        "",
        "{ let s = Set.empty()\n    first(Set.elements(Set.insert(s, 1))) }",
    );
    assert_refused_naming(
        &load_errors_of(&src),
        &["anthill.prelude.Set.empty"],
        "a let-bound Set.empty()",
    );
}

/// The bracket a refusal names loads at a call with no value of the spec, and selects
/// (JFXS6's repair): `[Set = HashSet, T = Int64]` builds a `HashSet`, and `[Set = SortedSet]`
/// inside `Set.insert` a `SortedSet`, its `O` filled as the ladder fills it. Both were refused
/// before S1 (`Hash[T = ?]` beneath the first; `SortedSet`'s `O` at the second). The second
/// FAILS with the slot fill backed out.
#[test]
fn the_bracket_selects_at_a_call_with_no_value() {
    let src = set_program(
        "p41.bracket",
        "",
        &format!(
            "first(Set.elements({})) * 100 + first(Set.elements({}))",
            filled("Set.empty[Set = HashSet, T = Int64]()"),
            filled("Set.empty[Set = SortedSet]()"),
        ),
    );
    assert_eq!(run_int64(&src, "p41.bracket.drive"), Ok(3010));
}

/// THE VALUE'S TYPE IS THE INTERFACE'S (078 §3.4): `Set.empty[T = Int64]()` is a `Set[T =
/// Int64]`, its provider held in its instance, so `HashSet`'s own operation is refused on it;
/// a program that wants `HashSet` names it — `HashSet.empty[T = Int64]()`, or an expected type
/// at the call, which a `let` gives none. Passes either way, by design (the call was refused
/// outright before).
#[test]
fn set_empty_is_typed_at_the_interface() {
    let src = set_program(
        "p41.iface",
        "  operation h() -> Int64 = {\n    let s = Set.empty[T = Int64]()\n    \
         let t = HashSet.insert(s, 1)\n    0 }\n",
        "0",
    );
    assert_refused_naming(
        &load_errors_of(&src),
        &["Set[T = Int64]"],
        "HashSet.insert on a Set.empty()",
    );
}

/// The review's `Key` / `Full` probe (078 §3): a `Key` with no `Hash` and its own coarse
/// `WeakOrd` (by `a` alone), and a witness `Full` providing `Ord[T = Key]` (by `a`, then `b`).
/// `Set.empty[T = Key]()` asks `SortedSet` as a provider of `Set`, where its `O` bears both the
/// sort's `O: WeakOrd[T]` and the provision's `O: Ord[T]`: filled against both, `O` is `Full`,
/// and two keys differing in `b` are two elements. `SortedSet.empty[T = Key]()` asks `SortedSet`
/// as itself, where `WeakOrd` alone bears on `O`: `Key`'s coarse order, one element. FAILS with
/// the slot filled from the sort's requirement alone (`O = Key`, the condition then not
/// available: refused, naming `Ord`).
#[test]
fn a_left_out_slot_is_filled_against_all_its_requirements() {
    let src = set_program(
        "p41.keyrow",
        r#"
  enum Key
    import anthill.prelude.{Int64, Bool, Eq, PartialEq, PartialOrd, WeakOrd}
    import anthill.prelude.Numeric.{sub}
    entity key(a: Int64, b: Int64)
    provides PartialEq[T = Self]
    provides Eq[T = Self]
    provides PartialOrd[T = Self, partialCompare = WeakOrd.partialCompareByCompare]
    provides WeakOrd[T = Self]
    operation eq(x: Self, y: Self) -> Bool =
      if PartialEq.eq(x.a, y.a) then PartialEq.eq(x.b, y.b) else false
    operation compare(x: Self, y: Self) -> Int64 = sub(x.a, y.a)
  end
  sort Full
    import anthill.prelude.{Int64, Ord, PartialEq}
    import anthill.prelude.Numeric.{sub}
    provides Ord[T = Key]
    operation compare(x: Key, y: Key) -> Int64 =
      if PartialEq.eq(x.a, y.a) then sub(x.b, y.b) else sub(x.a, y.a)
  end
  operation size(xs: List[T = Key]) -> Int64 =
    match xs
      case nil() -> 0
      case cons(_, t) -> 1 + size(t)
"#,
        "size(Set.elements(Set.insert(Set.insert(Set.empty[T = Key](), key(a: 1, b: 1)), key(a: 1, b: 2)))) * 10 \
         + size(SortedSet.toList(SortedSet.insert(SortedSet.insert(SortedSet.empty[T = Key](), key(a: 1, b: 1)), key(a: 1, b: 2))))",
    );
    assert_eq!(run_int64(&src, "p41.keyrow.drive"), Ok(21));
}

// ── A program's own provider of `Set`: UNRANKED ──────────────────────────────────────────────

/// A program's `ListSet`, a provider of `Set` under a condition of a spec of its own (`Cmp`),
/// with the same head as the stdlib's: no fact names it, so it is unranked, below both of
/// theirs. Elements newest first, so its first element is the last inserted, 20.
const LIST_SET: &str = r#"
  sort Cmp
    sort T = ?
    operation cmpName(x: T) -> Int64
  end
  sort IntCmp
    provides Cmp[T = Int64]
    operation cmpName(x: Int64) -> Int64 = 1
  end
  enum ListSet
    import anthill.prelude.{Set, List, Bool, Eq, PartialEq}
    import anthill.prelude.List.{nil, cons}
    sort T = ?
    requires Eq[T = T]
    entity listSet(xs: List[T = T])
    provides Set[T = T] :- Cmp[T = T]
    provides PartialEq[T = ListSet[T = T]]
    provides Eq[T = ListSet[T = T]]
    operation empty() -> ListSet[T = T] = listSet(xs: nil())
    operation insert(s: ListSet[T = T], x: T) -> ListSet[T = T] = listSet(xs: cons(x, s.xs))
    operation elements(s: ListSet[T = T]) -> List[T = T] = s.xs
    operation contains(s: ListSet[T = T], x: T) -> Bool = true
    operation subset(s1: ListSet[T = T], s2: Set[T = T]) -> Bool = false
    operation sameElements(a: ListSet[T = T], b: Set[T = T]) -> Bool = false
    operation eq(a: ListSet[T = T], b: ListSet[T = T]) -> Bool = false
    operation union(s1: ListSet[T = T], s2: Set[T = T]) -> ListSet[T = T] = s1
    operation intersection(s1: ListSet[T = T], s2: Set[T = T]) -> ListSet[T = T] = s1
    operation difference(s1: ListSet[T = T], s2: Set[T = T]) -> ListSet[T = T] = s1
  end
"#;

/// At `Int64` — `Hash`, `Ord` and `Cmp` all provided — `ListSet` is a candidate beside the
/// stdlib's two, and changes nothing: ranked over unranked, `HashSet` answers (30). Its bracket
/// still selects it (20). FAILS with ranked-over-unranked backed out (three unordered defaults,
/// refused).
#[test]
fn a_programs_unranked_provider_changes_no_answer_a_ranked_one_gives() {
    let src = set_program(
        "p41.unranked",
        LIST_SET,
        &format!(
            "first(Set.elements({})) * 100 + first(Set.elements({}))",
            filled("Set.empty[T = Int64]()"),
            filled("Set.empty[Set = ListSet, T = Int64]()"),
        ),
    );
    assert_eq!(run_int64(&src, "p41.unranked.drive"), Ok(3020));
}

/// Where no stdlib provider is a candidate — a `Tag` with `Cmp` and neither `Hash` nor `Ord`
/// — the unranked `ListSet` answers alone.
#[test]
fn an_unranked_provider_answers_where_no_ranked_one_is_a_candidate() {
    let src = set_program(
        "p41.alone",
        &format!(
            "{LIST_SET}\n  enum Tag\n    import anthill.prelude.{{Int64, Bool, Eq, PartialEq}}\n    \
             entity tag(n: Int64)\n    provides PartialEq[T = Self]\n    provides Eq[T = Self]\n    \
             operation eq(a: Self, b: Self) -> Bool = PartialEq.eq(a.n, b.n)\n  end\n  \
             sort TagCmp\n    provides Cmp[T = Tag]\n    operation cmpName(x: Tag) -> Int64 = 2\n  end\n  \
             operation ns(xs: List[T = Tag]) -> List[T = Int64] =\n    match xs\n      \
             case nil() -> nil()\n      case cons(h, t) -> cons(h.n, ns(t))\n"
        ),
        "first(ns(Set.elements(Set.insert(Set.insert(Set.empty[T = Tag](), tag(n: 30)), tag(n: 20)))))",
    );
    assert_eq!(run_int64(&src, "p41.alone.drive"), Ok(20));
}

/// A MORE SPECIFIC provision is another matter (078 §3, the review's point 3): a program's
/// `provides Set[T = MyKey]` at its own `MyKey`, which has `Hash`, answers at `MyKey` before the
/// facts are asked, as specificity ranks first.
#[test]
fn a_programs_more_specific_provision_answers_before_the_facts() {
    let src = set_program(
        "p41.specific",
        r#"
  enum MyKey
    import anthill.prelude.{Int64, Bool, Eq, PartialEq, Hash}
    entity myKey(n: Int64)
    provides PartialEq[T = Self]
    provides Eq[T = Self]
    provides Hash[T = Self]
    operation eq(a: Self, b: Self) -> Bool = PartialEq.eq(a.n, b.n)
    operation hash(a: Self) -> Int64 = a.n
  end
  enum KeySet
    import anthill.prelude.{Set, List, Bool, Eq, PartialEq, Int64}
    import anthill.prelude.List.{nil, cons}
    entity keySet(n: Int64)
    provides Set[T = MyKey]
    provides PartialEq[T = KeySet]
    provides Eq[T = KeySet]
    operation empty() -> KeySet = keySet(n: 7)
    operation insert(s: KeySet, x: MyKey) -> KeySet = s
    operation elements(s: KeySet) -> List[T = MyKey] = cons(myKey(n: s.n), nil())
    operation contains(s: KeySet, x: MyKey) -> Bool = true
    operation subset(s1: KeySet, s2: Set[T = MyKey]) -> Bool = false
    operation sameElements(a: KeySet, b: Set[T = MyKey]) -> Bool = false
    operation eq(a: KeySet, b: KeySet) -> Bool = false
    operation union(s1: KeySet, s2: Set[T = MyKey]) -> KeySet = s1
    operation intersection(s1: KeySet, s2: Set[T = MyKey]) -> KeySet = s1
    operation difference(s1: KeySet, s2: Set[T = MyKey]) -> KeySet = s1
  end
  operation ns(xs: List[T = MyKey]) -> List[T = Int64] =
    match xs
      case nil() -> nil()
      case cons(h, t) -> cons(h.n, ns(t))
"#,
        "first(ns(Set.elements(Set.insert(Set.empty[T = MyKey](), myKey(n: 30)))))",
    );
    assert_eq!(run_int64(&src, "p41.specific.drive"), Ok(7));
}

// ── 078 §1's `Coll` probe ────────────────────────────────────────────────────────────────────

/// A self-representing `Coll` with two providers under two conditions: `ByRed` requires `Red`,
/// `ByBlue` requires `Blue`; `Int64` provides both specs, `String` only `Blue`. Each provider
/// answers `size` with its own number.
const COLL: &str = r#"
  sort Red
    sort T = ?
    operation red(x: T) -> Int64
  end
  sort Blue
    sort T = ?
    operation blue(x: T) -> Int64
  end
  sort Coll
    sort T = ?
    operation empty() -> Self
    operation size(c: Self) -> Int64
  end
  sort ByRed
    sort T = ?
    requires Red[T = T]
    entity byRed(n: Int64)
    provides Coll[T = T]
    operation empty() -> ByRed[T = T] = byRed(n: 1)
    operation size(c: ByRed[T = T]) -> Int64 = 10
  end
  sort IntColors
    provides Red[T = Int64]
    provides Blue[T = Int64]
    operation red(x: Int64) -> Int64 = 1
    operation blue(x: Int64) -> Int64 = 2
  end
  sort StrColors
    provides Blue[T = String]
    operation blue(x: String) -> Int64 = 2
  end
"#;

const BY_BLUE: &str = r#"
  sort ByBlue
    sort T = ?
    requires Blue[T = T]
    entity byBlue(n: Int64)
    provides Coll[T = T]
    operation empty() -> ByBlue[T = T] = byBlue(n: 2)
    operation size(c: ByBlue[T = T]) -> Int64 = 20
  end
"#;

fn coll_program(ns: &str, decls: &str, at: &str) -> String {
    format!(
        "namespace {ns}\n  import anthill.prelude.{{Int64, String}}\n  \
         import anthill.reflect.typing.PreferredProvider\n{COLL}{decls}\n  \
         operation drive() -> Int64 = Coll.size(Coll.empty[T = {at}]())\nend\n"
    )
}

/// `ByRed` alone answers at `Int64`: a call with no value of the spec is answered by its one
/// candidate. Refused before S1 ("names no provider").
#[test]
fn coll_one_provider_answers() {
    assert_eq!(run_int64(&coll_program("p41.c1", "", "Int64"), "p41.c1.drive"), Ok(10));
}

/// Both providers and the fact `ByRed over ByBlue`: `ByRed` at `Int64`, where both are
/// candidates, and `ByBlue` at `String`, where `ByRed`'s `Red` is not available. FAILS with the
/// preference step backed out (the `Int64` call refused as ambiguous).
#[test]
fn coll_the_fact_orders_the_candidates() {
    let fact = format!("{BY_BLUE}\n  fact PreferredProvider(spec: Coll, provider: ByRed, over: ByBlue)\n");
    assert_eq!(run_int64(&coll_program("p41.c2", &fact, "Int64"), "p41.c2.drive"), Ok(10));
    assert_eq!(run_int64(&coll_program("p41.c3", &fact, "String"), "p41.c3.drive"), Ok(20));
}

/// Without the fact the two are unordered — each the default at its own carrier, neither
/// ranked — and the call is refused naming both and the fact that would order them, with the
/// bracket as the call's repair. Passes either way, by design (the control for the row above).
#[test]
fn coll_unordered_candidates_are_refused_naming_the_fact() {
    assert_refused_naming(
        &load_errors_of(&coll_program("p41.c4", BY_BLUE, "Int64")),
        &[
            "ambiguous dispatch of `p41.c4.Coll.empty`",
            "p41.c4.ByRed",
            "p41.c4.ByBlue",
            "fact PreferredProvider(spec: Coll, provider: ByRed, over: ByBlue)",
            "[Coll = p41.c4.ByRed]",
        ],
        "two unordered providers of Coll",
    );
}

// ── The winner test, and cycles ──────────────────────────────────────────────────────────────

/// Four unconditional providers of a `Bag`, each answering `size` with its own number.
fn bag_program(ns: &str, facts: &[(&str, &str)], providers: &[&str], at: &str) -> String {
    let mut src = format!(
        "namespace {ns}\n  import anthill.prelude.{{Int64, String}}\n  \
         import anthill.reflect.typing.PreferredProvider\n  \
         sort Bag\n    sort T = ?\n    operation empty() -> Self\n    operation size(c: Self) -> Int64\n  end\n"
    );
    for (i, p) in providers.iter().enumerate() {
        src.push_str(&format!(
            "  sort {p}\n    sort T = ?\n    entity mk{p}(n: Int64)\n    provides Bag[T = T]\n    \
             operation empty() -> {p}[T = T] = mk{p}(n: 0)\n    \
             operation size(c: {p}[T = T]) -> Int64 = {}\n  end\n",
            i + 1
        ));
    }
    for (a, b) in facts {
        src.push_str(&format!("  fact PreferredProvider(spec: Bag, provider: {a}, over: {b})\n"));
    }
    src.push_str(&format!("  operation drive() -> Int64 = Bag.size(Bag.empty[T = {at}]())\nend\n"));
    src
}

/// A chain of facts orders its ends: `P1 over P2`, `P2 over P3` gives `P1` among the three.
#[test]
fn a_chain_of_facts_orders_its_ends() {
    let src = bag_program("p41.chain", &[("P1", "P2"), ("P2", "P3")], &["P3", "P2", "P1"], "Int64");
    assert_eq!(run_int64(&src, "p41.chain.drive"), Ok(3));
}

/// Two candidates the facts order both ways are an error at the call, naming both and the
/// facts. A cycle is no load error (078 §3.3): accepted as written, asked at the call.
#[test]
fn a_cycle_among_two_candidates_is_an_error_at_the_call() {
    let src = bag_program("p41.cycle", &[("P1", "P2"), ("P2", "P1")], &["P1", "P2"], "Int64");
    assert_refused_naming(
        &load_errors_of(&src),
        &["p41.cycle.P1", "p41.cycle.P2", "both ways"],
        "a cycle among the candidates",
    );
}

/// The review's row (078 §3): the facts `A over B`, `B over A` and `C over D`, at candidates
/// `A`, `B` and `C`, are an error — no candidate is above both others — where dropping every
/// candidate another is above would leave `C`, which no fact puts above `A` or `B`. FAILS with
/// the winner test written as that dropping.
#[test]
fn the_winner_test_does_not_take_what_a_cycle_leaves() {
    let src = bag_program(
        "p41.review",
        &[("A", "B"), ("B", "A"), ("C", "D")],
        &["A", "B", "C", "D"],
        "Int64",
    );
    // `D` is a candidate too (unconditional); the row is about `C` not winning.
    assert_refused_naming(
        &load_errors_of(&src),
        &["ambiguous dispatch of `p41.review.Bag.empty`"],
        "A over B, B over A, C over D",
    );
}

/// A cycle among providers never candidates together is accepted and harms nothing: `Q1` and
/// `Q2` provide `Bag` at two disjoint element types, so the facts ordering them both ways are
/// never asked, and each call is answered by its one candidate.
#[test]
fn a_cycle_among_providers_never_candidates_together_is_accepted() {
    let src = "namespace p41.apart\n  import anthill.prelude.{Int64, String}\n  \
               import anthill.reflect.typing.PreferredProvider\n  \
               sort Bag\n    sort T = ?\n    operation empty() -> Self\n    operation size(c: Self) -> Int64\n  end\n  \
               sort Q1\n    entity q1(n: Int64)\n    provides Bag[T = Int64]\n    \
               operation empty() -> Q1 = q1(n: 0)\n    operation size(c: Q1) -> Int64 = 1\n  end\n  \
               sort Q2\n    entity q2(n: Int64)\n    provides Bag[T = String]\n    \
               operation empty() -> Q2 = q2(n: 0)\n    operation size(c: Q2) -> Int64 = 2\n  end\n  \
               fact PreferredProvider(spec: Bag, provider: Q1, over: Q2)\n  \
               fact PreferredProvider(spec: Bag, provider: Q2, over: Q1)\n  \
               operation drive() -> Int64 = Bag.size(Bag.empty[T = Int64]()) * 10 + Bag.size(Bag.empty[T = String]())\nend\n";
    assert_eq!(run_int64(src, "p41.apart.drive"), Ok(12));
}

// ── The load checks (078 §3.3) ───────────────────────────────────────────────────────────────

/// Check 1: a fact names two different providers of its spec. One naming a sort that provides
/// nothing of the spec is refused, naming it; so is one naming one provider twice, and one
/// written as a rule. FAILS with check 1 backed out (each loads).
#[test]
fn a_fact_naming_a_non_provider_is_refused() {
    let not_one = bag_program("p41.nonp", &[("P1", "Other")], &["P1"], "Int64")
        .replace("  operation drive()", "  sort Other\n    sort T = ?\n  end\n  operation drive()");
    assert_refused_naming(
        &load_errors_of(&not_one),
        &["PreferredProvider", "`p41.nonp.Other` provides no `p41.nonp.Bag`"],
        "a fact naming a non-provider",
    );
    let twice = bag_program("p41.twice", &[("P1", "P1")], &["P1"], "Int64");
    assert_refused_naming(
        &load_errors_of(&twice),
        &["PreferredProvider", "as both `provider` and `over`"],
        "a fact naming one provider twice",
    );
}

// ── A fact is about its own spec; a refining provision counts ────────────────────────────────

/// `Strongy` converts to `Weaky` (`provides Weaky[T = T]`, as `Ord` provides `WeakOrd`), and
/// two witnesses `FullA`, `FullB` write only `provides Strongy[T = Int64]`.
fn refinement_program(ns: &str, facts: &str, drive: &str) -> String {
    format!(
        "namespace {ns}\n  import anthill.prelude.{{Int64}}\n  \
         import anthill.reflect.typing.PreferredProvider\n  \
         sort Weaky\n    sort T = ?\n    operation wk(a: T) -> Int64\n  end\n  \
         sort Strongy\n    sort T = ?\n    provides Weaky[T = T]\n    operation st(a: T) -> Int64\n  end\n  \
         sort FullA\n    provides Strongy[T = Int64]\n    operation wk(a: Int64) -> Int64 = 1\n    \
         operation st(a: Int64) -> Int64 = 1\n  end\n  \
         sort FullB\n    provides Strongy[T = Int64]\n    operation wk(a: Int64) -> Int64 = 2\n    \
         operation st(a: Int64) -> Int64 = 2\n  end\n{facts}\n  operation drive() -> Int64 = {drive}\nend\n"
    )
}

/// A fact orders its own spec's goals only (078 §3, the user, 2026-12-04): `FullA over FullB`
/// for `Strongy` answers a `Strongy` goal, and orders nothing at a `Weaky` goal, where both
/// are candidates through their refining provision — refused, naming the `Weaky` fact that
/// would order them. FAILS (the `Weaky` call answers `FullA`) with ranked computed over every
/// spec's facts.
#[test]
fn a_fact_orders_only_its_own_specs_goals() {
    let fact = "  fact PreferredProvider(spec: Strongy, provider: FullA, over: FullB)\n";
    assert_eq!(
        run_int64(&refinement_program("p41.own", fact, "Strongy.st(5)"), "p41.own.drive"),
        Ok(1)
    );
    assert_refused_naming(
        &load_errors_of(&refinement_program("p41.own2", fact, "Weaky.wk(5)")),
        &["ambiguous dispatch of `p41.own2.Weaky.wk`", "fact PreferredProvider(spec: Weaky"],
        "a Strongy fact at a Weaky goal",
    );
}

/// Load check 1 counts a provider through a provision of a REFINING spec (078 §3.3, the user,
/// 2026-12-04): `FullB` writes only `provides Strongy`, and a `Weaky` fact naming it is accepted
/// — and orders the `Weaky` goal, while the `Strongy` fact orders the `Strongy` one the other
/// way. The conversion `Strongy provides Weaky[T = T]` gives `FullB` a row of `Weaky`, so check
/// 1 reads it as it reads any provision. MEASURED: a refinement leg asked of the specs'
/// `requires` graph beside the rows changed no answer, and is not there. PASSES EITHER WAY of
/// check 1's back-out, by design — it is the acceptance check 1 must not refuse; the refusal
/// is `a_fact_naming_a_non_provider_is_refused`. FAILS with ranked computed over every spec's
/// facts (the `Strongy` fact then fights the `Weaky` one at the `Weaky` goal).
#[test]
fn a_fact_may_name_a_provider_through_a_refining_provision() {
    let facts = "  fact PreferredProvider(spec: Strongy, provider: FullA, over: FullB)\n  \
                 fact PreferredProvider(spec: Weaky, provider: FullB, over: FullA)\n";
    assert_eq!(
        run_int64(
            &refinement_program("p41.refine", facts, "Weaky.wk(5) * 10 + Strongy.st(5)"),
            "p41.refine.drive"
        ),
        Ok(21)
    );
}

// ── The default before the facts ─────────────────────────────────────────────────────────────

/// A dictionary spec `Ordy`. `Money` provides it at itself, and a witness `ByCurrency` at
/// `Money` too; at `Price`, which has none of its own, two witnesses `W1`, `W2`.
const ORDY: &str = r#"
  sort Ordy
    sort T = ?
    operation rank(a: T) -> Int64
  end
  enum Money
    entity money(n: Int64)
    provides Ordy[T = Self]
    operation rank(a: Self) -> Int64 = 1
  end
  sort ByCurrency
    provides Ordy[T = Money]
    operation rank(a: Money) -> Int64 = 2
  end
  enum Price
    entity price(n: Int64)
  end
  sort W1
    provides Ordy[T = Price]
    operation rank(a: Price) -> Int64 = 3
  end
  sort W2
    provides Ordy[T = Price]
    operation rank(a: Price) -> Int64 = 4
  end
"#;

/// A DEFAULT ANSWERS BEFORE A FACT CONTRADICTING IT (078 §3.2): `ByCurrency over Money` is
/// ignored at `Money`, where `Money`'s own provision is the default — 058 §3.6's "fill silence,
/// never overwrite speech" — and the same facts' other one, `W2 over W1`, orders the two
/// witnesses at `Price`, where no default does. Asked per candidate, `ByCurrency` is no default
/// at its place (`Ordy[T = Money]`'s default there is `Money`) and is dropped. FAILS with the
/// facts asked before the default (`Money` answers 2).
#[test]
fn a_default_answers_before_a_fact_contradicting_it() {
    let src = format!(
        "namespace p41.dflt\n  import anthill.prelude.{{Int64}}\n  \
         import anthill.reflect.typing.PreferredProvider\n{ORDY}  \
         fact PreferredProvider(spec: Ordy, provider: ByCurrency, over: Money)\n  \
         fact PreferredProvider(spec: Ordy, provider: W2, over: W1)\n  \
         operation drive() -> Int64 = Ordy.rank(money(n: 1)) * 10 + Ordy.rank(price(n: 1))\nend\n"
    );
    assert_eq!(run_int64(&src, "p41.dflt.drive"), Ok(14));
}

// ── `Unranked`: a choice a value made is not the facts' to make ───────────────────────────────

/// A rule citation hands its requirement in from the caller (`viaRule[A = Int64, Rank =
/// ByName]`), and the clause's read checks the supplied dictionary UNRANKED (WI-20260911-5G28A):
/// rivals come back undecided and the supplied one stands. A fact ranking `ByHeat` over
/// `ByName` chooses nothing there — the caller chose — while an unselected call takes it.
/// Passes either way, by design: the preference step sits under `DefaultRung::Consult` alone;
/// asked under `Unranked` too, the read derives `ByHeat` and the supplied `ByName` disagrees.
#[test]
fn under_unranked_the_facts_choose_nothing() {
    let src = "namespace p41.unr\n  import anthill.prelude.{Int64, Error, EmptyStream}\n  \
               import anthill.reflect.typing.PreferredProvider\n  \
               sort Rank\n    sort T = ?\n    operation rank(x: T) -> Int64\n  end\n  \
               sort ByHeat\n    provides Rank[T = Int64]\n    operation rank(x: Int64) -> Int64 = 30\n  end\n  \
               sort ByName\n    provides Rank[T = Int64]\n    operation rank(x: Int64) -> Int64 = 20\n  end\n  \
               fact PreferredProvider(spec: Rank, provider: ByHeat, over: ByName)\n  \
               rule rk[A](?a: A, ?c: Int64) :- Rank[T = A], Rank.rank(?a, ?c)\n  \
               sort Driver\n    \
               operation viaRule[A](x: A) -> Int64 effects {Error, Error[EmptyStream]}\n      \
               requires Rank[T = A], anthill.reflect.SortDomain[T = A] = rk(x).head.c\n    \
               operation chosen() -> Int64 effects {Error, Error[EmptyStream]} =\n      \
               viaRule[A = Int64, Rank = ByName](1)\n    \
               operation silent() -> Int64 = Rank.rank(1)\n  end\nend\n";
    assert_eq!(run_int64(src, "p41.unr.Driver.chosen"), Ok(20));
    assert_eq!(run_int64(src, "p41.unr.Driver.silent"), Ok(30));
}

// ── A provider's own named slot inside a dictionary ──────────────────────────────────────────

/// `Lex`, a witness ordering `Duo`s by their element, with the element's ordering a NAMED slot
/// `OA`; two rival orderings of `Money`, which has none of its own; and the fact `ByAmount over
/// ByCurrency`. User specs throughout: a program writes no fact for a stdlib spec (078 §3.3).
const LEX: &str = r#"
  sort MyOrd
    sort T = ?
    operation cmp(a: T, b: T) -> Int64
  end
  enum Money
    entity money(n: Int64)
  end
  sort ByAmount
    provides MyOrd[T = Money]
    operation cmp(a: Money, b: Money) -> Int64 = 1
  end
  sort ByCurrency
    provides MyOrd[T = Money]
    operation cmp(a: Money, b: Money) -> Int64 = 2
  end
  enum Duo
    sort A = ?
    entity duo(l: A)
  end
  sort Lex
    sort A = ?
    requires OA: MyOrd[T = A]
    provides MyOrd[T = Duo[A = A]]
    operation cmp(a: Duo[A = A], b: Duo[A = A]) -> Int64 = MyOrd.cmp(a.l, b.l)
  end
"#;

fn lex_program(ns: &str, fact: bool, bracket: &str) -> String {
    format!(
        "namespace {ns}\n  import anthill.prelude.{{Int64}}\n  \
         import anthill.reflect.typing.PreferredProvider\n{LEX}{}\n  \
         operation drive() -> Int64 = MyOrd.cmp[MyOrd = Lex{bracket}](duo(l: money(n: 1)), duo(l: money(n: 2)))\nend\n",
        if fact {
            "  fact PreferredProvider(spec: MyOrd, provider: ByAmount, over: ByCurrency)"
        } else {
            ""
        }
    )
}

/// AT A PROVIDER'S OWN NAMED SLOT INSIDE A DICTIONARY THE DEFAULT AND THEN THE FACTS ANSWER, as
/// at a call (078 §3.2, the user, 2026-12-04: `DefaultRung::Withhold` retired): nobody chose
/// `Lex`'s `OA` — `Lex` itself was chosen by the bracket's key, and its slot left out — so the
/// ladder fills it, the fact giving `ByAmount` (1). FAILS with `Withhold` restored at the
/// recursion (refused, the tie in `OA`). Without the fact the two are unordered and the slot is
/// refused, naming them; a written slot still selects, by name and by position.
#[test]
fn a_named_slot_inside_a_dictionary_takes_the_ladder() {
    assert_eq!(run_int64(&lex_program("p41.lex1", true, ""), "p41.lex1.drive"), Ok(1));
    assert_refused_naming(
        &load_errors_of(&lex_program("p41.lex2", false, "")),
        &["p41.lex2.ByAmount", "p41.lex2.ByCurrency"],
        "Lex's OA with no fact",
    );
    assert_eq!(
        run_int64(&lex_program("p41.lex3", true, "[OA = ByCurrency]"), "p41.lex3.drive"),
        Ok(2)
    );
    assert_eq!(
        run_int64(&lex_program("p41.lex4", true, "[Money, ByCurrency]"), "p41.lex4.drive"),
        Ok(2)
    );
}

// ── Locality: a provider's own row before the facts ──────────────────────────────────────────

/// INSIDE A PROVIDER'S DICTIONARY ITS OWN ROW ANSWERS BEFORE THE FACTS (078 §3.2 step 3, WI-857's
/// locality): `Outer` requires `Inner`, and its default body reads it; `W` provides both at
/// `Int64`, and a rival `R` provides `Inner` there too, which a fact puts over `W`. `W`'s
/// `Outer` dictionary takes its own `Inner` (1); an unselected `Inner` takes `R` (2). FAILS
/// with the facts asked before locality (`Outer.outer` answers 2).
#[test]
fn a_providers_own_row_answers_inside_its_dictionary_before_the_facts() {
    let src = "namespace p41.local\n  import anthill.prelude.{Int64}\n  \
               import anthill.reflect.typing.PreferredProvider\n  \
               sort Inner\n    sort T = ?\n    operation inner(x: T) -> Int64\n  end\n  \
               sort Outer\n    sort T = ?\n    requires Inner[T = T]\n    \
               operation outer(x: T) -> Int64 = Inner.inner(x)\n  end\n  \
               sort W\n    provides Inner[T = Int64]\n    provides Outer[T = Int64]\n    \
               operation inner(x: Int64) -> Int64 = 1\n  end\n  \
               sort R\n    provides Inner[T = Int64]\n    operation inner(x: Int64) -> Int64 = 2\n  end\n  \
               fact PreferredProvider(spec: Inner, provider: R, over: W)\n  \
               operation drive() -> Int64 = Outer.outer(5) * 10 + Inner.inner(5)\nend\n";
    assert_eq!(run_int64(src, "p41.local.drive"), Ok(12));
}

// ── A slot whose requirements are of unrelated specs ─────────────────────────────────────────

/// A program's `TreeHashSet`, a provider of `Set` whose ordering slot `O` is also asked to hash
/// (079: `:- O: Hash[T]` beside the sort's `O: WeakOrd[T]`), and a `Name` that two witnesses
/// each order and hash.
fn tree_hash_program(ns: &str, both_hash: bool, call: &str) -> String {
    format!(
        "namespace {ns}\n  \
         import anthill.prelude.{{Int64, String, List, Set, Bool, Eq, PartialEq, Hash, WeakOrd, PartialOrd, Ord}}\n  \
         import anthill.prelude.List.{{nil, cons}}\n  \
         enum Name\n    import anthill.prelude.{{Int64, String, Bool, Eq, PartialEq}}\n    \
         entity name(s: String)\n    provides PartialEq[T = Self]\n    provides Eq[T = Self]\n    \
         operation eq(a: Self, b: Self) -> Bool = PartialEq.eq(a.s, b.s)\n  end\n  \
         sort CaseInsensitive\n    provides PartialOrd[T = Name, partialCompare = WeakOrd.partialCompareByCompare]\n    provides WeakOrd[T = Name]\n    provides Hash[T = Name]\n    \
         operation compare(a: Name, b: Name) -> Int64 = 0\n    operation hash(a: Name) -> Int64 = 1\n  end\n  \
         sort ByLength\n    provides PartialOrd[T = Name, partialCompare = WeakOrd.partialCompareByCompare]\n    provides WeakOrd[T = Name]\n{}    \
         operation compare(a: Name, b: Name) -> Int64 = 0\n    operation hash(a: Name) -> Int64 = 2\n  end\n  \
         enum TreeHashSet\n    import anthill.prelude.{{Set, List, Bool, Eq, PartialEq, WeakOrd, Hash}}\n    \
         import anthill.prelude.List.{{nil, cons}}\n    sort T = ?\n    requires O: WeakOrd[T]\n    \
         entity ths(xs: List[T = T])\n    provides Set[T = T] :- O: Hash[T]\n    \
         provides PartialEq[T = TreeHashSet[T = T, O = O]]\n    provides Eq[T = TreeHashSet[T = T, O = O]]\n    \
         operation empty() -> TreeHashSet[T = T, O = O] = ths(xs: nil())\n    \
         operation insert(s: TreeHashSet[T = T, O = O], x: T) -> TreeHashSet[T = T, O = O] = ths(xs: cons(x, s.xs))\n    \
         operation elements(s: TreeHashSet[T = T, O = O]) -> List[T = T] = s.xs\n    \
         operation contains(s: TreeHashSet[T = T, O = O], x: T) -> Bool = true\n    \
         operation subset(s1: TreeHashSet[T = T, O = O], s2: Set[T = T]) -> Bool = false\n    \
         operation sameElements(a: TreeHashSet[T = T, O = O], b: Set[T = T]) -> Bool = false\n    \
         operation eq(a: TreeHashSet[T = T, O = O], b: TreeHashSet[T = T, O = O]) -> Bool = false\n    \
         operation union(s1: TreeHashSet[T = T, O = O], s2: Set[T = T]) -> TreeHashSet[T = T, O = O] = s1\n    \
         operation intersection(s1: TreeHashSet[T = T, O = O], s2: Set[T = T]) -> TreeHashSet[T = T, O = O] = s1\n    \
         operation difference(s1: TreeHashSet[T = T, O = O], s2: Set[T = T]) -> TreeHashSet[T = T, O = O] = s1\n  \
         end\n  \
         operation size(xs: List[T = Name]) -> Int64 =\n    match xs\n      case nil() -> 0\n      \
         case cons(_, t) -> 1 + size(t)\n  \
         operation drive() -> Int64 = size(Set.elements(Set.insert({call}, name(s: \"a\"))))\nend\n",
        if both_hash { "    provides Hash[T = Name]\n" } else { "" }
    )
}

/// REQUIREMENTS OF UNRELATED SPECS ON ONE SLOT ARE NOT RANKED (078 §3, the user, 2026-12-05):
/// filling `O` asks for a provider of both `WeakOrd` and `Hash`, a question neither spec's
/// default or facts answer. Two providers of both — refused as `Ambiguous`, naming both; one —
/// it answers; a written `O` selects. FAILS with the slot filled from `WeakOrd` alone (`O` a
/// tie of `WeakOrd` providers, or the condition read at a provider that does not hash).
#[test]
fn a_slot_of_unrelated_specs_is_filled_unranked() {
    assert_refused_naming(
        &load_errors_of(&tree_hash_program(
            "p41.th1",
            true,
            "Set.empty[Set = TreeHashSet, T = Name]()",
        )),
        &["p41.th1.CaseInsensitive", "p41.th1.ByLength"],
        "two providers of WeakOrd and Hash at Name",
    );
    assert_eq!(
        run_int64(
            &tree_hash_program("p41.th2", false, "Set.empty[Set = TreeHashSet, T = Name]()"),
            "p41.th2.drive"
        ),
        Ok(1)
    );
    assert_eq!(
        run_int64(
            &tree_hash_program(
                "p41.th3",
                true,
                "Set.empty[Set = TreeHashSet[Name, CaseInsensitive]]()"
            ),
            "p41.th3.drive"
        ),
        Ok(1)
    );
}

// ── Check 2: a later load writes no fact for a sealed spec ───────────────────────────────────

/// A later load adds no `PreferredProvider` fact for a spec a sealed load declares (078 §3.3
/// check 2): a program's `fact PreferredProvider(spec: Set, …)`, refused naming the seal.
///
/// PINNED TO A RECIPE, BY NAME: the subject is the difference between a sealed load and a
/// later one — the stdlib's load is sealed under the two-step recipe and the program's is the
/// later one, while one call over both (the stdlib's own way of loading its files) seals
/// nothing and accepts the fact. FAILS with check 2 backed out (the two-step load is clean).
#[test]
fn a_later_loads_fact_for_a_sealed_spec_is_refused() {
    use crate::common::{recipe_load, rendered_load_errors, LoadRecipe};
    use anthill_core::kb::load::LoadOptions;
    let src = "namespace p41.sealed\n  import anthill.prelude.{Set, HashSet, SortedSet}\n  \
               import anthill.reflect.typing.PreferredProvider\n  \
               fact PreferredProvider(spec: Set, provider: SortedSet, over: HashSet)\nend\n";
    let two = recipe_load(&[src], None, LoadOptions::default(), LoadRecipe::TwoStep, |_| {})
        .map(|_| ())
        .map_err(rendered_load_errors);
    let errs = two.err().expect("a later load's fact for `Set` is refused");
    assert_refused_naming(
        &errs,
        &["PreferredProvider", "`anthill.prelude.Set` is declared by a sealed load"],
        "a program's fact for Set",
    );
    let one = recipe_load(&[src], None, LoadOptions::default(), LoadRecipe::OneShot, |_| {});
    assert!(one.is_ok(), "one load over the library and the fact seals nothing: {:?}", one.err().map(rendered_load_errors));
}

// ── A generic body relies on what its signature requires ─────────────────────────────────────

/// AT A TYPE PARAMETER OF A GENERIC BODY A CONDITION IS AVAILABLE ONLY WHERE THE BODY'S
/// REQUIREMENTS SUPPLY IT (078 §2, the user, 2026-12-04): inside `byOrd[E] requires Ord[T =
/// E]`, `HashSet`'s `Hash[T = E]` is not available, so `Set.empty[T = E]()` is a `SortedSet`
/// — its `O` the `Ord` the caller passes — at every call, `Int64` included (10), where the same
/// call written at `Int64` is a `HashSet`. With `requires Hash[T = E]` added both are candidates
/// and the fact gives `HashSet` (30). FAILS with a slot the scope answers left unfilled (the
/// `SortedSet` candidate undecided at its `O`, refusing both bodies).
#[test]
fn a_generic_body_relies_on_what_its_signature_requires() {
    let src = set_program(
        "p41.generic",
        r#"
  operation byOrd[E](x: E, y: E, z: E) -> List[T = E] requires Ord[T = E] =
    Set.elements(Set.insert(Set.insert(Set.insert(Set.empty[T = E](), x), y), z))
  operation byBoth[E](x: E, y: E, z: E) -> List[T = E] requires Ord[T = E], Hash[T = E] =
    Set.elements(Set.insert(Set.insert(Set.insert(Set.empty[T = E](), x), y), z))
"#,
        "first(byOrd(30, 10, 20)) * 100 + first(byBoth(30, 10, 20))",
    );
    assert_eq!(run_int64(&src, "p41.generic.drive"), Ok(1030));
}
