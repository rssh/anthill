//! WI-20261015-H6323 — library proposal 001-map, phases 1–2: the read-only map interface
//! `MapReadable` (`stdlib/anthill/prelude/map_readable.anthill`) is declared, `Map` provides it,
//! and the value equality 001 relies on is measured.
//!
//! `MapReadable` is a CARRIER-PARAMETER spec — `M` is the map sort, as `Iterable`'s `C` is — with
//! the map's own access effect `E` (`{}` for `Map`). Its reads are `Map`'s own by name; `getMany`
//! has a body over `get` that answers the found entries in the order asked, an absent key dropped.
//!
//! THE RESOLVER HALF, found by these rows: a read as a rule-body GOAL answered nothing where it
//! holds, and `not(…)` over it held. Two causes, each fixed in kb/resolve.rs:
//!  * The goal views of a BODY-LESS spec op declined any declared effect row
//!    (`body_less_relation_arity`), and `MapReadable`'s reads are declared `effects E`, a row of
//!    the spec's own effect parameter. So `MapReadable.contains(m(), "a")`,
//!    `MapReadable.get(m(), "b", ?v)` and the generic reader's goal found no clause, where
//!    `MapReadable.contains(m(), "a") = true` and `?b <=> …` answered `true` (MEASURED). A row of
//!    effect parameters is admitted now; a concrete member is still refused.
//!  * A goal the typer sent through a dictionary (`ConcreteApplyWithin`) read only the SPELLED
//!    op's Bool view, never the target's, as a pinned goal does. WI-20261203-Y8V9P's
//!    `Set.sameElements` — the `eq` `Set`'s equality binds, which the body-less view leaves out —
//!    answered nothing as a goal at a `HashSet` and at a `SortedSet`; the Bool view now asks the
//!    dictionary's target (`dispatched_bool_relation`).
//! What the typer WEAVES onto a clause's dictionary keeps the strict reading
//! (`body_less_weavable_arity`): widened, it took a value-slot `Stream.splitFirst(?s)` at a
//! receiver typed at `Stream` off the instance it is (`wi_cbrd2_stream_pairing_test`, measured in
//! the gate). A read at a type the clause leaves open — `hasU` below — loads and answers as the
//! map's own read, where before it loaded and answered nothing.
//!
//! BACK-OUTS, each measured on the filtered run of this file (the source restored after each),
//! stated at the rows they fail; every other row passes under each:
//!  1. The dictionary leg of `dispatched_bool_relation` removed: `set_same_elements_as_a_goal_decides`.
//!  2. The parametric row's admission in `body_less_relation_arity` removed (`!sig.effects.is_empty()`
//!     again): the generic rows, the result-column rows over a `Map`, `getVar`, and the rows at a
//!     type the clause leaves open (`viaU`, `notViaU`).
//!  3. 1 and 2 together: also the bare-goal rows over a `Map` (`has`, `notHas`, `viaVar`,
//!     `notViaVar`), which either leg answers — a goal at a concrete `Map` is a dictionary call.
//!  4. `Map`'s `provides MapReadable[…]` removed (`map.anthill`): every test over `SRC` fails,
//!     the program refused at load (its `Assoc` rows with it: they share it); the equality test
//!     and the `Set` test, each over a program of its own, pass.

use anthill_core::eval::HostValue;
use anthill_core::kb::term_view::TermView;

use crate::common::{interp_for, load_kb_with, pattern_answer_counts};

const SRC: &str = r#"
namespace test.h6323
  import anthill.prelude.{Map, MapReadable, Int64, String, Bool, Option, List, Pair, Stream}
  import anthill.prelude.Option.{some, none}
  import anthill.prelude.List.{nil, cons}
  import anthill.prelude.Pair.{pair}

  operation m() -> Map[K = String, V = Int64] = Map.put(Map.put(Map.empty(), "a", 1), "b", 2)

  operation orMinus(o: Option[T = Int64]) -> Int64 =
    match o
      case some(v) -> v
      case none() -> -1
  -- The values of `ps` as the digits of one number, in `ps`'s order: `[(b, 2), (a, 1)]` is 21.
  operation digits(ps: List[T = Pair[A = String, B = Int64]], acc: Int64) -> Int64 =
    match ps
      case nil() -> acc
      case cons(p, rest) -> digits(rest, acc * 10 + p.snd)

  operation getB() -> Int64 = orMinus(MapReadable.get(m(), "b"))
  operation getZ() -> Int64 = orMinus(MapReadable.get(m(), "z"))
  operation ownGetB() -> Int64 = orMinus(Map.get(m(), "b"))
  operation hasA() -> Bool = MapReadable.contains(m(), "a")
  operation hasZ() -> Bool = MapReadable.contains(m(), "z")
  operation sz() -> Int64 = MapReadable.size(m())
  operation nKeys() -> Int64 = List.length(Stream.takeN(MapReadable.keys(m()), 10))
  operation nValues() -> Int64 = List.length(Stream.takeN(MapReadable.values(m()), 10))
  operation nEntries() -> Int64 = List.length(Stream.takeN(MapReadable.entries(m()), 10))
  operation keyA() -> Bool = Stream.exists(MapReadable.keys(m()), lambda (k) -> k = "a")
  operation value2() -> Bool = Stream.exists(MapReadable.values(m()), lambda (v) -> v = 2)
  operation entryB2() -> Bool =
    Stream.exists(MapReadable.entries(m()), lambda (p) -> Bool.and(p.fst = "b", p.snd = 2))
  operation lawA() -> Bool = MapReadable.contains(m(), "a") = Option.nonEmpty(MapReadable.get(m(), "a"))
  operation lawZ() -> Bool = MapReadable.contains(m(), "z") = Option.nonEmpty(MapReadable.get(m(), "z"))

  operation many() -> Int64 = digits(MapReadable.getMany(m(), ["z", "b", "q", "a"]), 0)
  operation manyBack() -> Int64 = digits(MapReadable.getMany(m(), ["a", "q", "b"]), 0)
  operation manyLen() -> Int64 = List.length(MapReadable.getMany(m(), ["z", "b", "q", "a"]))
  operation manyNone() -> Int64 = List.length(MapReadable.getMany(m(), ["x", "y"]))
  operation manyEmpty() -> Int64 = List.length(MapReadable.getMany(m(), []))

  -- A reader written against the interface, not against `Map`.
  operation lookup[M](x: M, k: String) -> Int64 requires MapReadable[M = M, K = String, V = Int64, E = {}] =
    orMinus(MapReadable.get(x, k))
  operation generic() -> Int64 = lookup(m(), "a") * 10 + lookup(m(), "zz")

  -- A second carrier, a sort of the program's own: the same reader takes it.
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
  operation genericAssoc() -> Int64 = lookup(a(), "b") * 10 + lookup(m(), "b")
  operation manyAssoc() -> Int64 = digits(MapReadable.getMany(a(), ["b", "z", "a"]), 0)

  -- Rule bodies.
  rule has(1) :- MapReadable.contains(m(), "a")
  rule hasNot(1) :- MapReadable.contains(m(), "z")
  rule notHas(1) :- not(MapReadable.contains(m(), "a"))
  rule notHasNot(1) :- not(MapReadable.contains(m(), "z"))
  rule ownHas(1) :- Map.contains(m(), "a")
  rule hasAssoc(1) :- MapReadable.contains(a(), "b")
  rule hasAssocNot(1) :- MapReadable.contains(a(), "q")
  rule operand(1) :- MapReadable.contains(m(), "a") = true
  rule valueSlot(?b) :- ?b <=> MapReadable.contains(m(), "a")
  rule getCol(1) :- MapReadable.get(m(), "b", some(2))
  rule getColAbsent(1) :- MapReadable.get(m(), "z", none())
  rule getColBound(?n) :- MapReadable.get(m(), "b", ?v), ?n <=> orMinus(?v)
  rule ownGetCol(1) :- Map.get(m(), "b", some(2))
  rule sizeCol(?n) :- MapReadable.size(m(), ?n)
  rule containsCol(?b) :- MapReadable.contains(m(), "z", ?b)
  rule getOperand(1) :- MapReadable.get(m(), "b") = some(2)
  rule manyCol(?n) :- ?n <=> many()

  -- A map bound through a variable before the read: the clause below opens with it ground, so
  -- the open-time refutation (WI-670) reads the goal before the goal is run.
  rule hasK(?x: Map[K = String, V = Int64], ?k: String) :- MapReadable.contains(?x, ?k)
  rule getK(?x: Map[K = String, V = Int64], ?k: String, ?v: Option[T = Int64]) :- MapReadable.get(?x, ?k, ?v)
  rule viaVar(1) :- ?x <=> m(), hasK(?x, "a")
  rule viaVarNot(1) :- ?x <=> m(), hasK(?x, "z")
  rule notViaVar(1) :- ?x <=> m(), not(hasK(?x, "a"))
  rule getVar(1) :- ?x <=> m(), getK(?x, "b", some(2))
  rule getVarNot(1) :- ?x <=> m(), getK(?x, "b", some(3))
  -- …and at a type the clause leaves open: the caller's map decides the carrier.
  rule hasU(?x, ?k) :- MapReadable.contains(?x, ?k)
  rule viaU(1) :- ?x <=> m(), hasU(?x, "a")
  rule viaUNot(1) :- ?x <=> m(), hasU(?x, "z")
  rule notViaU(1) :- ?x <=> m(), not(hasU(?x, "a"))

  -- A reader against the interface in a GENERIC rule body: the goal's carrier is the clause's
  -- `M`, and its dictionary the condition's.
  rule genHas[M](?x: M, ?k: String) :- MapReadable[M = M, K = String, V = Int64, E = {}], MapReadable.contains(?x, ?k)
  rule genSize[M](?x: M, ?n: Int64) :- MapReadable[M = M, K = String, V = Int64, E = {}], MapReadable.size(?x, ?n)
  rule genAssoc(1) :- genHas(a(), "b")
  rule genAssocNot(1) :- genHas(a(), "q")
  rule notGenAssoc(1) :- not(genHas(a(), "b"))
  rule genAssocSize(?n) :- genSize(a(), ?n)
  rule genMap(1) :- genHas(m(), "a")
  rule notGenMap(1) :- not(genHas(m(), "a"))
  rule genMapSize(?n) :- genSize(m(), ?n)
end
"#;

/// Maps built apart, for the equality 001 takes as its persistent map's — a program of its own,
/// with no read through the interface.
const EQ_SRC: &str = r#"
namespace test.h6323.eq
  import anthill.prelude.{Map, Int64, String, Bool}
  operation m() -> Map[K = String, V = Int64] = Map.put(Map.put(Map.empty(), "a", 1), "b", 2)
  operation ba() -> Map[K = String, V = Int64] = Map.put(Map.put(Map.empty(), "b", 2), "a", 1)
  operation viaRemove() -> Map[K = String, V = Int64] =
    Map.remove(Map.put(Map.put(Map.put(Map.empty(), "c", 3), "b", 2), "a", 1), "c")
  operation other() -> Map[K = String, V = Int64] = Map.put(Map.put(Map.empty(), "a", 1), "b", 3)
  operation eqBA() -> Bool = m() = ba()
  operation eqRemove() -> Bool = m() = viaRemove()
  operation eqOther() -> Bool = m() = other()
  rule same(1) :- m() = ba()
  rule apart(1) :- m() = other()
  rule notApart(1) :- not(m() = other())
end
"#;

const HOLDS: (usize, usize) = (1, 1);
const REFUTED: (usize, usize) = (0, 0);
/// One answer, conditional: a typed head's `domain` test over a `Map` value is left as a residual
/// (`domain(<Map>, …)`) — the same with the read written as an operand, before this change, and
/// not this ticket's (reported). Never a false: the read itself decided.
const UNDECIDED: (usize, usize) = (0, 1);

fn run(i: &mut anthill_core::eval::Interpreter, op: &str) -> HostValue {
    i.call(&format!("test.h6323.{op}"), &HostValue::all(&[]))
        .unwrap_or_else(|e| panic!("{op}(): {e:?}"))
}

fn run_int(i: &mut anthill_core::eval::Interpreter, op: &str) -> i64 {
    let v = run(i, op).value;
    v.literal_int64(i.kb()).unwrap_or_else(|| panic!("{op}(): not an Int64: {v:?}"))
}

fn run_bool(i: &mut anthill_core::eval::Interpreter, op: &str) -> bool {
    let v = run(i, op).value;
    v.literal_bool(i.kb()).unwrap_or_else(|| panic!("{op}(): not a Bool: {v:?}"))
}

/// Every row of `rows` asked of `kb` under `ns`, and every one that answers otherwise reported
/// together: a back-out names each row it moves, not the first.
fn assert_rows(kb: &mut anthill_core::kb::KnowledgeBase, ns: &str, rows: &[(&str, (usize, usize))]) {
    let wrong: Vec<String> = rows
        .iter()
        .filter_map(|(goal, want)| {
            let got = pattern_answer_counts(kb, &format!("{ns}.{goal}"));
            (got != *want).then(|| format!("{goal}: answered {got:?}, wanted {want:?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Each read through `MapReadable` on a `Map` answers what `Map`'s own read does, in an operation
/// body; the walks hold the map's keys, values and entries; the `contains` law holds of `Map`.
/// BACK-OUT 4: refused at load.
#[test]
fn a_read_through_map_readable_answers_as_maps_own() {
    let mut i = interp_for(SRC);
    assert_eq!(run_int(&mut i, "getB"), run_int(&mut i, "ownGetB"), "get, through the interface and Map's own");
    assert_eq!(run_int(&mut i, "getB"), 2);
    assert_eq!(run_int(&mut i, "getZ"), -1, "an absent key is none()");
    assert!(run_bool(&mut i, "hasA"));
    assert!(!run_bool(&mut i, "hasZ"));
    for op in ["sz", "nKeys", "nValues", "nEntries"] {
        assert_eq!(run_int(&mut i, op), 2, "{op}()");
    }
    for op in ["keyA", "value2", "entryB2", "lawA", "lawZ"] {
        assert!(run_bool(&mut i, op), "{op}()");
    }
}

/// `getMany` answers the found entries in the order the keys are asked — not the map's — an
/// absent key dropped. BACK-OUT 4: refused at load.
#[test]
fn get_many_drops_absent_keys_in_input_order() {
    let mut i = interp_for(SRC);
    assert_eq!(run_int(&mut i, "many"), 21, "[z, b, q, a] finds b then a");
    assert_eq!(run_int(&mut i, "manyBack"), 12, "[a, q, b] finds a then b");
    assert_eq!(run_int(&mut i, "manyLen"), 2);
    assert_eq!(run_int(&mut i, "manyNone"), 0, "no key found");
    assert_eq!(run_int(&mut i, "manyEmpty"), 0, "no key asked");
    assert_eq!(run_int(&mut i, "manyAssoc"), 87, "the body over another carrier's `get`");
}

/// A reader written against `MapReadable` takes a `Map` and a carrier of the program's own, each
/// read by its own operations. BACK-OUT 4: refused at load.
#[test]
fn a_reader_against_the_interface_takes_any_carrier() {
    let mut i = interp_for(SRC);
    assert_eq!(run_int(&mut i, "generic"), 9, "lookup(m, a) = 1, lookup(m, zz) = -1");
    assert_eq!(run_int(&mut i, "genericAssoc"), 82, "lookup(assoc, b) = 8, lookup(m, b) = 2");
}

/// The bare goal on a read decides as `Map`'s own does: it holds where the key is there, is
/// refuted where it is not, and `not(…)` over it is the opposite.
/// BACK-OUT 3: `has` answers nothing and `notHas` holds; under 1 or 2 alone they pass, the other
/// leg answering them. Every other row passes under each: `hasNot` and `notHasNot` by the silent
/// false the back-out gives, `ownHas` (Map's own, host-mapped), `operand`, `valueSlot` and
/// `getOperand` (the value readings) and the `Assoc` rows (pinned to a bodied carrier) because
/// neither leg was theirs. BACK-OUT 4: refused at load.
#[test]
fn a_bare_read_goal_answers_as_maps_own() {
    let mut kb = load_kb_with(SRC);
    assert_rows(&mut kb, "test.h6323", &[
        ("has(?r)", HOLDS),
        ("hasNot(?r)", REFUTED),
        ("notHas(?r)", REFUTED),
        ("notHasNot(?r)", HOLDS),
        ("ownHas(?r)", HOLDS),
        ("hasAssoc(?r)", HOLDS),
        ("hasAssocNot(?r)", REFUTED),
        ("operand(?r)", HOLDS),
        ("valueSlot(true)", HOLDS),
        ("getOperand(?r)", HOLDS),
    ]);
}

/// A read goal with its result column — `MapReadable.get(m(), "b", ?v)` — answers the value, as
/// `Map.get(m(), "b", ?v)` does. BACK-OUT 2: the `getCol*`, `sizeCol` and `containsCol` rows
/// answer nothing (`containsCol(true)`, refuted, passes); `ownGetCol` and `manyCol` pass under it.
/// BACK-OUT 3: the same. BACK-OUT 4: refused at load.
///
/// No row puts the read's `Option` in a HEAD column: there, `V` is not read off the carrier `M`
/// (`rule r(?v) :- ?v <=> MapReadable.get(m(), "b")` too, and `?r <=> FiniteCollection.collect(…)`
/// over a `List`), and the open column is refused at the query. Not this ticket's: reported.
#[test]
fn a_read_goal_with_a_result_column_answers_as_maps_own() {
    let mut kb = load_kb_with(SRC);
    assert_rows(&mut kb, "test.h6323", &[
        ("getCol(?r)", HOLDS),
        ("getColAbsent(?r)", HOLDS),
        ("getColBound(2)", HOLDS),
        ("getColBound(?n)", HOLDS),
        ("ownGetCol(?r)", HOLDS),
        ("sizeCol(2)", HOLDS),
        ("containsCol(false)", HOLDS),
        ("containsCol(true)", REFUTED),
        ("manyCol(21)", HOLDS),
    ]);
}

/// A reader written against the interface in a GENERIC rule body — the goal's carrier the clause's
/// `M`, its dictionary the condition's — holds, is refuted and is negated as the carrier's own
/// read: over the program's `Assoc` definitely, over a `Map` conditionally on the typed head's
/// `domain` residual ([`UNDECIDED`]). BACK-OUT 2: `genAssoc`, `genAssocSize`, `genMap` and
/// `genMapSize` answer nothing and `notGenAssoc` holds — a proved falsehood — and `notGenMap`
/// holds definitely; `genAssocNot` passes, by the silent false. BACK-OUT 3: the same.
/// BACK-OUT 4: refused at load.
#[test]
fn a_generic_reader_decides_in_a_rule_body() {
    let mut kb = load_kb_with(SRC);
    assert_rows(&mut kb, "test.h6323", &[
        ("genAssoc(?r)", HOLDS),
        ("genAssocNot(?r)", REFUTED),
        ("notGenAssoc(?r)", REFUTED),
        ("genAssocSize(2)", HOLDS),
        ("genMap(?r)", UNDECIDED),
        ("notGenMap(?r)", UNDECIDED),
        ("genMapSize(2)", UNDECIDED),
    ]);
}

/// A map bound through a variable before the read: the clause of `hasK` / `getK` opens with it
/// ground, so WI-670's open-time refutation reads the goal through the same views as its run —
/// a false read refuted, a true one answered ([`UNDECIDED`], the typed head's residual). At a
/// type the clause leaves open (`hasU`) the caller's map decides, definitely.
/// BACK-OUT 2: `getVar` (the result-column view has no dictionary leg) and `viaU` answer nothing,
/// and `notViaU` holds — a proved falsehood. BACK-OUT 3: also `viaVar` answers nothing and
/// `notViaVar` holds definitely. `viaVarNot`, `getVarNot` and `viaUNot` pass under each, by the
/// silent false. BACK-OUT 4: refused at load.
#[test]
fn a_map_bound_through_a_variable_is_read_by_the_same_views() {
    let mut kb = load_kb_with(SRC);
    assert_rows(&mut kb, "test.h6323", &[
        ("viaVar(?r)", UNDECIDED),
        ("viaVarNot(?r)", REFUTED),
        ("notViaVar(?r)", UNDECIDED),
        ("getVar(?r)", UNDECIDED),
        ("getVarNot(?r)", REFUTED),
        ("viaU(?r)", HOLDS),
        ("viaUNot(?r)", REFUTED),
        ("notViaU(?r)", REFUTED),
    ]);
}

/// Two maps built apart with equal contents are equal — in another insertion order, and with a
/// key put and removed — and two that differ at a value are not; `not(…)` over the second holds.
/// MEASURED for 001, which takes `Map`'s `=` as its persistent map's: it compares entries
/// (WI-20261129-ZY2BQ), so these rows pass under every back-out, by design.
#[test]
fn two_maps_built_apart_with_equal_contents_are_equal() {
    let mut i = interp_for(EQ_SRC);
    assert!(run_bool(&mut i, "eq.eqBA"), "{{a: 1, b: 2}} = {{b: 2, a: 1}}");
    assert!(run_bool(&mut i, "eq.eqRemove"), "a key put and removed leaves no trace");
    assert!(!run_bool(&mut i, "eq.eqOther"), "{{a: 1, b: 2}} is not {{a: 1, b: 3}}");
    let mut kb = load_kb_with(EQ_SRC);
    assert_rows(&mut kb, "test.h6323.eq", &[("same(?r)", HOLDS), ("apart(?r)", REFUTED), ("notApart(?r)", HOLDS)]);
}

// ── WI-20261203-Y8V9P: `Set.sameElements` as a goal ────────────────────────

const SET_SRC: &str = r#"
namespace test.h6323.s
  import anthill.prelude.{Set, SortedSet, Int64}
  operation s123() -> SortedSet[T = Int64, O = Int64] =
    SortedSet.insert(SortedSet.insert(SortedSet.insert(SortedSet.empty[T = Int64, O = Int64](), 3), 1), 2)
  operation s23() -> SortedSet[T = Int64, O = Int64] =
    SortedSet.insert(SortedSet.insert(SortedSet.empty[T = Int64, O = Int64](), 3), 2)
  rule hSame(1) :- Set.sameElements({1, 2}, {2, 1})
  rule hApart(1) :- Set.sameElements({1, 2}, {3})
  rule hNot(1) :- not(Set.sameElements({1, 2}, {2, 1}))
  rule hNotApart(1) :- not(Set.sameElements({1, 2}, {3}))
  rule tSame(1) :- Set.sameElements(s123(), s123())
  rule tApart(1) :- Set.sameElements(s123(), s23())
  rule tNot(1) :- not(Set.sameElements(s123(), s123()))
  rule tMixed(1) :- Set.sameElements(s123(), {3, 2, 1})
  rule hValue(?x) :- ?x <=> Set.sameElements({1, 2}, {2, 1})
  rule hSubset(1) :- Set.subset({1, 2}, {2, 1})
end
"#;

/// `Set.sameElements` as a rule-body goal holds where it holds, is refuted where it does not, and
/// `not(…)` over it is the opposite — at a `HashSet` (the literals) and at a `SortedSet`.
/// BACK-OUT 1: `hSame`, `tSame` and `tMixed` answer nothing and `hNot` and `tNot` hold —
/// Y8V9P's measurement; BACK-OUT 3 the same. `hValue` (the value reading) and `hSubset` (a member
/// no equality binds, whose spelled view reads it) are its controls and pass under each.
#[test]
fn set_same_elements_as_a_goal_decides() {
    let mut kb = load_kb_with(SET_SRC);
    assert_rows(&mut kb, "test.h6323.s", &[
        ("hSame(?r)", HOLDS),
        ("hApart(?r)", REFUTED),
        ("hNot(?r)", REFUTED),
        ("hNotApart(?r)", HOLDS),
        ("tSame(?r)", HOLDS),
        ("tApart(?r)", REFUTED),
        ("tNot(?r)", REFUTED),
        ("tMixed(?r)", HOLDS),
        ("hValue(true)", HOLDS),
        ("hSubset(?r)", HOLDS),
    ]);
}
