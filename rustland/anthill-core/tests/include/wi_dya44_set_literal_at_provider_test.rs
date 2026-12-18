//! WI-20261130-DYA44 — a set literal is built by a provider of `Set` (WI-20260926-QCJ0B's
//! ladder, WI-20261130-C77F3's ordered rung) and, at a place typed by a provider, by that provider
//! at the parameters the place writes (decided with the user 2026-12-03): `let s: SortedSet[T =
//! Int64, O = Descending] = {1, 3, 2}` is a set ordered `Descending`. MEASURED before: built at the
//! element's own `Ord` and refused against the place ("expected SortedSet[T = Int64, O =
//! Descending], got SortedSet[T = Int64, O = Int64]"). The provider named, its own `requires` are
//! the construction's to meet: a coarse `O = ByLength` is a `SortedSet` of classes, and a
//! `HashSet` of an element with no `Hash` is refused by `HashSet`'s requirement.
//!
//! The codec half — a value at `Set` read through the ladder and written from any provider's
//! value — is `wi_scpw9_set_map_spec_values_test`'s set rows, restated by this ticket.
//!
//! BACK-OUTS, measured on the filtered runs of the set suites (`_set_`: this file, SCPW9's,
//! QCJ0B's, C77F3's), the source restored after each:
//!  1. The place's parameters not carried into the construction (`desugar_set_literal`'s
//!     `bindings` holding `T` alone): the two rows over `SRC`, refused at load.
//!  2. A place typed by a provider held to the ladder's rung (`set_literal_provider`'s early
//!     return removed): `words()` is refused (`Word` has no `Ord`), so the two rows over `SRC`,
//!     and the `HashSet[T = Pt]` row is refused by the ladder.
//!  3. A `{…}` slot read as declaring its element type only where `Set` heads it
//!     (`declared_element_type`, measured alone): `descArg()`'s argument is built by the ladder's
//!     `HashSet` and refused at `firstOf`'s `SortedSet` parameter, so the two rows over `SRC`.
//!  `a_literal_at_set_is_built_by_the_ladders_provider` passes under each by design.

use anthill_core::eval::HostValue;
use anthill_core::kb::term_view::{TermView, ViewHead};

use crate::common::{interp_for, load_errors_of, load_kb_with, pattern_answer_counts};

const SRC: &str = r#"
namespace test.dya44
  import anthill.prelude.{Set, SortedSet, HashSet, WeakOrd, Ord, PartialOrd, Int64, Bool, List, String}
  import anthill.prelude.List.{cons, nil}
  sort Descending
    provides Ord[T = Int64]
    operation compare(a: Int64, b: Int64) -> Int64 = b - a
  end
  sort ByLength
    provides WeakOrd[T = String]
    operation compare(a: String, b: String) -> Int64 = String.length(a) - String.length(b)
  end
  operation firstOf(s: SortedSet[T = Int64, O = Descending]) -> Int64 =
    match SortedSet.toList(s)
      case cons(h, _) -> h
      case nil() -> 0
  operation desc() -> Int64 =
    let s: SortedSet[T = Int64, O = Descending] = {1, 3, 2}
    firstOf(s)
  operation descArg() -> Int64 = firstOf({1, 3, 2})
  operation descEmpty() -> Int64 =
    let s: SortedSet[T = Int64, O = Descending] = {}
    List.length(SortedSet.toList(s))
  operation descAtSet() -> Bool =
    let s: SortedSet[T = Int64, O = Descending] = {1, 3, 2}
    Set.contains(s, 3)
  operation byLength() -> Int64 =
    let s: SortedSet[T = String, O = ByLength] = {"aa", "zz", "b"}
    List.length(SortedSet.toList(s))
  operation ascending() -> Int64 =
    let s: SortedSet[T = Int64] = {3, 1, 2}
    match SortedSet.toList(s)
      case cons(h, _) -> h
      case nil() -> 0
  rule rDesc(?n) :- ?n <=> desc()

  -- An element with no `Ord` of its own (a `PartialOrd`, which `WeakOrd` asks), and a witness
  -- ordering it weakly.
  sort Word
    entity word(s: String)
    provides PartialOrd[T = Self, partialCompare = WeakOrd.partialCompareByCompare]
  end
  sort ByWordLength
    provides WeakOrd[T = Word]
    operation compare(a: Word, b: Word) -> Int64 = String.length(a.s) - String.length(b.s)
  end
  operation words() -> Int64 =
    let s: SortedSet[T = Word, O = ByWordLength] = {word(s: "aa"), word(s: "b"), word(s: "zz")}
    List.length(SortedSet.toList(s))
end
"#;

fn run_int(src: &str, op: &str) -> i64 {
    let mut i = interp_for(src);
    let v = i
        .call(&format!("test.dya44.{op}"), &HostValue::all(&[]))
        .unwrap_or_else(|e| panic!("{op}(): {e:?}"))
        .value;
    v.literal_int64(i.kb()).unwrap_or_else(|| panic!("{op}(): not an Int64: {v:?}"))
}

/// A literal at `SortedSet[T = Int64, O = Descending]` is ordered `Descending`; empty, it is an
/// empty set of that type; at `Set` it is the set it is. A coarse `O = ByLength` is a set of
/// classes, and so is one over an element with no `Ord` at all, `O = ByWordLength`: the provider
/// named, what its construction asks is the provider's own `requires` — `O`'s `WeakOrd` — and not
/// the ladder's rung. `O` left unwritten is the construction's to infer, the element's own `Ord`.
/// BACK-OUT 1: refused at load. BACK-OUT 2: the `ByWordLength` row is refused (`Word` has no
/// `Ord`, which the ladder's rung asks).
#[test]
fn a_literal_at_a_place_typed_by_a_provider_is_built_at_what_it_writes() {
    assert_eq!(run_int(SRC, "desc"), 3, "the first of {{1, 3, 2}} ordered `Descending`");
    assert_eq!(run_int(SRC, "descEmpty"), 0, "`{{}}` at the provider's type");
    assert_eq!(run_int(SRC, "byLength"), 2, "two classes of length among three strings");
    assert_eq!(run_int(SRC, "words"), 2, "two classes of length among three words");
    assert_eq!(run_int(SRC, "ascending"), 1, "`O` unwritten: the element's own `Ord`");
    let mut i = interp_for(SRC);
    let v = i.call("test.dya44.descAtSet", &HostValue::all(&[])).expect("descAtSet runs").value;
    assert_eq!(v.literal_bool(i.kb()), Some(true), "a `Descending` set used as a `Set`");
    let mut kb = load_kb_with(SRC);
    assert_eq!(pattern_answer_counts(&mut kb, "test.dya44.rDesc(3)"), (1, 1), "in a rule body's citation");
}

/// A literal handed to a parameter typed by a provider is built at that parameter's type.
/// BACK-OUTS 1 and 3: refused at load (3, `declared_element_type`, is this row's own).
#[test]
fn a_literal_argument_at_a_provider_typed_parameter() {
    assert_eq!(run_int(SRC, "descArg"), 3);
}

/// `{1, 2}` at `Set[T = Int64]` is a `HashSet`, and at an element with an `Ord` and no `Hash` a
/// `SortedSet`: the value the literal builds, read at `Set`, is the provider's value paired.
/// Passes under each back-out by design: no place names a provider.
#[test]
fn a_literal_at_set_is_built_by_the_ladders_provider() {
    let src = r#"
namespace test.dya44.l
  import anthill.prelude.{Set, HashSet, Int64, PartialOrd, Ord}
  sort Tag
    entity tag(k: Int64, extra: HashSet[T = Int64])
    provides PartialOrd[T = Self, partialCompare = anthill.prelude.WeakOrd.partialCompareByCompare]
    provides Ord[T = Self]
    operation compare(a: Tag, b: Tag) -> Int64 = a.k - b.k
  end
  operation ints() -> Set[T = Int64] =
    let s: Set[T = Int64] = {1, 2}
    s
  operation tags() -> Set[T = Tag] =
    let s: Set[T = Tag] = {tag(k: 2, extra: HashSet.empty[T = Int64]()), tag(k: 1, extra: HashSet.empty[T = Int64]())}
    s
end
"#;
    let mut i = interp_for(src);
    for (op, node) in [("ints", "anthill.prelude.HashSet.hashSet"), ("tags", "anthill.prelude.SortedSet.bin")] {
        let v = i.call(&format!("test.dya44.l.{op}"), &HostValue::all(&[])).unwrap_or_else(|e| panic!("{op}: {e:?}")).value;
        let kb = i.kb();
        let instance = kb.resolve_symbol("anthill.realization.runtime.Instance");
        assert!(matches!(v.head(kb), ViewHead::Functor { functor, .. } if functor == instance), "{op}: a pair, {v:?}");
        let inner = v.pos_arg(kb, 1).expect("the pair's value").to_value();
        assert!(
            matches!(inner.head(kb), ViewHead::Functor { functor, .. } if kb.qualified_name_of(functor) == node),
            "{op}: built by `{node}`'s provider, {inner:?}"
        );
    }
}

/// The provider named, its requirement is the construction's: a `HashSet` of an element with no
/// `Hash` is refused naming `Hash`, not the ladder. BACK-OUT 2: refused naming the ladder.
#[test]
fn a_literal_at_a_hash_set_of_an_element_with_no_hash_is_refused_by_its_requirement() {
    let errs = load_errors_of(
        "namespace test.dya44.h\n  import anthill.prelude.{HashSet, Int64, Bool, Eq, PartialEq}\n  \
         sort Pt\n    entity pt(x: Int64)\n    provides PartialEq[T = Pt]\n    provides Eq[T = Pt]\n    \
         operation eq(a: Pt, b: Pt) -> Bool = a.x = b.x\n  end\n  \
         operation f() -> Bool =\n    let s: HashSet[T = Pt] = {pt(x: 1)}\n    HashSet.contains(s, pt(x: 1))\nend\n",
    );
    assert!(
        errs.iter().any(|e| e.contains("anthill.prelude.Hash"))
            && !errs.iter().any(|e| e.contains("no provider of `Set` to build it")),
        "refused by `HashSet`'s `Hash`, and not by the ladder; got {errs:?}",
    );
}
