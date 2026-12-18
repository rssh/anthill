//! WI-20261130-C77F3 — `SortedSet` provides `Set` where the provider its type binds at `O` is a
//! full `Ord` (decided with the user 2026-12-02), and the set literal's ladder gains its ordered
//! rung: `HashSet` where the element type has a `Hash`, else `SortedSet` where it has an `Ord`.
//!
//! THE LANGUAGE HALF: a provision's condition may name a NAMED REQUIREMENT SLOT of the providing
//! sort — `provides Set[T = T] :- O: Ord[T]` — and then asks about the provider a type binds at
//! that slot, not about a type. The plain `:- Ord[T]` asks whether `T` has an `Ord`, and `String`
//! has one, so it would make `SortedSet[T = String, O = ByLength]` a `Set` whatever `ByLength`
//! is (MEASURED before the form existed: `:- Ord[T]` loaded the coarse case, `:- Ord[T = O]`
//! asked about `ByLength`'s values and refused a real witness, `:- O: Ord[T]` did not parse).
//! The goal is asked of that provider alone: at a dispatch through the provision, at a value
//! converted to the spec, and at a direct call of a member of the provision's `where` block.
//!
//! The decision also renamed `SortedSet.union` — the tree's union of two sets of ONE ordering,
//! at any `O` — to `merge`: `Set.union` takes any `Set` second, and a provision binding
//! (`union = unionSet`) beside an own member of that name is an ambiguous dispatch by the
//! language's existing rule. The `SortedSet` suites (wi456, wi844, wi858, wi1094, wi1109) call
//! `merge` and are otherwise unchanged: their coarse rows are this file's controls.
//!
//! BACK-OUTS, each measured on the filtered run of this file (the source restored after each),
//! stated at the rows they fail; every other row passes under each:
//!  1. The slot goal searched — `requirement_goal` giving a `SlotWitness` entry no carrier
//!     (`typing/provision.rs`): two rows, the dispatch and the conversion of
//!     `a_slot_condition_is_asked_of_the_slots_provider_alone` loading, and
//!     `a_coarse_sorted_set_is_no_set`.
//!  2. The call-site frame's slot pin off — the `SlotWitness` arm searching
//!     (`typing/dict.rs`): one row, the direct call of a `where` member loading.
//!  3. The condition legs of `check_provision_binding_names` off (`typing/provision.rs`): the two
//!     rows of slot names and condition keys.
//!  4. `SortedSet`'s `provides Set[T = T] :- O: Ord[T]` removed (`sortedset.anthill`): the seven
//!     `SortedSet` rows; the five slot-condition rows, over their own provider, pass.
//!  5. The ladder's `SortedSet` rung removed (`typing/constructor.rs`): the two literal rows.
//!  6. The three fixes /code-review asked for, backed out together — a `where` member's frame
//!     arm `unreachable!` again (`typing/call_class.rs`), the scope's cover of a slot goal
//!     unfiltered (`typing/synth.rs`), a slot condition assumed as a plain one
//!     (`typing/coherence.rs`): exactly the three rows FOUND BY it, one each.

use anthill_core::eval::HostValue;
use anthill_core::kb::term_view::TermView;

use crate::common::{interp_for, load_errors_of, load_kb_with, pattern_answer_counts};

/// A spec, a coarse witness, a full one, and a provider conditioned on its slot's provider.
const SLOT_HEAD: &str = r#"
namespace test.c77f3
  import anthill.prelude.{WeakOrd, Ord, PartialOrd, Int64, String, Bool}
  sort Bag
    sort T = ?
    operation size(b: Self) -> Int64
  end
  sort ByLength
    provides WeakOrd[T = String]
    operation compare(a: String, b: String) -> Int64 = String.length(a) - String.length(b)
  end
  sort Descending
    provides Ord[T = Int64]
    operation compare(a: Int64, b: Int64) -> Int64 = b - a
  end
  sort MyBag
    sort T = ?
    requires O: WeakOrd[T]
    entity myBag(n: Int64)
    provides Bag[T = T] :- O: Ord[T] where
      operation size(b: MyBag[T = T, O = O]) -> Int64 = b.n
    end
  end
"#;

fn slot_program(extra: &str) -> String {
    format!("{SLOT_HEAD}{extra}\nend\n")
}

/// The slot holds where its provider is an `Ord`: `String`'s own, and the witness `Descending`.
const SLOT_HOLDS: &str = r#"
  operation viaSpec(b: Bag[T = Int64]) -> Int64 = Bag.size(b)
  operation atOwn() -> Int64 =
    let b: MyBag[T = String, O = String] = myBag(n: 2)
    Bag.size(b)
  operation atWitness() -> Int64 =
    let b: MyBag[T = Int64, O = Descending] = myBag(n: 3)
    Bag.size(b) + viaSpec(b) + MyBag.size(b)
"#;

fn run(i: &mut anthill_core::eval::Interpreter, op: &str) -> HostValue {
    i.call(op, &HostValue::all(&[]))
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

// ── the slot condition ────────────────────────────────────────────────────

/// Where the provider at `O` is an `Ord` the provision holds, through a dispatch, a conversion
/// to `Bag` and a direct call of the `where` member alike. Passes under back-outs 1–3 by design:
/// they widen, and nothing here is refused.
#[test]
fn a_slot_condition_holds_where_the_slots_provider_provides_the_spec() {
    let mut i = interp_for(&slot_program(SLOT_HOLDS));
    assert_eq!(run_int(&mut i, "test.c77f3.atOwn"), 2, "O = String");
    assert_eq!(run_int(&mut i, "test.c77f3.atWitness"), 9, "O = Descending, three routes");
}

/// `ByLength` provides `WeakOrd[T = String]` and no `Ord`, and `String` has one: the condition
/// is asked of `ByLength` and refused, at each route, naming it. BACK-OUT 1: the dispatch and the
/// conversion load. BACK-OUT 2: the direct call loads.
#[test]
fn a_slot_condition_is_asked_of_the_slots_provider_alone() {
    let coarse = "    let b: MyBag[T = String, O = ByLength] = myBag(n: 1)\n";
    let mut unrefused: Vec<(&str, Vec<String>)> = Vec::new();
    for (route, extra) in [
        ("a dispatch", format!("  operation c() -> Int64 =\n{coarse}    Bag.size(b)\n")),
        (
            "a conversion to the spec",
            format!(
                "  operation viaS(b: Bag[T = String]) -> Int64 = Bag.size(b)\n  \
                 operation c() -> Int64 =\n{coarse}    viaS(b)\n"
            ),
        ),
        ("a direct call of a `where` member", format!("  operation c() -> Int64 =\n{coarse}    MyBag.size(b)\n")),
    ] {
        let errs = load_errors_of(&slot_program(&extra));
        if !errs.iter().any(|e| e.contains("ByLength") && e.contains("Ord")) {
            unrefused.push((route, errs));
        }
    }
    assert!(unrefused.is_empty(), "each route refused, naming `ByLength` and `Ord`; not: {unrefused:?}");
}

/// A slot condition's slot is a NAMED requirement slot of the provider. BACK-OUT 3: both load
/// (the dispatch row's refusal stands for the plain parameter, so it is the slot's own refusal
/// that is asserted).
#[test]
fn a_slot_condition_names_a_named_requirement_slot() {
    for (what, cond, want) in [
        ("a plain type parameter", "P: Ord[T]", "names `P`, a type parameter of `test.c77f3.Slots` and no named requirement slot"),
        ("no parameter at all", "Q: Ord[T]", "names no type parameter of `test.c77f3.Slots`"),
    ] {
        let errs = load_errors_of(&format!(
            "namespace test.c77f3\n  import anthill.prelude.{{WeakOrd, Ord, Int64}}\n  \
             sort Tagged\n    sort T = ?\n    operation tag(b: Self) -> Int64\n  end\n  \
             sort Slots\n    sort T = ?\n    sort P = ?\n    requires O: WeakOrd[T]\n    \
             entity slots(n: Int64)\n    provides Tagged[T = T] :- {cond}\n    \
             operation tag(b: Slots[T = T, O = O, P = P]) -> Int64 = b.n\n  end\nend\n"
        ));
        assert!(errs.iter().any(|e| e.contains(want)), "{what}: refused saying `{want}`; got {errs:?}");
    }
}

/// A condition's bindings are held to its spec, as the provided spec's are — the plain form and
/// the slot form alike. MEASURED before: `provides Bag[T = T] :- Ord[T = T, Foo = O]` loaded, the
/// key read by nothing. BACK-OUT 3: both load.
#[test]
fn a_conditions_binding_its_spec_does_not_declare_is_refused() {
    for cond in ["Ord[T = T, Foo = O]", "O: Ord[T = T, Bar = T]"] {
        let src = slot_program("").replace("provides Bag[T = T] :- O: Ord[T] where", &format!("provides Bag[T = T] :- {cond} where"));
        let errs = load_errors_of(&src);
        let key = if cond.contains("Foo") { "`Foo`" } else { "`Bar`" };
        assert!(
            errs.iter().any(|e| e.contains("the condition `anthill.prelude.Ord[…]`") && e.contains(key)),
            "`:- {cond}`: refused naming {key}; got {errs:?}",
        );
    }
}

/// The reflect layer tells the two kinds apart: `provides_when` answers a plain condition,
/// `provides_when_at_slot` a slot one with its slot. Measured against the same fixture written
/// `:- Ord[T]`: the slot form moves the row from the first relation to the second. Passes under
/// back-outs 1–3 by design: the facts are the loader's.
#[test]
fn the_reflect_layer_reads_a_slot_condition_with_its_slot() {
    let plain = slot_program(SLOT_HOLDS).replace(
        "provides Bag[T = T] :- O: Ord[T] where",
        "provides Bag[T = T] :- Ord[T] where",
    );
    let mut at_slot = load_kb_with(&slot_program(SLOT_HOLDS));
    let mut at_type = load_kb_with(&plain);
    let slot_rows = "anthill.reflect.typing.provides_when_at_slot(test.c77f3.MyBag, ?s, ?slot, ?c)";
    let plain_rows = "anthill.reflect.typing.provides_when(test.c77f3.MyBag, ?s, ?c)";
    assert_eq!(pattern_answer_counts(&mut at_slot, slot_rows).0, 1, "`O: Ord[T]`, with its slot");
    assert_eq!(pattern_answer_counts(&mut at_type, slot_rows).0, 0, "`Ord[T]` has no slot");
    assert_eq!(
        pattern_answer_counts(&mut at_slot, plain_rows).0 + 1,
        pattern_answer_counts(&mut at_type, plain_rows).0,
        "a slot condition is not read as a plain one",
    );
}

/// A member of a slot-conditioned provision's `where` block calls through its frame, which holds
/// the slot condition: a call needing a dictionary resolves there. FOUND BY /code-review: the
/// frame walk took the slot condition for an operation's own clause and the loader panicked
/// ("unreachable"); with `:- Ord[T]` the same file loaded.
#[test]
fn a_where_member_of_a_slot_conditioned_provision_calls_through_its_frame() {
    let src = r#"
namespace test.c77f3.w
  import anthill.prelude.{WeakOrd, Ord, PartialEq, Eq, Int64, Bool}
  sort Bag
    sort T = ?
    operation has(b: Self, x: T) -> Bool
  end
  operation same[A](x: A, y: A) -> Bool requires Eq[T = A] = PartialEq.eq(x, y)
  operation cmp[A](x: A, y: A) -> Int64 requires WeakOrd[T = A] = WeakOrd.compare(x, y)
  sort MyBag
    sort T = ?
    requires O: WeakOrd[T]
    entity myBag(e: T)
    provides Bag[T = T] :- O: Ord[T] where
      operation has(b: MyBag[T = T, O = O], x: T) -> Bool =
        if same(b.e, x) then true else PartialEq.eq(cmp(b.e, x), 0)
    end
  end
  operation go() -> Bool =
    let b: MyBag[T = Int64, O = Int64] = myBag(e: 4)
    Bag.has(b, 4)
end
"#;
    let mut i = interp_for(src);
    assert!(run_bool(&mut i, "test.c77f3.w.go"), "has(myBag(4), 4)");
}

/// A requirement in scope does not answer a slot condition: `requires Ord[T = X]` says some
/// provider orders `X`, not that the provider at the slot does. And a slot bound to a parameter
/// of the enclosing declaration names no provider to ask, so it is refused whatever is in scope
/// (kernel-language, *A condition on a named slot's provider*). FOUND BY /code-review: the
/// anonymous requirement answered the goal, and `f(<a set ordered `ByLength` holding "zz">,
/// "aa")` returned `true`, membership by class.
#[test]
fn a_requirement_in_scope_does_not_answer_a_slot_condition() {
    for (what, requires) in [("an anonymous requirement", "Ord[T = X]"), ("one named for the slot's parameter", "Q: Ord[T = X]")] {
        let errs = load_errors_of(&format!(
            "namespace test.c77f3.q\n  import anthill.prelude.{{Set, SortedSet, Ord, Int64, Bool}}\n  \
             operation f[X, Q](s: SortedSet[T = X, O = Q], x: X) -> Bool requires {requires} = \
             Set.contains(s, x)\nend\n"
        ));
        assert!(
            errs.iter().any(|e| e.contains("anthill.prelude.Set.contains")),
            "{what}: the dispatch through `Set` is refused; got {errs:?}",
        );
    }
}

/// A provision's contract check holds a slot condition to slot conditions: a plain `:- Ord[T]`
/// does not entail an inner `:- O: Ord[T]`, while `:- O: Ord[T]` does, and plain entails plain
/// (the controls). FOUND BY /code-review: the plain condition entailed the slot one, so `Hi` was
/// claimed at `MyBag[T = Int64, O = ByLength]` where `Lo` does not hold.
#[test]
fn a_plain_condition_does_not_entail_a_slot_condition() {
    let program = |hi: &str, lo: &str| {
        format!(
            "namespace test.c77f3.e\n  import anthill.prelude.{{WeakOrd, Ord, Int64}}\n  \
             sort Lo\n    sort T = ?\n    operation lo(b: T) -> Int64\n  end\n  \
             sort Hi\n    sort T = ?\n    requires Lo[T = T]\n    operation hi(b: T) -> Int64\n  end\n  \
             sort MyBag\n    sort T = ?\n    requires O: WeakOrd[T]\n    entity myBag(n: Int64)\n    \
             provides Lo[T = MyBag[T = T, O = O]] :- {lo} where\n      \
             operation lo(b: MyBag[T = T, O = O]) -> Int64 = b.n\n    end\n    \
             provides Hi[T = MyBag[T = T, O = O]] :- {hi} where\n      \
             operation hi(b: MyBag[T = T, O = O]) -> Int64 = b.n\n    end\n  end\nend\n"
        )
    };
    let errs = load_errors_of(&program("Ord[T]", "O: Ord[T]"));
    assert!(
        errs.iter().any(|e| e.contains("only under `O: anthill.prelude.Ord")),
        "`:- Ord[T]` does not entail `:- O: Ord[T]`; got {errs:?}",
    );
    for (hi, lo) in [("O: Ord[T]", "O: Ord[T]"), ("Ord[T]", "Ord[T]")] {
        let errs = load_errors_of(&program(hi, lo));
        assert!(errs.is_empty(), "`:- {hi}` entails `:- {lo}`; got {errs:?}");
    }
}

// ── SortedSet through Set ─────────────────────────────────────────────────

const SET_SRC: &str = r#"
namespace test.c77f3.s
  import anthill.prelude.{Set, SortedSet, HashSet, Int64, Bool, List}
  operation s123() -> SortedSet[T = Int64, O = Int64] =
    SortedSet.insert(SortedSet.insert(SortedSet.insert(SortedSet.empty[T = Int64, O = Int64](), 3), 1), 2)
  operation s23() -> SortedSet[T = Int64, O = Int64] =
    SortedSet.insert(SortedSet.insert(SortedSet.empty[T = Int64, O = Int64](), 3), 2)
  operation e() -> SortedSet[T = Int64, O = Int64] = SortedSet.empty[T = Int64, O = Int64]()
  operation n(s: Set[T = Int64]) -> Int64 = List.length(Set.elements(s))

  operation has2() -> Bool = Set.contains(s123(), 2)
  operation has9() -> Bool = Set.contains(s123(), 9)
  operation ins() -> Bool = Set.contains(Set.insert(s23(), 7), 7)
  operation sub() -> Bool = Set.subset(s23(), s123())
  operation subNot() -> Bool = Set.subset(s123(), s23())
  operation same() -> Bool = Set.sameElements(s123(), s123())
  operation apart() -> Bool = Set.sameElements(s123(), s23())
  operation eqSelf() -> Bool = s123() = s123()
  operation uni() -> Int64 = n(Set.union(s23(), s123()))
  operation inter() -> Int64 = n(Set.intersection(s123(), s23()))
  operation diff() -> Int64 = n(Set.difference(s123(), s23()))
  operation interAt() -> Bool = Set.contains(Set.intersection(s123(), s23()), 2)
  operation diffAt() -> Bool = Set.contains(Set.difference(s123(), s23()), 1)

  operation mixed() -> Bool = Set.sameElements(s123(), {1, 2, 3})
  operation mixedBack() -> Bool = Set.sameElements({3, 2, 1}, s123())
  operation mixedApart() -> Bool = Set.sameElements({1, 2}, s123())
  operation mixedSub() -> Bool = Set.subset({2}, s23())

  operation lawContains() -> Bool = Set.contains(e(), 1)
  operation lawSubset() -> Bool = Set.subset(e(), s23())
  operation lawUnionLeft() -> Int64 = n(Set.union(e(), s23()))
  operation lawUnionRight() -> Int64 = n(Set.union(s23(), e()))

  rule rHas(1) :- Set.contains(s123(), 2)
  rule rHasNot(1) :- Set.contains(s123(), 9)
  rule rIns(1) :- Set.contains(Set.insert(s23(), 7), 7)
  rule rSub(1) :- Set.subset(s23(), s123())
  rule rSubNot(1) :- Set.subset(s123(), s23())
  rule rSame(?x) :- ?x <=> Set.sameElements(s123(), s123())
  rule rApart(?x) :- ?x <=> Set.sameElements(s123(), s23())
  operation asSet(s: Set[T = Int64]) -> Set[T = Int64] = s
  rule rEq(1) :- asSet(s123()) = asSet(s123())
  rule rEqApart(1) :- asSet(s123()) = asSet(s23())
  rule rUni(?n) :- ?n <=> uni()
  rule rInter(?n) :- ?n <=> inter()
  rule rDiff(?n) :- ?n <=> diff()
  rule rUniHas(1) :- Set.contains(Set.union(s23(), s123()), 1)
  rule rInterHas(1) :- Set.contains(Set.intersection(s123(), s23()), 1)
  rule rDiffHas(1) :- Set.contains(Set.difference(s123(), s23()), 1)
  rule rMixed(1) :- Set.sameElements(s123(), {3, 2, 1}) = true
  rule rMixedBack(1) :- Set.sameElements({3, 2, 1}, s123()) = true
  rule rMixedNot(1) :- not(Set.sameElements(s123(), {3, 2, 1}) = true)
  rule rMixedApart(1) :- Set.sameElements(s123(), {3, 2}) = true
  rule rMixedAtSet(1) :- asSet(s123()) = {3, 2, 1}
end
"#;

const HOLDS: (usize, usize) = (1, 1);
const REFUTED: (usize, usize) = (0, 0);
const UNDECIDED: (usize, usize) = (0, 1);

/// Each `Set` operation on a `SortedSet` value answers its value in an operation body.
/// BACK-OUT 4: refused at load ("does not provide").
#[test]
fn set_operations_answer_on_a_sorted_set_in_an_operation_body() {
    let mut i = interp_for(SET_SRC);
    for (op, want) in [
        ("has2", true),
        ("has9", false),
        ("ins", true),
        ("sub", true),
        ("subNot", false),
        ("same", true),
        ("apart", false),
        ("eqSelf", true),
        ("interAt", true),
        ("diffAt", true),
    ] {
        assert_eq!(run_bool(&mut i, &format!("test.c77f3.s.{op}")), want, "{op}()");
    }
    for (op, want) in [("uni", 3), ("inter", 2), ("diff", 1)] {
        assert_eq!(run_int(&mut i, &format!("test.c77f3.s.{op}")), want, "{op}()");
    }
}

/// …and in a rule body. BACK-OUT 4: refused at load.
#[test]
fn set_operations_answer_on_a_sorted_set_in_a_rule_body() {
    let mut kb = load_kb_with(SET_SRC);
    for (rule, want) in [
        ("rHas", HOLDS),
        ("rHasNot", REFUTED),
        ("rIns", HOLDS),
        ("rSub", HOLDS),
        ("rSubNot", REFUTED),
        ("rEq", HOLDS),
    ] {
        assert_eq!(pattern_answer_counts(&mut kb, &format!("test.c77f3.s.{rule}(?r)")), want, "{rule}");
    }
    // `sameElements` read as a value. As a GOAL it decides since WI-20261203-Y8V9P
    // (`wi_h6323_map_readable_test::set_same_elements_as_a_goal_decides`, these sets among its rows).
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.s.rSame(true)"), HOLDS, "rSame(true)");
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.s.rApart(false)"), HOLDS, "rApart(false)");
    // WI-20261130-VB19N's shape, as QCJ0B pins it at `HashSet`: a call's result used at `Set`
    // in a rule body is not paired, so `=` over two that differ is UNDECIDED, never false.
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.s.rEqApart(?r)"), UNDECIDED, "rEqApart");
    for (rule, want) in [("rUni", 3), ("rInter", 2), ("rDiff", 1)] {
        assert_eq!(
            pattern_answer_counts(&mut kb, &format!("test.c77f3.s.{rule}({want})")),
            HOLDS,
            "{rule}({want})",
        );
    }
    // WI-20261130-VB19N, as QCJ0B pins it at `HashSet` (`rInter` there): a two-set member's
    // result used at `Set` again in the rule's own goal is not paired, so the goal is UNDECIDED,
    // never false — `Set.contains(Set.union({1}, {2}), 2)` is undecided at `HashSet` too
    // (measured). These move to their truth with that ticket.
    for rule in ["rUniHas", "rInterHas", "rDiffHas"] {
        assert_eq!(pattern_answer_counts(&mut kb, &format!("test.c77f3.s.{rule}(?r)")), UNDECIDED, "{rule}");
    }
}

/// A `HashSet` and a `SortedSet` holding the same elements are one set, either way round, and
/// `not(...)` over it fails. BACK-OUT 4: refused at load.
#[test]
fn a_hash_set_and_a_sorted_set_of_the_same_elements_are_one_set() {
    let mut i = interp_for(SET_SRC);
    assert!(run_bool(&mut i, "test.c77f3.s.mixed"), "sorted = hashed");
    assert!(run_bool(&mut i, "test.c77f3.s.mixedBack"), "hashed = sorted");
    assert!(!run_bool(&mut i, "test.c77f3.s.mixedApart"), "{{1, 2}} is not {{1, 2, 3}}");
    assert!(run_bool(&mut i, "test.c77f3.s.mixedSub"), "{{2}} ⊆ {{2, 3}}");
    let mut kb = load_kb_with(SET_SRC);
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.s.rMixed(?r)"), HOLDS, "rule body");
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.s.rMixedBack(?r)"), HOLDS, "rule body, hashed first");
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.s.rMixedNot(?r)"), REFUTED, "not(...)");
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.s.rMixedApart(?r)"), REFUTED, "{{1, 2, 3}} is not {{2, 3}}");
    // VB19N again: `=` at `Set` over a call's result, undecided and never false.
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.s.rMixedAtSet(?r)"), UNDECIDED, "`=` at `Set`");
}

/// `Set`'s laws over `empty()` at `SortedSet`'s carrier: each answers what the law says, whether
/// the `@[simp]` rewrite or the member reaches it (the two agree, so the value is what is
/// driven). BACK-OUT 4: refused at load.
#[test]
fn sets_laws_over_empty_hold_at_sorted_set() {
    let mut i = interp_for(SET_SRC);
    assert!(!run_bool(&mut i, "test.c77f3.s.lawContains"), "contains(empty(), _) = false");
    assert!(run_bool(&mut i, "test.c77f3.s.lawSubset"), "subset(empty(), _) = true");
    assert_eq!(run_int(&mut i, "test.c77f3.s.lawUnionLeft"), 2, "union(empty(), s) = s");
    assert_eq!(run_int(&mut i, "test.c77f3.s.lawUnionRight"), 2, "union(s, empty()) = s");
}

/// A `SortedSet` under a coarse order is no `Set`: refused at a `Set` place, naming its
/// provider. Its own operations still serve it — `merge` and `contains` by class (the wi1109
/// controls). BACK-OUT 1: the `Set` place loads. BACK-OUT 4: refused as no `Set` at all, naming
/// neither `ByLength` nor `Ord`.
#[test]
fn a_coarse_sorted_set_is_no_set() {
    const COARSE: &str = "namespace test.c77f3.c\n  \
        import anthill.prelude.{Set, SortedSet, WeakOrd, Int64, String, Bool, List}\n  \
        sort ByLength\n    provides WeakOrd[T = String]\n    \
        operation compare(a: String, b: String) -> Int64 = String.length(a) - String.length(b)\n  end\n  \
        operation zz() -> SortedSet[T = String, O = ByLength] = SortedSet.insert(SortedSet.empty[T = String, O = ByLength](), \"zz\")\n";
    let errs = load_errors_of(&format!(
        "{COARSE}  operation c() -> Bool = Set.contains(zz(), \"aa\")\nend\n"
    ));
    assert!(
        errs.iter().any(|e| e.contains("ByLength") && e.contains("Ord")),
        "a coarse set at `Set` is refused naming its provider; got {errs:?}",
    );
    let mut i = interp_for(&format!(
        "{COARSE}  operation byClass() -> Bool = SortedSet.contains(zz(), \"aa\")\n  \
         operation merged() -> Int64 = List.length(SortedSet.toList(SortedSet.merge(zz(), \
         SortedSet.insert(SortedSet.empty[T = String, O = ByLength](), \"aa\"))))\nend\n"
    ));
    assert!(run_bool(&mut i, "test.c77f3.c.byClass"), "`aa` is in `zz`'s class");
    assert_eq!(run_int(&mut i, "test.c77f3.c.merged"), 1, "one class survives the merge");
}

// ── the literal's ordered rung ────────────────────────────────────────────

/// `Tag` has an `Ord` and no `Hash` — its `extra` field is a `HashSet`, which has none — so its
/// literal is a `SortedSet` ordered by `Tag`'s `Ord`: deduplicated, read back ascending, and equal
/// to its permutation in an operation body and a rule body, `not(...)` failing. BACK-OUT 5:
/// refused at load, the ladder naming `HashSet` alone.
const ORD_ONLY: &str = r#"
namespace test.c77f3.l
  import anthill.prelude.{Set, SortedSet, HashSet, Int64, Bool, List, Ord, PartialOrd}
  import anthill.prelude.List.{cons, nil}
  sort Tag
    entity tag(k: Int64, extra: HashSet[T = Int64])
    provides PartialOrd[T = Self, partialCompare = anthill.prelude.WeakOrd.partialCompareByCompare]
    provides Ord[T = Self]
    operation compare(a: Tag, b: Tag) -> Int64 = a.k - b.k
  end
  operation tg(k: Int64) -> Tag = tag(k: k, extra: HashSet.empty[T = Int64]())
  operation cs() -> Set[T = Tag] =
    let s: Set[T = Tag] = {tg(3), tg(1), tg(2), tg(1)}
    s
  operation count() -> Int64 = List.length(Set.elements(cs()))
  operation firstK() -> Int64 =
    match Set.elements(cs())
      case cons(h, _) -> h.k
      case nil() -> 0
  operation same() -> Bool = {tg(1), tg(3)} = {tg(3), tg(1)}
  operation atSorted() -> Bool =
    let s: SortedSet[T = Tag, O = Tag] = {tg(2), tg(1)}
    SortedSet.contains(s, tg(1))
  rule rSame(1) :- {tg(1), tg(3)} = {tg(3), tg(1)}
  rule rNot(1) :- not({tg(1), tg(3)} = {tg(3), tg(1)})
end
"#;

#[test]
fn a_literal_of_an_element_with_ord_and_no_hash_is_a_sorted_set() {
    let mut i = interp_for(ORD_ONLY);
    assert_eq!(run_int(&mut i, "test.c77f3.l.count"), 3, "one `tg(1)`");
    assert_eq!(run_int(&mut i, "test.c77f3.l.firstK"), 1, "ascending under `Tag`'s `Ord`");
    assert!(run_bool(&mut i, "test.c77f3.l.same"), "a permutation is the same set");
    assert!(run_bool(&mut i, "test.c77f3.l.atSorted"), "a literal at `SortedSet` is built by it");
    let mut kb = load_kb_with(ORD_ONLY);
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.l.rSame(?r)"), HOLDS, "rule body");
    assert_eq!(pattern_answer_counts(&mut kb, "test.c77f3.l.rNot(?r)"), REFUTED, "not(...)");
}

/// An element with `Eq` alone has neither rung: refused naming both. BACK-OUT 5: the refusal names
/// `HashSet` alone.
#[test]
fn a_literal_of_an_element_with_neither_hash_nor_ord_names_both_rungs() {
    let errs = load_errors_of(
        "namespace test.c77f3.n\n  import anthill.prelude.{Set, HashSet, Int64}\n  \
         sort Plain\n    entity plain(k: Int64, extra: HashSet[T = Int64])\n  end\n  \
         operation cs() -> Set[T = Plain] =\n    \
         let s: Set[T = Plain] = {plain(k: 1, extra: HashSet.empty[T = Int64]())}\n    s\nend\n",
    );
    assert!(
        errs.iter().any(|e| e.contains("no provider of `Set` to build it")
            && e.contains("anthill.prelude.HashSet")
            && e.contains("anthill.prelude.SortedSet")
            && e.contains("anthill.prelude.Ord")
            && e.contains("`Plain` provides none of them")),
        "refused naming both rungs; got {errs:?}",
    );
}
