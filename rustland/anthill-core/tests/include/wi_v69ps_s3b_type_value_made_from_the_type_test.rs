//! WI-20261127-V69PS, proposal 077 S3b, the step after 6b++ — `TypeValue` MADE FROM THE TYPE, WITH
//! ONE SEARCH (decided with the user 2026-12-15, "Next step, with search").
//!
//! A goal `TypeValue[T = τ]` at a sort's type is answered by an instance made from `τ` where the
//! call needs it (`synth::sort_type_value_instance`): the sort, and one sub-instance per type
//! parameter in declaration order. No provision of `TypeValue` is stored, and nothing the sort
//! requires is asked of it ("TypeValue is not a provision", the user, 2026-12-15: "For each type
//! we can generate TypeValue. That's all."). With one search, every `requires` of a sort with no
//! constructors searches for a provider, and a requirement of a spec with no parameter that
//! writes its carrier (`requires Sp[A]`, WI-407) is answered by that carrier's provider.
//!
//! The design record: `docs/design/077-s3b-check-member.md`, from "The next step: `TypeValue` made
//! from the type, with one search" to "The step, the rest". Each test names its back-outs.
//!
//! A CALL IS HELD TO THE `requires` OF THE TYPES IT NAMES (decided with the user 2026-12-16: "We
//! should refuse when load call, for each we can't find provider"). Under one search a sort's
//! `requires` asks for a provider, and a provision whose carrier's `requires` fails is taken out
//! (proposal 078 §2) — so where nothing provides `Animal`, `Desc[T = Cat]` under `Cat requires
//! Animal` was answered by `AnimalDesc`'s `Desc[T = Animal]`, as if `Cat` were any animal. It is
//! refused at load, at the call, as a construction of a `Cat` is; a provider's own `requires`
//! stays a condition of its provision. `synth::unmet_requirement_of_a_named_type`; the record,
//! "A call is held to the `requires` of the types it names".

use anthill_core::eval::{self, HostValue, Interpreter, Value};
use anthill_core::kb::load::{self, LoadOptions};

use crate::common::{
    assert_refused_naming, interp_for, load_errors_of, load_in_a_later_call, load_kb_with,
    query_unary, rendered_load_errors, run_int64, show_value,
};

/// Each `(op, want)`: the nullary operation `op` of `src` answers the type shown as `want`. A
/// type application is shown with its arguments in the order the term holds them, which for
/// `Function` puts `E` first.
fn assert_types(src: &str, rows: &[(&str, &str)]) {
    let mut interp = interp_for(src);
    for (op, want) in rows {
        let v = interp
            .call(op, &HostValue::all(&[]))
            .map(|h| h.value)
            .unwrap_or_else(|e| panic!("{op}: {e}"));
        assert_eq!(show_value(interp.kb(), &v), *want, "{op}");
    }
}

/// A SORT'S `TypeValue` IS ITS OWN, WHATEVER IT REQUIRES. `Cat requires Animal`, which nothing
/// provides; `Base3 requires Base2`; `BT2 requires Base3`. Each answers itself.
///
/// FAILS at `1ae906acf` with one search on: `Animal`, `Base2`, `Base2`. There a sort's stored
/// `TypeValue` row carried the sort's own `requires` as conditions; under one search the
/// condition failed, the row was taken out, and the required sort's row, which fits a goal at
/// its sub-sort, answered (MEASURED 2026-12-16). Passes at `1ae906acf` without one search, by
/// design: no `requires` of a sort with no constructors was searched there.
#[test]
fn a_sorts_type_value_is_its_own_whatever_it_requires() {
    let src = r#"
namespace test.tvmade.own
  import anthill.prelude.{Int64, Type}
  import anthill.reflect.{TypeValue}
  sort Animal end
  sort Cat
    requires Animal
    entity cat
  end
  sort Base2 end
  sort Base3
    requires Base2
  end
  sort BT2
    entity bt2(n: Int64)
    requires Base3
  end
  operation tvCat() -> Type = TypeValue.type_value[T = Cat]()
  operation tvBase3() -> Type = TypeValue.type_value[T = Base3]()
  operation tvBT2() -> Type = TypeValue.type_value[T = BT2]()
end
"#;
    assert_types(
        src,
        &[
            ("test.tvmade.own.tvCat", "Cat"),
            ("test.tvmade.own.tvBase3", "Base3"),
            ("test.tvmade.own.tvBT2", "BT2"),
        ],
    );
}

/// EVERY TYPE ANSWERS ITSELF: a spec something provides, a sort applied in full and in part, a
/// sort applied to nothing, a nested application, an arrow (the `Function` it is), `Nothing`, a
/// tuple, and a type built over a caller's parameter.
///
/// FAILS with a spec given no `TypeValue` (`type_value_is_made_for` false for a sort a `provides`
/// names): the program is refused at load at each call over `Shape` (MEASURED). So it did at
/// `1ae906acf` with one search on, where the stored derivation made no row for a spec.
#[test]
fn every_type_answers_itself() {
    let src = r#"
namespace test.tvmade.shapes
  import anthill.prelude.{Int64, Bool, Type, Option, List, Nothing}
  import anthill.reflect.{TypeValue}
  sort Shape end
  sort ShapeProvider
    provides Shape
  end
  sort Pair[A, B]
    entity pair(a: A, b: B)
  end
  sort Wrap[T]
    entity wrap(v: T)
  end
  operation tvShape() -> Type = TypeValue.type_value[T = Shape]()
  operation tvPair() -> Type = TypeValue.type_value[T = Pair[A = Int64, B = Shape]]()
  operation tvPairHalf() -> Type = TypeValue.type_value[T = Pair[A = Int64]]()
  operation tvOption() -> Type = TypeValue.type_value[T = Option]()
  operation tvNested() -> Type = TypeValue.type_value[T = Wrap[T = List[T = Option[T = Bool]]]]()
  operation tvArrow() -> Type = TypeValue.type_value[T = (Int64) -> Bool]()
  operation tvNothing() -> Type = TypeValue.type_value[T = Nothing]()
  operation tvTuple() -> Type = TypeValue.type_value[T = (Int64, Shape)]()
  operation tvAt[P]() -> Type requires TypeValue[T = P] = TypeValue.type_value[T = Wrap[T = P]]()
  operation tvGeneric() -> Type = tvAt[P = Pair[A = Shape, B = Bool]]()
end
"#;
    assert_types(
        src,
        &[
            ("test.tvmade.shapes.tvShape", "Shape"),
            ("test.tvmade.shapes.tvPair", "Pair[A = Int64, B = Shape]"),
            ("test.tvmade.shapes.tvPairHalf", "Pair[A = Int64]"),
            ("test.tvmade.shapes.tvOption", "Option"),
            ("test.tvmade.shapes.tvNested", "Wrap[T = List[T = Option[T = Bool]]]"),
            ("test.tvmade.shapes.tvArrow", "Function[E = {}, A = Int64, B = Bool]"),
            ("test.tvmade.shapes.tvNothing", "Nothing"),
            ("test.tvmade.shapes.tvTuple", "(Int64, Shape)"),
            ("test.tvmade.shapes.tvGeneric", "Wrap[T = Pair[A = Shape, B = Bool]]"),
        ],
    );
}

/// A REQUIREMENT'S WRITTEN CARRIER CHOOSES THE PROVIDER. On a spec with no parameter, the
/// positional of `requires Sp[A]` is the provider's carrier (WI-407): at the call, the sort the
/// call binds `A` to. `Van`'s provision holds only under `Gate[T = Van]`, which nothing provides:
/// `req(car(n: 1))` takes `Car`'s and answers 1, and `req(van(n: 1))` is refused naming the
/// condition beneath `Van`'s. With both provisions plain, each call answers.
///
/// FAILS with the carrier not read (`written_requirement_carrier` answering nothing):
/// `req(van(n: 1))` loads, answered by `Car`'s provision, the one whose condition holds
/// (MEASURED). Without it, `wi_m32c2`'s plain calls were refused, "constructing `Sp` is ambiguous
/// among providers: Car, Van" (MEASURED, its `the_slot_declares_at_every_placement_of_the_call`).
#[test]
fn a_requirements_written_carrier_chooses_the_provider() {
    let program = |van_provides: &str, calls: &str| {
        format!(
            "namespace test.tvmade.carrier\n  import anthill.prelude.{{Int64}}\n  sort Sp\n    operation \
             size(s: Sp) -> Int64\n  end\n  sort Gate\n    sort T = ?\n    operation gate(x: T) -> \
             Int64\n  end\n  sort Car\n    entity car(n: Int64)\n    provides Sp\n    operation \
             size(c: Car) -> Int64 = 40\n  end\n  sort Van\n    entity van(n: Int64)\n    \
             {van_provides}\n    operation size(c: Van) -> Int64 = 2\n  end\n  operation req[A](a: \
             A) -> Int64 requires Sp[A] = 1\n{calls}end\n"
        )
    };
    let car = "  operation viaCar() -> Int64 = req(car(n: 1))\n";
    let van = "  operation viaVan() -> Int64 = req(van(n: 1))\n";
    let conditional = "provides Sp :- Gate[T = Van]";
    assert_eq!(run_int64(&program(conditional, car), "test.tvmade.carrier.viaCar"), Ok(1));
    assert_refused_naming(
        &load_errors_of(&program(conditional, van)),
        &[
            "requirement `test.tvmade.carrier.Sp` cannot be supplied for call to \
             `test.tvmade.carrier.req`",
            "`test.tvmade.carrier.Gate[T = test.tvmade.carrier.Van]` beneath it does not hold",
        ],
        "a call at `Van`",
    );
    let plain = program("provides Sp", &format!("{car}{van}"));
    assert_eq!(run_int64(&plain, "test.tvmade.carrier.viaCar"), Ok(1));
    assert_eq!(run_int64(&plain, "test.tvmade.carrier.viaVan"), Ok(1));
}

/// The program of the tests below: `Cat requires Animal`; `AnimalDesc`'s `tag` is 1, `Cat`'s own,
/// where it writes one, 2. `animal` is `true` for a program with `AnimalProvider provides
/// Animal`, `own` for one where `Cat` provides `Desc` itself.
fn held_program(animal: bool, own: bool, calls: &str) -> String {
    let provider = if animal {
        "  sort AnimalProvider\n    provides Animal\n  end\n"
    } else {
        ""
    };
    let own = if own {
        "    provides Desc[T = Cat]\n    operation tag() -> Int64 = 2\n"
    } else {
        ""
    };
    format!(
        "namespace test.tvmade.held\n  import anthill.prelude.{{Int64}}\n  sort Desc\n    sort T = \
         ?\n    operation tag() -> Int64\n  end\n  sort Animal end\n{provider}  sort Cat\n    \
         requires Animal\n    entity cat\n{own}  end\n  sort AnimalDesc\n    provides Desc[T = \
         Animal]\n    operation tag() -> Int64 = 1\n  end\n  operation tagAt[X]() -> Int64 requires \
         Desc[T = X] = Desc[T = X].tag()\n{calls}end\n"
    )
}

const HELD_BODY: &str = "  operation go() -> Int64 = Desc[T = Cat].tag()\n";
const HELD_GENERIC: &str = "  operation go() -> Int64 = tagAt[X = Cat]()\n";
const HELD_RULE: &str = "  rule viaRule(?r) :- Desc[T = Cat].tag(?r)\n";
const HELD_CONTRACT: &str =
    "  sort Wrap\n    sort T = ?\n    requires Desc[T = T]\n  end\n  sort WrapCat\n    provides \
     Wrap[T = Cat]\n  end\n";

/// The refusal of a goal at a `Cat` where nothing provides `Animal`.
const HELD_REFUSED: [&str; 2] = [
    "`test.tvmade.held.Cat`, a type the goal names, requires it",
    "no impl provides test.tvmade.held.Animal",
];

/// A CALL IS HELD TO THE `requires` OF THE TYPES IT NAMES, wherever the goal is made: an
/// operation body, a generic operation's call that fixes its parameter, a rule body, and a
/// provision's contract. Nothing provides `Animal`, so each goal at a `Cat` is refused at load,
/// naming `Cat` and `Animal`, whether `Cat` provides `Desc` itself or not. With `AnimalProvider`
/// each answers: `Cat`'s own 2, or with none of its own `AnimalDesc`'s 1, a `Cat` being an
/// animal.
///
/// The refusals FAIL with `unmet_requirement_of_a_named_type` answering nothing: the body, the
/// generic call and the rule answer `AnimalDesc`'s 1 — `Cat`'s own provision taken out on its
/// `requires`, or none — and `WrapCat` loads (MEASURED). The answers with `AnimalProvider` pass
/// either way, by design: they pin what the check lets through.
#[test]
fn a_call_is_held_to_the_requires_of_the_types_it_names() {
    for own in [true, false] {
        for calls in [HELD_BODY, HELD_GENERIC, HELD_RULE, HELD_CONTRACT] {
            assert_refused_naming(
                &load_errors_of(&held_program(false, own, calls)),
                &HELD_REFUSED,
                &format!("own: {own}, {calls}"),
            );
        }
    }
    for (own, want) in [(true, 2), (false, 1)] {
        for calls in [HELD_BODY, HELD_GENERIC] {
            let src = held_program(true, own, calls);
            assert_eq!(run_int64(&src, "test.tvmade.held.go"), Ok(want), "own: {own}, {calls}");
        }
        let mut kb = load_kb_with(&held_program(true, own, HELD_RULE));
        let got = query_unary(&mut kb, "test.tvmade.held.viaRule");
        assert!(matches!(got.as_slice(), [(Value::Int(n), true)] if *n == want), "own: {own}: {got:?}");
        assert_eq!(load_errors_of(&held_program(true, own, HELD_CONTRACT)), Vec::<String>::new());
    }
}

/// THE REFUSAL NAMES ITS REPAIR, a provider of `Animal`, and no other: not a provision of `Desc`
/// at `Cat`, which `Cat` writes or which would answer no better. At a generic call the
/// requirement's refusal ends with the check's account, and at a provision's contract it says
/// that `Animal` does not hold, naming no provider chosen.
///
/// FAILS with the carrier advice not set aside (`RequirementRefusal::render` reading `failed_at`
/// as before): "`…Cat` does provide `…Desc`, but no row of it answers at these bindings", and
/// with no provision on `Cat`, "`…Cat` provides no `…Desc` — declare `provides …Desc[T = …Cat]`"
/// (MEASURED). The contract half FAILS with `FailedAt::OfType` read as a chosen provider's
/// failure: "its provider `…Cat` was chosen, but `…Animal` beneath it does not hold" (MEASURED).
#[test]
fn the_refusal_names_a_provider_of_the_requirement_as_its_repair() {
    for own in [true, false] {
        let errs = load_errors_of(&held_program(false, own, HELD_GENERIC));
        assert_refused_naming(
            &errs,
            &[
                "requirement `test.tvmade.held.Desc[T = test.tvmade.held.Cat]` cannot be supplied",
                "declare `provides test.tvmade.held.Animal[…]`",
            ],
            &format!("the generic call, own: {own}"),
        );
        let joined = errs.join(" | ");
        assert!(
            !joined.contains("does provide `test.tvmade.held.Desc`")
                && !joined.contains("provides no `test.tvmade.held.Desc`"),
            "own: {own}: {joined}"
        );
        let errs = load_errors_of(&held_program(false, own, HELD_CONTRACT));
        assert_refused_naming(
            &errs,
            &[
                "'test.tvmade.held.WrapCat' provides 'test.tvmade.held.Wrap', which requires \
                 'test.tvmade.held.Desc', but `test.tvmade.held.Animal` does not hold",
            ],
            &format!("the contract, own: {own}"),
        );
        assert!(!errs.join(" | ").contains("was chosen"), "own: {own}: {errs:?}");
    }
}

/// A REQUIREMENT IN SCOPE HANDS THE TYPE'S `requires` TO THE CALLER. `viaScope`'s own `requires
/// Desc[T = Cat]` answers its body, so it loads; its caller is held to `Cat`'s `requires`, and is
/// refused where nothing provides `Animal`, and answers 2 where `AnimalProvider` does.
///
/// The caller's refusal FAILS with `unmet_requirement_of_a_named_type` answering nothing: it
/// answers `AnimalDesc`'s 1 (MEASURED). The first load passes either way, by design: a body that
/// writes the requirement is not where it is checked.
#[test]
fn a_requirement_in_scope_hands_the_types_requires_to_the_caller() {
    let scope = "  operation viaScope() -> Int64 requires Desc[T = Cat] = Desc[T = Cat].tag()\n";
    let caller = "  operation go() -> Int64 = viaScope()\n";
    assert_eq!(load_errors_of(&held_program(false, true, scope)), Vec::<String>::new());
    let both = format!("{scope}{caller}");
    assert_refused_naming(
        &load_errors_of(&held_program(false, true, &both)),
        &HELD_REFUSED,
        "the caller of `viaScope`",
    );
    assert_eq!(run_int64(&held_program(true, true, &both), "test.tvmade.held.go"), Ok(2));
}

/// A PROVIDER'S OWN `requires` STAYS A CONDITION OF ITS PROVISION (proposal 078 §2): `ViaRed
/// requires Red`, which nothing provides, so its provision of `Desc[T = Key]` is taken out and
/// `Plain`'s answers 2. With `RedProvider`, both answer, and the call is refused as ambiguous.
/// `Set.empty[T = Rank]()` at a `Rank` with an `Ord` and no `Hash` is a `SortedSet` so
/// (`wi_41gh9_preferred_providers_test::set_empty_at_an_ord_only_sort_is_a_sorted_set`).
///
/// Passes with the check removed, by design: it pins what the check does NOT ask. FAILS with
/// every provider's own `requires` asked as the check asks a type's, a failure there an error:
/// `go` is refused (MEASURED, as `Set.empty[T = Rank]()` was, "unresolved:
/// anthill.prelude.Hash[T = srank.Rank]").
#[test]
fn a_providers_own_requires_stays_a_condition_of_its_provision() {
    let program = |red: &str| {
        format!(
            "namespace test.tvmade.cond\n  import anthill.prelude.{{Int64}}\n  sort Desc\n    sort \
             T = ?\n    operation tag() -> Int64\n  end\n  sort Red end\n{red}  sort Key\n    \
             entity key(n: Int64)\n  end\n  sort ViaRed\n    requires Red\n    provides Desc[T = \
             Key]\n    operation tag() -> Int64 = 1\n  end\n  sort Plain\n    provides Desc[T = \
             Key]\n    operation tag() -> Int64 = 2\n  end\n  operation go() -> Int64 = Desc[T = \
             Key].tag()\nend\n"
        )
    };
    assert_eq!(run_int64(&program(""), "test.tvmade.cond.go"), Ok(2));
    assert_refused_naming(
        &load_errors_of(&program("  sort RedProvider\n    provides Red\n  end\n")),
        &["ambiguous dispatch of `test.tvmade.cond.Desc.tag`", "test.tvmade.cond.ViaRed"],
        "with a provider of `Red`",
    );
}

/// A TYPE MET AGAIN AT A LARGER TYPE IS REFUSED, AND THE ASKING ENDS. A requirement is a goal,
/// held to the `requires` of the types it names: `Foo[T]`'s `requires Desc[T = Foo[T = Option[T =
/// T]]]` asks, at `Foo[T = Int64]`, for `Foo[T = Option[T = Int64]]`'s, and so on. The same
/// through a provision's condition: `Foo`'s `requires Desc[T = Bar[T = T]]` is answered by
/// `BarDesc` under `Show[T = Foo[T = Option[T = A]]]`. Each is refused naming the two types. A
/// `requires` at ONE larger type, `Desc[T = Foo[T = Option[T = Int64]]]`, would end a turn later
/// and is refused all the same: the test is whether an earlier type embeds in the later
/// (`synth::type_embeds`), which every endless chain meets and a chain that stops can too.
///
/// FAILS — the test binary aborts at the first program, its stack overflowed — with the path not
/// read (`TYPES_UNDER_CHECK` never holding an earlier type, MEASURED). With no check at all, each
/// of the three answers 3 (MEASURED, the `anthill` CLI).
///
/// THE CONTROL: a type met again AS ITSELF is being asked already, and holds — `go()` answers 3
/// under `requires Show[T = Foo[T = T]]`, which meets `Foo[T = Int64]` again below `FooShow`'s
/// answer, and under `requires Desc[T = Foo[T = T]]`, whose requirement is the goal being
/// resolved. FAILS, at the `Show` one, with a type met again as itself counted as grown (refused
/// as grown from `Foo[T = Int64]` itself, MEASURED); the `Desc` one passes either way BY DESIGN,
/// its requirement skipped as a goal on the stack before the path is read.
#[test]
fn a_type_met_again_at_a_larger_type_is_refused() {
    let program = |foo_requires: &str, bar: &str| {
        format!(
            "namespace test.tvmade.grow\n  import anthill.prelude.{{Int64, Option}}\n  sort Desc\n    \
             sort T = ?\n    operation tag() -> Int64\n  end\n  sort Show\n    sort T = ?\n    \
             operation show() -> Int64\n  end\n  sort Foo\n    sort T = ?\n    requires \
             {foo_requires}\n    entity foo(x: T)\n  end\n{bar}  sort FooDesc\n    sort A = ?\n    \
             provides Desc[T = Foo[T = A]]\n    operation tag() -> Int64 = 3\n  end\n  sort \
             FooShow\n    sort A = ?\n    provides Show[T = Foo[T = A]]\n    operation show() -> \
             Int64 = 5\n  end\n  operation go() -> Int64 = Desc[T = Foo[T = Int64]].tag()\nend\n"
        )
    };
    let bar = "  sort Bar\n    sort T = ?\n    entity bar(x: T)\n  end\n  sort BarDesc\n    sort A = \
               ?\n    provides Desc[T = Bar[T = A]] :- Show[T = Foo[T = Option[T = A]]]\n    \
               operation tag() -> Int64 = 4\n  end\n";
    for (foo_requires, bar) in [
        ("Desc[T = Foo[T = Option[T = T]]]", ""),
        ("Desc[T = Bar[T = T]]", bar),
        ("Desc[T = Foo[T = Option[T = Int64]]]", ""),
    ] {
        assert_refused_naming(
            &load_errors_of(&program(foo_requires, bar)),
            &[
                "asking the `requires` of `test.tvmade.grow.Foo[T = anthill.prelude.Int64]` asks \
                 those of `test.tvmade.grow.Foo[T = anthill.prelude.Option[T = \
                 anthill.prelude.Int64]]`, which is `test.tvmade.grow.Foo[T = \
                 anthill.prelude.Int64]` with parts added",
                "a type asked again with parts added is refused, as such asking may never end",
            ],
            foo_requires,
        );
    }
    // THE CONTROL: a type met again AS ITSELF is being asked already, and holds.
    for foo_requires in ["Desc[T = Foo[T = T]]", "Show[T = Foo[T = T]]"] {
        assert_eq!(
            run_int64(&program(foo_requires, ""), "test.tvmade.grow.go"),
            Ok(3),
            "{foo_requires}"
        );
    }
}

// ── A PROVIDER IMPLEMENTS EACH OPERATION, DIRECTLY OR THROUGH ITS PROVIDERS ───────────────────
//
// Decided with the user 2026-12-17: "I think we should remove 2 at all", "provider should implement
// operations directly or indirectly", and "Yes, refuse B". The provider chosen for a spec with no
// type parameter implements each of its body-less operations: by a member of its own or one its
// provisions supply, or — only in a call written in its own member that runs for that member's
// argument — through its providers, each of which implements it. Until then the check passed over
// every provider with values of its own, an opaque one too, and such a call loaded and answered
// nothing when it ran. `synth::implements_operation`; the record, "A provider implements each
// operation, directly or through its providers".

/// `Sp` has no type parameter and a body-less `name`; `Mid` provides it, implements no `name`, and
/// its `other` receives `Self` and calls `Sp.name()`; `W` provides `Mid`, with `name` where
/// `w_name`. `extra` is written after them, and `drive` is the entry.
fn through_providers(w_name: bool, extra: &str, drive: &str) -> String {
    format!(
        "namespace tvmade.via\n  import anthill.prelude.{{Int64}}\n  \
         sort Sp\n    operation name() -> Int64\n  end\n  \
         sort Mid\n    provides Sp\n    operation other(m: Self) -> Int64 = Sp.name()\n  end\n  \
         sort W\n    entity w\n    provides Mid\n{w}  end\n{extra}  \
         operation drive() -> Int64 = {drive}\nend\n",
        w = if w_name { "    operation name() -> Int64 = 42\n" } else { "" },
    )
}

/// `Mid.other(w())` runs `Sp.name()` for `m`, a `W`, and `W` implements `name`: 42. And a member
/// of the spec itself, `Sp.greet(w())`, runs for its argument as well. CONTROLS: both pass with
/// the change backed out too, by design — they hold that the route through a provider's providers
/// is still taken where an argument says which one.
#[test]
fn a_member_that_runs_for_its_argument_reaches_its_providers_member() {
    assert_eq!(run_int64(&through_providers(true, "", "Mid.other(w())"), "tvmade.via.drive"), Ok(42));
    let greet = "namespace tvmade.greet\n  import anthill.prelude.{Int64}\n  \
                 sort Sp\n    operation name() -> Int64\n    \
                 operation greet(s: Self) -> Int64 = Sp.name()\n  end\n  \
                 sort Mid\n    provides Sp\n    operation other(m: Self) -> Int64 = 0\n  end\n  \
                 sort W\n    entity w\n    provides Mid\n    operation name() -> Int64 = 42\n  end\n  \
                 operation drive() -> Int64 = Sp.greet(w())\nend\n";
    assert_eq!(run_int64(greet, "tvmade.greet.drive"), Ok(42));
}

/// A provider reaches `Mid` through a sort with a dictionary on the way: `W provides Mid2`,
/// `Mid2 provides Mid`, and `Mid2` declares nothing. `Mid2`'s values are `W`'s, so `W`'s `name`
/// runs: 42. FAILS where the walk goes on only through a provider with values of its own (the
/// first cut; found by review, MEASURED refused "or each of its providers (`…Mid2`) one").
#[test]
fn a_provider_reached_through_a_sort_on_the_way_implements_the_member() {
    let src = "namespace tvmade.mid2\n  import anthill.prelude.{Int64}\n  \
               sort Sp\n    operation name() -> Int64\n  end\n  \
               sort Mid\n    provides Sp\n    operation other(m: Self) -> Int64 = Sp.name()\n  end\n  \
               sort Mid2\n    provides Mid\n  end\n  \
               sort W\n    entity w\n    provides Mid2\n    operation name() -> Int64 = 42\n  end\n  \
               operation drive() -> Int64 = Mid.other(w())\nend\n";
    assert_eq!(run_int64(src, "tvmade.mid2.drive"), Ok(42));
}

/// A provider of `Mid` that does not implement `name` is refused at its provision: `Mid` leaves
/// `name` to its providers, and a call in `Mid.other` runs the `name` of the provider its argument
/// is a value of (decided with the user 2026-12-17, "1 - yes"). `W` alone, and a second provider
/// `V` though the program passes only a `W`: the body runs for any `Mid`. FAILS with the change
/// backed out: the first loads and `drive` answers nothing, the second answers 42 (MEASURED,
/// `docs/measurements/077-s3b/opaque/via-providers-missing`, `via-two-providers`); on the first
/// cut, which held the call to the providers it saw, both were refused at the call instead.
#[test]
fn a_provider_of_the_provider_that_does_not_implement_the_member_is_refused() {
    assert_refused_naming(
        &load_errors_of(&through_providers(false, "", "Mid.other(w())")),
        &[
            "'tvmade.via.W' provides 'tvmade.via.Sp' but backs no operation 'tvmade.via.Sp.name'",
            "DERIVED from its `provides tvmade.via.Mid`",
        ],
        "`W` implements no `name`",
    );
    let errs = load_errors_of(&through_providers(
        true,
        "  sort V\n    entity v\n    provides Mid\n  end\n",
        "Mid.other(w())",
    ));
    assert_refused_naming(
        &errs,
        &["'tvmade.via.V' provides 'tvmade.via.Sp' but backs no operation 'tvmade.via.Sp.name'"],
        "a second provider `V` implements no `name`",
    );
    assert!(!errs.join(" | ").contains("'tvmade.via.W' provides"), "`W` implements `name`: {errs:?}");
}

/// A provider reaches `Sp` through a row the loader derives: `W provides Ord3[T = Int64]`, and
/// `Ord3 provides Ord2[T = T]` forwards to `Ord2`, which provides `Sp` and leaves `name` to its
/// providers. `W` implements no `name` and is refused, the message naming the provision written in
/// the file, `provides Ord3`. FAILS with the change backed out (HEAD): it loads, as the derived
/// row is held to `Ord2`'s own `cmp` alone. The name the message gives passes either way today, by
/// design of the order: the written row is walked first, and the derived row's refusal of the same
/// member is not said twice (MEASURED with the derived row's own spec named instead).
#[test]
fn a_provider_reached_through_a_derived_row_is_refused_at_its_written_provision() {
    let src = "namespace tvmade.fw\n  import anthill.prelude.{Int64}\n  \
               sort Sp\n    operation name() -> Int64\n  end\n  \
               sort Ord2\n    sort T = ?\n    provides Sp\n    operation cmp(a: T) -> Int64\n  end\n  \
               sort Ord3\n    sort T = ?\n    provides Ord2[T = T]\n  end\n  \
               sort W\n    entity w\n    provides Ord3[T = Int64]\n    \
               operation cmp(a: Int64) -> Int64 = 0\n  end\nend\n";
    let errs = load_errors_of(src);
    assert_refused_naming(
        &errs,
        &[
            "'tvmade.fw.W' provides 'tvmade.fw.Sp' but backs no operation 'tvmade.fw.Sp.name'",
            "DERIVED from its `provides tvmade.fw.Ord3`",
        ],
        "`W` implements no `name`",
    );
    assert!(!errs.join(" | ").contains("`provides tvmade.fw.Ord2`"), "{errs:?}");
}

/// `Sp` and `Mid`, a sort that leaves `name` to its providers, with no provider of `Mid`: the
/// library half of [`a_provider_a_later_load_adds_is_held_to_the_member_left_to_it`].
const LEFT_LIBRARY: &str = "namespace tvmade.lib\n  import anthill.prelude.{Int64}\n  \
     sort Sp\n    operation name() -> Int64\n  end\n  \
     sort Mid\n    provides Sp\n    operation other(m: Self) -> Int64 = Sp.name()\n  end\nend\n";

/// A program over [`LEFT_LIBRARY`]: `W provides Mid`, with `name` where `w_name`.
fn left_program(w_name: bool) -> String {
    format!(
        "namespace tvmade.prog\n  import anthill.prelude.{{Int64}}\n  import tvmade.lib.{{Mid}}\n  \
         sort W\n    entity w\n    provides Mid\n{w}  end\n  \
         operation drive() -> Int64 = Mid.other(w())\nend\n",
        w = if w_name { "    operation name() -> Int64 = 42\n" } else { "" },
    )
}

/// A sort that leaves `name` to its providers loads with none yet, as a library leaves them to a
/// program; the library sealed, a provider a later load adds is held to `name` at its provision,
/// as one written beside `Mid` is: with `name`, `drive` answers 42; without, the later load is
/// refused. FAILS with the change backed out (HEAD): the later load without `name` loads. FAILS on
/// the first cut too, which held the call to the providers it saw: the library alone was refused,
/// "give `tvmade.lib.Mid` a member `name`" (MEASURED with a temporary switch, removed).
#[test]
fn a_provider_a_later_load_adds_is_held_to_the_member_left_to_it() {
    let sealed_library = || {
        let mut kb = load_kb_with(LEFT_LIBRARY);
        load::seal_declarations(&mut kb);
        kb
    };
    let mut kb = sealed_library();
    load_in_a_later_call(&mut kb, &left_program(true), LoadOptions::default())
        .unwrap_or_else(|e| panic!("the program loads: {:?}", rendered_load_errors(e)));
    let mut interp = Interpreter::new(kb);
    eval::builtins::register_standard_builtins(&mut interp);
    let answer = interp.call("tvmade.prog.drive", &HostValue::all(&[])).map(|h| h.value);
    assert!(matches!(answer, Ok(Value::Int(42))), "{answer:?}");

    let mut kb = sealed_library();
    let errs = rendered_load_errors(
        load_in_a_later_call(&mut kb, &left_program(false), LoadOptions::default())
            .err()
            .expect("a provider that implements no `name` is refused"),
    );
    assert_refused_naming(
        &errs,
        &[
            "'tvmade.prog.W' provides 'tvmade.lib.Sp' but backs no operation 'tvmade.lib.Sp.name'",
            "DERIVED from its `provides tvmade.lib.Mid`",
        ],
        "a later load's `W` implements no `name`",
    );
}

/// With no argument, nothing says which provider's `name` to run: `Sp.name()` written at the top,
/// and through `requires Sp`, take `Mid`'s own dictionary, which has none, and are refused at load
/// — the advice names `Mid`, the dictionary the call takes. FAILS with the
/// change backed out: each loads, and `drive` answers nothing (MEASURED, `via-providers-top`,
/// `via-requires`).
#[test]
fn a_call_with_no_argument_does_not_reach_the_providers_member() {
    let errs = load_errors_of(&through_providers(true, "", "Sp.name()"));
    assert_refused_naming(
        &errs,
        &["its provider `tvmade.via.Mid` supplies no `name` that runs", "give `tvmade.via.Mid` a member `name`"],
        "`Sp.name()` at the top",
    );
    assert_refused_naming(
        &load_errors_of(&through_providers(
            true,
            "  operation viaReq() -> Int64 requires Sp = Sp.name()\n",
            "viaReq()",
        )),
        &[
            "requirement `tvmade.via.Sp` cannot be supplied for call to `tvmade.via.viaReq`",
            "its provider `tvmade.via.Mid` supplies no `name` that runs",
        ],
        "`Sp.name()` through `requires Sp`",
    );
}

/// `Ticker` has no type parameter and a body-less `now`; the opaque `Handle` provides it, with
/// `handle` written in its secondary entry.
fn opaque_ticker(handle: &str) -> String {
    format!(
        "namespace tvmade.opq\n  import anthill.prelude.{{Int64}}\n  \
         sort Ticker\n    operation now() -> Int64\n  end\n  \
         sort Handle = ?\n  namespace Handle\n    provides Ticker\n{handle}  end\n  \
         sort Clock\n    provides Ticker\n    operation now() -> Int64 = 42\n  end\n  \
         operation tick() -> Int64 = Ticker.now[Ticker = Handle]()\n  \
         operation tock() -> Int64 = Ticker.now[Ticker = Clock]()\nend\n"
    )
}

/// An opaque provider has no provider of its own — its values are the host's — and implements an
/// operation directly or not at all: `Handle` with no `now` is refused at load, and with a `now`
/// in its secondary entry `tick()` answers 7. The operation table a member is found in is built
/// from `SortInfo` facts, and an opaque sort has one since 077 S3b, a `SortInfo` for every sort
/// (decided with the user 2026-12-17). Until then the `now` was not seen either, and was refused
/// as the one left out is (this row at e3415920c). FAILS with no `SortInfo` written for an opaque
/// sort (`load_abstract_sort`): the `now` written is refused again (not measured; the back-out is
/// measured on `wi_5cdn5_raise_carries_its_type_test::a_raised_term_is_caught_at_its_type`).
/// FAILS with the refusal of a provider that leaves a member out backed out: `Handle` with no
/// `now` loads, and `tick` answers nothing (MEASURED, `leaves-out-opaque`). The control, `Clock`,
/// which implements `now`: 42, by design either way.
#[test]
fn an_opaque_provider_implements_an_operation_directly_or_not_at_all() {
    assert_refused_naming(
        &load_errors_of(&opaque_ticker("")),
        &["its provider `tvmade.opq.Handle` supplies no `now` that runs"],
        "`Handle` with no `now`",
    );
    let implements = opaque_ticker("    operation now() -> Int64 = 7\n");
    assert_eq!(run_int64(&implements, "tvmade.opq.tick"), Ok(7), "`Handle` with its own `now`");
    assert_eq!(run_int64(&implements, "tvmade.opq.tock"), Ok(42));
    let clock_only = opaque_ticker("").replace(
        "  operation tick() -> Int64 = Ticker.now[Ticker = Handle]()\n",
        "",
    );
    assert_eq!(run_int64(&clock_only, "tvmade.opq.tock"), Ok(42));
}
