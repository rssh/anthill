//! WI-20261225-C0GK0 stage 3, proposal 077.1 §2, §4: A TYPE THAT PROVIDES NO `SortDomain` HAS NO
//! TEST. Such a type is a function type, an interface type, an opaque sort, a sort with no
//! constructors, and a type with a part or a field of one. So a rule that gives a typed variable
//! of such a type a value that the load has not typechecked is refused at load; so is a goal that
//! passes such a value to such a variable, and a `check` goal at such a type. A rule that tests a
//! value at its type parameter `E` writes the requirement `SortDomain[E]`, and is called at no
//! type that provides none.
//!
//! BACK-OUTS: named at each test, measured with a temporary switch, since removed.
//! [V] the check of the values that the load has not typechecked is off
//!     (`typing/unproved_values.rs`).
//! [C] a call at a type that provides no `SortDomain` passes the type itself, as before
//!     (`no_sort_domain_at`, rule_goal_routes.rs).
//! [F] a field of a construction that stands at no typed variable is not read
//!     (`read_fields`, typing/unproved_values.rs).
//! [G] the signature of an operation types no column of a rule under it (`signature_type`,
//!     typing/unproved_values.rs).
//! [K] a goal that selects facts by a type takes no `SortDomain` of its own
//!     (`take_reads_for_fact_keys`, rule_goal_routes.rs).
//! [S] a name is read as a value of the sort it constructs, never as a `Symbol`
//!     (`type_bound_verdict_view`, value_type.rs).
//! [O], [T] in the same function: an expression at a variable typed `NodeOccurrence` is read at the
//!     type of its value, and a type written as data is no `Type`.

use crate::common::{load_errors_of, load_kb_with, shown_pattern_rows};

const SORTS: &str = r#"
  import anthill.prelude.{Bool, Int64, List, Stream}
  import anthill.reflect.{SortDomain, SortDomainFill, Symbol}
  enum Colour
    entity red
    entity green
  end
  sort Handle = ?
  sort Base
  end
  sort Slot
    entity slot(c: Colour, h: Handle)
  end
  operation inc(n: Int64) -> Int64 = n + 1
  fact rawFn(inc)
  fact raw(red)
  fact raw(7)
  fact raw(true)
  fact rawList([true])
  fact rawList([1])
  rule anyHandle(?h: Handle) :- true
  rule anyFn(?f: (Int64) -> Int64) :- true
  rule anyFns(?f: List[(Int64) -> Int64]) :- true
  rule anySlot(?s: Slot) :- true
  rule fromRaw[E](?x: E) :- SortDomain[E], raw(?x)
  rule listOf[S](?s: S) :- SortDomain[S], rawList(?s)
"#;

fn program(rest: &str) -> String {
    format!("namespace c0gk0.notest{SORTS}  {rest}\nend\n")
}

/// `rest` is refused at load, ONCE, and the refusal names each of `parts`.
#[track_caller]
fn refused(rest: &str, parts: &[&str]) {
    let errors = load_errors_of(&program(rest));
    assert_eq!(errors.len(), 1, "one refusal of `{rest}`: {errors:?}");
    for part in parts {
        assert!(errors[0].contains(part), "`{rest}`: the refusal names `{part}`: {}", errors[0]);
    }
}

/// The answers of `goal` over `rest`: each value, and is it unconditional?
fn rows(rest: &str, goal: &str) -> Vec<(String, bool)> {
    let mut kb = load_kb_with(&program(rest));
    shown_pattern_rows(&mut kb, &format!("c0gk0.notest.{goal}"))
}

fn unconditional(values: &[&str]) -> Vec<(String, bool)> {
    values.iter().map(|v| (v.to_string(), true)).collect()
}

/// A TYPED VARIABLE OF THE RULE HEAD that gets its value from an untyped column. [V] fails each
/// row but `Base`, which an older rule refuses too.
#[test]
fn an_untested_value_at_a_typed_variable_of_the_head() {
    for (rest, ty) in [
        ("rule go(?f: (Int64) -> Int64) :- rawFn(?f)", "`Int64 -> Int64` provides no `SortDomain`"),
        ("rule go(?h: Handle) :- raw(?h)", "`Handle` provides no `SortDomain`"),
        ("rule go(?s: Slot) :- raw(?s)", "`Slot` provides no `SortDomain`"),
        ("rule go(?s: Stream[Bool]) :- rawList(?s)", "`Stream[T = Bool]` provides no `SortDomain`"),
        ("rule go(?s: Slot) :- raw(?h), ?s <=> slot(red, ?h)", "`Handle` provides no `SortDomain`"),
        ("rule go(?h: Handle) :- raw(?v), ?h <=> ?v", "`Handle` provides no `SortDomain`"),
    ] {
        refused(rest, &[ty, "which the load has not typechecked"]);
    }
    // THE CONTROL: at a type that provides `SortDomain`, the value is tested when the program runs.
    assert_eq!(rows("rule go(?c: Colour) :- raw(?c)", "go(?c)"), unconditional(&["red"]));
}

/// A GOAL that passes such a value to a typed variable of the rule it calls: from a goal, from the
/// rule's own head, inside a list, through `<=>`, in either order. [V] fails each row.
#[test]
fn an_untested_value_that_a_goal_passes() {
    for rest in [
        "rule go() :- raw(?v), anyHandle(?v)",
        "rule go() :- anyHandle(?v), raw(?v)",
        "rule go() :- anyHandle(?m), ?m <=> ?l, raw(?l)",
        "rule go(?x) :- anyHandle(?x)",
        "rule go() :- rawFn(?v), anyFns([?v])",
        "rule go() :- raw(?v), anySlot(slot(red, ?v))",
        "rule go() :- not((raw(?h), anyHandle(?h)))",
    ] {
        refused(rest, &["provides no `SortDomain`", "which the load has not typechecked"]);
    }
}

/// A VALUE THAT THE LOAD HAS TYPECHECKED needs no test, at any type. Each row loads and answers
/// with [V] too, BY DESIGN: they hold what the refusal leaves alone.
#[test]
fn a_typechecked_value_needs_no_test() {
    let first = "rule fns(?l: List[(Int64) -> Int64]) :- ?l <=> [inc]
  rule first(?f: (Int64) -> Int64) :- fns(?l), ?l <=> [?f]
  rule viaFirst(?n: Int64) :- first(?f), anyFn(?f), ?n <=> 1";
    assert_eq!(rows(first, "viaFirst(?n)"), unconditional(&["1"]));
    // A variable of the head at the type, a new variable, and one that a negation reads.
    for rest in [
        "rule go(?x: Handle) :- anyHandle(?x)",
        "rule go() :- anyHandle(?v)",
        "rule go(?h: Handle) :- not(raw(?h))",
        "rule go(?h: Handle) :- anySlot(slot(?, ?h))",
    ] {
        load_kb_with(&program(rest));
    }
}

/// A `check` GOAL at such a type. An opaque sort, a function type, a sort with no constructors and
/// a sort with a field of one. `Colour` is the control.
#[test]
fn a_check_at_a_type_with_no_test() {
    for ty in ["Handle", "(Int64) -> Int64", "Slot", "List[Handle]"] {
        let errors = load_errors_of(&program(&format!("rule go() :- raw(?x), SortDomain[{ty}].check(?x, [], ?)")));
        assert!(
            errors.iter().any(|e| e.contains("provides no `anthill.reflect.SortDomain`") || e.contains("no provider answers")),
            "a `check` at `{ty}` is refused: {errors:?}"
        );
    }
    let colour = "rule go(?x) :- raw(?x), SortDomain[Colour].check(?x, [], ?)";
    assert_eq!(rows(colour, "go(?x)"), unconditional(&["red"]));
}

/// A SORT WITH NO CONSTRUCTORS THAT WRITES ONLY ITS `fill` RULES provides `SortDomainFill` and no
/// `SortDomain` (proposal 077.1 §7): the rules give what they say, and need not give every value of
/// the sort, so no `check` is made from them. Refused at load before, "is not built yet"; with a
/// `check` made from the rules, the two refusals load and `anyLevel(high)` has no answer.
#[test]
fn a_sort_with_no_constructors_that_writes_only_its_fill() {
    let level = |check: &str| {
        format!(
            "sort Level
    provides SortDomainFill[Level] where
      rule fill(?x) :- ?x <=> low
    end{check}
  end
  sort Low
    requires Level
    entity low
  end
  sort High
    requires Level
    entity high
  end
  fact raw(low)
  rule anyLevel(?x: Level) :- true
  "
        )
    };
    let alone = level("");
    assert_eq!(rows(&alone, "anyLevel(?x)"), unconditional(&["low"]));
    let typed = format!("{alone}rule go(?n: Int64) :- anyLevel(high), ?n <=> 1");
    assert_eq!(rows(&typed, "go(?n)"), unconditional(&["1"]));
    refused(
        &format!("{alone}rule go() :- raw(?x), anyLevel(?x)"),
        &["`Level` provides no `SortDomain`", "it comes from `raw`"],
    );
    let errors = load_errors_of(&program(&format!("{alone}rule go(?x) :- SortDomain[Level].check(?x, [], ?)")));
    assert!(errors.iter().any(|e| e.contains("SortDomain")), "{errors:?}");
    refused(&level("\n    provides SortDomain[Level]"), &["provides `SortDomain` by the `check` it writes"]);
    // THE CONTROL: with a `check` block beside it, the sort has a test.
    let both = level("\n    provides SortDomain[Level] where\n      rule check(?x, ?rest, ?rest) :- ?x <=> low\n    end");
    let tested = format!("{both}rule go(?x: Level) :- raw(?x)");
    assert_eq!(rows(&tested, "go(?x)"), unconditional(&["low"]));
}

/// A LINE `provides SortDomain[…]` WITH NO `check` BEHIND IT, for a sort whose `check` the compiler
/// does not make, is refused, with the reason. Backed out (`refuse_lines_with_no_check`, load.rs),
/// the two programs load, and a `check` goal at the sort loads with them. The controls pass either
/// way: a sort whose `check` the compiler makes may write the line, and each sort may write the
/// line of `SortDomainFill`, which it provides.
#[test]
fn a_line_that_provides_sort_domain_with_no_check() {
    let marker = |line: &str| format!("sort Mark\n    {line}\n  end\n  rule anyMark(?x: Mark) :- true");
    let part = |line: &str| format!("sort Part\n    entity part(h: Handle)\n    {line}\n  end\n  rule anyPart(?x: Part) :- true");
    refused(&marker("provides SortDomain[Mark]"), &["`c0gk0.notest.Mark` writes `provides SortDomain", "no constructor"]);
    refused(&part("provides SortDomain[Part]"), &["`c0gk0.notest.Part` writes `provides SortDomain", "field `h` of constructor `c0gk0.notest.Part.part`"]);
    let made = "sort Dot\n    entity dot\n    provides SortDomain[Dot]\n  end\n  fact rawDot(dot)\n  rule go(?x: Dot) :- rawDot(?x)";
    assert_eq!(rows(made, "go(?x)"), unconditional(&["dot"]));
    assert_eq!(rows(&marker("provides SortDomainFill[Mark]"), "anyMark(?x)").len(), 1);
    assert_eq!(rows(&part("provides SortDomainFill[Part]"), "anyPart(?x)").len(), 1);
}

/// THE SAME SOURCE PRESENTED AGAIN IS ACCEPTED, with the same answers (kernel-language §8.3), for a sort that provides
/// `SortDomainFill` and no `SortDomain`: one that writes its `fill` rules, with no constructors and
/// with a field that has no test, and one that writes the line. Backed out
/// (`refuse_written_domains_not_read` asks of the sort's `SortDomain` alone), the second load is
/// refused: "a domain written for such a sort is not read yet".
#[test]
fn a_sort_with_a_fill_alone_is_presented_again() {
    let src = program(
        "sort Level
    provides SortDomainFill[Level] where
      rule fill(?x) :- ?x <=> low
    end
  end
  sort Low
    requires Level
    entity low
  end
  sort Part
    entity part(c: Colour, h: Handle)
    provides SortDomainFill[Part] where
      rule fill(part(red, ?h)) :- SortDomainFill[Handle].fill(?h)
    end
  end
  sort Lined
    entity lined(c: Colour, h: Handle)
    provides SortDomainFill[Lined]
  end
  sort Mark
    provides SortDomainFill[Mark]
  end
  rule anyLevel(?x: Level) :- true
  rule anyPart(?x: Part) :- true
  rule anyLined(?x: Lined) :- true",
    );
    let mut kb = load_kb_with(&src);
    // The DISTINCT answers: a rule presented again is stored again (§8.3), and answers again.
    let answers = |kb: &mut anthill_core::kb::KnowledgeBase| {
        ["anyLevel(?x)", "anyPart(?x)", "anyLined(?x)"].map(|goal| {
            let mut rows = shown_pattern_rows(kb, &format!("c0gk0.notest.{goal}"));
            rows.sort();
            rows.dedup();
            rows
        })
    };
    let before = answers(&mut kb);
    assert_eq!(before[0], unconditional(&["low"]));
    assert_eq!([before[1].len(), before[2].len()], [1, 2], "{before:?}");
    let again = crate::common::load_in_a_later_call(&mut kb, &src, anthill_core::kb::load::LoadOptions::default());
    crate::common::expect_loaded(again);
    assert_eq!(answers(&mut kb), before);
}

/// A RULE THAT TESTS A VALUE AT ITS TYPE PARAMETER writes the requirement, or its sort does. [V]
/// fails the five refusals; the rows that load pass either way.
#[test]
fn a_test_at_a_type_parameter_writes_its_requirement() {
    refused("rule go[T](?x: T) :- raw(?x)", &["the requirement `SortDomain[T]`"]);
    refused("sort W[T]\n    rule el(?x: T) :- raw(?x)\n  end", &["the requirement `SortDomain[T]`"]);
    // A written `check` does not say it either: a goal that calls the rule reads the head and the
    // requirements. In the body, inside `not(…)`, and beside a typed variable of the head.
    for rule in [
        "isT(?x) :- SortDomain[T].check(?x, [], ?)",
        "isT(?x) :- not(SortDomain[T].check(?x, [], ?))",
        "isT(?x: Int64, ?y: T) :- SortDomain[T].check(?y, [], ?)",
    ] {
        refused(&format!("sort W[T]\n    rule {rule}\n  end"), &["the requirement `SortDomain[T]`", "`SortDomain[T].check(…)`"]);
    }
    for (rest, goal) in [
        ("", "fromRaw[Colour](?x)"),
        ("sort W[T]\n    rule el(?x: T) :- SortDomain[T], raw(?x)\n  end\n  ", "W[Colour].el(?x)"),
        ("sort W[T]\n    requires SortDomain[T]\n    rule el(?x: T) :- raw(?x)\n  end\n  ", "W[Colour].el(?x)"),
        ("sort W[T]\n    rule isT(?x) :- SortDomain[T], SortDomain[T].check(?x, [], ?)\n  end\n  ", "W[Colour].isT(?x), raw(?x)"),
        ("sort W[T]\n    requires SortDomain[T]\n    rule isT(?x) :- SortDomain[T].check(?x, [], ?)\n  end\n  ", "W[Colour].isT(?x), raw(?x)"),
    ] {
        let rest = format!("{rest}rule go(?x: Colour) :- {goal}");
        assert_eq!(rows(&rest, "go(?x)"), unconditional(&["red"]), "{rest}");
    }
}

/// A CALL AT A TYPE THAT PROVIDES NONE of a rule that writes the requirement: by the type of a
/// variable, and by a type argument. [C] fails the two rows of `W`, which gave no answer.
#[test]
fn a_call_at_a_type_with_no_test() {
    let w = "sort W[T]\n    rule el(?x: T) :- SortDomain[T], raw(?x)\n    rule one(?n: Int64) :- SortDomain[T], ?n <=> 1\n  end\n  ";
    for rest in [
        "rule go(?h: Handle) :- fromRaw(?h)".to_string(),
        "rule go(?b: Base) :- fromRaw(?b)".to_string(),
        "rule go(?s: Stream[Bool]) :- listOf(?s)".to_string(),
        format!("{w}rule go(?h: Handle) :- W[Handle].el(?h)"),
        format!("{w}rule go(?n: Int64) :- W[Handle].one(?n)"),
    ] {
        refused(&rest, &["SortDomain"]);
    }
    assert_eq!(rows("rule go(?l: List[Bool]) :- listOf(?l)", "go(?l)"), unconditional(&["[true]"]));
    let one = format!("{w}rule go(?n: Int64) :- W[Colour].one(?n)");
    assert_eq!(rows(&one, "go(?n)"), unconditional(&["1"]));
}

/// A NAME IS A `Symbol` when the program runs, as the load accepts it, though it is also the name
/// of a constructor. [S] fails the first row: `red` was read as a `Colour` and refused.
#[test]
fn a_name_is_a_symbol() {
    let rest = "rule isSym(?x: Symbol) :- true\n  rule go(?n: Int64) :- isSym(red), ?n <=> 1";
    assert_eq!(rows(rest, "go(?n)"), unconditional(&["1"]));
    // THE CONTROL: a number is none.
    refused("rule isSym(?x: Symbol) :- true\n  rule go() :- isSym(5)", &["Symbol"]);
}

/// AN EXPRESSION IS A `NodeOccurrence` when the program runs, as the load accepts it: a goal passes
/// `42` and `1 + 2` as they are written. [O] fails it: `42` was read as an `Int64` and refused.
#[test]
fn an_expression_is_an_occurrence() {
    let probe = "import anthill.reflect.{NodeOccurrence}\n  rule probe(?e: NodeOccurrence) :- true\n  ";
    for goal in ["probe(42)", "probe(1 + 2)"] {
        let rest = format!("{probe}rule go(?n: Int64) :- {goal}, ?n <=> 1");
        assert_eq!(rows(&rest, "go(?n)"), unconditional(&["1"]), "{goal}");
    }
}

/// A FIELD OF A CONSTRUCTOR takes a value of its type as a typed variable does, also where the
/// construction itself has no written type: `pack(?h)` would give `ha(f: 7)`. So for the part that a
/// rule takes out of a value, whose own caller may pass anything. [F] loads each.
#[test]
fn an_untested_value_in_a_constructor() {
    let ha = "sort Ha\n    entity ha(f: (Int64) -> Int64)\n  end\n  rule any(?x) :- true\n  ";
    for rule in [
        "rule pack(?h) :- raw(?v), ?h <=> ha(f: ?v)",
        "rule pack(?h) :- raw(?v), any(ha(f: ?v)), ?h <=> 1",
        "rule pack(?h) :- raw(?v), ?h <=> [ha(f: ?v)]",
        "rule part(?h: Ha, ?f) :- ?h <=> ha(f: ?f)",
    ] {
        refused(&format!("{ha}{rule}"), &["ha.f (entity-field)", "`Int64 -> Int64` provides no `SortDomain`"]);
    }
    // THE CONTROLS: a typechecked value, and the part taken out at its type.
    let pack = format!("{ha}rule pack(?h) :- ?v <=> inc, ?h <=> ha(f: ?v)");
    assert_eq!(rows(&pack, "pack(?h)"), unconditional(&["ha(f: inc)"]));
    let part = format!("{ha}rule part(?h: Ha, ?f: (Int64) -> Int64) :- ?h <=> ha(f: ?f)\n  rule go(?f: (Int64) -> Int64) :- part(ha(f: inc), ?f)");
    assert_eq!(rows(&part, "go(?f)"), unconditional(&["inc"]));
}

/// A GOAL THAT SELECTS FACTS BY A TYPE, `FH[E = (A) -> Int64].fh(…)`, reads `A` when the program
/// runs: at `Set[Int64]` only the function over `Set[Int64]` answers. The rule holds the
/// `SortDomainFill[A]` of its typed variable alone, which names no type (the one of `Set[Int64]` is
/// the one of `Set[String]`), so it takes `A`'s `SortDomain` too, with no line written. [K] gives
/// both facts. The second rule writes the requirement, `SortDomain[A]`.
#[test]
fn a_goal_over_facts_at_a_type_parameter() {
    let facts = "import anthill.prelude.{Set, String}
  sort FH[E]
    entity fh(t: String, h: E)
  end
  operation ofInts(s: Set[Int64]) -> Int64 = 1
  operation ofStrings(s: Set[String]) -> Int64 = 2
  operation ofColour(c: Colour) -> Int64 = 3
  fact fh(t: \"ints\", h: ofInts)
  fact fh(t: \"strings\", h: ofStrings)
  fact fh(t: \"colour\", h: ofColour)
  rule at[A](?t: String, ?f: (A) -> Int64) :- FH[E = (A) -> Int64].fh(t: ?t, h: ?f)
  sort Sel[A]
    rule pick(?t: String) :- SortDomain[A], FH[E = (A) -> Int64].fh(t: ?t)
  end
  ";
    let go = |goal: &str| rows(&format!("{facts}rule go(?t: String) :- {goal}"), "go(?t)");
    assert_eq!(go("at[Set[Int64]](?t, ?)"), unconditional(&["\"ints\""]));
    assert_eq!(go("at[Set[String]](?t, ?)"), unconditional(&["\"strings\""]));
    assert_eq!(go("at[Colour](?t, ?)"), unconditional(&["\"colour\""]));
    assert_eq!(go("Sel[Colour].pick(?t)"), unconditional(&["\"colour\""]));
}

/// A RULE UNDER AN OPERATION WITH NO BODY is its definition, so the operation's signature types its
/// columns, and the head need not: `takes(?f)` passes a typechecked function on. [G] refuses it.
/// What the rule itself gives such a column is held to the type ([V] loads the second rule).
#[test]
fn a_rule_under_an_operation_is_typed_by_the_signature() {
    let takes = "operation takes(f: (Int64) -> Int64) -> Bool
  rule takes(?f) :- anyFn(?f)
  rule go(?n: Int64) :- takes(inc), ?n <=> 1";
    assert_eq!(rows(takes, "go(?n)"), unconditional(&["1"]));
    refused(
        "operation gives(f: (Int64) -> Int64) -> Bool
  rule gives(?f) :- rawFn(?f)",
        &["gives.f (rule-bound)", "`Int64 -> Int64` provides no `SortDomain`", "it comes from `rawFn`"],
    );
    // At a type that names the sort's parameter too: a `Stream[T]` has no test, whatever `T` is.
    let holds = |goal: &str| {
        format!(
            "rule anyStream[E](?s: Stream[T = E, E = {{}}]) :- true
  sort Holder[T]
    operation holds(s: Stream[T = T, E = {{}}]) -> Bool
    rule holds(?s) :- {goal}
  end"
        )
    };
    refused(&holds("raw(?s)"), &["holds.s (rule-bound)", "provides no `SortDomain`", "it comes from `raw`"]);
    assert_eq!(load_errors_of(&program(&holds("anyStream(?s)"))), Vec::<String>::new());
}

/// A `Type` provides no `SortDomain` either, and a typechecked one is taken at a variable typed so:
/// `TypeValue.type_value` gives one. An untested value there is refused. [V] fails the refusal,
/// and [T] the answer.
#[test]
fn a_type_as_a_value() {
    let rest = "import anthill.prelude.{Type}
  import anthill.reflect.{TypeValue}
  operation colourType() -> Type = TypeValue.type_value[T = Colour]()
  rule anyType(?t: Type) :- true
  ";
    let go = format!("{rest}rule go(?n: Int64) :- ?t <=> colourType(), anyType(?t), ?n <=> 1");
    assert_eq!(rows(&go, "go(?n)"), unconditional(&["1"]));
    refused(&format!("{rest}rule go() :- raw(?t), anyType(?t)"), &["`Type` provides no `SortDomain`"]);
}
