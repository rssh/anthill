//! WI-20261225-C0GK0 stage 4, proposal 077.1 §6: A REQUIREMENT WRITTEN ON A SORT IS A CONDITION OF
//! ITS `fill` AND OF ITS `check`. A `fill` builds values, so it needs what a construction needs:
//! over `sort Ranked[E] requires Rank[E]`, the type `Ranked[Colour]` provides `SortDomainFill` only
//! where `Rank[Colour]` is provided. So a rule with a typed variable of the type is refused at
//! load, and so are a goal, a query and an operation's call that pass it for a type parameter.
//!
//! BACK-OUTS: named at each test, measured with a temporary switch, since removed.
//! [H] a rule head is not asked (`refuse_typed_variables_with_unmet_requirements`,
//!     typing/type_requirements.rs).
//! [G] a goal's type is not asked, nor a requirement of the sort taken for one
//!     (`unmet_at_goal`, typing/rule_goal_routes.rs).
//! [O] a type that an operation passes is not asked (`domain_route_at`, typing/relation.rs).
//! [Q] a query's typed variable is not asked (`typed_query_variable_goals`, typing/rules.rs).
//! [T] a rule takes no read of the requirement of its sort (`take_requirements_of_the_sort`).
//! [E] a growing type is compared at each way down to a part (`type_embeds`, typing/synth.rs).
//! [A] the check of a lawful key reads the guard in place of the rule's parameter
//!     (`anchors_as_parameters`, kb/load.rs).
//! [C] a requirement that another one brings is not seen (`scope_chain_cover` in `unmet_at_clause`).
//! [N] a requirement of the sort that no goal can pass is taken for met
//!     (`sort_requirement_can_be_taken`).
//! [P] an operation's route writes the form of a rule's goal for the `SortDomainFill` that a
//!     `SortDomain` holds, as it did (`domain_route_at`).

use crate::common::{load_errors_of, load_kb_with, query_pattern_refusals, shown_pattern_rows};

const SORTS: &str = r#"
  import anthill.prelude.{Bool, Int64, List, Option}
  import anthill.prelude.List.{length}
  import anthill.reflect.{SortDomain, SortDomainFill}
  enum Colour
    entity red
    entity green
  end
  enum Size
    entity small
    entity big
    provides Rank[Size]
    operation rank(x: Size) -> Int64 = 1
  end
  sort Handle = ?
  sort Rank[T]
    operation rank(x: T) -> Int64
  end
  sort Ordering[T]
    requires Rank[T]
  end
  sort Ranked[E]
    requires Rank[E]
    entity ranked(v: E)
  end
  sort Crate[T]
    entity crate(r: Ranked[T])
    entity empty
  end
  sort LBox[E]
    requires SortDomain[E]
    entity lbox(v: E)
  end
  sort Pack[T]
    entity pack(v: T)
    provides Rank[Pack[T]] :- Rank[T]
    operation rank(x: Pack[T]) -> Int64 = 1
  end
  sort Wrap[T]
    rule el(?x: T) :- true
  end
  rule anyOf[A](?x: A) :- true
  rule rankedOf[E](?r: Ranked[E]) :- Rank[E], true
"#;

fn program(rest: &str) -> String {
    format!("namespace c0gk0.sortreq{SORTS}  {rest}\nend\n")
}

/// `rest` is refused at load, and each refusal that it draws names each of `parts`.
#[track_caller]
fn refused(rest: &str, parts: &[&str]) {
    let errors = load_errors_of(&program(rest));
    assert!(!errors.is_empty(), "`{rest}` is refused");
    for error in &errors {
        for part in parts {
            assert!(error.contains(part), "`{rest}`: the refusal names `{part}`: {error}");
        }
    }
}

/// The answers of `goal` over `rest`: each value, and is it unconditional?
fn rows(rest: &str, goal: &str) -> Vec<(String, bool)> {
    let mut kb = load_kb_with(&program(rest));
    shown_pattern_rows(&mut kb, &format!("c0gk0.sortreq.{goal}"))
}

fn unconditional(values: &[&str]) -> Vec<(String, bool)> {
    values.iter().map(|v| (v.to_string(), true)).collect()
}

const NO_RANK: &str = "Rank[T = c0gk0.sortreq.Colour]";

/// A TYPED VARIABLE OF A RULE HEAD, at the type and at a type that holds it: a list of it, a sort
/// with a field at it, a sort that provides `Rank` only where its part does. [H] fails each row.
#[test]
fn a_typed_variable_at_a_type_with_an_unmet_requirement() {
    for ty in ["Ranked[Colour]", "List[Ranked[Colour]]", "Crate[Colour]", "Ranked[Pack[Colour]]"] {
        refused(&format!("rule go(?r: {ty}) :- true"), &[NO_RANK, "which the sort `Ranked` requires"]);
    }
    refused(
        "rule go(?r: LBox[Handle]) :- true",
        &["SortDomain[T = c0gk0.sortreq.Handle]", "which the sort `LBox` requires"],
    );
}

/// THE CONTROL: where the requirement is met, the `fill` gives the values. Passes either way, by
/// design.
#[test]
fn a_typed_variable_at_a_type_with_its_requirement_met() {
    for (ty, values) in [
        ("Ranked[Size]", ["ranked(v: small)", "ranked(v: big)"]),
        ("Ranked[Pack[Size]]", ["ranked(v: pack(v: small))", "ranked(v: pack(v: big))"]),
        ("LBox[Colour]", ["lbox(v: red)", "lbox(v: green)"]),
    ] {
        assert_eq!(rows(&format!("rule go(?r: {ty}) :- true"), "go(?r)"), unconditional(&values), "{ty}");
    }
    assert_eq!(
        rows("rule go(?r: Crate[Size]) :- true", "go(?r)"),
        unconditional(&["empty", "crate(r: ranked(v: small))", "crate(r: ranked(v: big))"])
    );
}

/// A RULE WITH A TYPE PARAMETER writes the requirement, as an operation does, and is called at no
/// type that does not provide it. [H] fails the first row; the call at `Colour` was refused before,
/// for the guard that the rule writes.
#[test]
fn a_rule_with_a_type_parameter_writes_the_requirement() {
    refused(
        "rule anyRanked[E](?r: Ranked[E]) :- true",
        &["Rank[T = E]", "the rule does not write it", "`rule anyRanked[E](…) :- Rank[E], …`"],
    );
    assert_eq!(
        rows("rule go(?r: Ranked[Size]) :- rankedOf[Size](?r)", "go(?r)"),
        unconditional(&["ranked(v: small)", "ranked(v: big)"])
    );
    refused("rule go(?r: Ranked[Colour]) :- rankedOf[Colour](?r)", &[NO_RANK]);
}

/// A RULE OF A SORT with a typed variable at its parameter: the sort writes the requirement, and a
/// goal that calls the rule at a type with none is refused. [H] fails the first row, [T] the last.
#[test]
fn a_rule_of_a_sort_takes_the_requirement_of_its_sort() {
    refused(
        "sort Holder[T]\n    rule el(?r: Ranked[T]) :- true\n  end",
        &["the rule does not write it", "`Holder` states none"],
    );
    let holder = |at: &str| {
        format!(
            "sort Holder[T]\n    requires Rank[T]\n    rule el(?r: Ranked[T]) :- true\n  end
  rule go(?r: Ranked[{at}]) :- Holder[{at}].el(?r)"
        )
    };
    assert_eq!(rows(&holder("Size"), "go(?r)"), unconditional(&["ranked(v: small)", "ranked(v: big)"]));
    refused(&holder("Colour"), &[NO_RANK]);
}

/// A TYPE THAT A GOAL PASSES for a type parameter: written at the call, or the type of its
/// argument, and one over the rule's own parameter or its sort's. [G] fails each refusal, and [T]
/// the one through `Holder`.
#[test]
fn a_type_that_a_goal_passes() {
    for rest in [
        "rule go(?r: Ranked[Colour]) :- anyOf[Ranked[Colour]](?r)",
        "rule go(?r: Ranked[Colour]) :- Wrap[Ranked[Colour]].el(?r)",
        "rule go() :- anyOf(ranked(red))",
        "rule go() :- anyOf([ranked(red)])",
        "rule go() :- not(anyOf(ranked(red)))",
    ] {
        refused(rest, &[NO_RANK, "which the sort `Ranked` requires"]);
    }
    refused(
        "rule go[E](?e: E) :- ?r <=> ranked(?e), anyOf(?r)",
        &["Rank[T = E]", "the rule does not write it"],
    );
    for goal in ["anyOf[Ranked[Size]](?r)", "Wrap[Ranked[Size]].el(?r)"] {
        assert_eq!(
            rows(&format!("rule go(?r: Ranked[Size]) :- {goal}"), "go(?r)"),
            unconditional(&["ranked(v: small)", "ranked(v: big)"]),
            "{goal}"
        );
    }
    let own = "rule go[E](?e: E) :- Rank[E], ?r <=> ranked(?e), anyOf(?r)\n  rule atSize(?s: Size) :- go(?s)";
    assert_eq!(rows(own, "atSize(?s)"), unconditional(&["small", "big"]));
    let of_the_sort = |at: &str| {
        format!(
            "sort Holder[T]\n    requires Rank[T]\n    rule el(?x: T) :- ?r <=> ranked(?x), anyOf(?r)\n  end
  rule go(?x: {at}) :- Holder[{at}].el(?x)"
        )
    };
    assert_eq!(rows(&of_the_sort("Size"), "go(?x)"), unconditional(&["small", "big"]));
    refused(&of_the_sort("Colour"), &[NO_RANK]);
}

/// AN OPERATION that passes the type to a rule. [O] fails the first two rows; the third was refused
/// before, for the operation's own requirement.
#[test]
fn a_type_that_an_operation_passes() {
    let counts = "Int64 effects {Error}";
    refused(
        &format!("operation cnt(r: Ranked[Colour]) -> {counts} = anyOf(r).takeN(5).length()"),
        &[NO_RANK, "of `c0gk0.sortreq.Ranked` cannot be supplied"],
    );
    refused(
        &format!(
            "operation cnt[X](r: Ranked[X]) -> {counts} requires SortDomain[X] = anyOf(r).takeN(5).length()"
        ),
        &["write it in the operation's `requires`"],
    );
    refused(
        &format!(
            "operation cnt[X](r: X) -> {counts} requires SortDomain[X] = anyOf(r).takeN(5).length()
  operation run(r: Ranked[Colour]) -> {counts} = cnt(r)"
        ),
        &[NO_RANK],
    );
}

/// THE WAY OUT for an operation: it writes the requirement too. An operation that writes `requires
/// SortDomain[X]` and passes a type over `X`, such as `List[X]`, passes the `SortDomainFill[X]` that
/// its `SortDomain[X]` holds. [P] fails each row: the evaluator stopped the run, "expected
/// requirement-chain Expr", since stage 1 of the proposal.
#[test]
fn an_operation_passes_a_type_over_its_type_parameter() {
    for (requires, ty, value) in [
        ("Rank[X], SortDomain[X]", "Ranked[X]", "ranked(small)"),
        ("SortDomain[X]", "List[X]", "[small]"),
        ("SortDomain[X]", "Pack[X]", "pack(small)"),
        ("SortDomain[X]", "LBox[X]", "lbox(small)"),
    ] {
        let rest = format!(
            "operation cnt[X](r: {ty}) -> Int64 effects {{Error}} requires {requires} =
    anyOf(r).takeN(5).length()
  operation run() -> Int64 effects {{Error}} = cnt({value})
  rule go(?n: Int64) :- ?n <=> run()"
        );
        assert_eq!(rows(&rest, "go(?n)"), unconditional(&["1"]), "{ty}");
    }
}

/// A SORT WHOSE REQUIREMENT HAS NO TYPE PARAMETER is no exception: an operation that builds its
/// value is refused (`tag(red)` below), and so is a typed variable. [H] fails the first row. A sort
/// that `provides Base` has the values, by design either way.
#[test]
fn a_requirement_with_no_type_parameter() {
    let tag = |clause: &str, rest: &str| {
        format!(
            "sort Base\n  end\n  sort Tag\n    {clause} Base\n    entity tag(c: Colour)\n  end\n  {rest}"
        )
    };
    refused(&tag("requires", "rule go(?t: Tag) :- true"), &["c0gk0.sortreq.Base", "which the sort `Tag` requires"]);
    refused(&tag("requires", "operation mk() -> Tag = tag(red)"), &["c0gk0.sortreq.Base"]);
    assert_eq!(
        rows(&tag("provides", "rule go(?t: Tag) :- true"), "go(?t)"),
        unconditional(&["tag(c: red)", "tag(c: green)"])
    );
}

/// NOT ASKED: a rule that writes no type. A rule's term is matched, not built (kernel-language
/// §5.2), so the value of a fact is given as it stands. Passes either way, by design.
#[test]
fn a_rule_that_writes_no_type_is_not_asked() {
    assert_eq!(
        rows("fact have(ranked(red))\n  rule go(?r) :- have(?r)", "go(?r)"),
        unconditional(&["ranked(v: red)"])
    );
    assert_eq!(rows("rule go(?r) :- ?r <=> ranked(red)", "go(?r)"), unconditional(&["ranked(v: red)"]));
}

/// A WRITTEN GOAL `check` or `fill` at the type. Refused before this stage too, for the sort's
/// requirement is a condition of its provisions (kernel-language §8.7).
#[test]
fn a_written_goal_at_the_type() {
    refused("rule go(?r) :- SortDomainFill[Ranked[Colour]].fill(?r)", &[NO_RANK]);
    refused(
        "fact have(ranked(red))\n  rule go(?r) :- have(?r), SortDomain[Ranked[Colour]].check(?r, [], ?)",
        &[NO_RANK],
    );
}

/// A QUERY'S typed variable, at a rule that would pass the type on and at a fact, which has no
/// column typed at it. [Q] fails the refusal at the fact.
#[test]
fn a_typed_variable_of_a_query() {
    let mut kb = load_kb_with(&program("fact have(ranked(red))"));
    let ns = "c0gk0.sortreq";
    for relation in ["anyOf", "have"] {
        let refusals = query_pattern_refusals(&mut kb, &format!("{ns}.{relation}(?r: {ns}.Ranked[{ns}.Colour])"));
        assert_eq!(refusals.len(), 1, "{relation}: {refusals:?}");
        assert!(refusals[0].contains(NO_RANK), "{relation}: {refusals:?}");
    }
    assert_eq!(
        shown_pattern_rows(&mut kb, &format!("{ns}.anyOf(?r: {ns}.Ranked[{ns}.Size])")),
        unconditional(&["ranked(v: small)", "ranked(v: big)"])
    );
}

/// A DEEPLY NESTED TYPE whose sort requires a spec that requires another: the load asks each part
/// of it once, for a closed type, for one over the rule's type parameter, and for an operation's
/// call. FAILS by not ending under [E]. The call did not end before this stage
/// either.
#[test]
fn a_deeply_nested_type_with_a_requirement_at_each_level() {
    let nest = |open: &str, close: &str, inner: &str| format!("{}{inner}{}", open.repeat(40), close.repeat(40));
    let (closed, open) = (nest("HBox[", "]", "Colour"), nest("HBox[", "]", "A"));
    let mut kb = load_kb_with(&format!(
        "namespace c0gk0.deepreq
  sort Low[T]
    operation low(x: T) -> Bool
  end
  sort High[T]
    requires Low[T]
    operation high(x: T) -> Bool
  end
  enum Colour
    entity red
    provides Low[Colour]
    provides High[Colour]
    operation low(x: Colour) -> Bool = true
    operation high(x: Colour) -> Bool = true
  end
  sort HBox[E]
    requires High[E]
    entity hbox(v: E)
    provides Low[HBox[E]] :- Low[E]
    provides High[HBox[E]] :- High[E]
    operation low(x: HBox[E]) -> Bool = true
    operation high(x: HBox[E]) -> Bool = true
  end
  operation isHigh[X](x: X) -> Bool requires High[X] = High.high(x)
  operation go(x: {closed}) -> Bool = isHigh(x)
  rule closed(?x: {closed}) :- true
  rule open[A](?x: {open}, ?a: A) :- High[A], true
  rule use(?x: HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[HBox[Colour]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]) :- open(?x, red)
end
"
    ));
    let one = nest("hbox(v: ", ")", "red");
    for goal in ["closed(?x)", "use(?x)"] {
        assert_eq!(shown_pattern_rows(&mut kb, &format!("c0gk0.deepreq.{goal}")), unconditional(&[&one]), "{goal}");
    }
}

/// `Set` REQUIRES `Eq` OF ITS PARAMETER, so a rule for a set of any type writes `Eq[E]`. [A] fails
/// it: the load took the guard's own name for the type of the elements, "`T = anthill.prelude.Eq`
/// binds a type that does not provide `Eq`". A set of `Float`, whose `Eq` nothing provides, is
/// refused either way, by design.
#[test]
fn a_rule_for_a_set_of_any_type() {
    let rest = "import anthill.prelude.{Eq, Set}
  rule anySet[E](?s: Set[E]) :- Eq[E], true
  rule go(?s: Set[Int64]) :- anySet(?s)
  sort Keyed[E]
    requires Eq[E]
    entity keyed(v: E)
  end
  rule anyKeyed[E](?k: Keyed[E]) :- Eq[E], true
  rule colours(?k: Keyed[Colour]) :- anyKeyed(?k)";
    assert_eq!(rows(rest, "colours(?k)"), unconditional(&["keyed(v: red)", "keyed(v: green)"]));
    refused(
        "import anthill.prelude.{Eq, Float, Set}\n  rule anySet(?s: Set[Float]) :- true",
        &["anthill.prelude.Float", "Eq"],
    );
}

const UPPER: &str = "sort Upper[T]
    requires Rank[T]
    operation up(x: T) -> Int64
  end
  sort Eight
    entity eight
    provides Rank[Eight]
    provides Upper[Eight]
    operation rank(x: Eight) -> Int64 = 8
    operation up(x: Eight) -> Int64 = 9
  end";

/// A REQUIREMENT BRINGS WHAT IT REQUIRES (kernel-language §5.3): `Upper[E]` brings `Rank[E]`, for a
/// rule that writes it and for one whose sort does, and a goal at a type that provides `Rank` alone
/// is refused. [C] fails each answer; [T] fails the last refusal.
#[test]
fn a_requirement_that_another_one_brings() {
    let own = format!("{UPPER}\n  rule r[E](?x: Ranked[E]) :- Upper[E], true\n  rule go(?x: Ranked[Eight]) :- r[Eight](?x)");
    assert_eq!(rows(&own, "go(?x)"), unconditional(&["ranked(v: eight)"]));
    let holder = |at: &str| {
        format!(
            "{UPPER}\n  sort Holder[T]\n    requires Upper[T]\n    rule el(?r: Ranked[T]) :- true\n  end
  rule go(?x: Ranked[{at}]) :- Holder[{at}].el(?x)"
        )
    };
    assert_eq!(rows(&holder("Eight"), "go(?x)"), unconditional(&["ranked(v: eight)"]));
    refused(&holder("Size"), &["Upper[T = c0gk0.sortreq.Size]"]);
}

/// A REQUIREMENT OF THE SORT AT A TYPE BUILT OF ITS PARAMETER cannot be passed by a goal, so the
/// rule that needs it is refused. [N] fails it: the rule loaded, and `Holder[Colour].el(?r)` gave
/// `ranked(v: pack(v: red))`.
#[test]
fn a_requirement_of_the_sort_at_a_type_built_of_its_parameter() {
    refused(
        "sort Holder[T]\n    requires Rank[Pack[T]]\n    rule el(?r: Ranked[Pack[T]]) :- true\n  end
  rule go(1) :- Holder[Colour].el(?r)",
        &["which no goal can pass to the rule"],
    );
}

/// A TYPE OVER THE SORT'S PARAMETER THAT A GOAL WRITES and no column of the rule names. [T] fails
/// the refusal.
#[test]
fn a_type_at_a_parameter_that_no_column_names() {
    let holder = |at: &str| {
        format!(
            "sort Holder[T]\n    requires Rank[T]\n    rule f(?n: Int64) :- Wrap[Ranked[T]].el(?r), ?n <=> 1\n  end
  rule go(?n: anthill.prelude.Int64) :- Holder[{at}].f(?n)"
        )
    };
    assert_eq!(rows(&holder("Size"), "go(?n)").first(), Some(&("1".to_owned(), true)));
    refused(&holder("Colour"), &[NO_RANK]);
}
