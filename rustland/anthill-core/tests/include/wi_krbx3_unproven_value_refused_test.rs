//! WI-20261221-KRBX3 (proposal 060 §2, §3) — A VALUE WITH NO PROOF IS NOT PASSED AT A TYPED
//! POSITION: a typed column of a goal, a typed field of an entity, a parameter or the declared
//! result of an operation. The load refuses the rule or the query, and says to narrow the value, or
//! to write the type. And a new variable is no argument of an operation.
//!
//! Each program that is refused stands beside one that loads and answers. A program here is
//! refused by `typing::unproved_values`; with that check left out each of them loads.
//!
//! BACKED OUT, each part alone, and the tests that fail:
//!
//! * a pattern in a rule head gives its typed variable no type: `a_typed_variable_in_a_head_pattern_…`;
//! * a quoted call is read as a call: `a_quoted_call_is_no_call`, and the set literal of a query in
//!   `a_set_literal_in_a_contract_test`;
//! * the head of a `fill` rule is read as an untyped column: seven tests of `wi_krbx3_narrow_test`;
//! * one fault is said as often as it is found: 17 tests of older files that count the refusals.

use crate::common::{load_errors_of, load_kb_with, run_time_goals, shown_rows, unrendered_load_errors_of};
use anthill_core::kb::resolve::ResolveConfig;

/// The rules of the proposal's section 3, and the values its programs read.
const BASE: &str = "
  import anthill.prelude.{Bool, Int64, List, Option}
  import anthill.prelude.List.{cons, nil}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  entity box(v: Int64)
  rule isInts(?l: List[Int64]) :- true
  rule src(?l) :- ?l <=> [1, 2]
  rule src(?l) :- ?l <=> \"junk\"
  rule num(?n: Int64) :- ?n <=> 1
  rule same(?x) :- true
  rule colour(?c: Colour) :- true
  rule named(?a, ?b) :- true
  operation inc(n: Int64) -> Int64 = n + 1
  operation inc5(n: Int64) -> Int64 = match n
    case 5 -> 6
  rule src2(?n) :- ?n <=> 5
  rule src2(?n) :- ?n <=> \"junk\"
  rule ownI(?n: Int64) :- src2(?n)
  rule useInt(?n: Int64, ?x) :- ?x <=> inc5(?n)
";

fn program(rules: &str) -> String {
    format!("namespace krbx3u\n{BASE}{rules}\nend\n")
}

/// `rules` is refused with one error, which says `why`.
#[track_caller]
fn refused(rules: &str, why: &str) {
    let errors = load_errors_of(&program(rules));
    assert!(errors.len() == 1 && errors[0].contains(why), "`{rules}` is refused for `{why}`; got {errors:#?}");
}

/// Over `rules` the query `q(?x)` gives the unconditional answers `answers`.
#[track_caller]
fn answers(rules: &str, answers: &[&str]) {
    let mut kb = load_kb_with(&program(rules));
    let mut rows = shown_rows(&mut kb, "krbx3u.q");
    rows.sort();
    let expected: Vec<(String, bool)> = answers.iter().map(|a| (a.to_string(), true)).collect();
    assert_eq!(rows, expected, "{rules}");
}

const UNPROVEN: &str = "expected a value whose type is proven";

/// An untyped column of a goal gives its variable no proof, before the typed position or after it,
/// and `<=>` passes that on. A written `check` proves nothing. `narrow` gives a second variable.
#[test]
fn a_value_of_an_untyped_column_is_narrowed() {
    for body in [
        "src(?l), isInts(?l)",
        "isInts(?l), src(?l)",
        "isInts(?m), ?m <=> ?l, src(?l)",
        "src(?l), SortDomain[List[Int64]].check(?l, [], ?), isInts(?l)",
        // A part of such a value has none.
        "src(?l), ?l <=> cons(?h, ?), ?n <=> inc(?h)",
    ] {
        refused(&format!("  rule q(1) :- {body}"), UNPROVEN);
    }
    answers("  rule q(1) :- src(?l), SortDomain[List[Int64]].narrowAndFill(?l, ?ints), isInts(?ints)", &["1"]);
}

/// Each typed position. The control beside each: the variable of a typed column.
#[test]
fn each_typed_position_asks_a_proof() {
    for (body, control) in [
        ("src2(?n), num(?n)", "ownI(?n), num(?n)"),
        ("src2(?n), ?b <=> box(v: ?n)", "ownI(?n), ?b <=> box(v: ?n)"),
        ("src2(?n), ?r <=> inc(?n)", "ownI(?n), ?r <=> inc(?n)"),
        ("ownI(?n), src2(?r), inc(?n, ?r)", "ownI(?n), inc(?n, ?r)"),
    ] {
        refused(&format!("  rule q(1) :- {body}"), "].narrowAndFill(?");
        let errors = load_errors_of(&program(&format!("  rule q(1) :- {control}")));
        assert_eq!(errors, Vec::<String>::new(), "{control}");
    }
}

/// The rule's own untyped head column is refused, and the message says to write its type. A typed
/// variable of the head has its type at every goal: a value that an untyped column gives it is
/// tested first.
#[test]
fn a_head_column_writes_its_type() {
    refused("  rule q(?l) :- isInts(?l)", "comes from the rule's own head, whose column has no written type; write its type there");
    answers("  rule q(?l: List[Int64]) :- src(?l), isInts(?l)", &["[1, 2]"]);
    answers("  rule q(?l: List[Int64]) :- isInts(?l), src(?l)", &["[1, 2]"]);
}

/// A new variable is no argument of an operation. At a typed column of a rule it gets its type.
#[test]
fn a_new_variable_is_no_argument_of_an_operation() {
    let why = "expected a value: an operation computes its result from the values of its arguments";
    refused("  rule q(?x: Int64) :- ?x <=> inc5(?n), ownI(?n)", why);
    refused("  rule q(?x: Int64) :- ?x <=> inc5(?n)", why);
    answers("  rule q(?x: Int64) :- ownI(?n), ?x <=> inc5(?n)", &["6"]);
    answers("  rule q(?x) :- useInt(?n, ?x), ownI(?n)", &["6"]);
}

/// The goals of `a & b` stand together, and one branch of `a | b` gives no value to another.
/// Fails with a connective read as a relation of rules, whose columns have no type.
#[test]
fn a_connective_is_no_untyped_column() {
    answers("  rule q(?x: Int64) :- (num(?n) & num(?n)), ?x <=> inc(?n)", &["2"]);
    answers("  rule q(?n: Int64) :- (colour(?c), ?n <=> 1) | (same(?c), ?n <=> 2)", &["1", "2"]);
    answers(
        "  fact box(v: 7)\n  rule q(?n: Int64) :- (box(v: ?c), ?n <=> inc(?c)) | (same(?c), ?n <=> 2)",
        &["2", "8"],
    );
    refused("  rule q(1) :- same(?c), (colour(?c) | num(1))", UNPROVEN);
    refused("  rule q(1) :- same(?c) & colour(?c)", UNPROVEN);
}

/// A `fill` rule runs for a variable with no value, so the variables of its head are new variables
/// of its body (proposal 077.1 §7). A rule of another relation with the same head is refused.
#[test]
fn the_head_of_a_fill_rule_is_no_untyped_column() {
    let two = "  sort Two[E]
    entity two(a: E, b: E)
    provides SortDomainFill[Two[E]] where
      rule fill(two(?x, ?y)) :- SortDomainFill[E].fill(?x), SortDomainFill[E].fill(?y), ?x !== ?y
    end
  end
";
    answers(&format!("{two}  rule q(?t: Two[Bool]) :- true"), &["two(a: false, b: true)", "two(a: true, b: false)"]);
    refused(&format!("{two}  rule q(two(?x, true)) :- ?x !== true"), UNPROVEN);
}

/// A part of a goal's argument that stands where the head's pattern has a typed variable is at its
/// type. A pattern with an untyped variable gives none.
#[test]
fn a_typed_variable_in_a_head_pattern_types_its_part() {
    let rules = |x: &str| {
        format!(
            "  rule plus(some({x}), ?r: Int64) :- ownI(?n), ?r <=> inc(?n)\n  \
             rule q(?r: Int64) :- plus(some(?a), ?r), num(?a)"
        )
    };
    answers(&rules("?x: Int64"), &["6"]);
    // A rule at another constructor, one with no fields too, gives the part nothing.
    answers(
        "  import anthill.prelude.Option.{none}
  rule both(some(?x: Int64)) :- true
  rule both(none) :- true
  rule q(?r: Int64) :- ownI(?a), both(some(?a)), ?r <=> inc(?a)",
        &["6"],
    );
    refused(&rules("?x"), UNPROVEN);
}

/// A call held as data computes nothing: `quoted(term: …)` takes a variable with no value.
#[test]
fn a_quoted_call_is_no_call() {
    answers("  rule q(1) :- same(anthill.reflect.quoted(term: inc(?n)))", &["1"]);
    refused("  rule q(1) :- same(inc(?n))", "expected a value");
}

/// A query is held to the same rule. A `fill` goal in front gives a variable its type.
#[test]
fn a_query_is_held_to_it() {
    let mut kb = load_kb_with(&program(""));
    let mut asked = |goals: &[&str]| -> Result<usize, String> {
        let goals = run_time_goals(&mut kb, goals);
        match kb.resolve_with_stats(&goals, &ResolveConfig::default()) {
            Ok((answers, _)) => Ok(answers.len()),
            Err(refused) => Err(refused.to_string()),
        }
    };
    let refused = asked(&["krbx3u.src2(?n)", "krbx3u.num(?n)"]).expect_err("`src2` has no type");
    assert!(refused.contains(UNPROVEN), "{refused}");
    assert_eq!(asked(&["krbx3u.ownI(?n)", "krbx3u.inc(?n, ?r)"]), Ok(1));
}

/// One refusal for one variable of the head, wherever it stands in the body.
#[test]
fn a_head_column_is_refused_once() {
    let errors = unrendered_load_errors_of(&program("  rule q(?n) :- num(?n), ?a <=> inc(?n), ?b <=> box(v: ?n)"));
    assert_eq!(errors.len(), 1, "{errors:?}");
}

/// `Term` takes every value (kernel-language §6.3), so a value that comes out of a column, a field or
/// the rule's own head at `Term` has no proof at another type. It is passed on at `Term`.
///
/// FAILS with a value at `Term` counted as proven (`vars_at_term` giving none): `tv(?x), colour(?x)` loaded, and `colour` took `7`.
/// With it fail `a_comparison_of_a_value_at_term_is_refused_at_load` and the row `tv` of
/// `a_value_of_some_type_is_refused_where_it_meets_the_type`.
#[test]
fn a_value_at_term_has_no_proof_at_another_type() {
    const TERM: &str = "  import anthill.reflect.{Term}
  fact raw(red)
  fact raw(7)
  entity held(p: Term)
  fact held(p: green)
  fact held(p: 8)
  rule tv(?x: Term) :- raw(?x)
  rule terms(?l: List[Term]) :- true
  rule ints(?l: List[Int64]) :- true
  entity heldIn(o: Option[Term])
  fact heldIn(o: some(9))
  operation same1(t: Term) -> Term = t
";
    let said = "comes from the field `held.p`, which is at `Term` there";
    for (rule, why) in [
        ("rule q(1) :- tv(?x), colour(?x)", "comes from `tv`, whose column is at `Term` there, and `Term` takes every value"),
        ("rule q(?r) :- tv(?x), ?r <=> inc(?x)", "comes from `tv`, whose column is at `Term`"),
        ("rule q(?x: Term) :- colour(?x)", "comes from the rule's own head, which is at `Term`"),
        ("rule q(1) :- held(p: ?x), colour(?x)", said),
        ("rule q(?b: held) :- ?b <=> held(p: ?x), colour(?x)", said),
        ("rule q(held(p: ?x)) :- colour(?x)", "comes from the rule's own head, which is at `Term`"),
        // A part of a value at a type that holds `Term`.
        ("rule q(1) :- heldIn(o: some(?x)), colour(?x)", "comes from the field `heldIn.o`, which is at `Term`"),
        ("rule q(1) :- terms([?x]), colour(?x)", "comes from `terms`, whose column is at `Term`"),
        ("rule q(1) :- tv(some(?x)), colour(?x)", "comes from `tv`, whose column is at `Term`"),
        ("rule q(1) :- ?x <=> same1(?t), tv(?t), colour(?x)", "comes from the result of `same1`, which is at `Term`"),
    ] {
        let errors = load_errors_of(&program(&format!("{TERM}  {rule}")));
        assert!(
            errors.len() == 1 && errors[0].contains(UNPROVEN) && errors[0].contains(why),
            "`{rule}` is refused for `{why}`; got {errors:#?}"
        );
    }
    answers(&format!("{TERM}  rule q(?x: Term) :- tv(?x)"), &["7", "red"]);
    // A list with such a part is a `List[Term]`, and a part at another type is one.
    answers(&format!("{TERM}  rule q(1) :- tv(?t), ?l <=> [same1(?t)], terms(?l)"), &["1"]);
    answers(&format!("{TERM}  rule q(1) :- ints([?x]), num(?x)"), &["1"]);
    answers(&format!("{TERM}  rule q(?x: Colour) :- tv(?x)"), &["red"]);
    answers(&format!("{TERM}  rule q(?x: Colour) :- held(p: ?x)"), &["green"]);
    answers(
        &format!("{TERM}  rule q(?y: Colour) :- tv(?x), SortDomain[Colour].narrowAndFill(?x, ?y), colour(?y)"),
        &["red"],
    );
}

/// What is taken out of a value at a type that holds `Term`, `Option[Term]`, by a variable of it, may be
/// any value too. And a value built of one stands where the type has `Term` at that part.
///
/// FAILS with `spread_terms` giving nothing: a row whose value comes out of `inOpt`, `inList`, `mko` or `mkl`
/// loads, and `colour` takes `5` or `8`. FAILS with `takes_its_terms` false: a list of `tv`'s value is refused
/// at `List[Term]`. The two rows of `tv` in the first list, and the last row of all, pass either way.
#[test]
fn a_type_that_holds_term_proves_what_it_says_and_no_more() {
    const HOLDS: &str = "  import anthill.reflect.{Term, as_term}
  fact raw(red)
  fact raw(7)
  rule tv(?x: Term) :- raw(?x)
  entity inOpt(o: Option[Term])
  fact inOpt(o: some(5))
  fact inOpt(o: some(green))
  entity inList(l: List[Term])
  fact inList(l: [5])
  operation mkl() -> List[Term] = [as_term(8)]
  operation mko() -> Option[Term] = some(as_term(8))
  rule opts(?o: Option[Term]) :- true
  rule terms(?l: List[Term]) :- true
  rule lists(?l: List[List[Term]]) :- true
  rule colours(?l: List[Colour]) :- true
";
    for (rule, why) in [
        ("rule q(1) :- inOpt(o: ?y), ?y <=> some(?z), colour(?z)", "the field `inOpt.o`, which is at `Term`"),
        ("rule q(1) :- inOpt(o: ?y), (?y <=> some(?z) & colour(?z) | ?y <=> ?)", "the field `inOpt.o`"),
        ("rule q(1) :- (inOpt(o: ?y) | opts(?y)), ?y <=> some(?z), colour(?z)", "the field `inOpt.o`"),
        ("rule q(1) :- ?y <=> mko(), ?y <=> some(?z), colour(?z)", "the result of `mko`, which is at `Term`"),
        ("rule q(1) :- some(?z) <=> mko(), colour(?z)", "the result of `mko`, which is at `Term`"),
        ("rule q(1) :- inList(l: ?y), (forall ?z in ?y: colour(?z))", "the field `inList.l`, which is at `Term`"),
        ("rule q(1) :- (forall ?z in mkl(): colour(?z))", "the result of `mkl`, which is at `Term`"),
        ("rule q(?y: List[Term]) :- (forall ?z in ?y: colour(?z))", "the rule's own head, which is at `Term`"),
        ("rule q(1) :- tv(?t), ?l <=> [?t], colours(?l)", "comes from `tv`, whose column is at `Term`"),
        ("rule q(1) :- tv(?t), ?l <=> [?t], ?l <=> [?z], colour(?z)", "comes from `tv`, whose column is at `Term`"),
    ] {
        let errors = load_errors_of(&program(&format!("{HOLDS}  {rule}")));
        assert!(
            errors.len() == 1 && errors[0].contains(UNPROVEN) && errors[0].contains(why),
            "`{rule}` is refused for `{why}`; got {errors:#?}"
        );
    }
    // The load narrows such a value for a typed variable of the head.
    answers(&format!("{HOLDS}  rule q(?z: Colour) :- inOpt(o: ?y), ?y <=> some(?z)"), &["green"]);
    for (rule, said) in [
        ("rule q(1) :- tv(?t), ?l <=> [?t], terms(?l)", &["1"][..]),
        ("rule q(1) :- raw(?t), ?l <=> [?t], terms(?l)", &["1"]),
        ("rule q(1) :- tv(?t), ?o <=> some(?t), opts(?o)", &["1"]),
        ("rule q(1) :- tv(?t), ?l <=> [?t], ?m <=> [?l], lists(?m)", &["1"]),
        ("rule q(?l: List[Term]) :- tv(?t), ?l <=> [?t]", &["[7]", "[red]"]),
        ("rule q(1) :- inList(l: ?y), terms(?y)", &["1"]),
    ] {
        answers(&format!("{HOLDS}  {rule}"), said);
    }
}

/// The same where the value comes through an operation or a rule whose type names a type parameter: at
/// `List[Term]`, `same` gives a `List[Term]`.
///
/// FAILS with `settle_results` doing nothing: the rows with `same(?y)` in the place of a value load, and
/// `colour` takes `5`. FAILS with `settle_elements` doing nothing: so does the row with `alike`.
/// The rows that load pass either way.
#[test]
fn a_value_at_term_has_no_proof_behind_a_type_parameter() {
    const GENERIC: &str = "  import anthill.reflect.{Term}
  entity inList(l: List[Term])
  fact inList(l: [5])
  operation same[A](l: List[A]) -> List[A] = l
  rule alike[A](?a: List[A], ?b: List[A]) :- ?a <=> ?b
  rule terms(?l: List[Term]) :- true
";
    let mut not_refused = Vec::new();
    for rule in [
        "inList(l: ?y), same(?y) <=> [?z], colour(?z)",
        "inList(l: ?y), (forall ?z in same(?y): colour(?z))",
        "inList(l: ?y), (forall ?z in same(same(?y)): colour(?z))",
        "inList(l: ?y), ?m <=> same(?y), (forall ?z in ?m: colour(?z))",
        "inList(l: ?y), alike(?y, ?m), (forall ?z in ?m: colour(?z))",
    ] {
        let errors = load_errors_of(&program(&format!("{GENERIC}  rule q(1) :- {rule}")));
        if errors.is_empty() || !errors.iter().all(|e| e.contains(UNPROVEN)) {
            not_refused.push((rule, errors));
        }
    }
    assert!(not_refused.is_empty(), "each is refused for a value with no proof; not so: {not_refused:#?}");
    for rule in [
        "inList(l: ?y), ?m <=> same(?y), terms(?m)",
        "?m <=> same([red]), ?m <=> [?z], colour(?z)",
        "?m <=> same([red]), (forall ?z in ?m: colour(?z))",
        "alike([red], ?m), (forall ?z in ?m: colour(?z))",
    ] {
        answers(&format!("{GENERIC}  rule q(1) :- {rule}"), &["1"]);
    }
}

/// The load ends where two variables are joined to each other and each to such a value, and where a
/// variable is joined to a value that holds it, at a type that grows by it.
///
/// FAILS with `takes_terms_asked` asking a variable whose answer waits for this one's: the first row
/// overflows the stack. FAILS with `spread_terms` taking a variable out of itself: the last row's load
/// has no end, and overflows the stack. The refused row passes either way.
#[test]
fn the_load_ends_where_variables_at_term_are_joined_in_a_circle() {
    const HELD: &str = "  import anthill.reflect.{Term}
  entity tval(v: Term)
  fact tval(v: 1)
  rule terms(?l: List[Term]) :- true
  rule colours(?l: List[Colour]) :- true
";
    let circle = "?l <=> ?m, ?l <=> [?t], ?m <=> [?t]";
    answers(&format!("{HELD}  rule q(1) :- tval(v: ?t), {circle}, terms(?l)"), &["1"]);
    let errors = load_errors_of(&program(&format!("{HELD}  rule q(1) :- tval(v: ?t), {circle}, colours(?l)")));
    assert!(errors.len() == 1 && errors[0].contains("the field `tval.v`"), "got {errors:#?}");
    let grows = "  sort Nest[T]
    entity leaf(v: T)
    entity nest(n: Nest[List[T]])
  end
  entity hn(n: Nest[Term])
  fact hn(n: leaf(v: 1))
  rule q(1) :- hn(n: ?x), ?x <=> nest(n: ?x)
";
    answers(&format!("{HELD}{grows}"), &[]);
}
