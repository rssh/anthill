//! WI-20261227-0H77H — whether a COMPUTED value given for an `Option` field is the field's value
//! or its payload is decided by its type (kernel-language §4.4), in every spelling of the
//! construction and in every place one stands.
//!
//! The loader puts `some(…)` around WRITTEN data alone (`load::is_written_payload`), where no type
//! is needed to know what it is. Before, it put one around every value but a variable, `some` and
//! `none` — in the named and the positional spelling, not in the mixed one and not in a query — so
//! over `opt(n) -> Option[T = String]` and `txt(n) -> String` the goal `item(id: 1, note: opt(1))`
//! was refused, "expected Option[T = String], got Option[T = Option[T = String]]", and the goal
//! `item(txt(1), id: 1)` was, "expected String, got Option[T = String]".
//!
//! WHO DECIDES NOW, and the back-out that fails each part (MEASURED 2026-12-27 and 28, one change of
//! the product at a time, each when its part was built and not all again on the finished tree, over
//! the tests named `wi_0h77h`, `wi_1f0qp`, `wi_byj0x` and `wi_rah0z`):
//! - `a_goal_of_a_rule_body_takes_the_value_or_its_payload_by_type`: a stored goal's slots are
//!   not settled; a construction's payload is not noted.
//! - `a_field_at_a_type_parameter_takes_the_payload`: constraint pass does not meet the
//!   payload.
//! - `an_operations_equation_holds_what_its_body_gives`: a name bound in the body is data; a
//!   method's call with no argument is a name.
//! - `a_call_in_a_head_is_stored_as_written`: loader wraps a call too.
//! - `a_call_in_a_head_that_gives_the_payload_is_refused`: a call that is a bare name in a head
//!   is not read; a call of defaults in a head is read as the function; f() is read as the
//!   function's name; the calls a head's call holds are not read; a head call's own Option
//!   parameter takes no payload.
//! - `a_call_an_operation_is_given_in_an_equation_runs`: the head refusal is asked of an
//!   operation's argument.
//! - `an_equations_sides_are_stored_as_written`: an equation's sides are not read.
//! - `an_option_at_an_option_of_term_is_the_value`: an option at Option[Term] is read as the
//!   payload; a reflect constructor is no written data.
//! - `a_function_named_in_an_option_field_is_its_payload`: a function's name is left to the
//!   typer; a nullary name at a function payload is its call.
//! - `a_payload_at_a_relations_option_column_is_refused`: constraint pass meets the payload at
//!   a relation's column.
//! - `a_later_load_leaves_a_goal_as_it_was_typed`: what the typer typed whole is settled again.
//! - `an_equation_keeps_the_some_of_a_value_that_is_rewritten`: an equation takes no some from
//!   the typer; the payload's place is its typed node's.
//! - `a_payload_in_a_contract_is_refused`: a payload in a contract is not refused.
//! - `a_bare_option_takes_any_value_that_is_no_option_as_its_payload`: a bare Option takes no
//!   payload from its type; a call that gives no option is no payload of a bare Option; an open
//!   value that can be no option is not wrapped; a construction infers from the whole Option; a
//!   call infers from the whole Option; a bare Option is handed down to a call; an option of an
//!   open type is asked as it is.
//! - `a_payload_in_a_sorts_goal_is_refused`: a sort's goal is not asked for payloads.
//! - `a_field_declared_a_parameter_takes_no_payload`: a slot declared a parameter takes a
//!   payload.
//! - `a_written_some_over_a_value_of_unknown_type_is_the_fields`: a written some in a goal that
//!   does not type may be the payload; a goal's undecided value is stored; a written some is
//!   final in a goal and a contract; a written some over an untyped value is refused.
//! - `a_generic_call_waits_for_what_it_holds`: a value whose type is open does not wait.
//! - `an_option_of_a_subtype_is_the_payload_of_an_option_of_options`: an option is no payload
//!   of an option of options; an option of options is met by equality.
//! - `a_goals_value_that_equations_rewrite_is_wrapped_as_written`: a goal's nested construction
//!   is not settled; an equation's rewrite of a payload loses it.
//! - `a_value_beside_an_argument_of_unknown_type_is_settled_by_its_own`: a value beside an
//!   untyped argument is not settled.
//! - `a_reflect_constructor_and_a_name_are_written_data`: a nullary name at a Symbol payload is
//!   its call; an opaque sort may become an option.
//! - `a_name_that_names_no_value_is_written_data`: a head's value that is no operation's call
//!   is not held; a name that names no value is not data; an equation function's name is data.
//! - `a_const_on_an_equations_side_is_its_value_or_its_type`: a const on an equation's side is
//!   left to the typer; a dotted name is not read by the loader.
//! - `arithmetic_over_untyped_variables_is_the_payload`: what a call requires does not say it
//!   gives no option; the spec whose member the call is is not asked; the operation's own
//!   requires is not asked.
//! - `an_argument_beside_the_slot_says_what_it_holds`: an option does not wait for what the
//!   slot holds; a construction reads an option at an unfixed payload in its turn.
//! - `a_call_that_gives_a_constructors_type_is_an_option`: a constructor's type is no option.
//! - `a_compound_expression_is_typed_where_it_runs`: what a compound expression holds is judged
//!   in a head.
//! - `a_written_some_is_read_by_what_it_holds`: a written some is final in a head; a contract
//!   does not read the argument beside a slot; a literal in a written some is not asked; what a
//!   written some holds is no payload in a goal; an undecided slot is read as declared.
//! - `an_operations_equation_holds_a_written_some_as_its_body_gives_it`: a payload joins as the
//!   option it is; a payload written some is noted by its own place alone; the loader does not
//!   hold a some at a payload of unknown type.
//! - `an_untyped_load_holds_the_equation_for_the_typer`: an operation's equation is stored
//!   before the typer.
//! - `a_value_of_the_type_the_field_holds_is_the_payload`: a payload in a head is not refused;
//!   the slot is read as declared; a value of the type the slot holds may be either.
//! - `a_call_in_a_head_of_unknown_type_is_refused`: a head is judged before the body types it;
//!   a head's undecided value is stored.
//! - `a_quote_holds_its_code_as_written`: a quote in a goal is settled; a quote in a head is
//!   judged; a quote in a contract is judged; a payload in a quote gets its some.
//! - `a_literal_at_an_option_of_options_is_refused`: a literal at an option of options is not
//!   checked in a fact.
//! - `a_contracts_value_is_no_call_to_check`: a value typed for its type is a call to check.
//! - `a_payload_given_to_an_operation_that_clauses_define_is_refused`: an operation's goal that
//!   clauses answer takes the payload.
//! - `the_deepest_option_says_what_the_fields_hold`: a construction reads its options in the
//!   order declared; a clause reads its options in the order written; a head's options are
//!   judged in the order written; a head's option says nothing of the other fields; an option
//!   of an open type is met by conformance alone.
//! - `a_method_call_in_a_contracts_option_field_is_named_as_one`: a contract's undecided value
//!   is stored; a contract's method call is a value of unknown type.
//! - `the_type_a_construction_fills_says_what_its_field_holds`: a goal is not typed whole for
//!   its slots; a contract's tuple tells its components nothing; a tuple's type is not looked
//!   into; a construction's bracket is not read in a goal; what a rule's goal holds is typed on
//!   its own.
//! - `a_payload_inside_a_guard_is_refused_and_not_dropped`: a field's declared type tells
//!   nothing where no slot does; what a contract's goal holds is typed on its own; a contract's
//!   goal is read as written and not as typed.
//! - `what_another_goal_says_of_the_slot_reaches_the_value`: a payload the clause's typing
//!   finds is not kept.
//! - `a_call_with_a_type_argument_is_what_its_operation_is_declared_to_give`: a call that does
//!   not type is of unknown type.
//! - `a_call_with_no_argument_in_a_query_is_no_function_name`: f() in a query is the function's
//!   name.
//! - `a_contracts_payload_is_found_whatever_the_typing_makes_of_the_call`: a goal's result
//!   column is not read.
//! - `a_slot_says_what_a_value_deep_in_an_argument_is`: a literal argument has no slot looked
//!   up; what a call is given is found by place; a call's argument is not told what holds its
//!   payload; a construction in an operation's body tells its fields nothing.
//! - `the_argument_that_gives_no_option_is_found_by_its_parameter`: what gives no option is
//!   found by place; the argument the call gives is not asked.
//! - `a_call_with_a_callback_is_told_what_its_other_arguments_hold`: a call tells its arguments
//!   nothing of its result's slot; a staged argument is told nothing; what waits for a staged
//!   argument is told nothing; a call with a lambda is typed at nothing in a clause; the type a
//!   construction is expected at says nothing of its fields; a construction or a call in a goal
//!   tells its arguments nothing.
//! - `a_projection_the_callee_names_is_no_hint_for_a_payload`: a projection of the callee's is
//!   a hint.
//! - `a_field_of_a_contracts_parameter_has_its_declared_type`: a copied projection loses its
//!   type arguments.
//! - `a_payload_leaves_the_callees_other_parameters_to_the_argument`: a hint holds the callee's
//!   variables; the expected type fixes what the payload's field would; a payload fixes nothing
//!   where nothing joins; a payload is read before what joins; a payload's slot replaces the
//!   hint; a function's type in a hint is said as not known; a function's type written Function
//!   is said as not known.
//! - `a_value_under_a_contracts_quantifier_is_settled_by_its_type`: a closed slot leaves what
//!   is under it undecided; a quantifier's variable has no type in a contract; a slot under
//!   what does not type is decided; an open slot decides; what a goal stands in may say what is
//!   not known in it; a quantifier may say what is not known in its collection; an option in a
//!   goal that does not type is the slot's own.
//!
//! Two changes fail no test here: a call's payload is not noted, which nothing reads today
//! (`env.rs`, `OptionPayloads`), and a declared type parameter is no open type, which is older
//! code that this decision reads.

use anthill_core::kb::load::LoadOptions;
use anthill_core::kb::node_occurrence::Expr;
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term::Term;
use anthill_core::kb::typing::{
    in_body_proof_goal, prove_from_gamma_verdict, FlowEnv, GammaVerdict,
};
use anthill_core::kb::KnowledgeBase;

const NS: &str = "test.wi0h77h";

const SRC: &str = r#"
namespace test.wi0h77h
  import anthill.prelude.{Int64, Option, String}
  import anthill.prelude.Option.{some, none}
  sort Item
    entity item(id: Int64, note: Option[T = String])
  end
  import test.wi0h77h.Item.{item}
  sort Box[E]
    entity box(v: Option[T = E])
  end
  import test.wi0h77h.Box.{box}
  entity holder(id: Int64, src: Item)
  entity nest(id: Int64, note: Option[T = Option[T = String]])
  entity named(id: Int64, name: String)
  operation opt(n: Int64) -> Option[T = String] = some("x")
  operation txt(n: Int64) -> String = "x"
  operation inc(n: Int64) -> Int64 = n + 1
  operation same[A](a: A) -> A = a
  fact item(id: 1, note: some("x"))
  fact holder(id: 1, src: item(id: 1, note: some("x")))
  fact named(id: 1, name: "x")
  fact nest(id: 1, note: some(some("x")))
  fact box(v: some(2))
"#;

fn source(body: &str) -> String {
    format!("{SRC}{body}\nend\n")
}

fn kb(body: &str) -> KnowledgeBase {
    crate::common::load_kb_with(&source(body))
}

/// The answers of the query `pattern`, and how many of them are definite.
fn counts(kb: &mut KnowledgeBase, pattern: &str) -> (usize, usize) {
    let goal = crate::common::query_pattern_term(kb, pattern);
    let sols = kb.resolve_typed(&goal, &ResolveConfig::default());
    let def = sols.iter().filter(|s| s.is_definite()).count();
    (sols.len(), def)
}

/// Each computed value, by what it gives: an option, the field's value; or a string, its payload.
/// `before` is a goal the value reads.
const VALUES: &[(&str, &str, &str)] = &[
    ("opt", "", "opt(1)"),
    ("genericOpt", "", "same(some(\"x\"))"),
    ("projectionOpt", "holder(id: 1, src: ?h), ", "?h.note"),
    ("branchesOpt", "", "(if true then some(\"x\") else none())"),
    ("txt", "", "txt(1)"),
    ("genericTxt", "", "same(\"x\")"),
    (
        "projectionTxt",
        "named(id: 1, name: ?n), holder(id: 1, src: ?h), ",
        "same(?n)",
    ),
    ("branchesTxt", "", "(if true then \"x\" else \"y\")"),
];

/// The three spellings of `item` at `id` and a note.
fn spellings(id: usize, note: &str) -> [(&'static str, String); 3] {
    [
        ("Named", format!("item(id: {id}, note: {note})")),
        ("Positional", format!("item({id}, {note})")),
        ("Mixed", format!("item({note}, id: {id})")),
    ]
}

/// A GOAL OF A RULE BODY meets `fact item(id: 1, note: some("x"))` whichever way it is written and
/// whichever of the two its value gives. CONTROL: `item` at `id: 2`, of which there is no fact.
#[test]
fn a_goal_of_a_rule_body_takes_the_value_or_its_payload_by_type() {
    let mut rules = String::new();
    let mut names = Vec::new();
    for (name, before, value) in VALUES {
        for (spelling, goal) in spellings(1, value) {
            rules += &format!("  rule {name}{spelling}(1) :- {before}{goal}\n");
            names.push((format!("{name}{spelling}"), (1, 1)));
        }
        let (_, other) = &spellings(2, value)[0];
        rules += &format!("  rule {name}Other(1) :- {before}{other}\n");
        names.push((format!("{name}Other"), (0, 0)));
    }
    let mut kb = kb(&rules);
    for (name, expected) in names {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{name}(1)")),
            expected,
            "{name}"
        );
    }
}

/// THE PAYLOAD IS COMPARED: a value that gives another string finds nothing, so the rows above do
/// not answer for want of a comparison.
#[test]
fn another_payload_is_not_found() {
    let mut kb = kb(r#"
  operation other(n: Int64) -> String = "y"
  operation otherOpt(n: Int64) -> Option[T = String] = some("y")
  rule payload(1) :- item(id: 1, note: other(1))
  rule value(1) :- item(id: 1, note: otherOpt(1))
"#);
    for rule in ["payload", "value"] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (0, 0),
            "{rule}"
        );
    }
}

/// A QUERY reads the same construction as the rule body does.
#[test]
fn a_query_takes_the_value_or_its_payload_by_type() {
    let mut kb = kb("");
    for value in [
        "opt(1)",
        "same(anthill.prelude.Option.some(\"x\"))",
        "txt(1)",
        "same(\"x\")",
    ] {
        for (id, expected) in [(1, (1, 1)), (2, (0, 0))] {
            for (_, goal) in spellings(id, &format!("{NS}.{value}")) {
                let query = format!("{NS}.Item.{goal}");
                assert_eq!(counts(&mut kb, &query), expected, "{query}");
            }
        }
    }
}

/// A CONSTRUCTION INSIDE ANOTHER, one a relation's goal is given, and an operation's argument are
/// typed as the goal's own.
#[test]
fn a_nested_construction_takes_the_payload() {
    let mut kb = kb(r#"
  rule held(?i) :- holder(id: 1, src: ?i)
  rule inside(1) :- holder(id: 1, src: item(id: 1, note: txt(1)))
  rule insideOpt(1) :- holder(id: 1, src: item(opt(1), id: 1))
  rule given(1) :- held(item(id: 1, note: txt(1)))
  rule givenOpt(1) :- held(item(id: 1, note: opt(1)))
  rule insideOther(1) :- holder(id: 1, src: item(id: 2, note: txt(1)))
  rule givenOther(1) :- held(item(id: 2, note: txt(1)))
  operation taken(o: Option[T = String]) -> Int64 = match o
    case some(s) -> 1
    case none -> 2
  rule argument(1) :- taken(txt(1)) = 1
  rule argumentOpt(1) :- taken(opt(1)) = 1
  rule argumentOther(1) :- taken(txt(1)) = 2
"#);
    for (rule, expected) in [
        ("inside", (1, 1)),
        ("insideOpt", (1, 1)),
        ("given", (1, 1)),
        ("givenOpt", (1, 1)),
        ("insideOther", (0, 0)),
        ("givenOther", (0, 0)),
        ("argument", (1, 1)),
        ("argumentOpt", (1, 1)),
        ("argumentOther", (0, 0)),
    ] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            expected,
            "{rule}"
        );
    }
}

/// A FIELD AT THE SORT'S OWN PARAMETER, `v: Option[T = E]`: the payload's type is open, and the
/// value is no option all the same.
#[test]
fn a_field_at_a_type_parameter_takes_the_payload() {
    let mut kb = kb(r#"
  rule boxed(?b) :- ?b <=> box(v: some(2)), box(v: some(2))
  rule payload(1) :- box(v: inc(1))
  rule other(1) :- box(v: inc(2))
  rule given(1) :- boxed(box(v: inc(1)))
"#);
    for (rule, expected) in [("payload", (1, 1)), ("other", (0, 0)), ("given", (1, 1))] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            expected,
            "{rule}"
        );
    }
}

/// UNDER A NESTED `Option` one `some` is put around an option and none around a bare payload
/// (§4.4), which is refused, computed or written, in the named spelling as in the others. Before,
/// the named and the positional spelling put one around `"x"`, and the goal found nothing.
#[test]
fn a_nested_option_takes_one_some() {
    let mut kb = kb("  rule one(1) :- nest(id: 1, note: opt(1))\n  rule whole(1) :- nest(id: 1, note: some(opt(1)))\n");
    for rule in ["one", "whole"] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (1, 1),
            "{rule}"
        );
    }
    for goal in [
        "nest(id: 1, note: \"x\")",
        "nest(1, \"x\")",
        "nest(\"x\", id: 1)",
        "nest(id: 1, note: txt(1))",
        "nest(txt(1), id: 1)",
    ] {
        let errors = crate::common::load_errors_of(&source(&format!("  rule bare(1) :- {goal}\n")));
        assert!(
            errors
                .iter()
                .any(|e| e.contains("expected Option[T = Option[T = String]], got String")),
            "{goal}: {errors:?}"
        );
    }
}

/// A VALUE THAT IS NEITHER is refused, naming the field's type and the value's. (A misfit at any
/// field is said twice, by the field and by the call, as `num(v: txt(1))` is.)
#[test]
fn a_value_of_another_type_is_refused() {
    for (_, goal) in spellings(1, "inc(1)") {
        let errors = crate::common::load_errors_of(&source(&format!("  rule bad(1) :- {goal}\n")));
        assert_eq!(errors.len(), 2, "{goal}: {errors:?}");
        for error in &errors {
            assert!(
                error.contains("Option[T = String]") && error.contains("Int64"),
                "{goal}: {errors:?}"
            );
        }
    }
}

/// The right side of the equation `op(…) = …` the loader stores for the operation `op`, printed.
/// Each operation stores one.
fn equation_of(kb: &KnowledgeBase, op: &str) -> String {
    let sides = equations_of(kb, op);
    assert_eq!(sides.len(), 1, "one equation of the operation: {sides:?}");
    sides[0].clone()
}

/// The right side of each equation of the operation `op` that the KB holds, printed.
fn equations_of(kb: &KnowledgeBase, op: &str) -> Vec<String> {
    let op = kb
        .try_resolve_symbol(&format!("{NS}.{op}"))
        .expect("the operation");
    let eq = kb
        .try_resolve_symbol("anthill.prelude.PartialEq.eq")
        .expect("the equation functor");
    kb.rules_by_functor(eq)
        .into_iter()
        .filter_map(|rid| {
            let Term::Fn { pos_args, .. } = kb.get_term(kb.rule_head(rid)) else {
                return None;
            };
            let [subject, body] = pos_args.as_slice() else {
                return None;
            };
            matches!(kb.get_term(*subject), Term::Fn { functor, .. } if *functor == op)
                .then(|| anthill_core::persistence::print::TermPrinter::new(kb).print_term(*body))
        })
        .collect()
}

/// AN OPERATION'S EQUATION holds what its body gives. The wrap ran on the body's term while a
/// parameter was still a reference to its place, so `mkNamed` stored `some(value: ?)` for a
/// parameter that is an option, with no message.
#[test]
fn an_operations_equation_holds_what_its_body_gives() {
    let kb = kb(r#"
  operation mkNamed(n: Option[T = String]) -> Item = item(id: 1, note: n)
  operation mkPositional(n: Option[T = String]) -> Item = item(1, n)
  operation mkMixed(n: Option[T = String]) -> Item = item(n, id: 1)
  operation mkPayload(n: String) -> Item = item(id: 1, note: n)
  operation mkPayloadMixed(n: String) -> Item = item(n, id: 1)
  operation mkCall(n: Int64) -> Item = item(id: 1, note: txt(n))
  operation mkOptCall(n: Int64) -> Item = item(id: 1, note: opt(n))
  operation mkLet(n: Int64) -> Item = let t = txt(n)
    item(id: 1, note: t)
  operation mkLetOpt(n: Int64) -> Item = let o = opt(n)
    item(id: 1, note: o)
  sort Kind
    entity kind(id: Int64)
    operation noteOf(k: Kind) -> Option[T = String] = some("x")
    operation textOf(k: Kind) -> String = "x"
  end
  operation mkMethod(k: Kind) -> Item = item(id: 1, note: k.noteOf())
  operation mkMethodMixed(k: Kind) -> Item = item(k.noteOf(), id: 1)
  operation mkMethodPayload(k: Kind) -> Item = item(id: 1, note: k.textOf())
  operation mkInside(n: Int64) -> holder = holder(id: 1, src: item(id: 1, note: same(txt(n))))
  operation mkWritten(n: Int64) -> Item = item(id: n, note: "x")
"#);
    let var = |text: &str| text.replace("?#0", "?");
    for op in ["mkNamed", "mkPositional", "mkMixed"] {
        assert_eq!(var(&equation_of(&kb, op)), "item(id: 1, note: ?)", "{op}");
    }
    for op in ["mkMethod", "mkMethodMixed"] {
        assert_eq!(equation_of(&kb, op), "item(id: 1, note: k.noteOf)", "{op}");
    }
    assert_eq!(
        equation_of(&kb, "mkMethodPayload"),
        "item(id: 1, note: some(value: k.textOf))"
    );
    for op in ["mkPayload", "mkPayloadMixed"] {
        assert_eq!(
            var(&equation_of(&kb, op)),
            "item(id: 1, note: some(value: ?))",
            "{op}"
        );
    }
    assert_eq!(
        var(&equation_of(&kb, "mkCall")),
        "item(id: 1, note: some(value: txt(?)))"
    );
    assert_eq!(
        var(&equation_of(&kb, "mkOptCall")),
        "item(id: 1, note: opt(?))"
    );
    assert!(
        equation_of(&kb, "mkLet").contains("note: some(value: t)"),
        "{}",
        equation_of(&kb, "mkLet")
    );
    assert!(
        equation_of(&kb, "mkLetOpt").contains("note: o)"),
        "{}",
        equation_of(&kb, "mkLetOpt")
    );
    assert_eq!(
        var(&equation_of(&kb, "mkInside")),
        "holder(id: 1, src: item(id: 1, note: some(value: same(txt(?)))))"
    );
    assert_eq!(
        var(&equation_of(&kb, "mkWritten")),
        "item(id: ?, note: some(value: \"x\"))"
    );
}

/// A CLAUSE'S HEAD IS STORED AS WRITTEN (proposal 068 §1.3): a call there is a pattern over the
/// operation, met by the same call, and nothing is put around it. Before, `opt(1)` was stored as
/// `some(opt(1))`, with no message.
#[test]
fn a_call_in_a_head_is_stored_as_written() {
    let mut kb = kb(r#"
  rule shown(item(id: 1, note: opt(?n))) :- named(id: ?n, name: ?s)
  rule shownPayload(item(id: 1, note: some(txt(?n)))) :- named(id: ?n, name: ?s)
  rule shownGeneric(item(id: 1, note: same(?o))) :- item(id: 1, note: ?o)
  fact kept(item(id: 7, note: opt(1)))
"#);
    let mut shown = |rule: &str| -> Vec<String> {
        crate::common::query_unary(&mut kb, &format!("{NS}.{rule}"))
            .into_iter()
            .map(|(v, _)| anthill_core::persistence::print::TermPrinter::new(&kb).print_value(&v))
            .collect()
    };
    assert_eq!(shown("shown"), ["item(id: 1, note: opt(1))"]);
    assert_eq!(
        shown("shownPayload"),
        ["item(id: 1, note: some(value: txt(1)))"]
    );
    assert_eq!(shown("kept"), ["item(id: 7, note: opt(1))"]);
    assert_eq!(shown("shownGeneric").len(), 1);
}

/// …SO A CALL THAT GIVES THE PAYLOAD IS REFUSED THERE, naming the `some(…)` to write. CONTROL: the
/// head written so loads (`shownPayload`, above).
#[test]
fn a_call_in_a_head_that_gives_the_payload_is_refused() {
    for clause in [
        "fact item(id: 5, note: txt(1))",
        "fact item(5, txt(1))",
        "fact item(txt(1), id: 5)",
        "fact item(id: 5, note: same(\"x\"))",
        "fact holder(id: 2, src: item(id: 5, note: txt(1)))",
        "rule q(item(id: 5, note: txt(?n))) :- named(id: ?n, name: ?s)",
        // A name that is a call.
        "operation txt0() -> String = \"x\"\n  fact item(id: 5, note: txt0())",
        "operation txt0() -> String = \"x\"\n  fact item(id: 5, note: txt0)",
        "operation txt0() -> String = \"x\"\n  fact holder(id: 5, src: item(id: 5, note: txt0()))",
        "operation txtd(n: Int64 = 4) -> String = \"x\"\n  fact item(id: 5, note: txtd())",
        // A generic call, whose type the call it holds gives.
        "fact item(id: 5, note: same(txt(1)))",
        "rule item(id: 5, note: same(same(?n))) :- named(id: 1, name: ?n)",
        "operation the[A](o: Option[T = A]) -> A\n  rule the(some(?x)) <=> ?x @[simp]\n  \
         fact item(id: 5, note: the(txt(1)))",
        // A value that equations define.
        "import anthill.prelude.Bool.{ite}\n  fact item(id: 5, note: ite(true, \"x\", \"y\"))",
        "import anthill.prelude.Bool.{ite}\n  \
         rule item(id: 5, note: ite(true, ?n, \"y\")) :- named(id: 1, name: ?n)",
        "import anthill.prelude.Bool.{ite}\n  fact item(id: 5, note: same(ite(true, \"x\", \"y\")))",
        // A call whose type the rule's body gives.
        "rule item(id: 5, note: same(?n)) :- named(id: 1, name: ?n)",
    ] {
        let errors = crate::common::load_errors_of(&source(&format!("  {clause}\n")));
        assert_eq!(errors.len(), 1, "{clause}: {errors:?}");
        assert!(
            errors[0].contains("expected Option[T = String], written `some(")
                && errors[0].contains("got String"),
            "{clause}: {errors:?}"
        );
    }
}

/// A CALL AN OPERATION IS GIVEN IN A HEAD LOADS, as the literal there does: neither has a `some`
/// put around it in what is stored, and the operation gives its value with one. Refused with the
/// field's check asked of every slot.
#[test]
fn a_call_an_operation_is_given_in_an_equation_runs() {
    let mut kb = kb(r#"
  operation taken(o: Option[T = String]) -> Int64 = match o
    case some(s) -> 1
    case none -> 2
  operation viaCall(n: Int64) -> Int64
  rule viaCall(?n) <=> taken(txt(?n)) @[simp]
  operation viaLiteral(n: Int64) -> Int64
  rule viaLiteral(?n) <=> taken("x") @[simp]
  rule call(1) :- viaCall(1) = 1
  rule literal(1) :- viaLiteral(1) = 1
  rule other(1) :- viaCall(1) = 2
"#);
    for (rule, expected) in [("call", (1, 1)), ("literal", (1, 1)), ("other", (0, 0))] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            expected,
            "{rule}"
        );
    }
}

/// AN EQUATION'S SIDES ARE A HEAD'S, tagged or not: a proof uses the equation as it is stored. So a
/// call that gives the payload is refused in either side, and one that gives an option, or a
/// `some(…)` written, is stored and fires. The named spelling gave `opt(?n)` a `some` too many, and
/// the equation was refused where it was spliced.
#[test]
fn an_equations_sides_are_stored_as_written() {
    for value in ["opt(?n)", "some(txt(?n))"] {
        for (_, replacement) in spellings(1, value) {
            let mut kb = kb(&format!(
                "  operation mk(n: Int64) -> Item\n  rule mk(?n) <=> {replacement} @[simp]\n  \
                 rule made(1) :- ?x <=> mk(1), ?x = item(id: 1, note: some(\"x\"))\n  \
                 rule other(1) :- ?x <=> mk(1), ?x = item(id: 1, note: some(\"y\"))\n"
            ));
            assert_eq!(
                counts(&mut kb, &format!("{NS}.made(1)")),
                (1, 1),
                "{replacement}"
            );
            assert_eq!(
                counts(&mut kb, &format!("{NS}.other(1)")),
                (0, 0),
                "{replacement}"
            );
        }
    }
    for equation in [
        "rule mk(?n) <=> item(id: ?n, note: txt(?n)) @[simp]",
        "rule mk(?n) <=> item(id: ?n, note: txt(?n))",
        "rule mk(?n) = item(id: ?n, note: txt(?n)) :- named(id: ?n, name: ?s)",
        "rule idOf(item(id: ?i, note: txt(?n))) <=> ?i @[simp]",
    ] {
        let errors = crate::common::load_errors_of(&source(&format!(
            "  operation mk(n: Int64) -> Item = item(id: n, note: \"x\")\n  \
             operation idOf(i: Item) -> Int64 = 1\n  {equation}\n"
        )));
        assert_eq!(errors.len(), 1, "{equation}: {errors:?}");
        assert!(
            errors[0].contains("written `some(txt(…))`"),
            "{equation}: {errors:?}"
        );
    }
}

/// AN OPTION AT AN `Option[T = Term]` FIELD IS THE FIELD'S VALUE, whatever it holds, since a `Term`
/// takes any value: `some("s")` went into an operation's result as `some(some("s"))`, the option
/// read as the payload.
#[test]
fn an_option_at_an_option_of_term_is_the_value() {
    let mut kb = kb(r#"
  import anthill.reflect.{Term, quoted}
  entity qt(id: Int64, q: Option[T = Term])
  operation held(n: Int64) -> qt = qt(id: n, q: some("s"))
  operation payload(n: Int64) -> qt = qt(id: n, q: "s")
  operation quote(n: Int64) -> qt = qt(id: n, q: some(quoted(inc(1))))
  fact qt(id: 1, q: "s")
  fact qt(id: 2, q: quoted(inc(1)))
  rule isHeld(1) :- held(1) = qt(id: 1, q: some("s"))
  rule isPayload(1) :- payload(1) = qt(id: 1, q: some("s"))
  rule quoteGiven(?q) :- ?q <=> quote(2)
  rule goal(1) :- qt(id: 1, q: some("s"))
  rule goalPayload(1) :- qt(id: 1, q: "s")
  rule goalQuote(1) :- qt(id: 2, q: some(quoted(inc(1))))
  rule goalOther(1) :- qt(id: 1, q: some("t"))
"#);
    for rule in ["isHeld", "isPayload", "goal", "goalPayload", "goalQuote"] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (1, 1),
            "{rule}"
        );
    }
    assert_eq!(counts(&mut kb, &format!("{NS}.goalOther(1)")), (0, 0));
    let given = crate::common::shown_rows(&mut kb, &format!("{NS}.quoteGiven"));
    assert_eq!(given.len(), 1, "{given:?}");
    assert!(given[0].0.contains("q: some(value: quoted("), "{given:?}");
}

/// What a proof says of `goal`, over `law`, whose one law gives an item noted `note`: an UNTAGGED
/// guarded equation, which a proof takes as a premise (kernel-language §5.3).
fn proof_of(note: &str, goal: &str) -> GammaVerdict {
    let mut kb = kb(&format!(
        r#"
  import anthill.prelude.PartialEq.{{eq}}
  import anthill.prelude.PartialOrd.{{gt}}
  operation law(n: Int64) -> Item = item(id: n, note: "x")
  rule lawIt: law(?n) = item(id: 7, note: {note}) :- gt(1, 0)
  operation caller(n: Int64) -> Int64 =
    proof h by derivation conclude eq(law(n), {goal}) end
    0
"#
    ));
    let caller = kb
        .try_resolve_symbol(&format!("{NS}.caller"))
        .expect("the operation");
    let body = kb.op_body_node(caller).expect("its body");
    let Some(Expr::Proof {
        target, conclude, ..
    }) = body.as_expr()
    else {
        panic!("its body is no proof: {:?}", body.as_expr());
    };
    let (target, conclude) = (*target, conclude.clone());
    let goal = in_body_proof_goal(&mut kb, target, conclude.as_ref());
    prove_from_gamma_verdict(&mut kb, &FlowEnv::empty(), &goal)
}

/// A PROOF MEETS A LAW'S SIDE AS IT IS STORED, with a goal typed as an operation body is: over a
/// law that writes `some(txt(?n))` the goal `txt(n)` is proved, in each spelling, and over one that
/// writes `opt(?n)` the goal `opt(n)` is. So the law that writes a bare `txt(?n)` is refused, above:
/// no goal would meet it. CONTROLS: the other call, and another id.
#[test]
fn a_proof_takes_an_untagged_law_as_it_is_stored() {
    for (law, proved, not) in [
        (
            "some(txt(?n))",
            ["some(txt(n))", "txt(n)"].as_slice(),
            "opt(n)",
        ),
        ("opt(?n)", ["opt(n)"].as_slice(), "txt(n)"),
    ] {
        for note in proved {
            for (_, goal) in spellings(7, note) {
                assert_eq!(proof_of(law, &goal), GammaVerdict::Proved, "{law}: {goal}");
            }
        }
        for goal in [&spellings(7, not)[0].1, &spellings(8, proved[0])[0].1] {
            assert_ne!(proof_of(law, goal), GammaVerdict::Proved, "{law}: {goal}");
        }
    }
}

/// THE NAME OF AN OPERATION THAT TAKES PARAMETERS IS THE FUNCTION, written data, wherever the
/// operation is declared; and one that takes none is the function where the payload is a function.
#[test]
fn a_function_named_in_an_option_field_is_its_payload() {
    let mut kb = kb(r#"
  entity reg(id: Int64, f: Option[T = (n: Int64) -> Int64])
  fact reg(id: 5, f: declaredBelow)
  fact reg(id: 6, f: some(declaredBelow))
  rule stored(1) :- reg(id: 5, f: some(?f))
  rule goal(1) :- reg(id: 6, f: declaredBelow)
  rule goalOther(1) :- reg(id: 6, f: inc)
  operation declaredBelow(n: Int64) -> Int64 = n + 2
  entity thunk(id: Int64, f: Option[T = () -> String])
  fact thunk(id: 5, f: letter)
  operation letter() -> String = "x"
"#);
    assert_eq!(
        counts(
            &mut kb,
            &format!("{NS}.thunk(id: 5, f: anthill.prelude.Option.some(?f))")
        ),
        (1, 1)
    );
    for (rule, expected) in [("stored", (1, 1)), ("goal", (1, 1)), ("goalOther", (0, 0))] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            expected,
            "{rule}"
        );
    }
}

/// A RELATION'S COLUMN IS NO FIELD: nothing is wrapped there, so a payload is refused, computed as
/// written. CONTROL: the option, computed or written, answers.
#[test]
fn a_payload_at_a_relations_option_column_is_refused() {
    const NOTED: &str = "  rule noted(?o) :- item(id: 1, note: ?o)\n  \
                         rule stated(?o: Option[T = String]) :- item(id: 1, note: ?o)\n";
    let mut kb = kb(&format!(
        "{NOTED}  rule option(1) :- noted(opt(1))\n  rule written(1) :- noted(some(txt(1)))\n  \
         rule statedOption(1) :- stated(opt(1))\n"
    ));
    for rule in ["option", "written", "statedOption"] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (1, 1),
            "{rule}"
        );
    }
    for goal in [
        "noted(\"x\")",
        "noted(txt(1))",
        "stated(\"x\")",
        "stated(txt(1))",
    ] {
        let errors =
            crate::common::load_errors_of(&source(&format!("{NOTED}  rule bad(1) :- {goal}\n")));
        assert!(
            errors
                .iter()
                .any(|e| e.contains("Option[T = String]") && e.contains("String")),
            "{goal}: {errors:?}"
        );
    }
}

/// A LATER LOAD TYPES THE RULES OF AN EARLIER ONE AGAIN, and they answer as before: a goal that
/// holds the `some(…)` of its first typing was given a second.
#[test]
fn a_later_load_leaves_a_goal_as_it_was_typed() {
    let mut kb = kb(r#"
  rule goal(1) :- item(id: 1, note: txt(1))
  rule mixed(1) :- item(same("x"), id: 1)
  rule branches(1) :- item(id: 1, note: (if true then "x" else "y"))
  rule inside(1) :- holder(id: 1, src: item(id: 1, note: txt(1)))
  rule nested(1) :- nest(id: 1, note: opt(1))
"#);
    for round in 0..3 {
        for rule in ["goal", "mixed", "branches", "inside", "nested"] {
            assert_eq!(
                counts(&mut kb, &format!("{NS}.{rule}(1)")),
                (1, 1),
                "{rule}, load {round}"
            );
        }
        crate::common::load_in_a_later_call(
            &mut kb,
            &format!(
                "namespace test.wi0h77h.later{round}\n  entity zz(a: anthill.prelude.Int64)\nend\n"
            ),
            LoadOptions::default(),
        )
        .unwrap_or_else(|e| panic!("{:?}", crate::common::rendered_load_errors(e)));
    }
}

/// A `@[simp]` EQUATION THAT REWRITES THE VALUE does not lose the `some`: the equation of the
/// operation holds the value as its body writes it, in the `some` the typer gave what it became.
#[test]
fn an_equation_keeps_the_some_of_a_value_that_is_rewritten() {
    let kb = kb(r#"
  operation via(n: Int64) -> String
  rule via(?n) <=> txt(?n) @[simp]
  operation second(n: Int64, a: String) -> String
  rule second(?n, ?a) <=> ?a @[simp]
  operation letter() -> String
  rule letter() <=> "x" @[simp]
  operation mkVia(n: Int64) -> Item = item(id: 1, note: via(n))
  operation mkSecond(n: Int64) -> Item = item(id: 1, note: second(n, "a"))
  operation mkLetter(n: Int64) -> Item = item(id: n, note: letter())
"#);
    for (op, note) in [
        ("mkVia", "some(value: via("),
        ("mkSecond", "some(value: second("),
        ("mkLetter", "some(value: letter"),
    ] {
        let equation = equation_of(&kb, op);
        assert!(
            equation.contains(&format!("note: {note}")),
            "{op}: {equation}"
        );
    }
}

/// A CONTRACT'S GOAL IS STORED AS WRITTEN too, for each of its readers, so a payload there is
/// refused, naming the `some(…)`: left bare, the goal met no fact with no message, a guard that
/// holds was dropped and a `requires` that holds refused at the call. CONTROLS: the same contract
/// with the `some` written, or with an option, is read right: the guard's effect is owed by the
/// caller, and the `requires` is proved.
#[test]
fn a_payload_in_a_contract_is_refused() {
    let guarded = |note: &str| {
        crate::common::load_errors_of(&source(&format!(
            "  import anthill.prelude.{{Effect}}\n  sort Boom\n  end\n  fact Effect[T = Boom]\n  \
             operation g(n: Int64) -> Int64 effects {{ Boom :- item(id: 1, note: {note}) }} = n\n  \
             operation caller(n: Int64) -> Int64 = g(n)\n"
        )))
    };
    let required = |note: &str| {
        crate::common::load_errors_of(&source(&format!(
            "  operation g(n: Int64, s: String, o: Option[T = String]) -> Int64\n    \
             requires item(id: 1, note: {note}) = n\n  \
             operation caller(n: Int64) -> Int64 = g(n, \"x\", some(\"x\"))\n"
        )))
    };
    for note in ["some(txt(1))", "\"x\"", "opt(1)"] {
        let errors = guarded(note);
        assert!(
            errors.iter().any(|e| e.contains("Boom")),
            "{note}: {errors:?}"
        );
        assert!(
            !errors.iter().any(|e| e.contains("stored as written")),
            "{note}: {errors:?}"
        );
    }
    for note in ["some(txt(1))", "\"x\"", "opt(1)", "some(s)", "o"] {
        assert_eq!(required(note), Vec::<String>::new(), "{note}");
    }
    for (note, errors) in [
        ("txt(1)", guarded("txt(1)")),
        ("txt(1)", required("txt(1)")),
        ("same(\"x\")", required("same(\"x\")")),
        ("s", required("s")),
    ] {
        let refusals: Vec<_> = errors
            .iter()
            .filter(|e| e.contains("a goal of a contract is stored as written"))
            .collect();
        assert_eq!(refusals.len(), 1, "{note}: {errors:?}");
        assert!(refusals[0].contains("got String"), "{note}: {errors:?}");
    }
}

/// A BARE `Option` SAYS NOTHING OF WHAT IT HOLDS: a value that is no option is its payload, whatever
/// its type, and any option is its own, as in an operation body. Where the clause is stored as
/// written the payload is refused, in a contract and a sort's goal too, which the loader died on.
#[test]
fn a_bare_option_takes_any_value_that_is_no_option_as_its_payload() {
    const RAW: &str = "  entity raw(id: Int64, v: Option)\n  \
                       fact raw(id: 1, v: some(\"x\"))\n  fact raw(id: 2, v: some(5))\n  \
                       operation takes(o: Option) -> Int64 = match o\n    \
                       case some(_) -> 4\n    case none() -> 5\n";
    let goals = [
        ("payload", "raw(id: 1, v: txt(1))"),
        ("mixed", "raw(txt(1), id: 1)"),
        ("generic", "raw(id: 1, v: same(txt(1)))"),
        ("projected", "raw(id: 1, v: named(id: 1, name: \"x\").name)"),
        ("arithmetic", "raw(id: 2, v: ?a + ?b), ?a <=> 2, ?b <=> 3"),
        ("own", "raw(id: 1, v: opt(1))"),
        ("written", "raw(id: 1, v: some(txt(1)))"),
        ("parameter", "4 <=> takes(txt(1))"),
        ("body", "raw(id: 1, v: some(\"x\")) <=> mk(1)"),
    ];
    let rules: String = goals
        .iter()
        .map(|(name, goal)| format!("  rule {name}(1) :- {goal}\n"))
        .collect();
    let mut kb = kb(&format!(
        "{RAW}  operation mk(n: Int64) -> raw = raw(id: 1, v: txt(n))\n{rules}  \
         rule untyped(?a, ?b) :- raw(id: 2, v: ?a - ?b)\n  \
         rule given(?a, ?b) :- 4 <=> takes(?a - ?b)\n  \
         rule within(?a, ?b) :- raw(id: takes(same(?a - ?b)), v: ?)\n  \
         fact raw(id: 4, v: none())\n"
    ));
    // Arithmetic nothing types gives no option, so it is the payload here too.
    for (goal, expected) in [
        ("untyped(7, 2)", 1),
        ("untyped(7, 1)", 0),
        ("given(7, 2)", 1),
        ("within(7, 2)", 1),
    ] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{goal}")).0,
            expected,
            "{goal}"
        );
    }
    for (name, goal) in goals {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{name}(1)")),
            (1, 1),
            "{goal}"
        );
    }
    let errors_of =
        |clause: &str| crate::common::load_errors_of(&source(&format!("{RAW}  {clause}\n")));
    let errors = errors_of("rule raw(id: ?i, v: ?a + ?b) :- named(id: ?i, name: ?)");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains("written `some(add(…))`"), "{errors:?}");
    for clause in [
        "fact raw(id: 7, v: {})",
        "operation g(n: Int64) -> Int64 requires raw(id: 1, v: {}) = n",
        "sort Q[A]\n    requires raw(id: 1, v: {})\n    entity q(a: A)\n  end",
    ] {
        for own in ["opt(1)", "some(txt(1))", "\"x\""] {
            let clause = clause.replace("{}", own);
            assert_eq!(errors_of(&clause), Vec::<String>::new(), "{clause}");
        }
        let errors = errors_of(&clause.replace("{}", "txt(1)"));
        assert_eq!(errors.len(), 1, "{clause}: {errors:?}");
        assert!(
            errors[0].contains("stored as written"),
            "{clause}: {errors:?}"
        );
    }
}

/// A GOAL A SORT DECLARES IS STORED AS WRITTEN too: a payload there is refused naming the `some(…)`,
/// where the goal was refused as one that does not hold. CONTROLS: with the `some` written, with a
/// literal or with an option the goal holds; one that does not is refused as such.
#[test]
fn a_payload_in_a_sorts_goal_is_refused() {
    let sort = |goal: &str| {
        crate::common::load_errors_of(&source(&format!(
            "  sort Q[A]\n    requires {goal}\n    entity q(a: A)\n  end\n"
        )))
    };
    for goal in [
        "item(id: 1, note: some(txt(1)))",
        "item(id: 1, note: \"x\")",
        "item(id: 1, note: opt(1))",
    ] {
        assert_eq!(sort(goal), Vec::<String>::new(), "{goal}");
    }
    for goal in [
        "item(id: 1, note: txt(1))",
        "item(1, txt(1))",
        "item(id: 1, note: same(\"x\"))",
    ] {
        let errors = sort(goal);
        assert_eq!(errors.len(), 1, "{goal}: {errors:?}");
        assert!(
            errors[0].contains("a sort's goal is stored as written"),
            "{goal}: {errors:?}"
        );
    }
    let errors = sort("item(id: 2, note: some(txt(1)))");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains("does not hold"), "{errors:?}");
}

/// A FIELD DECLARED THE SORT'S PARAMETER HOLDS WHAT THE PARAMETER IS: `a: opt(1)` makes the `b: A` of
/// `pr(a: A, b: A)` an `Option`, no `some` goes in there, and a string is refused. Taken for a
/// payload, the goal loaded and found nothing. CONTROL: an option is the field's value.
#[test]
fn a_field_declared_a_parameter_takes_no_payload() {
    const PR: &str = "  sort Pr[A]\n    entity pr(a: A, b: A)\n  end\n  \
                      import test.wi0h77h.Pr.{pr}\n  \
                      entity hp(p: Pr[A = Option[T = String]])\n  \
                      fact hp(p: pr(a: some(\"x\"), b: some(\"x\")))\n";
    let rule = |b: &str| format!("{PR}  rule r(1) :- hp(p: pr(a: opt(1), b: {b}))\n");
    assert_eq!(
        counts(&mut kb(&rule("opt(1)")), &format!("{NS}.r(1)")),
        (1, 1)
    );
    for b in ["txt(1)", "same(txt(1))", "named(id: 1, name: \"x\").name"] {
        let errors = crate::common::load_errors_of(&source(&rule(b)));
        assert_eq!(errors.len(), 1, "{b}: {errors:?}");
        assert!(
            errors[0].contains("expected String, got Option[T = String]"),
            "{b}: {errors:?}"
        );
    }
}

/// WRITTEN `some(…)` OVER A VALUE NOTHING TYPES, at a field that is not known to hold options, a value
/// is the field's own, in each place that holds one. CONTROL: at an option of options it may be the
/// payload, and is refused.
#[test]
fn a_written_some_over_a_value_of_unknown_type_is_the_fields() {
    const BX: &str = "  sort Bx[E]\n    entity bx(id: Int64, v: Option[T = E])\n  end\n  \
                      import test.wi0h77h.Bx.{bx}\n  \
                      sort K\n    const cs: Int64 = 3\n  end\n  \
                      rule ite(true, ?a, ?b) <=> ?a @[simp]\n  \
                      rule ite(false, ?a, ?b) <=> ?b @[simp]\n";
    let errors_of =
        |clause: &str| crate::common::load_errors_of(&source(&format!("{BX}  {clause}\n")));
    for clause in [
        "rule r(1) :- ?c <=> true, bx(id: 1, v: some(ite(?c, 3, 2)))",
        "rule r(1) :- ?c <=> true, Bx[E = Int64].bx(id: 1, v: some(ite(?c, 3, 2)))",
        "rule bx(id: 5, v: some(ite(?c, 1, 2))) :- ?c <=> true",
        "operation f(b: anthill.prelude.Bool) -> Int64\n    \
         requires bx(id: 1, v: some(ite(b, 1, 2))) = 1",
        "operation mk(n: Int64) -> Bx[E = Int64]\n  \
         rule mk(?n) <=> bx(id: ?n, v: some(K.cs)) @[simp]",
    ] {
        assert_eq!(errors_of(clause), Vec::<String>::new(), "{clause}");
    }
    let errors =
        errors_of("rule r(1) :- ?c <=> true, nest(id: 1, note: some(ite(?c, \"x\", \"y\")))");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains("is not known here"), "{errors:?}");
}

/// A GENERIC CALL'S TYPE IS READ OFF WHAT IT HOLDS, wherever that is typed: a call inside it, a
/// projection whose receiver a later goal types, a variable a later goal types. Met before, the
/// outer call was the slot's `Option`, and the `String` inside it was refused. CONTROL: over a call
/// that gives an option it is the slot's value.
#[test]
fn a_generic_call_waits_for_what_it_holds() {
    let mut kb = kb(r#"
  operation pick[A](b: anthill.prelude.Bool, x: A, y: A) -> A = if b then x else y
  rule called(1) :- item(id: 1, note: same(txt(1)))
  rule mixed(1) :- item(same(txt(1)), id: 1)
  rule twice(1) :- item(id: 1, note: same(same("x")))
  rule two(1) :- item(id: 1, note: pick(true, txt(1), txt(2)))
  rule projected(1) :- item(id: 1, note: same(?m.name)), ?m <=> named(id: 1, name: "x")
  rule later(1) :- item(id: 1, note: same(?n)), named(id: 1, name: ?n)
  rule result(1) :- item(id: 1, note: same(?n)), txt(1, ?n)
  rule beside(1) :- item(id: 1, note: same(?n)), same(txt(1), ?n)
  rule option(1) :- item(id: 1, note: same(opt(1)))
  rule other(1) :- item(id: 2, note: same(txt(1)))
"#);
    for rule in [
        "called",
        "mixed",
        "twice",
        "two",
        "projected",
        "later",
        "result",
        "beside",
        "option",
    ] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (1, 1),
            "{rule}"
        );
    }
    assert_eq!(counts(&mut kb, &format!("{NS}.other(1)")), (0, 0));
    for value in ["txt(1)", "opt(1)"] {
        let query = format!("{NS}.Item.item(id: 1, note: {NS}.same({NS}.{value}))");
        assert_eq!(counts(&mut kb, &query), (1, 1), "{query}");
    }
}

/// ONE NOTHING TYPES IS THE SLOT'S VALUE, as a variable there is: `c`'s column is an `Option`.
#[test]
fn a_generic_call_nothing_types_is_the_slots_value() {
    const C: &str = "  rule c(?a) :- item(id: 1, note: same(?a))\n";
    let mut kb = kb(&format!("{C}  rule option(1) :- c(some(\"x\"))\n"));
    assert_eq!(counts(&mut kb, &format!("{NS}.option(1)")), (1, 1));
    let errors =
        crate::common::load_errors_of(&source(&format!("{C}  rule payload(1) :- c(\"x\")\n")));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("expected Option[T = String], got String"),
        "{errors:?}"
    );
}

/// AN OPTION OF A SUBTYPE is the payload of an option of options, by conformance as an operation
/// body's argument is: a fact that gives one without its `some` is refused. CONTROLS: with the
/// `some` it is found, and an `Option[T = Option[T = Colour.red]]` is the slot's value.
#[test]
fn an_option_of_a_subtype_is_the_payload_of_an_option_of_options() {
    const COLOURS: &str = "  sort Colour\n    entity red(v: Int64)\n    entity blue(v: Int64)\n  end\n  \
                           entity cc(id: Int64, c: Option[T = Option[T = Colour]])\n  \
                           operation optRed(n: Int64) -> Option[T = Colour.red] = some(Colour.red(v: n))\n  \
                           operation optOptRed(n: Int64) -> Option[T = Option[T = Colour.red]] = some(optRed(n))\n";
    let mut kb = kb(&format!(
        "{COLOURS}  fact cc(id: 1, c: some(optRed(1)))\n  fact cc(id: 2, c: optOptRed(1))\n"
    ));
    let wrapped = format!("{NS}.cc(id: 1, c: anthill.prelude.Option.some(?c))");
    assert_eq!(counts(&mut kb, &wrapped), (1, 1));
    assert_eq!(counts(&mut kb, &format!("{NS}.cc(id: 2, c: ?c)")), (1, 1));
    let errors = crate::common::load_errors_of(&source(&format!(
        "{COLOURS}  fact cc(id: 1, c: optRed(1))\n"
    )));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("written `some(optRed(…))`"),
        "{errors:?}"
    );
}

/// A VALUE THAT EQUATIONS REWRITE goes into a fact pattern as it is written, in its `some(…)`
/// where what it becomes is the payload: the pattern is data, which holds the application. The
/// typed argument stands at a place of its own, the equation's or the argument's inside.
#[test]
fn a_goals_value_that_equations_rewrite_is_wrapped_as_written() {
    let mut kb = kb(r#"
  import anthill.prelude.Bool.{ite}
  fact item(id: 7, note: some(ite(true, "x", "y")))
  fact item(id: 8, note: ite(true, some("x"), none()))
  rule payload(1) :- item(id: 7, note: ite(true, "x", "y"))
  rule option(1) :- item(id: 8, note: ite(true, some("x"), none()))
  rule other(1) :- item(id: 7, note: ite(true, "x", "z"))
  fact holder(id: 7, src: item(id: 7, note: some(ite(true, "x", "y"))))
  rule nested(1) :- holder(id: 7, src: item(id: 7, note: ite(true, "x", "y")))
  rule nestedOther(1) :- holder(id: 7, src: item(id: 7, note: ite(true, "x", "z")))
"#);
    for (rule, expected) in [
        ("payload", (1, 1)),
        ("option", (1, 1)),
        ("other", (0, 0)),
        ("nested", (1, 1)),
        ("nestedOther", (0, 0)),
    ] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            expected,
            "{rule}"
        );
    }
}

/// A VALUE BESIDE AN ARGUMENT THE TYPER HAS NO READING OF (`ite(?c, 1, 2)`, which no equation
/// rewrites) is settled by its own type: the goal as a whole has no typing. In a construction an
/// operation is given beside one, too.
#[test]
fn a_value_beside_an_argument_of_unknown_type_is_settled_by_its_own() {
    let mut kb = kb(r#"
  import anthill.prelude.{Bool}
  import anthill.prelude.Bool.{ite}
  entity trip(id: Int64, note: Option[T = String], k: Int64)
  fact trip(id: 1, note: some("x"), k: ite(true, 1, 2))
  operation other(n: Int64) -> String = "y"
  operation has(i: Item, n: Int64) -> Option[T = String] = match i
    case item(_, note) -> note
  rule payload(1) :- trip(id: 1, note: txt(1), k: ite(?c, 1, 2))
  rule option(1) :- trip(id: 1, note: opt(1), k: ite(?c, 1, 2))
  rule otherPayload(1) :- trip(id: 1, note: other(1), k: ite(?c, 1, 2))
  rule given(?r) :- ?r <=> has(item(id: 1, note: txt(1)), ite(?c, 1, 2))
"#);
    for (rule, expected) in [("payload", 1), ("option", 1), ("otherPayload", 0)] {
        let (all, _) = counts(&mut kb, &format!("{NS}.{rule}(1)"));
        assert_eq!(all, expected, "{rule}");
    }
    let given = kb
        .try_resolve_symbol(&format!("{NS}.given"))
        .expect("given");
    let rid = kb.rules_by_functor(given)[0];
    let body: String = kb
        .rule_body_nodes(rid)
        .iter()
        .map(|n| format!("{n:?}"))
        .collect();
    let some = kb.resolve_symbol("anthill.prelude.Option.some");
    assert!(
        body.contains(&format!("{some:?}")),
        "the construction holds `some(txt(1))`: {body}"
    );
}

/// A REFLECT CONSTRUCTOR WRITTEN OUT IS DATA, as any constructor is, and the loader puts it in its
/// `some(…)`; so is a NAME at an `Option[T = Symbol]`, an operation's with no parameters too, whose
/// bare name is its call at any other payload.
#[test]
fn a_reflect_constructor_and_a_name_are_written_data() {
    let mut kb = kb(r#"
  import anthill.reflect.{Symbol, LiteralRepr}
  import anthill.reflect.LiteralRepr.{IntLiteral}
  entity lr(id: Int64, c: Option[T = LiteralRepr])
  entity ln(id: Int64, t: Option[T = Symbol])
  operation letter() -> String = "x"
  fact lr(id: 1, c: IntLiteral(value: 3))
  fact ln(id: 1, t: letter)
  fact ln(id: 2, t: txt)
  rule goal(1) :- lr(id: 1, c: IntLiteral(value: 3))
  rule rel(lr(id: 1, c: some(IntLiteral(value: 3)))) :- true
  rule nested(1) :- rel(lr(id: 1, c: IntLiteral(value: 3)))
  rule nestedOther(1) :- rel(lr(id: 1, c: IntLiteral(value: 4)))
  rule nullary(1) :- ln(id: 1, t: some(?t))
  rule unary(1) :- ln(id: 2, t: some(?t))
"#);
    for (rule, expected) in [
        ("goal", (1, 1)),
        ("nested", (1, 1)),
        ("nestedOther", (0, 0)),
        ("nullary", (1, 1)),
        ("unary", (1, 1)),
    ] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            expected,
            "{rule}"
        );
    }
}

/// A NAME THAT NAMES NO VALUE IS WRITTEN DATA: a symbolic constant, which declares nothing (§5.3),
/// a rule's label, a relation's name. In each spelling, in a fact and in a head. CONTROL: the name
/// of a function that equations define, which may stand for what they rewrite it to, is refused.
#[test]
fn a_name_that_names_no_value_is_written_data() {
    let mut kb = kb(r#"
  import anthill.reflect.{Symbol}
  entity num(v: Int64)
  entity ln(id: Int64, t: Option[T = Symbol])
  rule lab: rel(?x) :- num(v: ?x)
  fact item(id: 5, note: symbolic)
  fact item(6, symbolic)
  fact item(symbolic, id: 7)
  rule item(id: 8, note: symbolic) :- named(id: 1, name: ?n)
  fact ln(id: 5, t: lab)
  fact ln(id: 6, t: rel)
  rule note(?i) :- item(id: ?i, note: some(?x))
  rule name(?i) :- ln(id: ?i, t: some(?x))
"#);
    for goal in [
        "note(5)", "note(6)", "note(7)", "note(8)", "name(5)", "name(6)",
    ] {
        assert_eq!(counts(&mut kb, &format!("{NS}.{goal}")), (1, 1), "{goal}");
    }
    let errors = crate::common::load_errors_of(&source(
        "  import anthill.prelude.Bool.{ite}\n  fact item(id: 5, note: ite)\n",
    ));
    assert_eq!(errors.len(), 1, "CONTROL: {errors:?}");
    assert!(
        errors[0].contains("a value whose type is not known here"),
        "{errors:?}"
    );
}

/// A CONST ON AN EQUATION'S SIDE, which keeps its name there: one with a literal value is that
/// value, written data (`wi_byj0x_simp_rhs_dotted_member_test` has the dotted `K.seven`); one that
/// is computed is decided by its type, which a dotted name does not give there.
#[test]
fn a_const_on_an_equations_side_is_its_value_or_its_type() {
    const K: &str = "  sort K\n    const lit: String = \"x\"\n    \
                     const str: String = txt(1)\n    \
                     const may: Option[T = String] = opt(1)\n  end\n  \
                     import test.wi0h77h.K.{str, may}\n  operation mk(n: Int64) -> Item\n";
    let errors_of = |note: &str| {
        crate::common::load_errors_of(&source(&format!(
            "{K}  rule mk(?n) <=> item(id: ?n, note: {note}) @[simp]\n"
        )))
    };
    for loads in ["K.lit", "may", "some(str)", "some(K.str)"] {
        assert_eq!(errors_of(loads), Vec::<String>::new(), "{loads}");
    }
    for (refused, says) in [
        ("str", "written `some(str)`"),
        ("K.str", "a dotted name whose type is not known here"),
        ("K.may", "import it and write `may`"),
    ] {
        let errors = errors_of(refused);
        assert_eq!(errors.len(), 1, "{refused}: {errors:?}");
        assert!(errors[0].contains(says), "{refused}: {errors:?}");
    }
}

/// A CALL THAT CAN GIVE NO `Option` IS THE PAYLOAD, though nothing in the clause types it: `?a - ?b`
/// gives a type that provides `Additive`, which nothing does at an `Option`; `top` one that
/// provides `Ord`; and `same(?a - ?b)` gives what its argument does. In a goal and a query it goes in
/// as `some(…)`; in a head, stored as written, it is refused. CONTROL: with `some(…)` written the
/// head loads, and answers.
#[test]
fn arithmetic_over_untyped_variables_is_the_payload() {
    const NUM: &str = "  import anthill.prelude.Ord\n  \
                       entity num(id: Int64, v: Option[T = Int64])\n  fact num(id: 1, v: 3)\n  \
                       operation top[A](a: A, b: A) -> A requires Ord[A] = a\n";
    let mut kb = kb(&format!(
        "{NUM}  rule minus(?a, ?b) :- num(id: 1, v: ?a - ?b)\n  \
         rule nested(?a, ?b) :- num(id: 1, v: same(?a - ?b))\n  \
         rule upper(?a, ?b) :- num(id: 1, v: top(?a, ?b))\n"
    ));
    for (goal, expected) in [
        ("minus(5, 2)", 1),
        ("minus(5, 1)", 0),
        ("nested(5, 2)", 1),
        ("nested(5, 1)", 0),
        ("upper(3, 1)", 1),
        ("upper(4, 1)", 0),
        ("num(id: 1, v: ?a - ?b)", 1),
    ] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{goal}")).0,
            expected,
            "{goal}"
        );
    }
    let head = |value: &str| {
        crate::common::load_errors_of(&source(&format!(
            "{NUM}  rule num(id: ?i, v: {value}) :- named(id: ?i, name: ?)\n"
        )))
    };
    for (value, says) in [
        ("?a + ?b", "written `some(add(…))`"),
        ("same(?a + ?b)", "written `some(same(…))`"),
        ("top(?a, ?b)", "written `some(top(…))`"),
    ] {
        let errors = head(value);
        assert_eq!(errors.len(), 1, "{value}: {errors:?}");
        assert!(errors[0].contains(says), "{value}: {errors:?}");
    }
    assert_eq!(head("some(?a + ?b)"), Vec::<String>::new(), "CONTROL");
}

/// WHAT THE SLOT HOLDS IS READ OFF THE ARGUMENT BESIDE IT: beside `k: opt(1)` the `v` of `pair(k: E,
/// v: Option[T = E])` holds options, and `opt(1)` there is its payload. So too where the entity
/// declares the `Option` first (`back`), whose value waits for the argument after it: the arguments
/// are read in declared order, whichever is written first.
#[test]
fn an_argument_beside_the_slot_says_what_it_holds() {
    const PAIR: &str = "  sort Pair[E]\n    entity pair(k: E, v: Option[T = E])\n  end\n  \
                        import test.wi0h77h.Pair.{pair}\n  \
                        sort Back[E]\n    entity back(v: Option[T = E], k: E)\n  end\n  \
                        import test.wi0h77h.Back.{back}\n";
    let mut kb = kb(&format!(
        "{PAIR}  fact pair(k: some(\"x\"), v: some(some(\"x\")))\n  \
         fact back(v: some(some(\"x\")), k: some(\"x\"))\n  \
         rule after(1) :- pair(k: opt(1), v: opt(1))\n  \
         rule before(1) :- back(v: opt(1), k: opt(1))\n  \
         rule typedBefore(1) :- item(id: 1, note: ?k), back(v: opt(1), k: ?k)\n  \
         operation mkBack(n: Int64) -> Back[E = Option[T = String]] = back(v: opt(n), k: opt(n))\n  \
         rule body(1) :- back(v: some(some(\"x\")), k: some(\"x\")) <=> mkBack(1)\n  \
         rule given(1) :- pair(k: opt(1), v: some(opt(1)))\n"
    ));
    for rule in ["after", "before", "typedBefore", "body", "given"] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (1, 1),
            "{rule}"
        );
    }
    let errors = crate::common::load_errors_of(&source(&format!(
        "{PAIR}  fact pair(k: some(\"x\"), v: opt(1))\n  fact back(v: opt(1), k: some(\"x\"))\n"
    )));
    assert_eq!(errors.len(), 2, "{errors:?}");
    for error in &errors {
        assert!(error.contains("written `some(opt(…))`"), "{errors:?}");
    }
}

/// THE TYPE OF A CONSTRUCTOR OF `Option` IS AN OPTION'S: `sm(1)`, an `Option.some[T = String]`, is
/// the payload of an option of options. CONTROL: at an `Option[T = String]` it is the value.
#[test]
fn a_call_that_gives_a_constructors_type_is_an_option() {
    const SM: &str = "  operation sm(n: Int64) -> Option.some[T = String] = some(\"x\")\n";
    let errors_of =
        |fact: &str| crate::common::load_errors_of(&source(&format!("{SM}  fact {fact}\n")));
    let errors = errors_of("nest(id: 5, note: sm(1))");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains("written `some(sm(…))`"), "{errors:?}");
    for loads in ["nest(id: 5, note: some(sm(1)))", "item(id: 5, note: sm(1))"] {
        assert_eq!(errors_of(loads), Vec::<String>::new(), "CONTROL: {loads}");
    }
}

/// WHAT A COMPOUND EXPRESSION IN AN EQUATION HOLDS IS TYPED WHERE IT IS PUT IN, and gets its
/// `some(…)` there: a name the form binds is typed by the form alone. In a goal it is typed whole.
#[test]
fn a_compound_expression_is_typed_where_it_runs() {
    let mut kb = kb(r#"
  operation byMatch(i: Item) -> Item
  rule byMatch(?i) <=> (match ?i case item(_, n) -> item(id: 2, note: n)) @[simp]
  operation byLet(i: Item) -> Item
  rule byLet(?i) <=> (let o = "z" item(id: 2, note: o)) @[simp]
  operation byIf(n: Int64) -> Item
  rule byIf(?n) <=> (if true then item(id: ?n, note: txt(?n)) else item(id: 0, note: none())) @[simp]
  operation byLambda(n: Int64) -> (String) -> Item
  rule byLambda(?n) <=> (lambda (x) -> item(id: ?n, note: x)) @[simp]
  operation app(f: (String) -> Item, s: String) -> Item = f(s)
  operation goMatch(n: Int64) -> Item = byMatch(item(id: 1, note: "q"))
  operation goLet(n: Int64) -> Item = byLet(item(id: 1, note: "q"))
  operation goIf(n: Int64) -> Item = byIf(n)
  operation goLambda(n: Int64) -> Item = app(byLambda(n), "q")
  rule runMatch(?s) :- item(id: 2, note: some(?s)) <=> goMatch(1)
  rule runLet(?s) :- item(id: 2, note: some(?s)) <=> goLet(1)
  rule runIf(?s) :- item(id: 1, note: some(?s)) <=> goIf(1)
  rule runLambda(?s) :- item(id: 1, note: some(?s)) <=> goLambda(1)
  rule goal(1) :- holder(id: 1, src: ?h), holder(id: 1, src: (match ?h case item(i, n) -> item(id: i, note: n)))
  rule goalPayload(1) :- holder(id: 1, src: (let s = "x" item(id: 1, note: s)))
"#);
    for goal in [
        "runMatch(\"q\")",
        "runLet(\"z\")",
        "runIf(\"x\")",
        "runLambda(\"q\")",
        "goal(1)",
        "goalPayload(1)",
    ] {
        assert_eq!(counts(&mut kb, &format!("{NS}.{goal}")), (1, 1), "{goal}");
    }
}

/// AN OPTION WRITTEN OUT AT AN OPTION OF OPTIONS is read by what it holds: `some(txt(1))` is the
/// payload there, as `some("x")` is, and `some(opt(1))` the slot's own. A goal and a query get the
/// other `some`, also where only the argument beside the slot says that it holds options; a head
/// and a contract are refused. Before, each found nothing, with no message.
#[test]
fn a_written_some_is_read_by_what_it_holds() {
    const PAIR: &str = "  sort Pair[E]\n    entity pair(k: E, v: Option[T = E])\n  end\n  \
                        import test.wi0h77h.Pair.{pair}\n";
    let mut kb = kb(&format!(
        "{PAIR}  fact pair(k: some(\"x\"), v: some(some(\"x\")))\n  \
         rule computed(1) :- nest(id: 1, note: some(txt(1)))\n  \
         rule positional(1) :- nest(1, some(txt(1)))\n  \
         rule generic(1) :- nest(id: 1, note: some(same(txt(1))))\n  \
         rule literal(1) :- nest(id: 1, note: some(\"x\"))\n  \
         rule own(1) :- nest(id: 1, note: some(opt(1)))\n  \
         rule whole(1) :- nest(id: 1, note: some(some(txt(1))))\n  \
         rule open(1) :- nest(id: 1, note: some(same(?)))\n  \
         rule variable(1) :- nest(id: 1, note: some(?))\n  \
         rule beside(1) :- pair(k: opt(1), v: some(txt(1)))\n  \
         rule besideOwn(1) :- pair(k: opt(1), v: some(opt(1)))\n  \
         rule another(1) :- nest(id: 2, note: some(txt(1)))\n"
    ));
    for rule in [
        "computed",
        "positional",
        "generic",
        "literal",
        "own",
        "whole",
        "variable",
        "beside",
        "besideOwn",
    ] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (1, 1),
            "{rule}"
        );
    }
    assert_eq!(counts(&mut kb, &format!("{NS}.another(1)")), (0, 0));
    let query = format!("{NS}.nest(id: 1, note: anthill.prelude.Option.some({NS}.txt(1)))");
    assert_eq!(counts(&mut kb, &query), (1, 1), "{query}");

    let errors_of =
        |clause: &str| crate::common::load_errors_of(&source(&format!("{PAIR}  {clause}\n")));
    for clause in [
        "fact nest(id: 5, note: some(txt(1)))",
        "fact pair(k: some(\"x\"), v: some(txt(1)))",
        "rule nest(id: 5, note: some(same(?n))) :- named(id: 1, name: ?n)",
        "fact pair(k: some(\"x\"), v: some(\"x\"))",
        "operation g(n: Int64) -> Int64 requires nest(id: 1, note: some(txt(1))) = n",
        "operation g(n: Int64) -> Int64 requires pair(k: opt(1), v: some(txt(1))) = n",
        "operation g(n: Int64) -> Int64 requires pair(k: opt(1), v: opt(1)) = n",
        "operation g(n: Int64) -> Int64 requires pair(k: opt(1), v: some(\"x\")) = n",
    ] {
        let errors = errors_of(clause);
        assert_eq!(errors.len(), 1, "{clause}: {errors:?}");
        assert!(
            errors[0].contains("written `some(") && errors[0].contains("got Option[T = String]"),
            "{clause}: {errors:?}"
        );
    }
    for loads in [
        "fact nest(id: 5, note: some(some(txt(1))))",
        "fact nest(id: 5, note: some(opt(1)))",
        "fact nest(id: 5, note: some(\"x\"))",
        "fact nest(id: 5, note: some(none()))",
        "operation g(n: Int64) -> Int64 requires nest(id: 1, note: some(opt(1))) = n",
        "operation g(n: Int64) -> Int64 requires pair(k: opt(1), v: some(opt(1))) = n",
        "operation g(n: Int64) -> Int64 requires pair(k: \"x\", v: opt(1)) = n",
    ] {
        assert_eq!(errors_of(loads), Vec::<String>::new(), "CONTROL: {loads}");
    }
}

/// …AND THE EQUATION OF AN OPERATION whose body writes one holds what the operation gives. Before,
/// it held `some(txt(?))` where the operation gives `some(some("x"))`.
#[test]
fn an_operations_equation_holds_a_written_some_as_its_body_gives_it() {
    let kb = kb(r#"
  sort Pair[E]
    entity pair(k: E, v: Option[T = E])
  end
  import test.wi0h77h.Pair.{pair}
  operation computed(n: Int64) -> nest = nest(id: 1, note: some(txt(n)))
  operation parameter(s: String) -> nest = nest(id: 1, note: some(s))
  operation literal(n: Int64) -> nest = nest(id: n, note: some("x"))
  operation own(n: Int64) -> nest = nest(id: 1, note: some(opt(n)))
  operation whole(n: Int64) -> nest = nest(id: 1, note: some(some(txt(n))))
  operation beside(n: Int64) -> Pair[E = Option[T = String]] = pair(k: opt(n), v: some(txt(n)))
  operation besideLiteral(n: Int64) -> Pair[E = Option[T = String]] = pair(k: opt(n), v: some("x"))
  operation besideOwn(n: Int64) -> Pair[E = Option[T = String]] = pair(k: opt(n), v: some(opt(n)))
"#);
    for (op, expected) in [
        (
            "computed",
            "nest(id: 1, note: some(value: some(value: txt(?))))",
        ),
        (
            "parameter",
            "nest(id: 1, note: some(value: some(value: ?)))",
        ),
        (
            "literal",
            "nest(id: ?, note: some(value: some(value: \"x\")))",
        ),
        ("own", "nest(id: 1, note: some(value: opt(?)))"),
        (
            "whole",
            "nest(id: 1, note: some(value: some(value: txt(?))))",
        ),
        (
            "beside",
            "pair(k: opt(?), v: some(value: some(value: txt(?))))",
        ),
        (
            "besideLiteral",
            "pair(k: opt(?), v: some(value: some(value: \"x\")))",
        ),
        ("besideOwn", "pair(k: opt(?), v: some(value: opt(?)))"),
    ] {
        assert_eq!(equation_of(&kb, op).replace("?#0", "?"), expected, "{op}");
    }
}

/// A LOAD THAT STOPS BEFORE THE TYPER HOLDS SUCH AN EQUATION BACK, and the typer's run stores it:
/// what the field holds is a type's to say. CONTROL: an equation with no such value is there.
/// NOT THE RECIPE, BY NAME: the KB between the load and its typer is the subject.
#[test]
fn an_untyped_load_holds_the_equation_for_the_typer() {
    let (mut kb, loaded) = crate::common::load_stdlib_kb_untyped(&source(
        "  operation mk(n: Int64) -> Item = item(id: 1, note: txt(n))\n  \
         operation written(n: Int64) -> Item = item(id: n, note: \"x\")\n",
    ));
    assert_eq!(equations_of(&kb, "mk"), Vec::<String>::new());
    assert_eq!(equations_of(&kb, "written").len(), 1, "CONTROL");
    let errors = anthill_core::kb::typing::type_check_sorts(&mut kb, loaded.loaded());
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(
        equation_of(&kb, "mk").replace("?#0", "?"),
        "item(id: 1, note: some(value: txt(?)))"
    );
}

/// A VALUE OF THE VERY TYPE THE FIELD HOLDS IS ITS PAYLOAD, whatever that type is: beside `k: ?k`
/// the `v: Option[T = E]` of `pair` holds what `same(?k)` gives, and no `E` is an `Option[T = E]`.
#[test]
fn a_value_of_the_type_the_field_holds_is_the_payload() {
    const PAIR: &str = "  sort Pair[E]\n    entity pair(k: E, v: Option[T = E])\n  end\n  \
                        import test.wi0h77h.Pair.{pair}\n  fact pair(k: 3, v: some(3))\n";
    let head = |v: &str| source(&format!("{PAIR}  rule twin(pair(k: ?k, v: {v})) :- true\n"));
    let errors = crate::common::load_errors_of(&head("same(?k)"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains("written `some(same(…))`"), "{errors:?}");
    let mut kb = crate::common::load_kb_with(&head("some(same(?k))"));
    let twin = format!("{NS}.twin({NS}.Pair.pair(k: 3, v: ?v))");
    assert_eq!(counts(&mut kb, &twin).0, 1, "CONTROL");
}

/// A CALL IN A HEAD THAT MAY GIVE EITHER IS REFUSED, asking which. `idE(?x)` gives an `E` that the
/// clause ties to no other: stored bare as the field's value, no goal that names the payload met
/// it, with no message. CONTROLS: with its `some(…)`, and for a call that gives an option.
#[test]
fn a_call_in_a_head_of_unknown_type_is_refused() {
    let of = |inside: &str, outside: &str| {
        source(&format!(
            "  sort Cell2[E]\n    entity bx(id: Int64, v: Option[T = E])\n    \
             operation idE(x: E) -> E = x\n    \
             operation optE(x: E) -> Option[T = E] = some(x)\n{inside}  end\n  \
             import test.wi0h77h.Cell2.{{bx, idE, optE}}\n  fact bx(id: 6, v: some(3))\n{outside}"
        ))
    };
    let head = |v: &str| format!("  rule bx(id: 5, v: {v}) :- bx(id: 6, v: some(?x))\n");
    let either = [of(&head("idE(?x)"), ""), of("", &head("idE(?x)"))];
    let any = source("  rule shown(item(id: 1, note: same(?n))) :- true\n");
    for program in either.into_iter().chain([any]) {
        let errors = crate::common::load_errors_of(&program);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            errors[0].contains("a value whose type is not known here"),
            "{errors:?}"
        );
    }
    for v in ["some(idE(?x))", "optE(?x)"] {
        for program in [of(&head(v), ""), of("", &head(v))] {
            let mut kb = crate::common::load_kb_with(&program);
            let met = format!("{NS}.Cell2.bx(id: 5, v: ?v)");
            assert_eq!(counts(&mut kb, &met), (1, 1), "{v}");
        }
    }
}

/// A QUOTE HOLDS CODE AS WRITTEN, a construction in it with its bare value: in a head, on an
/// equation's side and in a contract nothing is asked of it, and a goal that quotes the same code
/// meets it. CONTROL: the same construction out of the quote is refused in each.
#[test]
fn a_quote_holds_its_code_as_written() {
    const QT: &str = "  import anthill.reflect.{Term, quoted}\n  \
                      entity qt(id: Int64, q: Term)\n  entity held(id: Int64, i: Item)\n";
    let mut kb = kb(&format!(
        "{QT}  fact qt(id: 2, q: quoted(item(id: 1, note: txt(1))))\n  \
         rule met(1) :- qt(id: 2, q: quoted(item(id: 1, note: txt(1))))\n  \
         rule other(1) :- qt(id: 2, q: quoted(item(id: 1, note: txt(2))))\n"
    ));
    assert_eq!(counts(&mut kb, &format!("{NS}.met(1)")), (1, 1));
    assert_eq!(counts(&mut kb, &format!("{NS}.other(1)")), (0, 0));
    let query = format!(
        "{NS}.qt(id: 2, q: anthill.reflect.quoted({NS}.Item.item(id: 1, note: {NS}.txt(1))))"
    );
    assert_eq!(counts(&mut kb, &query), (1, 1), "{query}");
    let errors_of =
        |clause: &str| crate::common::load_errors_of(&source(&format!("{QT}  {clause}\n")));
    for (quoted, bare) in [
        (
            "rule g(?n) <=> qt(id: ?n, q: quoted(item(id: 1, note: txt(1)))) @[simp]",
            "rule g(?n) <=> held(id: ?n, i: item(id: 1, note: txt(1))) @[simp]",
        ),
        (
            "operation r(n: Int64) -> Int64 requires qt(id: 2, q: quoted(item(id: 1, note: txt(1)))) = n",
            "operation r(n: Int64) -> Int64 requires held(id: 2, i: item(id: 1, note: txt(1))) = n",
        ),
    ] {
        assert_eq!(errors_of(quoted), Vec::<String>::new(), "{quoted}");
        let errors = errors_of(bare);
        assert_eq!(errors.len(), 1, "CONTROL: {bare}: {errors:?}");
        assert!(errors[0].contains("stored as written"), "{errors:?}");
    }
}

/// A LITERAL IS NO OPTION, so no payload of an option of options, and is refused there in a fact
/// and a head as in a goal. CONTROL: `some("x")`, whose own payload takes its `some(…)`.
#[test]
fn a_literal_at_an_option_of_options_is_refused() {
    for clause in [
        "fact nest(id: 5, note: \"x\")",
        "fact nest(id: 5, note: 3)",
        "rule nest(id: 5, note: \"x\") :- named(id: 1, name: ?n)",
        "rule r(1) :- nest(id: 1, note: \"x\")",
    ] {
        let errors = crate::common::load_errors_of(&source(&format!("  {clause}\n")));
        assert_eq!(errors.len(), 1, "{clause}: {errors:?}");
        assert!(
            errors[0].contains("expected Option[T = Option[T = String]], got "),
            "{clause}: {errors:?}"
        );
    }
    let mut kb = kb("  fact nest(id: 5, note: some(\"x\"))\n  \
                     rule r(1) :- nest(id: 5, note: some(some(\"x\")))\n");
    assert_eq!(counts(&mut kb, &format!("{NS}.r(1)")), (1, 1));
}

/// A VALUE WHOSE TYPE NOTHING GIVES may be the payload, and is refused rather than stored bare with
/// no message: in a head, in a contract, and in a goal.
#[test]
fn a_value_of_unknown_type_is_refused() {
    for clause in [
        "rule r(1) :- item(id: 1, note: ite(?c, \"x\", \"y\"))",
        "rule r(1) :- holder(id: 1, src: item(id: 1, note: ite(?c, \"x\", \"y\")))",
        "rule r(?h) :- item(id: 1, note: ?h.note)",
        "rule item(id: 5, note: ite(?c, ?n, \"y\")) :- named(id: 1, name: ?n), ?c <=> true",
        "operation h(b: Bool) -> Bool requires item(id: 1, note: ite(b, \"x\", \"y\")) = b",
        "operation h(n: Int64) -> Int64 requires named(id: 1, name: ?k), item(id: 1, note: same(?k)) = n",
    ] {
        let errors = crate::common::load_errors_of(&source(&format!(
            "  import anthill.prelude.{{Bool}}\n  import anthill.prelude.Bool.{{ite}}\n  {clause}\n"
        )));
        assert_eq!(errors.len(), 1, "{clause}: {errors:?}");
        assert!(
            errors[0].contains("a value whose type is not known here"),
            "{clause}: {errors:?}"
        );
    }
}

/// A CONTRACT'S VALUE IS TYPED FOR ITS TYPE ALONE: what its call requires is no error of the
/// contract, which guarantees it.
#[test]
fn a_contracts_value_is_no_call_to_check() {
    const POS: &str = "  import anthill.prelude.PartialOrd.{gt}\n  \
                       operation pos(n: Int64) -> Option[T = String] requires gt(n, 0) = some(\"x\")\n";
    let contract = |value: &str| {
        crate::common::load_errors_of(&source(&format!(
            "{POS}  operation h(n: Int64) -> Int64 requires gt(n, 0), item(id: 1, note: {value}) = n\n"
        )))
    };
    assert_eq!(contract("pos(n)"), Vec::<String>::new());
    let errors = contract("txt(n)");
    assert_eq!(errors.len(), 1, "CONTROL: {errors:?}");
}

/// AN OPERATION'S GOAL THAT CLAUSES ANSWER IS A RELATION'S: nothing types it as a call, so nothing
/// is wrapped in it, and a payload is refused. CONTROLS: the option answers, and so does the
/// payload where a body answers the goal.
#[test]
fn a_payload_given_to_an_operation_that_clauses_define_is_refused() {
    const PR: &str = "  import anthill.prelude.{Bool}\n  \
                      operation pr(o: Option[T = String]) -> Bool\n  \
                      rule pr(?o) :- item(id: 1, note: ?o)\n  \
                      operation pb(o: Option[T = String]) -> Bool = match o\n    \
                      case some(s) -> true\n    case none -> false\n";
    let mut kb = kb(&format!(
        "{PR}  rule option(1) :- pr(opt(1))\n  rule body(1) :- pb(txt(1))\n"
    ));
    for rule in ["option", "body"] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (1, 1),
            "{rule}"
        );
    }
    let errors =
        crate::common::load_errors_of(&source(&format!("{PR}  rule payload(1) :- pr(txt(1))\n")));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("expected String, got Option[T = String]"),
        "{errors:?}"
    );
}

/// THE DEEPEST OPTION SAYS WHAT THE FIELDS HOLD, in whichever field it stands: beside `some(opt(1))`,
/// both fields of `two` hold options of options, and `opt(1)` is a payload. Read in the order the
/// entity declares them, `two(v: opt(1), w: some(opt(1)))` was refused at `w`, and `two(v:
/// some(opt(1)), w: opt(1))` was not. CONTROL: with no option of options beside it, `opt(1)` is the
/// field's own value.
#[test]
fn the_deepest_option_says_what_the_fields_hold() {
    const TWO: &str = "  sort Two[E]\n    entity two(v: Option[T = E], w: Option[T = E])\n  end\n  \
                       import test.wi0h77h.Two.{two}\n  \
                       operation optopt(n: Int64) -> Option[T = Option[T = String]] = some(some(\"x\"))\n  \
                       fact two(v: some(some(\"x\")), w: some(some(\"x\")))\n  \
                       fact two(v: some(\"y\"), w: some(\"y\"))\n  \
                       operation opty(n: Int64) -> Option[T = String] = some(\"y\")\n";
    let written = "two(v: some(some(\"x\")), w: some(some(\"x\")))";
    for args in [
        "v: opt(1), w: some(opt(1))",
        "v: some(opt(1)), w: opt(1)",
        "w: some(opt(1)), v: opt(1)",
        "opt(1), some(opt(1))",
        "v: opt(1), w: optopt(1)",
        "v: optopt(1), w: opt(1)",
    ] {
        let mut kb = kb(&format!(
            "{TWO}  rule found(1) :- two({args})\n  \
             operation mk(n: Int64) -> Two[E = Option[T = String]] = two({args})\n  \
             rule made(1) :- mk(1) <=> {written}\n  \
             rule branch(1) :- (two({args}) | item(id: 9, note: none()))\n"
        ));
        assert_eq!(
            counts(&mut kb, &format!("{NS}.branch(1)")),
            (1, 1),
            "{args}"
        );
        assert_eq!(counts(&mut kb, &format!("{NS}.found(1)")), (1, 1), "{args}");
        assert_eq!(counts(&mut kb, &format!("{NS}.made(1)")), (1, 1), "{args}");
    }
    let mut own = kb(&format!(
        "{TWO}  rule found(1) :- two(v: opty(1), w: opty(1))\n"
    ));
    assert_eq!(
        counts(&mut own, &format!("{NS}.found(1)")),
        (1, 1),
        "CONTROL"
    );

    // Stored as written, the payload is refused, in a head and in a contract.
    for (args, held) in [
        ("v: opt(1), w: some(opt(1))", "v"),
        ("v: some(opt(1)), w: opt(1)", "w"),
        ("v: opt(1), w: optopt(1)", "v"),
        ("v: opt(1), w: some(none())", "v"),
    ] {
        let head = crate::common::load_errors_of(&source(&format!("{TWO}  fact two({args})\n")));
        assert_eq!(head.len(), 1, "{args}: {head:?}");
        assert!(
            head[0].contains("written `some(opt(…))`"),
            "{args}: {head:?}"
        );
        let contract = crate::common::load_errors_of(&source(&format!(
            "{TWO}  operation h(n: Int64) -> Int64 requires two({args}) = 1\n"
        )));
        assert_eq!(contract.len(), 1, "{args}: {contract:?}");
        assert!(
            contract[0].contains(&format!("in two.{held} ")),
            "{args}: {contract:?}"
        );
        assert!(
            contract[0].contains("written `some(…)`"),
            "{args}: {contract:?}"
        );
    }
    for args in ["v: some(opt(1)), w: some(opt(1))", "v: opt(1), w: opt(1)"] {
        let _ = kb(&format!(
            "{TWO}  fact two({args})\n  operation h(n: Int64) -> Int64 requires two({args}) = 1\n"
        ));
    }
}

/// A CONTRACT READS NO METHOD CALL, and the refusal of one in an `Option` field says so. `k.noteOf()`
/// is a call of the name `k.noteOf` there, which no declaration carries, so no goal that holds it
/// was ever proved, `some(…)` around it or none; asked for its type, it was refused as a value of a
/// type not known, with the advice to write that `some(…)`. CONTROL: the operation applied to its
/// receiver, whose `requires` holds at a call.
#[test]
fn a_method_call_in_a_contracts_option_field_is_named_as_one() {
    let contract = |note: &str| {
        source(&format!(
            "  sort Kind\n    entity kind(n: Int64)\n    \
             operation noteOf(k: Kind) -> Option[T = String] = some(\"x\")\n    \
             operation noteAt(k: Kind, i: Int64) -> String = \"x\"\n  end\n  \
             import test.wi0h77h.Kind.{{kind}}\n  \
             operation h(k: Kind) -> Int64 requires item(id: 1, note: {note}) = 7\n  \
             operation called(n: Int64) -> Int64 = CALL\n  rule run(1) :- 7 <=> called(1)\n"
        ))
    };
    for (note, name) in [("k.noteOf()", "k.noteOf"), ("k.noteAt(2)", "k.noteAt")] {
        let errors = crate::common::load_errors_of(&contract(note).replace("CALL", "7"));
        assert_eq!(errors.len(), 1, "{note}: {errors:?}");
        assert!(
            errors[0].contains(&format!("a call of `{name}`, which is declared nowhere")),
            "{note}: {errors:?}"
        );
        assert!(
            errors[0].contains("a goal of a contract reads no method call"),
            "{errors:?}"
        );
    }
    for note in ["Kind.noteOf(k)", "some(Kind.noteAt(k, 2))"] {
        let mut kb = crate::common::load_kb_with(&contract(note).replace("CALL", "h(kind(1))"));
        assert_eq!(
            counts(&mut kb, &format!("{NS}.run(1)")),
            (1, 1),
            "CONTROL {note}"
        );
    }
}

/// Over `bk(id: Int64, v: Option[T = E])`, what holds one at a `Bk[E = Option[T = String]]`.
const HOLDS: &str = r#"
  import anthill.prelude.List
  sort Bk[E]
    entity bk(id: Int64, v: Option[T = E])
  end
  import test.wi0h77h.Bk.{bk}
  sort Wr[F]
    entity wr(b: Bk[E = F])
  end
  import test.wi0h77h.Wr.{wr}
  entity hb(id: Int64, b: Bk[E = Option[T = String]])
  entity hl(id: Int64, b: List[T = Bk[E = Option[T = String]]])
  entity ho(id: Int64, b: Option[T = Bk[E = Option[T = String]]])
  entity ht(id: Int64, b: (l: Bk[E = Option[T = String]], n: Int64))
  entity hw(id: Int64, b: Wr[F = Option[T = String]])
  operation optopt(n: Int64) -> Option[T = Option[T = String]] = some(some("x"))
  operation takes(b: Bk[E = Option[T = String]]) -> Option[T = Option[T = String]] = b.v
  fact bk(id: 1, v: some(some("x")))
"#;

/// Each way a `bk(…)` stands at a type that says what it holds, `BK` in its place.
const HELD: &[&str] = &[
    "hb(id: 1, b: BK)",
    "hl(id: 1, b: [BK])",
    "ho(id: 1, b: some(BK))",
    "ho(id: 1, b: BK)",
    "ht(id: 1, b: (l: BK, n: 1))",
    "hw(id: 1, b: wr(b: BK))",
];

/// THE TYPE A CONSTRUCTION FILLS SAYS WHAT ITS FIELD HOLDS, where none of its own fields does:
/// `opt(1)` in `bk(id: 1, v: opt(1))`, at a `Bk[E = Option[T = String]]`, is the payload — in an
/// operation's body and in a goal, at any depth of what holds it, and written with a bracket. Read
/// by its fields alone it was a `Bk[E = String]`: the body was refused (on every build before), the
/// goal was once the loader left the call to the typer, and the contract loaded and was met by
/// nothing. So in a goal under `|` or `not`, and in an argument of a call in a body. Where it is stored as written, a head or a contract, it is refused naming its
/// `some(…)`. CONTROL: `some(opt(1))` and `optopt(1)`, the field's own, load everywhere.
#[test]
fn the_type_a_construction_fills_says_what_its_field_holds() {
    let mut rules = String::from(HOLDS);
    let mut names = Vec::new();
    for (i, held) in HELD.iter().enumerate() {
        let of = |v: &str| held.replace("BK", &format!("bk(id: 1, v: {v})"));
        let entity = &held[..2];
        rules += &format!("  fact {}\n", of("some(some(\"x\"))"));
        for (kind, v) in [
            ("payload", "opt(1)"),
            ("written", "some(opt(1))"),
            ("own", "optopt(1)"),
        ] {
            rules += &format!("  rule {kind}Goal{i}(1) :- {}\n", of(v));
            rules += &format!(
                "  operation {kind}Mk{i}(n: Int64) -> {entity} = {}\n",
                of(v)
            );
            let made = of("some(some(\"x\"))");
            rules += &format!("  rule {kind}Made{i}(1) :- {kind}Mk{i}(1) <=> {made}\n");
            names.push((format!("{kind}Goal{i}"), held));
            names.push((format!("{kind}Made{i}"), held));
            // Under `|` and `not`, whose goals the clause's typing says nothing of.
            let branches = format!("({} | item(id: 9, note: none()))", of(v));
            rules += &format!("  rule {kind}Branch{i}(1) :- {branches}\n");
            rules += &format!("  rule {kind}Not{i}(1) :- not(not({}))\n", of(v));
            names.push((format!("{kind}Branch{i}"), held));
            names.push((format!("{kind}Not{i}"), held));
        }
    }
    let bracketed = "Bk[E = Option[T = String]].bk(id: 1, v: opt(1))";
    rules += &format!("  rule bracket(1) :- {bracketed}\n");
    rules += "  rule argument(1) :- takes(bk(id: 1, v: opt(1))) <=> some(some(\"x\"))\n";
    rules += "  operation given(n: Int64) -> Option[T = Option[T = String]] = \
              takes(bk(id: 1, v: opt(1)))\n";
    rules += "  rule inBody(1) :- given(1) <=> some(some(\"x\"))\n";
    names.push(("inBody".into(), &"takes(BK)"));
    names.push(("bracket".into(), &bracketed));
    names.push(("argument".into(), &"takes(BK)"));
    let mut kb = kb(&rules);
    for (name, held) in names {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{name}(1)")),
            (1, 1),
            "{name}: {held}"
        );
    }

    for held in HELD {
        let of = |v: &str| held.replace("BK", &format!("bk(id: 1, v: {v})"));
        let stored = |goal: &str| {
            [
                format!("{HOLDS}  fact {goal}\n"),
                format!("{HOLDS}  operation h(n: Int64) -> Int64 requires {goal} = 1\n"),
            ]
        };
        for program in stored(&of("opt(1)")) {
            let errors = crate::common::load_errors_of(&source(&program));
            assert_eq!(errors.len(), 1, "{held}: {errors:?}");
            assert!(
                errors[0].contains("expected Option[T = Option[T = String]], written `some("),
                "{held}: {errors:?}"
            );
        }
        let [_, contract] = stored(&of("some(opt(1))"));
        assert_eq!(
            crate::common::load_errors_of(&source(&contract)),
            Vec::<String>::new()
        );
    }
}

/// A GUARD THAT HOLDS IS NOT DROPPED: `hb(id: 1, b: bk(id: 1, v: opt(1)))` guards an effect the
/// caller does not declare. Loaded with no message, the guard met no fact, and the effect it guards
/// was owed by nobody; it is refused, and written with its `some(…)` the caller is held to the effect.
#[test]
fn a_payload_inside_a_guard_is_refused_and_not_dropped() {
    let guarded = |v: &str| {
        crate::common::load_errors_of(&source(&format!(
            "{HOLDS}  import anthill.prelude.Error\n  \
             fact hb(id: 1, b: bk(id: 1, v: some(some(\"x\"))))\n  \
             operation g(n: Int64) -> Int64\n    \
             effects {{ Error[String] :- hb(id: 1, b: bk(id: 1, v: {v})) }}\n    = n\n  \
             operation caller(n: Int64) -> Int64 = g(n)\n"
        )))
    };
    let payload = guarded("opt(1)");
    assert!(
        payload.iter().any(|e| e.contains("written `some(…)`")),
        "{payload:?}"
    );
    let written = guarded("some(opt(1))");
    assert_eq!(written.len(), 1, "{written:?}");
    assert!(written[0].contains("Error"), "{written:?}");
}

/// WHAT ANOTHER GOAL SAYS OF THE SLOT REACHES THE VALUE: `?b`, which `hb(b: ?b)` types, is what
/// `bk(id: 1, v: opt(1))` is met with, and a relation's column types the construction given it. The
/// clause's typing knows then that `opt(1)` is the payload, and the walk that wraps one goal at a
/// time did not: the clause loaded and answered nothing. CONTROL: another string is not found.
#[test]
fn what_another_goal_says_of_the_slot_reaches_the_value() {
    let goals = [
        "?b <=> BK, hb(id: 1, b: ?b)",
        "hb(id: 1, b: ?b), ?b <=> BK",
        "hb(id: 1, b: ?b), BK <=> ?b",
        "hb(id: 1, b: ?b), ?b === BK",
        "kept(BK)",
    ];
    let mut rules = format!(
        "{HOLDS}  fact hb(id: 1, b: bk(id: 1, v: some(some(\"x\"))))\n  \
         rule kept(?b: Bk[E = Option[T = String]]) :- hb(id: 1, b: ?b)\n  \
         operation opty(n: Int64) -> Option[T = String] = some(\"y\")\n"
    );
    for (i, goal) in goals.iter().enumerate() {
        let of = |v: &str| goal.replace("BK", &format!("bk(id: 1, v: {v})"));
        rules += &format!("  rule payload{i}(1) :- {}\n", of("opt(1)"));
        rules += &format!("  rule written{i}(1) :- {}\n", of("some(opt(1))"));
        rules += &format!("  rule other{i}(1) :- {}\n", of("opty(1)"));
    }
    let mut kb = kb(&rules);
    for (i, goal) in goals.iter().enumerate() {
        for (rule, expected) in [("payload", (1, 1)), ("written", (1, 1)), ("other", (0, 0))] {
            let got = counts(&mut kb, &format!("{NS}.{rule}{i}(1)"));
            assert_eq!(got, expected, "{rule}: {goal}");
        }
    }
}

/// A CALL WITH A TYPE ARGUMENT IS WHAT ITS OPERATION IS DECLARED TO GIVE, in a contract and in a
/// sort's goal, where the type is held as a name and the call has no typing. Refused for having
/// none, `item(id: 1, note: kindo(1, Int64))` was told to write a call of an operation declared to
/// give an option, which it is. CONTROL: `kinds`, declared to give a string, is refused as the
/// payload it is.
#[test]
fn a_call_with_a_type_argument_is_what_its_operation_is_declared_to_give() {
    const KINDS: &str = "  import anthill.prelude.Type\n  \
         operation kindo(n: Int64, t: Type) -> Option[T = String] = some(\"x\")\n  \
         operation kinds(n: Int64, t: Type) -> String = \"x\"\n";
    let contract = |note: &str| {
        format!(
            "{KINDS}  operation h(n: Int64) -> Int64 requires item(id: 1, note: {note}) = 7\n  \
             rule run(1) :- 7 <=> h(1)\n"
        )
    };
    let sort = |note: &str| {
        format!(
            "{KINDS}  sort Need\n    requires item(id: 1, note: {note})\n    entity need\n  end\n"
        )
    };
    for note in [
        "kindo(1, Int64)",
        "kindo(n: 1, t: Int64)",
        "some(kinds(1, Int64))",
    ] {
        let mut kb = kb(&contract(note));
        assert_eq!(counts(&mut kb, &format!("{NS}.run(1)")), (1, 1), "{note}");
        let errors = crate::common::load_errors_of(&source(&sort(note)));
        assert_eq!(errors, Vec::<String>::new(), "{note}");
    }
    for program in [contract("kinds(1, Int64)"), sort("kinds(1, Int64)")] {
        let errors = crate::common::load_errors_of(&source(&program));
        assert!(
            errors.iter().any(|e| e.contains("written `some(…)`")),
            "{errors:?}"
        );
    }
}

/// `mkf()` IN A QUERY IS THE CALL, as in a clause, where the field's option holds a function: read
/// as the name `mkf`, the function, it was put in a `some(…)` and the query was refused. CONTROL:
/// the same goal in a rule's body.
#[test]
fn a_call_with_no_argument_in_a_query_is_no_function_name() {
    let mut kb = kb(r#"
  entity fn(id: Int64, f: Option[T = (Int64) -> String])
  operation mkf() -> Option[T = (Int64) -> String] = none()
  fact fn(id: 1, f: none())
  rule found(?i) :- fn(id: ?i, f: mkf())
"#);
    for query in [
        format!("{NS}.fn(id: ?i, f: {NS}.mkf())"),
        format!("{NS}.fn(?i, {NS}.mkf())"),
        format!("{NS}.found(?i)"),
    ] {
        assert_eq!(counts(&mut kb, &query), (1, 1), "{query}");
    }
}

/// THE ARGUMENTS OF A TYPED CALL ARE NOT THOSE WRITTEN, one for one, and what the typing found of a
/// value is asked by the value: the typing fills in the parameter a call leaves out, leaves out the
/// result column a goal is written with, gathers what a function value is applied to in a tuple,
/// and puts named arguments in the order declared. Paired by place, a contract with any of the
/// first three stopped the loader (a panic), and one with its named arguments in another order
/// loaded with its payload bare. CONTROL: an option, the field's own, loads in each.
#[test]
fn a_contracts_payload_is_found_whatever_the_typing_makes_of_the_call() {
    const CALLS: &str = r#"
  import anthill.prelude.{Bool}
  import anthill.prelude.PartialEq.{neq}
  entity flag(id: Int64, ok: Bool)
  operation good(i: Item, k: Int64 = 4) -> Bool = true
  operation first(i: Item) -> Bool = true
  operation both(i: Item, k: Int64) -> Bool = true
  operation mkItem(n: Int64) -> Item = item(id: n, note: opt(n))
"#;
    let contract = |goal: &str, note: &str| {
        let goal = goal.replace("ITEM", &format!("item(id: 1, note: {note})"));
        crate::common::load_errors_of(&source(&format!(
            "{CALLS}  operation g(n: Int64, f: (a: Item, b: Int64) -> Bool) -> Int64\n    \
             requires {goal} = n\n"
        )))
    };
    for goal in [
        "good(ITEM)",
        "flag(id: 1, ok: good(ITEM))",
        "first(ITEM, true)",
        "neq(ITEM, item(id: 2, note: none), true)",
        "f(ITEM, 2)",
        "both(k: 1, i: ITEM)",
        // The payload in the result column itself.
        "mkItem(n, ITEM)",
    ] {
        assert_eq!(
            contract(goal, "opt(n)"),
            Vec::<String>::new(),
            "CONTROL {goal}"
        );
        let errors = contract(goal, "txt(n)");
        assert_eq!(errors.len(), 1, "{goal}: {errors:?}");
        assert!(
            errors[0].contains("written `some(…)`"),
            "{goal}: {errors:?}"
        );
    }
}

/// THE SLOT SAYS IT OF WHAT A CALL IS GIVEN TOO, at any depth: a tuple, a literal, and the argument
/// of a generic call (`same(bk(…))`), whose result fills the slot. In a rule's goal, under `not`
/// too, and in an operation's body the value is wrapped; in a contract and in an effect's guard it
/// is refused, where the guard was dropped with no message and the effect it guards was owed by
/// nobody. What a relation's argument holds, whose goal does not type with the value bare, may be
/// either and is refused as that. CONTROL: `some(opt(1))` loads, and the guard's effect is owed.
#[test]
fn a_slot_says_what_a_value_deep_in_an_argument_is() {
    let calls = format!(
        "{HOLDS}{}",
        r#"
  import anthill.prelude.{Bool, Effect, Set}
  import anthill.prelude.PartialEq.{eq}
  sort Boom
    entity boom
  end
  namespace Boom
    provides Effect[T = Boom]
  end
  operation one(k: Int64, b: Bk[E = Option[T = String]]) -> Bool = eq(b.v, some(some("x")))
  operation tup(t: (l: Bk[E = Option[T = String]], n: Int64)) -> Bool = eq(t.l.v, some(some("x")))
  operation lst(l: List[T = Bk[E = Option[T = String]]]) -> Bool = true
  operation set(s: Set[T = Bk[E = Option[T = String]]]) -> Bool = true
  operation keep[A](n: Int64, a: A) -> A = a
  rule kept(?b: Bk[E = Option[T = String]]) :- ?b <=> bk(id: 1, v: some(some("x")))
"#
    );
    let of = |goal: &str, v: &str| goal.replace("BK", &format!("bk(id: 1, v: {v})"));
    let goals = [
        "one(b: BK, k: 1)",
        "tup((l: BK, n: 1))",
        "one(1, same(BK))",
        "one(1, keep(BK, n: 1))",
        "lst([BK])",
    ];

    let mut rules = calls.clone();
    let mut names = Vec::new();
    for (i, goal) in goals.iter().chain(&["set({BK})"]).enumerate() {
        for (kind, v) in [("payload", "opt(1)"), ("written", "some(opt(1))")] {
            let goal = of(goal, v);
            rules += &format!("  rule {kind}Goal{i}(1) :- {goal}\n");
            rules += &format!("  rule {kind}Not{i}(1) :- not(not({goal}))\n");
            rules += &format!("  operation {kind}Op{i}(n: Int64) -> Bool = {goal}\n");
            rules += &format!("  rule {kind}Body{i}(1) :- {kind}Op{i}(1)\n");
            for place in ["Goal", "Not", "Body"] {
                names.push((format!("{kind}{place}{i}"), goal.clone()));
            }
        }
    }
    let mut kb = kb(&rules);
    for (name, goal) in names {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{name}(1)")),
            (1, 1),
            "{name}: {goal}"
        );
    }

    let stored = |goal: &str| {
        [
            format!("  operation h(n: Int64) -> Int64 requires {goal} = 1\n"),
            format!(
                "  operation h(n: Int64) -> Int64 effects {{ Boom :- {goal} }} = n\n  \
                 operation caller(n: Int64) -> Int64 = h(1)\n"
            ),
        ]
    };
    for (goal, says) in goals
        .iter()
        .map(|goal| (*goal, "written `some(…)`"))
        .chain([("kept(BK)", "may be the field's own value or what it holds")])
    {
        for program in stored(&of(goal, "opt(n)")) {
            let errors = crate::common::load_errors_of(&source(&format!("{calls}{program}")));
            // The guard's effect is owed beside it where the goal, as written, holds.
            let refused = errors.iter().filter(|e| e.contains(says)).count();
            assert_eq!(refused, 1, "{goal}: {errors:?}");
        }
        let [requires, guard] = stored(&of(goal, "some(opt(n))"))
            .map(|program| crate::common::load_errors_of(&source(&format!("{calls}{program}"))));
        assert_eq!(requires, Vec::<String>::new(), "CONTROL {goal}");
        assert_eq!(guard.len(), 1, "CONTROL {goal}: {guard:?}");
        assert!(
            guard[0].contains("undeclared effect: Boom"),
            "{goal}: {guard:?}"
        );
    }
}

/// AN ARGUMENT IS FOUND BY THE PARAMETER IT FILLS, written with its label or beside one that is:
/// `?a - ?b`, which can be no option, says that the generic call it is given to gives none either.
/// Paired by place, `same(a: ?a - ?b)` was refused as an `Additive` at an `Option`, and the
/// argument of another parameter said it of an option. CONTROL: `mix(?z, …)` over an unknown `?z`
/// may give one, and stands as it is written.
#[test]
fn the_argument_that_gives_no_option_is_found_by_its_parameter() {
    let mut kb = kb(r#"
  entity num(id: Int64, v: Option[T = Int64])
  fact num(id: 1, v: some(3))
  operation mix[A](a: A, n: Int64) -> A = a
  rule label(?a, ?b) :- num(id: 1, v: same(a: ?a - ?b))
  rule labels(?a, ?b) :- num(id: 1, v: mix(n: 1, a: ?a - ?b))
  rule rank(?a, ?b) :- num(id: 1, v: mix(1, a: ?a - ?b))
  rule other(?x, ?y, ?z) :- num(id: 1, v: mix(?x + ?y, a: ?z))
"#);
    for (goal, expected) in [
        ("label(5, 2)", (1, 1)),
        ("label(5, 1)", (0, 0)),
        ("labels(5, 2)", (1, 1)),
        ("rank(5, 2)", (1, 1)),
        ("other(1, 1, anthill.prelude.Option.some(3))", (1, 1)),
    ] {
        assert_eq!(counts(&mut kb, &format!("{NS}.{goal}")), expected, "{goal}");
    }
}

/// A CALL THAT TAKES A CALLBACK TOO: what its result's slot says of a value it is given is said
/// where the callback waits for another argument's type (`f: (x: s.E) -> …`), the value itself being
/// that argument (`keepA`), as where it waits for none, in an operation's body and in a rule.
/// CONTROL: `some(opt(1))`.
#[test]
fn a_call_with_a_callback_is_told_what_its_other_arguments_hold() {
    let mut kb = kb(&format!(
        "{HOLDS}{}",
        r#"
  import anthill.prelude.{Bool}
  import anthill.prelude.PartialEq.{eq}
  sort Store
    sort E = ?
    entity store(e: E)
  end
  import test.wi0h77h.Store.{store}
  operation mk(n: Int64) -> Store[E = String] = store(e: "x")
  operation holds(b: Bk[E = Option[T = String]]) -> Bool = eq(b.v, some(some("x")))
  operation keepS[A](a: A, s: Store, f: (x: s.E) -> Int64) -> A = a
  operation keepF[A](a: A, n: Int64, f: (x: Int64) -> Int64) -> A = a
  operation keepA[A](a: A, f: (x: A) -> Int64) -> A = a
  operation first(n: Int64) -> Bool = holds(keepA(bk(id: 1, v: opt(1)), lambda x -> x.id))
  operation staged(n: Int64) -> Bool = holds(keepS(bk(id: 1, v: opt(1)), mk(1), lambda x -> 1))
  operation plain(n: Int64) -> Bool = holds(keepF(bk(id: 1, v: opt(1)), 1, lambda x -> x))
  operation written(n: Int64) -> Bool = holds(keepS(bk(id: 1, v: some(opt(1))), mk(1), lambda x -> 1))
  rule ops(1) :- first(1), staged(1), plain(1), written(1)
  rule firstRule(1) :- holds(keepA(bk(id: 1, v: opt(1)), lambda x -> x.id))
  rule stagedRule(1) :- holds(keepS(bk(id: 1, v: opt(1)), mk(1), lambda x -> 1))
  rule plainRule(1) :- holds(keepF(bk(id: 1, v: opt(1)), 1, lambda x -> x))
  rule writtenRule(1) :- holds(keepF(bk(id: 1, v: some(opt(1))), 1, lambda x -> x))
"#
    ));
    for rule in ["ops", "firstRule", "stagedRule", "plainRule", "writtenRule"] {
        assert_eq!(
            counts(&mut kb, &format!("{NS}.{rule}(1)")),
            (1, 1),
            "{rule}"
        );
    }
}

/// A LITERAL WHOSE SLOT PROJECTS ANOTHER ARGUMENT'S TYPE (`List[T = Bk[E = Option[T = s.E]]]`) is
/// typed by what it holds, and the call holds it to the slot: handed `s.E`, which nothing outside
/// the callee names, the list was refused. The payload in it is refused, as nothing tells its slot.
#[test]
fn a_projection_the_callee_names_is_no_hint_for_a_payload() {
    let load = |v: &str| {
        crate::common::load_errors_of(&source(&format!(
            "{HOLDS}{}  operation o(n: Int64) -> Bool = f(store(e: \"x\"), [bk(id: 1, v: {v})])\n",
            r#"
  import anthill.prelude.{Bool}
  sort Store
    sort E = ?
    entity store(e: E)
  end
  import test.wi0h77h.Store.{store}
  operation f(s: Store, l: List[T = Bk[E = Option[T = s.E]]]) -> Bool = true
"#
        )))
    };
    assert_eq!(load("some(opt(1))"), Vec::<String>::new());
    let errors = load("opt(1)");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].contains("got List[T = Bk[E = String]]"),
        "{errors:?}"
    );
}

/// THE FIELD OF A CONTRACT'S PARAMETER (`i.alt`) has the type it is declared with: an option is the
/// slot's own, and a payload is refused naming the `some(…)`. Every one was refused as "a value whose
/// type is not known here", the loader's own `i.alt` with them, where the goal around it types. The
/// contract is proved at a call, and one that no fact meets is not. CONTROL: `some(i.name)`.
#[test]
fn a_field_of_a_contracts_parameter_has_its_declared_type() {
    let load = |goal: &str, alt: &str| {
        crate::common::load_errors_of(&source(&format!(
            r#"
  import anthill.kernel.not
  entity person(id: Int64, name: String, alt: Option[T = String])
  fact item(id: 1, note: some("x"))
  operation need(i: person) -> Int64 requires {goal} = 1
  operation caller(n: Int64) -> Int64 = need(person(id: 1, name: "x", alt: {alt}))
"#
        )))
    };
    for note in ["i.alt", "same(i.alt)", "some(i.name)"] {
        let goal = format!("item(id: 1, note: {note})");
        assert_eq!(load(&goal, "some(\"x\")"), Vec::<String>::new(), "{goal}");
    }
    for (goal, alt) in [
        ("item(id: 1, note: i.alt)", "some(\"y\")"),
        ("not(item(id: 1, note: i.alt))", "some(\"x\")"),
    ] {
        let errors = load(goal, alt);
        assert_eq!(errors.len(), 1, "{goal}: {errors:?}");
        assert!(errors[0].contains("need"), "{goal}: {errors:?}");
    }
    for note in ["i.name", "same(i.name)"] {
        let errors = load(&format!("item(id: 1, note: {note})"), "none");
        assert!(
            errors.iter().any(|e| e.contains("written `some(…)`")),
            "{note}: {errors:?}"
        );
    }
}

/// A PAYLOAD IN AN ARGUMENT LEAVES THE CALLEE'S OTHER PARAMETERS AS A WRITTEN `some(…)` DOES: to
/// what the argument's fields say, and to nothing where none mentions one (`ph`). Typed at the type
/// the slot says, the argument lost what `g: 3` says of `B`: `pick(tw(v: opt(1), g: 3))` was refused
/// "expected a type for 'B', got unconstrained", and `both(tw(v: opt(1), g: 3), "s")`, which gives
/// `B` two types, loaded. What an argument beside it fixes stays fixed (`beside`: the `Int64` that
/// `3` says is the `z` of the lambda, which `z + 1` needs), and what only the lambda can say is left
/// to it (`alone`: refused where the lambda says nothing). Two fields with one parameter join
/// (`two`). CONTROL: `some(…)`, and an option of options, in the same place.
#[test]
fn a_payload_leaves_the_callees_other_parameters_to_the_argument() {
    let program = format!(
        "{HOLDS}{}",
        r#"
  import anthill.prelude.{Bool, Function}
  import anthill.prelude.PartialEq.{eq}
  sort Tw[E, G]
    entity tw(v: Option[T = E], g: G)
  end
  import test.wi0h77h.Tw.{tw}
  sort Ph[E, G]
    entity ph(v: Option[T = E])
  end
  import test.wi0h77h.Ph.{ph}
  sort Colour
    entity red
    entity green
  end
  import test.wi0h77h.Colour.{red, green}
  sort Two[E]
    entity two(v: Option[T = E], w: Option[T = E])
  end
  import test.wi0h77h.Two.{two}
  operation isRed(n: Int64) -> Option[T = Colour.red] = some(red)
  operation aColour(n: Int64) -> Option[T = Colour] = some(green)
  operation holds(b: Bk[E = Option[T = String]]) -> Bool = eq(b.v, some(some("x")))
  operation pick[A, B](x: Tw[E = A, G = B]) -> Bk[E = A] = bk(id: 1, v: x.v)
  operation both[A, B](x: Tw[E = A, G = B], y: B) -> Bk[E = A] = bk(id: 1, v: x.v)
  operation inner[A](x: Tw[E = Option[T = A], G = Int64], a: A) -> Bool = eq(x.g, 3)
  operation beside[A, B](y: B, x: Tw[E = A, G = (z: B) -> B]) -> Bk[E = A] = bk(id: 1, v: x.v)
  operation alone[A, B](x: Tw[E = A, G = (z: B) -> B]) -> Bk[E = A] = bk(id: 1, v: x.v)
  operation aloneF[A, B](x: Tw[E = A, G = Function[A = B, B = B]]) -> Bk[E = A] = bk(id: 1, v: x.v)
  operation phant[A, B](x: Ph[E = A, G = B]) -> Bk[E = A] = bk(id: 1, v: x.v)
  operation phantIn[A, B](x: Ph[E = Option[T = A], G = B]) -> Bool = true
  operation colours(t: Two[E = Option[T = Colour]]) -> Bool = eq(t.w, some(some(green)))
"#
    );
    let calls = [
        "holds(pick(tw(v: V, g: 3)))",
        "holds(both(tw(v: V, g: 3), 4))",
        "inner(tw(v: V, g: 3), \"s\")",
        "holds(beside(3, tw(v: V, g: lambda z -> z + 1)))",
        "holds(beside(x: tw(v: V, g: lambda z -> z + 1), y: 3))",
        "holds(alone(tw(v: V, g: lambda z -> z + 1)))",
        "holds(aloneF(tw(v: V, g: lambda z -> z + 1)))",
        "holds(phant(ph(v: V)))",
        "phantIn(ph(v: V))",
    ];
    let values = ["opt(1)", "some(opt(1))", "optopt(1)"];
    let mut rules = program.clone();
    let mut names = Vec::new();
    for (i, call) in calls.iter().enumerate() {
        for (j, v) in values.iter().enumerate() {
            let call = call.replace('V', v);
            rules += &format!("  operation op{i}{j}(n: Int64) -> Bool = {call}\n");
            rules += &format!("  rule r{i}{j}(1) :- op{i}{j}(1)\n");
            names.push((format!("r{i}{j}"), call));
        }
    }
    for (j, args) in [
        "v: isRed(1), w: aColour(1)",
        "v: some(isRed(1)), w: some(aColour(1))",
    ]
    .iter()
    .enumerate()
    {
        rules += &format!("  operation c{j}(n: Int64) -> Bool = colours(two({args}))\n");
        rules += &format!("  rule t{j}(1) :- c{j}(1)\n");
        names.push((format!("t{j}"), args.to_string()));
    }
    let mut kb = kb(&rules);
    for (name, call) in names {
        let answers = counts(&mut kb, &format!("{NS}.{name}(1)"));
        assert_eq!(answers, (1, 1), "{call}");
    }

    for v in values {
        for (call, says) in [
            (
                "holds(both(tw(v: V, g: 3), \"s\"))",
                "expected Int64, got String",
            ),
            ("inner(tw(v: V, g: 3), 7)", "expected String, got Int64"),
            (
                "holds(beside(\"s\", tw(v: V, g: lambda z -> z + 1)))",
                "expected String, got Int64",
            ),
            (
                "holds(alone(tw(v: V, g: lambda z -> z)))",
                "expected a type for 'B', got unconstrained",
            ),
            (
                "holds(aloneF(tw(v: V, g: lambda z -> z)))",
                "expected a type for 'B', got unconstrained",
            ),
        ] {
            let call = call.replace('V', v);
            let errors = crate::common::load_errors_of(&source(&format!(
                "{program}  operation bad(n: Int64) -> Bool = {call}\n"
            )));
            assert_eq!(errors.len(), 1, "{call}: {errors:?}");
            assert!(errors[0].contains(says), "{call}: {errors:?}");
        }
    }
}

/// UNDER A QUANTIFIER in a contract the variable is an element of the collection, as in a rule's
/// body, and a value there is settled by its type: refused for all of them, `?x.alt` was "a value
/// whose type is not known here". A quantifier is no call that types, and it says nothing of the goal
/// under it, nor of its collection: a value in either is settled as where that stands alone, an option
/// being its field's own (`agree`, `kept`), and is undecided only where that goal does not type
/// (`keptIn`). Not there either where the field a construction fills leaves nothing open
/// (`withHs`, beside `openIn`), but a slot of what does not type itself decides nothing
/// (`withType`). CONTROL: the payload under each, refused naming the `some(…)`.
#[test]
fn a_value_under_a_contracts_quantifier_is_settled_by_its_type() {
    let load = |goal: &str, v: &str| {
        let goal = goal.replace('V', v);
        crate::common::load_errors_of(&source(&format!(
            r#"{HOLDS}
  import anthill.prelude.{{Bool, Set, Type}}
  entity person(id: Int64, name: String, alt: Option[T = String])
  entity hs(id: Int64, b: Bk[E = String])
  entity hw1(id: Int64, w: Wr[F = String])
  rule kept(?b: Bk[E = String]) :- ?b <=> bk(id: 1, v: some("x"))
  rule keptIn(?b: Bk[E = Option[T = String]]) :- ?b <=> bk(id: 1, v: some(some("x")))
  operation withHs(h: hs, t: Type) -> Bool = true
  rule openIn(?w: Wr[F = Option[T = String]]) :- ?w <=> wr(b: bk(id: 1, v: some(some("x"))))
  operation withType(b: Bk[E = Option[T = String]], t: Type) -> Bool = true
  operation agree[A](a: A, b: A) -> Bool = true
  operation g(i: person, xs: List[T = person], ys: Set[T = person], ns: List[T = Int64]) -> Int64
    requires {goal} = 1
"#
        )))
    };
    for (goal, own, payload) in [
        (
            "(forall ?x in xs: item(id: 1, note: V))",
            "?x.alt",
            "?x.name",
        ),
        (
            "(forall ?x in ys: item(id: ?x.id, note: V))",
            "?x.alt",
            "?x.name",
        ),
        (
            "(some ?x in xs: item(id: 1, note: V))",
            "same(?x.alt)",
            "same(?x.name)",
        ),
        (
            "(forall ?x in xs: (forall ?y in ys: item(id: ?y.id, note: V)))",
            "?x.alt",
            "?x.name",
        ),
        (
            "(forall ?n in ns: hs(id: ?n, b: bk(id: 1, v: V)))",
            "i.alt",
            "i.name",
        ),
        (
            "(forall ?n in ns: hw1(id: ?n, w: wr(b: bk(id: 1, v: V))))",
            "i.alt",
            "i.name",
        ),
        (
            "(forall ?x in xs: kept(bk(id: 1, v: V)))",
            "?x.alt",
            "?x.name",
        ),
        (
            "withHs(hs(id: 1, b: bk(id: 1, v: V)), Int64)",
            "i.alt",
            "i.name",
        ),
        (
            "(forall ?b in [bk(id: 1, v: V)]: kept(?b))",
            "i.alt",
            "i.name",
        ),
        (
            "(forall ?x in xs: agree(bk(id: 1, v: some(\"y\")), bk(id: 1, v: V)))",
            "?x.alt",
            "?x.name",
        ),
        (
            "(forall ?x in xs: hb(id: 1, b: bk(id: 1, v: V)))",
            "some(?x.alt)",
            "?x.alt",
        ),
    ] {
        assert_eq!(load(goal, own), Vec::<String>::new(), "{goal}: {own}");
        let errors = load(goal, payload);
        assert_eq!(errors.len(), 1, "{goal}: {payload}: {errors:?}");
        assert!(
            errors[0].contains("written `some(…)`"),
            "{goal}: {payload}: {errors:?}"
        );
    }
    for goal in [
        "(forall ?n in ns: keptIn(bk(id: ?n, v: V)))",
        "openIn(wr(b: bk(id: 1, v: V)))",
        "withType(bk(id: 1, v: V), Int64)",
    ] {
        let errors = load(goal, "i.alt");
        assert_eq!(errors.len(), 1, "{goal}: {errors:?}");
        assert!(
            errors[0].contains("may be the field's own value or what it holds"),
            "{goal}: {errors:?}"
        );
    }
}
