//! WI-20261221-KRBX3 stage S2 (proposal 060 §4) — THE RULES A GOAL CALLS ARE CHOSEN WHEN THE
//! PROGRAM IS LOADED. A relation may have rules that write different types at one column. A goal
//! gets its answers from those that take its argument, and is refused where the load does not know
//! which do (`kb/typing/rule_choice.rs`).
//!
//! The search opens the rules the load chose and no other: each is stored under the types its head
//! writes, and the goal carries those of the rules it calls.
//!
//! BACKED OUT, `choose_rules_of_goals` returning at once (measured 2027-01-01): a goal is then not
//! refused, and the search opens the rules of every type. Every test whose name says `refused` fails
//! but the one on a sealed goal, whose refusal is made elsewhere; and so do
//! `a_goal_calls_the_rules_that_take_its_argument`, `a_later_loads_rule_is_called_by_an_earlier_goal`,
//! `a_term_column_takes_any_value`, `a_generic_operation_is_taken_where_its_effects_are_fewer`,
//! `an_empty_list_is_at_its_type` and `the_search_opens_the_chosen_rules_alone`, whose goals answer
//! from a rule at another type. The rest pass either way, by design: they are the controls that the
//! choice takes nothing else.

use crate::common::{
    assert_refused_naming, expect_loaded, load_errors_of, load_in_a_later_call, load_kb_with, query_pattern_refusals,
    query_pattern_term, rendered_load_errors, shown_rows,
};
use anthill_core::kb::load::{self, LoadOptions};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::KnowledgeBase;

/// A file with `body`, in namespace `krbx3`.
fn file(body: &str) -> String {
    format!("namespace krbx3\n  import anthill.prelude.{{List, Bool, Int64, String}}\n{body}\nend\n")
}

/// The answers of the unary relation `krbx3.<name>` over `body`, sorted.
fn rows(body: &str, name: &str) -> Vec<String> {
    let mut kb = load_kb_with(&file(body));
    let mut got: Vec<String> = shown_rows(&mut kb, &format!("krbx3.{name}")).into_iter().map(|(a, _)| a).collect();
    got.sort();
    got
}

/// `body` is refused once, the message holding each of `says`.
fn refused(body: &str, says: &[&str]) {
    let errs = load_errors_of(&file(body));
    assert_eq!(errs.len(), 1, "one refusal of {body}: {errs:?}");
    assert_refused_naming(&errs, says, body);
}

/// `rule p` at two types.
const P: &str = "  rule p(?x: Int64, ?y: String) :- ?y <=> \"Int\"\n  rule p(?x: String, ?y: String) :- ?y <=> \"String\"\n";

/// `rule kind` at a sort and at one that provides it.
const KIND: &str = "  sort Figure\n  end\n  enum Square\n    provides Figure\n    entity square(s: Int64)\n  end\n  \
    enum Disc\n    provides Figure\n    entity disc(r: Int64)\n  end\n  \
    rule kind(?f: Figure, ?k) :- ?k <=> \"figure\"\n  rule kind(?q: Square, ?k) :- ?k <=> \"square\"\n";

/// `rule tag` at any `Wrap`, and at `Wrap[Int64]`.
const TAG: &str = "  sort Wrap[T]\n    entity wrap(v: T)\n  end\n  \
    rule tag[T](?x: Wrap[T], ?k) :- ?k <=> \"any\"\n  rule tag(?x: Wrap[Int64], ?k) :- ?k <=> \"int\"\n";

/// `rule u` at a type, and with none.
const MIXED: &str = "  sort Colour\n    entity red\n    entity green\n  end\n  fact palette(red)\n  \
    rule u(?x: Colour) :- true\n  rule u(?x) :- palette(?x)\n";

/// A goal whose argument's type is known calls the rules that take it: one, both, or none.
#[test]
fn a_goal_calls_the_rules_that_take_its_argument() {
    assert_eq!(rows(&format!("{P}  rule q(?y: String) :- p(5, ?y)"), "q"), ["\"Int\""]);
    assert_eq!(rows(&format!("{P}  rule via(?n: Int64, ?y: String) :- p(?n, ?y)\n  rule q(?y: String) :- via(5, ?y)"), "q"), ["\"Int\""]);
    assert_eq!(rows(&format!("{P}  rule q(?y: String) :- p(true, ?y)"), "q"), Vec::<String>::new());
    assert_eq!(rows(&format!("{KIND}  rule q(?k) :- kind(square(s: 2), ?k)"), "q"), ["\"figure\"", "\"square\""]);
    assert_eq!(rows(&format!("{KIND}  rule q(?k) :- kind(disc(r: 1), ?k)"), "q"), ["\"figure\""]);
}

/// A variable that no goal before has is refused, in a rule and in a query. One that a goal before
/// fixes is not.
#[test]
fn a_new_variable_at_two_types_is_refused() {
    let says = ["which rules of `p` it calls", "`Int64` and `String` at the column `_1`", "no goal before this one has"];
    refused(&format!("{P}  rule both(?y) :- p(?x, ?y)"), &says);
    // A goal AFTER gives the variable a type; the goal is reached with none.
    refused(&format!("{P}  rule late(?y) :- p(?x, ?y), ?x <=> 5"), &says);
    // The other side of `|` is no goal before.
    refused(&format!("{P}  rule side(?y) :- (?x <=> 5, ?y <=> \"a\") | p(?x, ?y)"), &says);
    let mut kb = load_kb_with(&file(P));
    assert_refused_naming(&query_pattern_refusals(&mut kb, "krbx3.p(?x, ?y)"), &says, "a query");
    assert!(query_pattern_refusals(&mut kb, "krbx3.p(5, ?y)").is_empty());
    assert_eq!(rows(&format!("{P}  rule q(?y: String) :- ?x <=> 5, p(?x, ?y)"), "q"), ["\"Int\""]);
}

/// A wider type, a value with no one type, and a type parameter of the rule that has the goal.
#[test]
fn an_argument_that_some_rule_may_or_may_not_take_is_refused() {
    refused(
        &format!("{KIND}  rule via(?f: Figure, ?k) :- kind(?f, ?k)"),
        &["the argument is a `Figure`", "may be a `Square` and some not"],
    );
    refused(
        &format!("{P}  fact seed(5)\n  fact seed(\"a\")\n  rule which(?v, ?y: String) :- seed(?v), p(?v, ?y)"),
        &["nothing gives the argument one type"],
    );
    refused(
        &format!("{P}  rule via[T](?x: T, ?y: String) :- p(?x, ?y)"),
        &["the argument is at `T`", "only a caller of this rule says"],
    );
    // CONTROL: over one rule none of the three is a question, and a type parameter that every rule
    // takes is none either.
    load_kb_with(&file("  rule h[A](?x: A, ?k) :- ?k <=> \"any\"\n  rule via[T](?x: T, ?k) :- h(?x, ?k)"));
    let both = "  rule h[A](?x: A, ?k) :- ?k <=> \"any\"\n  rule h[A](?x: List[A], ?k) :- ?k <=> \"list\"\n  \
                rule via[T](?x: List[T], ?k) :- h(?x, ?k)\n  rule q(?k) :- via([1], ?k)";
    assert_eq!(rows(both, "q"), ["\"any\"", "\"list\""]);
}

/// A goal inside a negation is held as any goal is.
#[test]
fn a_goal_in_a_negation_is_refused() {
    refused(
        &format!("{KIND}  rule via(?f: Figure) :- not(kind(?f, \"square\"))"),
        &["which rules of `kind` it calls", "the argument is a `Figure`"],
    );
    load_kb_with(&file(&format!("{KIND}  rule via(?f: Square) :- not(kind(?f, \"square\"))")));
}

/// A column where one rule writes a type and another writes none (decided with the user
/// 2026-12-30): a new variable is refused, and a value goes to both rules.
#[test]
fn a_new_variable_at_a_typed_and_an_untyped_column_is_refused() {
    refused(&format!("{MIXED}  rule open() :- u(?x)"), &["`Colour` and no type at the column `_1`"]);
    let mut kb = load_kb_with(&file(&format!("{MIXED}  rule on(\"red\") :- u(red)\n  rule on(\"green\") :- u(green)")));
    let on: Vec<(String, bool)> = shown_rows(&mut kb, "krbx3.on");
    // `red` by each rule, `green` by the typed one alone.
    assert!(on.iter().any(|(a, d)| a == "\"green\"" && *d), "{on:?}");
    assert!(on.iter().any(|(a, d)| a == "\"red\"" && *d), "{on:?}");
}

/// A type argument the goal writes fixes the column's type before the rules are compared, on the
/// relation (`tag[T = Int64]`) and on its sort (`Box[Int64].twin`).
#[test]
fn a_written_type_argument_chooses() {
    assert_eq!(rows(&format!("{TAG}  rule q(?k) :- tag[T = Int64](?x, ?k)"), "q"), ["\"any\"", "\"int\""]);
    let twin = |goal: &str| {
        format!(
            "  sort Box[T]\n    entity box(v: T)\n    rule twin(?x: T, ?k) :- ?k <=> \"own\"\n    \
             rule twin(?x: Int64, ?k) :- ?k <=> \"int\"\n  end\n  rule q(?k) :- {goal}"
        )
    };
    assert_eq!(rows(&twin("Box[Int64].twin(?x, ?k)"), "q"), ["\"int\"", "\"own\""]);
}

/// A written type argument that leaves the rules at two types does not choose; one that no rule
/// admits is refused once, by the reading of the type argument.
#[test]
fn a_type_argument_that_does_not_choose_is_refused() {
    let twin = "  sort Box[T]\n    entity box(v: T)\n    rule twin(?x: T, ?k) :- ?k <=> \"own\"\n    \
                rule twin(?x: Int64, ?k) :- ?k <=> \"int\"\n  end\n";
    refused(&format!("{twin}  rule q(?k) :- Box[Bool].twin(?x, ?k)"), &["`Bool` and `Int64` at the column `_1`"]);
    refused(&format!("{TAG}  rule q(?k) :- tag[T = String](?x, ?k)"), &["the bracket binds `T` to String"]);
}

/// Another argument of the goal fixes a rule's type parameter, and with it the type at the column of
/// a new variable.
#[test]
fn another_argument_fixes_a_rules_type_parameter() {
    let same = "  rule same[A](?x: A, ?y: A, ?k) :- ?k <=> \"param\"\n  rule same(?x: Int64, ?y: Int64, ?k) :- ?k <=> \"ints\"\n";
    assert_eq!(rows(&format!("{same}  rule q(?k) :- same(5, ?y, ?k)"), "q"), ["\"ints\"", "\"param\""]);
}

/// The same relation, where the other argument leaves only the rule at the type parameter, and
/// where it leaves two rules at two types.
#[test]
fn a_column_tied_to_another_is_read_with_it_and_refused_where_two_types_are_left() {
    let r = "  rule r[A](?x: A, ?y: A, ?k) :- ?k <=> \"one\"\n  rule r(?x: Int64, ?y: String, ?k) :- ?k <=> \"two\"\n";
    assert_eq!(rows(&format!("{r}  rule q(?k) :- r(true, ?y, ?k)"), "q"), ["\"one\""]);
    refused(&format!("{r}  rule q(?k) :- r(5, ?y, ?k)"), &["`Int64` and `String` at the column `_2`"]);
}

/// A column of syntax quotes the argument, and `Term` takes any value: both rules answer.
#[test]
fn a_term_column_takes_any_value() {
    let sh = "  import anthill.reflect.Term\n  rule sh(?x: Term, ?k) :- ?k <=> \"term\"\n  rule sh(?x: Int64, ?k) :- ?k <=> \"int\"\n";
    assert_eq!(rows(&format!("{sh}  rule q(?k) :- sh(42, ?k)"), "q"), ["\"int\"", "\"term\""]);
    assert_eq!(rows(&format!("{sh}  rule q(?k) :- sh(\"s\", ?k)"), "q"), ["\"term\""]);
}

/// How many rules the search opened over relations it selects by type, for `krbx3.<name>` in `body`.
fn opened(body: &str, name: &str) -> u64 {
    let mut kb = load_kb_with(&file(body));
    let goal = query_pattern_term(&mut kb, &format!("krbx3.{name}(?r)"));
    kb.resolve_typed_with_stats(&goal, &ResolveConfig::default()).1.candidates_at_type
}

/// A rule the load left out is not opened: one of `p`'s two, both of `kind`'s for a `Square`, and
/// none of `p`'s for a `Bool`.
#[test]
fn the_search_opens_the_chosen_rules_alone() {
    assert_eq!(opened(&format!("{P}  rule q(?y: String) :- p(5, ?y)"), "q"), 1);
    assert_eq!(opened(&format!("{P}  rule q(?y: String) :- p(true, ?y)"), "q"), 0);
    assert_eq!(opened(&format!("{KIND}  rule q(?k) :- kind(square(s: 2), ?k)"), "q"), 2);
    assert_eq!(opened(&format!("{KIND}  rule q(?k) :- kind(disc(r: 1), ?k)"), "q"), 1);
}

/// `rule l` at two list types.
const LISTS: &str = "  rule l(?l: List[Int64], ?k) :- ?k <=> \"ints\"\n  rule l(?l: List[String], ?k) :- ?k <=> \"strings\"\n";

/// `[]` that a caller passes at `List[Int64]` is a `List[Int64]`, and a rule at `List[String]` does
/// not apply to it. A `[]` written in the goal is at both.
#[test]
fn an_empty_list_is_at_its_type() {
    let via = format!("{LISTS}  rule viaInts(?l: List[Int64], ?k) :- l(?l, ?k)\n");
    assert_eq!(rows(&format!("{via}  rule q(?k) :- viaInts([], ?k)"), "q"), ["\"ints\""]);
    assert_eq!(rows(&format!("{via}  rule q(?k) :- viaInts([1], ?k)"), "q"), ["\"ints\""]);
    assert_eq!(rows(&format!("{LISTS}  rule q(?k) :- l([], ?k)"), "q"), ["\"ints\"", "\"strings\""]);
}

/// A generic operation's name is at every type its signature has, and one that raises nothing is
/// at the type of functions that may raise too.
///
/// FAILS with `one_type_or_narrower`'s last part taken out: the rule at `@ {Error}` is left out.
#[test]
fn a_generic_operation_is_taken_where_its_effects_are_fewer() {
    let at = "  import anthill.prelude.{Error}\n  operation idf[T](x: T) -> T = x\n  \
        rule at(?f: (Int64) -> Int64, ?k) :- ?k <=> \"pure\"\n  \
        rule at(?f: (Int64) -> Int64 @ {Error}, ?k) :- ?k <=> \"raising\"\n  \
        rule at(?f: (Int64) -> String, ?k) :- ?k <=> \"toString\"\n  rule q(?k) :- at(idf, ?k)";
    assert_eq!(rows(at, "q"), ["\"pure\"", "\"raising\""]);
}

/// `rule p(?x: Int64, …)`, a third rule of [`P`], in a later load.
const LATER: &str = "namespace krbx3\n  import anthill.prelude.{Int64, String}\n  \
    rule p(?x: Int64, ?y: String) :- ?y <=> \"later\"\nend\n";

/// The later load's errors over `kb`.
fn later_errors(kb: &mut KnowledgeBase, source: &str) -> Vec<String> {
    load_in_a_later_call(kb, source, LoadOptions::default()).err().map(rendered_load_errors).unwrap_or_default()
}

/// A rule that a later load adds is called by a goal of an earlier one, whose rule is typed again.
#[test]
fn a_later_loads_rule_is_called_by_an_earlier_goal() {
    let mut kb = load_kb_with(&file(&format!("{P}  rule q(?y: String) :- p(5, ?y)")));
    expect_loaded(load_in_a_later_call(&mut kb, LATER, LoadOptions::default()));
    let mut got: Vec<String> = shown_rows(&mut kb, "krbx3.q").into_iter().map(|(a, _)| a).collect();
    got.sort();
    assert_eq!(got, ["\"Int\"", "\"later\""]);
}

/// A goal of a sealed load is not typed again, and holds the types it was asked at: it would miss a
/// rule at a type that takes its argument too, so the later load is refused. The control: a later
/// rule of a relation that no sealed goal calls loads.
///
/// FAILS with `Refiled::chosen_by_sealed` never set: the later load is accepted.
#[test]
fn a_later_rule_that_a_sealed_goal_would_miss_is_refused() {
    let mut kb = load_kb_with(&file(&format!("{P}  rule q(?y: String) :- p(5, ?y)")));
    load::seal_declarations(&mut kb);
    let errs = later_errors(&mut kb, LATER);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert_refused_naming(&errs, &["'krbx3.p'", "'krbx3.q' was loaded earlier"], "a sealed goal");

    let mut kb = load_kb_with(&file(P));
    load::seal_declarations(&mut kb);
    assert_eq!(later_errors(&mut kb, LATER), Vec::<String>::new());
}

/// The stored heads of `krbx3.<relation>` over `body`, each `HeadTypes(…)` and `HeadArgs(…)` as
/// shown, a variable as `?`.
fn heads(body: &str, relation: &str) -> Vec<String> {
    let mut kb = load_kb_with(&file(body));
    let relation = kb.try_resolve_symbol(&format!("krbx3.{relation}")).expect("the relation");
    let ids: Vec<_> = kb.rules_by_functor_iter(relation).collect();
    ids.into_iter()
        .map(|id| {
            let head = kb.typed_head(id).clone();
            stored_shape(&mut kb, &head)
        })
        .collect()
}

/// A term as its functors' last names and its arguments, a variable as `?`.
fn stored_shape(kb: &mut KnowledgeBase, term: &anthill_core::eval::Value) -> String {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    let short = |kb: &KnowledgeBase, s| kb.qualified_name_of(s).rsplit('.').next().unwrap_or_default().to_string();
    match term.head(kb) {
        ViewHead::Var(_) => "?".to_string(),
        ViewHead::Functor {
            functor, pos_arity, ..
        } => {
            let mut args: Vec<String> = Vec::new();
            for i in 0..pos_arity {
                let arg = term.pos_arg(kb, i).expect("in range").to_value();
                args.push(stored_shape(kb, &arg));
            }
            for key in term.named_keys(kb) {
                let arg = term.named_arg(kb, key).expect("listed").to_value();
                args.push(format!("{}: {}", short(kb, key), stored_shape(kb, &arg)));
            }
            let name = short(kb, functor);
            if args.is_empty() { name } else { format!("{name}({})", args.join(", ")) }
        }
        _ => crate::common::show_value(kb, term),
    }
}

/// A CLAUSE'S HEAD IS ONE TERM, with a type for each column (060 §6): what a rule writes, `?` where
/// it writes none, and the type of a fact of a relation whose facts are at several types. A type
/// parameter of the rule in a type is a variable, as it is in the arguments.
#[test]
fn a_head_is_one_term_with_its_column_types() {
    assert_eq!(
        heads("  rule p(?x: Int64, ?y: String) :- true", "p"),
        ["TypedHead(p, HeadTypes(Int64, String), HeadArgs(?, ?))"]
    );
    assert_eq!(
        heads("  rule u(?x, ?y: String) :- true", "u"),
        ["TypedHead(u, HeadTypes(?, String), HeadArgs(?, ?))"]
    );
    assert_eq!(heads("  rule r(?a, ?b) :- true", "r"), ["TypedHead(r, HeadTypes(?, ?), HeadArgs(?, ?))"]);
    assert_eq!(heads("  fact seed(5)", "seed"), ["TypedHead(seed, HeadTypes(?), HeadArgs(5))"]);
    assert_eq!(
        heads("  entity person(name: String, age: Int64)\n  fact person(name: \"ann\", age: 30)", "person"),
        ["TypedHead(person, HeadTypes(String, Int64), HeadArgs(name: \"ann\", age: 30))"]
    );
    assert_eq!(heads("  fact ready", "ready"), ["TypedHead(ready, HeadTypes, HeadArgs)"]);
    assert_eq!(
        heads(TAG, "tag"),
        [
            "TypedHead(tag, HeadTypes(Wrap(T: ?), ?), HeadArgs(?, ?))",
            "TypedHead(tag, HeadTypes(Wrap(T: Int64), ?), HeadArgs(?, ?))"
        ]
    );
    assert_eq!(
        heads("  sort Box[E]\n    entity box(n: Int64, v: E)\n  end\n  fact Box.box(1, true)\n  fact Box.box(2, \"a\")", "Box.box"),
        [
            "TypedHead(box, HeadTypes(Int64, Bool), HeadArgs(n: 1, v: true))",
            "TypedHead(box, HeadTypes(Int64, String), HeadArgs(n: 2, v: \"a\"))"
        ]
    );
}

/// A RULE THAT TAKES THE TYPES OUT OF A RELATION OF FACTS LEAVES A SEALED GOAL AS IT WAS: the facts of
/// `Wrap` are looked up by type until a later load writes a rule for `wrap`, and the sealed goal
/// reaches every head after it. The load stands, as it does over a load that is not sealed, and the
/// answer of the later rule is found.
///
/// FAILS with `Refiled::chosen_by_sealed` set whatever the heads have now: the later load, and every
/// load after it, is refused over the sealed `q`.
#[test]
fn a_later_rule_beside_sealed_facts_of_an_entity_loads() {
    let facts = "  sort Wrap[T]\n    entity wrap(v: T)\n  end\n  fact Wrap.wrap(1)\n  fact Wrap.wrap(\"a\")\n  \
                 rule q(?x: Int64) :- Wrap[Int64].wrap(?x)";
    let later = "namespace krbx3b\n  import krbx3.Wrap.{wrap}\n  rule wrap(v: ?x) :- ?x <=> 7\nend\n";
    for sealed in [false, true] {
        let mut kb = load_kb_with(&file(facts));
        if sealed {
            load::seal_declarations(&mut kb);
        }
        assert_eq!(later_errors(&mut kb, later), Vec::<String>::new(), "sealed: {sealed}");
        let got: Vec<String> = shown_rows(&mut kb, "krbx3.q").into_iter().map(|(a, _)| a).collect();
        assert_eq!(got, ["1", "7"], "sealed: {sealed}");
    }
}

/// THE EQUATIONS OF A PROGRAM ARE NOT THE RULES OF ONE RELATION: the equation of `dbl` writes a type
/// at its right side and that of `one` writes none, and a goal `?k <=> 5` of an earlier load chose
/// among neither. So a later load may write an equation, over a sealed load and over one that is not,
/// and each equation is used: `dbl(4)` is 4 and `one(4)` is 1.
///
/// FAILS with the connective not left out in `rule_head_types`: the later load is refused, over
/// `anthill.prelude.PartialEq.eq`, and over `z` too where the first load is sealed.
#[test]
fn a_later_equation_beside_one_with_a_typed_right_side_loads() {
    let first = "  operation dbl(x: Int64) -> Int64\n  rule dbl(?x: Int64) <=> ?x @[simp]\n  \
                 rule z(?k: Int64) :- ?k <=> 5";
    let later = "namespace krbx3b\n  import anthill.prelude.Int64\n  import krbx3.{dbl}\n  \
                 operation one(x: Int64) -> Int64\n  rule one(?x) <=> 1 @[simp]\n  \
                 rule d(?a: Int64) :- ?a <=> dbl(4)\n  rule o(?a: Int64) :- ?a <=> one(4)\nend\n";
    for sealed in [false, true] {
        let mut kb = load_kb_with(&file(first));
        if sealed {
            load::seal_declarations(&mut kb);
        }
        assert_eq!(later_errors(&mut kb, later), Vec::<String>::new(), "sealed: {sealed}");
        for (rule, answer) in [("krbx3.z", "5"), ("krbx3b.d", "4"), ("krbx3b.o", "1")] {
            let got: Vec<String> = shown_rows(&mut kb, rule).into_iter().map(|(a, _)| a).collect();
            assert_eq!(got, [answer], "{rule}, sealed: {sealed}");
        }
    }
}

/// Values that are typed once the clause types what they read: a call, a dot, a lambda, an `if`.
const LATE: &str = "  import anthill.prelude.Option.{some, none}\n  entity holder(n: Int64)\n  \
    operation five() -> Int64 = 5\n  operation same[T](x: T) -> T = x\n  \
    operation len(x: String) -> Int64 = 1\n  \
    rule one(?x: Int64) :- true\n  rule str(?x: String) :- true\n  rule strs(?l: List[String]) :- true\n  \
    rule fun(?f: (Int64) -> Int64, ?y: String) :- ?y <=> \"of Int\"\n  \
    rule fun(?f: (String) -> Int64, ?y: String) :- ?y <=> \"of String\"\n";

/// THE TYPE OF A CALL, A DOT, A LAMBDA, AN `if` OR A `match` WRITTEN AS THE ARGUMENT CHOOSES THE
/// RULES, as the type of a variable that `<=>` gives it does. BACKED OUT (`settle_copied_positions`
/// not asked in `choose_rules`): each goal is refused, "nothing gives the argument one type".
#[test]
fn an_argument_that_is_typed_late_chooses_the_rules() {
    for (goal, answer) in [
        ("p(five(), ?y)", "\"Int\""),
        ("p(same(\"a\"), ?y)", "\"String\""),
        ("p(1 + 2, ?y)", "\"Int\""),
        ("?h <=> holder(n: 3), p(?h.n, ?y)", "\"Int\""),
        ("p(if true then 1 else 2, ?y)", "\"Int\""),
        ("p(match some(\"b\") case some(v) -> v case none -> \"c\", ?y)", "\"String\""),
        ("fun(lambda (x: Int64) -> x, ?y)", "\"of Int\""),
        ("(p(five(), ?y) | ?y <=> \"Int\")", "\"Int\""),
    ] {
        assert_eq!(rows(&format!("{P}{LATE}  rule q(?y: String) :- {goal}"), "q"), [answer], "{goal}");
    }
    let mut kb = load_kb_with(&file(&format!("{P}{LATE}")));
    for (goal, answers) in [
        ("krbx3.p(krbx3.five(), \"Int\")", 1),
        ("krbx3.p(krbx3.five(), \"String\")", 0),
        ("krbx3.fun(krbx3.len, \"of String\")", 1),
        ("krbx3.fun(krbx3.len, \"of Int\")", 0),
    ] {
        let query = query_pattern_term(&mut kb, goal);
        assert_eq!(kb.resolve_typed(&query, &ResolveConfig::default()).len(), answers, "{goal}");
    }
}

/// AN `if`, A `match` AND A `let` AT A TYPED COLUMN ARE HELD TO ITS TYPE, in a list too, and so is an
/// operation's dotted name in a query. BACKED OUT (`typed_as_a_body_is` holds for a lambda alone): each
/// rule loads, and `str` holds of a number; (the relation's half of `query_function_value_arguments`):
/// the query holds.
#[test]
fn an_expression_of_another_type_is_refused_at_a_typed_column() {
    for goal in [
        "str(if true then 1 else 2)",
        "str(match some(1) case some(v) -> v case none -> 2)",
        "str(let z = 1 z)",
        "strs([\"b\", if true then 1 else 2])",
    ] {
        refused(&format!("{LATE}  rule q(1) :- {goal}"), &["expected String, got Int64"]);
    }
    let fits = "one(if true then 1 else 2), one(let z = 1 z), strs([\"b\", if true then \"c\" else \"d\"])";
    assert_eq!(rows(&format!("{LATE}  rule q(1) :- {fits}"), "q"), ["1"]);
    let mut kb = load_kb_with(&file(&format!("{LATE}  rule ints(?f: (Int64) -> Int64) :- true")));
    assert_refused_naming(&query_pattern_refusals(&mut kb, "krbx3.ints(krbx3.len)"), &["ints._1 (rule-column)"], "len");
}

/// NO RULE APPLIES TO A GOAL UNDER `not` WHOSE ARGUMENT IS SUCH A VALUE OF ANOTHER TYPE, as where it is
/// a literal. BACKED OUT (the goals of `settle_scoped_goals` read again for such an argument): each
/// `not` but the first fails. CONTROL: one whose argument fits fails.
#[test]
fn a_goal_under_not_with_a_late_argument_of_another_type_has_no_rule() {
    for arg in ["1", "five()", "if true then 1 else 2", "?h.n"] {
        let body = format!("{LATE}  rule q(1) :- ?h <=> holder(n: 3), not(str({arg}))\n  rule r(1) :- ?h <=> holder(n: 3), not(one({arg}))");
        assert_eq!(rows(&body, "q"), ["1"], "{arg}");
        assert_eq!(rows(&body, "r"), Vec::<String>::new(), "{arg}");
    }
}
