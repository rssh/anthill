//! A SET LITERAL IN A CONTRACT IS A SET (found while removing the stored operation equations,
//! fixed inline 2026-12-29, "ok" to fixing it without a ticket).
//!
//! A contract is stored as written, and `requires ok({1, 2})` held the marker `SetLiteral(1, 2)`,
//! from which nothing made a set. So no contract over a set literal could be proved, and one that
//! handed the literal to an operation stopped a debug build ("a host call of `ok` passes no
//! instance at its parameter 1"). The same happened to a set a CALL hands over, in an effect's
//! guard, in an equation's guard, in a constraint and in a query.
//!
//! The words `{1, 3}` are no set until a type picks the provider that builds one, and are two sets
//! at two types. So a proof at a call reads the set the typer MADE there of a literal the call
//! hands over, and one the contract writes itself is the set of the place it is written at. What a
//! branch, a match's guard, a contract or an `ensures` says of a set is known in its own words, and
//! of the set it says it of.
//!
//! BACK-OUTS, each measured over this file, 2026-12-30:
//!  * [S] a goal that writes a set literal handed to the search as it is written
//!    (`hands_a_call_a_set_literal` answering no): 16 of the 40 tests fail;
//!  * [A] a set literal the call hands over read as its words (`arg_as_proved` giving the
//!    argument as written): 11 fail; [A] and [S] together: 25;
//!  * [F] a fact known in its own words only (`condition_with_its_sets`, and the twin that
//!    `op_requires_gamma` and `CallSigma::clause_as_facts` give): 4 fail;
//!  * [W] Γ not asked for the goal as it is written (`FlowEnv::holds_as_written`): 11 fail;
//!  * [T] the contract's clause typed after the arguments are put in it, not before
//!    (`CallSigma::goal_typed_at_the_call`): 1 fails;
//!  * [C] a comparison at `Set` left at `Set`'s own member (`compares_at_an_abstract_sort`
//!    answering no): 2 fail;
//!  * [L] a list literal and a construction by position not walked beside the goal's cells and
//!    fields (`walk_call_pairs`): 1 fails;
//!  * [P] `calls_paired` pairing nothing: 8 fail;
//!  * [Q] the query converter leaving `{…}` an application of the marker: 4 fail;
//!  * [J2] a query's variable with no type joined with its siblings at a type of its own
//!    (`untyped_query_variables_join`): 1 fails; [J3] so in a quote alone: 1 fails;
//!  * [Z1] a set literal typed at its parameter's element type where that is too open to build a
//!    set by (`set_literal_expected`): 1 fails; [Z7] the operation's own type parameter read as open: 1
//!    fails;
//!  * [Z2] an element typed with no word of its place in the set (`desugar_set_literal`'s
//!    `element_place`): 1 fails; [Z3] a constructor's slot read as the signature writes it, not at
//!    what the call's bracket or receiver fixes (`one_arg_hint`'s `variant_pt`): 1 fails;
//!    [Z6] read so where they fix a part of it only: 1 fails;
//!  * [G] a call's parameter not read for a set literal handed to it (`visit_type`'s
//!    `has_literal_arg`): 3 fail;
//!  * [H] a construction's field not read for one written in it (`placed_value_field_hints`):
//!    2 fail;
//!  * [V] a tuple not walked, nor paired by its components, nor a query's a tuple node
//!    (`tuple_components`, `pack_at_type`, `type_names_abstract_carrier`): 1 fails;
//!  * [R] a set the call hands over given as the set at every place, a relation's column and an
//!    entity's field too (`CallSigma::clause_at_the_call`): 4 fail;
//!  * [N] `===`, `!==` and `<=>` read as calls of operations (`hands_on`): 1 fails; [O] a goal
//!    under `not` read as an argument of one: 1 fails;
//!  * [B] Γ not asked for a goal with every set in it built (`CallSigma::proves_conjunct`): 1 fails;
//!    [B2] nor for its denial (`conjunct_refuted`): 1 fails;
//!  * [M] a tuple's component with no dictionary refusing the call (`pair_tuple_component`): 1
//!    fails;
//!  * [K] a quote read as any other construction, at each of three places alone: where a clause's
//!    code is typed (`walk_calls_in_occ`), where its values are paired (`pack_calls_under`), and
//!    where a set literal is looked for and put in (`set_literal_under`,
//!    `sets_where_a_call_reads_them`): 1 fails, and 2 at the first;
//!  * [X] a contract's goal typed with the body's own channels (`TypingEnv::for_a_proofs_goal`):
//!    1 fails;
//!  * [Y] the callee's parameter left in the goal for a set with no term (`CallSigma::bind`): 1
//!    fails; [U] its words left out with it: 1 fails;
//!  * [E] a value no load paired reported as an internal error of the evaluator
//!    (`Interpreter::pair_by_own_sort`), as it was: 3 fail, stopping the debug build.

use crate::common::{load_errors_of, load_kb_with, pattern_answer_counts, query_pattern_refusals};
use anthill_core::kb::proof_verify::{verify_proofs, ProofVerdict};

/// A parameter's type and a value written for it. A value at `Set` or at `Stream` is paired with a
/// dictionary where a call runs; the one at `List`, a sort with constructors, is the control.
const PARAMETERS: [(&str, &str); 3] = [
    ("Set[T = Int64]", "{3, 2}"),
    ("Stream[T = Int64]", "[3, 2]"),
    ("List[T = Int64]", "[3, 2]"),
];

/// `body` in a namespace with `hasOne`, whose value is told by the set it is handed: an operation
/// run on anything but a set of its own elements answers nothing.
fn program(body: &str) -> String {
    format!(
        "namespace test.setlit\n  import anthill.prelude.{{Bool, HashSet, Int64, List, Option, Set, Stream}}\n  \
         import anthill.prelude.PartialEq.{{eq, neq}}\n  \
         operation hasOne(s: Set[T = Int64]) -> Bool = Set.contains(s, 1)\n{body}\nend\n"
    )
}

fn loads(body: &str) {
    load_kb_with(&program(body));
}

/// `body` is refused at the call, saying that `clause` is not satisfied, and for nothing else.
fn unsatisfied(body: &str, clause: &str) {
    let errs = load_errors_of(&program(body));
    assert!(
        errs.len() == 1 && errs[0].contains("unsatisfied precondition") && errs[0].contains(clause),
        "`{clause}` is unsatisfied; got {errs:?}"
    );
}

/// A precondition over a set literal is decided by the set: one that holds is met, one that does
/// not is refused at the call. The literal is handed to an operation at `Set` and at `HashSet`, to
/// a member of `Set`, and holds a parameter of the operation.
///
/// Fails under [S].
#[test]
fn a_precondition_over_a_set_literal_is_decided_by_the_set() {
    loads("  operation g(n: Int64) -> Int64 requires hasOne({1, 2}) = n\n  operation c() -> Int64 = g(5)");
    unsatisfied(
        "  operation g(n: Int64) -> Int64 requires hasOne({3, 2}) = n\n  operation c() -> Int64 = g(5)",
        "hasOne(SetLiteral(3, 2))",
    );
    loads("  operation g(n: Int64) -> Int64 requires hasOne({n, 2}) = n\n  operation c() -> Int64 = g(1)");
    unsatisfied(
        "  operation g(n: Int64) -> Int64 requires hasOne({n, 2}) = n\n  operation c() -> Int64 = g(5)",
        "hasOne(SetLiteral(5, 2))",
    );
    loads(
        "  operation own(s: HashSet[T = Int64]) -> Bool = HashSet.contains(s, 1)\n  \
         operation g(n: Int64) -> Int64 requires own({1, 2}) = n\n  operation c() -> Int64 = g(5)",
    );
    loads("  operation g(n: Int64) -> Int64 requires Set.contains({1, 2, 3}, n) = n\n  operation c() -> Int64 = g(2)");
    unsatisfied(
        "  operation g(n: Int64) -> Int64 requires Set.contains({1, 2, 3}, n) = n\n  operation c() -> Int64 = g(7)",
        "contains(SetLiteral(1, 2, 3), 7)",
    );
}

/// Held in the data an operation is handed, the literal is a set too.
///
/// Fails under [S].
#[test]
fn a_set_literal_inside_an_argument_is_a_set() {
    let g = |lit: &str| {
        format!(
            "  import anthill.prelude.Option.{{some, none}}\n  \
             operation inner(s: Option[T = Set[T = Int64]]) -> Bool = match s\n    \
             case some(v) -> hasOne(v)\n    case none() -> false\n  \
             operation g(n: Int64) -> Int64 requires inner(some({lit})) = n\n  operation c() -> Int64 = g(5)"
        )
    };
    loads(&g("{1, 2}"));
    unsatisfied(&g("{3, 2}"), "inner(some(value: SetLiteral(3, 2)))");
}

/// Beside another goal and under `not`, as alone.
///
/// Fails under [S].
#[test]
fn a_set_literal_stands_in_a_conjunction_and_under_a_negation() {
    loads("  operation g(n: Int64) -> Int64 requires hasOne({1, 2}), neq(n, 0) = n\n  operation c() -> Int64 = g(5)");
    loads("  operation g(n: Int64) -> Int64 requires not(hasOne({3, 2})) = n\n  operation c() -> Int64 = g(5)");
    unsatisfied(
        "  operation g(n: Int64) -> Int64 requires not(hasOne({1, 2})) = n\n  operation c() -> Int64 = g(5)",
        "not(hasOne(SetLiteral(1, 2)))",
    );
}

/// A set the CALL hands over is the set the contract speaks of.
///
/// Fails under [A] and [S] together: read as its words, it is a literal the goal writes, and [S]
/// alone does not reach it.
#[test]
fn a_precondition_reads_the_set_the_call_hands_over() {
    let needs_one = "  operation g(s: Set[T = Int64]) -> Int64 requires hasOne(s) = 1\n";
    loads(&format!(
        "{needs_one}  operation c() -> Int64 = g({{1, 2}})"
    ));
    unsatisfied(
        &format!("{needs_one}  operation c() -> Int64 = g({{3, 2}})"),
        "hasOne(SetLiteral(3, 2))",
    );
}

/// Two sets are compared by what they hold, not by how they are written, by `eq` and by `neq`.
///
/// Fails under [S], [A] and [C]: the two that hold are refused.
#[test]
fn a_precondition_compares_sets_as_sets() {
    let same = "  operation g(s: Set[T = Int64]) -> Int64 requires eq(s, {1, 2}) = 1\n";
    loads(&format!("{same}  operation c() -> Int64 = g({{2, 1}})"));
    unsatisfied(
        &format!("{same}  operation c() -> Int64 = g({{2, 3}})"),
        "eq(SetLiteral(2, 3), SetLiteral(1, 2))",
    );
    let other = "  operation g(s: Set[T = Int64]) -> Int64 requires neq(s, {1, 2}) = 1\n";
    loads(&format!("{other}  operation c() -> Int64 = g({{2, 3}})"));
    unsatisfied(
        &format!("{other}  operation c() -> Int64 = g({{2, 1}})"),
        "neq(SetLiteral(2, 1), SetLiteral(1, 2))",
    );
}

/// An effect's guard over a set literal: the effect is dropped where the guard is refuted, and is
/// the caller's to declare where it holds.
///
/// Fails under [S].
#[test]
fn a_guard_over_a_set_literal_decides_its_effect() {
    let g = |lit: &str| {
        format!(
            "  entity Boom\n  operation g(n: Int64) -> Int64 effects {{Error[T = Boom] :- hasOne({lit})}} = n\n  \
             operation c() -> Int64 = g(5)"
        )
    };
    loads(&g("{3, 2}"));
    let errs = load_errors_of(&program(&g("{1, 2}")));
    assert!(
        errs.len() == 1 && errs[0].contains("undeclared effect: Error[T = Boom]"),
        "the guard holds, so the effect is there; got {errs:?}"
    );
}

/// A postcondition over a set literal is proved from the set, and one that does not hold is not.
///
/// Fails under [S] and [P].
#[test]
fn a_postcondition_over_a_set_literal_is_proved() {
    let verdict = |lit: &str| {
        let mut kb = load_kb_with(&program(&format!(
            "  operation g(n: Int64) -> Int64 ensures hasOne({lit}) = n\n  proof g.ensures by derivation end"
        )));
        let report = verify_proofs(&mut kb);
        let row = report.iter().find(|r| r.rule_qn.ends_with("g.ensures"));
        row.expect("the contract's proof is reported")
            .verdict
            .clone()
    };
    assert_eq!(verdict("{1, 2}"), ProofVerdict::Discharged);
    assert!(
        matches!(verdict("{3, 2}"), ProofVerdict::Failed { .. }),
        "`hasOne({{3, 2}})` does not hold: {:?}",
        verdict("{3, 2}")
    );
}

/// WHAT IS SAID IN THE SAME WORDS IS KNOWN. A caller whose own `requires`, or whose branch, is the
/// callee's word for word meets it, though the goal is false of the values and could not be
/// proved: a fact is kept as written, and is asked for so. Over a `Stream`, whose list the goal at
/// the call pairs with a dictionary the fact has not, it was refused.
///
/// Fails under [W].
#[test]
fn a_contract_said_in_the_same_words_is_met() {
    for (param, lit) in PARAMETERS {
        let g = format!(
            "  operation never(s: {param}) -> Bool = false\n  \
             operation g(n: Int64) -> Int64 requires never({lit}) = n\n"
        );
        loads(&format!(
            "{g}  operation c(n: Int64) -> Int64 requires never({lit}) = g(n)"
        ));
        loads(&format!(
            "{g}  operation c(n: Int64) -> Int64 = if never({lit}) then g(n) else 0"
        ));
        unsatisfied(
            &format!("{g}  operation c(n: Int64) -> Int64 = g(n)"),
            "never(",
        );
    }
}

/// The same for an effect's guard: the branch that denies it in the same words drops the effect,
/// though the guard is true of the values. With no branch the effect is the caller's to declare.
///
/// Fails under [W].
#[test]
fn a_guard_denied_in_the_same_words_drops_its_effect() {
    for (param, lit) in PARAMETERS {
        let g = format!(
            "  entity Boom\n  operation always(s: {param}) -> Bool = true\n  \
             operation g(n: Int64) -> Int64 effects {{Error[T = Boom] :- always({lit})}} = n\n"
        );
        loads(&format!(
            "{g}  operation c(n: Int64) -> Int64 = if always({lit}) then 0 else g(n)"
        ));
        let errs = load_errors_of(&program(&format!(
            "{g}  operation c(n: Int64) -> Int64 = g(n)"
        )));
        assert!(
            errs.len() == 1 && errs[0].contains("undeclared effect: Error[T = Boom]"),
            "nothing denies the guard over `{param}`; got {errs:?}"
        );
    }
}

/// THE RESULT OF A CALL AT `Set` HANDED ON is paired with no dictionary, in a rule's body as in a
/// contract (WI-20261130-VB19N, whose row this is to change): the goal is undecided and says so,
/// the precondition is not met, and nothing stops the build.
///
/// Fails under [E], each row: the program stops the debug build.
#[test]
fn a_calls_result_handed_on_is_undecided_and_stops_nothing() {
    let handed_on = "hasOne(Set.insert({5}, 1))";
    unsatisfied(
        &format!(
            "  operation g(n: Int64) -> Int64 requires {handed_on} = n\n  operation c() -> Int64 = g(5)"
        ),
        "hasOne(insert(SetLiteral(5), 1))",
    );
    let mut kb = load_kb_with(&program(&format!("  rule r(1) :- {handed_on}")));
    assert_eq!(
        pattern_answer_counts(&mut kb, "test.setlit.r(?x)"),
        (0, 1),
        "one answer, conditional"
    );
    let query = "test.setlit.hasOne(anthill.prelude.Set.insert({5}, 1))";
    assert_eq!(
        pattern_answer_counts(&mut kb, query),
        (0, 1),
        "one answer, conditional"
    );
}

/// An element that is the caller's parameter leaves the goal undecided, which refuses the call
/// and stops nothing; the branch that says it in the same words allows it.
///
/// Fails under [W], the branch.
#[test]
fn an_element_the_caller_binds_is_not_decided() {
    let g = "  operation g(n: Int64) -> Int64 requires hasOne({n, 2}) = n\n";
    unsatisfied(
        &format!("{g}  operation c(m: Int64) -> Int64 = g(m)"),
        "hasOne(SetLiteral(m, 2))",
    );
    loads(&format!(
        "{g}  operation c(m: Int64) -> Int64 = if hasOne({{m, 2}}) then g(m) else 0"
    ));
}

/// The guard of an equation that rewrites is a goal too: the equation fires where the set it
/// writes satisfies it.
///
/// Fails under [P].
#[test]
fn an_equations_guard_reads_a_set_literal() {
    for (lit, answers) in [("{?n, 2}", 1), ("{3, 2}", 0)] {
        let mut kb = load_kb_with(&program(&format!(
            "  operation tw(n: Int64) -> Int64\n  rule twOne: tw(?n) = 5 :- hasOne({lit}) @[simp]\n  \
             rule r(?x: Int64) :- ?x <=> tw(1), ?x = 5"
        )));
        let (definite, _) = pattern_answer_counts(&mut kb, "test.setlit.r(?x)");
        assert_eq!(
            definite, answers,
            "`tw(1)` is 5 exactly where `hasOne({lit})` holds"
        );
    }
}

/// A constraint over a set literal is checked at load against the set: one that holds loads, one
/// that does not refuses the program.
///
/// Fails under [P].
#[test]
fn a_constraint_reads_a_set_literal() {
    let body = |lit: &str| {
        format!(
            "  entity kept(n: Int64)\n  fact kept(n: 1)\n  \
             constraint holdsOne: forall ?n: kept(n: ?n) -: hasOne({lit})"
        )
    };
    loads(&body("{?n, 2}"));
    let errs = load_errors_of(&program(&body("{3, 2}")));
    assert!(
        errs.len() == 1 && errs[0].contains("integrity constraint 'holdsOne' is violated"),
        "`hasOne({{3, 2}})` does not hold; got {errs:?}"
    );
}

/// A query's set literal is a set, at the top, under `not`, in a comparison and with the result
/// column written.
///
/// Fails under [Q] and [P].
#[test]
fn a_query_reads_a_set_literal() {
    let mut kb = load_kb_with(&program(""));
    for (query, answers) in [
        ("test.setlit.hasOne({1, 2})", 1),
        ("test.setlit.hasOne({3, 2})", 0),
        ("not(test.setlit.hasOne({3, 2}))", 1),
        ("test.setlit.hasOne({1, 2}, ?r)", 1),
        ("{1, 2} = {2, 1}", 1),
        ("{1, 2} = {2, 3}", 0),
    ] {
        assert_eq!(
            pattern_answer_counts(&mut kb, query),
            (answers, answers),
            "`{query}`"
        );
    }
}

/// A query's set literal holds a variable as a rule's does: the call waits for its value, and the
/// other elements say what the elements are where the parameter, an operation's own `A`, does not.
/// A literal of variables alone says nothing, and is refused in both; so are two elements of two
/// types. A literal in a quote is no set, and is matched as it is written.
///
/// Fails under [J2]: `any({?y, 2})` and `any({2, ?y})` were refused, "expected ?y, got Int64"; the
/// quote alone under [J3]. And under [Q], [P].
#[test]
fn a_querys_set_literal_holds_a_variable_as_a_rules_does() {
    let any = "  operation any[A](s: Set[T = A]) -> Bool = true\n";
    let mut kb = load_kb_with(&program(&format!(
        "{any}  import anthill.reflect.{{Term, quoted}}\n  entity note(t: Term)\n  \
         fact note(t: quoted(term: any({{1, 2}})))\n  rule waits(?y: Int64) :- any({{?y, 2}})\n  rule told(?y: Int64) :- ?y <=> 1, any({{?y, 2}})"
    )));
    for (query, answers) in [
        ("anthill.reflect.SortDomainFill[anthill.prelude.Int64].fill(?y) & test.setlit.hasOne({?y, 2})", (0, 1)),
        ("anthill.reflect.SortDomainFill[anthill.prelude.Int64].fill(?y) & test.setlit.any({?y, 2})", (0, 1)),
        ("anthill.reflect.SortDomainFill[anthill.prelude.Int64].fill(?y) & test.setlit.any({2, ?y})", (0, 1)),
        ("test.setlit.any({1, 2})", (1, 1)),
        ("anthill.reflect.SortDomainFill[anthill.prelude.Int64].fill(?y) & test.setlit.any({[?y], [2]})", (0, 1)),
        ("test.setlit.waits(?y)", (0, 1)),
        ("test.setlit.told(?y)", (1, 1)),
        (
            "test.setlit.note(t: anthill.reflect.quoted(term: test.setlit.any({?y, 2})))",
            (1, 1),
        ),
        (
            "test.setlit.note(t: anthill.reflect.quoted(term: test.setlit.any({?y, 3})))",
            (0, 0),
        ),
    ] {
        assert_eq!(pattern_answer_counts(&mut kb, query), answers, "`{query}`");
    }
    for (query, says) in [
        ("test.setlit.any({?y})", "element type nothing here fixes"),
        (
            "test.setlit.any({?y, 2, \"a\"})",
            "expected Int64, got String",
        ),
    ] {
        let errs = query_pattern_refusals(&mut kb, query);
        assert!(
            errs.len() == 1 && errs[0].contains(says),
            "`{query}`: {errs:?}"
        );
    }
    let errs = load_errors_of(&program(&format!("{any}  rule waits(?y) :- any({{?y}})")));
    assert!(
        errs.len() == 1 && errs[0].contains("element type nothing here fixes"),
        "the rule: {errs:?}"
    );
}

/// `query` over `body` has one answer, and it is certain.
fn holds(body: &str, query: &str) {
    let mut kb = load_kb_with(&program(body));
    let query = format!("test.setlit.{query}");
    assert_eq!(pattern_answer_counts(&mut kb, &query), (1, 1), "`{query}`");
}

/// `body` is refused with one error, which says `says`.
fn refused(body: &str, says: &str) {
    let errs = load_errors_of(&program(body));
    assert!(
        errs.len() == 1 && errs[0].contains(says),
        "`{says}`: {errs:?}"
    );
}

/// Where the parameter's type leaves open what the elements are, an `A` its call is yet to fix
/// held in a tuple, the elements say it, in either order: in a rule, an operation, a contract and
/// a query. What an element holds, a list or labels in an order of its own, is typed as it is
/// written. Elements of two types are refused, and so is a set of no such tuples. A type parameter
/// of the operation the literal is written in is open to nothing: the place says it.
///
/// Fails under [Z7], "a set literal whose element type nothing here fixes" and "got HashSet[T = (_1:
/// ?B, _2: red)]"; and under [Z1]: the rule, the operation and the query were refused, "no provider of `Set` to
/// build it". `main` refused the operation alone, and stopped a debug build at the contract. And
/// under [S], [P] and [Q].
#[test]
fn the_elements_say_what_the_parameters_type_leaves_open() {
    let pairs = "  operation pairs[A](s: Set[T = (A, Int64)], n: Int64) -> Bool = \
                 eq(List.length(Set.elements(s)), n)\n  \
                 operation lists[A](s: Set[T = List[T = (A, Int64)]]) -> Bool = true\n  \
                 operation named[A](s: Set[T = (a: A, b: Int64)]) -> Bool = true\n  \
                 enum Colour\n    entity red(v: Int64)\n    entity blue(v: Int64)\n  end\n";
    let two = "pairs({(1, 1), (2, 3), (1, 1)}, 2)";
    holds(pairs, two);
    for (goal, query) in [
        ("  rule k(1) :- ", "k(1)"),
        ("  operation k() -> Bool = ", "k()"),
    ] {
        for call in [
            two,
            "lists({[(1, 1)]})",
            "named({(a: 1, b: 2), (b: 2, a: 1)})",
        ] {
            holds(&format!("{pairs}{goal}{call}"), query);
        }
        refused(
            &format!("{pairs}{goal}pairs({{(1, 1), (\"a\", 3)}}, 2)"),
            "expected (_1: Int64, _2: Int64), got (_1: String, _2: Int64)",
        );
        refused(
            &format!("{pairs}{goal}pairs({{(1, \"a\")}}, 1)"),
            "expected Set[T = (_1: Int64, _2: Int64)], got HashSet[T = (_1: Int64, _2: String)]",
        );
    }
    let needs = |goal: &str| {
        format!("{pairs}  operation g(n: Int64) -> Int64 requires {goal} = n\n  operation c() -> Int64 = g(5)")
    };
    loads(&needs(two));
    unsatisfied(
        &needs("pairs({(1, 1), (2, 3)}, 1)"),
        "pairs(SetLiteral((1, 1), (2, 3)), 1)",
    );
    for elements in ["(r, 1), (c, 2)", "(c, 1), (r, 2)"] {
        loads(&format!(
            "{pairs}  operation k(r: Colour.red, c: Colour) -> Bool = pairs({{{elements}}}, 2)"
        ));
    }
    for (elements, n) in [
        ("", 0),
        ("(x, red(v: 1)), (x, blue(v: 1))", 2),
        ("(x, r)", 1),
    ] {
        holds(
            &format!(
                "{pairs}  import anthill.prelude.Hash\n  \
                 operation own[B](x: B, r: Colour.red, n: Int64) -> Bool requires Hash[T = B] =\n    \
                 let s: HashSet[T = (B, Colour)] = {{{elements}}}\n    \
                 eq(List.length(HashSet.elements(s)), n)\n  \
                 operation k() -> Bool = own(7, red(v: 1), {n})"
            ),
            "k()",
        );
    }
}

/// A set literal at a set of one variant holds that variant, as a list literal does: written for a
/// parameter, in a rule, an operation and an annotated `let`. So does an insertion, and a call that writes its bracket. An element of
/// another variant is refused.
///
/// A bracket that fixes a part of a slot says nothing of the slot's variant: an `if` in a tuple is
/// not held to what the call is yet to fix.
///
/// Fails under [Z2] and [Z3]: "expected red, got Colour", as `main` refused it. And under
/// [G]; the `if` alone under [Z6], "expected Duo[P = red, Q =
/// ?B]".
#[test]
fn a_set_literal_of_a_variant_holds_that_variant() {
    let reds = "  enum Colour\n    entity red(v: Int64)\n    entity blue(v: Int64)\n  end\n  \
                operation reds(s: Set[T = Colour.red], n: Int64) -> Bool = \
                eq(List.length(Set.elements(s)), n)\n  \
                operation one[A](x: A) -> Bool = true\n";
    for goal in ["  rule k(1) :- ", "  operation k() -> Bool = "] {
        let query = if goal.contains("rule") { "k(1)" } else { "k()" };
        holds(
            &format!("{reds}{goal}reds({{red(v: 1), red(v: 2)}}, 2)"),
            query,
        );
        refused(
            &format!("{reds}{goal}reds({{red(v: 1), blue(v: 2)}}, 2)"),
            "expected red, got blue",
        );
    }
    holds(
        &format!(
            "{reds}  operation k() -> Bool = let s: Set[T = Colour.red] = {{red(v: 1)}}\n    reds(s, 1)"
        ),
        "k()",
    );
    holds(
        &format!(
            "{reds}  operation k() -> Bool = \
             reds(HashSet[T = Colour.red].insert(HashSet[T = Colour.red].empty(), red(v: 1)), 1)"
        ),
        "k()",
    );
    holds(
        &format!("{reds}  operation k() -> Bool = one[A = Colour.red](red(v: 1))"),
        "k()",
    );
    refused(
        &format!("{reds}  operation k() -> Bool = one[A = Colour.red](blue(v: 1))"),
        "expected red, got blue",
    );
    let duo = "  sort Duo\n    sort P = ?\n    sort Q = ?\n    entity duo(p: P, q: Q)\n  end\n  \
               operation half[A, B](x: (Duo[P = A, Q = B], Int64), y: B) -> B = y\n";
    loads(&format!(
        "{reds}{duo}  operation k(c: Bool, p: Duo[P = Colour.red, Q = Int64]) -> Int64 = \
         half[A = Colour.red]((if c then p else p, 1), 3)"
    ));
}

/// A second provider of `Set` whose sets differ from the default's where one can see it: a
/// `SortedSet` by `Descending` gives the largest element first, a `HashSet` the first written.
/// `firstIs` reads that first element, and `DESC` is the type.
const DESCENDING: &str = "  import anthill.prelude.{Ord, SortedSet}
  import anthill.prelude.List.{cons, nil}
  sort Descending
    provides Ord[T = Int64]
    operation compare(a: Int64, b: Int64) -> Int64 = b - a
  end
  operation firstIs(s: Set[T = Int64], n: Int64) -> Bool = match Set.elements(s)
    case cons(h, _) -> eq(h, n)
    case nil() -> false
";
const DESC: &str = "SortedSet[T = Int64, O = Descending]";

fn loads_by(body: &str) {
    loads(&format!("{DESCENDING}{body}"));
}

fn unsatisfied_by(body: &str, clause: &str) {
    unsatisfied(&format!("{DESCENDING}{body}"), clause);
}

/// `body` is refused with `Boom` undeclared, or declared under a guard that does not hold there,
/// and for nothing else.
fn boom_escapes_by(body: &str) {
    let errs = load_errors_of(&program(&format!("{DESCENDING}  entity Boom\n{body}")));
    assert!(
        errs.len() == 1 && errs[0].contains("Error[T = Boom]"),
        "`Boom` is the caller's; got {errs:?}"
    );
}

/// THE SET A CALL HANDS OVER IS THE ONE THE CALL MAKES: `{1, 3}` written for a parameter at a
/// `SortedSet` by `Descending` starts with 3, and a contract that says it starts with 1 is not met.
/// At `Set` the same text is a `HashSet`, which starts with 1.
///
/// Fails under [A].
#[test]
fn a_set_handed_over_is_the_one_the_parameters_type_makes() {
    let g = |ty: &str, first: i64| {
        format!(
            "  operation g(s: {ty}) -> Int64 requires firstIs(s, {first}) = 1\n  \
             operation c() -> Int64 = g({{1, 3}})"
        )
    };
    loads_by(&g(DESC, 3));
    unsatisfied_by(&g(DESC, 1), "firstIs(SetLiteral(1, 3), 1)");
    loads_by(&g("Set[T = Int64]", 1));
    unsatisfied_by(&g("Set[T = Int64]", 3), "firstIs(SetLiteral(1, 3), 3)");
}

/// The same for an effect's guard.
///
/// Fails under [A].
#[test]
fn a_guard_reads_the_set_the_parameters_type_makes() {
    let g = |first: i64| {
        format!(
            "  operation g(s: {DESC}) -> Int64 effects {{Error[T = Boom] :- firstIs(s, {first})}} = 1\n  \
             operation c() -> Int64 = g({{1, 3}})"
        )
    };
    loads_by(&format!("  entity Boom\n{}", g(1)));
    boom_escapes_by(&g(3));
}

/// A literal the contract writes itself is the set of the place it is written at, and two copies of
/// one text at two types are two sets.
///
/// Fails under [S] and [A].
#[test]
fn a_contracts_own_set_literal_is_the_one_its_place_makes() {
    let own = |n: i64| {
        format!(
            "  operation byOrder(s: {DESC}, n: Int64) -> Bool = firstIs(s, n)\n  \
             operation g(n: Int64) -> Int64 requires byOrder({{1, 3}}, n) = n\n  operation c() -> Int64 = g({n})"
        )
    };
    loads_by(&own(3));
    unsatisfied_by(&own(1), "byOrder(SetLiteral(1, 3), 1)");
    let two = |second: &str| {
        format!(
            "  operation starts(a: Set[T = Int64], b: Set[T = Int64]) -> Bool = match Set.elements(a)\n    \
             case cons(h, _) -> firstIs(b, h)\n    case nil() -> false\n  \
             operation g(a: {DESC}, b: {second}) -> Int64 requires starts(a, b) = 1\n  \
             operation c() -> Int64 = g({{1, 3}}, {{1, 3}})"
        )
    };
    loads_by(&two(DESC));
    unsatisfied_by(
        &two("Set[T = Int64]"),
        "starts(SetLiteral(1, 3), SetLiteral(1, 3))",
    );
}

/// A FACT IS OF THE SET IT WAS SAID OF. A branch that says `firstIs({n, 3}, 1)` says it of a
/// `HashSet`; the same words handed to a parameter at `Descending` are another set, and the
/// precondition is not met, though word for word it is the branch's. It was, and a call that
/// breaks its callee's contract loaded.
///
/// Fails under [A], the refusals; under [W] and [F], the branch that is of the same set.
#[test]
fn the_same_words_at_another_type_are_not_a_known_fact() {
    let g = |ty: &str| {
        format!(
            "  operation g(s: {ty}) -> Int64 requires firstIs(s, 1) = 1\n  \
             operation c(n: Int64) -> Int64 = if firstIs({{n, 3}}, 1) then g({{n, 3}}) else 0"
        )
    };
    loads_by(&g("Set[T = Int64]"));
    unsatisfied_by(&g(DESC), "firstIs(SetLiteral(n, 3), 1)");
    unsatisfied_by(
        &format!(
            "  operation g(s: {DESC}) -> Int64 requires firstIs(s, 1) = 1\n  \
             operation c() -> Int64 = if firstIs({{1, 3}}, 1) then g({{1, 3}}) else 0"
        ),
        "firstIs(SetLiteral(1, 3), 1)",
    );
}

/// The same for a guarded effect declared under the callee's own words, at a call of an operation
/// and of a function value.
///
/// Fails under [A], the refusals; under [S] and [W], the row that is of the same set.
#[test]
fn a_guarded_row_is_of_the_set_it_was_said_of() {
    let g = |ty: &str| {
        format!(
            "  operation g(s: {ty}) -> Int64 effects {{Error[T = Boom] :- firstIs(s, 1)}} = 1\n  \
             operation c(k: Int64) -> Int64 effects {{Error[T = Boom] :- firstIs({{k, 3}}, 1)}} = g({{k, 3}})"
        )
    };
    let f = |ty: &str| {
        format!(
            "  operation c(f: (s: {ty}) -> Int64 @ {{Error[T = Boom] :- firstIs(s, 1)}}, k: Int64) -> Int64 \
             effects {{Error[T = Boom] :- firstIs({{k, 3}}, 1)}} = f({{k, 3}})"
        )
    };
    for body in [&g as &dyn Fn(&str) -> String, &f] {
        loads_by(&format!("  entity Boom\n{}", body("Set[T = Int64]")));
        boom_escapes_by(&body(DESC));
    }
}

/// WHAT THE CALLER KNOWS OF A SET, OVER ITS OWN NAMES, IT KNOWS OF THE SET IT HANDS OVER, wherever
/// it says it: a branch, its contract, a match's guard, an `ensures` of an operation it called. The
/// goal is over a parameter of the caller and could not be proved.
///
/// Fails under [S], [A], [F] and [W].
#[test]
fn what_is_known_of_a_set_is_known_where_it_is_handed_over() {
    let g = "  operation g(s: Set[T = Int64]) -> Int64 requires hasOne(s) = 1\n";
    let known = [
        "  operation c(n: Int64) -> Int64 = if hasOne({n}) then g({n}) else 0",
        "  operation c(n: Int64) -> Int64 requires hasOne({n}) = g({n})",
        "  operation c(n: Int64) -> Int64 = match n\n    case k | hasOne({k}) -> g({k})\n    case _ -> 0",
        "  operation mk(s: Set[T = Int64]) -> Int64 ensures hasOne(s) = 1\n  \
         operation c(n: Int64) -> Int64 = {\n    let a = mk({n})\n    g({n})\n  }",
        "  operation mk(k: Int64) -> Int64 ensures hasOne({k}) = 1\n  \
         operation c(n: Int64) -> Int64 = {\n    let a = mk(n)\n    g({n})\n  }",
    ];
    for c in known {
        loads(&format!("{g}{c}"));
    }
    unsatisfied(
        &format!("{g}  operation c(n: Int64) -> Int64 = g({{n}})"),
        "hasOne(SetLiteral(n))",
    );
    unsatisfied(
        &format!("{g}  operation c(n: Int64) -> Int64 = if hasOne({{n}}) then g({{n, n}}) else 0"),
        "hasOne(SetLiteral(n, n))",
    );
}

/// The branch that denies a guard of the set handed over drops the effect; the one that states it
/// does not.
///
/// Fails under [F] and [W].
#[test]
fn a_branch_denies_a_guard_of_the_set_handed_over() {
    let g =
        "  operation g(s: Set[T = Int64]) -> Int64 effects {Error[T = Boom] :- hasOne(s)} = 1\n";
    loads_by(&format!("  entity Boom\n{g}  operation c(n: Int64) -> Int64 = if hasOne({{n}}) then 0 else g({{n}})"));
    boom_escapes_by(&format!(
        "{g}  operation c(n: Int64) -> Int64 = if hasOne({{n}}) then g({{n}}) else 0"
    ));
}

/// An empty list beside a set literal keeps the type its place gives it.
///
/// Fails under [S] and [T].
#[test]
fn an_empty_list_stands_beside_a_set_literal() {
    let g = |lit: &str| {
        format!(
            "  operation both(xs: Stream[T = Int64], s: Set[T = Int64]) -> Bool = hasOne(s)\n  \
             operation g(xs: Stream[T = Int64], n: Int64) -> Int64 requires both(xs, {lit}) = n\n  \
             operation c() -> Int64 = g([], 3)"
        )
    };
    loads(&g("{1, 2}"));
    unsatisfied(&g("{3, 2}"), "both(nil, SetLiteral(3, 2))");
}

/// A set inside a list or an option the call hands over is the one the call makes too.
///
/// Fails under [L].
#[test]
fn a_set_inside_the_data_handed_over_is_the_one_the_call_makes() {
    let list = |ty: &str, first: i64| {
        format!(
            "  operation firstOf(xs: List[T = {ty}]) -> Bool = match xs\n    \
             case cons(h, _) -> firstIs(h, {first})\n    case nil() -> false\n  \
             operation g(xs: List[T = {ty}]) -> Int64 requires firstOf(xs) = 1\n  \
             operation c() -> Int64 = g([{{1, 3}}])"
        )
    };
    loads_by(&list(DESC, 3));
    unsatisfied_by(&list(DESC, 1), "firstOf([SetLiteral(1, 3)])");
    loads_by(&list("Set[T = Int64]", 1));
    unsatisfied_by(&list("Set[T = Int64]", 3), "firstOf([SetLiteral(1, 3)])");
    let option = |first: i64| {
        format!(
            "  import anthill.prelude.Option.{{some, none}}\n  \
             operation firstOf(o: Option[T = Set[T = Int64]]) -> Bool = match o\n    \
             case some(h) -> firstIs(h, {first})\n    case none() -> false\n  \
             operation g(o: Option[T = Set[T = Int64]]) -> Int64 requires firstOf(o) = 1\n  \
             operation c() -> Int64 = g(some({{1, 3}}))"
        )
    };
    loads_by(&option(1));
    unsatisfied_by(&option(3), "firstOf(some(value: SetLiteral(1, 3)))");
}

/// Two parameters at `Set` are compared as sets where the call hands over a set for each, with no
/// literal in the contract: the comparison's member is the provider's, known at the call. Written
/// as constructions too, as the last row has it: it is no matter of literals.
///
/// Fails under [C].
#[test]
fn a_precondition_compares_two_sets_handed_over() {
    let g = |op: &str, second: &str| {
        format!(
            "  operation g(s: Set[T = Int64], t: Set[T = Int64]) -> Int64 requires {op}(s, t) = 1\n  \
             operation c() -> Int64 = g({{2, 1}}, {second})"
        )
    };
    loads(&g("eq", "{1, 2}"));
    unsatisfied(&g("eq", "{1, 3}"), "eq(SetLiteral(2, 1), SetLiteral(1, 3))");
    loads(&g("neq", "{1, 3}"));
    unsatisfied(
        &g("neq", "{1, 2}"),
        "neq(SetLiteral(2, 1), SetLiteral(1, 2))",
    );
    loads(
        "  operation g(s: Set[T = Int64], t: Set[T = Int64]) -> Int64 requires eq(s, t) = 1\n  \
         operation c() -> Int64 = g(HashSet.insert(HashSet.insert(HashSet.empty[T = Int64](), 1), 2), \
         HashSet.insert(HashSet.insert(HashSet.empty[T = Int64](), 2), 1))",
    );
}

/// THE EMPTY SET LITERAL is the set of no element at its place's type, which alone says of what it
/// is empty: in a contract, a guard and a caller's contract, held in an option and in an entity,
/// in a rule's body, an equation's guard and a constraint.
///
/// Fails under [S] and [P]; under [G], each literal handed to a call; under [H], the one in an
/// option and the one in an entity.
#[test]
fn an_empty_set_literal_is_the_empty_set_of_its_place() {
    let g = "  operation c() -> Int64 = g(5)";
    loads(&format!(
        "  operation g(n: Int64) -> Int64 requires not(hasOne({{}})) = n\n{g}"
    ));
    unsatisfied(
        &format!("  operation g(n: Int64) -> Int64 requires hasOne({{}}) = n\n{g}"),
        "hasOne(SetLiteral)",
    );
    let guarded = |guard: &str| {
        format!("  operation g(n: Int64) -> Int64 effects {{Error[T = Boom] :- {guard}}} = n\n{g}")
    };
    loads_by(&format!("  entity Boom\n{}", guarded("hasOne({})")));
    boom_escapes_by(&guarded("not(hasOne({}))"));
    loads(
        "  operation g(s: Set[T = Int64]) -> Int64 requires not(hasOne(s)) = 1\n  \
         operation c() -> Int64 requires not(hasOne({})) = g({})",
    );
    let held = |goal: &str| {
        format!(
            "  import anthill.prelude.Option.{{some, none}}\n  entity box(s: Set[T = Int64])\n  \
             operation inOption(o: Option[T = Set[T = Int64]]) -> Bool = match o\n    \
             case some(h) -> hasOne(h)\n    case none() -> true\n  \
             operation inBox(b: box) -> Bool = true\n  \
             operation g(n: Int64) -> Int64 requires {goal} = n\n{g}"
        )
    };
    loads(&held("not(inOption(some({})))"));
    unsatisfied(
        &held("inOption(some({}))"),
        "inOption(some(value: SetLiteral))",
    );
    loads(&held("inBox(box(s: {}))"));
    unsatisfied(
        &held("not(inBox(box(s: {})))"),
        "not(inBox(box(s: SetLiteral)))",
    );

    let mut kb = load_kb_with(&program(
        "  operation tw(n: Int64) -> Int64\n  rule twNone: tw(?n) = 5 :- not(hasOne({})) @[simp]\n  \
         rule written(?x: Int64) :- ?x <=> tw(1), ?x = 5\n  rule isEmpty(1) :- not(hasOne({}))\n  \
         rule hasElement(1) :- hasOne({})\n  entity kept(n: Int64)\n  fact kept(n: 1)\n  \
         constraint holdsNone: forall ?n: kept(n: ?n) -: not(hasOne({}))",
    ));
    for (rule, answers) in [("written", 1), ("isEmpty", 1), ("hasElement", 0)] {
        assert_eq!(
            pattern_answer_counts(&mut kb, &format!("test.setlit.{rule}(?x)")),
            (answers, answers),
            "`{rule}`"
        );
    }
}

/// A SET IN A TUPLE is paired as one in a list is: a tuple the contract writes, by labels and by
/// position, one the call hands over, one in another, one of a rule's body and one of a query.
///
/// Fails under [S], [P], [Q] and [V].
#[test]
fn a_set_in_a_tuple_is_a_set() {
    let by_label =
        "  operation inTuple(p: (a: Set[T = Int64], b: Int64)) -> Bool = Set.contains(p.a, p.b)\n";
    let own = |lit: &str| {
        format!(
            "{by_label}  operation g(n: Int64) -> Int64 requires inTuple((a: {lit}, b: n)) = n\n  \
             operation c() -> Int64 = g(5)"
        )
    };
    loads(&own("{1, 5}"));
    unsatisfied(&own("{1, 2}"), "inTuple((a: SetLiteral(1, 2), b: 5))");
    let over = |lit: &str| {
        format!(
            "{by_label}  operation g(p: (a: Set[T = Int64], b: Int64)) -> Int64 requires inTuple(p) = 1\n  \
             operation c() -> Int64 = g((a: {lit}, b: 5))"
        )
    };
    loads(&over("{1, 5}"));
    unsatisfied(&over("{1, 2}"), "inTuple((a: SetLiteral(1, 2), b: 5))");
    let by_position = |lit: &str| {
        format!(
            "  operation inPair(p: (Set[T = Int64], Int64)) -> Bool = Set.contains(p._1, p._2)\n  \
             operation g(n: Int64) -> Int64 requires inPair(({lit}, n)) = n\n  operation c() -> Int64 = g(5)"
        )
    };
    loads(&by_position("{1, 5}"));
    unsatisfied(&by_position("{1, 2}"), "inPair((SetLiteral(1, 2), 5))");
    let nested = |lit: &str| {
        format!(
            "  operation deep(p: (x: (a: Set[T = Int64], b: Int64), y: Int64)) -> Bool = hasOne(p.x.a)\n  \
             operation g(n: Int64) -> Int64 requires deep((x: (a: {lit}, b: 2), y: n)) = n\n  \
             operation c() -> Int64 = g(5)"
        )
    };
    loads(&nested("{1}"));
    unsatisfied(&nested("{3}"), "deep((x: (a: SetLiteral(3), b: 2), y: 5))");

    let mut kb = load_kb_with(&program(&format!(
        "{by_label}  rule holds(1) :- inTuple((a: {{1, 5}}, b: 5))\n  rule doesNot(1) :- inTuple((a: {{1, 5}}, b: 7))"
    )));
    for (query, answers) in [
        ("test.setlit.holds(?x)", 1),
        ("test.setlit.doesNot(?x)", 0),
        ("test.setlit.inTuple((a: {1, 5}, b: 5))", 1),
        ("test.setlit.inTuple((a: {1, 5}, b: 7))", 0),
    ] {
        assert_eq!(
            pattern_answer_counts(&mut kb, query),
            (answers, answers),
            "`{query}`"
        );
    }
}

/// A TUPLE'S SET NO LOAD PAIRED IS MISSED BY ITS READER ALONE: the values of a rule's body come with
/// no dictionary, a `HashSet` does not say what its elements are, and the call that reads the
/// number beside it is answered, as it is for a set in a list there and for a tuple in a tuple.
///
/// Fails under [M]: each answer was conditional; and under [E]. The last row, whose call reads the set, is
/// conditional either way (WI-20261130-VB19N).
#[test]
fn a_tuples_set_with_no_dictionary_is_missed_by_its_reader_alone() {
    let mut kb = load_kb_with(&program(
        "  operation beside(p: (a: Set[T = Int64], b: Int64)) -> Int64 = p.b\n  \
         operation besideList(p: (a: List[T = Set[T = Int64]], b: Int64)) -> Int64 = p.b\n  \
         operation within(p: (x: (a: Set[T = Int64], b: Int64), y: Int64)) -> Int64 = p.x.b\n  \
         operation reads(p: (a: Set[T = Int64], b: Int64)) -> Bool = hasOne(p.a)\n  \
         rule one(?x) :- ?x <=> beside((a: Set.insert({1}, 2), b: 7))\n  \
         rule two(?x) :- (a: {1, 2}, b: 7) <=> ?y, ?x <=> beside(?y)\n  \
         rule three(?x) :- ?x <=> besideList((a: [Set.insert({1}, 2)], b: 7))\n  \
         rule four(?x) :- ?x <=> within((x: (a: Set.insert({1}, 2), b: 7), y: 1))\n  \
         rule five(1) :- reads((a: Set.insert({1}, 2), b: 7))",
    ));
    for rule in ["one", "two", "three", "four"] {
        for (value, answers) in [(7, 1), (8, 0)] {
            let query = format!("test.setlit.{rule}({value})");
            assert_eq!(
                pattern_answer_counts(&mut kb, &query),
                (answers, answers),
                "`{query}`"
            );
        }
    }
    assert_eq!(
        pattern_answer_counts(&mut kb, "test.setlit.five(?x)"),
        (0, 1),
        "the call that reads the set"
    );
}

/// WHICH SET a literal is, its place says wherever it is written: handed over with no other
/// argument, in a list, in an option and in an entity's field, a `SortedSet` by `Descending`.
///
/// Fails under [S]; the first two rows under [G], the others under [H].
#[test]
fn a_set_literal_is_the_one_its_place_makes_with_nothing_beside_it() {
    let one = format!("  operation starts(s: {DESC}) -> Bool = firstIs(s, FIRST)\n");
    let list = format!(
        "  operation starts(xs: List[T = {DESC}]) -> Bool = match xs\n    \
         case cons(h, _) -> firstIs(h, FIRST)\n    case nil() -> false\n"
    );
    let option = format!(
        "  import anthill.prelude.Option.{{some, none}}\n  \
         operation starts(o: Option[T = {DESC}]) -> Bool = match o\n    \
         case some(h) -> firstIs(h, FIRST)\n    case none() -> false\n"
    );
    let entity = format!(
        "  entity box(s: {DESC})\n  operation starts(b: box) -> Bool = firstIs(b.s, FIRST)\n"
    );
    for (starts, arg, shown) in [
        (&one, "{1, 3}", "SetLiteral(1, 3)"),
        (&list, "[{1, 3}]", "[SetLiteral(1, 3)]"),
        (&option, "some({1, 3})", "some(value: SetLiteral(1, 3))"),
        (&entity, "box(s: {1, 3})", "box(s: SetLiteral(1, 3))"),
    ] {
        let body = |first: &str| {
            format!(
                "{}  operation g(n: Int64) -> Int64 requires starts({arg}) = n\n  operation c() -> Int64 = g(5)",
                starts.replace("FIRST", first)
            )
        };
        loads_by(&body("3"));
        unsatisfied_by(&body("1"), &format!("starts({shown})"));
    }
}

/// What a relation, an entity and a quote are asked with: `tagged` holds of `{1, 2}` as written,
/// `handsOn` hands its set to an operation, and `kept` and `note` are entities whose facts hold
/// what a program writes.
const RELATIONS: &str = "  import anthill.reflect.{Term, quoted}
  rule tagged(?s: Set[T = Int64]) :- ?s <=> {1, 2}
  rule handsOn(?s: Set[T = Int64]) :- hasOne(?s)
  entity kept(s: Set[T = Int64])
  entity keptAll(s: List[T = Set[T = Int64]])
  entity note(id: Int64, t: Term)
";

fn loads_over(body: &str) {
    loads_by(&format!("{RELATIONS}{body}"));
}

fn unsatisfied_over(body: &str, clause: &str) {
    unsatisfied_by(&format!("{RELATIONS}{body}"), clause);
}

/// A RELATION AND AN ENTITY ARE COMPARED WITH A CLAUSE OR A FACT, WHICH HOLDS A SET LITERAL AS IT
/// IS WRITTEN: a set the call hands over is given to one in the caller's words, and to an operation
/// beside it, or under the same `not`, as the set. Given the set, `requires tagged(s)` was refused
/// of `{1, 2}`, and `requires not(tagged(s))` was met by it.
///
/// Fails under [R] and [O]; the rows that do not hold are refused either way, but
/// `not(tagged(s))`.
#[test]
fn a_relation_and_an_entity_read_a_set_handed_over_as_it_is_written() {
    let g = |requires: &str, arg: &str| {
        format!(
            "  operation g(s: Set[T = Int64]) -> Int64 requires {requires} = 1\n  \
             operation c() -> Int64 = g({arg})"
        )
    };
    loads_over(&g("tagged(s)", "{1, 2}"));
    unsatisfied_over(&g("tagged(s)", "{1, 5}"), "tagged(SetLiteral(1, 5))");
    loads_over(&g("not(tagged(s))", "{1, 5}"));
    unsatisfied_over(
        &g("not(tagged(s))", "{1, 2}"),
        "not(tagged(SetLiteral(1, 2)))",
    );
    loads_over(&g("tagged(s), hasOne(s)", "{1, 2}"));
    loads_over(&g("not(hasOne(s))", "{3, 2}"));
    unsatisfied_over(
        &g("not(hasOne(s))", "{1, 2}"),
        "not(hasOne(SetLiteral(1, 2)))",
    );

    // By the caller's own contract, at an entity's field, and in a list there.
    let kept = |requires: &str, said: &str| {
        format!(
            "  operation g(s: Set[T = Int64]) -> Int64 requires {requires} = 1\n  \
             operation c(n: Int64) -> Int64 requires {said} = g({{n, 1}})"
        )
    };
    loads_over(&kept("kept(s: s)", "kept(s: {n, 1})"));
    unsatisfied_over(
        &kept("kept(s: s)", "kept(s: {n, 2})"),
        "kept(s: SetLiteral(n, 1))",
    );
    loads_over(&kept("keptAll(s: [s])", "keptAll(s: [{n, 1}])"));
}

/// An `ensures` says of the set its own call was handed what a relation or an entity holds of the
/// same words handed to the next.
///
/// Fails under [B], [A] and [W]; the row over another set is refused either way.
#[test]
fn an_ensures_over_an_entity_is_known_of_the_same_words() {
    let g = |arg: &str| {
        format!(
            "  operation made(s: Set[T = Int64]) -> Int64 ensures kept(s: s) = 1\n  \
             operation g(s: Set[T = Int64]) -> Int64 requires kept(s: s) = 1\n  \
             operation c() -> Int64 = let r = made({{1, 2}})\n    g({arg})"
        )
    };
    loads_over(&g("{1, 2}"));
    unsatisfied_over(&g("{1, 5}"), "kept(s: SetLiteral(1, 5))");
}

/// So does an `ensures` that denies it, and the effect under the guard it denies is not there: of
/// an entity, and of an operation.
///
/// Fails under [B2], and under [A] and [W]: the effect was kept, as it is over another set either
/// way. The program over a list loads either way.
#[test]
fn an_ensures_that_denies_a_guard_drops_its_effect() {
    let g = |ty: &str, guard: &str, made: &str, arg: &str| {
        format!(
            "  entity held(s: {ty})\n  \
             operation made(s: {ty}) -> Int64 ensures not({guard}) = 1\n  \
             operation g(s: {ty}) -> Int64 effects {{Error[T = Boom] :- {guard}}} = 1\n  \
             operation c(n: Int64) -> Int64 = let r = made({made})\n    g({arg})"
        )
    };
    let dropped = |body: &str| loads(&format!("  entity Boom\n{body}"));
    let set = "Set[T = Int64]";
    for guard in ["held(s: s)", "hasOne(s)"] {
        dropped(&g(set, guard, "{n, 2}", "{n, 2}"));
        boom_escapes_by(&g(set, guard, "{n, 3}", "{n, 2}"));
    }
    dropped(&g("List[T = Int64]", "held(s: s)", "[n, 2]", "[n, 2]"));
}

/// AN EFFECT UNDER A RELATION'S GUARD IS NOT LOST: it is there where the relation holds of the set
/// handed over, and where nothing decides it — a relation whose clause hands the literal to an
/// operation, for which no type there makes a set. A `requires` over that relation is not met.
///
/// Fails under [R]: the effect was dropped, of both relations; under [E], `handsOn` stops the build.
#[test]
fn an_effect_guarded_by_a_relation_is_kept_where_it_may_hold() {
    let g = |guard: &str, arg: &str| {
        format!(
            "{RELATIONS}  operation g(s: Set[T = Int64]) -> Int64 effects {{Error[T = Boom] :- {guard}}} = 1\n  \
             operation c() -> Int64 = g({arg})"
        )
    };
    boom_escapes_by(&g("tagged(s)", "{1, 2}"));
    loads_by(&format!("  entity Boom\n{}", g("tagged(s)", "{1, 5}")));
    boom_escapes_by(&g("handsOn(s)", "{1, 2}"));
    unsatisfied_over(
        "  operation g(s: Set[T = Int64]) -> Int64 requires handsOn(s) = 1\n  \
         operation c() -> Int64 = g({1, 2})",
        "handsOn(SetLiteral(1, 2))",
    );
}

/// `===` COMPARES WHAT ITS SIDES ARE WRITTEN AS, as it does in a rule's body, where `{1, 2} ===
/// {1, 2}` holds: two sets built of one literal are two values.
///
/// Fails under [N] and [R]: the effect was dropped.
#[test]
fn a_structural_comparison_reads_the_words_of_a_set() {
    let g = |arg: &str| {
        format!(
            "  operation g(s: Set[T = Int64]) -> Int64 effects {{Error[T = Boom] :- s === {{1, 2}}}} = 1\n  \
             operation c() -> Int64 = g({arg})"
        )
    };
    boom_escapes_by(&g("{1, 2}"));
    loads_by(&format!("  entity Boom\n{}", g("{1, 5}")));
    let mut kb = load_kb_with(&program(
        "  rule same(1) :- {1, 2} === {1, 2}\n  rule other(1) :- {1, 2} === {1, 5}",
    ));
    for (query, answers) in [("test.setlit.same(?x)", 1), ("test.setlit.other(?x)", 0)] {
        assert_eq!(
            pattern_answer_counts(&mut kb, query),
            (answers, answers),
            "`{query}`"
        );
    }
}

/// A caller that declares its callee's guarded effect in the same words declares it, where the
/// guard speaks of a set the call hands over beside one of its own, at a call of an operation and
/// of a function value; and does not where the words, or the set they make at the callee, are
/// others.
///
/// Fails under [F], [S] and [W], the row that is declared; under [A], the last refusal.
#[test]
fn a_guard_with_a_set_of_its_own_is_declared_in_the_same_words() {
    let both = "  operation both(a: Set[T = Int64], b: Set[T = Int64]) -> Bool = firstIs(a, 1)\n";
    let g = |ty: &str, declared: &str| {
        format!(
            "{both}  operation g(s: {ty}) -> Int64 effects {{Error[T = Boom] :- both(s, {{1}})}} = 1\n  \
             operation c(k: Int64) -> Int64 effects {{Error[T = Boom] :- {declared}}} = g({{k, 3}})"
        )
    };
    let f = |ty: &str, declared: &str| {
        format!(
            "{both}  operation c(f: (s: {ty}) -> Int64 @ {{Error[T = Boom] :- both(s, {{1}})}}, k: Int64) -> Int64 \
             effects {{Error[T = Boom] :- {declared}}} = f({{k, 3}})"
        )
    };
    for body in [&g as &dyn Fn(&str, &str) -> String, &f] {
        let set = "Set[T = Int64]";
        loads_by(&format!(
            "  entity Boom\n{}",
            body(set, "both({k, 3}, {1})")
        ));
        boom_escapes_by(&body(set, "both({k, 3}, {2})"));
        boom_escapes_by(&body(DESC, "both({k, 3}, {1})"));
    }
}

/// A QUOTE HOLDS WHAT IS WRITTEN (kernel-language §5.4, proposal 068 §1.3): a set literal in the
/// code it holds is no set, and a value handed to an operation there is paired with nothing. So a
/// quote in a contract, in a rule's body, in an equation's guard and in a query is met by the fact
/// with the same quote, beside a call that is handed a set too; a method call in it is still the
/// call it writes, and an equation does not rewrite one.
///
/// Fails under [K], and under [S] the row that is handed a set beside the quote.
#[test]
fn a_quote_is_met_by_the_fact_with_the_same_words() {
    let set = "fact note(id: 1, t: quoted(term: hasOne({1, 2})))";
    let g = |id: &str, quoted: &str| {
        format!(
            "  {set}\n  operation one(s: Set[T = Int64]) -> Int64 = if hasOne(s) then 1 else 0\n  \
             operation g(n: Int64) -> Int64 requires note(id: {id}, t: quoted(term: {quoted})) = 1\n  \
             operation c() -> Int64 = g(1)"
        )
    };
    loads_over(&g("n", "hasOne({1, 2})"));
    unsatisfied_over(
        &g("n", "hasOne({1, 5})"),
        "note(id: 1, t: quoted(term: hasOne(SetLiteral(1, 5))))",
    );
    loads_over(&g("one({n})", "hasOne({1, 2})"));

    let streams = "  operation some1(s: Stream[T = Int64]) -> Bool = true\n  \
                   fact note(id: 2, t: quoted(term: some1([1, 2])))\n";
    loads_over(&format!(
        "{streams}  operation size(n: Int64) -> Int64\n  \
         rule sized: size(?n) <=> 7 :- note(id: ?n, t: quoted(term: some1([1, 2]))) @[simp]\n  \
         operation c() -> Int64 = size(2)"
    ));

    let mut kb = load_kb_with(&program(&format!(
        "{RELATIONS}  {set}\n{streams}  operation twice(n: Int64) -> Int64\n  \
         rule twiceIs: twice(?n) <=> ?n + ?n @[simp]\n  \
         import anthill.prelude.List.{{cons, nil}}\n  \
         fact note(id: 3, t: quoted(term: twice(4)))\n  \
         fact note(id: 4, t: quoted(term: List.length(cons(1, nil))))\n  \
         rule set(?n: Int64) :- note(id: ?n, t: quoted(term: hasOne({{1, 2}})))\n  \
         rule stream(?n: Int64) :- note(id: ?n, t: quoted(term: some1([1, 2])))\n  \
         rule equation(?n: Int64) :- note(id: ?n, t: quoted(term: twice(4)))\n  \
         rule method(?n: Int64) :- note(id: ?n, t: quoted(term: cons(1, nil).length()))\n  \
         rule otherSet(?n: Int64) :- note(id: ?n, t: quoted(term: hasOne({{1, 5}})))"
    )));
    for (query, answers) in [
        ("test.setlit.set(?n)", 1),
        ("test.setlit.stream(?n)", 1),
        ("test.setlit.equation(?n)", 1),
        ("test.setlit.method(?n)", 1),
        ("test.setlit.otherSet(?n)", 0),
        (
            "test.setlit.note(id: ?n, t: anthill.reflect.quoted(term: test.setlit.hasOne({1, 2})))",
            1,
        ),
        (
            "test.setlit.note(id: ?n, t: anthill.reflect.quoted(term: test.setlit.some1([1, 2])))",
            1,
        ),
    ] {
        assert_eq!(
            pattern_answer_counts(&mut kb, query),
            (answers, answers),
            "`{query}`"
        );
    }
}

/// WHAT A CONTRACT'S OWN CALL REQUIRES OR PERFORMS IS NO ERROR OF THE BODY it is typed with: the
/// goal is not proved, and what the caller says in the same words is known, as over a list.
///
/// Fails under [X]: the programs over a set were refused, at no place in their text; and under [W].
#[test]
fn a_contracts_call_over_a_set_literal_is_no_call_of_the_body() {
    for (ty, lit) in [("Set[T = Int64]", "{1, 2}"), ("List[T = Int64]", "[1, 2]")] {
        let part = format!(
            "  entity Boom\n  operation part(s: {ty}, n: Int64) -> Bool requires neq(n, 0) = true\n  \
             operation risky(s: {ty}, n: Int64) -> Bool effects {{Error[T = Boom] :- eq(n, 1)}} = true\n"
        );
        loads(&format!(
            "{part}  operation c() -> Int64 requires part({lit}, 0) = 1"
        ));
        loads(&format!(
            "{part}  operation c(n: Int64) -> Int64 effects {{Error[T = Boom] :- eq(n, 2)}} \
             requires risky({lit}, n) = n"
        ));
        loads(&format!(
            "{part}  operation g(k: Int64) -> Int64 effects {{Error[T = Boom] :- part({lit}, 0)}} = 1\n  \
             operation c(k: Int64) -> Int64 effects {{Error[T = Boom] :- part({lit}, 0)}} = g(k)"
        ));
    }
}

/// A set an element of which an equation rewrites to a call with no arguments has no term to give
/// an operation: what is asked of it there is undecided. A relation is given the caller's words all
/// the same, and a refusal shows them.
///
/// Fails under [Y], the last program, a recursive call that its own contract proved; under [U], [A]
/// and [R], the first, which was refused.
#[test]
fn a_set_with_no_term_is_unknown_to_an_operation_and_known_by_its_words() {
    let up = "  operation one() -> Int64 = 3\n  operation up(n: Int64) -> Int64 = n\n  \
              rule upOne: up(1) <=> one() @[simp]\n";
    loads_over(&format!(
        "{up}  operation g(s: Set[T = Int64]) -> Int64 requires tagged(s) = 1\n  \
         operation c() -> Int64 requires tagged({{up(1), 2}}) = g({{up(1), 2}})"
    ));
    unsatisfied(
        &format!(
            "{up}  operation g(s: Set[T = Int64]) -> Int64 requires hasOne(s) = 1\n  \
             operation c() -> Int64 = g({{up(1), 2}})"
        ),
        "hasOne(SetLiteral(up(1), 2))",
    );
    unsatisfied(
        &format!(
            "{up}  operation g(s: Set[T = Int64]) -> Int64 requires hasOne(s) = g({{up(1), 2}})"
        ),
        "hasOne(SetLiteral(up(1), 2))",
    );
}
