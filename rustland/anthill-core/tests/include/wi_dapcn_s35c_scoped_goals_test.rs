//! WI-20261127-DAPCN with WI-20261127-V69PS — 077 S3.5c, step 3 of its build: A GOAL UNDER A `not`,
//! A `|` OR A QUANTIFIER TAKES THE WHOLE'S TYPING (proposal 060.1 §8.24 (i);
//! `docs/design/077-s3-domains-by-head-and-typed-facts.md`, "S3.5c — measured" and "S3.5c — built").
//!
//! A clause commits to its own goals; a negand, a branch of `|`, a quantifier's body and a
//! discharge's parts are SCOPES, which type their variables for themselves alone (kernel-language
//! §5.3). Since S3.5b a goal the clause commits to carries the types its clause's typing puts its
//! relation's columns at, and since S3.4 the key its facts are selected by. A goal in a scope
//! carried neither: it was routed by the shapes of its arguments, and matched its facts at every
//! type. Now each scope is read on a copy of the typing around it, and its goals carry what that
//! copy gives them, as the clause's own goals do (`typing::rule_constraints::settle_scoped_goals`).
//! The goal under a `not` and a proof's sub-goal are run as the load typed them: the negand the
//! resolver hands its sub-search is the stored one.
//!
//! BACK-OUTS, measured over `wi_tests` (see the design doc), each failing the rows below that name
//! it and no other row of the binary: [C] the scopes are not read — every goal in one routed by its
//! arguments' shapes and matched at every type, as before; [N] a typed variable inside a head
//! argument is skipped, as before (S3.5b's Left, closed here); [WB] the branches of `|` share one
//! scope; [WN] a negand, a quantifier's body or a discharge inside a scope is read in that scope;
//! [WS] S3.3's reading of a query's scopes for its variables' types is off, every goal read where
//! its connective stands.

use anthill_core::kb::resolve::{domain_value_pins_by_this_thread, domain_value_reads_by_this_thread, ResolveConfig};

const SCOPES: &str = r#"
namespace s35c
  import anthill.prelude.{List, Int64, String}

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  rule anyP[P](?p: P) :- true
  rule two(?x: Int64) :- ?x <=> 2

  -- A tuple written in a goal the clause does not commit to: in a branch, under a negation, in a
  -- quantifier's body.
  rule orPair(?n) :- (anyP((red, blue)), ?n <=> 1) | ?n <=> 2
  rule notPair(1) :- not((anyP((red, blue)), two(1)))
  rule allPair(1) :- (forall ?y in [1, 2]: anyP((red, blue)))

  -- An argument that does not fit its column fixes nothing there: the bracket's `Int64` does.
  rule notStr(1) :- not(Wrap[T = Int64].el("a"))

  -- Facts at two instances of `Holder`, read in a branch at one of them.
  sort Holder[E]
    entity holder(h: Wrap[T = E])
  end
  fact holder(h: wrap(1))
  fact holder(h: wrap(red))
  rule orColour(?w) :- Holder[E = Colour].holder(h: ?w) | ?w <=> wrap(v: green)

  -- The same facts read through rules: at each instance, and at the one a citation passes.
  rule tagV(?x: Wrap[T = ?t]) :- holder(h: ?x)
  rule isIntW(?x: Wrap[T = Int64]) :- holder(h: ?x)
  rule isColourW(?x: Wrap[T = Colour]) :- holder(h: ?x)
  -- Two branches put one variable at two types.
  rule eachBranch(?n) :- (isIntW(?y), tagV(?y), ?n <=> 1) | (isColourW(?y), tagV(?y), ?n <=> 2)
  -- A negand and a quantifier's body inside a branch. The other branch answers nothing. The
  -- head types `?y`: typed in the branch alone, it is refused at load (077 S3.5d).
  rule nestedNot(?y: Wrap[T = Int64]) :- (tagV(?y), not(isColourW(?y))) | false
  rule nestedAll(?y: Wrap[T = Int64]) :- (tagV(?y), (forall ?z in []: isColourW(?y))) | false

  -- A relation of one `Int64` column, and a rule over it.
  entity num(v: Int64)
  fact num(v: 1)
  rule numR(?x: Int64) :- num(v: ?x)

  -- A typed variable inside a head argument, an entity's or a tuple's: no column's bound names `T`.
  rule nested[T](wrap(?x: T)) :- true
  rule viaNested(?w) :- nested(?w), ?w <=> wrap(v: green)
  rule pairNested[T]((?x: T, ?y)) :- true
  rule viaPairNested(?p) :- pairNested(?p), ?p <=> (blue, 1)
end
"#;

/// The rendered answers of the unary relation `qn`, each with whether it is definite, and how many
/// pins and fills read a type off a value while they were found.
fn answers(kb: &mut anthill_core::kb::KnowledgeBase, qn: &str) -> (Vec<(String, bool)>, usize, usize) {
    let (pins, reads) = (domain_value_pins_by_this_thread(), domain_value_reads_by_this_thread());
    let mut rows = crate::common::shown_rows(kb, qn);
    rows.sort();
    (
        rows,
        domain_value_pins_by_this_thread() - pins,
        domain_value_reads_by_this_thread() - reads,
    )
}

fn definite(shown: &[&str]) -> Vec<(String, bool)> {
    shown.iter().map(|s| (s.to_string(), true)).collect()
}

/// A TUPLE IN A GOAL THE CLAUSE DOES NOT COMMIT TO IS PASSED ITS TYPE, as the same goal the clause
/// commits to is (S3.5b's `viaPair`): `anyP((red, blue))` in a branch, under a negation and in a
/// quantifier's body puts `P` at `(Colour, Colour)`, and passes the tuple's `SortDomain`. Before,
/// such a goal was routed by its argument's shape, which names no type for a tuple: nothing was
/// passed, and the guard pinned `P` off the value. Fails under [C], each by its pins.
#[test]
fn a_tuple_in_a_scope_is_passed_its_type() {
    let mut kb = crate::common::load_kb_with(SCOPES);
    for (qn, want) in [("orPair", definite(&["1", "2"])), ("notPair", definite(&["1"])), ("allPair", definite(&["1"]))] {
        let (rows, pins, reads) = answers(&mut kb, &format!("s35c.{qn}"));
        assert_eq!(rows, want, "{qn}");
        assert_eq!((pins, reads), (0, 0), "{qn}: no type pinned or read off a value");
    }
}

/// A WRITTEN QUERY'S SCOPE IS READ AS A CLAUSE'S IS: in the query `(Holder.holder(h: ?w), ?w <=>
/// wrap(v: red)) | ?w <=> wrap(v: green)` the branch's `<=>` puts `?w` at `Wrap[T = Colour]`, and
/// the branch's goal selects its facts at `E = Colour`: it is matched against `wrap(red)` alone
/// (`candidates_at_type`, 1). The answers are the same either way, the `<=>` filtering the others.
/// Fails under [C], by the count: matched at every type, the goal counts nothing at a type. A query
/// can write no receiver bracket, and a tuple in a query's branch is no control of [C]: routed by
/// its shape, it names its type, and is passed it either way (measured).
#[test]
fn a_written_querys_scope_is_read_as_a_clauses() {
    use anthill_core::eval::Value;
    use anthill_core::kb::term::Var;
    let mut kb = crate::common::load_kb_with(SCOPES);
    let query = crate::common::query_pattern_term(
        &mut kb,
        "(s35c.Holder.holder(h: ?w), ?w <=> s35c.Wrap.wrap(v: s35c.Colour.red)) | ?w <=> s35c.Wrap.wrap(v: s35c.Colour.green)",
    );
    let w = query
        .goals()
        .iter()
        .flat_map(|g| kb.collect_vars(g))
        .find(|v| kb.local_name_of(v.name()) == "w")
        .expect("the query writes `?w`");
    let (solutions, stats) = kb.resolve_typed_with_stats(&query, &ResolveConfig::default());
    let mut rows: Vec<String> = solutions
        .iter()
        .filter(|s| s.is_definite())
        .map(|s| {
            let v = kb.reify_value(&Value::Var(Var::Global(w)), &s.subst);
            anthill_core::persistence::print::TermPrinter::new(&kb).print_value(&v)
        })
        .collect();
    rows.sort();
    assert_eq!((rows, stats.candidates_at_type), (vec!["wrap(v: green)".to_string(), "wrap(v: red)".to_string()], 1));
}

/// A BRANCH'S GOAL OVER FACTS SELECTS THEM AT ITS TYPE (S3.4's known gap): in `orColour(?w) :-
/// Holder[E = Colour].holder(h: ?w) | ?w <=> wrap(v: green)` the branch's bracket fixes `E` at
/// `Colour`, and the goal is matched against `wrap(red)` alone. Before, a branch's goal wrote no
/// key and was matched at every type: `orColour` answered `wrap(v: 1)` too. Fails under [C].
#[test]
fn a_branchs_goal_over_facts_selects_them_at_its_type() {
    let mut kb = crate::common::load_kb_with(SCOPES);
    let (rows, _, _) = answers(&mut kb, "s35c.orColour");
    assert_eq!(rows, definite(&["wrap(v: green)", "wrap(v: red)"]));
}

/// A TYPED VARIABLE INSIDE A HEAD ARGUMENT IS PASSED ITS TYPE (S3.5b's Left): in
/// `nested[T](wrap(?x: T))` no column's bound names `T`. The argument is typed with `?x` at its
/// bound, `Wrap[T = T]`, which the goal's `Wrap[T = Colour]` meets, and the goal passes `Colour`'s
/// `SortDomain`; a tuple's component the same. Before, the bound was skipped without a word,
/// nothing was passed, and the fill read `T` off the value. Fails under [N], each by its pins.
#[test]
fn a_typed_variable_inside_a_head_argument_is_passed_its_type() {
    let mut kb = crate::common::load_kb_with(SCOPES);
    // Both read before either is judged, so a failure names each.
    let got: Vec<_> = ["viaNested", "viaPairNested"]
        .into_iter()
        .map(|qn| (qn, answers(&mut kb, &format!("s35c.{qn}"))))
        .collect();
    let want = vec![
        ("viaNested", (definite(&["wrap(v: green)"]), 0, 0)),
        ("viaPairNested", (definite(&["(blue, 1)"]), 0, 0)),
    ];
    assert_eq!(got, want, "each answers, no type pinned or read off a value");
}

/// CONTROL — AN ARGUMENT THAT DOES NOT FIT ITS COLUMN FIXES NOTHING THERE. `not(Wrap[T =
/// Int64].el("a"))`: the bracket puts `el`'s `T` at `Int64`, `"a"` is no `Int64`, and the negation
/// holds. The goal is read at the column its bracket leaves, and passes `Int64`'s domain. Passes
/// under [C] by design: the shape of the goal names the bracket too (atvc1's `negated` row).
#[test]
fn an_argument_that_does_not_fit_fixes_nothing() {
    let mut kb = crate::common::load_kb_with(SCOPES);
    let (rows, pins, reads) = answers(&mut kb, "s35c.notStr");
    assert_eq!(rows, definite(&["1"]));
    assert_eq!((pins, reads), (0, 0), "no type pinned or read off a value");
}

/// TWO BRANCHES TYPE ONE VARIABLE APART: each branch of `|` is a scope of its own. In
/// `eachBranch(?n) :- (isIntW(?y), tagV(?y), ?n <=> 1) | (isColourW(?y), tagV(?y), ?n <=> 2)` the
/// first branch puts `?y` at `Wrap[T = Int64]` and the second at `Wrap[T = Colour]`, and each
/// branch's `tagV` is passed its own branch's type: both branches answer. Read in one scope, the
/// second branch's `isColourW(?y)` does not fit the type the first branch fixed, and fixes
/// nothing; its `tagV` is passed `Int64`, selects `holder(h: wrap(1))` alone, and the branch
/// answers nothing.
///
/// Fails under [WB], by its answers.
#[test]
fn two_branches_type_one_variable_apart() {
    let mut kb = crate::common::load_kb_with(SCOPES);
    let (rows, _, _) = answers(&mut kb, "s35c.eachBranch");
    assert_eq!(rows, definite(&["1", "2"]));
}

/// A SCOPE INSIDE A BRANCH IS A SCOPE OF ITS OWN: a negand's goals, and a quantifier's body, fix
/// nothing of the branch around them. In `nestedNot(?y) :- (tagV(?y), not(isColourW(?y))) |
/// false` nothing the branch commits to fixes `tagV`'s `T`. The other branch, `false`, answers
/// nothing. It is there so that the negand and the quantifier stand in a branch: at the top of a
/// clause their slots are a scope either way. Nor may the other branch type `?y`: a type one
/// branch gives the head's variable is its relation's column, which the citation passes to every
/// branch (MEASURED, building this row: with `| ?y <=> wrap(v: green)`, `tagV` was at `Colour`
/// in the first branch too).
///
/// Until 077 S3.5d, `tagV` selected its facts at every type there, and the negation kept
/// `wrap(1)`; in `nestedAll`, the vacuous `forall ?z in []: isColourW(?y)` held for each of
/// `tagV`'s answers, `wrap(1)` and `wrap(red)`. Since S3.5d a typed column cited at a type nothing
/// fixes is refused at load (question 6 (a) of its design doc): each clause is refused, naming
/// `?y`. Read in the branch's scope, the negand's `isColourW(?y)` (or the quantifier's body) fixed
/// `T` at `Colour`, and the clause loaded. With `?y`'s type written in the head, the repair the
/// refusal names (`SCOPES`), each answers `wrap(1)` alone: `tagV` at `Int64`, the negand failing
/// for it, the vacuous quantifier holding.
///
/// Fails under [WN], each by its loading. The repair's answers pass either way.
#[test]
fn a_scope_inside_a_branch_is_a_scope_of_its_own() {
    let untyped = SCOPES
        .replace("rule nestedNot(?y: Wrap[T = Int64]) :-", "rule nestedNot(?y) :-")
        .replace("rule nestedAll(?y: Wrap[T = Int64]) :-", "rule nestedAll(?y) :-");
    let errs = crate::common::load_errors_of(&untyped);
    assert_eq!(errs.len(), 2, "one refusal a clause: {errs:?}");
    for clause in ["nestedNot", "nestedAll"] {
        crate::common::assert_refused_naming(
            &errs,
            &[
                &format!("`{clause}` cites `s35c.tagV` at the type of its column `?y`, which it leaves open"),
                &format!("write the type of `?y` in `{clause}`'s head"),
            ],
            clause,
        );
    }
    let mut kb = crate::common::load_kb_with(SCOPES);
    let got: Vec<_> = ["nestedNot", "nestedAll"]
        .into_iter()
        .map(|qn| (qn, answers(&mut kb, &format!("s35c.{qn}")).0))
        .collect();
    let want = vec![
        ("nestedNot", definite(&["wrap(v: 1)"])),
        ("nestedAll", definite(&["wrap(v: 1)"])),
    ];
    assert_eq!(got, want);
}

/// A GOAL IN A BRANCH TYPES NO CALL OUTSIDE IT, in a query (S3.3's reading of a query's scopes,
/// `Scopes`; the goals are asked at the raw door, which types them as a written query). In
/// `(numR(?x) | true), PartialOrd.gte(?x, ?x)` only the branch puts `?x` at `Int64`. The
/// comparison is at a type the query leaves open, and the query is refused, naming it. The
/// control: with `numR(?x)` a conjunct, the comparison is at `Int64`, and the query answers.
///
/// Fails under [WS]: the branch's column types `?x` for the comparison too, and the query is
/// typed. The control passes under it. Until S3.5c, s33's
/// `a_goal_the_query_does_not_commit_to_fixes_nothing_around_it` drove this reading. Since S3.5c
/// the typing's scopes refuse that row's queries first.
///
/// Not so for a goal over an entity's facts: `(num(v: ?x) | true), PartialOrd.gte(?x, ?x)` is
/// typed at `Int64` (MEASURED). The goal's construction is typed in the query's own typing, as a
/// value is, and types `?x` there (the design doc's "S3.5c — built", Left).
#[test]
fn a_goal_in_a_branch_types_no_call_outside_it() {
    let mut kb = crate::common::load_kb_with(SCOPES);
    let gte = "anthill.prelude.PartialOrd.gte(?x, ?x)";
    let goals = crate::common::run_time_goals(&mut kb, &["s35c.numR(?x) | true", gte]);
    let refused = kb
        .resolve(&goals, &ResolveConfig::default())
        .expect_err("nothing the query commits to fixes `?x`");
    crate::common::assert_refused_naming(
        refused.refusals(),
        &["`PartialOrd`", "a query has no caller"],
        "the comparison at an open type",
    );
    let goals = crate::common::run_time_goals(&mut kb, &["s35c.numR(?x)", gte]);
    let answers = kb
        .resolve(&goals, &ResolveConfig::default())
        .unwrap_or_else(|refused| panic!("the conjunct fixes `?x`: {refused}"));
    assert_eq!(answers.iter().filter(|a| a.is_definite()).count(), 1, "`numR(1)`, at least itself");
}
