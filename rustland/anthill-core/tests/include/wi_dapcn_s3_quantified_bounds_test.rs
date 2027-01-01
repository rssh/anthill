//! WI-20261127-DAPCN S3.2 — EVERY VARIABLE OF A RULE HEAD'S BOUND IS QUANTIFIED (proposal 060.1
//! §9 item 3; `docs/design/077-s3-domains-by-head-and-typed-facts.md`, S3.2). A variable a head's
//! bound leaves to its citations is RIGID in the clause's body and fixed at each citation, as an
//! operation's type parameter is: a written `?t`, a slot the bound leaves unwritten, an anonymous
//! `?`, and an alias's open `?`. A body that fixes one is refused at load, naming it. Until S3.2
//! such a variable was flexible in the body: `rule pinL(?x: List) :- ?x <=> [1]` loaded and
//! answered `[1]`, a relation over `List[T = Int64]` whose head said `List`.
//!
//! How each is spelled, in the message and in the head:
//!
//!   * a written variable is spelled as written: `?t`;
//!   * a TOP-LEVEL unwritten slot is the projection off its column: `?x: List` is `?x: List[T =
//!     x.T]`, and `w: List` is `List[T = w.T]`. An anonymous `?` written there is the same slot,
//!     and so is an alias's `?` that occurs once in the alias (`sort Same = List[T = ?a]`, `?p:
//!     Same` is `List[T = p.T]`). An alias's `?` that occurs twice is a TIE, and stays the one
//!     variable it names (`sort Two = Pair[A = ?a, B = ?a]`, spelled `?a`);
//!   * a NESTED unwritten slot is a fresh variable of its own, named by the way to it through
//!     sorts' parameters: `?x: List[T = List]` is `List[T = List[T = x.T.T]]`. A head cannot
//!     write that name; it tells two nested slots apart (`expected y.T.T, got x.T.T`). Past a
//!     tuple's component the way is lost, and the slot is `?T`.
//!
//! A `?` written anywhere but at a sort's parameter — the column's whole type, a tuple's
//! component — writes no type, as an operation's `x: ?` writes none, and the body's typing gives
//! it one.
//!
//! A projection `x.T` may be written in ANOTHER column's bound: it reads what `x`'s bound writes at
//! its sort's parameter `T`, a chain of projections followed in any order. That ties two columns,
//! as a written `?t` does; columns the head leaves untied are not tied, and a body that equates
//! them is refused (`same.y.T … expected y.T, got x.T`). A projection that reads no type is refused
//! where it is written: no bound on the column, no such parameter, a cycle. `x` is a column: a
//! variable of the head, or a name the head's own arguments are written under.
//!
//! LEFT AS THEY WERE: a head column and a declared parameter (S2's, spelled as declared); an
//! equation's and a `===` law's head, which is no relation, and a constraint's goals clause, which
//! nothing cites; the stand-in for an annotation already refused, reported once. S2's citation
//! messages keep their spelling (`List[T = ?T]`): only the body's rigids carry the spelled names.
//!
//! AMENDED WITH 077 S3.4 (the user, 2026-12-05: a rule is held to what an operation is held to):
//! the variables of a provider requirement — its carrier and every variable of its instance — are
//! quantified too. S3.2 left them to the requirement's routing, flexible in the body; a body that
//! fixes one is refused now, `?e` of `Tagger[C = A, Out = ?e]` spelled as written.
//!
//! ## Back-out
//!
//! Measured 2026-12-03: one build, a switch per mechanism, over the 22 files the mechanisms reach
//! (630 rows); each switch fails the rows named and passes the rest. The four found after that
//! build — `e7` and `e8` by hand, `eqP` and the constraints by review — were measured on the
//! code before each fix. "The first three rows" are this file's
//! `a_body_that_fixes_…`, `a_projection_ties_…` and `a_projection_reads_…`.
//!
//!   * The body's rigidity off, the variables flexible as before S3.2: the first three rows, and
//!     0rrqp's two rows, 5g28a's `an_unbounded_introducer_is_the_rules_type_parameter` and kpbvx's
//!     `a_rule_bound_typed_by_the_alias_is_the_pure_function`, whose refusals S3.2 moved there.
//!   * The rigid named as stored, not as spelled: those seven, and wf14z's
//!     `a_typed_head_admits_a_value_whose_part_its_bound_fixes` (`e`, not `?e`).
//!   * The bound sweep naming a slot as before S3.2 (`?T`): the first three rows, 0rrqp's two
//!     (`?T`, not `x.T`; untied columns "render alike") and kpbvx's (its `G`, whose `?` takes no
//!     slot, loads).
//!   * A nested slot named without its way: `a_body_that_fixes_…` (`nested.?T`) and
//!     `a_projection_ties_…` (`sameN`'s two slots "render alike").
//!   * `x.T` not read as a projection: the three projection rows (`a_projection_ties_…`,
//!     `a_projection_reads_…`, `a_projection_that_names_no_type_is_refused`).
//!   * The cycle check off: `a_projection_that_names_no_type_is_refused` (`e4` loads clean).
//!   * A projection read at any argument of the column's type term, not only at its sort's
//!     declared parameter: `a_projection_that_names_no_type_is_refused` (`e7`, `x.fields` of a
//!     tuple, loads clean).
//!   * Every name an argument is written under, at any depth of the head, taken for a column: the
//!     same row (`e8`'s `v.T` refused as a projection off a column `v`).
//!   * The names of a connective's head read off the connective, not its left side:
//!     `a_guard_…_left_as_they_were` (`eqP`, the parameter form, "unresolved type name 'x.T'").
//!   * A projection the clause's frame does not hold asserted on, not skipped: the loader panics
//!     on `e6` (`a_projection_that_names_no_type_is_refused`), as it did when found.
//!   * The clause's frame named by the spellings: `a_citations_message_keeps_its_spelling`.
//!   * A `?` in a head's bound minted as any variable is: `a_body_that_fixes_…`'s control
//!     (`wholeQ`, `tupleQ` refused, `?_`). The same rows fail with a `?` at no sort's parameter
//!     quantified (`?`).
//!   * Every argument of a type term read as a sort's parameter: `a_body_that_fixes_…` (the slot
//!     past a tuple's component spelled `x.fields.head.type.T`).
//!   * A sort's parameters read off its domain, which leaves `Function`'s defaulted `E` out:
//!     kpbvx's row (`G`'s `E = ?` takes no slot, and loads).
//!   * An alias's `?` keeping the alias's name: `a_body_that_fixes_…` (`sm.?a`, not `sm.p.T`) and
//!     kpbvx's row (`E = ?_`).
//!   * An alias's variable named as a `?` however often it occurs: `an_aliass_tie_is_kept` (`tw`
//!     holds a pair of two types) and `a_body_that_fixes_…` (`twFix.p.A`, not `?a`).
//!   * A guard's variables quantified: `a_guard_…_left_as_they_were` (`outs.?e`).
//!   * An equation's and a law's bounds quantified: `a_guard_…_left_as_they_were` (`eqG` and
//!     `lawP` refused) and S2's `a_laws_introducer_keeps_wi582s_refusal`.
//!   * A constraint's goals clause quantified: the loader panics on `a_guard_…_left_as_they_were`'s
//!     constraints (found by review).
//!   * A refused annotation's stand-in quantified: bhcvt's `a_value_is_no_type` (a second report).

use crate::common::{
    assert_refused_naming, load_errors_of, load_kb_with, pattern_answer_counts,
    query_pattern_refusals, query_unary,
};
use anthill_core::kb::KnowledgeBase;

const PRELUDE: &str = r#"
  import anthill.prelude.{Int64, String, List}
  sort Letter
    entity a
    entity b
  end
  sort Wrap[T]
    entity wrap(v: T)
  end
  sort Pair[A, B]
    entity pr(a: A, b: B)
  end
  sort Same = List[T = ?a]
  sort Two = Pair[A = ?a, B = ?a]
  import NS.Letter.{a, b}
  import NS.Wrap.{wrap}
  import NS.Pair.{pr}
"#;

fn program(ns: &str, body: &str) -> String {
    format!("namespace {ns}\n{}{}end\n", PRELUDE.replace("NS", ns), body.replace("NS", ns))
}

/// The definite answers the query `pattern` gives at its argument `at`, as printed.
fn answers_at(kb: &mut KnowledgeBase, pattern: &str, at: usize) -> Vec<String> {
    use anthill_core::kb::term_view::{TermView, ViewHead};
    let goal = crate::common::query_pattern_term(kb, pattern);
    let written = anthill_core::kb::load::query_goal_as_written(kb, goal.occurrence(0).expect("a typed goal"));
    let arg = match TermView::head(&written, kb) {
        ViewHead::Functor { pos_arity, .. } if pos_arity > at => TermView::pos_arg(&written, kb, at)
            .expect("the argument is readable")
            .to_value(),
        other => panic!("`{pattern}` has no argument {at}: {other:?}"),
    };
    let sols = kb.resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    sols.iter()
        .filter(|sol| sol.is_definite())
        .map(|sol| {
            let v = kb.reify_value(&arg, &sol.subst);
            anthill_core::persistence::print::TermPrinter::new(kb).print_value(&v)
        })
        .collect()
}

/// A BODY THAT FIXES A BOUND'S VARIABLE IS REFUSED, naming it as the head spells it, one report
/// each: a written `?t`, a top-level unwritten slot in both spellings of the column (proposal 060
/// §2.1; WI-743's `sig_bare` and `par_bare`, whose bodies were `[a()]`), a nested one, one past a
/// tuple's component, an anonymous `?` at the top and nested, an alias's open `?` and an alias's
/// tie.
///
/// THE CONTROL: the same bodies under a head that writes the type load and answer it; a `?` at
/// no sort's parameter — the column's whole type, a tuple's component — writes no type, and the
/// body gives it one; and a variable the body leaves alone is fixed at each citation, at `Int64`
/// and at `String` in one clause.
#[test]
fn a_body_that_fixes_a_bound_variable_is_refused() {
    let ns = "dapcn.s3.fix";
    for (what, rule, message) in [
        (
            "a variable the head writes",
            "rule pinT(?x: Wrap[T = ?t]) :- ?x <=> wrap(v: 5)",
            "type mismatch in pinT.?t (rule-type-parameter): expected ?t, got Int64",
        ),
        (
            "a slot the head leaves unwritten",
            "rule sig_bare(?w: List) :- ?w <=> [a()]",
            "type mismatch in sig_bare.w.T (rule-type-parameter): expected w.T, got Letter",
        ),
        (
            "the same slot in the parameter form",
            "rule par_bare(w: List) :- w <=> [a()]",
            "type mismatch in par_bare.w.T (rule-type-parameter): expected w.T, got Letter",
        ),
        (
            "a nested unwritten slot",
            "rule nested(?x: List[T = List]) :- ?x <=> [[1]]",
            "type mismatch in nested.x.T.T (rule-type-parameter): expected x.T.T, got Int64",
        ),
        (
            "a slot past a tuple's component",
            "rule inTuple(?x: (List, Int64)) :- ?x <=> ([1], 2)",
            "type mismatch in inTuple.?T (rule-type-parameter): expected ?T, got Int64",
        ),
        (
            "an anonymous `?`",
            "rule anon(?x: List[T = ?]) :- ?x <=> [1]",
            "type mismatch in anon.x.T (rule-type-parameter): expected x.T, got Int64",
        ),
        (
            "a nested anonymous `?`",
            "rule anonNest(?x: List[T = List[T = ?]]) :- ?x <=> [[1]]",
            "type mismatch in anonNest.x.T.T (rule-type-parameter): expected x.T.T, got Int64",
        ),
        (
            "an alias's open `?`",
            "rule sm(?p: Same) :- ?p <=> [1]",
            "type mismatch in sm.p.T (rule-type-parameter): expected p.T, got Int64",
        ),
        (
            "an alias's tie",
            "rule twFix(?p: Two) :- ?p <=> pr(a: 1, b: 2)",
            "type mismatch in twFix.?a (rule-type-parameter): expected ?a, got Int64",
        ),
    ] {
        let errs = load_errors_of(&program(ns, &format!("  {rule}\n")));
        assert_eq!(errs.len(), 1, "{what}: one report: {errs:#?}");
        assert!(errs[0].contains(message), "{what}: {errs:#?}");
    }
    let src = program(
        ns,
        "  rule pinT(?x: Wrap[T = Int64]) :- ?x <=> wrap(v: 5)\n  \
         rule pinL(?x: List[T = Int64]) :- ?x <=> [1]\n  \
         rule nested(?x: List[T = List[T = Int64]]) :- ?x <=> [[1]]\n  \
         rule wholeQ(?x: ?) :- ?x <=> 1\n  \
         rule tupleQ(?x: (a: ?, b: Int64)) :- ?x <=> (a: 1, b: 2)\n  \
         rule anyL(?x: List) :- true\n  \
         rule both(?n) :- anyL([1]), anyL([\"s\"]), ?n <=> 1\n",
    );
    let mut kb = load_kb_with(&src);
    assert_eq!(answers_at(&mut kb, &format!("{ns}.pinT(?x)"), 0), ["wrap(v: 5)"], "pinT");
    assert_eq!(answers_at(&mut kb, &format!("{ns}.pinL(?x)"), 0), ["[1]"], "pinL");
    assert_eq!(answers_at(&mut kb, &format!("{ns}.nested(?x)"), 0), ["[[1]]"], "nested");
    assert_eq!(answers_at(&mut kb, &format!("{ns}.wholeQ(?x)"), 0), ["1"], "the whole type `?`");
    assert_eq!(answers_at(&mut kb, &format!("{ns}.tupleQ(?x)"), 0), ["(a: 1, b: 2)"], "a component `?`");
    assert_eq!(query_unary(&mut kb, &format!("{ns}.both")).len(), 1, "two citations, two types");
}

/// COLUMNS THE HEAD LEAVES UNTIED ARE NOT TIED: `same(?x: List, ?y: List)` is two slots, `x.T` and
/// `y.T`, and a body that equates its columns is refused; nested, `x.T.T` and `y.T.T`, told apart
/// by their ways. Tied by a written variable, it loads.
/// Tied by a PROJECTION, `?y: List[T = x.T]`, it loads too, in both spellings of the column, and
/// the tie is the relation's: a citation at two element types is refused, at a rule goal and at a
/// query alike, where the untied relation answers. A query is typed as a rule body is since 077
/// S3.5c item 6; before it the query answered nothing.
#[test]
fn a_projection_ties_a_column_to_another() {
    let ns = "dapcn.s3.tie";
    for (rule, message) in [
        (
            "rule same(?x: List, ?y: List) :- ?x <=> ?y",
            "type mismatch in same.y.T (rule-type-parameter): expected y.T, got x.T",
        ),
        (
            "rule sameN(?x: List[T = List], ?y: List[T = List]) :- ?x <=> ?y",
            "type mismatch in sameN.y.T.T (rule-type-parameter): expected y.T.T, got x.T.T",
        ),
    ] {
        let errs = load_errors_of(&program(ns, &format!("  {rule}\n")));
        assert_eq!(errs.len(), 1, "one report: {errs:#?}");
        assert!(errs[0].contains(message), "untied columns: {errs:#?}");
        assert!(!errs[0].contains("render alike"), "two slots told apart: {errs:#?}");
    }
    let src = program(
        ns,
        "  rule tied(?x: List[T = ?t], ?y: List[T = ?t]) :- ?x <=> ?y\n  \
         rule same(?x: List, ?y: List[T = x.T]) :- ?x <=> ?y\n  \
         rule pf(x: List, y: List[T = x.T]) :- x <=> y\n  \
         rule sameT(?x: List, ?y: List[T = x.T]) :- true\n  \
         rule untied(?x: List, ?y: List) :- true\n  \
         rule useU(?n) :- untied([1], [\"s\"]), ?n <=> 1\n",
    );
    let mut kb = load_kb_with(&src);
    for rule in ["tied", "same", "pf"] {
        assert_eq!(answers_at(&mut kb, &format!("{ns}.{rule}([1, 2], ?y)"), 1), ["[1, 2]"], "{rule}");
    }
    assert_eq!(pattern_answer_counts(&mut kb, &format!("{ns}.sameT([1], [2])")), (1, 1), "one type");
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, &format!("{ns}.sameT([1], [\"s\"])")),
        &["expected Int64, got String"],
        "two, at a query",
    );
    assert_eq!(pattern_answer_counts(&mut kb, &format!("{ns}.untied([1], [\"s\"])")), (1, 1), "untied");
    assert_eq!(query_unary(&mut kb, &format!("{ns}.useU")).len(), 1, "untied, at a rule goal");
    assert_refused_naming(
        &load_errors_of(&program(
            ns,
            "  rule sameT(?x: List, ?y: List[T = x.T]) :- true\n  \
             rule useT(?n) :- sameT([1], [\"s\"]), ?n <=> 1\n",
        )),
        &["expected Int64, got String"],
        "the tie at a rule goal",
    );
}

/// A PROJECTION READS THE WHOLE TYPE WRITTEN AT ITS SLOT, its open slots shared: `?e: x.T` is the
/// element of `x`'s list, and through a nested `List` it is a list whose element is `x`'s nested
/// slot. A chain is followed in any order the columns are written in. Through a chain the slot is
/// still `x.T`: a body that fixes it is refused naming the slot the chain ends at.
#[test]
fn a_projection_reads_what_its_column_writes() {
    let ns = "dapcn.s3.read";
    let src = program(
        ns,
        "  rule elem(?x: List, ?e: x.T) :- ?x <=> [?e]\n  \
         rule np(?x: List[T = List], ?y: x.T) :- ?x <=> [?y]\n  \
         rule ch(?x: List, ?y: List[T = x.T], ?z: List[T = y.T]) :- ?x <=> ?y, ?y <=> ?z\n  \
         rule chBack(?x: List, ?z: List[T = y.T], ?y: List[T = x.T]) :- ?x <=> ?y, ?y <=> ?z\n",
    );
    let mut kb = load_kb_with(&src);
    // A citation at another type is refused where it is read, at a query as at a rule goal: a
    // query is typed as a rule body is (077 S3.5c item 6). Before item 6 the query answered
    // nothing.
    assert_eq!(answers_at(&mut kb, &format!("{ns}.elem([7], ?e)"), 1), ["7"], "an element");
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, &format!("{ns}.elem([1], \"s\")")),
        &["elem._2 (rule-column): expected Int64, got String"],
        "its type",
    );
    assert_eq!(answers_at(&mut kb, &format!("{ns}.np([[1]], ?y)"), 1), ["[1]"], "a nested slot");
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, &format!("{ns}.np([[1]], [\"s\"])")),
        &["expected Int64, got String"],
        "shared",
    );
    for (rule, why) in [
        ("rule useE(?n) :- elem([1], \"s\"), ?n <=> 1", "its type, at a rule goal"),
        ("rule useN(?n) :- np([[1]], [\"s\"]), ?n <=> 1", "shared, at a rule goal"),
    ] {
        assert_refused_naming(
            &load_errors_of(&program(
                ns,
                &format!(
                    "  rule elem(?x: List, ?e: x.T) :- ?x <=> [?e]\n  \
                     rule np(?x: List[T = List], ?y: x.T) :- ?x <=> [?y]\n  {rule}\n"
                ),
            )),
            &["expected Int64, got String"],
            why,
        );
    }
    for (rule, at) in [("ch", 2), ("chBack", 1)] {
        assert_eq!(answers_at(&mut kb, &format!("{ns}.{rule}([1, 2], ?u, ?v)"), at), ["[1, 2]"], "{rule}");
    }
    let errs = load_errors_of(&program(
        ns,
        "  rule chBad(?x: List, ?z: List[T = y.T], ?y: List[T = x.T]) :- ?x <=> ?y, ?y <=> ?z, ?z <=> [1]\n",
    ));
    assert_eq!(errs.len(), 1, "one report: {errs:#?}");
    assert!(
        errs[0].contains("type mismatch in chBad.x.T (rule-type-parameter): expected x.T, got Int64"),
        "{errs:#?}"
    );
}

/// A PROJECTION THAT READS NO TYPE IS REFUSED WHERE IT IS WRITTEN: a column with no bound, a type
/// with no such parameter, a type with none at all, what a tuple is built of (`x.fields`, which
/// loaded clean, the tuple's field list read as a type — found by hand), a projection of its own
/// column, and a cycle — reported at each projection it runs through. One written in a type the
/// loader refuses goes with it: the type's refusal is the one report (it crashed the loader, found
/// by hand). A field's label in the head is no column (`wrap(v: ?x)`'s `v`): `v.T` is any name
/// there, and unresolved — it was read as a projection off a column `v` with no type.
#[test]
fn a_projection_that_names_no_type_is_refused() {
    let ns = "dapcn.s3.perr";
    for (what, rule, reports) in [
        (
            "no bound",
            "rule e1(?x, ?y: List[T = x.T]) :- true",
            vec!["`x.T` names no type here: the head writes no type for `x` to read a parameter of"],
        ),
        (
            "no such parameter",
            "rule e2(?x: List, ?y: List[T = x.U]) :- true",
            vec!["`x.U` names no type here: `x`'s type `List[T = ?T]` has no parameter `U`"],
        ),
        (
            "no parameter at all",
            "rule e5(?x: Int64, ?y: List[T = x.T]) :- true",
            vec!["`x.T` names no type here: `x`'s type `Int64` has no parameter `T`"],
        ),
        (
            "a tuple's own structure",
            "rule e7(?x: (a: Int64, b: String), ?y: List[T = x.fields]) :- true",
            vec!["`x.fields` names no type here: `x`'s type `(a: Int64, b: String)` has no parameter `fields`"],
        ),
        (
            "its own column",
            "rule e4(?x: List[T = x.T]) :- true",
            vec!["`x.T` names no type here: the projections it is read through come back to it"],
        ),
        (
            "a cycle",
            "rule e3(?x: List[T = y.T], ?y: List[T = x.T]) :- true",
            vec![
                "`y.T` names no type here: the projections it is read through come back to it",
                "`x.T` names no type here: the projections it is read through come back to it",
            ],
        ),
    ] {
        let src = program(ns, &format!("  {rule}\n"));
        let errs = load_errors_of(&src);
        assert_eq!(errs.len(), reports.len(), "{what}: {errs:#?}");
        for (err, report) in errs.iter().zip(&reports) {
            // Located at the projection it names: the text between the report's first backticks.
            let projection = report.split('`').nth(1).expect("the report names a projection");
            let located = format!("{}: {report}", written_at(&src, rule, projection));
            assert!(err.contains(&located), "{what}: `{located}` in {errs:#?}");
        }
    }
    let errs = load_errors_of(&program(ns, "  rule e6(?x: List, ?y: List[T = x.T].N) :- true\n"));
    assert_eq!(errs.len(), 1, "a projection in a refused type: {errs:#?}");
    assert!(errs[0].contains("expected a well-formed type projection"), "{errs:#?}");
    let errs = load_errors_of(&program(ns, "  rule e8(wrap(v: ?x), ?y: List[T = v.T]) :- true\n"));
    assert_eq!(errs.len(), 1, "a field's label: {errs:#?}");
    assert!(errs[0].contains("unresolved type name 'v.T'"), "a field's label is no column: {errs:#?}");
}

/// Where `needle` is first written inside `rule` in `src`, as a located error renders it:
/// `line:col`.
fn written_at(src: &str, rule: &str, needle: &str) -> String {
    let at = src.find(rule).expect("the rule is written") + rule.find(needle).expect("the needle is in the rule");
    let line = src[..at].matches('\n').count() + 1;
    let col = at - src[..at].rfind('\n').map_or(0, |n| n + 1) + 1;
    format!("{line}:{col}")
}

/// A GUARD'S VARIABLES ARE QUANTIFIED, AND AN EQUATION'S; A DECLARED PARAMETER IS LEFT AS IT WAS.
/// `?e`, which `Tagger[C = A, Out = ?e]` names, is rigid in the body as the guarded `A` is (077
/// S3.4; kernel-language §5.3): a body that makes `?o` a list of `Int64`s is refused, "expected ?e,
/// got Int64". S3.2 left it to the requirement's routing, and the clause loaded and answered `[5]`.
/// A body that fixes nothing of it answers, cited at an `IT`. A declared parameter is S2's, spelled
/// as declared, guard or none. An equation's and a `===` law's bound variables are quantified in
/// the condition where the caller passes the value the bound types (user, 2026-12-05): `lawP` and
/// `eqG`, whose conditions fix `?t`, are refused. Their heads project off the left side's columns
/// in both spellings. A constraint's goals clause is not quantified, which nothing cites: its
/// variables' types are decided by its goals.
///
/// FAILS with a guard's variables not quantified (measured 2026-12-05): the body that makes `?o` a
/// list of `Int64`s loads. FAILS with an equation's bound variables flexible: `lawP` and `eqG` load.
/// The rest passes either way.
///
/// Fails under 077 S3.5c's [Q] (a constraint's guard runs its goals untyped, lowered as before);
/// the design doc's "S3.5c — built" has the table. Since 077 S3.5e the body that fixes nothing of
/// `?e` answers at an `IT` because `IT`'s provision gives `?e` (question 9 (a)); before, the fill
/// read the element type off the value. FAILS with the guard's elements not met (MG): it answers
/// nothing (MEASURED 2026-12-09).
#[test]
fn a_guards_and_an_equations_bound_variables_are_quantified() {
    let ns = "dapcn.s3.left";
    let tagger = "  sort Tagger\n    sort C = ?\n    sort Out = ?\n    operation tag(x: C) -> Out\n  end\n  \
                  sort IT\n    entity it(n: Int64)\n    provides Tagger[C = IT, Out = Int64]\n    \
                  operation tag(x: IT) -> Int64 = 1\n  end\n";
    let errs = load_errors_of(&program(
        ns,
        &format!("{tagger}  rule outs[A](?x: A, ?o: List[T = ?e]) :- Tagger[C = A, Out = ?e], ?o <=> [5]\n"),
    ));
    assert_eq!(errs.len(), 1, "a guard's `?e`: one report: {errs:#?}");
    assert!(
        errs[0].contains("type mismatch in outs.?e (rule-type-parameter): expected ?e, got Int64"),
        "a guard's `?e`: {errs:#?}"
    );
    let mut kb = load_kb_with(&program(
        ns,
        &format!("{tagger}  rule outs[A](?x: A, ?o: List[T = ?e]) :- Tagger[C = A, Out = ?e], ?o <=> []\n"),
    ));
    assert_eq!(
        answers_at(&mut kb, &format!("{ns}.outs({ns}.IT.it(n: 1), ?o)"), 1),
        ["nil"],
        "a guard's `?e`, the body fixing nothing of it",
    );
    for (what, rule, message) in [
        (
            "a declared parameter",
            "rule d2[T](?x: List[T = T], ?y: List[T = T]) :- ?x <=> [1], ?y <=> [2]".to_owned(),
            "type mismatch in d2.T (rule-type-parameter): expected T, got Int64",
        ),
        (
            "a declared parameter beside a guard",
            format!("{tagger}  rule outs[A, B](?x: A, ?o: List[T = B]) :- Tagger[C = A], ?o <=> [5]"),
            "type mismatch in outs.B (rule-type-parameter): expected B, got Int64",
        ),
    ] {
        let errs = load_errors_of(&program(ns, &format!("  {rule}\n")));
        assert_eq!(errs.len(), 1, "{what}: one report: {errs:#?}");
        assert!(errs[0].contains(message), "{what}: {errs:#?}");
    }
    let errs = load_errors_of(&program(
        ns,
        "  rule lawP(?x: Wrap[T = ?t]) === ?x :- ?x <=> wrap(v: 5)\n  \
         rule eqG(?x: List[T = ?t]) = ?x :- ?x <=> [1]\n",
    ));
    assert_eq!(errs.len(), 2, "a law's and an equation's `?t`: {errs:#?}");
    for (err, owner) in errs.iter().zip(["lawP", "eqG"]) {
        let message = format!("type mismatch in {owner}.?t (rule-type-parameter): expected ?t, got Int64");
        assert!(err.contains(&message), "{owner}: {errs:#?}");
    }
    // An equation's head projects as a relation's does, off its left side's columns in both
    // spellings: `x` named in the parameter form is a column there too. It was refused,
    // "unresolved type name 'x.T'", where `?x` loaded (found by review). Loading is what is
    // measured: such an equation does not fire at a typed column even written in full
    // (`?x: List[T = Int64]`), which S3.2 does not touch.
    for (rule, column) in [("eqV", "?x: List, ?y: List[T = x.T]"), ("eqP", "x: List, y: List[T = x.T]")] {
        load_kb_with(&program(
            ns,
            &format!(
                "  operation {rule}(x: List[T = Int64], y: List[T = Int64]) -> Int64 = 0\n  \
                 rule {rule}({column}) <=> 3 @[simp]\n"
            ),
        ));
    }
    // A constraint's goals clause has bounds, its variables' written types, and nothing cites it:
    // the constraint is decided against the facts. The type is written in full: a value of `pl`,
    // whose column has no type, is no proven `List[Int64]` by `?x: List` (WI-20261221-KRBX3). (Quantified,
    // it panicked the loader — the clause has no rule a message could name; found by review.)
    let cons = "  fact pl([1])\n  fact pl([\"s\"])\n  rule q(?y: List[T = Int64]) :- pl(?y)\n";
    load_kb_with(&program(ns, &format!("{cons}  constraint holds: no ?x: pl(?x: List[T = Int64]), q(?x), ?x = [7] -: true\n")));
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{cons}  constraint broken: no ?x: pl(?x: List[T = Int64]), q(?x) -: true\n"))),
        &["integrity constraint", "broken", "violated"],
        "a constraint over a typed variable, decided against the facts",
    );
}

/// THE ALIAS'S TIE IS THE RELATION'S: `?p: Two` is `Pair[A = ?a, B = ?a]`, one variable at both
/// slots, so a pair of two types is no `Two` — where `Pair[A = ?, B = ?]` is two slots and holds
/// it. The pair of two types is refused where the query is read, as in a clause (077 S3.5c item
/// 6, decided with the user 2026-12-07); before, the query typed, and answered nothing.
#[test]
fn an_aliass_tie_is_kept() {
    let ns = "dapcn.s3.alias";
    let rules = "  rule tw(?p: Two) :- true\n  rule two(?p: Pair[A = ?, B = ?]) :- true\n";
    let mut kb = load_kb_with(&program(ns, rules));
    assert_eq!(pattern_answer_counts(&mut kb, &format!("{ns}.tw({ns}.Pair.pr(a: 1, b: 2))")), (1, 1), "one type");
    let words = "pr.b (entity-field): expected Int64, got String";
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, &format!("{ns}.tw({ns}.Pair.pr(a: 1, b: \"s\"))")),
        &[words],
        "two, at a query",
    );
    assert_refused_naming(
        &load_errors_of(&program(ns, &format!("{rules}  rule twS(?n) :- tw(Pair.pr(a: 1, b: \"s\")), ?n <=> 1\n"))),
        &[words],
        "two, in a clause",
    );
    assert_eq!(pattern_answer_counts(&mut kb, &format!("{ns}.two({ns}.Pair.pr(a: 1, b: \"s\"))")), (1, 1), "untied");
}

/// S2'S CITATION MESSAGES KEEP THEIR SPELLING: the type a citation leaves open is shown as the
/// citation reads it, `List[T = ?T]` — the spelled names are the body's rigids', and `x` is no
/// column of the citing clause.
#[test]
fn a_citations_message_keeps_its_spelling() {
    let ns = "dapcn.s3.cite";
    assert_refused_naming(
        &load_errors_of(&program(ns, "  rule open1(?x: List) :- true\n  rule cOpen(?n) :- open1(?x), ?n <=> 1\n")),
        &["`open1`'s column `_1` is left open at this goal: it is `List[T = ?T]`, and nothing fixes its `T`"],
        "a goal that leaves the slot open",
    );
}
