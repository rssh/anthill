//! 077 S3b step 6b++ (proposal 077 §9; WI-20261127-V69PS) — A SORT CHECKED ONLY AT LOAD.
//! Decided with the user (2026-12-14): "No, typer only", "Refuse at load", "Into 6b++", "Refuse
//! in scopes too", "Yes, in 6b++", "Yes, at the citation", "Yes, at the call"; and "WE HAVE NO
//! DOMAIN, IT SHOULD BE ELIMINATED !!!".
//!
//! A sort with no constructors on which no operation is declared — a marker, `sort Marker[T] end`,
//! whose values are those of the sorts that require it at a type, or `sort Base end` — gets a
//! `SortDomain` provider whose `check` and `fill` hold of any value, and a column at its type runs
//! no test. The typer checks such a type at load instead. It refuses:
//!  * a construction or a call whose sort neither requires nor provides the type, at each
//!    position a value meets a type;
//!  * a value with no type there (from a column with no written type), and one
//!    that reaches the type through another variable, a generic position or a type built of it;
//!  * the same in a negation or a branch;
//!  * a citation that fixes a sort's parameter at such a type, where a clause of the sort narrows
//!    a value with no type only with a test at that parameter;
//!  * a call that fixes an operation's parameter so, where its body passes it to such a clause.
//!
//! SINCE PROPOSAL 077.1 STAGE 3 such a sort provides no `SortDomain`. So the last two refusals are
//! the ordinary one, of a requirement that nothing provides: a clause that tests a value at its
//! sort's parameter writes `SortDomain[A]`, and an operation writes `requires SortDomain[X]`. What
//! kept which clause and which operation relied on a parameter went with it.
//!
//! The same step made a membership test (`SortDomain`, `Fillable`) answered at its type's own sort:
//! a sort whose requirement has no provider has no domain, where a marker's provider answered it
//! through the requirement.
//!
//! BACK-OUTS, measured at these rows (2026-12-15; one build, a switch per part, removed after;
//! `docs/design/077-s3b-check-member.md`, "S3b.6b++ — the rows rewritten", has the runs). Each row
//! names the switches that fail it; it passes the others by design, and the earlier letters of the
//! step (`wi_v69ps_s3b6pp_provider_chains_test`) fail none of them. [TO] the marker's whole-type
//! test and `Base`'s outer-type test derived again, as at 6b+ (the typer's part keys on the
//! provider, so it is off too); [TT] the typer's part alone off; [TF] the flow judge off; [CI] and [CA],
//! the citation's and the call's own check off, both gone with proposal 077.1 stage 3; [ME] a membership test answered at a wider type.

use crate::common::{
    assert_refused_naming, interp_for, load_errors_of, load_kb_with, pattern_answer_counts, pattern_last_ints,
    query_pattern_refusals, shown_rows,
};
use anthill_core::kb::KnowledgeBase;

/// The values the rows read: `vals` holds a `Tag` (which requires `Marker[Int64]`), an `STag`
/// (which requires `Marker[String]`) and an `Int64`, so no type is shared by its second column.
/// One column at each type. Each row loads this base with its own part ([`program`]).
const BASE: &str = r#"
namespace s3b6t
  import anthill.prelude.{Int64, String, Error, EmptyStream, List}
  import anthill.prelude.List.{cons, nil}
  import anthill.reflect.{SortDomain, SortDomainFill, Term}
  sort Marker[T] end
  sort Other[T] end
  sort Base end
  -- Providers of `Marker`: a typed variable at a sort needs what the sort requires (proposal
  -- 077.1 §6).
  sort MarkerProvider
    provides Marker[Int64]
    provides Marker[String]
  end
  sort Tag
    entity tag(n: Int64)
    requires Marker[Int64]
  end
  sort STag
    entity stag(s: String)
    requires Marker[String]
  end
  sort Boom
    entity boom(s: String)
    requires Base
  end
  sort Box
    entity box(v: Marker[Int64])
  end
  sort Wrap[T]
    entity w
    rule el(?x: T) :- true
  end
  fact vals("tag", tag(1))
  fact vals("stag", stag("a"))
  fact vals("one", 1)
  rule col(?x: Marker[Int64]) :- true
  rule colS(?x: Marker[String]) :- true
  rule colO(?x: Other[Int64]) :- true
  rule colB(?x: Base) :- true
  rule colT(?x: Tag) :- true
  rule colBox(?x: Box) :- true
  rule tagVal(?t, ?x: Tag) :- vals(?t, ?x)
PART
end
"#;

/// Sorts whose clauses read a value with no type, `vals`'s, at their parameter, proved there by a
/// written `check` (077 S3b), and operations that pass a parameter of their own to them: what a
/// citation and a call fix.
const FWD: &str = r#"
  sort Fwd[A]
    entity fwd
    rule go(?t) :- SortDomain[A], vals(?t, ?x), SortDomain[A].narrowAndFill(?x, ?y), Wrap[A].el(?y)
    rule goOn(?t) :- SortDomain[A], go(?t)
    operation cntIn() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[A] = go.takeN(5).length()
    operation cntIn2() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[A] = cntIn()
  end
  sort Fwd2[B]
    entity fwd2
    rule go2(?t) :- SortDomain[B], Fwd[B].go(?t)
    operation viaB() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[B] = cnt[B]()
  end
  operation cnt[X]() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[X] = Fwd[X].go.takeN(5).length()
  operation cntOf[X](x: X) -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[X] = Fwd[X].go.takeN(5).length()
  operation via[Y]() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[Y] = cnt[Y]()
  operation app[P](f: (P) -> Int64 @ {Error, Error[EmptyStream]}, p: P) -> Int64 effects {Error, Error[EmptyStream]} = f(p)
"#;

/// [`BASE`] with `part` inside its namespace.
fn program(part: &str) -> String {
    BASE.replace("PART\n", &format!("{part}\n"))
}

/// The answers of the unary relation `s3b6t.<name>`, each asserted definite, as printed.
fn answers_in(kb: &mut KnowledgeBase, name: &str) -> Vec<String> {
    let rows = shown_rows(kb, &format!("s3b6t.{name}"));
    rows.iter()
        .map(|(answer, definite)| {
            assert!(*definite, "{name}: a definite answer, got {rows:?}");
            answer.clone()
        })
        .collect()
}

/// `(definite answers, answers)` of the goal `s3b6t.<goal>`.
fn counts(kb: &mut KnowledgeBase, goal: &str) -> (usize, usize) {
    pattern_answer_counts(kb, &format!("s3b6t.{goal}"))
}

/// Each `(part, words)`: [`BASE`] with `part` is refused at load, naming every one of `words`.
fn each_refused(cases: &[(&str, &[&str])]) {
    for (part, words) in cases {
        assert_refused_naming(&load_errors_of(&program(part)), words, part);
    }
}

/// What stage 3 of proposal 077.1 says of a value that the load has not typechecked, at `Marker[Int64]`.
const NO_TEST: &str = "expected a value that the load has typechecked: `Marker[T = Int64]` provides no `SortDomain`";

/// What the refusal of a value from a column with no written type at `Marker[Int64]` says, past the
/// position it names. Such a column has no type, whatever its facts hold (proposal 060 §2, §3).
const NO_TYPE: &[&str] = &[NO_TEST, "whose column has no written type"];
/// What the refusal of a written test at `Marker[Int64]` says.
const NO_PROVIDER: &[&str] =
    &["no provider answers `anthill.reflect.SortDomain[T = s3b6t.Marker[T = anthill.prelude.Int64]]`"];

/// A CONSTRUCTION OF ANOTHER SORT IS REFUSED AT LOAD, at each position a value meets the type: a
/// rule's column, an entity's field (in a rule and in a fact), `SortDomain[T = …].check` and
/// `.fill`, a generic column its bracket puts at the type, a rule with no type on its column that
/// passes the value to one, an operation's parameter, and a query's goal. `stag(s: "a")` is an
/// `STag`, which requires `Marker[String]` and not `Marker[Int64]`; `tag(n: 1)` is no
/// `Marker[String]`, no `Other[Int64]` and no `Base`. Until 6b++ each loaded and the run time's
/// test refused the value when it ran (6b's whole-type test, `Base`'s outer-type test). So is a
/// variable that holds one at an entity's field (`?x <=> stag("a"), ?y <=> box(v: ?x)`), as the
/// construction written there is: found by the step's review (2026-12-15), where it loaded.
///
/// FAILS under [TO] and [TT]: each loads. FAILS under [FV] too, the variable at the field alone
/// (the field's refusal of a variable backed out).
#[test]
fn a_construction_of_another_sort_is_refused_where_it_meets_the_type() {
    const STAG: &[&str] = &["expected Marker[T = Int64], got STag"];
    each_refused(&[
        ("  rule p() :- col(stag(\"a\"))", &["col._1 (rule-column): expected Marker[T = Int64], got STag"]),
        ("  rule p() :- colS(tag(1))", &["colS._1 (rule-column): expected Marker[T = String], got Tag"]),
        ("  rule p() :- colO(tag(1))", &["colO._1 (rule-column): expected Other[T = Int64], got Tag"]),
        ("  rule p() :- colB(tag(1))", &["colB._1 (rule-column): expected Base, got Tag"]),
        ("  rule p() :- colBox(box(v: stag(\"a\")))", &["box.v (entity-field): expected Marker[T = Int64], got STag"]),
        ("  fact holdsB(box(v: stag(\"a\")))", STAG),
        (
            "  rule p(?y) :- ?x <=> stag(\"a\"), ?y <=> box(v: ?x)",
            &["box.v (entity-field): expected Marker[T = Int64], got STag"],
        ),
        ("  rule p() :- SortDomain[Marker[Int64]].check(stag(\"a\"), [], ?)", &["check._1 (rule-column)", STAG[0]]),
        ("  rule p() :- SortDomainFill[Marker[Int64]].fill(stag(\"a\"))", &["fill._1 (rule-column)", STAG[0]]),
        ("  rule p() :- Wrap[Marker[Int64]].el(stag(\"a\"))", &["el._1 (rule-column)", STAG[0]]),
        ("  rule r(?x) :- col(?x)\n  rule p() :- r(stag(\"a\"))", &[NO_TEST, "it comes from the rule's own head"]),
        (
            "  operation takeM(x: Marker[Int64]) -> Int64 = 1\n  rule p(?r) :- ?r <=> takeM(stag(\"a\"))",
            &["takeM.x (op-arg): expected Marker[T = Int64], got STag"],
        ),
    ]);
    let mut kb = load_kb_with(&program(""));
    assert_refused_naming(&query_pattern_refusals(&mut kb, "s3b6t.col(s3b6t.STag.stag(\"a\"))"), STAG, "a query");
}

/// THE CONTROL: A CONSTRUCTION OF A SORT THAT REQUIRES THE TYPE LOADS, AND HOLDS, at the same
/// positions: `tag(n: 1)` at `Marker[Int64]`, `stag(s: "a")` at `Marker[String]`, `boom(s: "b")` at
/// `Base`; and a variable that holds `tag(n: 1)` at `box`'s field (`p8`). Passes under every switch
/// by design.
#[test]
fn a_construction_of_a_sort_that_requires_the_type_holds() {
    let mut kb = load_kb_with(&program(
        "  rule p1() :- col(tag(1))
  rule p2() :- colS(stag(\"a\"))
  rule p3() :- colB(boom(\"b\"))
  rule p4() :- colBox(box(v: tag(1)))
  rule p5() :- Wrap[Marker[Int64]].el(tag(1))
  operation takeM(x: Marker[Int64]) -> Int64 = 1
  rule p7(?r) :- ?r <=> takeM(tag(1))
  rule p8() :- ?x <=> tag(1), ?y <=> box(v: ?x), colBox(?y)",
    ));
    for p in ["p1()", "p2()", "p3()", "p4()", "p5()", "p8()"] {
        assert_eq!(counts(&mut kb, p), (1, 1), "{p}");
    }
    assert_eq!(pattern_last_ints(&mut kb, "s3b6t.p7(?r)"), [1]);
}

/// A COLUMN AT THE TYPE RUNS NO TEST: `SortDomain[Marker[Int64]].check` holds of a variable with no
/// value, with no goal left. ITS `fill` GIVES NO VALUE (proposal 077.1 §1): asked of such a
/// variable, `col`, `colB`, `el` at `Marker[Int64]` and `SortDomainFill[T = Marker[Int64]].fill`
/// each answer once, the variable with no value, and the answer waits for the `fill`. From 6b++ to
/// 077.1's stage 2 the `fill` held too, and the answer was definite.
///
/// FAILS under [TO]: the check waits.
#[test]
fn a_column_at_the_type_runs_no_test() {
    let mut kb = load_kb_with(&program(
        "  rule wl(?x: Marker[Int64]) :- Wrap[Marker[Int64]].el(?x)
  rule fl(?x) :- SortDomainFill[Marker[Int64]].fill(?x)",
    ));
    for goal in ["col(?x)", "colB(?x)", "wl(?x)", "fl(?x)"] {
        assert_eq!(counts(&mut kb, goal), (0, 1), "{goal}");
    }
    each_refused(&[
        (
            "  rule ch(?x) :- SortDomain[Marker[Int64]].check(?x, [], ?)",
            &["no provider answers `anthill.reflect.SortDomain[T = s3b6t.Marker[T = anthill.prelude.Int64]]`"],
        ),
        (
            "  rule cb() :- SortDomain[Base].check(boom(\"b\"), [], ?)",
            &["no provider answers `anthill.reflect.SortDomain[T = s3b6t.Base]`"],
        ),
    ]);
}

/// A VALUE WITH NO TYPE IS REFUSED AT LOAD where it meets the type: nobody writes the type of
/// `vals`'s second column, and nothing at run time would tell its `Tag` from its `STag` or its
/// `1`. The same positions as the constructions' row, a head's bound and a relation of rules
/// (`src`) too, and a value read through a column at `Term`, which tests nothing. Until 6b++ the
/// run time's test answered "tag" alone.
///
/// FAILS under [TO] and [TT]: each loads.
#[test]
fn a_value_of_some_type_is_refused_where_it_meets_the_type() {
    let with = |position: &'static str| -> Vec<&'static str> {
        let mut words = vec![position];
        words.extend_from_slice(NO_TYPE);
        words
    };
    let cases: Vec<(&str, Vec<&str>)> = vec![
        ("  rule q(?t) :- vals(?t, ?x), col(?x)", with("col._1 (rule-column)")),
        ("  rule q(?t, ?x: Marker[Int64]) :- vals(?t, ?x)", with("q.x (rule-bound)")),
        ("  rule q(?t) :- vals(?t, ?x), SortDomain[Marker[Int64]].check(?x, [], ?)", NO_PROVIDER.to_vec()),
        // A `fill` goal does nothing for a variable with a value (proposal 060 §1), so it proves nothing.
        (
            "  rule q(?t) :- vals(?t, ?x), SortDomainFill[Marker[Int64]].fill(?x), col(?x)",
            with("col._1 (rule-column)"),
        ),
        ("  rule q(?t) :- vals(?t, ?x), Wrap[Marker[Int64]].el(?x)", with("el._1 (rule-column)")),
        ("  rule q(?t) :- vals(?t, ?x), colBox(box(v: ?x))", with("box.v (entity-field)")),
        (
            "  operation takeM(x: Marker[Int64]) -> Int64 = 1\n  rule q(?t, ?r) :- vals(?t, ?x), ?r <=> takeM(?x)",
            with("takeM.x (op-arg)"),
        ),
        ("  rule tv(?t, ?x: Term) :- vals(?t, ?x)\n  rule q(?t) :- tv(?t, ?x), col(?x)", vec![NO_TYPE[0], "it comes from `tv`, whose column is at `Term` there, and `Term` takes every value"]),
        ("  rule src(?x) :- vals(?t, ?x)\n  rule q(?x) :- src(?x), col(?x)", with("col._1 (rule-column)")),
        (
            "  rule q(?t) :- vals(?t, ?x), colB(?x)",
            vec!["expected a value that the load has typechecked: `Base` provides no `SortDomain`", NO_TYPE[1]],
        ),
    ];
    for (part, words) in &cases {
        assert_refused_naming(&load_errors_of(&program(part)), words, part);
    }
}

/// THE CONTROL: THE WAY OUT IS A TEST AT A TYPE THAT HAS ONE. A column at `Tag` (`tagVal`, or
/// `colT` before or after), or `<=>` against a construction, narrows `vals`'s value first, and the
/// clause answers "tag" alone. Passes under every switch by design.
#[test]
fn the_way_out_is_a_test_at_a_type_that_has_one() {
    let mut kb = load_kb_with(&program(
        "  rule q1(?t) :- tagVal(?t, ?x), col(?x)
  rule q2(?t) :- tagVal(?t, ?x), colBox(box(v: ?x))",
    ));
    for q in ["q1", "q2"] {
        assert_eq!(answers_in(&mut kb, q), ["\"tag\""], "{q}");
    }
    let mut kb = load_kb_with(&program(
        "  rule q3(?t) :- vals(?t, ?x), SortDomain[Tag].check(?x, [], ?)",
    ));
    assert_eq!(answers_in(&mut kb, "q3"), ["\"tag\""], "the check alone tests the value");
    for rule in [
        "  rule q(?t) :- vals(?t, ?x), ?x <=> tag(?n), col(?x)",
        "  rule q(?t) :- vals(?t, ?x), col(?x), colT(?x)",
        "  rule q(?t) :- vals(?t, ?x), colT(?x), col(?x)",
        "  rule q(?t) :- vals(?t, ?x), SortDomain[Tag].check(?x, [], ?), col(?x)",
    ] {
        assert_refused_naming(&load_errors_of(&program(rule)), &["col._1 (rule-column)", NO_TEST], rule);
    }
}

/// A MISFIT IN A SCOPE IS REFUSED TOO ("Refuse in scopes too"): in a negation, in a branch of
/// `|`, and a value with no type there. At a type with a test such a goal fails when it runs
/// (077 S3.5c), and nothing runs at this one: `not(col(stag("a")))` would hold of nothing it
/// tested. THE CONTROL: `not(colI("a"))` at `Int64` loads and holds, as S3.5c decided; a value a
/// test narrowed is taken in a scope (`tagVal`), and `not(col(tag(1)))` has no answer.
///
/// FAILS under [TO] and [TT]: each loads.
#[test]
fn a_misfit_in_a_scope_is_refused() {
    const STAG: &[&str] = &["expected Marker[T = Int64], got STag"];
    each_refused(&[
        ("  rule p() :- not(col(stag(\"a\")))", STAG),
        ("  rule p() :- not(col(1))", &["expected Marker[T = Int64], got Int64"]),
        ("  rule p() :- col(stag(\"a\")) | true", STAG),
        ("  rule p() :- not(Wrap[Marker[Int64]].el(stag(\"a\")))", STAG),
        ("  rule p() :- not(SortDomain[Marker[Int64]].check(stag(\"a\"), [], ?))", STAG),
        ("  rule p() :- not(SortDomainFill[Marker[Int64]].fill(stag(\"a\")))", STAG),
        ("  rule q(?t) :- vals(?t, ?x), not(col(?x))", NO_TYPE),
        ("  rule q(?t) :- vals(?t, ?x), (col(?x) | true)", NO_TYPE),
        ("  rule q(?t) :- not(vals(?t, ?x), col(?x))", NO_TYPE),
        ("  rule q(?t) :- vals(?t, ?x), not(SortDomain[Marker[Int64]].check(?x, [], ?))", NO_PROVIDER),
        ("  rule q(?t) :- not(vals(?t, ?x), SortDomain[Marker[Int64]].check(?x, [], ?))", NO_PROVIDER),
    ]);
    let mut kb = load_kb_with(&program(
        "  rule colI(?x: Int64) :- true
  rule p1() :- not(colI(\"a\"))
  rule p2() :- not(col(tag(1)))
  rule q1(?t) :- tagVal(?t, ?x), not(col(?x))",
    ));
    assert_eq!(counts(&mut kb, "p1()"), (1, 1), "`not(colI(\"a\"))` at `Int64`");
    assert_eq!(counts(&mut kb, "p2()"), (0, 0), "`not(col(tag(1)))`");
    assert!(answers_in(&mut kb, "q1").is_empty());
}

/// A VALUE WITH NO TYPE THAT FLOWS TO THE TYPE IS REFUSED ("Yes, in 6b++"): through another
/// variable (`?y <=> ?x`), through a generic position that takes any value (`anyRel`, `idM`), and
/// at a type built of the marker, whose test holds at each part (`List[Marker[Int64]]`,
/// `Box2[Marker[Int64]]`), in a scope too. A column at a type with a test narrows the value
/// first, and the clause loads: over `vals`, `col` then `colT` answers "tag"; over a relation of
/// `List[Tag]`, `colL` answers "t"; `not(colT(?x), col(?x))` answers "stag" and "one". Until 6b++
/// the run time's whole-type test answered "tag" alone for the three flows and nothing for the
/// three types built of the marker.
///
/// FAILS under [TF], [TT] and [TO]: each loads.
#[test]
fn a_value_of_some_type_that_flows_to_the_type_is_refused() {
    const LIST: &str = "  fact lvals(\"l\", cons(head: stag(\"a\"), tail: nil()))
  fact lvals(\"i\", 1)
  rule colL(?l: List[Marker[Int64]]) :- true
";
    let list = |rule: &str| format!("{LIST}{rule}");
    let parts = [
        "  rule q(?t) :- vals(?t, ?x), ?y <=> ?x, col(?y)".to_string(),
        "  rule anyRel(?x) :- true\n  rule q(?t) :- vals(?t, ?x), col(?x), anyRel(?x)".to_string(),
        "  operation idM[A](x: A) -> A = x\n  rule q(?t, ?y) :- vals(?t, ?x), ?y <=> idM(?x), col(?y)".to_string(),
        list("  rule q(?t) :- lvals(?t, ?x), colL(?x)"),
        list("  rule q(?t) :- lvals(?t, ?x), SortDomain[List[Marker[Int64]]].check(?x, [], ?)"),
        list("  rule q(?t, ?x: List[Marker[Int64]]) :- lvals(?t, ?x)"),
        "  sort Box2[T]
    entity box2(v: T)
  end
  fact bvals(\"b\", box2(v: stag(\"a\")))
  fact bvals(\"i\", 1)
  rule colB2(?b: Box2[Marker[Int64]]) :- true
  rule q(?t) :- bvals(?t, ?x), colB2(?x)"
            .to_string(),
        "  rule anyRel(?x) :- true\n  rule q(?t) :- vals(?t, ?x), anyRel(?x), not(col(?x))".to_string(),
        list("  rule q() :- not(lvals(?t, ?x), colL(?x))"),
        "  rule q(?t) :- vals(?t, ?x), (col(?x) | colT(?x))".to_string(),
    ];
    for part in &parts {
        let refused = load_errors_of(&program(part)).join(" | ");
        assert!(
            ["` provides no `SortDomain`, so nothing can test a value there", NO_PROVIDER[0], "no provider answers `anthill.reflect.SortDomain[T = s3b6t.Marker"]
                .iter()
                .any(|words| refused.contains(words)),
            "{part}: the refusal should name the type, got:\n{refused}"
        );
    }
    let mut kb = load_kb_with(&program(
        "  fact tl(\"t\", cons(head: tag(1), tail: nil()))
  rule colL(?l: List[Marker[Int64]]) :- true
  rule tagList(?t, ?x: List[Tag]) :- tl(?t, ?x)
  rule q1(?t) :- tagList(?t, ?x), colL(?x)
  rule q3(?t) :- tagVal(?t, ?x), not(col(?x))",
    ));
    assert_eq!(answers_in(&mut kb, "q1"), ["\"t\""]);
    assert!(answers_in(&mut kb, "q3").is_empty());
}

/// A CITATION AT THE TYPE IS REFUSED WHERE THE CLAUSE TESTS A VALUE THERE: `Fwd[A]`'s `go` writes
/// `SortDomain[A]`, for its `check` at `A`, and nothing provides `SortDomain[Marker[Int64]]`.
/// Refused in a rule body, as a query, at a type built of the marker, through a clause that cites
/// `go` (`goOn`, and `Fwd2[B]`'s `go2` across sorts), at a head's bound (`Box3`), at
/// `SortDomain[A].check` alone (`Fwd5`), through `?y <=> ?x` (`Fwd13`), in a negation (`Fwd14`),
/// through a clause with a head's bound at its own parameter that cites `go` (`Fwd16`), and in an
/// operation's body and a `const`'s. Until 6b++ each loaded and answered all three of `vals` (an
/// operation's count, 3); from it to proposal 077.1 stage 3 the marker had a `SortDomain` that held
/// of any value, and the citation was refused by a rule of its own ("Yes, at the citation"). THE
/// CONTROL: each at `Int64` answers "one"; a clause whose value the citation types (`Fwd6`, cited
/// with `tag(1)`) holds.
///
/// FAILS under [C] of `wi_c0gk0_no_test_without_sort_domain_test`: each loads.
#[test]
fn a_citation_at_the_type_is_refused_where_the_clause_tests_a_value() {
    const MORE: &str = "  sort Box3[T]
    entity b3
    rule pr(?t, ?x: T) :- SortDomain[T], vals(?t, ?x)
  end
  sort Fwd5[A]
    entity fwd5
    rule go(?t) :- SortDomain[A], vals(?t, ?x), SortDomain[A].check(?x, [], ?)
  end
  sort Fwd13[A]
    entity fwd13
    rule go(?t) :- SortDomain[A], vals(?t, ?x), ?y <=> ?x, SortDomain[A].narrowAndFill(?y, ?z), Wrap[A].el(?z)
  end
  sort Fwd14[A]
    entity fwd14
    rule go(?t) :- SortDomain[A], vals(?t, ?x), not(SortDomain[A].check(?x, [], ?))
  end
  sort Fwd6[A]
    entity fwd6
    rule go(?x: A) :- Wrap[A].el(?x)
  end
  sort Fwd16[B]
    entity fwd16
    rule go(?t, ?y: B) :- SortDomain[B], Fwd[B].go(?t)
  end
";
    let with = |line: &str| program(&format!("{FWD}{MORE}{line}"));
    let names = |at: &str, clause: &str| -> Vec<String> {
        vec![
            format!("requirement `SortDomain[{at}]` of `s3b6t.{clause}` cannot be supplied"),
            "no provider answers `anthill.reflect.SortDomain[T = s3b6t.Marker[T = anthill.prelude.Int64]]`".to_string(),
        ]
    };
    const M: &str = "Marker[T = Int64]";
    let cases: Vec<(&str, Vec<String>)> = vec![
        ("  rule q(?t) :- Fwd[Marker[Int64]].go(?t)", names(M, "Fwd.go")),
        ("  rule q(?t) :- Fwd[List[Marker[Int64]]].go(?t)", names("List[T = Marker[T = Int64]]", "Fwd.go")),
        ("  rule q(?t) :- Fwd[Marker[Int64]].goOn(?t)", names(M, "Fwd.goOn")),
        ("  rule q(?t) :- Fwd2[Marker[Int64]].go2(?t)", names(M, "Fwd2.go2")),
        ("  rule q(?t) :- Box3[Marker[Int64]].pr(?t, ?x)", names(M, "Box3.pr")),
        ("  rule q(?t) :- Fwd5[Marker[Int64]].go(?t)", names(M, "Fwd5.go")),
        ("  rule q(?t) :- Fwd13[Marker[Int64]].go(?t)", names(M, "Fwd13.go")),
        ("  rule q(?t) :- Fwd14[Marker[Int64]].go(?t)", names(M, "Fwd14.go")),
        ("  rule q(?t) :- Fwd16[Marker[Int64]].go(?t, ?)", names(M, "Fwd16.go")),
        (
            "  operation cntM() -> Int64 effects {Error, Error[EmptyStream]} = Fwd[Marker[Int64]].go.takeN(5).length()",
            names(M, "Fwd.go"),
        ),
        ("  const cM: Int64 = Fwd[Marker[Int64]].go.takeN(5).length()", names(M, "Fwd.go")),
    ];
    for (line, words) in &cases {
        let words: Vec<&str> = words.iter().map(String::as_str).collect();
        assert_refused_naming(&load_errors_of(&with(line)), &words, line);
    }
    let mut kb = load_kb_with(&with(
        "  rule q1(?t) :- Fwd[Int64].go(?t)
  rule q2(?t) :- Fwd[Int64].goOn(?t)
  rule q3(?t) :- Fwd2[Int64].go2(?t)
  rule p5() :- Fwd6[Marker[Int64]].go(tag(1))
  rule q6(?t) :- Fwd16[Int64].go(?t, 5)",
    ));
    for q in ["q1", "q2", "q3", "q6"] {
        assert_eq!(answers_in(&mut kb, q), ["\"one\""], "{q}");
    }
    assert_eq!(counts(&mut kb, "p5()"), (1, 1));
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "s3b6t.Fwd[s3b6t.Marker[anthill.prelude.Int64]].go(?t)"),
        &[
            "the query's goal of `s3b6t.Fwd.go` needs a requirement suppliable at this citation",
            "requirement `SortDomain[Marker[T = Int64]]` of `s3b6t.Fwd.go` cannot be supplied",
        ],
        "the citation as a query",
    );
}

/// A CALL AT THE TYPE IS REFUSED WHERE THE OPERATION REQUIRES `SortDomain` THERE: `cnt[X]` cites
/// `go` at its own `X`, so it writes `requires SortDomain[T = X]`, and nothing provides
/// `SortDomain[Marker[Int64]]`. Refused: the generic call, a member called at its sort's parameter
/// (`cntIn`), a call that passes its own parameter on (`via`, `cntIn2`, across sorts `viaB`), a call
/// in a rule body, at a type built of the marker, a parameter the call infers from an argument
/// (`cntOf(m)`), and the operation as a function value (`app(cntOf, m)`). Until 6b++ each loaded and
/// counted all three of `vals`; from it to proposal 077.1 stage 3 the refusal was a rule of its own
/// ("Yes, at the call"). THE CONTROL: each at `Int64` runs, and counts the one `Int64`.
///
/// FAILS under [TO]: the marker provides a `SortDomain`, and each loads.
#[test]
fn a_call_at_the_type_is_refused_where_the_operation_requires_the_test() {
    const EFF: &str = "-> Int64 effects {Error, Error[EmptyStream]}";
    let names = |at: &str, op: &str| -> Vec<String> {
        vec![format!("requirement `anthill.reflect.SortDomain[T = {at}]` cannot be supplied for")]
            .into_iter()
            .chain([format!("s3b6t.{op}`")])
            .collect()
    };
    const M: &str = "s3b6t.Marker[T = anthill.prelude.Int64]";
    let cases: Vec<(String, Vec<String>)> = vec![
        (format!("  operation atM() {EFF} = cnt[Marker[Int64]]()"), names(M, "cnt")),
        (format!("  operation atM() {EFF} = Fwd[Marker[Int64]].cntIn()"), names(M, "Fwd.cntIn")),
        (format!("  operation atM() {EFF} = via[Marker[Int64]]()"), names(M, "via")),
        (format!("  operation atM() {EFF} = Fwd[Marker[Int64]].cntIn2()"), names(M, "Fwd.cntIn2")),
        (format!("  operation atM() {EFF} = Fwd2[Marker[Int64]].viaB()"), names(M, "Fwd2.viaB")),
        ("  rule q(?n) :- ?n <=> Fwd[Marker[Int64]].cntIn()".to_string(), names(M, "Fwd.cntIn")),
        (format!("  operation atM() {EFF} = cnt[List[Marker[Int64]]]()"), names(&format!("anthill.prelude.List[T = {M}]"), "cnt")),
        (format!("  operation atO(m: Marker[Int64]) {EFF} = cntOf(m)"), names(M, "cntOf")),
        (format!("  operation atF(m: Marker[Int64]) {EFF} = app(cntOf, m)"), names(M, "cntOf")),
    ];
    for (line, words) in &cases {
        let words: Vec<&str> = words.iter().map(String::as_str).collect();
        assert_refused_naming(&load_errors_of(&program(&format!("{FWD}{line}"))), &words, line);
    }
    let src = program(&format!(
        "{FWD}  operation atI() {EFF} = cnt[Int64]()
  operation atI2() {EFF} = Fwd[Int64].cntIn()
  operation atV() {EFF} = via[Int64]()
  operation atS() {EFF} = Fwd[Int64].cntIn2()
  operation atB() {EFF} = Fwd2[Int64].viaB()
  rule q(?n) :- ?n <=> Fwd[Int64].cntIn()"
    ));
    let mut interp = interp_for(&src);
    for entry in ["atI", "atI2", "atV", "atS", "atB"] {
        let got = interp
            .call(&format!("s3b6t.{entry}"), &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value);
        assert!(matches!(got, Ok(anthill_core::eval::Value::Int(1))), "{entry}: {got:?}");
    }
    let mut kb = load_kb_with(&src);
    assert_eq!(pattern_last_ints(&mut kb, "s3b6t.q(?n)"), [1]);
}

/// A MEMBERSHIP TEST IS ANSWERED AT ITS TYPE'S OWN SORT. `UTag` requires `Other[Int64]`, and no
/// provider of `Other[Int64]` is written, so `UTag`'s own `SortDomain` provider does not hold:
/// `SortDomain[T = UTag]` is refused at load, as `eq` at `UTag` is, and so is a call that needs it
/// (`cnt[UTag]()`). Before, the marker's provider, which holds of any value since 6b++, answered it
/// through `Tag <: Marker[Int64]`: `SortDomain[Tag].check(1, [], ?)` held, and `cnt[Tag]()` counted 3.
/// `Marker[Int64]` has a provider, so `Tag` has its domain: `check(1)` has no answer,
/// `check(tag(1))` holds, and `cnt[Tag]()` counts the one `Tag`. A goal that passes the type
/// (`Fwd[UTag].go`) is refused since stage 4 of proposal 077.1; it answered before.
///
/// FAILS under [ME]: the refusals load, and `SortDomain[Tag].check(1, [], ?)` holds.
#[test]
fn a_membership_test_is_answered_at_the_types_own_sort() {
    let unmet = ["no provider answers `s3b6t.Other[T = anthill.prelude.Int64]`"];
    let with_utag = |rest: &str| {
        format!("  sort UTag\n    entity utag(n: Int64)\n    requires Other[Int64]\n  end\n  fact vals(\"utag\", utag(1))\n{rest}")
    };
    let goals = [
        with_utag("  rule p() :- SortDomain[UTag].check(1, [], ?)"),
        with_utag("  rule p() :- SortDomain[UTag].check(utag(1), [], ?)"),
        with_utag("  rule p(?x) :- SortDomainFill[UTag].fill(?x)"),
    ];
    each_refused(&goals.iter().map(|g| (g.as_str(), &unmet[..])).collect::<Vec<_>>());
    assert_refused_naming(
        &load_errors_of(&program(&with_utag(&format!(
            "{FWD}  operation atT() -> Int64 effects {{Error, Error[EmptyStream]}} = cnt[UTag]()"
        )))),
        &["requirement `anthill.reflect.SortDomain[T = s3b6t.UTag]` cannot be supplied for call to `s3b6t.cnt`"],
        "`cnt[UTag]()` with no provider of `Other[Int64]`",
    );
    // A goal that passes the type for a sort's parameter, too (proposal 077.1 §6).
    assert_refused_naming(
        &load_errors_of(&program(&with_utag(&format!("{FWD}  rule q(?t) :- Fwd[UTag].go(?t)")))),
        &["`s3b6t.Other[T = anthill.prelude.Int64]`, which the sort `UTag` requires"],
        "`Fwd[UTag].go`",
    );

    let src = program(&format!(
        "{FWD}  rule p1() :- SortDomain[Tag].check(1, [], ?)
  rule p2() :- SortDomain[Tag].check(tag(1), [], ?)
  operation atT() -> Int64 effects {{Error, Error[EmptyStream]}} = cnt[Tag]()"
    ));
    let mut kb = load_kb_with(&src);
    assert_eq!(counts(&mut kb, "p1()"), (0, 0), "`check(1)` at `Tag`");
    assert_eq!(counts(&mut kb, "p2()"), (1, 1), "`check(tag(1))` at `Tag`");
    let got = interp_for(&src)
        .call("s3b6t.atT", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(matches!(got, Ok(anthill_core::eval::Value::Int(1))), "`cnt[Tag]()`: {got:?}");
}
