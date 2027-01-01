//! 077 S3b (WI-20261127-V69PS), kernel-language §5.3 — A CLAUSE'S OWN TYPE PARAMETERS: the two
//! older faults the design record names `d29` / `d54` and `spec/one`, fixed in a step of their own
//! before 6c (user, 2026-12-13, "Own step, before 6c"), and the rule the second one led to.
//!
//! 1. A goal's bracket may name the rule's own type parameter (§5.3, "as an operation body's call
//!    names its own"). In `rule goB[B](?x: B, ?t) :- SortDomain[B], vals(?t, ?x), Wrap[T = B].el(?x)` the
//!    bracket `Wrap[T = B]` was refused at load, "unresolved name 'B'", and in a relation's own
//!    bracket, `el2[T = B](?x)`, the typer refused the goal, "a type nothing in it fixes". Each
//!    now reads the clause's `B`, and the goal is handed the domain the citation passes there.
//! 2. A type parameter is rigid in the clause's body whether or not a head column names it (§5.3:
//!    "The parameter is rigid in the rule's body, as a sort's parameter is in a member"). In
//!    `sort Fwd[A]` with `rule go(?t) :- opts(?t, ?x), Wrap[T = A].el(?x)`, over the one fact
//!    `fact opts("o", some(value: 1))`, the body fixed `A` at `Option[T = Int64]`, and every
//!    citation answered `"o"` at that type, `Fwd[A = Int64].go(?t)` too. It is refused at load
//!    now, "expected A, got Option[T = Int64]", as the same body with a column at `A` was.
//! 3. A VALUE OF SOME TYPE NEEDS A PROOF AT A PARAMETER (decided with the user 2026-12-19: "go()
//!    - is untyped, so Wrap[A].el(?x). should raise compile-time error, that ?x is untyped pass to
//!    typed Wrap[A].el(?x:A)"; "i.e. we have no proof that x:A"; "Refuse go2 too"). Over `vals`,
//!    whose column holds an `Int64` and a `String`, `rule go2(?t) :- vals(?t, ?x), Wrap[T =
//!    A].el(?x)` loaded, and `el`'s column tested each citation's `A` when the clause ran (6b++).
//!    It is refused at load now: a goal's column at a type that names a type parameter of the
//!    clause tests the value only when the clause runs. The clause writes the proof:
//!    `SortDomain[T = A].check(?x, [], ?)`, a bare `SortDomain.check(?x, [], ?)` under its guard
//!    `SortDomain[T = B]`, or `?x: A` in its head.
//! 4. Found on the way, each older: a written check reached through a citation at a larger type
//!    (`goN(?t) :- Fwd[A = Option[T = A]].go(?t)`) was handed no domain and held of every value;
//!    a written check beside a head column at the parameter (`goA(?a: A, ?t) :- …,
//!    SortDomain[T = A].check(?x, [], ?)`) was refused at load, "a sort's type bracket … is not read";
//!    and a check in a negation, or a bare one under a guard, was no test of the value.
//!
//! The programs are those of `docs/measurements/077-s3b/clause-params/`, whose `before.txt` and
//! `after.txt` hold what the build before the step and the build after it answer.
//!
//! WHICH TESTS FAIL WHEN THE CHANGE IS BACKED OUT — MEASURED 2026-12-19 with temporary switches,
//! one at a time, over this file and the six other files of 077 S3b's domain reads (61 tests);
//! each test names the switches that fail it, and the tests of the other files say so at theirs:
//!  * [L] the loader reads no rule's own parameter in a sort rule's receiver bracket
//!    (`Loader::convert_term_inner`, `in_goal_receiver_bracket` not set there);
//!  * [F] `typing::caller_slot_at` reads no head-introduced parameter off the clause's frame;
//!  * [O] `typing::citation_fixes` counts a head-introduced parameter no column names as fixed;
//!  * [P] `typing::settle_head_bounds` holds no parameter rigid that no head bound names;
//!  * [U] `typing::unproved_at_clause_param` finds every value proved;
//!  * [A] it follows no `<=>` between two variables;
//!  * [M] a goal's column the value did not fit leaves no mark (`ValueRead::Misfit`);
//!  * [S] a scope's `check` is not carried into the scope's typing;
//!  * [G] a clause's `SortDomain` guard gives a bare `check` no type (`clause_domain_guard`);
//!  * [K] the typer reads a check's bracket at a frame slot as no parameter;
//!  * [D] `block_members::lower_parameter_check_goal` lowers no check at a frame slot;
//!  * [B] `typing::bracket_param_at` reads no callee parameter off a goal's bracket;
//!  * [C] a check at a parameter typed in the walk, at the parameter's own variable
//!    (`typing::record_check_test`; the user's "A");
//!  * [N] a citation that leaves unwritten a parameter of the callee's sort which only a written
//!    check reads is not refused (`typing::domain_param_citation_route`, `CarriedMisfit::Unfixed`;
//!    fails `wi_v69ps_s3b6p_implicit_domain_test`'s citation that fixes nothing);
//!  * [E] a rule's goal with no bracket that fixes nothing for such a parameter is passed nothing
//!    (`typing::domain_param_route`);
//!  * [H] a column a check narrows to the parameter is not read as a written bound there
//!    (`typing::column_param_at`; the user's "Refuse it too");
//!  * [W] a refusal does not find the caller's column passed at such a column
//!    (`typing::checked_column_at_param`).

use crate::common::{load_errors_of, load_kb_with, query_unary, show_value};

/// Every answer of the unary relation `qn`, as printed, each of which must be definite.
fn definite(src: &str, qn: &str) -> Vec<String> {
    let mut kb = load_kb_with(src);
    let all: Vec<(String, bool)> = query_unary(&mut kb, qn)
        .into_iter()
        .map(|(v, definite)| (show_value(&kb, &v), definite))
        .collect();
    assert!(
        all.iter().all(|(_, definite)| *definite),
        "`{qn}`: every answer must be definite, got {all:?}"
    );
    all.into_iter().map(|(v, _)| v).collect()
}

/// A program over `vals` (one row of `Int64`, one of `String`), `opts` (one fact), `optsTwo`
/// (rows of `Option[T = Int64]`, `Option[T = String]` and `Int64`), `mixed` (a `Tag` and an
/// `Int64`), `Wrap`'s typed `el`, the relation `el2`, and the columns `colI` at `Int64` and `colT`
/// at `Tag`, with `body` after them.
fn program(body: &str) -> String {
    format!(
        "namespace s3b.clause.params
  import anthill.prelude.{{Int64, String, Option}}
  import anthill.prelude.Option.{{some}}
  import anthill.reflect.{{SortDomain}}
  fact vals(\"i\", 1)
  fact vals(\"s\", \"a\")
  fact opts(\"o\", some(value: 1))
  fact optsTwo(\"o\", some(value: 1))
  fact optsTwo(\"so\", some(value: \"a\"))
  fact optsTwo(\"i\", 1)
  sort Tag
    entity tag(n: Int64)
  end
  fact mixed(\"tag\", tag(n: 1))
  fact mixed(\"one\", 1)
  rule colT(?x: Tag) :- true
  sort Wrap[T]
    rule el(?x: T) :- true
  end
  rule el2[T](?x: T) :- true
  rule colI(?x: Int64) :- true
{body}
end
"
    )
}

/// The load errors of [`program`] over `body`, which must be one, holding each of `words`.
fn one_refusal(body: &str, words: &[&str]) {
    let errors = load_errors_of(&program(body));
    assert!(
        errors.len() == 1 && words.iter().all(|w| errors[0].contains(w)),
        "{body}: one error naming {words:?}, got {errors:#?}"
    );
}

/// THE RULE'S OWN PARAMETER IN A GOAL'S BRACKET, `d29`: a sort rule's receiver bracket, by name
/// and by position. (A relation's own bracket, `el2[T = B](?x)`, beside the written `SortDomain[B]`
/// is refused at load, an older limit, which `wi_j9ssg` states; proposal 077.1 stage 3 made the
/// requirement one to write.) Each citation answers the row of its own type,
/// definitely. FAILS under [L]: the first program is refused, "unresolved name 'B'". Passes the
/// other switches: the column `?x: B` carries the parameter.
#[test]
fn a_rules_own_parameter_is_read_in_a_goals_bracket() {
    for goal in ["Wrap[T = B].el(?x)", "Wrap[B].el(?x)"] {
        let src = program(&format!(
            "  rule goB[B](?x: B, ?t) :- SortDomain[B], vals(?t, ?x), {goal}
  rule atInt(?t) :- goB[B = Int64](?, ?t)
  rule atStr(?t) :- goB[B = String](?, ?t)"
        ));
        assert_eq!(definite(&src, "s3b.clause.params.atInt"), ["\"i\""], "{goal}");
        assert_eq!(definite(&src, "s3b.clause.params.atStr"), ["\"s\""], "{goal}");
    }
}

/// The same bracket in a rule of a sort, beside the sort's own parameter, and at a type built of
/// the parameter; the sort's parameter proved by its written `check` beside a head column at it
/// (`goA`), and in a negation (`goNA`). FAILS under [L]: the program is refused. FAILS under [D]:
/// `goA`'s and `goNA`'s checks are refused, "… is not read"; under [K] and [S], `goA`'s and
/// `goNA`'s values are refused as unproved (the check no test), each under its own.
#[test]
fn the_own_parameter_reads_beside_a_sorts_and_built() {
    let src = program(
        "  sort Fwd[A]
    rule go[B](?a: A, ?x: B, ?t) :- SortDomain[B], vals(?t, ?x), Wrap[T = B].el(?x)
    rule goA(?a: A, ?t) :- SortDomain[A], vals(?t, ?x), SortDomain[A].narrowAndFill(?x, ?y), Wrap[T = A].el(?y)
    rule goNA(?a: A, ?t) :- SortDomain[A], vals(?t, ?x), not(SortDomain[A].check(?x, [], ?))
  end
  rule goO[B](?v: B, ?t) :- SortDomain[B], vals(?t, ?v), ?x <=> some(value: ?v), Wrap[T = Option[T = B]].el(?x)
  rule viaSortRule(?t) :- Fwd[A = String].go[B = Int64](\"z\", ?, ?t)
  rule viaOption(?t) :- goO[B = Int64](?, ?t)
  rule viaSortParam(?t) :- Fwd[A = String].goA(\"z\", ?t)
  rule viaNegated(?t) :- Fwd[A = String].goNA(\"z\", ?t)",
    );
    assert_eq!(definite(&src, "s3b.clause.params.viaSortRule"), ["\"i\""]);
    assert_eq!(definite(&src, "s3b.clause.params.viaOption"), ["\"i\""]);
    assert_eq!(definite(&src, "s3b.clause.params.viaSortParam"), ["\"s\""]);
    assert_eq!(definite(&src, "s3b.clause.params.viaNegated"), ["\"i\""]);
}

/// A GUARDED PARAMETER NO COLUMN CARRIES: the bare `SortDomain.check(?x, [], ?)` reads the guard's
/// dictionary (§5.3) and proves `?x` at `B`; the guard is read where the clause runs, as for an
/// entity goal's receiver bracket (077 S3.4). Without the check, refused, naming it. FAILS under
/// [G]: the program is refused, `?x` unproved. FAILS under [L], [F] and [P], and under [U] (the
/// program without the check loads).
#[test]
fn a_guarded_own_parameter_is_proved_by_its_bare_check() {
    let src = program(
        "  rule goG[B](?t) :- SortDomain[T = B], vals(?t, ?x), SortDomain[B].narrowAndFill(?x, ?y), Wrap[T = B].el(?y)
  rule atInt(?t) :- goG[B = Int64](?t)
  rule atStr(?t) :- goG[B = String](?t)",
    );
    assert_eq!(definite(&src, "s3b.clause.params.atInt"), ["\"i\""]);
    assert_eq!(definite(&src, "s3b.clause.params.atStr"), ["\"s\""]);
    one_refusal(
        "  rule goG[B](?t) :- SortDomain[T = B], vals(?t, ?x), Wrap[T = B].el(?x)",
        &["whose type is proven, a `B`", "narrow it: `SortDomain[B].narrowAndFill(?x, ?y)`, and pass `?y`"],
    );
}

/// AN UNGUARDED PARAMETER NO COLUMN CARRIES, named only by a goal's bracket: a citation fixes it
/// by its bracket and passes no `SortDomain` there. Refused at load, naming the column to write,
/// in both brackets. FAILS under [O]: the program loads. FAILS under [L] and [F] too.
#[test]
fn an_own_parameter_no_column_carries_is_refused() {
    for goal in ["Wrap[T = B].el(?x)", "el2[T = B](?x)"] {
        one_refusal(
            &format!(
                "  rule goJ[B](?t) :- {goal}, ?t <=> \"k\"
  rule atInt(?t) :- goJ[B = Int64](?t)"
            ),
            &["at its type parameter `B`, which no column of `goJ` carries", "type a column of `goJ` at `B` (`?x: B`)"],
        );
    }
}

/// A PARAMETER THE BODY FIXES, `spec/one`: the head of `optsT` makes `?x` an `Option[T = Int64]`,
/// which the goal meets with the sort's `A`; so does a construction; and so does a rule's own `B`.
/// (A fact of `opts` writes no type, so its value has none, and is refused as unproved.)
/// Each is refused at load, "expected A, got Option[T = Int64]", where it answered at the fixed
/// type (the sort's `A`: `"o"` at every citation) or nothing at all (a rule's `B`). FAILS under
/// [P]: the first program loads (the test stops there); under [L], the rule's `B` is refused as
/// an unresolved name. The control is the same body with a column at `A`, refused either way.
#[test]
fn a_parameter_the_body_fixes_is_refused_without_a_column() {
    for (body, param) in [
        ("  sort Fwd[A]\n    rule go(?t) :- optsT(?t, ?x), Wrap[T = A].el(?x)\n  end", "A"),
        (
            "  sort Fwd[A]\n    rule go(?t) :- ?x <=> some(value: 1), Wrap[T = A].el(?x), ?t <=> \"k\"\n  end",
            "A",
        ),
        ("  rule go[B](?t) :- optsT(?t, ?x), Wrap[T = B].el(?x)", "B"),
        ("  rule go[B](?t) :- optsT(?t, ?x), el2[T = B](?x)", "B"),
        ("  sort Fwd[A]\n    rule go(?a: A, ?t) :- optsT(?t, ?x), Wrap[T = A].el(?x)\n  end", "A"),
    ] {
        one_refusal(&format!("  rule optsT(?t, ?x: Option[Int64]) :- true\n{body}"), &[&format!("expected {param}, got Option[T = Int64]")]);
    }
}

/// A VALUE OF SOME TYPE AT A PARAMETER IS REFUSED WITH NOTHING THAT PROVES IT ("Refuse go2
/// too"): `go2`, the same at a rule's own `B`, at a type built of `A`, in a negation, and through
/// another variable (named as the variable `vals` gives the value, a check of either name proving
/// it); each naming the proof to write. A value a column at another type also reads
/// (`colI`) is refused once, as the mismatch it is. Each loaded before, and `go2` answered
/// `"i"` at `Fwd[A = Int64]` and `"s"` at `Fwd[A = String]`.
///
/// FAILS under [U]: every program but the last loads. FAILS under [M]: the last is refused twice,
/// the second time as unproved. FAILS under [L] and [P] too.
#[test]
fn a_value_of_some_type_at_a_parameter_needs_a_proof() {
    const SORT: &str = "whose type is proven, a `A`";
    const CHECK: &str = "narrow it: `SortDomain[A].narrowAndFill(?x, ?y)`, and pass `?y`";
    for (body, words) in [
        ("  sort Fwd[A]\n    rule go2(?t) :- vals(?t, ?x), Wrap[T = A].el(?x)\n  end", vec![SORT, CHECK]),
        (
            "  rule goB[B](?b: B, ?t) :- vals(?t, ?x), Wrap[T = B].el(?x)",
            vec!["whose type is proven, a `B`", "narrow it: `SortDomain[B].narrowAndFill(?x, ?y)`, and pass `?y`"],
        ),
        (
            "  sort Fwd[A]\n    rule go(?t) :- optsTwo(?t, ?x), Wrap[T = Option[T = A]].el(?x)\n  end",
            vec!["whose type is proven, a `Option[T = A]`"],
        ),
        ("  sort Fwd[A]\n    rule go(?t) :- vals(?t, ?x), not(Wrap[T = A].el(?x))\n  end", vec!["whose type is proven", "comes from `vals`"]),
        (
            "  sort Fwd[A]\n    rule go(?t) :- vals(?t, ?x), ?y <=> ?x, Wrap[T = A].el(?y)\n  end",
            vec![SORT, "narrow it: `SortDomain[A].narrowAndFill(?y, ?z)`, and pass `?z`"],
        ),
    ] {
        one_refusal(body, &words);
    }
    one_refusal(
        "  sort Fwd[A]\n    rule go(?t) :- vals(?t, ?x), Wrap[T = A].el(?x), colI(?x)\n  end",
        &["expected A, got Int64"],
    );
}

/// THE PROOFS: the written check, a head column at the parameter, and the check written on
/// another variable `<=>` makes the value's. Each citation answers the row of its own type. THE
/// CONTROL: a column at a type that names no parameter of the clause narrows the value as before
/// (`goI`), with and without the change. FAILS under [A]: `goY` is refused as unproved.
#[test]
fn a_value_proved_at_the_parameter_answers_at_each_citation() {
    let src = program(
        "  sort Fwd[A]
    rule go2(?t) :- SortDomain[A], vals(?t, ?x), SortDomain[A].narrowAndFill(?x, ?y), Wrap[T = A].el(?y)
    rule go3(?x: A, ?t) :- SortDomain[A], vals(?t, ?x), Wrap[T = A].el(?x)
    rule goY(?t) :- SortDomain[A], vals(?t, ?x), ?y <=> ?x, SortDomain[A].narrowAndFill(?y, ?z), Wrap[T = A].el(?z)
  end
  rule goI(?t) :- vals(?t, ?x), SortDomain[Int64].narrowAndFill(?x, ?y), Wrap[T = Int64].el(?y)
  rule checkInt(?t) :- Fwd[A = Int64].go2(?t)
  rule checkStr(?t) :- Fwd[A = String].go2(?t)
  rule headInt(?t) :- Fwd[A = Int64].go3(?, ?t)
  rule aliasStr(?t) :- Fwd[A = String].goY(?t)",
    );
    for (qn, want) in [
        ("checkInt", "\"i\""),
        ("checkStr", "\"s\""),
        ("headInt", "\"i\""),
        ("aliasStr", "\"s\""),
        ("goI", "\"i\""),
    ] {
        assert_eq!(definite(&src, &format!("s3b.clause.params.{qn}")), [want], "{qn}");
    }
}

/// A WRITTEN CHECK REACHED AT A LARGER TYPE READS THAT TYPE'S DOMAIN: `goN` cites `go` at
/// `Option[T = A]`, and `Fwd[A = Int64].goN(?t)` answers `"o"` alone. MEASURED before (and on
/// e262e1a28): `"o"`, `"so"` and `"i"`, the check handed no domain and holding of every value.
/// FAILS under [B]: the three answer.
#[test]
fn a_written_check_reached_at_a_larger_type_reads_that_types_domain() {
    let src = program(
        "  sort Fwd[A]
    rule go(?t) :- SortDomain[A], optsTwo(?t, ?x), SortDomain[T = A].check(?x, [], ?)
    rule goN(?t) :- SortDomain[A], Fwd[A = Option[T = A]].go(?t)
  end
  rule atInt(?t) :- Fwd[A = Int64].goN(?t)",
    );
    assert_eq!(definite(&src, "s3b.clause.params.atInt"), ["\"o\""]);
}

/// A CHECK AT A PARAMETER OF THE CLAUSE TAKES A VALUE OF THE PARAMETER, as a goal's column there
/// does (decided with the user 2026-12-19: "A … refuse go at load, \"expected A, got Tag\""). A
/// value the clause gives a type of its own is refused at load: one `colT` types at `Tag`, one a
/// head's bound does, a literal, a value at the rule's own `B` (the check's `A` meets `el`'s `B`),
/// one a bare check under the guard `SortDomain[T = B]` takes, and, in a negation, a value checked
/// at `A` and met at `B`. MEASURED before (and on
/// e262e1a28): each loaded; the first, cited at `Fwd[A = Marker[T = Int64]]`, `Marker` having no
/// values, answered `"tag"` (at a type with no domain a check holds of any value, 6b++), and the
/// fourth at `go[B = Marker[T = Int64]]` answered `"i"` (found by the step's review).
///
/// THE CONTROL, either way: at a closed type a check is a test of any value, which a value of
/// another type fails (`SortDomain[T = Int64].check("a", [], ?)` loads and answers nothing); in a
/// negation a value that does not fit fixes nothing, and the check is read when the clause runs
/// (`not(SortDomain[T = A].check(?x, [], ?))` answers `"tag"` at `Fwd[A = Int64]`, nothing at `Fwd[A =
/// Tag]`).
///
/// FAILS under [C], a check at a parameter typed in the walk at the parameter's own variable, as
/// before (MEASURED 2026-12-19): the first four load — the first answering `"tag"` at `Fwd[A =
/// Marker[T = Int64]]`, the fourth `"i"` at `go[B = Marker[T = Int64]]` — and the fifth is refused
/// at `el`'s column, not the check's.
#[test]
fn a_check_at_a_parameter_takes_a_value_of_it() {
    for (body, words) in [
        (
            "  sort Fwd[A]\n    rule go(?t) :- mixed(?t, ?x), SortDomain[T = A].check(?x, [], ?), colT(?x)\n  end",
            "expected A, got Tag",
        ),
        (
            "  sort Fwd[A]\n    rule go(?x: Tag, ?t) :- SortDomain[T = A].check(?x, [], ?), ?t <=> \"k\"\n  end",
            "check._1 (rule-column): expected A, got Tag",
        ),
        (
            "  sort Fwd[A]\n    rule go(?t) :- SortDomain[T = A].check(1, [], ?), ?t <=> \"k\"\n  end",
            "check._1 (rule-column): expected A, got Int64",
        ),
        (
            "  sort Fwd[A]\n    rule go[B](?b: B, ?t) :- vals(?t, ?x), SortDomain[T = A].check(?x, [], ?), Wrap[T = B].el(?x)\n  end",
            "expected A, got B",
        ),
        (
            "  rule goG[B](?t) :- SortDomain[T = B], vals(?t, ?y), SortDomain.check(?y, [], ?), Wrap[T = B].el(?y), \
             ?x <=> 1, SortDomain.check(?x, [], ?)",
            "check._1 (rule-column): expected B, got Int64",
        ),
        // In a negation a check at `A` is no proof at `B` either (found by the review of "A"):
        // the value meets `el`'s column at `B` first, and the check at `A` then fits nothing.
        (
            "  sort Fwd[A]\n    rule go[B](?b: B, ?t) :- vals(?t, ?x), not(SortDomain[T = A].check(?x, [], ?), Wrap[T = B].el(?x))\n  end",
            "whose type is proven",
        ),
    ] {
        one_refusal(body, &[words]);
    }
    let src = program(
        "  sort Fwd[A]
    rule go(?t) :- SortDomain[A], mixed(?t, ?x), not(SortDomain[T = A].check(?x, [], ?)), SortDomain[Tag].narrowAndFill(?x, ?y), colT(?y)
  end
  rule atInt(?t) :- Fwd[A = Int64].go(?t)
  rule atTag(?t) :- Fwd[A = Tag].go(?t)
  rule closed(?t) :- SortDomain[T = Int64].check(\"a\", [], ?), ?t <=> \"k\"",
    );
    assert_eq!(definite(&src, "s3b.clause.params.atInt"), ["\"tag\""]);
    assert!(definite(&src, "s3b.clause.params.atTag").is_empty());
    assert!(definite(&src, "s3b.clause.params.closed").is_empty());
}

/// A RULE'S GOAL THAT FIXES NOTHING FOR THE PARAMETER A CHECK READS IS REFUSED, naming the bracket
/// to write, as for the implicit read (kernel-language §5.3: "If a citation fixes nothing there,
/// it is refused at load"). `go` proves its value with `SortDomain[T = A].check(?x, [], ?)`; a goal with
/// no bracket outside `Fwd`, in a negation too, fixes nothing for `A`. MEASURED before
/// (2026-12-19, and on e262e1a28): `rule bare(?t) :- Fwd.go(?t)` loaded, and answered `"i"` and
/// `"s"` conditionally, "the type of a typed column is open where its value `1` is checked: no
/// citation passed it". Found while running the examples of the spec text, whose hidden-column
/// example writes the check now.
///
/// THE CONTROL, either way: a goal that fixes `A` answers definitely, by its bracket (`Fwd[A =
/// String].go`) or with no bracket in a rule of `Fwd`, at that rule's `A` (`sib`). And a column
/// the typer gives the parameter is fixed by the goal's argument: `Wrap.isT(true)` over `rule
/// isT(?x) :- SortDomain[T = T].check(?x, [], ?)` answers (`wi_v69ps_s3b2_written_type_test_test::
/// a_check_at_the_sorts_parameter_reads_the_citations_dictionary`), which a refusal reading the
/// written bounds alone refused (MEASURED 2026-12-19, the first cut).
///
/// FAILS under [E]: both programs load (MEASURED 2026-12-19: this test alone of the ticket's 184).
#[test]
fn a_goal_that_fixes_nothing_for_a_checked_parameter_is_refused() {
    let go = "  sort Fwd[A]
    rule go(?t) :- SortDomain[A], vals(?t, ?x), SortDomain[A].narrowAndFill(?x, ?y), Wrap[T = A].el(?y)
    rule sib(?t) :- SortDomain[A], go(?t)
  end
";
    for citing in [
        "  rule bare(?t) :- Fwd.go(?t)",
        "  rule bare(?t) :- vals(?t, ?), not(Fwd.go(?t))",
    ] {
        one_refusal(
            &format!("{go}{citing}"),
            &["`go` takes the `SortDomain` of a type that names `Fwd`'s `A`, and nothing at the goal \
               fixes it: write it in the goal's bracket, `Fwd[A = …].go(…)`"],
        );
    }
    let src = program(&format!(
        "{go}  rule atStr(?t) :- Fwd[A = String].go(?t)\n  rule atSib(?t) :- Fwd[A = Int64].sib(?t)"
    ));
    assert_eq!(definite(&src, "s3b.clause.params.atStr"), ["\"s\""]);
    assert_eq!(definite(&src, "s3b.clause.params.atSib"), ["\"i\""]);
}

/// A COLUMN A CHECK NARROWS TO THE SORT'S PARAMETER IS READ AS A WRITTEN BOUND THERE (decided with
/// the user 2026-12-19, "Refuse it too"; kernel-language §5.3, "there, `isT`'s column is `T`"). A
/// goal with no bracket puts the parameter at its argument's type: `Chk.isT(5)` at `Int64`. An
/// argument of some type, or one the clause leaves open, fixes nothing, and the goal is refused —
/// at a column whose type is built of the parameter too (`isW`'s, `Chk[T = T]`),
/// in a negation too. The rules write the requirement `SortDomain[T]` (proposal 077.1 §4), so the
/// refusal says that nothing at the goal fixes `T`, and names the bracket to write. Before the
/// requirement was written it named the citing rule's column, "which it leaves open". MEASURED
/// before (2026-12-19, and on e262e1a28): over `fact holds("a")` and `fact holds(5)`, `rule
/// viaHolds(?v) :- holds(?v), Chk.isT(?v)` loaded and answered `"a"` and `5`, the check reading
/// each value's own type when it ran.
///
/// `Chk.isT(5)` and `Chk.isW(wrap(v: 5))` are refused so too: the head of `isT` writes no type, so
/// the argument fixes nothing for `T` (proposal 060 §3). With the head written, `isH(?x: T)`,
/// `Chk.isH(5)` holds.
///
/// THE CONTROL: `Chk[T = Int64].isT(?v)` answers `5` alone, and under a negation `"a"` alone.
///
/// With the rules as they stood before the requirement was written, it failed under [H] (MEASURED
/// 2026-12-19: `viaHolds` loads) and under [W] (`viaNeg` is refused without naming `?v`). NOT
/// measured again over the rules that write the requirement.
#[test]
fn a_column_a_check_narrows_is_read_as_a_written_bound() {
    let chk = "  sort Chk[T]
    entity wrap(v: T)
    rule isT(?x) :- SortDomain[T = T], SortDomain[T = T].check(?x, [], ?)
    rule isW(?w) :- SortDomain[T = T], ?w <=> wrap(v: ?x), SortDomain[T = T].check(?x, [], ?)
    rule isH(?x: T) :- SortDomain[T], true
  end
  fact holds(\"a\")
  fact holds(5)
";
    for (citing, words) in [
        (
            "  rule viaHolds(?v) :- holds(?v), Chk.isT(?v)",
            "`isT` takes the `SortDomain` of a type that names `Chk`\'s `T`, and nothing at the goal fixes it",
        ),
        (
            "  rule viaOpen(?v) :- Chk.isT(?v)",
            "`isT` takes the `SortDomain` of a type that names `Chk`\'s `T`, and nothing at the goal fixes it",
        ),
        (
            "  rule atFive(?r) :- Chk.isT(5), ?r <=> 1",
            "`isT` takes the `SortDomain` at `Chk`'s `T`, and nothing at the goal fixes it",
        ),
        (
            "  rule atWrap(?r) :- Chk.isW(wrap(v: 5)), ?r <=> 1",
            "`isW` takes the `SortDomain` at `Chk`'s `T`, and nothing at the goal fixes it",
        ),
        (
            "  rule viaWrap(?v) :- holds(?v), Chk.isW(wrap(v: ?v))",
            "`isW` takes the `SortDomain` of a type that names `Chk`\'s `T`, and nothing at the goal fixes it",
        ),
        (
            "  rule viaNeg(?v) :- holds(?v), not(Chk.isT(?v))",
            "`isT` takes the `SortDomain` of a type that names `Chk`\'s `T`, and nothing at the goal fixes it",
        ),
    ] {
        one_refusal(&format!("{chk}{citing}"), &[words]);
    }
    let src = program(&format!(
        "{chk}  rule atFive(?r) :- Chk.isH(5), ?r <=> 1
  rule atInt(?v) :- holds(?v), Chk[T = Int64].isT(?v)
  rule negInt(?v) :- holds(?v), not(Chk[T = Int64].isT(?v))"
    ));
    assert_eq!(definite(&src, "s3b.clause.params.atFive"), ["1"]);
    assert_eq!(definite(&src, "s3b.clause.params.atInt"), ["5"]);
    assert_eq!(definite(&src, "s3b.clause.params.negInt"), ["\"a\""]);
}
