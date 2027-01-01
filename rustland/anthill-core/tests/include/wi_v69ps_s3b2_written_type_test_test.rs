//! WI-20261127-V69PS — proposal 077 §9, S3b step 2: THE WRITTEN `domain` GOAL GOES. A program
//! asks whether a value is an `X` with `SortDomain[T = X].check(?x, [], ?)`. The kernel's own type
//! test, `anthill.kernel.domain`, was refused where a program wrote it, until nothing ran it any
//! more; since 2027-01-01 the kernel has no such name, and it is an unknown name as any other.
//!
//! DECIDED WITH THE USER (2026-12-10; the design doc, "S3b.2 — the plan and the questions"):
//!  1. "Yes, check narrows": at a type with no variable, `check` narrows its value as `domain` did,
//!     and at the enclosing sort's parameter to that parameter.
//!  2. "Read brackets in queries": a query reads the bracket before a relation's goal as a rule
//!     body does (`Wrap[T = Bool].el(true)`, `SortDomain[T = Int64].check(5, [], ?)`).
//! Every builtin is additive with a program's clauses (kernel-language §5.3, WI-899).
//!
//! Row 2 of the step: in `sort Wrap[T]`, `SortDomain[T = T].check(?x, [], ?)` reads the dictionary the
//! citation passes at `T`, as a typed column at `T` reads it (`block_members::
//! lower_parameter_check_goal`), so `Wrap[T = Bool].isT(true)` answers.
//!
//! BACK-OUTS: measured over wi_tests one switch at a time; the table is in the design doc,
//! "S3b.2 — back-outs", and each row below names the switches it fails under.

use crate::common::{
    assert_refused_naming, load_errors_of, load_kb_with, pattern_answer_counts, pattern_last_ints,
    query_pattern_refusals, shown_pattern_rows, shown_rows,
};

/// Whether one of `errors` is at `at` (`line:col`) and says `says`.
fn refused_at(errors: &[String], at: &str, says: &str) -> bool {
    let at = format!("{at}: ");
    errors.iter().any(|e| e.starts_with(&at) && e.contains(says))
}

const WRITTEN: &str = r#"
namespace s3b2.w
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain}
  fact holds(1)
  fact holds("a")
  rule viaCheck(?v) :- holds(?v), SortDomain[T = Int64].check(?v, [], ?)
end
"#;

/// THE KERNEL HAS NO GOAL `domain`: the name is unknown in a rule body, in an import and in a
/// query. THE CONTROL: the `check` answers `1`. FAILS where the kernel declares
/// `anthill.kernel.domain`.
#[test]
fn the_kernel_has_no_goal_named_domain() {
    let with = |rule: &str| WRITTEN.replace("end\n", &format!("  {rule}\nend\n"));
    for (rule, says) in [
        ("rule k(?v) :- holds(?v), anthill.kernel.domain(?v, Int64)", "`anthill.kernel.domain` names nothing"),
        ("import anthill.kernel.{domain}", "domain"),
    ] {
        assert_refused_naming(&load_errors_of(&with(rule)), &[says], rule);
    }
    let mut kb = load_kb_with(WRITTEN);
    assert!(kb.try_resolve_symbol("anthill.kernel.domain").is_none(), "no name for a query to resolve");
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.w.viaCheck(?v)"), [1]);
}

/// A RELATION OF THE PROGRAM NAMED `anthill.kernel.domain` IS ITS OWN: the typed variable of a query
/// does not read it. Before, the query's mark had that name, and a clause of it was refused.
#[test]
fn a_relation_named_domain_changes_no_typed_query() {
    let mut kb = load_kb_with(&format!(
        "{WRITTEN}namespace anthill.kernel\n  import anthill.prelude.{{Int64}}\n  fact domain(3, Int64)\nend\n"
    ));
    assert_eq!(
        shown_pattern_rows(&mut kb, "s3b2.w.holds(?v: anthill.prelude.Int64)"),
        [("1".to_string(), true)]
    );
    assert_eq!(pattern_answer_counts(&mut kb, "anthill.kernel.domain(3, anthill.prelude.Int64)"), (1, 1));
}

/// A QUERY WRITES THE `check`, which holds of `1`. FAILS with the query's converter reading no bracket (QC: the bracket
/// reaches the converter unread, which panics, "parse-only Term::ParseAux"), with the loader
/// refusing the bracket before conversion, as before the step (QB: "a companion receiver's type
/// bracket is not read in a query pattern"), and with the query's member goals not lowered (QL: it
/// answers nothing).
#[test]
fn a_query_writes_the_check() {
    let mut kb = load_kb_with(WRITTEN);
    assert_eq!(
        pattern_answer_counts(&mut kb, "anthill.reflect.SortDomain[T = anthill.prelude.Int64].check(1, [], ?)"),
        (1, 1)
    );
}

const NARROW: &str = r#"
namespace s3b2.n
  import anthill.prelude.{Int64, String}
  import anthill.reflect.{SortDomain, SortDomainFill}
  entity pt(x: Int64, y: Int64)
  sort U
    operation ilen(n: Int64) -> Int64 = n
  end
  fact holds(1)
  fact holds("a")
  fact holds(pt(x: 1, y: 2))
  rule g(?r) :- holds(?v), SortDomain[Int64].narrowAndFill(?v, ?w), ?r <=> U.ilen(?w)
  rule onlyInt(?x) :- SortDomain[T = Int64].check(?x, [], ?)
end
"#;

/// A VALUE WITH NO TYPE IS NARROWED BEFORE AN OPERATION TAKES IT: `holds` writes no type, so
/// `U.ilen(?v)` needs `?v` narrowed first: `g` loads and answers `1`. A written `check` gives its
/// rule's column no type (proposal 060 §3): `onlyInt(true)` has no answer, in a rule body and in a
/// query, and is refused where the head writes the type.
///
/// FAILS with the narrowing backed out (`constrain_check_test` returns at once: `g` is refused at
/// `U.ilen(?v)`), and with a lowered `check` narrowing nothing (the query `onlyInt(true)` answers
/// nothing, where the clause's goal is refused).
#[test]
fn check_narrows_as_domain_did() {
    let mut kb = load_kb_with(NARROW);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.n.g(?r)"), [1]);
    assert_eq!(pattern_answer_counts(&mut kb, "s3b2.n.onlyInt(true)"), (0, 0));
    assert_eq!(pattern_answer_counts(&mut kb, "s3b2.n.onlyInt(5)"), (1, 1));
    let with = |head: &str| {
        NARROW.replace("  rule onlyInt(?x)", &format!("  rule viaOnlyInt(?r) :- onlyInt(true), ?r <=> 1\n  rule onlyInt({head})"))
    };
    let mut kb = load_kb_with(&with("?x"));
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.n.viaOnlyInt(?r)"), Vec::<i64>::new());
    let errors = load_errors_of(&with("?x: Int64"));
    assert!(
        errors.len() == 1
            && errors[0].contains("type mismatch in onlyInt._1 (rule-column): expected Int64, got Bool"),
        "the clause at the narrowed column: {errors:#?}"
    );
}

const ROW2: &str = r#"
namespace s3b2.r2
  import anthill.prelude.{Bool, Int64}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Wrap[T]
    entity wrap(v: T)
    rule isT(?x) :- SortDomain[T = T], SortDomain[T = T].check(?x, [], ?)
  end

  fact holds(true)
  fact holds(5)
  rule viaIsT(?r) :- Wrap[T = Bool].isT(true), ?r <=> 1
  rule viaNested(?r) :- Wrap[T = Wrap[T = Bool]].isT(wrap(v: true)), ?r <=> 1
  rule viaSome(?v) :- holds(?v), Wrap[T = Bool].isT(?v)
end
"#;

/// ROW 2: A `check` AT THE ENCLOSING SORT'S PARAMETER READS THE DICTIONARY THE CITATION PASSES AT
/// IT (proposal 077 §9), as a typed column at `T` does. `Wrap[T = Bool].isT(true)` answers; a
/// nested bracket reads `Wrap[T = Bool]`'s. The check filters: of `holds`'s `true` and `5`,
/// `viaSome` answers `true` alone, and `Wrap[T = Bool].isT(5)` has no answer, in a clause and in a
/// query. The head of `isT` writes no type, so its argument fixes nothing for `T` (proposal 060 §3):
/// `Wrap.isT(true)` is refused, naming the bracket.
///
/// FAILS with the parameter's `check` not lowered (`lower_parameter_check_goal` returns `None`: the
/// program is refused, "a sort's type bracket … is not read"; PL), and with the narrowing at the
/// parameter backed out (`isT(5)` is not refused; NP). FAILS with a lowered `check` read as its
/// dispatch (WR: the query `Wrap[T = Bool].isT(5)` is not refused), with the citation's parameter
/// slot not pinned (CP: `viaSome` answers `5` too), with the query's converter reading no bracket
/// (QC: the bracket reaches the converter unread, which panics, "parse-only Term::ParseAux"), and
/// with the loader refusing the bracket before conversion, as before the step (QB: "a companion
/// receiver's type bracket is not read in a query pattern").
#[test]
fn a_check_at_the_sorts_parameter_reads_the_citations_dictionary() {
    let mut kb = load_kb_with(ROW2);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.r2.viaIsT(?r)"), [1]);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.r2.viaNested(?r)"), [1]);
    assert_eq!(shown_rows(&mut kb, "s3b2.r2.viaSome"), [("true".to_string(), true)]);
    assert_eq!(pattern_answer_counts(&mut kb, "s3b2.r2.Wrap[T = anthill.prelude.Bool].isT(5)"), (0, 0));
    assert_eq!(pattern_answer_counts(&mut kb, "s3b2.r2.Wrap[T = anthill.prelude.Bool].isT(true)"), (1, 1));
    let with = |rule: &str| ROW2.replace("  fact holds(true)\n", &format!("  fact holds(true)\n  {rule}\n"));
    let mut kb = load_kb_with(&with("rule bad(?r) :- Wrap[T = Bool].isT(5), ?r <=> 1"));
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.r2.bad(?r)"), Vec::<i64>::new());
    assert_refused_naming(
        &load_errors_of(&with("rule viaBare(?r) :- Wrap.isT(true), ?r <=> 1")),
        &["`isT` takes the `SortDomain` at `Wrap`'s `T`, and nothing at the goal fixes it"],
        "a goal that leaves the parameter out",
    );
}

/// `fill` AT THE SORT'S PARAMETER gives the values of the type that the citation fixes, and tests a
/// value it is given, through the `SortDomainFill` that the citation passes (WI-20261221-KRBX3; it
/// was refused at load, "in a rule body is not read"). FAILS with `lower_parameter_domain_goal` left
/// out for a `fill`.
#[test]
fn fill_at_the_sorts_parameter_reads_what_the_citation_passes() {
    let mut kb = load_kb_with(
        &ROW2
            .replace("  end\n\n  fact", "    rule fl(?x) :- SortDomainFill[T = T].fill(?x)\n  end\n\n  fact")
            .replace("\nend\n", "\n  rule viaFill(?v) :- Wrap[T = Bool].fl(?v)\nend\n"),
    );
    let mut got = shown_rows(&mut kb, "s3b2.r2.viaFill");
    got.sort();
    assert_eq!(got, [("false".to_string(), true), ("true".to_string(), true)]);
}

const BLOCK_AT_PARAMETER: &str = r#"
namespace s3b2.bp
  import anthill.prelude.{Int64, Bool}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Box[T]
    entity box(v: T)
    provides SortDomainFill[T = Box[T = T]] :- SortDomain[T = T] where
      rule fill(?x) :- ?x <=> box(v: ?v), SortDomain[T = T].check(?v, [], ?)
    end
  end
  rule bad(?r) :- SortDomain[T = Box[T = Int64]].check(box(v: true), [], ?), ?r <=> 1
  rule good(?r) :- SortDomain[T = Box[T = Int64]].check(box(v: 5), [], ?), ?r <=> 2
end
"#;

/// A PROVISION BLOCK'S `check` AT THE SORT'S PARAMETER IS READ THROUGH THE PROVISION'S CONDITION,
/// not lowered as a rule of the sort is: no citation passes a block rule a dictionary. With the
/// condition, `Box[T = Int64]`'s `check` refutes a box of a `Bool` and passes a box of an `Int64`.
/// Without it the goal is refused, naming the condition, as `fill` there is. Found by step 2's
/// review: lowered as a rule of the sort, the read was routed by nothing and `bad` answered `1`.
/// FAILS with the block skip backed out (BB: the program without the condition loads).
#[test]
fn a_blocks_check_at_the_parameter_reads_the_provisions_condition() {
    let mut kb = load_kb_with(BLOCK_AT_PARAMETER);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.bp.bad(?r)"), Vec::<i64>::new());
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.bp.good(?r)"), [2]);
    let errors = load_errors_of(&BLOCK_AT_PARAMETER.replace(" :- SortDomain[T = T] where", " where"));
    assert_eq!(errors.len(), 1, "one refusal, at the block's goal: {errors:#?}");
    assert!(
        refused_at(&errors, "8:43", "through a condition of the provision"),
        "the refusal names the condition: {errors:#?}"
    );
}

const QUERIED: &str = r#"
namespace s3b2.q
  import anthill.prelude.{Bool, Int64}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  fact holds(true)
  fact code(?c)
end
"#;

/// A QUERY READS THE BRACKET BEFORE A RELATION'S GOAL AS A RULE BODY DOES (question 2): a sort's
/// relation at its parameter, and `SortDomain`'s `check`, which the query lowers to its dispatch
/// as a clause's is. `check` refutes a value of another type, and its negation holds there.
///
/// FAILS with the query's converter reading no bracket (QC: the bracket reaches the converter
/// unread, which panics, "parse-only Term::ParseAux"), with the loader refusing the bracket before
/// conversion, as before the step (QB: "a companion receiver's type bracket is not read in a query
/// pattern"), and with the query's member goals not lowered (QL: `check(5)` answers nothing, where
/// it holds).
#[test]
fn a_query_reads_a_goals_bracket() {
    let mut kb = load_kb_with(QUERIED);
    assert_eq!(pattern_answer_counts(&mut kb, "s3b2.q.Wrap[T = anthill.prelude.Bool].el(true)"), (1, 1));
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "s3b2.q.Wrap[T = anthill.prelude.Bool].el(5)"),
        &["type mismatch in el._1 (rule-column): expected Bool, got Int64"],
        "the bracket's type at the column",
    );
    let check = |arg: &str| format!("anthill.reflect.SortDomain[T = anthill.prelude.Int64].check({arg}, [], ?)");
    assert_eq!(pattern_answer_counts(&mut kb, &check("5")), (1, 1));
    assert_eq!(pattern_answer_counts(&mut kb, &check("\"a\"")), (0, 0));
    assert_eq!(pattern_answer_counts(&mut kb, &format!("not({})", check("\"a\""))), (1, 1));
}

/// A QUERY REFUSES A BRACKET IT DOES NOT READ, saying where: a bracket that holds a variable on a
/// goal, a bracket on a relation that is no goal, and one in a quoted term. Each says "a query",
/// where a rule body's says "a rule body". FAILS with the text's place backed out
/// (`refuse_unread_brackets` given "a rule body" for a query; WI), with the query's converter
/// reading no bracket (QC: the bracket reaches the converter unread, which panics, "parse-only
/// Term::ParseAux"), and with the loader refusing the bracket before conversion, as before the step
/// (QB: "a companion receiver's type bracket is not read in a query pattern").
#[test]
fn a_query_refuses_a_bracket_it_does_not_read() {
    let mut kb = load_kb_with(QUERIED);
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "anthill.reflect.SortDomain[T = ?t].check(5, [], ?)"),
        &["the query's goal of `anthill.reflect.SortDomain.check`", "in a query is not read"],
        "a bracket that holds a variable",
    );
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "s3b2.q.holds(s3b2.q.Wrap[T = anthill.prelude.Bool].el)"),
        &["in a query is not read where the relation is no goal"],
        "a bracket on a relation that is no goal",
    );
    assert_refused_naming(
        &query_pattern_refusals(
            &mut kb,
            "s3b2.q.code(anthill.reflect.quoted(term: s3b2.q.Wrap[T = anthill.prelude.Bool].el(true)))",
        ),
        &["a sort's type bracket on `s3b2.q.Wrap.el` is not read in a quoted term of a query pattern"],
        "a bracket in a quoted term",
    );
}

const PUSH_CHOICE: &str = r#"
namespace s3b2.pc
  import anthill.prelude.{Int64}
  import anthill.kernel.{push_choice}
  fact left(1)
  fact right(2)
  rule push_choice(left(3), right(3)) :- true
  rule answer(?n) :- push_choice(left(?n), right(?n))
end
"#;

/// A BUILTIN IS ADDITIVE WITH A PROGRAM'S CLAUSES (kernel-language §5.3, WI-899): a clause of
/// `push_choice` adds its answer `3` to the builtin's `1` and `2`.
#[test]
fn a_clause_of_a_builtin_adds_its_answers() {
    let mut kb = load_kb_with(PUSH_CHOICE);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.pc.answer(?n)"), [1, 2, 3]);
}

const SPEC_TYPED: &str = r#"
namespace s3b2.sp
  import anthill.prelude.{Int64, String}
  sort Marker
    sort T = ?
    operation mk(x: T) -> T
  end
  fact mixed(1)
  fact mixed("a")
end
"#;

/// A QUERY'S TYPED VARIABLE AT A SPEC IS REFUSED WHERE THE QUERY IS TYPED, as a rule's variable
/// typed so is refused at load (WI-20261006-8DXVK, `provision::check_rule_sort_uses`): no value is
/// a `Marker`, a spec over its parameter `T`. Found by the step, which left the kernel's test
/// reached by no program it writes: before, `mixed(?x: Marker)` reached the test at run time,
/// which warned and answered `1` and `"a"`, each on a residual `domain(…, Marker)`. THE CONTROL: at
/// `Int64` the query answers once, definitely. FAILS with the query's refusal backed out (QS: the
/// query reaches the kernel's test, which refuses it as a generator's fault, and says nothing of
/// the query).
#[test]
fn a_querys_typed_variable_at_a_spec_is_refused() {
    let mut kb = load_kb_with(SPEC_TYPED);
    for ty in ["s3b2.sp.Marker", "s3b2.sp.Marker[T = anthill.prelude.Int64]"] {
        assert_refused_naming(
            &query_pattern_refusals(&mut kb, &format!("s3b2.sp.mixed(?x: {ty})")),
            &[
                "the query's typed variable `?x` is typed `s3b2.sp.Marker`, a spec over its \
                 parameter `T`",
                "so nothing matches",
            ],
            ty,
        );
    }
    // `mixed(1)` alone: the query's typed variable is checked in front of its goal.
    assert_eq!(pattern_answer_counts(&mut kb, "s3b2.sp.mixed(?x: anthill.prelude.Int64)"), (1, 1));
}
