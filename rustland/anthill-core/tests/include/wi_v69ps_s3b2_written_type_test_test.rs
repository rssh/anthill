//! WI-20261127-V69PS — proposal 077 §9, S3b step 2: THE WRITTEN `domain` GOAL GOES. A program
//! asks whether a value is an `X` with `SortDomain[T = X].check(?x)`. The kernel's own type tests,
//! `anthill.kernel.domain` and `anthill.kernel.__domain_guard`, are refused wherever a program or
//! a query writes one, at the goal, and the refusal names the `check` to write where one loads
//! (`typing::rule_constraints::refuse_written_type_test`). The goals the loader and the typer build
//! on them — a typed head's guard, a primitive's `check`, a sort with no constructors' `fill` —
//! are stamped by the pass that builds them, and pass.
//!
//! DECIDED WITH THE USER (2026-12-10; the design doc, "S3b.2 — the plan and the questions"):
//!  1. "Yes, check narrows": at a type with no variable, `check` narrows its value as `domain` did,
//!     and at the enclosing sort's parameter to that parameter.
//!  2. "Read brackets in queries": a query reads the bracket before a relation's goal as a rule
//!     body does (`Wrap[T = Bool].el(true)`, `SortDomain[T = Int64].check(5)`).
//!  3. "Refused, no repair": a type with a variable, or an expression that is no type, names no
//!     `check`. Nor does a sort written with its parameter left out, nor a type with no
//!     `SortDomain` (a spec's instance, an abstract sort's with a parameter, a function type),
//!     whose `check` would be refused in turn; each refusal says which.
//!  4. "Refuse in step 2": a clause whose head is a kernel builtin is refused at load. The suite
//!     found that every other builtin is additive with a program's clauses by design
//!     (kernel-language §5.3, WI-899), and the user narrowed it (2026-12-10, "Only the type
//!     tests"): a clause of `anthill.kernel.domain` or `__domain_guard` is refused.
//!
//! Row 2 of the step: in `sort Wrap[T]`, `SortDomain[T = T].check(?x)` reads the dictionary the
//! citation passes at `T`, as a typed column at `T` reads it (`block_members::
//! lower_parameter_check_goal`), so `Wrap[T = Bool].isT(true)` answers.
//!
//! BACK-OUTS: measured over wi_tests one switch at a time; the table is in the design doc,
//! "S3b.2 — back-outs", and each row below names the switches it fails under.

use crate::common::{
    assert_refused_naming, load_errors_of, load_kb_with, pattern_answer_counts, pattern_last_ints,
    query_pattern_refusals, shown_rows,
};

/// The refusal's text where it names a `check`: `SortDomain[T = {ty}].check({value})`, got the
/// kernel's `{test}`.
fn names_check(test: &str, ty: &str, value: &str) -> String {
    format!(
        "expected the type test a program writes, `SortDomain[T = {ty}].check({value})`, got \
         `anthill.kernel.{test}`, the kernel's own test, which a program does not write"
    )
}

/// The refusal's text where it names none: the kernel's `domain` at `ty`, which `why`.
fn names_no_check(ty: &str, why: &str) -> String {
    format!(
        "expected the type test a program writes, `SortDomain[T = X].check(…)`, its `X` the \
         enclosing sort's parameter or a type with no variable that a `SortDomain` provision \
         answers, got `anthill.kernel.domain`, the kernel's own test, which a program does not \
         write, at `{ty}`, which {why}"
    )
}

/// Whether one of `errors` is at `at` (`line:col`) and says `says`.
fn refused_at(errors: &[String], at: &str, says: &str) -> bool {
    let at = format!("{at}: ");
    errors.iter().any(|e| e.starts_with(&at) && e.contains(says))
}

const WRITTEN: &str = r#"
namespace s3b2.w
  import anthill.prelude.{Int64, String, List}
  import anthill.kernel.{domain, __domain_guard}
  sort Box
    sort T = ?
    entity box(v: T)
  end
  fact holds(1)
  rule viaGuard(?v) :- holds(?v), __domain_guard(?v, Int64)
  rule viaQualified(?v) :- holds(?v), anthill.kernel.domain(?v, Int64)
  rule atArrow(?f) :- domain(?f, (Int64) -> Int64)
  rule atBare(?b) :- domain(?b, Box)
  rule atBox(?b) :- domain(?b, Box[T = Int64])
end
"#;

/// THE KERNEL'S TESTS WRITTEN IN A CLAUSE ARE REFUSED, each at its goal, imported or qualified,
/// naming the `check` to write where one loads. The guard is refused as `domain` is. Where none
/// loads the refusal says why: a function type has no `SortDomain`; `Box` leaves its parameter
/// `T` unwritten. THE CONTROL: the program written with each `check` loads and answers.
///
/// FAILS with the refusal backed out (`refuse_written_type_test` returns `false`: the program
/// loads), with no `SortDomain` asked of the type (`atArrow` names a `check`), with no unwritten
/// parameter named (`atBare` says "holds a variable"), and with an infix term spanned by its
/// operands again (`atArrow` quotes `Int64) -> Int64`).
#[test]
fn the_kernels_type_test_written_in_a_clause_is_refused_naming_its_check() {
    let errors = load_errors_of(WRITTEN);
    assert_eq!(errors.len(), 5, "one refusal at each goal: {errors:#?}");
    assert!(
        refused_at(&errors, "10:35", "type mismatch in __domain_guard.goal (type-test)")
            && refused_at(&errors, "10:35", &names_check("__domain_guard", "Int64", "?v"))
            && refused_at(&errors, "11:39", "type mismatch in domain.goal (type-test)")
            && refused_at(&errors, "11:39", &names_check("domain", "Int64", "?v"))
            && refused_at(
                &errors,
                "12:23",
                &names_no_check("(Int64) -> Int64", "has no `SortDomain`, so no `check` tests it"),
            )
            && refused_at(&errors, "13:22", &names_no_check("Box", "leaves its parameter `T` unwritten"))
            && refused_at(&errors, "14:21", &names_check("domain", "Box[T = Int64]", "?b")),
        "each refusal at its goal, naming its `check` or why there is none: {errors:#?}"
    );
    let checked = WRITTEN
        .replace("import anthill.kernel.{domain, __domain_guard}", "import anthill.reflect.{SortDomain, SortDomainFill}")
        .replace("__domain_guard(?v, Int64)", "SortDomain[T = Int64].check(?v)")
        .replace("anthill.kernel.domain(?v, Int64)", "SortDomain[T = Int64].check(?v)")
        .replace("  rule atArrow(?f) :- domain(?f, (Int64) -> Int64)\n", "")
        .replace("  rule atBare(?b) :- domain(?b, Box)\n", "")
        .replace("domain(?b, Box[T = Int64])", "SortDomain[T = Box[T = Int64]].check(?b)");
    let mut kb = load_kb_with(&checked);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.w.viaGuard(?v)"), [1]);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.w.viaQualified(?v)"), [1]);
    assert_eq!(pattern_answer_counts(&mut kb, "s3b2.w.atBox(s3b2.w.Box.box(v: 1))"), (1, 1));
}

/// A QUERY THAT WRITES THE KERNEL'S TEST IS REFUSED THE SAME WAY, where it is typed, naming the
/// same `check`; the guard too. THE CONTROL: the `check` it names holds of `1`.
///
/// FAILS with the refusal backed out (T): each query types, and answers. FAILS at the control,
/// `SortDomain[T = Int64].check(1)`, with the query's converter reading no bracket (QC: the bracket
/// reaches the converter unread, which panics, "parse-only Term::ParseAux"), with the loader
/// refusing the bracket before conversion, as before the step (QB: "a companion receiver's type
/// bracket is not read in a query pattern"), and with the query's member goals not lowered (QL: it
/// answers nothing).
#[test]
fn the_kernels_type_test_in_a_query_is_refused_naming_its_check() {
    let mut kb = load_kb_with(WRITTEN.replace("  rule", "  -- rule").as_str());
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "anthill.kernel.domain(1, anthill.prelude.Int64)"),
        &["type mismatch in domain.goal (type-test)", &names_check("domain", "Int64", "1")],
        "the kernel's `domain` in a query",
    );
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "anthill.kernel.__domain_guard(1, anthill.prelude.Int64)"),
        &[&names_check("__domain_guard", "Int64", "1")],
        "the guard in a query",
    );
    assert_eq!(
        pattern_answer_counts(&mut kb, "anthill.reflect.SortDomain[T = anthill.prelude.Int64].check(1)"),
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
  rule g(?r) :- holds(?v), SortDomain[T = Int64].check(?v), ?r <=> U.ilen(?v)
  rule onlyInt(?x) :- SortDomain[T = Int64].check(?x)
end
"#;

/// `check` NARROWS AS `domain` DID (question 1, "Yes, check narrows"). `holds`'s column has no
/// type its clauses share, so `U.ilen(?v)` needs `?v` narrowed first, and `check` at `Int64` does:
/// `g` loads and answers `1`. A column `check` narrows is its relation's column type wherever the
/// relation is read: `onlyInt(true)` is refused in a rule body and in a query alike, though the
/// relation's clause holds the `check` lowered to its dispatch by then.
///
/// FAILS with the narrowing backed out (`constrain_check_test` returns at once: `g` is refused at
/// `U.ilen(?v)`), and with a lowered `check` narrowing nothing (the query `onlyInt(true)` answers
/// nothing, where the clause's goal is refused).
#[test]
fn check_narrows_as_domain_did() {
    let mut kb = load_kb_with(NARROW);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.n.g(?r)"), [1]);
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "s3b2.n.onlyInt(true)"),
        &["type mismatch in onlyInt._1 (rule-column): expected Int64, got Bool"],
        "the query at the narrowed column",
    );
    let errors = load_errors_of(&NARROW.replace(
        "  rule onlyInt(?x)",
        "  rule viaOnlyInt(?r) :- onlyInt(true), ?r <=> 1\n  rule onlyInt(?x)",
    ));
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
    rule isT(?x) :- SortDomain[T = T], SortDomain[T = T].check(?x)
  end

  fact holds(true)
  fact holds(5)
  rule viaIsT(?r) :- Wrap[T = Bool].isT(true), ?r <=> 1
  rule viaBare(?r) :- Wrap.isT(true), ?r <=> 1
  rule viaNested(?r) :- Wrap[T = Wrap[T = Bool]].isT(wrap(v: true)), ?r <=> 1
  rule viaSome(?v) :- holds(?v), Wrap[T = Bool].isT(?v)
end
"#;

/// ROW 2: A `check` AT THE ENCLOSING SORT'S PARAMETER READS THE DICTIONARY THE CITATION PASSES AT
/// IT (proposal 077 §9), as a typed column at `T` does. `Wrap[T = Bool].isT(true)` answers; a
/// citation that leaves `T` free reads `true`'s; a nested bracket reads `Wrap[T = Bool]`'s. The
/// check filters: of `holds`'s `true` and `5`, `viaSome` answers `true` alone. And it narrows to
/// the parameter, so `Wrap[T = Bool].isT(5)` is refused at the argument, in a clause and in a
/// query.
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
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.r2.viaBare(?r)"), [1]);
    assert_eq!(pattern_last_ints(&mut kb, "s3b2.r2.viaNested(?r)"), [1]);
    assert_eq!(shown_rows(&mut kb, "s3b2.r2.viaSome"), [("true".to_string(), true)]);
    assert_refused_naming(
        &query_pattern_refusals(&mut kb, "s3b2.r2.Wrap[T = anthill.prelude.Bool].isT(5)"),
        &["type mismatch in isT._1 (rule-column): expected Bool, got Int64"],
        "the query at the parameter's narrowed column",
    );
    let errors = load_errors_of(&ROW2.replace(
        "  fact holds(true)\n",
        "  fact holds(true)\n  rule bad(?r) :- Wrap[T = Bool].isT(5), ?r <=> 1\n",
    ));
    assert!(
        errors.len() == 1
            && errors[0].contains("type mismatch in isT._1 (rule-column): expected Bool, got Int64"),
        "the clause at the parameter's narrowed column: {errors:#?}"
    );
}

/// `fill` AT THE SORT'S PARAMETER STAYS REFUSED, and its refusal names what does fill there: a
/// typed column, through the dictionary the citation passes. FAILS with the refusal's last clause
/// backed out (`refuse_unread_brackets`'s `at_sort_parameter`).
#[test]
fn fill_at_the_sorts_parameter_names_the_typed_column() {
    let errors = load_errors_of(&ROW2.replace(
        "    rule isT(?x) :- SortDomain[T = T], SortDomain[T = T].check(?x)\n",
        "    rule isT(?x) :- SortDomain[T = T], SortDomain[T = T].check(?x)\n    rule fl(?x) :- SortDomainFill[T = T].fill(?x)\n",
    ));
    assert_refused_naming(
        &errors,
        &[
            "in a rule body is not read",
            "a value of the sort's parameter is filled by a typed column — `rule r(?x: T) :- …` \
             fills `?x` through the dictionary the citation passes at `T`",
        ],
        "`fill` at the sort's parameter",
    );
}

const BLOCK_AT_PARAMETER: &str = r#"
namespace s3b2.bp
  import anthill.prelude.{Int64, Bool}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Box[T]
    entity box(v: T)
    provides SortDomainFill[T = Box[T = T]] :- SortDomain[T = T] where
      rule fill(?x) :- ?x <=> box(v: ?v), SortDomain[T = T].check(?v)
    end
  end
  rule bad(?r) :- SortDomain[T = Box[T = Int64]].check(box(v: true)), ?r <=> 1
  rule good(?r) :- SortDomain[T = Box[T = Int64]].check(box(v: 5)), ?r <=> 2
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
    let check = |arg: &str| format!("anthill.reflect.SortDomain[T = anthill.prelude.Int64].check({arg})");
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
        &query_pattern_refusals(&mut kb, "anthill.reflect.SortDomain[T = ?t].check(5)"),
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

const TYPE_TEST_HEADS: &str = r#"
namespace s3b2.h
  import anthill.prelude.{Int64}
  import anthill.kernel.{domain}
  fact anthill.kernel.domain(1, Int64)
  rule domain(?x, Int64) :- ?x <=> 2
  fact anthill.kernel.__domain_guard(1, Int64)
end
namespace anthill.kernel
  import anthill.prelude.{Int64}
  fact domain(3, Int64)
end
"#;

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

/// A CLAUSE OF THE KERNEL'S TYPE TEST IS REFUSED (question 4, narrowed by the user, 2026-12-10,
/// "Only the type tests"): a fact or a rule, its head written qualified, imported, or in the
/// test's namespace reopened. A clause of one passed values the test refutes: over `fact
/// anthill.kernel.domain("a", Int64)`, `SortDomain[T = Int64].check("a")` held (MEASURED with the
/// refusal backed out). Every other builtin is additive with a program's clauses
/// (kernel-language §5.3, WI-899). THE CONTROL: a clause of `push_choice` loads, and adds its
/// answer `3` to the builtin's `1` and `2`. FAILS with the refusal backed out (BH: the program
/// loads).
#[test]
fn a_clause_of_the_kernels_type_test_is_refused() {
    let errors = load_errors_of(TYPE_TEST_HEADS);
    let refusal = |kind: &str, functor: &str| {
        format!(
            "a {kind} whose head is `{functor}` is refused: `{functor}` is the kernel's type test, \
             which a program does not write, and a clause of it would pass a value the test \
             refutes"
        )
    };
    assert_eq!(errors.len(), 4, "one refusal at each clause of a type test: {errors:#?}");
    for (at, kind, functor) in [
        ("5:8", "fact", "anthill.kernel.domain"),
        ("6:8", "rule", "anthill.kernel.domain"),
        ("7:8", "fact", "anthill.kernel.__domain_guard"),
        ("11:8", "fact", "anthill.kernel.domain"),
    ] {
        assert!(
            refused_at(&errors, at, &refusal(kind, functor)),
            "{kind} of `{functor}` at {at}: {errors:#?}"
        );
    }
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
