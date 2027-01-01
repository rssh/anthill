//! WI-20261127-V69PS, proposal 077 stage S4, steps 2 and 3 — THE PRIMITIVE TYPES WRITE THEIR
//! DOMAINS IN THE LIBRARY (077 §1: "A primitive's provision is written in the stdlib's source,
//! not in Rust"). `stdlib/anthill/prelude/bool.anthill` holds
//!
//! ```anthill
//! provides SortDomainFill[T = Bool] where
//!   rule fill(true) :- true
//!   rule fill(false) :- true
//! end
//! ```
//!
//! and `int64.anthill`, with `bigint.anthill`, `float.anthill` and `string.anthill` alike, each
//! over a test of its own (`anthill.reflect.is_int64`, `is_bigint`, `is_float`, `is_string`):
//!
//! ```anthill
//! provides SortDomainFill[T = Int64] where
//!   rule fill(?x) :- is_int64(?x)
//! end
//! provides SortDomain[T = Int64] where
//!   rule check(?x, ?rest, ?rest) :- is_int64(?x)
//! end
//! ```
//!
//! `fill` IS WRITTEN OVER THE TYPE'S TEST, NOT OVER `check` (user, 2026-12-24; question 6 of
//! `docs/design/077-s4-plan.md`). Step 3 was first built with `rule fill(?x) :- check(?x)`. The
//! load puts `nonvar` in front of a `check` that a block writes, so that `fill` ran it too, in
//! front of a test that waits by itself. A `fill` by name took 8.4 µs a value where it took 3.7
//! before the stage (`docs/measurements/077-s4/prims-time.txt`), and a precondition written over
//! it was refused at a call that passes a parameter
//! ([`a_precondition_over_fill_by_name_is_proved_of_a_typed_parameter`]).
//!
//! The load reads each block as the type's domain, as it reads a block of any sort. Until step 2
//! `kb::fill_derive` made `Bool`'s two clauses itself, from a table of the type's literals, and
//! queued no domain job for a primitive type: a block written in `Bool` loaded and was read by
//! nothing (MEASURED 2026-12-23, `docs/measurements/077-s4/before-lib.txt`). Until step 3 it gave
//! each of the four other types the kernel's type test for a `fill`. Nothing in the loader knows
//! a primitive type's values now: one that writes no domain has none.
//!
//! NO ANSWER OF THE LIBRARY OVER A VALUE OF ONE OF THE FIVE TYPES MOVES, by design: each block
//! writes what the loader made. So the rows that drive the domains through the library as it is
//! — `wi_5tk6b_bool_domain_test`, and [`the_librarys_bool_answers_as_before`] and
//! [`each_literal_is_a_value_of_one_of_the_four_types`] here — pass with and without the steps,
//! and what measures them is a LIBRARY WHOSE BLOCK IS CHANGED: [`library_with`] loads a copy of
//! the library with one file's text edited, and the answers follow the edit.
//!
//! WHAT STEP 3 DOES MOVE (MEASURED 2026-12-23 and, with the `fill` line of question 6,
//! 2026-12-24; 213 queries, `docs/measurements/077-s4/before-step3.txt` and `after-step3.txt`;
//! `docs/design/077-s4-plan.md` §8): the kernel's test
//! compared types, and waited on a value whose type has a variable in it; the four tests read
//! which kind of literal a value is, and refuse one that is none
//! ([`a_value_that_is_no_literal_is_refused_at_once`]). And what a waiting answer prints is the
//! block's test, `is_int64(?)`, where it was `domain(?, Int64)`.
//!
//! THE FOUR TESTS ARE BUILTINS OF THE SEARCH (`resolve::BuiltinTag::IsLiteralOf`), as `nonvar`
//! and `ground` are, with a reflect host operation for an operation body. Run as a host operation
//! in a goal, one test of a value took about 30 µs where the kernel's took 4, and a proof made at
//! load could not take a parameter of the type to pass it
//! ([`a_proof_takes_a_typed_parameter_to_pass_its_types_test`]).
//!
//! BACK-OUTS, measured 2026-12-24, each a temporary mutation of one file in one build, over this
//! file, `wi_5tk6b_bool_domain_test`, `wi743_finite_domain_test`,
//! `wi_v69ps_s3b3_typechecked_arguments_test`, `wi_dapcn_s35d_sort_with_no_constructors_test`,
//! `wi_dapcn_s35d_refused_at_load_test`, `wi_dapcn_s35e_no_type_off_a_value_test` and
//! `wi_v69ps_s3b6a_function_values_test`: 85 rows, which all pass with no mutation. Each row
//! here names the axes that fail it, and what it answered under each.
//!
//! | axis | the mutation | rows it fails |
//! |---|---|---|
//! | [J] | `kb/load.rs`: no domain job is queued for a primitive type, so its block is read by nothing and the type has no domain | 26: eleven here, fifteen elsewhere |
//! | [T] | `kb/typing/trusted_columns.rs`: a primitive type's written domain is read as any written domain, whose values are tested again | 4: three here, one elsewhere |
//! | [D] | `kb/fill_derive.rs`: `decline_primitives_that_write_no_domain` is not run | 2, here |
//! | [H] | `kb/mod.rs`: the four tests are not registered as builtins of the search, so a goal runs the host operation | 8: four here, four elsewhere |
//! | [P] | `kb/resolve.rs`: the proof's rule for a typed parameter never holds | 5: two here, three elsewhere |
//! | [F] | `stdlib/anthill/prelude/int64.anthill`: `fill` is written over the block's `check`, `rule fill(?x) :- check(?x)`, as step 3 was first built | 4: three here, one elsewhere |
//! | [Y] | `kb/resolve.rs`: in a proof the test holds of a parameter of ANY type | 2, here |
//! | [A] | `kb/resolve.rs`: the proof's rule does not read the goal's count of arguments | 1, here |
//! | [U] | `kb/resolve.rs`: a variable with no value FAILS the test, where it waits | 8: three here, five elsewhere |
//! | [C] | `kb/resolve.rs`: a goal with another count of arguments FAILS, where the fault is said | 1, here |
//! | [E] | `kb/resolve.rs`: an operand that is a call is not evaluated | 1, here |
//! | [V] | `kb/resolve.rs`: the test waits on a value that is not ground | 1, here |
//! | [K] | `eval/builtins.rs`: the four host operations are not registered | 1, here |
//! | [S] | `kb/resolve.rs`: the test's failure over a proof's constant stands, where it is undecided | 1, here |
//!
//! THE ROWS ELSEWHERE. Three proof rows of `wi_dapcn_s35e_no_type_off_a_value_test` fail under
//! [H], [P] and [J]: `a_law_a_proof_uses_is_at_the_typers_types`,
//! `a_laws_guard_passes_its_typed_relation_the_laws_type` and
//! `a_generic_callees_law_is_at_the_callers_types`.
//! `wi_v69ps_s3b3_typechecked_arguments_test::a_value_that_the_load_proves_holds_at_its_column` fails under [T] and
//! [J]. Eleven more fail under [J]:
//! `wi743_finite_domain_test::bool_has_a_derived_domain_and_enumerates`;
//! `wi_5tk6b_bool_domain_test`'s `a_bool_inside_a_value_enumerates`,
//! `a_primitive_has_no_value_face`, `a_rigid_type_variable_at_bool_counts_two`,
//! `a_spine_of_free_bool_cells_fills` and `an_unbound_bool_column_enumerates_true_then_false`;
//! `wi_dapcn_s35d_refused_at_load_test::a_requirement_of_another_spec_leaves_a_parameters_slot_to_it`;
//! `wi_dapcn_s35d_sort_with_no_constructors_test::its_fill_gives_no_value`;
//! `wi_dapcn_s35e_no_type_off_a_value_test`'s `a_domain_goal_at_a_type_with_a_variable_is_refused`
//! and `a_literal_the_contract_writes_is_at_its_typed_type`;
//! `wi_v69ps_s3b6a_function_values_test::a_type_that_names_a_variable_waits`.
//! Of those eleven, `its_fill_gives_no_value`, which holds the text of a
//! waiting `fill`, fails under [F], [H] and [U] too: it answers `nonvar(?)` and
//! `check#SortDomain(?)` under [F], `eq(is_int64(?), true)` under [H], and nothing under [U].
//! Four more fail under [U] alone, each over a `fill` of a variable with no value, which has no
//! answer there: `wi743_finite_domain_test`'s `a_constructorless_bound_keeps_wi742` and
//! `a_leaf_element_type_is_answered_exactly_once`,
//! `wi_5tk6b_bool_domain_test::infinite_primitives_keep_the_waiting_check` and
//! `wi_dapcn_s35e_no_type_off_a_value_test::a_guards_element_is_what_the_carriers_provision_says`.
//! Until question 6 a `fill` reached the test through `check`'s wait for a value, and [U] failed
//! one row.
//!
//! UNDER [H] EVERY ANSWER IS THE SAME: registered as builtins the four tests answer what the host
//! operations answered, and what moves is the time (`docs/measurements/077-s4/prims-time.txt`),
//! the proofs made at load, one refusal at load (`a_goal_that_gives_the_test_another_count_
//! of_arguments_is_said`), and the text of a waiting `fill` (above).
//!
//! THE STEPS THEMSELVES have no mutation: the loader's table of `Bool`'s literals and its own
//! test for the four are removed. Step 2 was measured before it was built, with the CLI
//! (`docs/measurements/077-s4/before.txt`, `before-lib.txt`): the library wrote no block and a
//! `Bool` column answered `true` and `false`; a block that left `false` out answered the same;
//! an `Int64` block was not read. So every row here over a changed library fails without them.

use crate::common::{
    assert_refused_naming, expect_loaded, load_errors_of, pattern_answer_counts, rendered_load_errors,
    resolve_with_messages, shown_pattern_rows, stdlib_parsed,
};
use anthill_core::kb::load::{self, NullResolver};
use anthill_core::kb::proof_verify::{verify_proofs, ProofVerdict};
use anthill_core::kb::KnowledgeBase;
use anthill_core::parse;

const PROGRAM: &str = r#"
namespace s4p
  import anthill.prelude.{Bool, Int64, List, Option}
  import anthill.prelude.Option.{some, none}
  import anthill.reflect.{SortDomain, SortDomainFill}

  rule b(?x: Bool) :- true
  rule opts(?o: Option[T = Bool]) :- true
  rule bs(?l: List[T = Bool]) :- true
  rule ints(?x: Int64) :- true

  rule fillB(?x) :- SortDomainFill[T = Bool].fill(?x)
  rule chkB(?x) :- SortDomain[T = Bool].check(?x, [], ?)
  rule chkI(?x) :- SortDomain[T = Int64].check(?x, [], ?)
  rule fillI(?x) :- SortDomainFill[T = Int64].fill(?x)

  -- A typechecked `Bool` passed at a typed column: a literal, a typed variable of the rule
  -- head, a construction that holds one, a list of them.
  rule viaLit(1) :- b(true)
  rule viaFalse(1) :- b(false)
  rule viaVar(?y: Bool) :- b(?y)
  rule viaOpt(1) :- opts(some(true))
  rule viaList(1) :- bs([true, false])
end
"#;

/// The same columns with no goal that names `SortDomain[T = Bool]`, for a library whose `Bool`
/// has no domain: there [`PROGRAM`]'s `fillB` and `chkB` are refused at load.
const COLUMNS: &str = r#"
namespace s4c
  import anthill.prelude.{Bool}
  rule b(?x: Bool) :- true
end
"#;

/// [`COLUMNS`] for `Int64`, for a library whose `Int64` has no domain.
const INT_COLUMNS: &str = r#"
namespace s4d
  import anthill.prelude.{Int64}
  rule i(?x: Int64) :- true
end
"#;

/// STEP 3: the four types whose values are literals without end, each at a typed column and at
/// its domain's two members by name. `src` holds one value of each kind in a column with no
/// type, so each value passed on from it is tested when the program runs.
const PRIMS: &str = r#"
namespace s4q
  import anthill.prelude.{Int64, BigInt, Float, String, Bool, List, Option}
  import anthill.prelude.Option.{some, none}
  import anthill.reflect.{SortDomain, SortDomainFill, Term, is_int64, is_string}

  sort K
    entity k
    entity kf(v: Int64)
  end

  rule anyInt(?x: Int64) :- true
  rule anyBig(?x: BigInt) :- true
  rule anyFloat(?x: Float) :- true
  rule anyStr(?x: String) :- true
  rule fillInt(?x) :- SortDomainFill[T = Int64].fill(?x)
  rule fillBig(?x) :- SortDomainFill[T = BigInt].fill(?x)
  rule fillFloat(?x) :- SortDomainFill[T = Float].fill(?x)
  rule fillStr(?x) :- SortDomainFill[T = String].fill(?x)
  rule chkInt(?x) :- SortDomain[T = Int64].check(?x, [], ?)
  rule chkBig(?x) :- SortDomain[T = BigInt].check(?x, [], ?)
  rule chkFloat(?x) :- SortDomain[T = Float].check(?x, [], ?)
  rule chkStr(?x) :- SortDomain[T = String].check(?x, [], ?)

  fact src(3)
  fact src(3n)
  fact src(3.5)
  fact src("a")
  fact src(true)
  fact src(k)
  fact src(kf(v: 3))
  rule colInt(?x: Int64) :- src(?x), anyInt(?x)
  rule colBig(?x: BigInt) :- src(?x), anyBig(?x)
  rule colFloat(?x: Float) :- src(?x), anyFloat(?x)
  rule colStr(?x: String) :- src(?x), anyStr(?x)
  rule byFillInt(?x) :- src(?x), fillInt(?x)
  rule byFillBig(?x) :- src(?x), fillBig(?x)
  rule byFillFloat(?x) :- src(?x), fillFloat(?x)
  rule byFillStr(?x) :- src(?x), fillStr(?x)
  rule byChkInt(?x) :- src(?x), chkInt(?x)
  rule byChkBig(?x) :- src(?x), chkBig(?x)
  rule byChkFloat(?x) :- src(?x), chkFloat(?x)
  rule byChkStr(?x) :- src(?x), chkStr(?x)

  -- Values that are no literal, each with a part that has no value but two.
  fact odd(kf(v: ?))
  fact odd(some(?))
  fact odd([?])
  fact odd(kf(v: 3))
  fact odd(k)
  rule oddInt(?x) :- odd(?x), chkInt(?x)
  rule oddBig(?x) :- odd(?x), chkBig(?x)
  rule oddFloat(?x) :- odd(?x), chkFloat(?x)
  rule oddStr(?x) :- odd(?x), chkStr(?x)

  -- A value that comes after the test.
  rule lateInt(?x) :- fillInt(?x), ?x <=> 3
  rule lateStr(?x) :- fillStr(?x), ?x <=> "a"

  -- Inside another type.
  rule intList(?l: List[T = Int64]) :- true
  fact lists([1, 2])
  fact lists(["a"])
  fact lists(7)
  rule listsOfInt(?l: List[Int64]) :- lists(?l), intList(?l)

  -- The test written by its name: over a value, before its value comes, over a call, and in
  -- an operation body.
  operation inc(n: Int64) -> Int64 = n + 1
  operation intIn(x: Term) -> Bool = is_int64(x)
  fact five(5)
  rule direct(?x) :- src(?x), is_int64(?x)
  rule directLate(?x) :- is_int64(?x), src(?x)
  rule overCall(?n: Int64) :- five(?n), is_int64(inc(?n))
  rule overCallStr(?n: Int64) :- five(?n), is_string(inc(?n))
  rule atColumn(?n: Int64) :- five(?n), anyInt(inc(?n))
  rule inBody(?x) :- src(?x), intIn(?x) = true

  -- A typechecked `Int64` passed at a typed column: a literal, a typed variable of the rule
  -- head, a list of them.
  rule viaIntLit(1) :- anyInt(3)
  rule viaIntVar(?y: Int64) :- anyInt(?y)
  rule viaIntList(1) :- intList([1, 2])
end
"#;

/// STEP 3: preconditions over a typed rule and over the test by its name, proved at load where
/// a call passes a parameter. The callers name their parameters apart, so a refusal says which
/// call it is.
const PROOFS: &str = r#"
namespace s4r
  import anthill.prelude.{Int64, BigInt, Float, String}
  import anthill.reflect.{SortDomain, SortDomainFill, Term, is_int64}

  rule anyInt(?x: Int64) :- true
  rule anyBig(?x: BigInt) :- true
  rule anyFloat(?x: Float) :- true
  rule anyStr(?x: String) :- true
  rule chkInt(?x) :- SortDomain[T = Int64].check(?x, [], ?)
  rule rawInt(?x) :- is_int64(?x)
  rule rawTwo(?x) :- is_int64(?x, false)
  rule pos(?x: Int64) :- ?x > 0

  operation needsInt(n: Int64) -> Int64 requires anyInt(n) = n
  operation needsBig(n: BigInt) -> BigInt requires anyBig(n) = n
  operation needsFloat(n: Float) -> Float requires anyFloat(n) = n
  operation needsStr(n: String) -> String requires anyStr(n) = n
  operation needsChk(n: Int64) -> Int64 requires chkInt(n) = n
  operation needsRaw(n: Int64) -> Int64 requires rawInt(n) = n
  operation needsPos(n: Int64) -> Int64 requires pos(n) = n
  operation needsTerm(t: Term) -> Term requires rawInt(t) = t
  operation needsOther(t: String) -> String requires rawInt(t) = t
  operation needsTwo(n: Int64) -> Int64 requires rawTwo(n) = n

  operation callsInt(a: Int64) -> Int64 = needsInt(a)
  operation callsBig(b: BigInt) -> BigInt = needsBig(b)
  operation callsFloat(c: Float) -> Float = needsFloat(c)
  operation callsStr(d: String) -> String = needsStr(d)
  operation callsChk(e: Int64) -> Int64 = needsChk(e)
  operation callsExpr(f: Int64) -> Int64 = needsInt(f + 1)
  operation callsIf(g: Int64) -> Int64 = if g > 0 then needsPos(g) else 0
  operation callsRaw(r: Int64) -> Int64 = needsRaw(r)
  operation callsPos(h: Int64) -> Int64 = needsPos(h)
  operation callsTerm(u: Term) -> Term = needsTerm(u)
  operation callsOther(v: String) -> String = needsOther(v)
  operation callsTwo(w: Int64) -> Int64 = needsTwo(w)
end
"#;

/// STEP 3: postconditions over the test of `Int64`, each proved from its operation's body by
/// `proof … by derivation` (`proof_verify::verify_proofs`). Such a proof holds a parameter as a
/// constant that stands for every input.
const CONTRACTS: &str = r#"
namespace s4e
  import anthill.prelude.{Int64}
  import anthill.reflect.{SortDomain, SortDomainFill, is_int64}

  rule anyInt(?x: Int64) :- true
  rule chkInt(?x) :- SortDomain[T = Int64].check(?x, [], ?)
  rule rawInt(?x) :- is_int64(?x)
  rule notInt(?x) :- not rawInt(?x)
  rule notChk(?x) :- not chkInt(?x)
  rule notAny(?x: Int64) :- not anyInt(?x)

  sort Box
    entity box(value: Int64)

    operation lit(x: Int64) -> Int64
      ensures rawInt(result)
      = 3
    proof lit.ensures by derivation end

    operation litNot(x: Int64) -> Int64
      ensures notInt(result)
      = 3
    proof litNot.ensures by derivation end

    operation boxed(x: Int64) -> Box
      ensures notInt(result)
      = box(value: x)
    proof boxed.ensures by derivation end

    operation param(x: Int64) -> Int64
      ensures rawInt(result)
      = x
    proof param.ensures by derivation end

    operation paramNot(x: Int64) -> Int64
      ensures notInt(result)
      = x
    proof paramNot.ensures by derivation end

    operation chkNot(x: Int64) -> Int64
      ensures notChk(result)
      = x
    proof chkNot.ensures by derivation end

    operation colNot(x: Int64) -> Int64
      ensures notAny(result)
      = x
    proof colNot.ensures by derivation end
  end
end
"#;

/// The two blocks `int64.anthill` writes, as [`library_with`]'s edits find it.
const INT64_BLOCK: &str =
    "  provides SortDomainFill[T = Int64] where\n    rule fill(?x) :- is_int64(?x)\n  end\n  provides SortDomain[T = Int64] where\n    rule check(?x, ?rest, ?rest) :- is_int64(?x)\n  end\n";

/// The `fill` line of that block, and the line step 3 was first built with (question 6).
const INT64_FILL: &str = "    rule fill(?x) :- is_int64(?x)\n";
const INT64_FILL_OVER_CHECK: &str = "    rule fill(?x) :- anthill.reflect.nonvar(?x), is_int64(?x)\n";

/// QUESTION 6: a precondition written over `fill` by name, at a call that passes a parameter of
/// the type (`docs/measurements/077-s4/proof-fill.anthill`).
const FILL_PROOF: &str = r#"
namespace s4f
  import anthill.prelude.{Int64}
  import anthill.reflect.{SortDomain, SortDomainFill}

  rule fillInt(?x) :- SortDomainFill[T = Int64].fill(?x)

  operation needs(n: Int64) -> Int64 requires fillInt(n) = n
  operation calls(m: Int64) -> Int64 = needs(m)
end
"#;

/// The two blocks `bool.anthill` writes, as [`library_with`]'s edits find it.
const BOOL_BLOCK: &str = "  provides SortDomainFill[T = Bool] where\n    rule fill(true) :- true\n    rule fill(false) :- true\n  end\n  provides SortDomain[T = Bool] where\n    rule check(true, ?rest, ?rest) :- true\n    rule check(false, ?rest, ?rest) :- true\n  end\n";

/// The two blocks with `false` left out of each.
const BOOL_OF_TRUE_ALONE: &str = "  provides SortDomainFill[T = Bool] where\n    rule fill(true) :- true\n  end\n  provides SortDomain[T = Bool] where\n    rule check(true, ?rest, ?rest) :- true\n  end\n";

/// NOT THE RECIPE, BY NAME: the library with ONE FILE'S TEXT CHANGED, and `program`, in one
/// `load_all` into a fresh KB — the load of the library's own files, which is the one load that
/// can take a library text other than the shared one. `file_holds` picks the file by a line only
/// it has, and `old` is replaced by `new` in it, once.
fn library_with(file_holds: &str, old: &str, new: &str, program: &str) -> Result<KnowledgeBase, Vec<String>> {
    let library = stdlib_parsed();
    let at: Vec<usize> = (0..library.len())
        .filter(|&i| library[i].source.contains(file_holds))
        .collect();
    let [at] = at.as_slice() else {
        panic!("`{file_holds}` picks {} files of the library, not one", at.len());
    };
    let source: &str = &library[*at].source;
    assert_eq!(source.matches(old).count(), 1, "the edit's text stands once in the file: {old:?}");
    // `Int64`'s induction rule compares its two ends, which no caller types: where `Int64` provides
    // no `SortDomain` it is refused (proposal 077.1 stage 3), so it writes their type here.
    let source = source.replacen(old, new, 1).replace("rule induction(?P, ?lo, ?hi)", "rule induction(?P, ?lo: Int64, ?hi: Int64)");
    let changed = parse::parse(&source).expect("the changed library file parses");
    let user = parse::parse(program).expect("the program parses");
    let mut files = library;
    files[*at] = &changed;
    files.push(&user);
    let mut kb = KnowledgeBase::new();
    match load::load_all(&mut kb, &files, &NullResolver) {
        Ok(_) => Ok(kb),
        Err(errors) => Err(rendered_load_errors(errors)),
    }
}

/// [`library_with`] over `bool.anthill`.
fn bool_library(old: &str, new: &str, program: &str) -> Result<KnowledgeBase, Vec<String>> {
    library_with("sort anthill.prelude.Bool\n", old, new, program)
}

/// [`library_with`] over `int64.anthill`.
fn int64_library(old: &str, new: &str, program: &str) -> Result<KnowledgeBase, Vec<String>> {
    library_with("sort anthill.prelude.Int64\n", old, new, program)
}

/// The answers of `pattern` as written, each with whether it is definite.
fn rows(kb: &mut KnowledgeBase, pattern: &str) -> Vec<(String, bool)> {
    shown_pattern_rows(kb, pattern)
}

fn definite(values: &[&str]) -> Vec<(String, bool)> {
    values.iter().map(|v| (v.to_string(), true)).collect()
}

/// The answers of `pattern` — definite, and in all — and how many typed columns the search
/// opened trusted on the way.
fn run(kb: &mut KnowledgeBase, pattern: &str) -> (usize, usize) {
    pattern_answer_counts(kb, pattern)
}

/// THE LIBRARY AS IT IS: `Bool` has a domain, of `true` then `false`, and `check` holds of both.
/// Passes with and without the step BY DESIGN: the block writes what the table made. FAILS under
/// [J], where `Bool` has no domain: a typed column gives no value, and its one answer waits.
#[test]
fn the_librarys_bool_answers_as_before() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    assert_eq!(rows(&mut kb, "s4p.b(?x)"), definite(&["true", "false"]), "a typed column");
    assert_eq!(rows(&mut kb, "s4p.fillB(?x)"), definite(&["true", "false"]), "`fill`, by name");
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.chkB(true)"), (1, 1));
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.chkB(false)"), (1, 1));
    assert_eq!(
        rows(&mut kb, "s4p.opts(?o)"),
        definite(&["none", "some(value: true)", "some(value: false)"]),
        "inside a value",
    );
    let bool_sort = kb.try_resolve_symbol("anthill.prelude.Bool").expect("`Bool` is declared");
    assert!(kb.has_sort_domain(bool_sort), "`Bool` has a domain");
    assert_eq!(
        kb.sort_domain_decline_reason(bool_sort),
        None,
        "and no reason is recorded for its having none",
    );
}

/// THE CONTROL: THE BLOCKS ARE THE DOMAIN THAT ANSWERS. A library whose two blocks leave `false` out
/// has a `Bool` of one value: a typed column and `fill` give `true` alone, `check` holds of
/// `true` and of nothing else, and a value that holds a `Bool` follows.
/// FAILS under [J], where the block is read by nothing (a typed column gives no value, and its
/// one answer waits), under [T] at `viaFalse`, and without the step, where every row answers as
/// the library unchanged does.
#[test]
fn a_block_that_leaves_false_out_answers_true_alone() {
    let mut kb = expect_loaded(bool_library(BOOL_BLOCK, BOOL_OF_TRUE_ALONE, PROGRAM));
    assert_eq!(rows(&mut kb, "s4p.b(?x)"), definite(&["true"]), "a typed column");
    assert_eq!(rows(&mut kb, "s4p.fillB(?x)"), definite(&["true"]), "`fill`, by name");
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.chkB(true)"), (1, 1));
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.chkB(false)"), (0, 0), "the written `check` leaves it out");
    assert_eq!(rows(&mut kb, "s4p.opts(?o)"), definite(&["none", "some(value: true)"]), "inside a value");

    // KNOWN, AND WHAT THE TYPER'S RULE DOES NOT SEE (`typing::domain_holds_every_value`; found by
    // `/code-review`, 2026-12-23). The typer takes a primitive type's written domain to hold
    // every value of the type: by the library's text, with no check of the block. Under THIS
    // library, whose block does not, the written `false` is taken at the typed column, in a rule and
    // in a query.
    assert_eq!(run(&mut kb, "s4p.viaFalse(?n)"), (1, 1), "not in the domain, and it passes");
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.b(false)"), (1, 1), "the same value in a query");
}

/// THE ORDER IS THE BLOCK'S: with `false` written first, a typed variable with no value gets
/// `false`, then `true`.
/// FAILS under [J] as the row above does, and without the step, where the order is the table's.
#[test]
fn the_values_come_in_the_blocks_order() {
    let mut kb = expect_loaded(bool_library(
        "    rule fill(true) :- true\n    rule fill(false) :- true\n",
        "    rule fill(false) :- true\n    rule fill(true) :- true\n",
        PROGRAM,
    ));
    assert_eq!(rows(&mut kb, "s4p.b(?x)"), definite(&["false", "true"]));
    assert_eq!(rows(&mut kb, "s4p.opts(?o)"), definite(&["none", "some(value: false)", "some(value: true)"]));
}

/// A `Bool` THAT WRITES NO DOMAIN HAS NONE: nothing in the loader knows its values. A goal that
/// names `SortDomain[T = Bool]` is refused at load, with the reason; a column typed `Bool` keeps
/// the test of a type with no domain, which holds of a `Bool`, and gives no value.
/// FAILS under [D], where no reason is recorded for a primitive type that writes none: the goal
/// is refused for want of a provider, and the refusal does not say why.
/// And without the step, where `Bool`'s domain was made from the table of its literals.
#[test]
fn a_bool_that_writes_no_domain_has_none() {
    let errs = bool_library(BOOL_BLOCK, "", PROGRAM).err().expect("`fillB` names a domain `Bool` has not");
    assert_refused_naming(
        &errs,
        &["SortDomain[T = Bool]", "`anthill.prelude.Bool` provides no `anthill.reflect.SortDomain`", "writes none here"],
        "a goal at the domain of a `Bool` that writes none",
    );

    let mut kb = expect_loaded(bool_library(BOOL_BLOCK, "", COLUMNS));
    assert_eq!(pattern_answer_counts(&mut kb, "s4c.b(?x)"), (0, 1), "no value: one answer, undecided");
    assert_eq!(pattern_answer_counts(&mut kb, "s4c.b(true)"), (1, 1), "a `Bool` passes the column's test");
    let bool_sort = kb.try_resolve_symbol("anthill.prelude.Bool").expect("`Bool` is declared");
    assert!(!kb.has_sort_domain(bool_sort));
    assert!(
        kb.sort_domain_decline_reason(bool_sort).is_some_and(|why| why.contains("writes none here")),
        "the reason is recorded: {:?}",
        kb.sort_domain_decline_reason(bool_sort),
    );
}

/// STEP 3, THE LIBRARY AS IT IS: EACH LITERAL IS A VALUE OF ONE OF THE FOUR TYPES, by how it is
/// written — `3` of `Int64`, `3n` of `BigInt`, `3.5` of `Float`, `"a"` of `String` — and a `Bool`
/// and a constructed value of none. At a typed column, at `fill` by name and at `check` by name
/// alike, of the seven values of `src` each type passes its own one; `fill` by name passes them all,
/// for it does nothing for a value (proposal 060 §1). One that a later goal binds meets the test that
/// the block's `fill` waits on. A list of `Int64` is tested element by element.
/// Passes with and without the step BY DESIGN: the kernel's test gave these answers. FAILS under
/// [J], where the four types have no domain: `fill` by name holds every value of `src`, and none
/// of the seven answers is definite. FAILS under [U], where a variable with no value fails the
/// test: `lateInt`, whose `fill` comes before its value, has no answer.
#[test]
fn each_literal_is_a_value_of_one_of_the_four_types() {
    let mut kb = crate::common::load_kb_with(PRIMS);
    for (ty, own) in [("Int", "3"), ("Big", "3n"), ("Float", "3.5"), ("Str", "\"a\"")] {
        for member in ["col", "byChk"] {
            assert_eq!(rows(&mut kb, &format!("s4q.{member}{ty}(?x)")), definite(&[own]), "`{member}{ty}`");
        }
        let all = definite(&["3", "3n", "3.5", "\"a\"", "true", "k", "kf(v: 3)"]);
        assert_eq!(rows(&mut kb, &format!("s4q.byFill{ty}(?x)")), all, "`byFill{ty}`");
    }
    assert_eq!(rows(&mut kb, "s4q.lateInt(?x)"), definite(&["3"]));
    assert_eq!(rows(&mut kb, "s4q.lateStr(?x)"), definite(&["\"a\""]));
    assert_eq!(rows(&mut kb, "s4q.listsOfInt(?l)"), definite(&["[1, 2]"]));
    // A variable with no value WAITS: one answer, not definite.
    for goal in ["anyInt(?x)", "fillInt(?x)", "chkInt(?x)", "fillStr(?x)"] {
        assert_eq!(pattern_answer_counts(&mut kb, &format!("s4q.{goal}")), (0, 1), "`{goal}`");
    }
    // Nothing in the loader makes a test of its own for one of them.
    for sort in ["Int64", "BigInt", "Float", "String"] {
        let sym = kb.try_resolve_symbol(&format!("anthill.prelude.{sort}")).expect("the type is declared");
        assert!(kb.has_sort_domain(sym), "`{sort}` has a domain");
        assert_eq!(kb.sort_domain_decline_reason(sym), None, "`{sort}`: no reason for having none");
        assert!(
            kb.try_resolve_symbol(&format!("anthill.prelude.{sort}.__fill")).is_none(),
            "the loader made no `fill` of its own for `{sort}`",
        );
    }
}

/// STEP 3, THE CONTROL: THE BLOCK IS THE DOMAIN THAT ANSWERS, EACH MEMBER BY ITS OWN LINE. A
/// library whose `Int64` block writes `check` over `?x <=> 7` has a `check` that holds of `7`
/// alone. Its `fill`, written over the type's test and not over `check` (question 6), gives no value and
/// waits. A library whose block writes `fill(7)` gives `7`, and its `check` takes `3` as before.
/// FAILS without the step, where `int64.anthill` writes no block for the edit to find, and under
/// [J], where the block is read by nothing: in the library as it is, `check` of `7` is one
/// answer that is not definite. FAILS under [F], where `fill` is written over `check`: with
/// `check` over `?x <=> 7`, `fill` refuses `3` too. FAILS under [U], where a variable with no
/// value fails the test: `fillI(?x)` has no answer.
#[test]
fn int64s_block_is_the_test_that_answers() {
    // THE CONTROL of the rows below: in the library as it is, `check` holds of both numbers.
    let mut plain = crate::common::load_kb_with(PROGRAM);
    assert_eq!(pattern_answer_counts(&mut plain, "s4p.chkI(7)"), (1, 1));
    assert_eq!(pattern_answer_counts(&mut plain, "s4p.chkI(3)"), (1, 1));

    let mut kb = expect_loaded(int64_library(
        "    rule check(?x, ?rest, ?rest) :- is_int64(?x)\n",
        "    rule check(?x, ?rest, ?rest) :- ?x <=> 7\n",
        PROGRAM,
    ));
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.chkI(7)"), (1, 1));
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.chkI(3)"), (0, 0), "the block's `check`, and no other test");
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.fillI(?x)"), (0, 1), "`fill` gives no value, and waits");
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.fillI(7)"), (1, 1));
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.fillI(3)"), (1, 1), "`fill` is its own line, not `check`'s");

    // A `fill` line that gives one value.
    let mut kb = expect_loaded(int64_library(
        INT64_FILL,
        "    rule fill(7) :- true\n",
        PROGRAM,
    ));
    assert_eq!(rows(&mut kb, "s4p.fillI(?x)"), definite(&["7"]));
    assert_eq!(rows(&mut kb, "s4p.ints(?x)"), definite(&["7"]), "a typed column");
    assert_eq!(pattern_answer_counts(&mut kb, "s4p.chkI(3)"), (1, 1), "`check` is its own line too");
}

/// STEP 3: AN `Int64` THAT WRITES NO DOMAIN HAS NONE: nothing in the loader knows which values
/// are its own. A goal that names `SortDomain[T = Int64]` is refused at load, with the reason; a
/// column typed `Int64` keeps the test of a type with no domain, which holds of an `Int64`, and
/// gives no value.
/// FAILS under [D], where no reason is recorded for a primitive type that writes none. And
/// without the step, where the loader gave the type its own test. FAILS under [F] for another
/// reason: the block's text is another there, and the edit that takes it out does not find it.
#[test]
fn an_int64_that_writes_no_domain_has_none() {
    let errs = int64_library(INT64_BLOCK, "", PROGRAM).err().expect("`fillI` names a domain `Int64` has not");
    assert_refused_naming(
        &errs,
        &["SortDomain[T = Int64]", "`anthill.prelude.Int64` provides no `anthill.reflect.SortDomain`", "writes none here"],
        "a goal at the domain of an `Int64` that writes none",
    );

    let mut kb = expect_loaded(int64_library(INT64_BLOCK, "", INT_COLUMNS));
    assert_eq!(pattern_answer_counts(&mut kb, "s4d.i(?x)"), (0, 1), "no value: one answer, undecided");
    assert_eq!(pattern_answer_counts(&mut kb, "s4d.i(3)"), (1, 1), "an `Int64` passes the column's test");
    let int64 = kb.try_resolve_symbol("anthill.prelude.Int64").expect("`Int64` is declared");
    assert!(!kb.has_sort_domain(int64));
    assert!(
        kb.sort_domain_decline_reason(int64).is_some_and(|why| why.contains("writes none here")),
        "the reason is recorded: {:?}",
        kb.sort_domain_decline_reason(int64),
    );
}

/// STEP 3: A VALUE THAT IS NO LITERAL IS REFUSED AT ONCE, whatever is under its head. The test
/// reads the head of a value and nothing under it, so a constructed value with a variable in it
/// is refused as a ground one is. MEASURED 2026-12-23: the kernel's test, which these replaced,
/// waited on `some(?y)` and on `[?y]`, whose type has a variable in it.
/// FAILS under [V], where the test waits on a value that is not ground, and under [J], where the
/// type has no domain: each row is one answer, not definite.
#[test]
fn a_value_that_is_no_literal_is_refused_at_once() {
    let mut kb = crate::common::load_kb_with(PRIMS);
    for member in ["oddInt", "oddBig", "oddFloat", "oddStr"] {
        assert_eq!(pattern_answer_counts(&mut kb, &format!("s4q.{member}(?x)")), (0, 0), "`{member}`");
    }
}

/// STEP 3: THE TEST WRITTEN BY ITS NAME. `is_int64(?x)` in a rule body is the search's builtin:
/// of the seven values of `src` it holds of `3` (`direct`), and written before its value comes it
/// waits and is asked again (`directLate`). Over a call it reads the call's value: `inc(5)` is
/// `6`, an `Int64` and no `String` (`overCall`, `overCallStr`), as a typed column reads it
/// (`atColumn`). In an operation body it is the host operation of the same name (`inBody`).
/// FAILS under [U], where a variable with no value fails the test (`directLate` has no answer),
/// under [E], where an operand that is a call is not evaluated (`overCall` has no answer), and
/// under [K], where the host operation is not registered (`inBody` holds every value of `src`,
/// none of the seven answers definite).
#[test]
fn the_test_written_by_its_name() {
    let mut kb = crate::common::load_kb_with(PRIMS);
    assert_eq!(rows(&mut kb, "s4q.direct(?x)"), definite(&["3"]));
    assert_eq!(rows(&mut kb, "s4q.directLate(?x)"), definite(&["3"]));
    assert_eq!(rows(&mut kb, "s4q.overCall(?n)"), definite(&["5"]));
    assert_eq!(rows(&mut kb, "s4q.overCallStr(?n)"), definite(&[]));
    assert_eq!(rows(&mut kb, "s4q.atColumn(?n)"), definite(&["5"]));
    assert_eq!(rows(&mut kb, "s4q.inBody(?x)"), definite(&["3"]));
}

/// A PRECONDITION WRITTEN OVER `fill` BY NAME IS PROVED OF A TYPED PARAMETER: a `fill` does nothing for
/// a value (proposal 060 §1), and a parameter stands for one. So it is proved whatever the block's
/// `fill` is written over: the second library writes `nonvar` in front of the test, which a proof
/// cannot decide of a parameter, and its call was refused before the rewrite.
#[test]
fn a_precondition_over_fill_by_name_is_proved_of_a_typed_parameter() {
    assert_eq!(load_errors_of(FILL_PROOF), Vec::<String>::new(), "the library as it is");
    // The library and the program in one load, the library's text unchanged: the shape of the
    // control below, with no edit.
    expect_loaded(int64_library(INT64_FILL, INT64_FILL, FILL_PROOF));

    expect_loaded(int64_library(INT64_FILL, INT64_FILL_OVER_CHECK, FILL_PROOF));
}

/// STEP 3: A PROOF MADE AT LOAD TAKES A PARAMETER OF THE TYPE TO PASS THE TYPE'S TEST. A
/// precondition over a typed rule (`requires anyInt(n)`) is proved at a call that passes a
/// parameter of the type (`needsInt(a)`), for each of the four types, for the domain's `check`
/// by name (`callsChk`), for the test by its name (`callsRaw`), for a call over a parameter that
/// the proof cannot run (`needsInt(f + 1)`), and beside a fact its branch gives (`callsIf`). The
/// parameter is no value, so the test has no literal to read: the proof answers by the type the
/// typer gave it (`resolve::literal_test_holds_by_the_operands_type`).
/// THE CONTROLS: it proves no more than the type, and of no other type. `pos(h)`, which also
/// needs `h > 0`, is not proved; nor is the test of a parameter typed `Term`, which may be any
/// value (`rawInt(u)`), nor of one typed `String` (`rawInt(v)`). And it answers for the test of
/// one argument alone: `is_int64(?x, false)`, a goal that is a fault where it runs
/// ([`a_goal_that_gives_the_test_another_count_of_arguments_is_said`]), is not proved of a
/// parameter typed `Int64` (`rawTwo(w)`; found by `/code-review`, where it was). Those four
/// calls are refused, and no other.
/// FAILS under [P], where the proof has no rule: twelve calls are refused, the eight that pass
/// a parameter of the type among them (`anyInt(a)`, `anyBig(b)`, `anyFloat(c)`, `anyStr(d)`,
/// `chkInt(e)`, `anyInt(add(f, 1))`, `pos(g)`, `rawInt(r)`). FAILS under [H], where the test is a
/// host operation the rule does not name: the same eight are refused, eleven in all, and
/// `rawTwo(w)` is not. FAILS under [Y], where the test holds of a
/// parameter of any type: `rawInt(u)`, `rawInt(v)` and `rawTwo(w)` are proved, and one call is
/// refused. FAILS
/// under [J], where `Int64` has no `check` for `chkInt(e)`: five calls are refused. FAILS under
/// [A], where the rule does not read the goal's count of arguments: `rawTwo(w)` is proved, and
/// three calls are refused.
#[test]
fn a_proof_takes_a_typed_parameter_to_pass_its_types_test() {
    let errs = load_errors_of(PROOFS);
    assert_eq!(errs.len(), 4, "four calls are refused: {errs:#?}");
    for (requires, precondition) in [
        ("s4r.needsPos.requires", "precondition `pos(h)`"),
        ("s4r.needsTerm.requires", "precondition `rawInt(u)`"),
        ("s4r.needsOther.requires", "precondition `rawInt(v)`"),
        ("s4r.needsTwo.requires", "precondition `rawTwo(w)`"),
    ] {
        let named: Vec<&String> = errs.iter().filter(|e| e.contains(precondition)).collect();
        assert_eq!(named.len(), 1, "one refusal names {precondition}: {errs:#?}");
        assert!(
            named[0].contains(requires) && named[0].contains("unsatisfied precondition"),
            "{precondition}: {}",
            named[0],
        );
    }
}

/// STEP 3: A CONTRACT PROOF DOES NOT READ THE TEST'S FAILURE OVER A PARAMETER AS A REFUTATION.
/// `proof … by derivation` holds a parameter as a constant that stands for every input. The
/// constant is no literal, so the test fails of it, and that says nothing of the inputs: the
/// verdict is undecided (`resolve::SearchStream::reconsider_verdict_over_skolem`), and `not
/// is_int64(x)` is not proved of a parameter `x: Int64` (`paramNot`), by the test's name, through
/// the domain's `check` (`chkNot`) and through a typed column (`colNot`) alike.
/// THE CONTROLS, which pass with and without the rule BY DESIGN: a literal is read (`lit`), and
/// its test's success refutes the negation (`litNot`); under a constructor the constant decides
/// nothing, so the failure stands, and a `Box` is no `Int64` for every input (`boxed`).
/// A STATED LIMIT: `param`, whose postcondition holds of every input, is not proved either. The
/// proof holds the parameter as a term with no type, so the rule of
/// [`a_proof_takes_a_typed_parameter_to_pass_its_types_test`], which reads the typer's type off
/// an occurrence, does not reach it. MEASURED 2026-12-24 on the tree before stage S4: the same
/// postcondition through the domain's `check` was not proved there.
/// FAILS under [S], where the failure stands, and under [H], where the host operation answers
/// `false` of the constant: `paramNot`, `chkNot` and `colNot` are PROVED, each a proof that an
/// `Int64` is no `Int64`, and `param` is "not derivable". FAILS under [Y], where the test holds
/// of every constant: `boxed` is not derivable and `param` is proved. FAILS under [J], where
/// `Int64` has no `check` for `chkNot` to run, and `colNot` is proved by the test of a type with
/// no domain.
/// NOT THIS STEP'S: the same `not` over a relation of facts, and over the domain of `Bool` or
/// of a sort with constructors, is still proved of a parameter (MEASURED 2026-12-24,
/// `docs/measurements/077-s4/contract-not.anthill`; the open ticket WI-20261024-S2HQX).
#[test]
fn a_contract_proof_does_not_decide_the_test_of_a_parameter() {
    let mut kb = crate::common::load_kb_with(CONTRACTS);
    let report = verify_proofs(&mut kb);
    // Each proof's verdict in a word, and the seven compared at once: a failure prints them all.
    let verdicts: Vec<(&str, String)> = ["lit", "litNot", "boxed", "param", "paramNot", "chkNot", "colNot"]
        .into_iter()
        .map(|op| {
            let name = format!("s4e.Box.{op}.ensures");
            let verdict = &report
                .iter()
                .find(|r| r.rule_qn == name)
                .unwrap_or_else(|| panic!("no proof of `{name}` in {report:#?}"))
                .verdict;
            let word = match verdict {
                ProofVerdict::Discharged => "proved".to_string(),
                ProofVerdict::Failed { reason } if reason.contains("could not be DECIDED") => "undecided".to_string(),
                ProofVerdict::Failed { reason } if reason.contains("is not derivable") => "not derivable".to_string(),
                other => format!("{other:?}"),
            };
            (op, word)
        })
        .collect();
    let expected = [
        ("lit", "proved"),
        ("litNot", "not derivable"),
        ("boxed", "proved"),
        ("param", "undecided"),
        ("paramNot", "undecided"),
        ("chkNot", "undecided"),
        // The typed call is typechecked (WI-20261221-KRBX3): `anyInt` holds of every result.
        ("colNot", "not derivable"),
    ];
    assert_eq!(verdicts, expected.map(|(op, word)| (op, word.to_string())));
}

/// STEP 3: THE TEST TAKES ONE ARGUMENT, AND A GOAL THAT GIVES IT ANOTHER COUNT IS SAID, NOT
/// ANSWERED. The typer leaves the goal of a builtin of the search to the builtin, so
/// `is_int64()` and `is_int64(1, 2)` load (MEASURED 2026-12-24: `nonvar(1, 2)` loads too, and
/// holds). Where such a goal runs the builtin names the fault, and the goal is left waiting,
/// neither held nor failed: one answer, not definite, as a labelled call that does not fill a
/// builtin's parameters has (`wi_wpvvy_labelled_builtin_call_test`).
/// THE CONTROL: the goal at one argument has one definite answer and no fault.
/// FAILS under [C], where the goal fails in place of the fault: `is_int64()` has no answer, and
/// `not` of it would hold. FAILS under [H] for another reason, which is what the builtin costs:
/// a goal on a plain operation is held to the operation's parameter list, and `is_int64()` is
/// REFUSED AT LOAD there ("expected 1 argument — the parameter list `anthill.reflect.is_int64`
/// declares, got 0 arguments").
#[test]
fn a_goal_that_gives_the_test_another_count_of_arguments_is_said() {
    let program = |goal: &str| format!("namespace s4w\n  import anthill.reflect.{{is_int64}}\n  rule r(1) :- {goal}\nend\n");
    let (answers, faults) = resolve_with_messages(&program("is_int64(3)"), "s4w.r(?n)");
    assert_eq!((answers.iter().filter(|a| a.is_definite()).count(), answers.len()), (1, 1));
    assert_eq!(faults, Vec::<String>::new());
    for goal in ["is_int64()", "is_int64(1, 2)"] {
        let (answers, faults) = resolve_with_messages(&program(goal), "s4w.r(?n)");
        assert_eq!(
            (answers.iter().filter(|a| a.is_definite()).count(), answers.len()),
            (0, 1),
            "`{goal}`: one answer, not definite",
        );
        assert!(
            faults.iter().any(|m| m.contains("`anthill.reflect.is_int64` takes one argument")),
            "`{goal}`: {faults:?}",
        );
    }
}

/// THE TYPER TAKES THE LIBRARY'S DOMAIN OF A PRIMITIVE TYPE TO HOLD EVERY VALUE OF THE TYPE
/// (`typing::domain_holds_every_value`): a typechecked `Bool` passed at a typed column is
/// trusted, and the column runs no test of it, as before the domain was a written one. Each row
/// holds with one column opened trusted.
/// FAILS under [T], where a written domain's values are tested again, and under [J], where
/// `Bool` has no domain: every row still holds, and no column is trusted.
#[test]
fn a_typechecked_bool_is_trusted_at_a_typed_column() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    assert_eq!(run(&mut kb, "s4p.viaLit(?n)"), (1, 1), "`b(true)`");
    assert_eq!(run(&mut kb, "s4p.viaVar(true)"), (1, 1), "`b(?y)`, `?y` a typed variable of the rule head");
    assert_eq!(run(&mut kb, "s4p.viaOpt(?n)"), (1, 1), "`opts(some(true))`");
    assert_eq!(run(&mut kb, "s4p.viaList(?n)"), (1, 1), "`bs([true, false])`");
}

/// STEP 3: THE SAME OF AN `Int64`, whose domain is a written one since this step: a typechecked
/// `Int64` passed at a typed column is trusted, and the column runs no test of it. Each row
/// holds with one column opened trusted.
/// FAILS under [T] and under [J], as the row above does: every row still holds, and no column
/// is trusted.
#[test]
fn a_typechecked_int64_is_trusted_at_a_typed_column() {
    let mut kb = crate::common::load_kb_with(PRIMS);
    assert_eq!(run(&mut kb, "s4q.viaIntLit(?n)"), (1, 1), "`anyInt(3)`");
    assert_eq!(run(&mut kb, "s4q.viaIntVar(3)"), (1, 1), "`anyInt(?y)`, `?y` a typed variable of the rule head");
    assert_eq!(run(&mut kb, "s4q.viaIntList(?n)"), (1, 1), "`intList([1, 2])`");
}

/// A `fill` goal at a primitive type gives its argument that type (WI-20261221-KRBX3), so a value of
/// another type after it is refused at load, and so is one that the goal of a rule gives, if the rule's
/// head writes the type. Where it writes none, `filled(?x)`, the variable has no type (proposal 060
/// §3): the rule loads and has no answer. The rules with a value of the type, `lateInt` and `lateStr`,
/// load and answer above.
///
/// The row with no type FAILS where a goal reads the types that the rule's body gives: it is refused.
#[test]
fn a_late_value_of_another_type_is_refused() {
    for (ty, value, says) in [("Int64", "\"a\"", "expected Int64, got String"), ("String", "3", "expected String, got Int64")] {
        let text = |head: &str, goal: &str, call: &str| format!(
            "namespace s4late\n  import anthill.prelude.{{Int64, String}}\n  import anthill.reflect.{{SortDomainFill}}\n  \
             rule filled(?x{head}) :- {goal}\n  rule late(?x) :- {call}, ?x <=> {value}\nend\n"
        );
        let fill = format!("SortDomainFill[{ty}].fill(?x)");
        for refused in [text("", &fill, &fill), text(&format!(": {ty}"), "true", "filled(?x)")] {
            let errors = crate::common::load_errors_of(&refused);
            assert!(errors.len() == 1 && errors[0].contains(says), "{ty}: {errors:#?}");
        }
        let mut kb = crate::common::load_kb_with(&text("", &fill, "filled(?x)"));
        assert_eq!(crate::common::pattern_answer_counts(&mut kb, "s4late.late(?x)"), (0, 0), "{ty}");
    }
}
