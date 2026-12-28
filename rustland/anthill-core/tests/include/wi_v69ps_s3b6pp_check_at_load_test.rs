//! 077 S3b step 6b++ (proposal 077 §9; WI-20261127-V69PS) — A FUNCTION VALUE IN A RULE CLAUSE IS
//! CHECKED AT LOAD. Decided with the user (2026-12-15), "Check at load":
//!  * a rule clause meets an operation's reference with its position, as an operation body
//!    already does: `col2(fs)`, where `col2`'s column is `(Int64) -> Int64` and `fs` takes a
//!    `String`, is refused at load;
//!  * a function value of some type, at a function type with a part checked only at load
//!    (`(Marker[T = Int64]) -> Int64`), is refused at load;
//!  * when the program runs, a part checked only at load holds of any parameter in every test, so
//!    `Wrap[T = (Marker[T = Int64]) -> Int64].el(mi)` answers.
//!
//! Until this step a rule clause read an operation's name at a column, a field or an element as
//! an untyped value: `col2(fs)` loaded and answered nothing. A fact that holds an operation
//! (`fact named("mi", mi)`) gave its column no type at all. Since 6b++ made a marker checked only at
//! load, nothing tells `(Marker[T = Int64]) -> Int64` from `(Marker[T = String]) -> Int64` when the
//! program runs: the test of a function type reads the marker's name there, and not its
//! parameters. So a value of some type there is refused at load; a value whose type the load
//! knows is told apart at load.
//!
//! A nullary operation's name is its call in a rule body, as the run time reads it: `?x <=> seven`
//! answers 7. Where it stands at a function type its result does not fit, it is the function value
//! (kernel-language §5.4; decided with the user 2026-12-16, "Pass the function"): `col0(seven)`, at
//! `() -> Int64`, holds, where 6b+ refused it.
//!
//! BACK-OUTS, measured at these rows (2026-12-15; one build, a switch per part, removed after;
//! `docs/design/077-s3b-check-member.md`, "S3b.6b++ — check at load", has the runs). Each row names
//! the switches that fail it, and passes the others by design. [RB] a rule clause reads an
//! operation's reference as before, untyped; [RN] a function value at a position that is no
//! function type is not met with it; [RL] a lambda's misfit at a field or an element dropped again; [R0] a
//! nullary operation's name read as its function value everywhere; [RF] a fact's operation untyped
//! again; [RA] the run time reads a part checked only at load with its parameters, as a variable;
//! [RC] a function type's parts not read for a part checked only at load; [RD] a function type's
//! parts read as a value's are, a sort with no parameters among them. Measured 2026-12-16, for "Pass
//! the function": [PT] the typer reads a nullary name as its call at a function type too; [PW] the
//! clause keeps the name as written, its call, where the typer read the function value; [PE] the
//! resolver does not evaluate the function value where it stands; [PS] a function value written
//! back into a goal as data, its view (`value_as_occurrence`); [PL] the names a scope's copy or a
//! cycle goal's copy reads not passed out to the clause.

use crate::common::{pattern_answer_counts, shown_rows, try_load_kb_with};
use anthill_core::kb::KnowledgeBase;

/// The operations the rows name, a column at each function type, and `named`, whose second
/// column holds three operations of three types: no type is shared by its clauses. Each row loads
/// this base with its own part ([`program`]). Since 077 S3b ("Refuse go2 too") a clause proves a
/// value of `named` at its parameter: `Fwd`'s `go` declares `?f: (A) -> Int64` in its head (a
/// `check` at a type built of `A` is not lowered), `Fwd3`'s `go3` writes its `check` at `C`.
const BASE: &str = r#"
namespace s3b6c
  import anthill.prelude.{Int64, String, List, Error, EmptyStream}
  import anthill.prelude.List.{cons, nil}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Marker[T] end
  sort Base end
  sort Wrap[T]
    entity w
    rule el(?x: T) :- true
  end
  sort H
    entity h(f: (Int64) -> Int64)
  end
  sort H0
    entity h0(f: () -> Int64)
  end
  sort S
    entity s0
    operation inS(x: String) -> Int64 = 3
    operation inS0() -> Int64 = 5
  end
  sort Zeroable
    sort T = ?
    operation zero() -> Int64
  end
  operation fi(x: Int64) -> Int64 = x
  operation fs(x: String) -> Int64 = 2
  operation seven() -> Int64 = 7
  operation boom(x: Int64) -> Int64 effects {Error} = x
  operation mi(m: Marker[Int64]) -> Int64 = 1
  operation ms(m: Marker[String]) -> Int64 = 2
  operation fb(b: Base) -> Int64 = 3
  operation useF(f: (Int64) -> Int64) -> Int64 = f(2)
  operation getThunk() -> () -> Int64 = seven
  operation runThunk(f: () -> Int64) -> Int64 = f()
  operation runH(h: H0) -> Int64 =
    match h
      case h0(f) -> f()
  operation runFirst(l: List[() -> Int64]) -> Int64 =
    match l
      case cons(g, _) -> g()
      case nil() -> 0
  rule col2(?f: (Int64) -> Int64) :- true
  rule col2e(?f: (Int64) -> Int64 @ {Error}) :- true
  rule col0(?f: () -> Int64) :- true
  rule colS0(?f: () -> String) :- true
  rule keep0(?f: () -> Int64, ?f) :- true
  rule colL0(?l: List[() -> Int64]) :- true
  rule keepL(?l: List[() -> Int64], ?l) :- true
  rule col3(?x: Int64) :- true
  rule colL(?l: List[(Int64) -> Int64]) :- true
  rule colM(?f: (Marker[Int64]) -> Int64) :- true
  fact named("mi", mi)
  fact named("ms", ms)
  fact named("fb", fb)
  sort Fwd[A]
    rule go(?f: (A) -> Int64, ?t) :- named(?t, ?f), Wrap[(A) -> Int64].el(?f)
  end
  sort Fwd2[B]
    rule go2(?t) :- Fwd[List[B]].go(?, ?t)
  end
  sort Fwd3[C]
    rule go3(?t) :- named(?t, ?f), SortDomain[C].check(?f), Wrap[C].el(?f)
  end
  operation cnt[X]() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[X] = Fwd[X].go.takeN(5).length()
  operation cntC[X]() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[X] = Fwd3[X].go3.takeN(5).length()
PART
end
"#;

/// [`BASE`] with `part` inside its namespace.
fn program(part: &str) -> String {
    BASE.replace("PART\n", &format!("{part}\n"))
}

/// A row's cases each checked, and the row failed naming every one that does not hold: so a
/// back-out shows each case it moves, not only the first.
fn all_hold(failures: impl IntoIterator<Item = Option<String>>) {
    let failed: Vec<String> = failures.into_iter().flatten().collect();
    assert!(failed.is_empty(), "{} case(s) do not hold:\n{}", failed.len(), failed.join("\n"));
}

/// `None` where [`BASE`] with `part` is refused at load naming each of `words`; else what it did.
fn refused(part: &str, words: &[&str]) -> Option<String> {
    let errs = match try_load_kb_with(&program(part)) {
        Ok(_) => return Some(format!("{part}\n  loads")),
        Err(errs) => errs,
    };
    let joined = errs.join(" | ");
    let missing = words.iter().find(|w| !joined.contains(*w))?;
    Some(format!("{part}\n  is refused, not naming `{missing}`: {joined}"))
}

/// `None` where [`BASE`] with `part` loads and `check` holds of it; else what it did.
fn loads_and(part: &str, check: impl FnOnce(&mut KnowledgeBase) -> Result<(), String>) -> Option<String> {
    match try_load_kb_with(&program(part)) {
        Err(errs) => Some(format!("{part}\n  is refused: {}", errs.join(" | "))),
        Ok(mut kb) => check(&mut kb).err().map(|e| format!("{part}\n  {e}")),
    }
}

/// The goal `s3b6c.<goal>` answers once, definite.
fn once(kb: &mut KnowledgeBase, goal: &str) -> Result<(), String> {
    match pattern_answer_counts(kb, &format!("s3b6c.{goal}")) {
        (1, 1) => Ok(()),
        (definite, all) => Err(format!("{goal} answers {all} time(s), {definite} definite")),
    }
}

/// The answers of the unary relation `s3b6c.<name>`, as printed, are `want`, each definite.
fn answers(kb: &mut KnowledgeBase, name: &str, want: &[&str]) -> Result<(), String> {
    let rows = shown_rows(kb, &format!("s3b6c.{name}"));
    let got: Vec<&str> = rows.iter().map(|(a, _)| a.as_str()).collect();
    (got == want && rows.iter().all(|(_, definite)| *definite))
        .then_some(())
        .ok_or(format!("{name} answers {rows:?}, not {want:?}"))
}

/// A REFERENCE OF ANOTHER FUNCTION TYPE IS REFUSED AT LOAD, at each position a rule clause gives
/// a value a type: a column, a dotted name there, a construction's field, a list's element (a
/// list the column types, and one a later goal types), an equality's side, `SortDomain[T =
/// …].check` and `.fill`, a generic column its bracket puts at a function type, a column at a
/// function type with a marker part, and an effect the position does not allow. Until 6b++
/// each loaded and answered nothing. So is a lambda at a list's element (`colL([lambda (x:
/// String) -> 2])`): found by this step's measurements, where its misfit was dropped.
///
/// FAILS under [RB]: each but the lambda's loads (11 of 12). FAILS under [RL]: the lambda's loads.
#[test]
fn a_reference_of_another_function_type_is_refused_where_it_meets_its_position() {
    const FS: &str = "expected Int64 -> Int64, got String -> Int64";
    all_hold([
        refused("  rule p() :- col2(fs)", &["col2._1 (rule-column)", FS]),
        refused("  rule p() :- col2(S.inS)", &["col2._1 (rule-column)", FS]),
        refused(
            "  rule p() :- col2(boom)",
            &["col2._1 (rule-column): expected Int64 -> Int64 @ {}, got Int64 -> Int64 @ {Error}"],
        ),
        refused("  rule p(?x) :- ?x <=> h(f: fs)", &["p.body (rule)", FS]),
        refused("  rule p() :- colL([fs])", &["p.body (rule)", FS]),
        refused("  rule p() :- ?l <=> [fs], colL(?l)", &["p.body (rule)", FS]),
        refused("  rule p() :- ?g <=> fs, col2(?g)", &["p.body (rule)", "expected String -> Int64, got Int64 -> Int64"]),
        refused("  rule p() :- SortDomain[(Int64) -> Int64].check(fs)", &["check._1 (rule-column)", FS]),
        refused("  rule p() :- SortDomainFill[(Int64) -> Int64].fill(fs)", &["fill._1 (rule-column)", FS]),
        refused("  rule p() :- Wrap[(Int64) -> Int64].el(fs)", &["el._1 (rule-column)", FS]),
        refused(
            "  rule p() :- colM(ms)",
            &["colM._1 (rule-column): expected Marker[T = Int64] -> Int64, got Marker[T = String] -> Int64"],
        ),
        refused("  rule p() :- colL([lambda (x: String) -> 2])", &["p.body (rule)", FS]),
    ]);
}

/// THE CONTROL: A REFERENCE OF ITS FUNCTION TYPE HOLDS, at the same positions: `fi` at `(Int64) ->
/// Int64`, `boom` and `fi` at `(Int64) -> Int64 @ {Error}` (a function with fewer effects than
/// the position allows), `mi` at `(Marker[Int64]) -> Int64`, and a lambda; and `useF(fi)` applies
/// the value it is given (`fi(2)`). Passes under every switch by design.
#[test]
fn a_reference_of_its_function_type_holds() {
    let each_once = [
        "rule p() :- col2(fi)",
        "rule p() :- col2e(boom)",
        "rule p() :- col2e(fi)",
        "rule p() :- ?x <=> h(f: fi)",
        "rule p() :- colL([fi])",
        "rule p() :- ?l <=> [fi], colL(?l)",
        "rule p() :- ?g <=> fi, col2(?g)",
        "rule p() :- SortDomain[(Int64) -> Int64].check(fi)",
        "rule p() :- Wrap[(Int64) -> Int64].el(fi)",
        "rule p() :- colM(mi)",
        "rule p() :- colL([lambda (x: Int64) -> x])",
    ];
    all_hold(
        each_once
            .iter()
            .map(|rule| loads_and(&format!("  {rule}"), |kb| once(kb, "p()")))
            .chain([loads_and("  rule p(?y) :- ?y <=> useF(fi)", |kb| answers(kb, "p", &["2"]))]),
    );
}

/// A FUNCTION VALUE AT A POSITION THAT IS NO FUNCTION TYPE IS REFUSED AT LOAD, as any value of its
/// type is: `fi`, and a lambda, at `Int64`. Until 6b++ each loaded and answered nothing (the
/// lambda's found by the step's review, 2026-12-15).
///
/// FAILS under [RN]: each loads. FAILS under [RB]: the two references load.
#[test]
fn a_function_value_at_a_position_that_is_no_function_type_is_refused() {
    const FI: &str = "expected Int64, got Int64 -> Int64";
    all_hold([
        refused("  rule p() :- col3(fi)", &["col3._1 (rule-column)", FI]),
        refused("  rule p() :- SortDomain[Int64].check(fi)", &["check._1 (rule-column)", FI]),
        refused("  rule p() :- col3(lambda (x: Int64) -> x)", &["col3._1 (rule-column)", FI]),
    ]);
}

/// A NULLARY OPERATION'S NAME IS ITS FUNCTION VALUE WHERE IT STANDS AT A FUNCTION TYPE ITS RESULT
/// DOES NOT FIT (kernel-language §5.4; decided with the user 2026-12-16, "Pass the function"), at
/// each position a rule clause gives a value a type. At `() -> Int64`: a column, `col0(seven)`; a
/// column that keeps the value, which `runThunk` then applies (7); a construction's field, which
/// `runH` applies; a list's element, a list kept and applied by `runFirst`; `SortDomain[…].check`;
/// a dotted name, `S.inS0` (5). The value is the one an operation body makes of the name:
/// `getThunk() = seven` returns a value `keep0` unifies with. Until this step each was refused at
/// load, "seven.return (op-return): expected Int64, got () -> Int64".
///
/// FAILS under [PT]: eight cases are refused, as at 6b+, and `check(seven)` answers nothing. FAILS
/// under [PW] and [R0]: the field is refused ("expected () -> Int64, got Int64"), the eight others
/// answer nothing. FAILS under [PE]: `?f <=> getThunk()` answers nothing, `?f` holding the reference
/// as written and not the value. FAILS under [PS]: all but the field and `check` answer nothing.
#[test]
fn a_nullary_operations_name_is_its_function_value_at_a_function_type() {
    all_hold([
        loads_and("  rule p() :- col0(seven)", |kb| once(kb, "p()")),
        loads_and("  rule p(?r) :- keep0(seven, ?f), ?r <=> runThunk(?f)", |kb| answers(kb, "p", &["7"])),
        loads_and("  rule p(?r) :- ?h <=> h0(f: seven), ?r <=> runH(?h)", |kb| answers(kb, "p", &["7"])),
        loads_and("  rule p() :- colL0([seven])", |kb| once(kb, "p()")),
        loads_and("  rule p(?r) :- keepL([seven], ?l), ?r <=> runFirst(?l)", |kb| answers(kb, "p", &["7"])),
        loads_and("  rule p() :- SortDomain[() -> Int64].check(seven)", |kb| once(kb, "p()")),
        loads_and("  rule p() :- col0(S.inS0)", |kb| once(kb, "p()")),
        loads_and("  rule p(?r) :- keep0(S.inS0, ?f), ?r <=> runThunk(?f)", |kb| answers(kb, "p", &["5"])),
        loads_and("  rule p() :- keep0(seven, ?f), ?f <=> getThunk()", |kb| once(kb, "p()")),
    ]);
}

/// SO IN A SCOPE, A DISJUNCTION AND A GOAL OF THE CLAUSE'S OWN CYCLE, each read on a copy of the
/// clause's typing: `not(not(col0(seven)))` holds, a disjunction of two `keep0(seven, ?f)` gives
/// `runThunk` the value (7), and `cyc2(seven, 0, ?r)`, a goal of `cyc2`'s own clause, passes it to
/// the clause that applies it (7). Each was refused at load before this step. Measured by hand
/// first, and added after the review (2026-12-16), which found no row drove these paths.
///
/// FAILS under [PT]: the cycle's clause is refused, and the two others answer nothing: a scope is
/// refused nothing (S3.5c). FAILS under [PL] (the names a scope's copy or a cycle goal's copy reads
/// not passed out to the clause): `not(not(…))` and the disjunction answer nothing. The cycle goal
/// passes under [PL]: the walk itself reads `cyc2`'s written column and lifts the name; no clause
/// found lifts a name only in the cycle goal's copy. At a column the clause infers, `cyc3(?f, …)
/// :- …, ?r <=> runThunk(?f)`, a citer does not read a function type, and `cyc3(seven, 0, ?r)`
/// passes `seven`'s value, 7, with a residual, at 6b+ too.
#[test]
fn a_nullary_operations_name_is_its_function_value_in_a_scope_and_a_cycle() {
    let cyc2 = "  rule cyc2(?f: () -> Int64, ?n: Int64, ?r) :- ?n <=> 0, ?r <=> runThunk(?f)\n  \
                rule cyc2(?f: () -> Int64, ?n: Int64, ?r) :- ?n <=> 1, cyc2(seven, 0, ?r)\n";
    all_hold([
        loads_and("  rule p() :- not(not(col0(seven)))", |kb| once(kb, "p()")),
        loads_and("  rule p(?r) :- (keep0(seven, ?f) | keep0(seven, ?f)), ?r <=> runThunk(?f)", |kb| {
            answers(kb, "p", &["7"])
        }),
        loads_and(&format!("{cyc2}  rule p(?r) :- cyc2(seven, 1, ?r)"), |kb| answers(kb, "p", &["7"])),
    ]);
}

/// A QUERY READS THE NAME SO TOO, and a LATER LOAD, which types the clause again, keeps the function
/// value the first typing made: `col0(seven)` and `keep0(seven, ?f)` asked as queries answer once,
/// and `p` answers 7 after a later load. The query was refused before this step, as the clause was.
///
/// FAILS under [PT]: the two queries and the clause are refused. FAILS under [PW], [PS] and [R0]:
/// each answers nothing. Passes under [PE].
#[test]
fn a_nullary_operations_name_is_its_function_value_in_a_query_and_after_a_later_load() {
    let query = |pattern: &str| -> Option<String> {
        let mut kb = match try_load_kb_with(&program("")) {
            Ok(kb) => kb,
            Err(errs) => return Some(format!("the base is refused: {}", errs.join(" | "))),
        };
        crate::common::supply_invocation_imports(&mut kb, &["s3b6c.*"]);
        let refusals = crate::common::query_pattern_refusals(&mut kb, pattern);
        if !refusals.is_empty() {
            return Some(format!("{pattern}\n  is refused: {}", refusals.join(" | ")));
        }
        match pattern_answer_counts(&mut kb, pattern) {
            (1, 1) => None,
            (definite, all) => Some(format!("{pattern}\n  answers {all} time(s), {definite} definite")),
        }
    };
    let later = "namespace s3b6c_later\n  import anthill.prelude.Int64\n  operation other() -> Int64 = 1\nend\n";
    all_hold([
        query("col0(seven)"),
        query("keep0(seven, ?f)"),
        loads_and("  rule p(?r) :- keep0(seven, ?f), ?r <=> runThunk(?f)", |kb| {
            crate::common::load_in_a_later_call(kb, later, Default::default())
                .map_err(|errs| format!("the later load is refused: {errs:?}"))?;
            answers(kb, "p", &["7"])
        }),
    ]);
}

/// A NULLARY OPERATION'S FUNCTION VALUE OF ANOTHER FUNCTION TYPE IS REFUSED AT LOAD, naming its
/// position, as any function value of another type is: `seven` at `() -> String`, and at `(Int64)
/// -> Int64`. At 6b+ the first was refused in its call's words ("seven.return (op-return): expected
/// Int64, got () -> String"), and the second loaded and answered nothing.
///
/// FAILS under [PT]: as at 6b+, both cases.
#[test]
fn a_nullary_operations_function_value_of_another_function_type_is_refused() {
    all_hold([
        refused("  rule p() :- colS0(seven)", &["colS0._1 (rule-column): expected () -> String, got () -> Int64"]),
        refused(
            "  rule p() :- SortDomain[(Int64) -> Int64].check(seven)",
            &["check._1 (rule-column): expected Int64 -> Int64, got () -> Int64"],
        ),
    ]);
}

/// THE CONTROL: ANYWHERE ELSE THE NAME IS ITS CALL. `?x <=> seven` answers 7, `col3(seven)` at
/// `Int64` holds, and `runThunk`'s parameter, typed as an operation body types it, applies `seven`
/// (7): each held before this step too. Refused: an operation with no body to run
/// (`Zeroable.zero`), whose name stays its call, as in an operation body; and a list whose element
/// type a later goal fixes. The name is read at the type the clause has given its position where it
/// stands, which for the list `?l <=> [seven]` is no function type yet.
///
/// FAILS under [R0]: `?x <=> seven` answers the function value, `col3(seven)` is refused,
/// `col0(Zeroable.zero)` loads, and the list is refused in other words. FAILS under [PS]:
/// `runThunk(seven)` answers with a residual, the function value its argument evaluates to reaching
/// `runThunk` as data. Passes under [PT], [PW] and [PE] by design.
#[test]
fn a_nullary_operations_name_is_its_call_anywhere_else() {
    all_hold([
        loads_and("  rule p(?x) :- ?x <=> seven", |kb| answers(kb, "p", &["7"])),
        loads_and("  rule p() :- col3(seven)", |kb| once(kb, "p()")),
        loads_and("  rule p(?r) :- ?r <=> runThunk(seven)", |kb| answers(kb, "p", &["7"])),
        refused("  rule p() :- col0(Zeroable.zero)", &["zero.return (op-return): expected Int64, got () -> Int64"]),
        refused(
            "  rule p() :- ?l <=> [seven], colL0(?l)",
            &["colL0._1 (rule-column): expected List[T = () -> Int64], got List[T = Int64]"],
        ),
    ]);
}

/// A FACT THAT HOLDS AN OPERATION HOLDS ITS FUNCTION VALUE, at the operation's type: `one`'s second
/// column is `(Int64) -> Int64`, so a clause that reads it as an `Int64` is refused, and one that
/// reads it at its type holds. Until 6b++ the column had no type, and `?f <=> 5` loaded and
/// answered nothing.
///
/// FAILS under [RF]: the two refused clauses load. The third holds under every switch.
#[test]
fn a_fact_that_holds_an_operation_holds_its_function_value() {
    let one = "  fact one(\"a\", fi)\n";
    all_hold([
        refused(
            &format!("{one}  rule p(?t, ?f) :- one(?t, ?f), ?f <=> 5"),
            &["one._2 (rule-column): expected Int64 -> Int64, got Int64"],
        ),
        refused(&format!("{one}  rule p(?t) :- one(?t, ?f), col3(?f)"), &["expected Int64", "Int64 -> Int64"]),
        loads_and(&format!("{one}  rule q(?t) :- one(?t, ?f), col2(?f)"), |kb| answers(kb, "q", &["\"a\""])),
    ]);
}

/// AT A FUNCTION TYPE WITH A PART CHECKED ONLY AT LOAD, A REFERENCE HOLDS WHEN THE PROGRAM RUNS:
/// the load told `mi` from `ms` there, and the test there reads the marker's name and not its
/// parameters. Answered at 6b+ too, where the marker's whole-type test read `Marker[T = Int64]`.
///
/// FAILS under [RA]: `el`, which reads the type through `Wrap`'s parameter, answers nothing.
/// `check` and `colM` answer under [RA] too.
#[test]
fn a_reference_at_a_function_type_with_a_marker_part_holds_when_the_program_runs() {
    all_hold([
        loads_and("  rule p() :- Wrap[(Marker[Int64]) -> Int64].el(mi)", |kb| once(kb, "p()")),
        loads_and("  rule p() :- SortDomain[(Marker[Int64]) -> Int64].check(mi)", |kb| once(kb, "p()")),
        loads_and("  rule p() :- colM(mi)", |kb| once(kb, "p()")),
    ]);
}

/// A VALUE OF SOME TYPE AT A FUNCTION TYPE WITH A PART CHECKED ONLY AT LOAD IS REFUSED AT LOAD:
/// `named`'s second column holds `mi`, `ms` and `fb`, and nothing when the program runs tells
/// `(Marker[T = Int64]) -> Int64` from `(Marker[T = String]) -> Int64`. At each position a value
/// meets the type, at a citation that fixes a sort's parameter so (routed through another sort's
/// rule too), and at a call that fixes an operation's parameter so. At 6b+ the clauses answered
/// "mi", the marker's whole-type test telling the two apart.
///
/// FAILS under [RC] and [RF]: each loads, under [RF] because `named`'s column has no type. FAILS
/// under [RD]: each is refused, in the words of a value's type ("no test reads a value there").
#[test]
fn a_value_of_some_type_at_a_function_type_with_a_marker_part_is_refused() {
    const WORDS: &str = "is checked only at load: when the program runs, the test of a function type reads its \
                         name there, and not its parameters";
    const OP: &str = "operation o() -> Int64 effects {Error, Error[EmptyStream]} = ";
    let some = |part: &str, position: &str| {
        refused(part, &[position, "expected Marker[T = Int64] -> Int64, got a value of some type", WORDS])
    };
    let cited = |part: &str, sort: &str, param: &str, rule: &str| {
        refused(
            part,
            &[
                &format!("expected a type for `{sort}`'s `{param}` that a test can check when the program runs"),
                &format!("where `{rule}` reads a value of some type at `{param}` alone"),
                "whose part `Marker[T = Int64]`",
                WORDS,
            ],
        )
    };
    let called = |part: &str, op: &str| {
        refused(
            part,
            &[
                &format!("expected a type for `{op}`'s `X` that a test can check when the program runs"),
                "whose part `Marker[T = Int64]`",
                WORDS,
            ],
        )
    };
    all_hold([
        some(
            "  rule p(?t) :- named(?t, ?f), SortDomain[(Marker[Int64]) -> Int64].check(?f)",
            "check._1 (rule-column)",
        ),
        some("  rule p(?t, ?f: (Marker[Int64]) -> Int64) :- named(?t, ?f)", "p.f (rule-bound)"),
        some("  rule p(?t) :- named(?t, ?f), Wrap[(Marker[Int64]) -> Int64].el(?f)", "el._1 (rule-column)"),
        some("  rule p(?t) :- named(?t, ?f), colM(?f)", "colM._1 (rule-column)"),
        cited("  rule p(?t) :- Fwd[Marker[Int64]].go(?, ?t)", "Fwd", "A", "go"),
        cited("  rule p(?t) :- Fwd2[Marker[Int64]].go2(?t)", "Fwd2", "B", "go2"),
        cited("  rule p(?t) :- Fwd3[(Marker[Int64]) -> Int64].go3(?t)", "Fwd3", "C", "go3"),
        called(&format!("  {OP}cnt[Marker[Int64]]()\n  rule p(?n) :- ?n <=> o()"), "cnt"),
        called(&format!("  {OP}cntC[(Marker[Int64]) -> Int64]()\n  rule p(?n) :- ?n <=> o()"), "cntC"),
        cited(&format!("  {OP}Fwd[Marker[Int64]].go.takeN(5).length()\n  rule p(?n) :- ?n <=> o()"), "Fwd", "A", "go"),
    ]);
}

/// THE CONTROL: A SORT WITH NO PARAMETERS IS TOLD APART BY ITS NAME IN A FUNCTION TYPE, which the
/// test there reads: at `(Base) -> Int64` the same positions, citations and calls answer "fb"
/// alone (`cnt` and `cntC` count it). At a value's type, `Base` is checked only at load, and
/// `Fwd3[Base].go3` is refused (`wi_v69ps_s3b6pp_typer_only_test` has that rule's rows).
///
/// FAILS under [RD]: each of the six that answer is refused, as `Fwd3[Base].go3` is. FAILS under
/// [RF]: `Fwd3[Base].go3` loads, `named`'s column having no type; the six answer.
#[test]
fn a_sort_with_no_parameters_is_told_apart_by_its_name_in_a_function_type() {
    const OP: &str = "operation o() -> Int64 effects {Error, Error[EmptyStream]} = ";
    let fb = |rule: &str| loads_and(&format!("  {rule}"), |kb| answers(kb, "p", &["\"fb\""]));
    all_hold([
        fb("rule p(?t) :- named(?t, ?f), Wrap[(Base) -> Int64].el(?f)"),
        fb("rule p(?t) :- named(?t, ?f), SortDomain[(Base) -> Int64].check(?f)"),
        fb("rule p(?t) :- Fwd[Base].go(?, ?t)"),
        fb("rule p(?t) :- Fwd3[(Base) -> Int64].go3(?t)"),
        loads_and(&format!("  {OP}cnt[Base]()\n  rule p(?n) :- ?n <=> o()"), |kb| answers(kb, "p", &["1"])),
        loads_and(&format!("  {OP}cntC[(Base) -> Int64]()\n  rule p(?n) :- ?n <=> o()"), |kb| answers(kb, "p", &["1"])),
        refused(
            "  rule p(?t) :- Fwd3[Base].go3(?t)",
            &["expected a type for `Fwd3`'s `C` that a test can check when the program runs", "`Base` is checked only at load"],
        ),
    ]);
}
