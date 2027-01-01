//! 077 S3b step 6a (proposal 077 §9; WI-20261127-V69PS) — THE TYPE TEST READS A FUNCTION VALUE'S
//! TYPE. Nothing in a function value's structure shows its type: an operation's reference is a
//! name, a closure an arena handle. Read structurally, the reference was a sort named after the
//! operation and the closure an unknown, so a column typed at a function type refused every
//! reference and waited on every closure. The test now reads a reference at its operation's
//! signature and a closure at the type the typer stamped on its lambda, effects included
//! (`typing::value_type`, "077 S3b step 6a"). Where that type names a variable or a type
//! parameter, or a closure is used at a type its stamp is not, the test waits, as before.
//!
//! SINCE PROPOSAL 077.1 STAGE 3 a function type provides no `SortDomain`: a value with no written
//! type is refused at load at one, and no `check` is written there. What still reads a function
//! value's type while the program runs is a goal that selects facts by a type, and the choice
//! between two rules of one relation.
//!
//! SINCE WI-20261221-KRBX3 S2 (proposal 060 §4) the load makes that choice, and refuses a goal that
//! does not say which rules it calls. `boom`, `gt`, `mkLE()`'s closure and both rows of `CONVERTED`
//! are such goals, and a goal reaches the rules the load chose alone: `mkS()`'s closure, declared
//! `(Int64) -> String`, is not asked at `(Int64) -> Int64`, `mkSame()`'s, declared at `Int64`, not at
//! `String`, and `idf`, a `(T) -> T`, not at `(Int64) -> String`. Each waited there before. Of the
//! goals the load refuses, each was decided when the program ran, and `UNCHOSEN` and
//! `a_closure_converted_where_it_is_used_is_refused` hold the refusals, with the controls that load.

use crate::common::{load_kb_with, shown_rows};
use anthill_core::kb::KnowledgeBase;

/// Operation references, written as names in a table whose column has no type, and the values
/// the evaluator makes: its references (`mkF`) and its closures, one written in a generic
/// operation (`constF`). A generic reference that carries a requirement (`same`) beside a closure
/// of a fixed type (`strEq`).
const PROGRAM: &str = r#"
namespace s3b6a
  import anthill.prelude.{Int64, String, Bool, Error, PartialEq}
  import anthill.prelude.PartialEq.{eq}
  import anthill.prelude.BigInt.{gt}

  operation inc(x: Int64) -> Int64 = x + 1
  operation shout(x: String) -> String = x
  operation boom(x: Int64) -> Int64 effects {Error} = x
  operation idf[T](x: T) -> T = x
  operation same[T](a: T, b: T) -> Bool requires PartialEq[T = T] = eq(a, b)
  operation mkF() -> (Int64) -> Int64 = inc
  operation mkSame() -> (a: Int64, b: Int64) -> Bool = same
  operation mkStrEq() -> (a: String, b: String) -> Bool = lambda (a: String, b: String) -> a = b
  operation mkL() -> (Int64) -> Int64 = lambda (x: Int64) -> x + 2
  operation mkLE() -> (Int64) -> Int64 @ {Error} = lambda (x: Int64) -> boom(x)
  operation constF[A](a: A) -> (Int64) -> A = lambda (u: Int64) -> a
  operation mkI() -> (Int64) -> Int64 = constF(5)
  operation mkS() -> (Int64) -> String = constF("s")
  operation applyTo(f: (Int64) -> Int64, x: Int64) -> Int64 = f(x)

  -- A type of a rule's column, and what the test says of a value there: the search takes the rule
  -- whose type the value has.
  rule at(?f: (Int64) -> Int64, ?k) :- ?k <=> "pure"
  rule at(?f: (Int64) -> Int64 @ {Error}, ?k) :- ?k <=> "raising"
  rule at(?f: (Int64) -> String, ?k) :- ?k <=> "toString"
  rule at(?f: Int64, ?k) :- ?k <=> "anInt"
  rule at(?f: (a: Int64, b: Int64) -> Bool, ?k) :- ?k <=> "eqInt"
  rule at(?f: (a: String, b: String) -> Bool, ?k) :- ?k <=> "eqString"

  rule named("inc", ?at) :- at(inc, ?at)
  rule named("shout", ?at) :- at(shout, ?at)
  rule named("idf", ?at) :- at(idf, ?at)
  rule namedPure(?t) :- named(?t, "pure")
  rule namedRaising(?t) :- named(?t, "raising")
  rule namedToString(?t) :- named(?t, "toString")
  rule namedInt(?t) :- named(?t, "anInt")

  rule made("F", ?at) :- ?f <=> mkF(), at(?f, ?at)
  rule made("L", ?at) :- ?f <=> mkL(), at(?f, ?at)
  rule made("I", ?at) :- ?f <=> mkI(), at(?f, ?at)
  rule made("S", ?at) :- ?f <=> mkS(), at(?f, ?at)
  rule madePure(?t) :- made(?t, "pure")
  rule madeRaising(?t) :- made(?t, "raising")
  rule applied("F", ?n) :- ?f <=> mkF(), at(?f, "pure"), ?n <=> applyTo(?f, 1)
  rule applied("L", ?n) :- ?f <=> mkL(), at(?f, "pure"), ?n <=> applyTo(?f, 1)
  rule applied("I", ?n) :- ?f <=> mkI(), at(?f, "pure"), ?n <=> applyTo(?f, 1)
  rule madeApplied(?n) :- applied(?, ?n)

  rule eqs("same", ?at) :- ?f <=> mkSame(), at(?f, ?at)
  rule eqs("strEq", ?at) :- ?f <=> mkStrEq(), at(?f, ?at)
  rule eqsInt(?t) :- eqs(?t, "eqInt")
  rule eqsString(?t) :- eqs(?t, "eqString")
end
"#;

/// The goals over `at` that do not say which of its rules they call, each a line of [`PROGRAM`]
/// before WI-20261221-KRBX3 S2, and what the refusal says of the argument. `boom` and `mkLE()`'s
/// closure may raise `Error`; some functions of that type raise nothing, and are of the pure type.
/// `gt` has no body the evaluator runs as a value, so nothing gives it a type.
const UNCHOSEN: [(&str, &str); 3] = [
    ("at(boom, ?at)", "the argument is a `Int64 -> Int64 @ {Error}`"),
    ("at(gt, ?at)", "nothing gives the argument one type"),
    ("?f <=> mkLE(), at(?f, ?at)", "the argument is a `Int64 -> Int64 @ {Error}`"),
];

/// A closure whose result is converted where it is used (proposal 073 §2): `getB` returns
/// `Car.mk`'s lambda, stamped `(xs: List) -> Carrier`, at `(xs: List) -> Base`, so each result it
/// gives is a `Base` instance. `Sp.mk(car(n: 1))` called in a rule body hands back the same lambda
/// unconverted.
const CONVERTED: &str = r#"
namespace s3b6a.conv
  import anthill.prelude.{Int64, String, List}
  sort Base
    sort B = ?
    operation tag(b: Self) -> Int64
  end
  sort Carrier
    entity carrier(n: Int64)
    provides Base[B = Int64]
    operation tag(b: Carrier) -> Int64 = b.n
  end
  sort Sp
    sort T = ?
    operation mk(s: Self) -> (xs: List[T = Int64]) -> Base[B = Int64]
  end
  sort Car
    entity car(n: Int64)
    provides Sp[T = Int64]
    operation mk(c: Car) -> (xs: List[T = Int64]) -> Carrier = lambda (xs) -> carrier(n: 42)
  end
  import s3b6a.conv.Car.{car}
  operation getB() -> (xs: List[T = Int64]) -> Base[B = Int64] = Sp.mk(car(n: 1))
  operation tagOf(f: (xs: List[T = Int64]) -> Base[B = Int64]) -> Int64 = Base.tag(f([1]))
  rule at(?f: (xs: List[T = Int64]) -> Base[B = Int64], ?k) :- ?k <=> "base"
  rule at(?f: (xs: List[T = Int64]) -> Carrier, ?k) :- ?k <=> "carrier"
  rule taggedG(?n) :- ?f <=> getB(), ?n <=> tagOf(?f)
end
"#;

/// `(answer, definite)` for each answer of the unary relation `s3b6a.<name>`.
fn answers(kb: &mut KnowledgeBase, name: &str) -> Vec<(String, bool)> {
    shown_rows(kb, &format!("s3b6a.{name}"))
}

/// `(answer, definite)` rows from `(answer, definite)` literals.
fn expect(rows: &[(&str, bool)]) -> Vec<(String, bool)> {
    rows.iter().map(|(a, d)| (a.to_string(), *d)).collect()
}

/// THE LOAD CHOOSES THE RULE BY THE TYPE OF THE FUNCTION VALUE, effects included, and nothing is
/// decided when the program runs (proposal 060 §4). `inc` passes a column of `(Int64) -> Int64`, and
/// at `(Int64) -> Int64 @ Error` too, for it raises nothing; `shout`, a `(String) -> String`, passes
/// neither; `idf`, generic, passes both. No function is an `Int64`.
#[test]
fn an_operations_reference_is_at_its_signature() {
    let mut kb = load_kb_with(PROGRAM);
    let both = expect(&[("\"inc\"", true), ("\"idf\"", true)]);
    assert_eq!(answers(&mut kb, "namedPure"), both);
    assert_eq!(answers(&mut kb, "namedRaising"), both);
    assert_eq!(answers(&mut kb, "namedToString"), expect(&[]));
    assert_eq!(answers(&mut kb, "namedInt"), expect(&[]));
}

/// A VALUE THAT AN OPERATION RETURNS IS AT THE OPERATION'S DECLARED RESULT: the evaluator's own
/// reference (`mkF()`), a closure (`mkL()`), and a closure of a generic operation, whose type on its
/// own names a type parameter (`mkI()`). Each is applied: `applyTo(?f, 1)` is 2, 3 and 5. `mkS()`'s,
/// an `(Int64) -> String`, is at neither. `mkStrEq()`'s `(a: String, b: String) -> Bool` is refused at
/// `(a: Int64, b: Int64) -> Bool`, where `mkSame()`'s passes.
#[test]
fn a_returned_function_is_at_the_declared_result() {
    let mut kb = load_kb_with(PROGRAM);
    let made = expect(&[("\"F\"", true), ("\"L\"", true), ("\"I\"", true)]);
    assert_eq!(answers(&mut kb, "madePure"), made);
    assert_eq!(answers(&mut kb, "madeRaising"), made);
    assert_eq!(answers(&mut kb, "madeApplied"), expect(&[("2", true), ("3", true), ("5", true)]));
    assert_eq!(answers(&mut kb, "eqsString"), expect(&[("\"strEq\"", true)]));
    assert_eq!(answers(&mut kb, "eqsInt"), expect(&[("\"same\"", true)]));
}

/// A GOAL THAT DOES NOT SAY WHICH RULES IT CALLS IS REFUSED ([`UNCHOSEN`]). The control: over a
/// relation of one rule there is nothing to choose, and `boom` and `mkLE()`'s closure pass a column
/// that may raise `Error`.
///
/// FAILS with `choose_rules_of_goals` switched off (each program loads); the control passes either way.
#[test]
fn a_function_at_two_columns_that_may_take_it_is_refused() {
    for (goal, says) in UNCHOSEN {
        let src = PROGRAM.replace("\nend\n", &format!("\n  rule unchosen(?at) :- {goal}\nend\n"));
        let errs = crate::common::load_errors_of(&src);
        assert_eq!(errs.len(), 1, "{goal}: {errs:?}");
        crate::common::assert_refused_naming(&errs, &["which rules of `at` it calls", says], goal);
    }
    let mut kb = load_kb_with(&PROGRAM.replace(
        "\nend\n",
        "\n  rule raises(?f: (Int64) -> Int64 @ {Error}, ?k) :- ?k <=> \"raising\"\n  \
         rule oneRule(\"boom\") :- raises(boom, \"raising\")\n  \
         rule oneRule(\"LE\") :- ?f <=> mkLE(), raises(?f, \"raising\")\nend\n",
    ));
    assert_eq!(answers(&mut kb, "oneRule"), expect(&[("\"boom\"", true), ("\"LE\"", true)]));
}

/// A CLOSURE CONVERTED WHERE IT IS USED IS REFUSED AT TWO COLUMNS THAT MAY TAKE IT. `getB()`'s
/// closure gives `Base` instances (`tagOf` applies it: 42), though its lambda is stamped `(xs: List)
/// -> Carrier`, and so does `Sp.mk(car(n: 1))`'s: the load knows each at `(xs: List) -> Base`, and a
/// function that gives `Carrier`s is one too. Until WI-20261221-KRBX3 S2 the first waited at both
/// columns, and the second was decided by its stamp. A function of neither type, `(Int64) -> Int64`,
/// is refused as the misfit it is.
///
/// FAILS with `choose_rules_of_goals` switched off (`M` and `G` load); `taggedG` and `N` pass
/// either way, by design.
#[test]
fn a_closure_converted_where_it_is_used_is_refused() {
    let mut kb = load_kb_with(CONVERTED);
    assert_eq!(answers(&mut kb, "conv.taggedG"), expect(&[("42", true)]));
    let with = |rule: &str| CONVERTED.replace("  rule taggedG(", &format!("  {rule}\n  rule taggedG("));
    for made in ["Sp.mk(car(n: 1))", "getB()"] {
        let errs = crate::common::load_errors_of(&with(&format!("rule made(?at) :- ?f <=> {made}, at(?f, ?at)")));
        assert_eq!(errs.len(), 1, "{made}: {errs:?}");
        let says = ["which rules of `at` it calls", "some of its values may be a `List[T = Int64] -> Carrier`"];
        crate::common::assert_refused_naming(&errs, &says, made);
    }
    let neither = with(
        "operation mkN() -> (Int64) -> Int64 = lambda (x: Int64) -> x\n  \
         rule made(\"N\", ?at) :- ?f <=> mkN(), at(?f, ?at)",
    );
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&neither),
        &["at._1 (rule-column)", "got Int64 -> Int64"],
        "a function of neither type",
    );
}

/// CONTROL, passing under every back-out by design: no function value is an `Int64`. `inc` and
/// `shout` are refused at `anInt`'s column, read at their signatures now and at sorts named
/// after them before. None passes; `idf` is refused too, where it waited until
/// 077 S4 (above).
#[test]
fn no_function_value_is_an_int() {
    let mut kb = load_kb_with(PROGRAM);
    let definite: Vec<_> = answers(&mut kb, "namedInt").into_iter().filter(|(_, d)| *d).collect();
    assert_eq!(definite, expect(&[]));
}
