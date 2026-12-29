//! 077 S3b step 6a (proposal 077 §9; WI-20261127-V69PS) — THE TYPE TEST READS A FUNCTION VALUE'S
//! TYPE. Nothing in a function value's structure shows its type: an operation's reference is a
//! name, a closure an arena handle. Read structurally, the reference was a sort named after the
//! operation and the closure an unknown, so a column typed at a function type refused every
//! reference and waited on every closure. The test now reads a reference at its operation's
//! signature and a closure at the type the typer stamped on its lambda, effects included
//! (`typing::value_type`, "077 S3b step 6a"). Where that type names a variable or a type
//! parameter, or a closure is used at a type its stamp is not, the test waits, as before.
//!
//! The back-outs, temporary switches (`ANTHILL_S3B6A_BACKOUT`), are measured in
//! `docs/design/077-s3b-check-member.md` ("S3b.6a — back-outs"): [R] no reference read, as before;
//! [C] no closure read, as before; [F] a type read whatever it names (a closure's stamp as it is,
//! a generic operation's ∀ at fresh variables); [V] a closure converted where it is used read at
//! its stamp; [B] the name of an operation with no body read as a reference.
//!
//! Since 077 S3b step 6b a column at a function type is checked through `Function`'s dictionary,
//! and four rows here fail under that step's [V] and [K] (the dictionary not read at run time, or
//! read with a sort's layout): `an_operations_reference_is_at_its_signature`,
//! `a_closure_is_at_its_lambdas_type`, `a_type_that_names_a_variable_waits` and
//! `a_closure_converted_where_it_is_used_waits` (`wi_v69ps_s3b6b_whole_type_test_test`).
//!
//! Since 077 S3b step 6b++ the test reads the type off the provider it is given
//! (`resolve::provider_type`), and three rows here fail under that step's [P] (the provider's
//! sort read alone): `an_operations_reference_is_at_its_signature`,
//! `a_closure_is_at_its_lambdas_type` and `a_closure_converted_where_it_is_used_waits`
//! (`wi_v69ps_s3b6pp_provider_chains_test`).
//!
//! SINCE PROPOSAL 077.1 STAGE 3 a function type provides no `SortDomain`: a value with no written
//! type is refused at load at one, and no `check` is written there. What still reads a function
//! value's type while the program runs is a goal that selects facts by a type, and the choice
//! between two rules of one relation. The back-outs above were measured over the rows as they stood.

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
  rule named("boom", ?at) :- at(boom, ?at)
  rule named("idf", ?at) :- at(idf, ?at)
  rule named("gt", ?at) :- at(gt, ?at)
  rule namedPure(?t) :- named(?t, "pure")
  rule namedRaising(?t) :- named(?t, "raising")
  rule namedToString(?t) :- named(?t, "toString")
  rule namedInt(?t) :- named(?t, "anInt")

  rule made("F", ?at) :- ?f <=> mkF(), at(?f, ?at)
  rule made("L", ?at) :- ?f <=> mkL(), at(?f, ?at)
  rule made("LE", ?at) :- ?f <=> mkLE(), at(?f, ?at)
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
  rule made("M", ?at) :- ?f <=> Sp.mk(car(n: 1)), at(?f, ?at)
  rule made("G", ?at) :- ?f <=> getB(), at(?f, ?at)
  rule madeBase(?t) :- made(?t, "base")
  rule madeCarrier(?t) :- made(?t, "carrier")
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

/// AN OPERATION'S REFERENCE IS AT ITS SIGNATURE. Written as a name in a table: `inc` passes a
/// column of `(Int64) -> Int64`; `shout`, a `(String) -> String`, does not, nor `boom`, which
/// raises `Error` where the column's function is pure. At `(Int64) -> Int64 @ Error` `boom` passes
/// and so does `inc`, which raises nothing. `BigInt.gt` has no body the evaluator runs as a value
/// and is refused, as it was. The evaluator's own reference, `mkF()`'s `inc`, passes and is
/// applied: `applyTo(?f, 1)` is 2.
///
/// FAILS under [R] (every name is refused, and `mkF()`'s reference too), under [F] (`idf`, read at
/// fresh variables, is refused where it waits) and under [B] (`gt` waits at each column).
#[test]
fn an_operations_reference_is_at_its_signature() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(
        answers(&mut kb, "namedPure"),
        expect(&[("\"inc\"", true), ("\"idf\"", false)])
    );
    assert_eq!(
        answers(&mut kb, "namedRaising"),
        expect(&[("\"inc\"", true), ("\"boom\"", true), ("\"idf\"", false)])
    );
    let made = answers(&mut kb, "madePure");
    assert_eq!(made.first(), Some(&("\"F\"".to_string(), true)), "{made:?}");
    let applied = answers(&mut kb, "madeApplied");
    assert_eq!(applied.first(), Some(&("2".to_string(), true)), "{applied:?}");
}

/// A CLOSURE IS AT ITS LAMBDA'S TYPE, EFFECTS INCLUDED. `mkL()`'s closure passes `(Int64) ->
/// Int64` and is applied (`applyTo(?f, 1)` is 3); `mkLE()`'s raises `Error`, which that column
/// refuses and `(Int64) -> Int64 @ Error` takes. `mkStrEq()`'s `(a: String, b: String) -> Bool`
/// passes a column of that type and is refused at `(a: Int64, b: Int64) -> Bool`.
///
/// FAILS under [C] (every closure waits at every column), and under [R] and [F], by the
/// references in its tables: `mkF()`'s is refused under [R], and `same`, which waits, is refused
/// under both.
#[test]
fn a_closure_is_at_its_lambdas_type() {
    let mut kb = load_kb_with(PROGRAM);
    let pure: Vec<_> = answers(&mut kb, "madePure").into_iter().filter(|(_, d)| *d).collect();
    assert_eq!(pure, expect(&[("\"F\"", true), ("\"L\"", true)]));
    let raising: Vec<_> = answers(&mut kb, "madeRaising").into_iter().filter(|(_, d)| *d).collect();
    assert_eq!(raising, expect(&[("\"F\"", true), ("\"L\"", true), ("\"LE\"", true)]));
    let applied: Vec<_> = answers(&mut kb, "madeApplied").into_iter().filter(|(_, d)| *d).collect();
    assert_eq!(applied, expect(&[("2", true), ("3", true)]));
    assert_eq!(
        answers(&mut kb, "eqsString"),
        expect(&[("\"same\"", false), ("\"strEq\"", true)])
    );
    assert_eq!(answers(&mut kb, "eqsInt"), expect(&[("\"same\"", false)]));
}

/// A TYPE THAT NAMES A VARIABLE OR A TYPE PARAMETER WAITS. `constF[A]`'s lambda is stamped `(Int64)
/// -> A`, and what `A` was at the call is on no part of the closure: `mkI()`'s, which answers 5,
/// and `mkS()`'s, which answers `"s"`, each wait at `(Int64) -> Int64`, and `mkI()`'s is applied
/// beneath the wait. (`mkS()`'s was applied so too, while a rule with no written type held it;
/// `applyTo(mkS(), 1)` is refused at load.) `idf[T]`'s reference is a ∀, which the test does not instantiate: it waits
/// at every column of a function type; so does `same[T]`'s, made at `Int64` with its
/// requirement's dictionary.
///
/// AT `Int64`'S COLUMN `idf` IS REFUSED, where it waited until 077 S4 (MEASURED 2026-12-23).
/// `Int64`'s domain is the one its declaration writes (`stdlib/anthill/prelude/int64.anthill`),
/// whose test reads which kind of literal a value is, and a function value is none. The
/// kernel's test, which it replaced there, compared types and waited on the ∀. A column of a
/// function type has no domain, and is the kernel's test still.
///
/// FAILS under [F] (read at `(Int64) -> A`, `mkI()`'s closure is refused where it belongs, and
/// `idf` and `same`, read at fresh variables, are refused at every column), under [R] (`idf` and
/// `same` are refused, as before), under [C] (`mkL()`'s and `mkLE()`'s closures wait beside `mkI()`'s
/// and `mkS()`'s) and under [B] (`gt` waits beside `idf`).
#[test]
fn a_type_that_names_a_variable_waits() {
    let mut kb = load_kb_with(PROGRAM);
    let waiting: Vec<_> = answers(&mut kb, "madePure").into_iter().filter(|(_, d)| !*d).collect();
    assert_eq!(waiting, expect(&[("\"I\"", false), ("\"S\"", false)]));
    let applied: Vec<_> = answers(&mut kb, "madeApplied").into_iter().filter(|(_, d)| !*d).collect();
    assert_eq!(applied, expect(&[("5", false)]));
    assert_eq!(answers(&mut kb, "namedToString"), expect(&[("\"idf\"", false)]));
    assert_eq!(answers(&mut kb, "namedInt"), expect(&[]));
    assert_eq!(answers(&mut kb, "eqsInt"), expect(&[("\"same\"", false)]));
}

/// A CLOSURE CONVERTED WHERE IT IS USED WAITS. `getB()`'s closure gives `Base` instances (`tagOf`
/// applies it: 42), though its lambda is stamped `(xs: List) -> Carrier`: it waits at `(xs: List)
/// -> Base` and at `(xs: List) -> Carrier`. `Sp.mk(car(n: 1))`'s, unconverted, gives the
/// carriers its stamp says, and is decided at both: at `Carrier` by its stamp, at `Base` by the
/// comparison, which takes a provider's type where its interface is wanted, as it takes a
/// `Carrier` value at a `Base` column. A function of neither type, `(Int64) -> Int64`, is refused at
/// load since proposal 077.1 stage 3 wrote the type in the rule that takes it.
///
/// FAILS under [V] (`G` passes the `Carrier` column, whose results are no carriers) and under [C]
/// (`M` waits).
#[test]
fn a_closure_converted_where_it_is_used_waits() {
    let mut kb = load_kb_with(CONVERTED);
    assert_eq!(answers(&mut kb, "conv.taggedG"), expect(&[("42", true)]));
    assert_eq!(
        answers(&mut kb, "conv.madeCarrier"),
        expect(&[("\"M\"", true), ("\"G\"", false)])
    );
    assert_eq!(
        answers(&mut kb, "conv.madeBase"),
        expect(&[("\"M\"", true), ("\"G\"", false)])
    );
    let neither = CONVERTED.replace(
        "  rule madeBase(",
        "  operation mkN() -> (Int64) -> Int64 = lambda (x: Int64) -> x\n  \
         rule made(\"N\", ?at) :- ?f <=> mkN(), at(?f, ?at)\n  rule madeBase(",
    );
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&neither),
        &["at._1 (rule-column)", "got Int64 -> Int64"],
        "a function of neither type",
    );
}

/// CONTROL, passing under every back-out by design: no function value is an `Int64`. `inc`, `shout`
/// and `boom` are refused at `anInt`'s column, read at their signatures now and at sorts named
/// after them before; `gt` as before. None passes; `idf` is refused too, where it waited until
/// 077 S4 (above).
#[test]
fn no_function_value_is_an_int() {
    let mut kb = load_kb_with(PROGRAM);
    let definite: Vec<_> = answers(&mut kb, "namedInt").into_iter().filter(|(_, d)| *d).collect();
    assert_eq!(definite, expect(&[]));
}
