//! WI-20261127-V69PS, 077 S3b step 3 (proposal 077 §9, question 8) — the evidence rule widened:
//! a call hands a typed column of its callee `__trusted(d)` for more arguments than a column of
//! its own and the parts of one, so the callee runs neither the column's guard nor its fill.
//!
//! Each row drives goals whose callee has a typed column, and reads beside the answers how many
//! typed columns the search opened trusted (`resolve::trusted_columns_by_this_thread`). Trust
//! changes no answer, so a switch that takes one kind of trust away moves a row's counts and
//! none of its answers. Six switches put back a trust this step refuses, and each moves an
//! answer, which is why it is refused: GR (an operation body's citation at a value with an
//! unbound part), EF (a call of an operation that may raise), ND (a type with no domain), WD (a
//! constructor at a sort whose domain is written), DV (a value the typer has at a type a written
//! domain checks) and NA (a variable checked at a narrower sort, at a column whose domain is
//! written).
//! Each row names the switches that fail it (`docs/measurements/077-s3b/s3b3-backouts.py`; the
//! table is in `docs/design/077-s3b-check-member.md`, "S3b.3 — back-outs").

use crate::common::{load_kb_with, pattern_answer_counts, pattern_last_ints};
use anthill_core::eval::{HostValue, Value};
use anthill_core::kb::resolve::trusted_columns_by_this_thread;
use anthill_core::kb::KnowledgeBase;

const PROGRAM: &str = r#"
namespace s3b3
  import anthill.prelude.{List, Int64, Bool, Error}
  import anthill.prelude.List.{cons, nil}
  import anthill.prelude.PartialEq.{eq}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
  end
  sort Box[T]
    entity box(v: T)
  end

  -- The callees, each a typed column with a fill.
  rule isColour(?c: Colour) :- true
  rule isBox(?b: Box[T = Colour]) :- true
  rule isRed(?c: Colour) :- ?c <=> red
  rule isColours(?l: List[T = Colour]) :- true

  -- Constructions: with no variable, with a variable the clause established, and (the
  -- control) with one it did not. A list literal is a construction of `cons` and `nil`.
  rule redHolds(1) :- isColour(red)
  rule boxHolds(1) :- isBox(box(v: red))
  rule boxOf(?c: Colour) :- isBox(box(v: ?c))
  rule anyBox(?c) :- isBox(box(v: ?c))
  rule viaList(1) :- isColours([red, green])
  rule listOf(?c: Colour) :- isColours([red, ?c])

  -- A bound with a variable, at the type the goal fixes it at.
  sort Wrap[T]
    rule el(?x: T) :- true
  end
  rule viaEl(1) :- Wrap[T = Bool].el(true)
  rule viaElVar(?b: Bool) :- Wrap[T = Bool].el(?b)
  rule anyP[P](?p: P) :- true
  rule viaPair(1) :- anyP((red, green))

  -- Under a negation, a bounded quantifier and a `forall … -:`.
  rule notRed(?c: Colour) :- not(isRed(?c))
  rule allColours(?l: List[T = Colour]) :- (forall ?x in ?l: isColour(?x))
  rule someRed(?l: List[T = Colour]) :- (some ?x in ?l: isRed(?x))
  rule viaImpl(?c: Colour) :- (forall(?x), eq(1, 1) -: isColour(?c))

  -- A call with no variable, and (the control) a generic one, whose result is at its instance.
  -- A trusted call's value is the reduced one: the callee matches it against a fact. A call of
  -- an operation that may raise is the second control.
  operation theRed() -> Colour = red
  operation theGreen() -> Colour = green
  fact redFact(red)
  rule isRedF(?c: Colour) :- redFact(?c)
  rule viaCall(1) :- isColour(theRed())
  rule viaCallRed(1) :- isRedF(theRed())
  rule viaCallGreen(1) :- isRedF(theGreen())
  operation same[T](x: T) -> T = x
  rule viaGeneric(1) :- isColour(same(red))
  entity oops(why: Int64)
  operation boom() -> Colour effects {Error[T = oops]} = Error.raise(oops(why: 1))
  rule viaBoom(1) :- isColour(boom())

  -- A written domain that lists fewer values than its sort has: `hb` is a `Hue` and not in it.
  sort Hue
    entity hr
    entity hg
    entity hb
    provides SortDomainFill[T = Hue] where
      rule fill(hr) :- true
      rule fill(hg) :- true
    end
  end
  rule isHue(?h: Hue) :- true
  rule isBoxH(?b: Box[T = Hue]) :- true
  rule viaHr(1) :- isHue(hr)
  rule viaHb(1) :- isHue(hb)
  rule viaBoxHb(1) :- isBoxH(box(v: hb))
  entity Palette(main: Hue)
  rule isPalette(?p: Palette) :- true
  rule viaPaletteC(1) :- isPalette(Palette(main: hb))
  -- A value the typer has at such a type: a call's, and an operation body's.
  operation theHb() -> Hue = hb
  operation thePalette() -> Palette = Palette(main: hb)
  rule viaCallHb(1) :- isHue(theHb())
  rule viaPalette(1) :- isPalette(thePalette())
  operation hueCount(h: Hue) -> Int64 effects {Error} = isHue(h).takeN(9).length()
  operation hbCount() -> Int64 effects {Error} = hueCount(hb)

  -- A variable the clause checked at a sort that refines one whose domain is written: `Shape`'s
  -- lists `circle(r: 1)`, and `circle(r: 2)` is a `Circle`. `Figure` has no constructors and no
  -- operation: it is checked only at load (077 S3b.6b++), and a column there runs no test.
  sort Shape
    provides SortDomainFill[T = Shape] where
      rule fill(circle(r: 1)) :- true
    end
    provides SortDomain[T = Shape] where
      rule check(circle(r: 1)) :- true
    end
  end
  -- A provider of `Shape`, and one of `Figure`: a typed variable at a sort needs what the sort
  -- requires (proposal 077.1 §6).
  sort ShapeProvider
    provides Shape
  end
  enum Circle requires Shape
    entity circle(r: Int64)
  end
  rule isShape(?s: Shape) :- true
  rule viaCircle(?c: Circle) :- isShape(?c)
  rule viaCircles(?l: List[T = Circle]) :- (forall ?x in ?l: isShape(?x))
  sort Figure
  end
  sort FigureProvider
    provides Figure
  end
  enum Square requires Figure
    entity square(s: Int64)
  end
  rule isFigure(?f: Figure) :- true
  rule viaSquare(?q: Square) :- isFigure(?q)
  rule viaSquares(?l: List[T = Square]) :- (forall ?x in ?l: isFigure(?x))

  -- An operation body's citation at a column its argument binds, and (the control) at one it
  -- leaves free.
  operation redCount(c: Colour) -> Int64 effects {Error} = isRed(c).takeN(9).length()
  operation redOfRed() -> Int64 effects {Error} = redCount(red)
  operation everyColour() -> Int64 effects {Error} = isColour.takeN(9).length()

  -- An operation a rule body calls with an unbound argument (068 §2), whose body cites a typed
  -- column at it: the value holds the caller's unknown.
  operation colourCount(c: Colour) -> Int64 effects {Error} = isColour(c).takeN(9).length()
  rule viaBridge(?n) :- ?n <=> colourCount(?c)
  rule viaBridgeRed(?n) :- ?n <=> colourCount(red)
end
"#;

/// A type with no domain, on a program of its own: with the test that keeps it untrusted backed
/// out (ND), its load fails, and so the shared program's rows do not.
const NO_DOMAIN: &str = r#"
namespace s3b3m
  import anthill.prelude.{Map, Int64, String}

  rule anyP[P](?p: P) :- true
  operation noMap() -> Map[K = String, V = Int64] = Map.empty()
  rule viaMap(1) :- anyP(noMap())
end
"#;

fn kb() -> KnowledgeBase {
    load_kb_with(PROGRAM)
}

/// The answers of `pattern` — definite, and in all — and how many typed columns the search
/// opened trusted on the way.
fn run(kb: &mut KnowledgeBase, pattern: &str) -> ((usize, usize), usize) {
    let before = trusted_columns_by_this_thread();
    let answers = pattern_answer_counts(kb, pattern);
    (answers, trusted_columns_by_this_thread() - before)
}

/// The definite integers `pattern` answers at its last argument, and the columns opened trusted.
fn ints(kb: &mut KnowledgeBase, pattern: &str) -> (Vec<i64>, usize) {
    let before = trusted_columns_by_this_thread();
    let ints = pattern_last_ints(kb, pattern);
    (ints, trusted_columns_by_this_thread() - before)
}

/// The `Int64` the nullary operation `qn` returns, called by a host, and the columns opened
/// trusted.
fn call(qn: &str) -> (i64, usize) {
    let mut interp = crate::common::interp_for(PROGRAM);
    let before = trusted_columns_by_this_thread();
    let value = match interp.call(qn, &HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => n,
        other => panic!("{qn}: expected an Int64, got {other:?}"),
    };
    (value, trusted_columns_by_this_thread() - before)
}

/// A NULLARY CONSTRUCTOR AND A CONSTRUCTION WITH NO VARIABLE ARE TRUSTED. `isColour(red)` and
/// `isBox(box(v: red))` are values the load typed, as it types a literal; before step 3 each
/// was checked and filled again by its callee.
/// FAILS under NC and CG.
#[test]
fn a_constructor_and_a_construction_with_no_variable_are_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.redHolds(?n)"), ((1, 1), 1), "`isColour(red)`");
    assert_eq!(run(&mut kb, "s3b3.boxHolds(?n)"), ((1, 1), 1), "`isBox(box(v: red))`");
}

/// A CONSTRUCTOR IS NOT TRUSTED AT A SORT WHOSE DOMAIN IS WRITTEN. `Hue`'s domain lists `hr` and
/// `hg`, and its check refutes `hb`, which `Hue` declares: `isHue(hb)` asked as a query answers
/// nothing, and so does `viaHb(1) :- isHue(hb)`, as does `box(v: hb)` at `Box[T = Hue]`. `hr` is
/// in the domain, and still checked. `Palette(main: hb)` at `Palette`, whose domain is derived,
/// is checked through its field's. FAILS under WD, where the three `hb` goals hold.
#[test]
fn a_constructor_a_written_domain_leaves_out_is_not_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.isHue(s3b3.Hue.hb)"), ((0, 0), 0), "the query: `isHue(hb)`");
    assert_eq!(run(&mut kb, "s3b3.viaHb(?n)"), ((0, 0), 0), "`isHue(hb)`");
    assert_eq!(run(&mut kb, "s3b3.viaBoxHb(?n)"), ((0, 0), 0), "`isBoxH(box(v: hb))`");
    assert_eq!(run(&mut kb, "s3b3.viaPaletteC(?n)"), ((0, 0), 0), "`isPalette(Palette(main: hb))`");
    assert_eq!(run(&mut kb, "s3b3.viaHr(?n)"), ((1, 1), 0), "`isHue(hr)`, checked");
}

/// A VALUE THE TYPER HAS AT A TYPE A WRITTEN DOMAIN CHECKS IS NOT TRUSTED. A call's value is of
/// its declared result type, and an operation body's of the type the typer gave it; neither is
/// in the domain there where that domain is written: `theHb()` is a `Hue`, and `Hue`'s check
/// refutes it, and `thePalette()`'s `Palette` is checked through its field's `Hue`. FAILS under
/// DV, where each holds: `viaCallHb(1)`, `viaPalette(1)`, and `hbCount()` is 1.
#[test]
fn a_value_at_a_type_a_written_domain_checks_is_not_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.viaCallHb(?n)"), ((0, 0), 0), "`isHue(theHb())`");
    assert_eq!(run(&mut kb, "s3b3.viaPalette(?n)"), ((0, 0), 0), "`isPalette(thePalette())`");
    assert_eq!(call("s3b3.hbCount"), (0, 0), "`isHue(h)` at `hb`, in an operation body");
}

/// A VARIABLE CHECKED AT A NARROWER SORT IS TRUSTED ONLY WHERE THE COLUMN'S DOMAIN HOLDS EVERY
/// VALUE OF ITS TYPE. `Circle` refines `Shape`, whose written domain lists `circle(r: 1)`.
/// `viaCircle(?c: Circle) :- isShape(?c)` checks `?c` at `Circle`, which admits `circle(r: 2)`,
/// and `Shape`'s check refutes it: the query `isShape(circle(r: 2))` answers nothing, and so does
/// `viaCircle(circle(r: 2))`. `circle(r: 1)` holds, checked. The control: `viaSquare`'s `?q`, a
/// `Square`, at `Figure`, which has no constructors and no operation. Until 077 S3b.6b++ `Figure`'s
/// domain was the outer-type test, which holds every `Figure`, and `?q` was trusted there, one
/// column. Since that step `Figure` is checked only at load: `isFigure`'s column has no goal, so
/// nothing is opened to trust, and `viaSquare(square(s: 2))` holds. No sort is left at which a
/// domain holds every value of a narrower type: such a domain was the outer-type test of a sort
/// with no constructors.
/// FAILS under NA and DV, where `viaCircle(circle(r: 2))` holds, trusted. It held so before this
/// row, since WI-20261124-YFD7F (found applying the spec text, 2026-12-11). The control FAILS
/// under 6b++'s [TO] (the derivation and the run time put back: one column, trusted). FAILS under
/// 6b++'s [BR] too (the rule of `Shape`'s provision block counted as `Shape`'s own: its written
/// domain declined, and `viaCircle(circle(r: 2))` holds).
#[test]
fn a_variable_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.isShape(s3b3.Circle.circle(r: 2))"), ((0, 0), 0), "the query");
    assert_eq!(run(&mut kb, "s3b3.viaCircle(s3b3.Circle.circle(r: 2))"), ((0, 0), 0), "`isShape(?c)`, `?c` a `Circle`");
    assert_eq!(run(&mut kb, "s3b3.viaCircle(s3b3.Circle.circle(r: 1))"), ((1, 1), 0), "in the domain, checked");
    assert_eq!(
        run(&mut kb, "s3b3.viaSquare(s3b3.Square.square(s: 2))"),
        ((1, 1), 0),
        "the control: `Figure`'s column runs nothing, and nothing is trusted",
    );
}

/// THE SAME THROUGH A BOUNDED QUANTIFIER'S BINDER. `viaCircles(?l: List[T = Circle])` runs
/// `forall ?x in ?l: isShape(?x)`: `?x` is at `Circle`, the element type of the list its own
/// column checked, and `Shape`'s check refutes `circle(r: 2)`; `circle(r: 1)` holds, checked. The
/// control: `viaSquares`'s `?x`, a `Square`, at `Figure`, which is checked only at load since 077
/// S3b.6b++: its column runs nothing, so nothing is trusted. Until then `?x` was trusted there, one
/// column per element; a binder's trust is `a_goal_under_a_bounded_quantifier_is_trusted`'s too.
/// FAILS under NA and DV, where `viaCircles([circle(r: 2)])` holds, trusted; it held so since step
/// 3 put a quantifier's binder on the path. FAILS under QU and BT too, at the control as it was,
/// whose binder was then not established, and so not trusted. The control FAILS under 6b++'s [TO]
/// (two columns, trusted). FAILS under 6b++'s [BR] too (`Shape`'s written domain declined, as in
/// [`a_variable_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value`]).
#[test]
fn a_quantifier_binder_at_a_narrower_sort_is_trusted_where_the_domain_holds_every_value() {
    let mut kb = kb();
    assert_eq!(
        run(&mut kb, "s3b3.viaCircles([s3b3.Circle.circle(r: 2)])"),
        ((0, 0), 0),
        "`forall ?x in ?l: isShape(?x)`, `?l` a `List[T = Circle]`",
    );
    assert_eq!(
        run(&mut kb, "s3b3.viaCircles([s3b3.Circle.circle(r: 1)])"),
        ((1, 1), 0),
        "in the domain, checked",
    );
    assert_eq!(
        run(&mut kb, "s3b3.viaSquares([s3b3.Square.square(s: 1), s3b3.Square.square(s: 2)])"),
        ((1, 1), 0),
        "the control: `forall ?x in ?l: isFigure(?x)`, `?l` a `List[T = Square]`",
    );
}

/// A CONSTRUCTION WITH A VARIABLE IS TRUSTED WHERE THE CLAUSE ESTABLISHED THE VARIABLE.
/// `boxOf(?c: Colour) :- isBox(box(v: ?c))`: `?c` is `boxOf`'s own typed column, at `Colour`,
/// the type of `box`'s field in `Box[T = Colour]`. The control, `anyBox(?c)`, writes no type on
/// `?c`: since 077 S3b step 5 it is a check-only column at `Colour`, which is evidence for no
/// column that fills, so `isBox` checks the box. The control passes under every back-out of step
/// 3, by design, and FAILS under 077 S3b.5's [E], where the check-only column is evidence for
/// `isBox`'s: the call is trusted.
/// FAILS under CV.
#[test]
fn a_construction_with_an_established_variable_is_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.boxOf(s3b3.Colour.red)"), ((1, 1), 1), "`?c` is established");
    assert_eq!(run(&mut kb, "s3b3.anyBox(s3b3.Colour.red)"), ((1, 1), 0), "the control: nothing established `?c`");
}

/// A LIST LITERAL IS TRUSTED, as the construction of `cons` and `nil` it is: each `head` at the
/// element type, each `tail` at the list's own type (`field_type_at`, as a destructured field is
/// read). `[red, ?c]` is trusted where the clause established `?c`.
/// FAILS under NC, CG, CV and FT.
#[test]
fn a_list_literal_is_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.viaList(?n)"), ((1, 1), 1), "`[red, green]`");
    assert_eq!(run(&mut kb, "s3b3.listOf(s3b3.Colour.green)"), ((1, 1), 1), "`[red, ?c]`, `?c` established");
}

/// A BOUND WITH A VARIABLE IS READ AT THE TYPE THE GOAL FIXES IT AT. `Wrap[T = Bool].el(true)`
/// over `rule el(?x: T)`: the bracket puts `T` at `Bool`, and `true` is a `Bool`. Before step 3
/// a bound with a variable was trusted only in the clause's recursion on itself. `viaElVar`'s
/// `?b` is its own typed column, at `Bool`.
/// FAILS under IN and CO.
#[test]
fn a_bound_the_goal_fixes_is_read_there() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.viaEl(?n)"), ((1, 1), 1), "`Wrap[T = Bool].el(true)`");
    assert_eq!(run(&mut kb, "s3b3.viaElVar(true)"), ((1, 1), 1), "`Wrap[T = Bool].el(?b)`, `?b` established");
}

/// A TUPLE IS TRUSTED, each component at its own type. `anyP((red, green))` over
/// `rule anyP[P](?p: P)`: the goal puts `P` at `(Colour, Colour)`.
/// FAILS under IN, NC and TU.
#[test]
fn a_tuple_is_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.viaPair(?n)"), ((1, 1), 1), "`anyP((red, green))`");
}

/// A TYPE WITH NO DOMAIN IS NOT TRUSTED: it is passed as it is (077 S3.3), and a trusted slot
/// always wraps a dictionary (060.1 §8.18). `anyP(noMap())` puts `P` at `Map[K = String, V =
/// Int64]`, an interface type with no `SortDomain`; the call is evidence, the type has no
/// dictionary. Asked for one, the dictionary builder's assertion fails. The answer is
/// conditional, as before step 3: `anyP`'s fill waits there, `apply_domain(?_, <Map>, …)`
/// with no dictionary (a type with no domain gets one in S3b step 6).
/// FAILS under ND, at the dictionary builder's assertion ("a fillable bound is a
/// tuple or has a head with a domain"), as H6323's seven map rows do.
#[test]
fn a_type_with_no_domain_is_not_trusted() {
    let mut kb = load_kb_with(NO_DOMAIN);
    assert_eq!(run(&mut kb, "s3b3m.viaMap(?n)"), ((0, 1), 0), "`P` at a `Map`");
}

/// A GOAL UNDER `not` IS TRUSTED WHERE ITS CLAUSE ESTABLISHED THE VALUE. `not` runs once its
/// goal is ground, and `notRed`'s own column has checked `?c` by then. The answers stay: `green`
/// is not red, `red` is.
/// FAILS under NO.
#[test]
fn a_goal_under_not_is_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.notRed(s3b3.Colour.green)"), ((1, 1), 1), "`not(isRed(green))` holds");
    assert_eq!(run(&mut kb, "s3b3.notRed(s3b3.Colour.red)"), ((0, 0), 1), "`not(isRed(red))` fails");
}

/// A GOAL UNDER A BOUNDED QUANTIFIER IS TRUSTED, its binder at the element type of the list it
/// ranges over where the clause established that list. `forall` is the conjunction of its
/// instances and `some` the disjunction, in the clause's own frame: one trusted column each.
/// FAILS under QU and BT.
#[test]
fn a_goal_under_a_bounded_quantifier_is_trusted() {
    let mut kb = kb();
    assert_eq!(
        run(&mut kb, "s3b3.allColours([s3b3.Colour.red, s3b3.Colour.green])"),
        ((1, 1), 2),
        "`forall ?x in ?l: isColour(?x)`",
    );
    assert_eq!(
        run(&mut kb, "s3b3.someRed([s3b3.Colour.green, s3b3.Colour.red])"),
        ((1, 1), 2),
        "`some ?x in ?l: isRed(?x)`",
    );
}

/// A GOAL AMONG A `forall … -:`'S CONSEQUENTS IS TRUSTED: it runs as a goal of the clause, and
/// `viaImpl`'s own column established `?c`.
/// FAILS under FI.
#[test]
fn a_consequent_of_forall_impl_is_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.viaImpl(s3b3.Colour.red)"), ((1, 1), 1), "`(forall(?x), eq(1, 1) -: isColour(?c))`");
}

/// A CALL WITH NO VARIABLE IS TRUSTED at its operation's declared result type: `theRed()` is a
/// `Colour`. The call is reduced before the callee's clause opens, so the callee's fact matches
/// the value: `isRedF(theRed())` holds and `isRedF(theGreen())` fails, each trusted. Two
/// controls, not trusted. `isColour(same(red))` calls a generic operation, whose result is at
/// the call's instance, which is not read; it passes under every switch, by design.
/// `isColour(boom())` calls an operation that raises: the raise leaves the call unreduced, and
/// the callee's guard refutes it, so it answers nothing.
/// FAILS under CL, at its trusted calls, and under EF, where `viaBoom(1)` holds.
#[test]
fn a_call_with_no_variable_is_trusted() {
    let mut kb = kb();
    assert_eq!(run(&mut kb, "s3b3.viaCall(?n)"), ((1, 1), 1), "`isColour(theRed())`");
    assert_eq!(run(&mut kb, "s3b3.viaCallRed(?n)"), ((1, 1), 1), "`isRedF(theRed())`, `redFact(red)`");
    assert_eq!(run(&mut kb, "s3b3.viaCallGreen(?n)"), ((0, 0), 1), "`isRedF(theGreen())`");
    assert_eq!(run(&mut kb, "s3b3.viaGeneric(?n)"), ((1, 1), 0), "the control: `isColour(same(red))`");
    assert_eq!(run(&mut kb, "s3b3.viaBoom(?n)"), ((0, 0), 0), "the control: `isColour(boom())`, `boom` raises");
}

/// AN OPERATION BODY'S CITATION IS TRUSTED AT A COLUMN ITS ARGUMENT BINDS: `isRed(c)` in
/// `redCount`, `c` a `Colour` as the typer checked the citation. The control, `isColour` cited
/// bare, binds no column: its column is generated, and keeps the plain dictionary. The control
/// passes under every back-out, by design.
/// FAILS under OB.
#[test]
fn an_operation_bodys_citation_is_trusted() {
    assert_eq!(call("s3b3.redOfRed"), (1, 1), "`isRed(c)` at `red`");
    assert_eq!(call("s3b3.everyColour"), (2, 0), "the control: `isColour` bare");
}

/// AN OPERATION BODY'S CITATION AT A VALUE WITH AN UNBOUND PART IS NOT TRUSTED. `viaBridge`
/// calls `colourCount(?c)` with `?c` unbound (068 §2): the body cites `isColour(c)` at the
/// caller's unknown, and `isColour`'s fill generates it, `red` and `green`, so the count is 2.
/// Trusted, the fill would run as no goal, and the count would be 1. At `red` the citation is
/// trusted, and the count is 1.
/// FAILS under OB, at `viaBridgeRed`, and under GR, where `viaBridge` answers 1.
#[test]
fn a_citation_at_a_value_with_an_unbound_part_is_not_trusted() {
    let mut kb = kb();
    assert_eq!(ints(&mut kb, "s3b3.viaBridge(?n)"), (vec![2], 0), "`colourCount(?c)`, `?c` unbound");
    assert_eq!(ints(&mut kb, "s3b3.viaBridgeRed(?n)"), (vec![1], 1), "`colourCount(red)`");
}

