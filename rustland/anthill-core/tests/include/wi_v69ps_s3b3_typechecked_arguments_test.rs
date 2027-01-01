//! Proposal 060, "The rule" and §3 (WI-20261221-KRBX3) — a call runs no test for the columns of the
//! rule that it calls: the load has proven each argument. One program passes each kind of value
//! that the load proves (a constructor, a construction, a list and a tuple, a call, a variable of
//! the rule head), from each place that a goal can stand in, and reads the answers.
//!
//! And decision 26 of `docs/design/060-rewrite.md`: "REFINES" IS NO PROOF AT A SORT THAT WRITES ITS
//! OWN `fill` RULES. `Shape` has no constructors and lists one value, `circle(r: 1)`; `Circle` requires
//! `Shape`, so each `Circle` may stand where a `Shape` is asked, and only one of them is listed.
//! The load runs the `check` of `Shape` on a value that the program writes there, and refuses any
//! other value of a `Circle`, which the clause narrows.
//!
//! Until this ticket the called rule tested its columns, but for the arguments that carried a mark
//! (077 S3b step 3), and this file counted the marks. The answers of the first half are the ones
//! of that time: they pass with and without the ticket BY DESIGN. The rows at `Hue` and at `Shape`
//! answered nothing then, and are refused at load now.
//!
//! BACK-OUT, measured on this file: with `names_a_sort_listed_by_its_fill` answering `false` the
//! tests `a_written_value_of_a_narrower_sort_is_tested_at_load`,
//! `a_variable_of_a_narrower_sort_is_no_proof` fail; with `narrower_body_values` not called,
//! `an_operation_body_passes_no_value_of_a_narrower_sort` fails.

use crate::common::{
    assert_refused_naming, load_errors_of, load_kb_with, pattern_answer_counts, pattern_last_ints,
    query_pattern_refusals, shown_pattern_rows,
};
use anthill_core::eval::{HostValue, Value};
use anthill_core::kb::KnowledgeBase;

const PROGRAM: &str = r#"
namespace s3b3
  import anthill.prelude.{List, Int64, Bool, Error, Map, String}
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

  rule isColour(?c: Colour) :- true
  rule isBox(?b: Box[T = Colour]) :- true
  rule isRed(?c: Colour) :- ?c <=> red
  rule isColours(?l: List[T = Colour]) :- true

  rule redHolds(1) :- isColour(red)
  rule boxHolds(1) :- isBox(box(v: red))
  rule boxOf(?c: Colour) :- isBox(box(v: ?c))
  rule viaList(1) :- isColours([red, green])
  rule listOf(?c: Colour) :- isColours([red, ?c])

  sort Wrap[T]
    rule el(?x: T) :- true
  end
  rule viaEl(1) :- Wrap[T = Bool].el(true)
  rule viaElVar(?b: Bool) :- Wrap[T = Bool].el(?b)
  rule anyP[P](?p: P) :- true
  rule viaPair(1) :- anyP((red, green))
  operation noMap() -> Map[K = String, V = Int64] = Map.empty()
  rule viaMap(1) :- anyP(noMap())

  rule notRed(?c: Colour) :- not(isRed(?c))
  rule allColours(?l: List[T = Colour]) :- (forall ?x in ?l: isColour(?x))
  rule someRed(?l: List[T = Colour]) :- (some ?x in ?l: isRed(?x))
  rule viaImpl(?c: Colour) :- (forall(?x), eq(1, 1) -: isColour(?c))

  operation theRed() -> Colour = red
  operation theGreen() -> Colour = green
  fact redFact(red)
  rule isRedF(?c: Colour) :- redFact(?c)
  rule viaCall(1) :- isColour(theRed())
  rule viaCallRed(1) :- isRedF(theRed())
  rule viaCallGreen(1) :- isRedF(theGreen())
  operation same[T](x: T) -> T = x
  rule viaGeneric(1) :- isColour(same(red))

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

  operation redCount(c: Colour) -> Int64 effects {Error} = isRed(c).takeN(9).length()
  operation redOfRed() -> Int64 effects {Error} = redCount(red)
  operation everyColour() -> Int64 effects {Error} = isColour.takeN(9).length()

  operation colourCount(c: Colour) -> Int64 effects {Error} = isColour(c).takeN(9).length()
  rule viaBridge(?n) :- SortDomainFill[Colour].fill(?c), ?n <=> colourCount(?c)
  rule viaBridgeRed(?n) :- ?n <=> colourCount(red)
end
"#;

/// The answers of `pattern`: the unconditional ones, and all.
fn run(kb: &mut KnowledgeBase, pattern: &str) -> (usize, usize) {
    pattern_answer_counts(kb, pattern)
}

/// The `Int64` that the operation `qn`, with no parameters, returns to a host.
fn call(qn: &str) -> i64 {
    match crate::common::interp_for(PROGRAM).call(qn, &HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => n,
        other => panic!("{qn}: expected an Int64, got {other:?}"),
    }
}

/// EACH KIND OF VALUE THAT THE LOAD PROVES is an argument at a typed column: a constructor, a
/// construction, a list, a tuple, a call, and each with a typed variable of the rule head in it.
#[test]
fn a_value_that_the_load_proves_holds_at_its_column() {
    let mut kb = load_kb_with(PROGRAM);
    for pattern in [
        "s3b3.redHolds(?n)",
        "s3b3.boxHolds(?n)",
        "s3b3.boxOf(s3b3.Colour.red)",
        "s3b3.viaList(?n)",
        "s3b3.listOf(s3b3.Colour.green)",
        "s3b3.viaEl(?n)",
        "s3b3.viaElVar(true)",
        "s3b3.viaPair(?n)",
        "s3b3.viaMap(?n)",
        "s3b3.viaCall(?n)",
        "s3b3.viaCallRed(?n)",
        "s3b3.viaGeneric(?n)",
        "s3b3.viaSquare(s3b3.Square.square(s: 2))",
    ] {
        assert_eq!(run(&mut kb, pattern), (1, 1), "`{pattern}`");
    }
    assert_eq!(run(&mut kb, "s3b3.viaCallGreen(?n)"), (0, 0), "`isRedF(theGreen())`: `redFact` holds `red` alone");
}

/// EACH PLACE THAT A GOAL CAN STAND IN: a negation, `forall … in`, `some … in`, `forall … -:`.
#[test]
fn a_goal_in_a_negation_or_a_quantifier_passes_a_proven_value() {
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(run(&mut kb, "s3b3.notRed(s3b3.Colour.green)"), (1, 1), "`not(isRed(green))`");
    assert_eq!(run(&mut kb, "s3b3.notRed(s3b3.Colour.red)"), (0, 0), "`not(isRed(red))`");
    assert_eq!(run(&mut kb, "s3b3.allColours([s3b3.Colour.red, s3b3.Colour.green])"), (1, 1), "`forall … in`");
    assert_eq!(run(&mut kb, "s3b3.someRed([s3b3.Colour.green, s3b3.Colour.red])"), (1, 1), "`some … in`");
    assert_eq!(run(&mut kb, "s3b3.viaImpl(s3b3.Colour.red)"), (1, 1), "`forall … -:`");
    let squares = "s3b3.viaSquares([s3b3.Square.square(s: 1), s3b3.Square.square(s: 2)])";
    assert_eq!(run(&mut kb, squares), (1, 1), "each `Square` is a `Figure`, which writes no `fill`");
}

/// AN OPERATION THAT READS A RULE passes its argument, and a column that it leaves free has each
/// value of its type.
#[test]
fn an_operation_passes_its_argument() {
    assert_eq!(call("s3b3.redOfRed"), 1, "`isRed(c)` at `red`");
    assert_eq!(call("s3b3.everyColour"), 2, "`isColour`, its column free");
    let mut kb = load_kb_with(PROGRAM);
    assert_eq!(pattern_last_ints(&mut kb, "s3b3.viaBridge(?n)"), vec![1], "`colourCount(?c)` at each colour");
    assert_eq!(pattern_last_ints(&mut kb, "s3b3.viaBridgeRed(?n)"), vec![1], "`colourCount(red)`");
}

const HUES: &str = r#"
namespace s3b3h
  import anthill.prelude.{List, Int64}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Hue
    entity hr
    entity hg
    entity hb
    provides SortDomainFill[Hue] where
      rule fill(hr) :- true
      rule fill(hg) :- true
    end
  end
  sort Box[T]
    entity box(v: T)
  end
  entity Palette(main: Hue)
  rule isHue(?h: Hue) :- true
  rule isBoxH(?b: Box[Hue]) :- true
  rule isPalette(?p: Palette) :- true
  rule viaHr(1) :- isHue(hr)
  --TEXT
end
"#;

/// A CONSTRUCTOR THAT THE `fill` RULES OF ITS SORT LEAVE OUT is refused where the program writes it,
/// in a rule, in an operation and in a query (proposal 060 §8).
#[test]
fn a_constructor_that_the_fill_rules_leave_out_is_refused() {
    let says = "expected a value of `Hue`, got `hb`, which the `fill` rules of `Hue` leave out";
    for text in [
        "rule r(1) :- isHue(hb)",
        "rule r(1) :- isBoxH(box(v: hb))",
        "rule r(1) :- isPalette(Palette(main: hb))",
        "operation theHb() -> Hue = hb",
        "operation thePalette() -> Palette = Palette(main: hb)",
    ] {
        assert_refused_naming(&load_errors_of(&HUES.replace("--TEXT", text)), &[says], text);
    }
    let mut kb = load_kb_with(HUES);
    assert_eq!(run(&mut kb, "s3b3h.viaHr(?n)"), (1, 1), "the control: `hr` is listed");
    assert_refused_naming(&query_pattern_refusals(&mut kb, "s3b3h.isHue(s3b3h.Hue.hb)"), &[says], "the query");
}

const SHAPES: &str = r#"
namespace s3b3s
  import anthill.prelude.{List, Int64, Bool, Option}
  import anthill.prelude.Option.{some, none}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Shape
    provides SortDomainFill[Shape] where
      rule fill(circle(r: 1)) :- true
    end
    provides SortDomain[Shape] where
      rule check(circle(r: 1), ?rest, ?rest) :- true
    end
  end
  sort ShapeProvider
    provides Shape
  end
  enum Circle requires Shape
    entity circle(r: Int64)
  end
  entity Holder(s: Shape)
  rule isShape(?s: Shape) :- true
  rule areShapes(?l: List[Shape]) :- true
  rule isHolder(?h: Holder) :- true
  operation size(s: Shape) -> Int64 = 1
  --TEXT
end
"#;

fn shapes(text: &str) -> String {
    SHAPES.replace("--TEXT", text)
}

/// A VALUE OF A NARROWER SORT THAT THE PROGRAM WRITES is tested at load, by the `check` of the sort
/// of its position: alone, in a list, in a field, and where `<=>` gives it to a typed variable.
#[test]
fn a_written_value_of_a_narrower_sort_is_tested_at_load() {
    for (holds, left_out) in [
        ("rule r(1) :- isShape(circle(r: 1))", "rule r(1) :- isShape(circle(r: 2))"),
        ("rule r(1) :- areShapes([circle(r: 1)])", "rule r(1) :- areShapes([circle(r: 1), circle(r: 2)])"),
        ("rule r(1) :- isHolder(Holder(s: circle(r: 1)))", "rule r(1) :- isHolder(Holder(s: circle(r: 2)))"),
        ("rule r(1) :- own(?)\n  rule own(?s: Shape) :- ?s <=> circle(r: 1)", "rule own(?s: Shape) :- ?s <=> circle(r: 2)"),
    ] {
        let mut kb = load_kb_with(&shapes(holds));
        assert_eq!(run(&mut kb, "s3b3s.r(?n)"), (1, 1), "{holds}");
        let says = "which the `check` of `Shape` refuses";
        assert_refused_naming(&load_errors_of(&shapes(left_out)), &[says], left_out);
    }
    let mut kb = load_kb_with(&shapes(""));
    assert_eq!(run(&mut kb, "s3b3s.isShape(s3b3s.Circle.circle(r: 1))"), (1, 1), "the query");
    let refused = query_pattern_refusals(&mut kb, "s3b3s.isShape(s3b3s.Circle.circle(r: 2))");
    assert_refused_naming(&refused, &["which the `check` of `Shape` refuses"], "the query");
}

/// A VARIABLE OF A NARROWER SORT IS NO PROOF: the clause narrows it, and then has the values that
/// `Shape` lists.
#[test]
fn a_variable_of_a_narrower_sort_is_no_proof() {
    for text in [
        "rule via(?c: Circle) :- isShape(?c)",
        "rule via(?l: List[Circle]) :- areShapes(?l)",
        "rule via(?l: List[Circle]) :- (forall ?x in ?l: isShape(?x))",
        "operation mk() -> Circle = circle(r: 2)\n  rule via(1) :- ?v <=> mk(), isShape(?v)",
    ] {
        assert_refused_naming(
            &load_errors_of(&shapes(text)),
            &["expected a value whose type is proven", "the `fill` rules of `Shape` may leave it out; narrow it"],
            text,
        );
    }
    let narrowed = "rule via(?c: Circle) :- SortDomain[Shape].narrowAndFill(?c, ?s), isShape(?s)";
    let mut kb = load_kb_with(&shapes(narrowed));
    let listed = vec![("circle(r: 1)".to_string(), true)];
    assert_eq!(shown_pattern_rows(&mut kb, "s3b3s.via(?c)"), listed, "the circle that `Shape` lists");
    assert_eq!(run(&mut kb, "s3b3s.via(s3b3s.Circle.circle(r: 2))"), (0, 0), "the test leaves it out");
}

/// AN OPERATION BODY has no goals that test a value, so it passes none of a narrower sort: not its
/// parameter, and not a value that depends on it.
#[test]
fn an_operation_body_passes_no_value_of_a_narrower_sort() {
    let no_goals = "an operation has no goals that test it";
    for (text, says) in [
        ("operation o(c: Circle) -> Int64 = size(c)", no_goals),
        ("operation o(c: Circle) -> Shape = c", no_goals),
        ("operation o(i: Int64) -> Shape = circle(r: i)", no_goals),
        ("operation o() -> Shape = circle(r: 2)", "which the `check` of `Shape` refuses"),
    ] {
        assert_refused_naming(&load_errors_of(&shapes(text)), &[says], text);
    }
    let text = "operation mk() -> Shape = circle(r: 1)\n  operation same(s: Shape) -> Shape = s\n  \
                rule r(?n) :- ?n <=> size(same(mk()))";
    let mut kb = load_kb_with(&shapes(text));
    assert_eq!(pattern_last_ints(&mut kb, "s3b3s.r(?n)"), vec![1], "a listed value, and a `Shape`");
}

/// EACH POSITION OF A SORT THAT LISTS ITS VALUES takes a tested one: a constant, a `let` with its
/// type, what a branch or a lambda gives, a field in a fact. And each part is judged by its own
/// type, where the type of the whole says less: `[s, circle(r: 2)]` is a `List[Shape]`. Fails with each
/// of these out, alone: the constant, the `let`, the fact, and the reading part by part (`parts_at`).
#[test]
fn each_position_of_a_sort_that_lists_its_values_takes_a_listed_one() {
    let refuses = "which the `check` of `Shape` refuses";
    let narrower = "which the `fill` rules of `Shape` may leave out";
    for (text, circle, says) in [
        ("const k: Shape = VALUE", "circle(r: 1)", ""),
        ("const k: Shape = VALUE", "circle(r: 2)", refuses),
        ("const k: List[Shape] = [VALUE]", "circle(r: 2)", refuses),
        ("operation o() -> Int64 =\n    let s: Shape = VALUE\n    size(s)", "circle(r: 1)", ""),
        ("operation o() -> Int64 =\n    let s: Shape = VALUE\n    size(s)", "circle(r: 2)", refuses),
        ("operation o(c: Circle) -> Int64 =\n    let s: Shape = VALUE\n    size(s)", "c", narrower),
        ("operation o(b: Bool) -> Shape = if b then circle(r: 1) else VALUE", "circle(r: 1)", ""),
        ("operation o(b: Bool) -> Shape = if b then circle(r: 1) else VALUE", "circle(r: 2)", refuses),
        ("operation o(m: Option[Circle]) -> Shape = match m\n    case some(c) -> VALUE\n    case none() -> circle(r: 1)", "c", narrower),
        ("operation o(s: Shape) -> List[Shape] = [s, VALUE]", "circle(r: 1)", ""),
        ("operation o(s: Shape) -> List[Shape] = [s, VALUE]", "circle(r: 2)", refuses),
        ("operation o(s: Shape, b: Bool) -> Option[Shape] = some(if b then s else VALUE)", "circle(r: 2)", refuses),
        ("operation o(s: Shape, c: Circle) -> (a: Shape, b: Shape) = (a: s, b: VALUE)", "s", ""),
        ("operation o(s: Shape, c: Circle) -> (a: Shape, b: Shape) = (a: s, b: VALUE)", "c", narrower),
        ("fact known(Holder(s: VALUE))", "circle(r: 1)", ""),
        ("fact known(Holder(s: VALUE))", "circle(r: 2)", refuses),
        ("entity Many(l: List[Shape])\n  fact known(Many(l: [circle(r: 1), VALUE]))", "circle(r: 2)", refuses),
        ("rule r(?s: Shape) :- areShapes([?s, VALUE])", "circle(r: 1)", ""),
        ("rule r(?s: Shape) :- areShapes([?s, VALUE])", "circle(r: 2)", refuses),
        ("rule r(?s: Shape) :- ?l <=> [?s, VALUE], areShapes(?l)", "circle(r: 2)", refuses),
        ("rule r(?s: Shape, ?c: Circle) :- areShapes([?s, VALUE])", "?c", "may leave it out; narrow it"),
    ] {
        let text = text.replace("VALUE", circle);
        let errors = load_errors_of(&shapes(&text));
        match says {
            "" => assert!(errors.is_empty(), "{text}\n{errors:?}"),
            _ => assert_refused_naming(&errors, &[says], &text),
        }
    }
}

/// A FUNCTION AT A FUNCTION TYPE: nothing tests what it gives or takes when it is called, so one
/// that gives a circle is none that gives a `Shape`, and one that takes a `Shape` is none that is
/// given circles; in an operation and in a rule. Fails with the function's own types not read
/// (`function_at_other_sorts`), and with `parts_at` out. CONTROL: one of the types themselves.
#[test]
fn a_function_gives_and_takes_values_of_the_sorts_of_its_position() {
    let sorts = "operation gives(f: (i: Int64) -> Shape) -> Int64 = 1\n  operation takes(f: (c: Circle) -> Int64) -> Int64 = 1\n  \
                 rule given(?f: (i: Int64) -> Shape) :- true\n  rule taken(?f: (c: Circle) -> Int64) :- true\n  \
                 rule turned(?f: (c: Circle) -> Shape) :- true\n  \
                 operation mkCircle(i: Int64) -> Circle = circle(r: i)\n  operation mkShape(i: Int64) -> Shape = circle(r: 1)\n  \
                 operation ofCircle(c: Circle) -> Int64 = 1\n  ";
    for (text, says) in [
        ("operation o() -> Int64 = gives(mkCircle)", "gives a value of a narrower sort"),
        ("operation o() -> Int64 = takes(size)", "one with a parameter of `Shape`"),
        ("operation o() -> Int64 = takes(lambda (s: Shape) -> 1)", "one with a parameter of `Shape`"),
        ("operation o() -> Int64 = gives(lambda i -> circle(r: 2))", "which the `check` of `Shape` refuses"),
        ("rule o(1) :- given(mkCircle)", "gives a value of a narrower sort"),
        ("rule o(1) :- taken(size)", "one with a parameter of `Shape`"),
        ("rule o(1) :- turned(lambda c -> c)", "may leave it out"),
        ("operation o() -> Int64 = gives(mkShape)", ""),
        ("operation o() -> Int64 = gives(lambda i -> circle(r: 1))", ""),
        ("operation o() -> Int64 = takes(ofCircle)", ""),
        ("rule o(1) :- given(mkShape), taken(ofCircle)", ""),
    ] {
        let errors = load_errors_of(&shapes(&format!("{sorts}{text}")));
        match says {
            "" => assert!(errors.is_empty(), "{text}\n{errors:?}"),
            _ => assert_refused_naming(&errors, &[says], text),
        }
    }
}
