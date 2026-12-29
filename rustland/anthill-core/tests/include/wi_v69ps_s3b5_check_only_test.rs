//! 077 S3b step 5 (proposal 077 §9; WI-20261127-V69PS) — A COLUMN THAT CHECKS AND DOES NOT
//! GENERATE (YFD7F's S4). A head column the clause writes no type on, and its typing types at a
//! sort with constructors and no variable, is CHECK-ONLY: its type's `check` stands in front of
//! the body, and nothing fills it. The check waits until the body binds the value (decided with
//! the user 2026-12-11, "W"), so a clause answers no value its column's type refuses, and a value
//! handed in is checked where it enters.
//!
//! The back-outs, temporary switches, are measured in `docs/design/077-s3b-check-member.md`
//! ("S3b.5 — back-outs"): [C] no check-only column, as before step 5; [N] the check dropped at an
//! unbound argument; [G] a check-only column filled as well, its guard and its fill beside the
//! check; [E] a check-only column's type established for every callee column, one with a fill
//! too.

use anthill_core::eval::value::Value;
use anthill_core::eval::{EvalError, Interpreter};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term::{Term, Var};
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::print::TermPrinter;
use smallvec::SmallVec;

/// `Hue`'s written domain lists `hr` and `hg`, and `pal` holds `hr` and `hb`. `Colour`'s domain is
/// derived: its three constructors.
const PROGRAM: &str = "
namespace s3b5
  import anthill.prelude.{List, Int64}
  import anthill.prelude.List.{cons, nil}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Hue
    entity hr
    entity hg
    entity hb
    provides SortDomainFill[T = Hue] where
      rule fill(hr) :- true
      rule fill(hg) :- true
    end
  end
  import s3b5.Hue.{hr, hg, hb}
  sort Box[T]
    entity box(v: T)
  end
  import s3b5.Box.{box}
  sort Colour
    entity red
    entity green
    entity blue
  end
  import s3b5.Colour.{red, green, blue}
  fact pal(hr)
  fact pal(hb)
  rule anyHue(?h) :- pal(?h)
  rule boxed(?b) :- ?b <=> box(v: hb)
  rule openHues(?l) :- ?l <=> cons(head: hr, tail: ?)
  rule openHuesTyped(?l: List[T = Hue]) :- ?l <=> cons(head: hr, tail: ?)
  rule colours(?x: Colour) :- true
  rule viaColours(?x) :- colours(?x)
end
";

/// Each answer of the unary relation `qn` asked with an unbound argument, at most `max` (`0`: all
/// of them): its value as printed, whether it is definite, and the goals it still waits on, as
/// printed.
fn rows(kb: &mut KnowledgeBase, qn: &str, max: usize) -> Vec<(String, bool, Vec<String>)> {
    let sym = kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("`{qn}` resolves"));
    let r = kb.intern("r");
    let vid = kb.fresh_var(r);
    let var = kb.alloc(Term::Var(Var::Global(vid)));
    let goal = kb.alloc(Term::Fn {
        functor: sym,
        pos_args: SmallVec::from_elem(var, 1),
        named_args: SmallVec::new(),
    });
    let config = ResolveConfig {
        max_solutions: max,
        ..ResolveConfig::default()
    };
    let sols = kb
        .resolve(&[goal], &config)
        .unwrap_or_else(|refused| panic!("`{qn}(?r)` is refused: {refused}"));
    sols.iter()
        .map(|sol| {
            let v = kb.answer_binding(vid, &sol.subst).unwrap_or_else(|| kb.reify(var, &sol.subst));
            let printer = TermPrinter::new(kb);
            let residual = sol.residual.iter().map(|g| printer.print_value(g)).collect();
            (crate::common::show_value(kb, &v), sol.is_definite(), residual)
        })
        .collect()
}

/// Does the query `pattern` hold, definitely?
fn holds(kb: &mut KnowledgeBase, pattern: &str) -> bool {
    let goal = crate::common::query_pattern_term(kb, pattern);
    kb.resolve_typed(&goal, &ResolveConfig::default()).iter().any(|s| s.is_definite())
}

/// A CLAUSE ANSWERS NO VALUE ITS COLUMN'S TYPE REFUSES. `anyHue(?h) :- pal(?h)` writes no type,
/// and its typing types `?h` at `Hue`, whose written domain lists `hr` and `hg`. `pal` holds the
/// constructors `hr` and `hb` (the control), and `anyHue(?h)` answers `hr` alone: the check waits
/// on `?h` until `pal` binds it, and refuses `hb`. Handed `hb` it refuses it, and `hr` holds.
/// `boxed(?b) :- ?b <=> box(v: hb)` types `?b` at `Box[T = Hue]` and answers nothing.
///
/// FAILS under [C] (`anyHue(?h)` answers `hb` too, `anyHue(hb)` holds, and `boxed(?b)` answers
/// `box(v: hb)`) and under [N] (`anyHue(?h)` and `boxed(?b)` answer as under [C]).
#[test]
fn a_clause_answers_no_value_its_columns_type_refuses() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let held: Vec<String> = crate::common::definite_unary(&mut kb, "s3b5.pal")
        .iter()
        .map(|v| crate::common::constructor_qn(&kb, v))
        .collect();
    assert_eq!(held, ["s3b5.Hue.hr", "s3b5.Hue.hb"], "the control: `pal` holds both constructors");
    assert_eq!(rows(&mut kb, "s3b5.anyHue", 0), [("hr".to_string(), true, Vec::<String>::new())]);
    assert!(!holds(&mut kb, "s3b5.anyHue(s3b5.Hue.hb)"), "handed `hb`, the check refuses it");
    assert!(holds(&mut kb, "s3b5.anyHue(s3b5.Hue.hr)"), "handed `hr`, it holds");
    assert_eq!(rows(&mut kb, "s3b5.boxed", 0), []);
}

/// A CHECK-ONLY COLUMN GENERATES NOTHING. `openHues(?l) :- ?l <=> cons(head: hr, tail: ?)` types
/// `?l` at `List[T = Hue]` and answers once: the list with its tail open, and the check waiting
/// on the tail. Its twin with the type written, `openHuesTyped(?l: List[T = Hue])`, fills the
/// tail: its first three answers are lists, each definite.
///
/// FAILS under [G] (`openHues` fills the tail as its twin does), and under [C] and [N] (its one
/// answer is definite: nothing checks the tail). The twin's answers pass either way.
#[test]
fn a_check_only_column_generates_nothing() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let open = rows(&mut kb, "s3b5.openHues", 5);
    assert_eq!(open.len(), 1, "one answer, the tail open: {open:?}");
    let (value, definite, residual) = &open[0];
    assert_eq!(value, "cons(head: hr, tail: ?_)");
    assert!(!definite, "the check waits on the tail: {residual:?}");
    let typed = rows(&mut kb, "s3b5.openHuesTyped", 3);
    assert_eq!(typed.len(), 3, "{typed:?}");
    assert!(typed.iter().all(|(_, definite, _)| *definite), "{typed:?}");
}

/// A CHECK-ONLY CALLER IS NO EVIDENCE FOR A CALLEE THAT FILLS. `viaColours(?x) :- colours(?x)`
/// types `?x` at `Colour`, a check-only column, and `colours(?x: Colour)` fills its own. Trusted,
/// the call would drop `colours`' fill, and `viaColours` has no fill to generate the value: so the
/// call is not trusted, and `viaColours` answers the three colours, each definite. A check-only
/// callee does trust a check-only caller: it drops only its check, which the caller's covers
/// (YFD7F's `a_list_column_the_clause_does_not_type_is_linear`, quadratic where it does not).
///
/// FAILS under [E]: one answer, `?_`, waiting on `viaColours`' check.
#[test]
fn a_check_only_caller_is_no_evidence_for_a_callee_that_fills() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let colours: Vec<(String, bool)> =
        rows(&mut kb, "s3b5.viaColours", 5).into_iter().map(|(v, definite, _)| (v, definite)).collect();
    assert_eq!(
        colours,
        [("red".to_string(), true), ("green".to_string(), true), ("blue".to_string(), true)],
    );
}

/// Row 1 of proposal 077 §9: `junk()` is bound to a host function that returns
/// `cons(head: 5, tail: "junk")`, which no `List[T = Int64]` holds. `memX(?x: Int64, ?l)` writes no
/// type on `?l`, and its typing types it at `List[T = Int64]`.
const HOST: &str = "
namespace s3b5j
  import anthill.prelude.{Int64, List}
  import anthill.prelude.List.{cons, nil}
  sort Src
    operation junk() -> List[T = Int64] @[host_implemented]
  end
  provides Src language rust
    artifact \"nowhere.rs\"
    operation_map { junk: \"s3b5_junk\" }
  end
  rule memX(?x: Int64, ?l) :- (?l <=> cons(head: ?x, tail: ?)) | (?l <=> cons(head: ?, tail: ?t), memX(?x, ?t))
  rule viaVar(?n) :- ?l <=> Src.junk(), memX(5, ?l), ?n <=> 1
  rule viaRule(?n) :- memX(5, Src.junk()), ?n <=> 1
end
";

/// The host function `junk()` is bound to: a list whose tail is a string.
fn junk(interp: &mut Interpreter, _args: &[Value]) -> Result<Value, EvalError> {
    let kb = interp.kb_mut();
    let cons = kb.resolve_symbol("anthill.prelude.List.cons");
    let (head, tail) = (kb.intern("head"), kb.intern("tail"));
    Ok(kb.fn_value(cons, vec![], vec![(head, Value::Int(5)), (tail, Value::Str("junk".into()))]))
}

/// ROW 1'S JUNK LIST, HANDED IN BY A HOST, IS REFUSED WHERE IT ENTERS (proposal 077 §9). Asked of
/// the list `junk()` returns, `memX(5, ?l)` answers nothing, from a query and from a clause that
/// binds the list to a variable first: its check walks the tail, a string. A list of `Int64` is a
/// member (the control). A clause that writes the call as `memX`'s argument, `viaRule`, is
/// trusted (077 S3b step 3: a call with no variable, of an operation with no type parameter that
/// declares no effect, whose declared type is the column's), and the junk passes there: pinned as
/// it is.
///
/// FAILS under [C]: `memX` finds `5` at the junk list's head, from the query and from `viaVar`.
#[test]
fn a_list_a_host_hands_in_is_checked_where_it_enters() {
    let mut kb = crate::common::try_load_kb_prepared(HOST, |kb| {
        kb.register_host_fn("s3b5_junk", 0, junk).expect("the registration succeeds");
    })
    .unwrap_or_else(|errors| panic!("a clean load: {errors:?}"));
    assert!(!holds(&mut kb, "s3b5j.memX(5, s3b5j.Src.junk())"), "from a query");
    assert!(!holds(&mut kb, "s3b5j.viaVar(?n)"), "from a clause, through a variable");
    assert!(holds(&mut kb, "s3b5j.memX(5, [5, 6])"), "the control: a list of `Int64`");
    assert!(holds(&mut kb, "s3b5j.viaRule(?n)"), "a trusted call: the junk passes");
}
