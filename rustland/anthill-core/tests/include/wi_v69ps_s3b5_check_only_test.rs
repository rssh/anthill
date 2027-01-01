//! 077 S3b step 5, as proposal 060's rewrite (WI-20261221-KRBX3) leaves it — A COLUMN WITH NO WRITTEN
//! TYPE HAS NO TYPE, AND NOTHING RUNS THERE (060, "The rule", item 6). From step 5 to the rewrite the
//! clause's typing gave such a column a type, and its `check` stood in front of the body.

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
  rule viaColours(?x: Colour) :- colours(?x)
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

/// A HEAD THAT WRITES NO TYPE ANSWERS WHAT ITS GOALS GIVE. `pal` holds the constructors `hr` and `hb`,
/// and `Hue`'s written domain leaves `hb` out: `anyHue(?h) :- pal(?h)` answers both, and `boxed` the
/// box of `hb`. With the type written the rule answers `hr` alone: a typed variable of the head is
/// narrowed after the goal that gives it a value with no type (060 §3).
#[test]
fn a_head_with_no_type_answers_what_its_goals_give() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let definite = |v: &str| (v.to_string(), true, Vec::<String>::new());
    assert_eq!(rows(&mut kb, "s3b5.anyHue", 0), [definite("hr"), definite("hb")]);
    assert_eq!(rows(&mut kb, "s3b5.boxed", 0), [definite("box(v: hb)")]);
    let typed = PROGRAM.replace("rule anyHue(?h) :-", "rule anyHue(?h: Hue) :-");
    let mut kb = crate::common::load_kb_with(&typed);
    assert_eq!(rows(&mut kb, "s3b5.anyHue", 0), [definite("hr")], "the typed twin");
}

/// A VARIABLE IN A CONSTRUCTION GETS ITS VALUES, whether the head writes a type or not: the tail of
/// `openHues(?l) :- ?l <=> cons(head: hr, tail: ?)` is a field at `List[T = Hue]`. The first three
/// answers are the same lists as those of its twin with the type written, each definite.
#[test]
fn a_variable_in_a_construction_gets_its_values() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let open = rows(&mut kb, "s3b5.openHues", 3);
    assert_eq!(open.len(), 3, "{open:?}");
    assert!(open.iter().all(|(_, definite, _)| *definite), "{open:?}");
    assert_eq!(open, rows(&mut kb, "s3b5.openHuesTyped", 3));
}

/// A TYPED VARIABLE THAT A RULE PASSES ON GETS ITS VALUES ONCE: `viaColours(?x: Colour) :- colours(?x)`
/// answers the three colours, each definite.
#[test]
fn a_typed_variable_passed_on_gets_its_values() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let colours: Vec<(String, bool)> =
        rows(&mut kb, "s3b5.viaColours", 5).into_iter().map(|(v, definite, _)| (v, definite)).collect();
    assert_eq!(
        colours,
        [("red".to_string(), true), ("green".to_string(), true), ("blue".to_string(), true)],
    );
}

/// `junk()` is bound to a host function that returns `cons(head: 5, tail: "junk")`, which no
/// `List[T = Int64]` holds. `memX(?x: Int64, ?l)` writes no type on `?l`.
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

/// THE RESULT OF A HOST FUNCTION IS NOT TESTED: the load takes it at the type that the operation
/// declares (proposal 060 §8), so `memX` finds `5` at the head of the junk list, from a query, through a
/// variable and in place. A list of `Int64` is the control.
#[test]
fn a_list_a_host_hands_in_is_not_tested() {
    let mut kb = crate::common::try_load_kb_prepared(HOST, |kb| {
        kb.register_host_fn("s3b5_junk", 0, junk).expect("the registration succeeds");
    })
    .unwrap_or_else(|errors| panic!("a clean load: {errors:?}"));
    assert!(holds(&mut kb, "s3b5j.memX(5, s3b5j.Src.junk())"), "from a query");
    assert!(holds(&mut kb, "s3b5j.viaVar(?n)"), "from a clause, through a variable");
    assert!(holds(&mut kb, "s3b5j.memX(5, [5, 6])"), "the control: a list of `Int64`");
    assert!(holds(&mut kb, "s3b5j.viaRule(?n)"), "from a clause, in place");
}

/// WITH THE DEBUG SWITCH ON, THE PROGRAM STOPS AT THE WRONG RESULT (proposal 060 §3,
/// `KnowledgeBase::set_check_host_results`), and says the operation, the value and the declared type.
/// CONTROL: a goal that calls no host function answers with the switch on.
#[test]
fn the_debug_switch_stops_at_a_wrong_result_of_a_host() {
    let mut kb = crate::common::try_load_kb_prepared(HOST, |kb| {
        kb.register_host_fn("s3b5_junk", 0, junk).expect("the registration succeeds");
    })
    .unwrap_or_else(|errors| panic!("a clean load: {errors:?}"));
    kb.set_check_host_results(true);
    assert!(holds(&mut kb, "s3b5j.memX(5, [5, 6])"), "the control");
    let stopped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        holds(&mut kb, "s3b5j.viaRule(?n)");
    }))
    .expect_err("the program stops");
    let said = stopped.downcast_ref::<String>().expect("a message");
    assert!(
        said.contains("the host function of `s3b5j.Src.junk` returned `cons(head: 5, tail: \"junk\")`")
            && said.contains("no value of its declared result `List[T = Int64]`"),
        "{said}"
    );
}
