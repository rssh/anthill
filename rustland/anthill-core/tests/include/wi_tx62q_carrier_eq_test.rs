//! WI-20261201-TX62Q — whether a carrier's own `eq` is defined is asked at load once, by the
//! declaration check (`check_operations_have_a_definition`, WI-20260909-M8QWJ). WI-650's
//! comparison check (`check_eq_override_backing`, `TypeError::EqOverrideUnbacked`) is gone,
//! and the equality derivation's reading of the same predicate (`eq_derive`'s `unbacked_eq`)
//! with it. That check was written for `Map`, whose `eq` WI-20261129-ZY2BQ wrote in its
//! provision; it asked "is this `eq` defined" with a rule of its own — a body, or a clause
//! whose head is two variables and which is not a fact — and so:
//!
//!   * reported a carrier with constructors and an undefined `eq` TWICE, beside the
//!     declaration check (`map_eq_error_test::a_carriers_unimplemented_eq_is_refused`);
//!   * REFUSED an `eq` written by cases (`rule eq(bag(?n), bag(?n)) :- true`), which is
//!     what the declaration check's own refusal tells the author to write
//!     (`an_eq_written_by_cases_loads_and_decides`);
//!   * gave no derived equality to a composite holding such a carrier
//!     (`a_composite_holding_it_derives_its_equality`);
//!   * and refused at load a comparison over a carrier that may be provided, provides
//!     `PartialEq` itself, leaves its `eq` undefined and has no provider, whose `eq` the
//!     declaration check leaves to providers. Two kinds of sort have that shape. One whose
//!     values the HOST makes — `Map` itself before ZY2BQ, `Function`, the scalars, tuples — has
//!     values no provider's `eq` compares, so nothing can supply its `eq`: the declaration
//!     check now refuses it there (`UnprovidableOwner::HostValued`,
//!     `a_host_valued_carriers_undefined_eq_is_refused_at_its_declaration`). Of any other,
//!     nothing makes a value: no constructor, and a host operation's result at it is refused
//!     when it is returned, for want of a provider to pair it with (proposal 073 §2). That
//!     program now loads, and its run stops loudly there
//!     (`a_carrier_nothing_makes_loads_and_its_run_stops_at_the_value`).
//!
//! BACKED OUT, MEASURED (a temporary binary over this file and `map_eq_error_test`, with
//! `wi_zy2bq_map_equality_test` and `wi625_sld_eval_bridge_test` on 2026-12-02):
//!   * the whole change (the sources at 426c6f71e; 2026-12-02): all four rows fail — the
//!     by-cases program and the program nothing makes a value for at load with "`Eq`
//!     override declared but unimplemented", the composite with "`Holder` provides no
//!     `PartialEq`" (the derivation gave it none), and the library with `Map`'s old `eq`
//!     loading clean — and `map_eq_error_test::a_carriers_unimplemented_eq_is_refused`
//!     with two reports; the other rows pass;
//!   * the `HostValued` leg alone removed (2026-12-02):
//!     `a_host_valued_carriers_undefined_eq_is_refused_at_its_declaration` fails, the library
//!     loading clean; the others pass;
//!   * that leg asking of the dispatch keys (`is_eq_dispatch_target`) instead of the carrier's
//!     `eq` member (`host_valued_carrier_of_eq`; 2026-12-02): the same row fails at
//!     `Function`, whose rewritten library loads clean, `Map` (keyed by `put` and `empty`)
//!     still refused; the others pass;
//!   * `NamedTuple` out of the host carriers (2026-12-02): the same row fails at the tuple's
//!     `eq`, whose rewritten library loads clean;
//!   * the provision check not leaving a host carrier's `eq` to the declaration check
//!     (`defined_by_simp_alone`; 2026-12-02): the same row fails at `Map` defined by a
//!     `@[simp]` equation, reported twice — at its declaration and as the provision's member;
//!   * the host carrier's own wording replaced by the carrier-`eq` one (2026-12-02): the same
//!     row fails at `Map`;
//!   * the check alone removed, the derivation still reading `unbacked_eq` (2026-12-01):
//!     `a_composite_holding_it_derives_its_equality` fails, as above; the others pass.

use anthill_core::eval::{EvalError, HostValue, Interpreter, Value};
use anthill_core::kb::resolve::ResolveConfig;

use crate::common::{interp_for, query_goals};

/// How many answers the goal has: `(definite, all)` — a residual is an answer that is not
/// definite, a comparison left undecided.
fn answers(interp: &mut Interpreter, goal: &str) -> (usize, usize) {
    let kb = interp.kb_mut();
    let goals = query_goals(kb, &[goal]);
    let all = kb.resolve_typed(&goals, &ResolveConfig::default());
    (all.iter().filter(|s| s.is_definite()).count(), all.len())
}

fn call_bool(interp: &mut Interpreter, op: &str) -> bool {
    match interp.call(op, &[]).map(|h| h.value) {
        Ok(Value::Bool(b)) => b,
        other => panic!("`{op}` answers a Bool, got {other:?}"),
    }
}

const BY_CASES: &str = r#"
namespace tx62q.cases
  import anthill.prelude.{Bool, Int64, PartialEq, Eq}
  sort Bag
    entity bag(n: Int64)
    provides PartialEq[T = Self]
    provides Eq[T = Self]
    operation eq(a: Self, b: Self) -> Bool
    rule eq(bag(?n), bag(?n)) :- true
  end
  sort Drv
    import anthill.prelude.PartialEq.{eq, neq}
    operation same(a: Bag, b: Bag) -> Bool = eq(a, b)
    operation yes() -> Bool = same(bag(1), bag(1))
    operation no() -> Bool = same(bag(1), bag(2))
    rule equal() :- eq(bag(1), bag(1))
    rule unequal() :- eq(bag(1), bag(2))
    rule differ() :- neq(bag(1), bag(2))
  end
end
"#;

/// An `eq` defined by cases, as `OperationWithoutDefinition` advises: it loads, and decides in
/// a rule body (`eq`, `neq`) and in an operation body.
#[test]
fn an_eq_written_by_cases_loads_and_decides() {
    let mut interp = interp_for(BY_CASES);
    assert_eq!(answers(&mut interp, "tx62q.cases.Drv.equal()"), (1, 1), "`bag(1)` equals itself by the case");
    assert_eq!(
        answers(&mut interp, "tx62q.cases.Drv.unequal()"),
        (0, 0),
        "no case equates `bag(1)` and `bag(2)`: decided false, not left undecided"
    );
    assert_eq!(answers(&mut interp, "tx62q.cases.Drv.differ()"), (1, 1));
    assert!(call_bool(&mut interp, "tx62q.cases.Drv.yes"));
    assert!(!call_bool(&mut interp, "tx62q.cases.Drv.no"));
}

/// A composite with a field of that carrier is given the derived equality, which compares the
/// field through the carrier's `eq`.
#[test]
fn a_composite_holding_it_derives_its_equality() {
    let src = r#"
namespace tx62q.held
  import anthill.prelude.{Bool, Int64, PartialEq, Eq}
  sort Bag
    entity bag(n: Int64)
    provides PartialEq[T = Self]
    provides Eq[T = Self]
    operation eq(a: Self, b: Self) -> Bool
    rule eq(bag(?n), bag(?n)) :- true
  end
  sort Holder
    entity holder(b: Bag)
  end
  sort Drv
    import anthill.prelude.PartialEq.{eq}
    operation yes() -> Bool = eq(holder(bag(1)), holder(bag(1)))
    operation no() -> Bool = eq(holder(bag(1)), holder(bag(2)))
  end
end
"#;
    let mut interp = interp_for(src);
    assert!(call_bool(&mut interp, "tx62q.held.Drv.yes"));
    assert!(!call_bool(&mut interp, "tx62q.held.Drv.no"));
}

/// The embedder's function that answers at `Opaque`: an `Int64`, which no provider of
/// `Opaque` pairs with it.
fn make_opaque(_interp: &mut Interpreter, args: &[Value]) -> Result<Value, EvalError> {
    match args {
        [Value::Int(n)] => Ok(Value::Int(*n)),
        other => Err(EvalError::Internal(format!("tx62q_make_opaque: expected one Int, got {other:?}"))),
    }
}

/// A carrier that may be provided (no constructors), provides `PartialEq` itself and leaves
/// its `eq` undefined, with no provider. Nothing refuses it at load — no declaration judges a
/// member a provider could supply, and the comparison check that did is gone. Nothing makes a
/// value of it either: the host operation answering at it is refused at its result, so the
/// run stops there, loudly, and the undefined `eq` is never reached.
#[test]
fn a_carrier_nothing_makes_loads_and_its_run_stops_at_the_value() {
    let src = r#"
namespace tx62q.opaque
  sort Opaque
    import anthill.prelude.{Bool, Int64, PartialEq}
    provides PartialEq[T = Self]
    operation eq(a: Self, b: Self) -> Bool
    operation make(n: Int64) -> Self @[host_implemented]
  end
  provides Opaque language rust
    artifact "nowhere.rs"
    operation_map { make: "tx62q_make_opaque" }
  end
  sort Drv
    import anthill.prelude.{Bool, Int64}
    import anthill.prelude.PartialEq.{eq}
    import tx62q.opaque.Opaque
    operation same(n: Int64) -> Bool = eq(Opaque.make(n), Opaque.make(n))
  end
end
"#;
    // NOT THE RECIPE, BY NAME: the embedder's function is registered before the load, which
    // takes the load off the shared base (`wi_rah0z_one_recipe_test`'s PINNED).
    let kb = crate::common::try_load_kb_prepared(src, |kb| {
        kb.register_host_fn("tx62q_make_opaque", 1, make_opaque)
            .expect("the embedder registration itself must succeed");
    })
    .unwrap_or_else(|errs| panic!("expected a clean load; got: {errs:#?}"));
    let mut interp = Interpreter::new(kb);
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    let got = interp
        .call("tx62q.opaque.Drv.same", &HostValue::all(&[Value::Int(1)]))
        .map(|h| h.value);
    assert!(
        matches!(&got, Err(EvalError::Internal(why))
                 if why.contains("the result of host `tx62q.opaque.Opaque.make`")
                     && why.contains("no impl provides tx62q.opaque.Opaque")),
        "nothing provides `Opaque`, so the host's answer at it is no value of it — refused \
         where it is returned, before any comparison; got {got:?}"
    );
}

/// `map.anthill`'s provision of `Map`'s equality, and what stood in its place before
/// WI-20261129-ZY2BQ: a provision at `Self` and an own `eq` nothing defines.
const MAP_PROVISION: &str = "  provides PartialEq[T = Map[K = K, V = V]] :- PartialEq[T = V] where
    operation eq(a: Map[K = K, V = V], b: Map[K = K, V = V]) -> Bool =
      if PartialEq.eq(size(a), size(b)) then entriesIn(entries(a), b) else false
  end
  provides Eq[T = Map[K = K, V = V]] :- Eq[T = V]
";
const MAP_PROVISION_BEFORE_ZY2BQ: &str = "  provides PartialEq[T = Self]
  provides Eq[T = Self]
  operation eq(a: Self, b: Self) -> Bool
";
/// The same, with a `@[simp]` equation as the `eq`'s only definition.
const MAP_PROVISION_BY_AN_EQUATION: &str = "  provides PartialEq[T = Self]
  provides Eq[T = Self]
  operation eq(a: Self, b: Self) -> Bool
  rule eq(?a, ?b) <=> false @[simp]
";

/// The end of `function.anthill`'s `Function`: a host carrier with no constructor and no
/// operation returning it, so its values key no `eq` dispatch.
const FUNCTION_END: &str = "  operation apply(f: Function[A, B, E], x: A) -> B effects E
end";
const FUNCTION_WITH_AN_UNDEFINED_EQ: &str = "  operation apply(f: Function[A, B, E], x: A) -> B effects E
  provides PartialEq[T = Self]
  operation eq(a: Self, b: Self) -> Bool
end";

/// `NamedTuple`'s `eq`, the host's, as the library declares and binds it.
const TUPLE_EQ_CLAIMED: &str =
    "  operation namedTupleEq(a: NamedTuple, b: NamedTuple) -> Bool @[host_implemented]";
const TUPLE_EQ_UNCLAIMED: &str = "  operation namedTupleEq(a: NamedTuple, b: NamedTuple) -> Bool";
const TUPLE_EQ_MAPPED: &str = "      namedTupleEq: \"named_tuple_eq\",\n";

/// The library's own load — ONE call over its files, each `(from, to)` replacing `from` in
/// the one file that holds it — and its refusals.
fn library_errors(rewrites: &[(&str, &str)]) -> Vec<String> {
    // NOT THE RECIPE, BY NAME: the subject is a refusal inside the library, which a later
    // load cannot reach (a program may not write a stdlib sort's equality, §8.3). So the
    // library is loaded as its own files are, in one call (`wi_rah0z_one_recipe_test`'s
    // PINNED).
    let library = crate::common::stdlib_parsed();
    let mut rewritten: Vec<(usize, anthill_core::parse::ir::ParsedFile)> = Vec::new();
    for &(from, to) in rewrites {
        // Found by its text: the parsed files keep no path. Exactly one, holding it once.
        let holding: Vec<usize> = (0..library.len()).filter(|&i| library[i].source.contains(from)).collect();
        let [at] = holding[..] else {
            panic!("one library file holds the text to replace; got {holding:?}:\n{from}")
        };
        assert_eq!(library[at].source.matches(from).count(), 1);
        assert!(rewritten.iter().all(|(i, _)| *i != at), "one rewrite per file");
        let file = anthill_core::parse::parse(&library[at].source.replace(from, to))
            .expect("parse the rewritten library file");
        rewritten.push((at, file));
    }
    let mut files = library;
    for (at, file) in &rewritten {
        files[*at] = file;
    }
    let mut kb = anthill_core::kb::KnowledgeBase::new();
    match anthill_core::kb::load::load_all(&mut kb, &files, &anthill_core::kb::load::NullResolver) {
        Ok(_) => Vec::new(),
        Err(errs) => errs.iter().map(|e| e.to_string()).collect(),
    }
}

/// The one refusal of `op`, a host carrier's own `eq` left undefined, at its declaration —
/// in the host carrier's wording, which offers no cases.
fn refused_once_as_host_valued(errs: &[String], op: &str) -> bool {
    matches!(errs, [e] if e.contains(&format!("operation `{op}` has no definition"))
        && e.contains("whose values the host makes")
        && !e.contains("by cases"))
}

/// A sort whose values the host makes, with an `eq` of its own nothing defines, is refused at
/// that `eq`'s declaration, ONCE: no provider's `eq` compares the host's values, so nothing
/// can supply it, and the repair offered is a body or a host function — no pattern names a
/// host value, so cases cannot be written. Four library rewrites:
///   * `Map` before WI-20261129-ZY2BQ;
///   * the same with a `@[simp]` equation as its only definition, which the provision check
///     would refuse a second time if it did not leave this `eq` to the declaration's;
///   * `Function`, whose values key no `eq` dispatch (no constructor, no operation returning
///     it), so the refusal asks of the carrier's `eq` member and not of the dispatch keys;
///   * `NamedTuple`'s `namedTupleEq`, the member its provision binds as its `eq`, with its
///     claim and its mapping taken away.
/// The library as it is loads clean in the same one-call load (the control; passes either way
/// by design).
#[test]
fn a_host_valued_carriers_undefined_eq_is_refused_at_its_declaration() {
    let errs = library_errors(&[]);
    assert!(errs.is_empty(), "the library as it is must load in one call: {errs:#?}");
    let errs = library_errors(&[(MAP_PROVISION, MAP_PROVISION_BEFORE_ZY2BQ)]);
    assert!(refused_once_as_host_valued(&errs, "anthill.prelude.Map.eq"), "{errs:#?}");
    let errs = library_errors(&[(MAP_PROVISION, MAP_PROVISION_BY_AN_EQUATION)]);
    assert!(refused_once_as_host_valued(&errs, "anthill.prelude.Map.eq"), "{errs:#?}");
    let errs = library_errors(&[(FUNCTION_END, FUNCTION_WITH_AN_UNDEFINED_EQ)]);
    assert!(refused_once_as_host_valued(&errs, "anthill.prelude.Function.eq"), "{errs:#?}");
    let errs = library_errors(&[(TUPLE_EQ_CLAIMED, TUPLE_EQ_UNCLAIMED), (TUPLE_EQ_MAPPED, "")]);
    assert!(refused_once_as_host_valued(&errs, "anthill.prelude.NamedTuple.namedTupleEq"), "{errs:#?}");
}
