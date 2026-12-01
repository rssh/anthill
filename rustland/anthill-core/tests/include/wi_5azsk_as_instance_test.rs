//! WI-20261129-5AZSK — `term_ser::as_instance`: a value as it is held at its type, every place
//! in it typed by a sort with abstract values (proposal 073 §2) holding its provider's value
//! paired with the provider's dictionary there, `Instance(dict, value)`, on the carrier-neutral
//! side. Before it, a caller that builds its values as `Value`s (anthill-traces' generator) had
//! no public way to make the pair: the decoder paired through
//! `typing::instance_dictionary_of_read_value`, `pub(crate)`, and a call at the abstract sort
//! refuses the plain value ("holds no instance", measured through anthill-traces' test binary on
//! 70f12d945).
//!
//! The value is walked at its type as the decoder walks a JSON value, each place paired by the
//! decoder's own step, so each row holds the result to the term `decode_value` reads for the same
//! value's spelling (by hash-consed identity, once lowered), and, where an operation reads it, to
//! a call. Where the two part by design — a provider's own parameter read from its value, a pair
//! given kept as it was made — the row says so. The back-outs were MEASURED one at a time and are
//! said at the rows.
use std::rc::Rc;

use anthill_core::eval::{HostValue, Interpreter, Value};
use anthill_core::intern::Symbol;
use anthill_core::kb::term::{TermId, Var};
use anthill_core::kb::term_view::{views_structurally_equal, TermView};
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::term_ser::{self, CodecOptions, ValueError, ValueProblem};

use crate::common::interp_for;

const SRC: &str = r#"
namespace test.io
  import anthill.prelude.{List, Int64, String, Option, Map, Stream}
  import anthill.prelude.Option.{some, none}

  sort Sp
    operation size(s: Sp) -> Int64
  end
  sort Car
    entity car(n: Int64)
    provides Sp
    operation size(c: Car) -> Int64 = 40
  end
  sort Van
    entity van(n: Int64)
    provides Sp
    operation size(c: Van) -> Int64 = 2
  end
  entity Fleet(xs: List[T = Sp])
  operation fleet() -> Fleet = Fleet(xs: [car(n: 1), van(n: 2)])
  operation total(xs: List[T = Sp]) -> Int64 = List.foldLeft(xs, 0, lambda (acc, c) -> acc + Sp.size(c))
  operation fleetTotal(f: Fleet) -> Int64 = total(f.xs)
  operation one(x: Sp) -> Int64 = Sp.size(x)

  -- A provider whose own field is at a sort with abstract values.
  sort Sp2
    operation size2(s: Sp2) -> Int64
  end
  sort Garage
    entity garage(c: Sp)
    provides Sp2
    operation size2(g: Garage) -> Int64 = Sp.size(g.c)
  end
  operation two(x: Sp2) -> Int64 = Sp2.size2(x)

  -- Places under an option, a tuple and a map.
  entity Slot(o: Option[T = Sp], t: (a: Sp, n: Int64))
  operation slotSize(s: Slot) -> Int64 =
    match s.o
      case some(x) -> Sp.size(x) + Sp.size(s.t.a)
      case none() -> Sp.size(s.t.a)
  entity Lot(m: Map[K = String, V = Sp])
  operation holding(c: Sp) -> Map[K = String, V = Sp] = Map.put(Map.empty(), "a", c)
  operation lot() -> Lot = Lot(m: holding(car(n: 1)))
  operation lotSize(l: Lot) -> Int64 =
    match Map.get(l.m, "a")
      case some(c) -> Sp.size(c)
      case none() -> 0
  -- A running map of a type its argument fixes, holding the value as it is given.
  operation holdingAny[V](c: V) -> Map[K = String, V = V] = Map.put(Map.empty(), "a", c)

  -- A spec two providers provide at two applications.
  sort Sk
    sort T = ?
    operation k(s: Sk) -> Int64
  end
  sort Cart
    entity cart(n: Int64)
    provides Sk[T = Int64]
    operation k(c: Cart) -> Int64 = 3
  end
  sort Bike
    entity bike(n: Int64)
    provides Sk[T = String]
    operation k(b: Bike) -> Int64 = 5
  end

  -- A provider whose field is typed in a parameter of its own that nothing binds at the spec.
  sort Sq
    operation q(s: Sq) -> Int64
  end
  sort Bin
    sort V = ?
    entity bin(v: V)
    provides Sq
    operation q(b: Bin) -> Int64 = 7
  end
  operation qq(x: Sq) -> Int64 = Sq.q(x)

  -- A provider of the stdlib's Stream, at the place's element type.
  operation firstSize(s: Stream[T = Sp, E = {}]) -> Int64 =
    match Stream.headOption(s)
      case some(h) -> Sp.size(h)
      case none() -> 0
  entity Holder(s: Stream[T = Int64])
  operation held() -> Holder = Holder(s: [])

  -- A sort of constructors without fields.
  sort Color
    entity red
    entity blue
  end

  -- A provider whose requirement has two rival answers, chosen by its maker through a named slot.
  sort Show3
    sort T = ?
    operation sh(x: T) -> Int64
  end
  sort ShA
    provides Show3[T = Int64, sh = ShA.s]
    operation s(x: Int64) -> Int64 = 1
  end
  sort ShB
    provides Show3[T = Int64, sh = ShB.s]
    operation s(x: Int64) -> Int64 = 2
  end
  sort Bx3
    requires O: Show3[T = Int64]
    entity bx3(n: Int64)
    provides Sp
    operation size(b: Bx3) -> Int64 = Show3.sh(b.n)
  end
  operation chosen() -> Sp = bx3[O = ShA](n: 1)

  -- A provider whose free parameter a body fixes at a sort with abstract values.
  operation binOf(x: Sp) -> Sq = bin(v: x)

  -- Fields given by name and by position.
  entity Pt(x: Sp, n: Int64)
end
"#;

fn interp() -> Interpreter {
    interp_for(SRC)
}

fn sym(kb: &KnowledgeBase, name: &str) -> Symbol {
    kb.try_resolve_symbol(name).unwrap_or_else(|| panic!("`{name}` resolves")).plain()
}

fn ty(kb: &mut KnowledgeBase, text: &str) -> TermId {
    term_ser::type_from_text(kb, text).unwrap_or_else(|e| panic!("`{text}`: {e}"))
}

fn json(text: &str) -> serde_json::Value {
    serde_json::from_str(text).unwrap_or_else(|e| panic!("`{text}`: {e}"))
}

fn decode(kb: &mut KnowledgeBase, text: &str, at: &impl TermView) -> TermId {
    term_ser::decode_value(kb, &json(text), at, CodecOptions::default()).unwrap_or_else(|e| panic!("`{text}`: {e}"))
}

fn decode_err(kb: &mut KnowledgeBase, text: &str, at: &impl TermView) -> ValueError {
    term_ser::decode_value(kb, &json(text), at, CodecOptions::default()).expect_err(text)
}

fn held(kb: &mut KnowledgeBase, value: &Value, at: &impl TermView) -> Value {
    term_ser::as_instance(kb, value, at).unwrap_or_else(|e| panic!("{e}"))
}

fn lowered(kb: &mut KnowledgeBase, value: &Value) -> TermId {
    kb.alloc_from_value(value).expect("the value lowers")
}

fn entity(functor: Symbol, named: Vec<(Symbol, Value)>) -> Value {
    Value::Entity {
        functor,
        pos: Rc::from(Vec::new()),
        named: Rc::from(named),
    }
}

/// Is `b` the very value `a` is — the same entity, not an equal one rebuilt? A value nothing in
/// which changes comes back as it is.
fn the_very(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Entity { named: x, .. }, Value::Entity { named: y, .. }) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

/// `ctor(field: value)` as the interpreter builds a value: an entity, its one field named.
fn one_field(kb: &KnowledgeBase, ctor: &str, value: Value) -> Value {
    let functor = sym(kb, ctor);
    let field = kb.entity_field_names(functor).expect("declared fields")[0];
    entity(functor, vec![(field, value)])
}

fn car(kb: &KnowledgeBase, n: i64) -> Value {
    one_field(kb, "test.io.Car.car", Value::Int(n))
}

fn van(kb: &KnowledgeBase, n: i64) -> Value {
    one_field(kb, "test.io.Van.van", Value::Int(n))
}

/// `[a, b, …]` as `cons` / `nil` entities, each `cons` by its fields' names.
fn list(kb: &KnowledgeBase, items: Vec<Value>) -> Value {
    let cons = sym(kb, "anthill.prelude.List.cons");
    let nil = sym(kb, "anthill.prelude.List.nil");
    let fields = kb.entity_field_names(cons).expect("cons's fields").to_vec();
    let (head, tail) = (fields[0], fields[1]);
    items
        .into_iter()
        .rev()
        .fold(entity(nil, vec![]), |rest, item| entity(cons, vec![(head, item), (tail, rest)]))
}

fn call(interp: &mut Interpreter, op: &str, args: &[HostValue]) -> i64 {
    let answer = interp.call(op, args).unwrap_or_else(|e| panic!("`{op}` runs: {e:?}"));
    answer.value.literal_int64(interp.kb()).unwrap_or_else(|| panic!("`{op}` answers an Int64"))
}

/// `car(n: 1)` and `van(n: 2)`, built as `Value`s, are held at `Sp` as the decoder reads the same
/// values: lowered, each pair is the very term `decode_value` reads from `{"car": {"n": 1}}`
/// (`{"van": {"n": 2}}`), and a call of `one` at `Sp` takes it and answers its provider's `size`.
/// A provider's value given as a term pairs the same. The control: the plain value, which the
/// call refuses.
///
/// FAILS when backed out (measured, one at a time): `as_instance` answering the value as given,
/// unpaired (at the decoder's pair); the two components swapped in the one pairing, the decoder's
/// with it (at the call, "holds no instance"; and `wi_scpw9`'s three spec-value rows). Passes by
/// design under `as_instance` pairing its outermost value only: these values hold no place inside to pair.
#[test]
fn a_providers_value_is_paired_as_the_decoder_pairs_it() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let sp = ty(kb, "test.io.Sp");
    for (n, json, size) in [(1, r#"{"car": {"n": 1}}"#, 40), (2, r#"{"van": {"n": 2}}"#, 2)] {
        let kb = interp.kb_mut();
        let value = if n == 1 { car(kb, n) } else { van(kb, n) };
        let pair = held(kb, &value, &sp);
        let read = decode(kb, json, &sp);
        assert!(views_structurally_equal(kb, &pair, &Value::term(read)), "{json}: the decoder's pair");
        assert_eq!(lowered(kb, &pair), read, "{json}: the decoder's very term");
        let as_term = Value::term(lowered(kb, &value));
        let from_term = held(kb, &as_term, &sp);
        assert_eq!(lowered(kb, &from_term), read, "{json}: on the term carrier");
        assert_eq!(call(&mut interp, "test.io.one", &[HostValue::typed(pair, Value::term(sp))]), size, "{json}");
    }
    // The control: the plain value is no value a call at `Sp` takes.
    let plain = car(interp.kb(), 1);
    let refused = interp
        .call("test.io.one", &[HostValue::typed(plain, Value::term(sp))])
        .expect_err("no instance");
    assert!(format!("{refused:?}").contains("holds no instance"), "{refused:?}");
}

/// A `Fleet` built of the plain `car` and `van` is held at `Fleet` with each element of its `xs:
/// List[T = Sp]` paired: the term `decode_value` reads from `{"Fleet": [{"car": …}, {"van":
/// …}]}`, the one `fleet()`'s body builds, and `fleetTotal` answers 42 on it. The elements paired
/// first, one by one, give the same term, and the fleet `fleet()`'s body built comes back as the
/// very value it is: its pairs are kept as they were made. The control: the plain fleet, on which
/// the call fails.
///
/// FAILS when backed out (measured): `as_instance` answering the value as given, or pairing its outermost value only
/// (at the decoder's fleet); the two components swapped (at the elements paired first: each pair
/// opened, its "value" is the dictionary, which has no data spelling); a pair given rebuilt
/// instead of kept (at the body's fleet: an equal fleet, rebuilt). Passes by design: the pairing
/// at an abstract place not walking into the provider's value (`car`'s `n` is no place to pair).
#[test]
fn every_place_inside_the_value_is_paired() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let fleet_ty = ty(kb, "test.io.Fleet");
    let fleet_sym = sym(kb, "test.io.Fleet");
    let xs = kb.entity_field_names(fleet_sym).expect("Fleet's fields")[0];
    let (c, v) = (car(kb, 1), van(kb, 2));
    let plain = entity(fleet_sym, vec![(xs, list(kb, vec![c.clone(), v.clone()]))]);
    let fleet = held(kb, &plain, &fleet_ty);
    let read = decode(kb, r#"{"Fleet": [{"car": {"n": 1}}, {"van": {"n": 2}}]}"#, &fleet_ty);
    assert_eq!(lowered(kb, &fleet), read, "the decoder's fleet");

    let sp = ty(kb, "test.io.Sp");
    let (c, v) = (held(kb, &c, &sp), held(kb, &v, &sp));
    let paired_first = entity(fleet_sym, vec![(xs, list(kb, vec![c, v]))]);
    let again = held(kb, &paired_first, &fleet_ty);
    assert_eq!(lowered(kb, &again), read, "the elements paired first");

    let body = interp.call("test.io.fleet", &[]).expect("fleet runs").value;
    assert_eq!(lowered(interp.kb_mut(), &body), read, "the fleet an operation body builds");
    let kept = held(interp.kb_mut(), &body, &fleet_ty);
    assert!(the_very(&kept, &body), "the body's fleet as it is: {kept:?}");
    assert_eq!(call(&mut interp, "test.io.fleetTotal", &HostValue::all(&[fleet])), 42);
    let refused = interp.call("test.io.fleetTotal", &HostValue::all(&[plain])).expect_err("unpaired");
    assert!(format!("{refused:?}").contains("holds no instance"), "{refused:?}");
}

/// `garage(c: car(n: 1))` at `Sp2`: the provider's own field `c: Sp` is paired as well as the
/// garage, so `two` reaches `Sp.size(g.c)` and answers `Car`'s 40, on the term the decoder reads
/// from `{"garage": {"c": {"car": {"n": 1}}}}`.
///
/// FAILS when backed out (measured): `as_instance` answering the value as given, pairing its outermost value only,
/// or the pairing at an abstract place not walking into the provider's value (each at the
/// decoder's garage); the two components swapped (at the call, "holds no instance").
#[test]
fn a_providers_field_at_a_sort_with_abstract_values_is_paired_too() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let sp2 = ty(kb, "test.io.Sp2");
    let c = car(kb, 1);
    let garage = one_field(kb, "test.io.Garage.garage", c);
    let pair = held(kb, &garage, &sp2);
    let read = decode(kb, r#"{"garage": {"c": {"car": {"n": 1}}}}"#, &sp2);
    assert_eq!(lowered(kb, &pair), read, "the decoder's garage");
    assert_eq!(call(&mut interp, "test.io.two", &[HostValue::typed(pair, Value::term(sp2))]), 40);
}

/// A provider's value is walked at its own type, its sort at the type parameters the value fixes:
/// `bin(v: 1)` at `Sq` is a `Bin[V = Int64]`, paired, and `qq` answers `Bin`'s 7 on it. The
/// decoder parts here by design: it types a provider's fields at the provider's defaults, and
/// `V` has none, so it refuses `{"bin": {"v": 1}}` (`UnboundParameter`).
///
/// FAILS when backed out (measured): the provider's value walked at the place's reading of its
/// fields, the decoder's (refused, `UnboundParameter` at `$.bin.v`); `as_instance` answering the
/// value as given, or the two components swapped (at the call). Passes by design under
/// `as_instance` pairing its outermost value only: `bin(v: 1)` is that value.
#[test]
fn a_providers_own_parameter_is_read_from_its_value() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let sq = ty(kb, "test.io.Sq");
    let bin = one_field(kb, "test.io.Bin.bin", Value::Int(1));
    let pair = held(kb, &bin, &sq);
    let read = decode_err(kb, r#"{"bin": {"v": 1}}"#, &sq);
    assert!(matches!(&read.problem, ValueProblem::UnboundParameter { name } if name == "V"), "{read}");
    assert_eq!(call(&mut interp, "test.io.qq", &[HostValue::typed(pair, Value::term(sq))]), 7);
}

/// A pair given in the value is kept as it was made, once its dictionary is checked to be its
/// value's provider's: at the top, `as_instance` of a pair is that very pair; inside, `garage(c:
/// Instance(<Van's dictionary>, car(n: 1)))` — a dictionary that is not the car's — is refused
/// at `c`, naming both. The control: the wrong pair passed to `one` as it is answers `Van`'s 2 —
/// the dictionary, not the value, chooses what runs, so a pair taken unchecked would run the
/// wrong member, in silence.
///
/// FAILS when backed out (measured): the kept pair's dictionary not held to the place's (the
/// wrong pair kept: no refusal); its layout unchecked (the other layout kept); the pairing at an
/// abstract place not walking into the provider's value (the garage's `c` never reached); a pair
/// given rebuilt instead of kept (at the pair at the top: an equal one, rebuilt); `as_instance` pairing its outermost value only (at the
/// pair at the top, refused as "a value at `Instance`, a type nothing fixes"); `as_instance`
/// answering the value as given (at the van's dictionary, which its unpaired value does not hold);
/// the two components swapped (at the pair at the top). The control holds under each, by design:
/// it calls `one` on the hand-made pair directly.
#[test]
fn a_pair_given_is_kept_once_its_dictionary_is_its_values_providers() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let sp = ty(kb, "test.io.Sp");
    let sp2 = ty(kb, "test.io.Sp2");
    let c = car(kb, 1);
    let car_pair = held(kb, &c, &sp);
    let again = held(kb, &car_pair, &sp);
    assert!(the_very(&again, &car_pair), "a pair at the top, as it is");

    let v = van(kb, 2);
    let van_pair = held(kb, &v, &sp);
    let van_dict = van_pair.pos_arg(kb, 0).expect("the pair's dictionary").to_value();
    let instance = sym(kb, "anthill.realization.runtime.Instance");
    let wrong = Value::Entity {
        functor: instance,
        pos: Rc::from(vec![van_dict, c]),
        named: Rc::from(Vec::new()),
    };
    let garage = one_field(kb, "test.io.Garage.garage", wrong.clone());
    let err = term_ser::as_instance(kb, &garage, &sp2).expect_err("another provider's dictionary");
    assert!(
        matches!(&err.problem, ValueProblem::NoInstance { reason } if reason.contains("test.io.Van") && reason.contains("test.io.Car")),
        "{err}"
    );
    assert_eq!(err.path.to_string(), "$.garage.c");

    // A dictionary of the car's provider answering another number of requirements than the one
    // its place builds: laid out for another spec, refused.
    let car_dict = car_pair.pos_arg(kb, 0).expect("the pair's dictionary").to_value();
    let (dictionary, impl_key) = match &car_dict {
        Value::Entity { functor, named, .. } => (*functor, named[0].clone()),
        other => panic!("a dictionary is an entity: {other:?}"),
    };
    let laid_out = Value::Entity {
        functor: dictionary,
        pos: Rc::from(vec![car_dict.clone()]),
        named: Rc::from(vec![impl_key]),
    };
    let c = car(kb, 1);
    let other_layout = Value::Entity {
        functor: instance,
        pos: Rc::from(vec![laid_out, c]),
        named: Rc::from(Vec::new()),
    };
    let garage = one_field(kb, "test.io.Garage.garage", other_layout);
    let err = term_ser::as_instance(kb, &garage, &sp2).expect_err("another layout");
    assert!(
        matches!(&err.problem, ValueProblem::NoInstance { reason } if reason.contains("laid out for another spec")),
        "{err}"
    );
    // The control.
    assert_eq!(call(&mut interp, "test.io.one", &[HostValue::typed(wrong, Value::term(sp))]), 2);
}

/// A provider's value is held at the type it has at the place: its sort, each parameter its
/// provision ties to the place read from the place. `cons(car(n: 1), nil)` at `Stream[T = Sp]`
/// is a `List[T = Sp]` (`List provides Stream[T = T]`), not the `List[T = Car]` its element reads
/// as, so the car is paired there and `firstSize` answers `Car`'s 40 through `Stream.headOption`;
/// `nil`, which fixes no `T`, is a `List[T = Int64]` at `Stream[T = Int64]`; and the `Holder`
/// `held()`'s body builds, `Instance(<List's Stream>, nil)` at its `Stream[T = Int64]`, comes back
/// as the very value it is. The decoder reads none of these: it types a provider's fields at the
/// provider's defaults, and `List`'s `T` has none.
///
/// FAILS when backed out (measured): the provider's value typed from the value alone, not the
/// place (at the element: the car left unpaired, the `List[T = Car]` it reads as); walked at the
/// place's reading of its fields, the decoder's (refused, `UnboundParameter` at `$.cons.head`);
/// the pairing not walking into the provider's value, or `as_instance` pairing its outermost value only (at the element, unpaired); a
/// pair given rebuilt instead of kept (at the body's holder: an equal one, rebuilt); `as_instance`
/// answering the value as given, or the two components swapped (at the pair's list).
#[test]
fn a_providers_value_is_held_at_the_type_its_place_gives_it() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let stream_sp = ty(kb, "anthill.prelude.Stream[T = test.io.Sp]");
    let items = list(kb, vec![car(kb, 1)]);
    let stream = held(kb, &items, &stream_sp);
    let first = stream
        .pos_arg(kb, 1)
        .and_then(|l| l.to_value().named_field(kb, "head").map(|h| h.to_value()))
        .expect("the pair's list, and its head");
    let sp = ty(kb, "test.io.Sp");
    let c = car(kb, 1);
    let car_pair = held(kb, &c, &sp);
    assert!(views_structurally_equal(kb, &first, &car_pair), "the element is the car's pair at `Sp`: {first:?}");
    let read = decode_err(kb, r#"{"cons": {"head": {"car": {"n": 1}}, "tail": "nil"}}"#, &stream_sp);
    assert!(matches!(&read.problem, ValueProblem::UnboundParameter { name } if name == "T"), "{read}");
    assert_eq!(call(&mut interp, "test.io.firstSize", &[HostValue::typed(stream, Value::term(stream_sp))]), 40);

    let kb = interp.kb_mut();
    let stream_int = ty(kb, "anthill.prelude.Stream[T = anthill.prelude.Int64]");
    let empty = list(kb, vec![]);
    let pair = held(kb, &empty, &stream_int);
    assert!(pair.pos_arg(kb, 0).is_some(), "`nil` paired: {pair:?}");

    let holder_ty = ty(kb, "test.io.Holder");
    let body = interp.call("test.io.held", &[]).expect("held runs").value;
    let kept = held(interp.kb_mut(), &body, &holder_ty);
    assert!(the_very(&kept, &body), "the body's holder as it is: {kept:?}");
}


/// A long list held at a `Stream` costs no native stack: the provider (`List`) is read off its
/// constructor and its `T` from the place, so the value is never typed down its fields (which
/// recurses a level per cell). 100 000 elements, a term the decoder reads at `List[T = Int64]`,
/// pair at `Stream[T = Int64]` with the very list inside.
///
/// FAILS when backed out (measured): the value typed down its fields first — or, the same, typed
/// from the value alone, or `as_instance` pairing its outermost value only (each kills the test binary: "stack overflow"); the
/// provider's value walked at the place's reading of its fields, the decoder's (refused,
/// `UnboundParameter` at `$.cons.head`); `as_instance` answering the value as given (no pair);
/// the two components swapped (at the very list: the dictionary stands in its place).
#[test]
fn a_long_list_at_a_stream_costs_no_native_stack() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let ints = ty(kb, "anthill.prelude.List[T = anthill.prelude.Int64]");
    let stream = ty(kb, "anthill.prelude.Stream[T = anthill.prelude.Int64]");
    let items = serde_json::Value::Array((0..100_000).map(serde_json::Value::from).collect());
    let list = term_ser::decode_value(kb, &items, &ints, CodecOptions::default()).expect("a list");
    let pair = held(kb, &Value::term(list), &stream);
    let inside = pair.pos_arg(kb, 1).expect("the pair's value").to_value();
    assert_eq!(lowered(kb, &inside), list, "the very list");
}

/// A pair given whose dictionary the place builds none of from outside is held to its provider
/// alone: `chosen()`'s body makes `bx3[O = ShA](n: 1)`, binding `Bx3`'s requirement slot `O` to
/// one of two rival answers, and nothing but the pair's dictionary says which. It comes back as
/// the very value it is, and `one` answers `ShA`'s 1 on it. The control: the same value with
/// `Car`'s dictionary, refused — its provider is not the value's.
///
/// FAILS when backed out (measured): the pair refused wherever the place builds no dictionary for
/// it, or a pair given rebuilt instead of kept ("a type nothing fixes": `O` is said by the pair's
/// dictionary alone); `as_instance` pairing its outermost value only (at the pair, refused as "a value at `Instance`"); `as_instance`
/// answering the value as given (at the control: the car unpaired, no dictionary to take); the two
/// components swapped (at the control's reason).
#[test]
fn a_pair_whose_choice_only_its_dictionary_holds_is_kept() {
    let mut interp = interp();
    let made = interp.call("test.io.chosen", &[]).expect("chosen runs").value;
    let kb = interp.kb_mut();
    let sp = ty(kb, "test.io.Sp");
    let kept = held(kb, &made, &sp);
    assert!(the_very(&kept, &made), "the body's pair as it is: {kept:?}");
    assert_eq!(call(&mut interp, "test.io.one", &[HostValue::typed(kept, Value::term(sp))]), 1);

    let kb = interp.kb_mut();
    let c = car(kb, 1);
    let car_dict = held(kb, &c, &sp).pos_arg(kb, 0).expect("the car's dictionary").to_value();
    let value = made.pos_arg(kb, 1).expect("the pair's value").to_value();
    let instance = sym(kb, "anthill.realization.runtime.Instance");
    let wrong = Value::Entity {
        functor: instance,
        pos: Rc::from(vec![car_dict, value]),
        named: Rc::from(Vec::new()),
    };
    let err = term_ser::as_instance(kb, &wrong, &sp).expect_err("Car's dictionary");
    assert!(
        matches!(&err.problem, ValueProblem::NoInstance { reason } if reason.contains("test.io.Car") && reason.contains("test.io.Bx3")),
        "{err}"
    );
}

/// A parameter a pair would fix is refused by name: `binOf(car(n: 1))`'s body makes a `Bin[V = Sp]`
/// holding the car's pair, and `Sq` ties no parameter of `Bin`, so `V` is the value's — whose `v`
/// is a pair, which does not say the sort it is held at (a dictionary holds no types).
///
/// FAILS when backed out (measured): the parameter read from the pair as it reads, or the provider
/// typed from the value alone (at `$.bin.v`: "the type has no data spelling", which names neither
/// `V` nor why); `as_instance` pairing its outermost value only (refused as "a value at `Instance`", naming no parameter);
/// `as_instance` answering the value as given (no refusal).
#[test]
fn a_parameter_a_pair_would_fix_is_refused_by_name() {
    let mut interp = interp();
    let c = car(interp.kb(), 1);
    let kb = interp.kb_mut();
    let sp = ty(kb, "test.io.Sp");
    let pair = held(kb, &c, &sp);
    let made = interp
        .call("test.io.binOf", &[HostValue::typed(pair, Value::term(sp))])
        .expect("binOf runs")
        .value;
    let kb = interp.kb_mut();
    let sq = ty(kb, "test.io.Sq");
    let err = term_ser::as_instance(kb, &made, &sq).expect_err("`V` fixed by a pair");
    assert!(
        matches!(&err.problem, ValueProblem::NoInstance { reason } if reason.contains("`V`") && reason.contains("a pair")),
        "{err}"
    );
}

/// A constructed value's positional arguments fill its fields as lowering fills them, by rank
/// among the fields no argument names: `Pt(x: car(n: 1), 3)` gives `n` its 3 and is the decoder's
/// `Pt`; `cons(head: car(n: 1), nil)` is a list; `car(1, n: 2)` has an argument no field takes,
/// refused. A variable deep in a pair's dictionary is refused as a variable.
///
/// FAILS when backed out (measured): positional arguments matched to fields by their index (at
/// `Pt`: `n` missing); a list's `cons` read by its fields' names only (at the cell given its tail
/// by position: refused); an argument no field takes let through, or the pairing at an abstract
/// place not walking into the provider's value (at `car(1, n: 2)`: no refusal); a pair's
/// dictionary checked for a variable at its top only, or not at all (at the sub-dictionary's
/// variable: `NoInstance`); `as_instance` answering the value as given, or `as_instance` pairing its outermost value only (at the
/// decoder's `Pt`).
#[test]
fn positional_arguments_fill_fields_by_rank() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let pt_ty = ty(kb, "test.io.Pt");
    let pt = sym(kb, "test.io.Pt");
    let x = kb.entity_field_names(pt).expect("Pt's fields")[0];
    let mixed = Value::Entity {
        functor: pt,
        pos: Rc::from(vec![Value::Int(3)]),
        named: Rc::from(vec![(x, car(kb, 1))]),
    };
    let held_pt = held(kb, &mixed, &pt_ty);
    let read = decode(kb, r#"{"Pt": {"x": {"car": {"n": 1}}, "n": 3}}"#, &pt_ty);
    assert_eq!(lowered(kb, &held_pt), read, "the decoder's Pt");

    let xs_ty = ty(kb, "anthill.prelude.List[T = test.io.Sp]");
    let cons = sym(kb, "anthill.prelude.List.cons");
    let head = kb.entity_field_names(cons).expect("cons's fields")[0];
    let nil = entity(sym(kb, "anthill.prelude.List.nil"), vec![]);
    let one_cell = Value::Entity {
        functor: cons,
        pos: Rc::from(vec![nil]),
        named: Rc::from(vec![(head, car(kb, 1))]),
    };
    let xs = held(kb, &one_cell, &xs_ty);
    let read = decode(kb, r#"[{"car": {"n": 1}}]"#, &xs_ty);
    assert_eq!(lowered(kb, &xs), read, "the decoder's list");

    let sp = ty(kb, "test.io.Sp");
    let car_sym = sym(kb, "test.io.Car.car");
    let n = kb.entity_field_names(car_sym).expect("car's field")[0];
    let over = Value::Entity {
        functor: car_sym,
        pos: Rc::from(vec![Value::Int(1)]),
        named: Rc::from(vec![(n, Value::Int(2))]),
    };
    let err = term_ser::as_instance(kb, &over, &sp).expect_err("an argument no field takes");
    assert!(matches!(err.problem, ValueProblem::UnknownField { .. }), "{err}");

    let c = car(kb, 1);
    let car_dict = held(kb, &c, &sp).pos_arg(kb, 0).expect("the car's dictionary").to_value();
    let (dictionary, impl_key) = match &car_dict {
        Value::Entity { functor, named, .. } => (*functor, named[0].clone()),
        other => panic!("a dictionary is an entity: {other:?}"),
    };
    let s = kb.intern("s");
    let open_sub = Value::Entity {
        functor: dictionary,
        pos: Rc::from(vec![Value::Var(Var::Global(kb.fresh_var(s)))]),
        named: Rc::from(vec![impl_key]),
    };
    let instance = sym(kb, "anthill.realization.runtime.Instance");
    let pair = Value::Entity {
        functor: instance,
        pos: Rc::from(vec![open_sub, c]),
        named: Rc::from(Vec::new()),
    };
    let err = term_ser::as_instance(kb, &pair, &sp).expect_err("a variable in the dictionary");
    assert!(matches!(err.problem, ValueProblem::Variable), "{err}");
}

/// Places under an option, a tuple and a map are paired: `Slot(o: some(car(n: 1)), t: (a:
/// van(n: 2), n: 3))` is the term the decoder reads and `slotSize` answers 42 on it, and with `o`
/// absent it is the decoder's slot with `o = none()`; `Lot`'s map as a `put` chain holding the
/// plain car is the decoder's `Lot`. A running map is not rebuilt: the one `lot()` returns, its
/// entry paired by the body, comes back as it is and `lotSize` answers 40 on it; one holding the
/// plain car (`holdingAny(car(n: 1))`, a `Map[V = Car]` the host puts at `V = Sp`) is refused at
/// its entry.
///
/// FAILS when backed out (measured): `as_instance` answering the value as given, or pairing its outermost value only
/// (at the decoder's slot); the two components swapped (at `slotSize`'s call); an absent `Option`
/// field refused (at the slot with `o` absent); a tuple's positional run kept positional only
/// where it came as a tuple value (at the tuple from a term, all named); a running map's entries
/// not walked (at the handle holding the plain car: no refusal); a pair given rebuilt instead of
/// kept (at the map `lot()` returns, refused: its entry, paired by the body, would be rebuilt —
/// under that rule no running map a body fills would pass).
#[test]
fn places_under_an_option_a_tuple_and_a_map_are_paired() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let slot_ty = ty(kb, "test.io.Slot");
    let slot_sym = sym(kb, "test.io.Slot");
    let fields = kb.entity_field_types(slot_sym).expect("Slot's fields").to_vec();
    let field = |name: &str| fields.iter().find(|(f, _)| kb.local_name_of(*f) == name).map(|(f, _)| *f).expect(name);
    let (o, t) = (field("o"), field("t"));
    let labels = [kb.intern("a"), kb.intern("n")];
    let some = sym(kb, "anthill.prelude.Option.some");
    let some_field = kb.entity_field_names(some).expect("some's field")[0];
    let present = entity(some, vec![(some_field, car(kb, 1))]);
    let tuple = Value::Tuple {
        pos: Rc::from(Vec::new()),
        named: Rc::from(vec![(labels[0], van(kb, 2)), (labels[1], Value::Int(3))]),
    };
    let slot = entity(slot_sym, vec![(o, present), (t, tuple.clone())]);
    let slot = held(kb, &slot, &slot_ty);
    let read = decode(kb, r#"{"Slot": {"o": {"car": {"n": 1}}, "t": {"a": {"van": {"n": 2}}, "n": 3}}}"#, &slot_ty);
    assert_eq!(lowered(kb, &slot), read, "the decoder's slot");
    let absent = held(kb, &entity(slot_sym, vec![(t, tuple)]), &slot_ty);
    let read = decode(kb, r#"{"Slot": {"t": {"a": {"van": {"n": 2}}, "n": 3}}}"#, &slot_ty);
    assert_eq!(lowered(kb, &absent), read, "the decoder's slot, `o` absent");

    let lot_ty = ty(kb, "test.io.Lot");
    let lot_sym = sym(kb, "test.io.Lot");
    let m = kb.entity_field_names(lot_sym).expect("Lot's field")[0];
    let put = sym(kb, "anthill.prelude.Map.put");
    // The `empty` a map's chain starts from carries the map's type, `empty[K = String, V =
    // Sp]()` (WI-20261129-ZY2BQ): read off the decoder's empty `Lot`, the spelling it writes.
    let empty_lot = decode(kb, r#"{"Lot": []}"#, &lot_ty);
    let empty = Value::term(
        TermView::named_field(&empty_lot, kb, "m").and_then(|v| v.as_term_id()).expect("the empty lot's map"),
    );
    let chain = Value::Entity {
        functor: put,
        pos: Rc::from(vec![empty, Value::Str("a".to_owned()), car(kb, 1)]),
        named: Rc::from(Vec::new()),
    };
    let lot = held(kb, &entity(lot_sym, vec![(m, chain)]), &lot_ty);
    let read = decode(kb, r#"{"Lot": [["a", {"car": {"n": 1}}]]}"#, &lot_ty);
    assert_eq!(lowered(kb, &lot), read, "the decoder's lot");

    // A tuple that comes as a term is rebuilt as eval holds one, its positional run positional.
    let pair_ty = ty(kb, "(test.io.Sp, anthill.prelude.Int64)");
    let as_term = Value::Tuple {
        pos: Rc::from(vec![car(kb, 1), Value::Int(3)]),
        named: Rc::from(Vec::new()),
    };
    let as_term = Value::term(lowered(kb, &as_term));
    let tuple = held(kb, &as_term, &pair_ty);
    assert!(matches!(&tuple, Value::Tuple { pos, named } if pos.len() == 2 && named.is_empty()), "{tuple:?}");

    assert_eq!(call(&mut interp, "test.io.slotSize", &HostValue::all(&[slot])), 42);
    let running = interp.call("test.io.lot", &[]).expect("lot runs").value;
    let kept = held(interp.kb_mut(), &running, &lot_ty);
    assert!(the_very(&kept, &running), "the running map as it is: {kept:?}");
    assert_eq!(call(&mut interp, "test.io.lotSize", &HostValue::all(&[kept])), 40);

    let plain = car(interp.kb(), 1);
    let handle = interp.call("test.io.holdingAny", &HostValue::all(&[plain])).expect("holdingAny runs").value;
    assert!(matches!(handle, Value::Map(_)), "a running map: {handle:?}");
    let unpaired = entity(lot_sym, vec![(m, handle)]);
    let err = term_ser::as_instance(interp.kb_mut(), &unpaired, &lot_ty).expect_err("an entry unpaired");
    assert!(matches!(err.problem, ValueProblem::NoInstance { .. }), "{err}");
    assert_eq!(err.path.to_string(), "$.Lot.m[0][1]");
}

/// A type read from the KB is walked on the carrier it rides: `Fleet`'s declared `xs: List[T =
/// Sp]`, which under `ANTHILL_TEST_NODE_CARRIER=1` rides an occurrence (measured both ways), holds
/// the plain list as the decoder reads its spelling there — built by name, and by position.
///
/// FAILS when backed out (measured): `as_instance` answering the value as given, or pairing its outermost value only
/// (at the decoder's list: `List` is no sort with abstract values, so the list came back
/// unpaired); a list's `cons` read by its fields' names only (at the list built by position:
/// refused). Passes by design under the two components swapped: it compares the walk with the
/// decoder, which pair through the one step.
#[test]
fn a_type_from_the_kb_is_walked_on_its_carrier() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let fleet_sym = sym(kb, "test.io.Fleet");
    let xs_ty = kb.entity_field_types(fleet_sym).expect("Fleet's fields")[0].1.clone();
    let items = list(kb, vec![car(kb, 1), van(kb, 2)]);
    let xs = held(kb, &items, &xs_ty);
    let read = decode(kb, r#"[{"car": {"n": 1}}, {"van": {"n": 2}}]"#, &xs_ty);
    assert_eq!(lowered(kb, &xs), read, "the decoder's list");

    let cons = sym(kb, "anthill.prelude.List.cons");
    let nil = entity(sym(kb, "anthill.prelude.List.nil"), vec![]);
    let by_position = |head: Value, tail: Value| Value::Entity {
        functor: cons,
        pos: Rc::from(vec![head, tail]),
        named: Rc::from(Vec::new()),
    };
    let items = by_position(car(kb, 1), by_position(van(kb, 2), nil));
    let xs = held(kb, &items, &xs_ty);
    assert_eq!(lowered(kb, &xs), read, "the decoder's list, built by position");
}

/// What does not fit is refused at its place, by the same problem at the same path as the decoder
/// refuses the same value's spelling: a provider at another application of the spec (`bike`,
/// `Bike provides Sk[T = String]`, at `Sk[T = Int64]`, beside `cart`, which pairs); a field
/// absent (`garage()`); a field the constructor does not declare; a constructor reserved to the
/// runtime (`LoadFailed`'s); a type naming a parameter nothing binds (`Bin`'s field type as
/// written, `v: V`). A field of another shape (`garage(c: 5)`) is refused at the decoder's place
/// with a reason of its own: a value is read for its provider, and `Int64` provides no `Sp`
/// (`NoInstance`), where the decoder finds a number where a tag is (`WrongShape`). With the
/// decoder too: an extra field of a constructor without fields (`red(zz: 1)`), under its tag; an
/// absent field whose type cannot be read (`bin()` at `Bin`, its `V` unbound), by that, at the
/// field. And a variable, which has no spelling here, is refused where it stands — a field's
/// value, a value at a parameter it would fix, a pair's value or dictionary — and a pair inside a
/// pair by name.
///
/// FAILS when backed out (measured): `as_instance` answering the value as given (at `bike`: no
/// refusal); `as_instance` pairing its outermost value only (at `bike`: `NoInstance`, where the reader refuses `UnknownConstructor`);
/// an argument no field takes let through (at `zz`); the pairing at an abstract place not walking
/// into the provider's value (at `garage()`: it pairs, its absent field never read); the
/// provider's value walked at the place's reading of its fields, the decoder's (at `c`:
/// `WrongShape`, the reader's reason); an absent field whose type cannot be read refused as
/// missing (at `bin`: `MissingField` at `$.bin`, where the reader says `UnboundParameter` at
/// `$.bin.v`); an extra field of a constructor without fields placed at the root (at `red`: `$`,
/// where the reader says `$.red`); a variable refused after its type is read (at `bin(v: ?x)`:
/// `UnboundParameter`); a pair's variable dictionary or value let through (at its dictionary: "no
/// provider's"); a pair inside a pair let through (at it: "no data spelling"). Passes by design
/// under the two components swapped: a refusal pairs nothing.
#[test]
fn what_does_not_fit_is_refused_at_its_place() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let same = |kb: &mut KnowledgeBase, value: &Value, at: &TermId, text: &str, problem: fn(&ValueProblem) -> bool| {
        let err = term_ser::as_instance(kb, value, at).expect_err(text);
        let read = decode_err(kb, text, at);
        assert!(problem(&err.problem), "{text}: {err}");
        assert!(problem(&read.problem), "{text}, read: {read}");
        assert_eq!(err.path.to_string(), read.path.to_string(), "{text}: the place");
        err
    };

    let sk_int = ty(kb, "test.io.Sk[T = anthill.prelude.Int64]");
    let cart = one_field(kb, "test.io.Cart.cart", Value::Int(1));
    held(kb, &cart, &sk_int);
    let bike = one_field(kb, "test.io.Bike.bike", Value::Int(1));
    same(kb, &bike, &sk_int, r#"{"bike": {"n": 1}}"#, |p| matches!(p, ValueProblem::UnknownConstructor { .. }));

    let sp2 = ty(kb, "test.io.Sp2");
    let bare = entity(sym(kb, "test.io.Garage.garage"), vec![]);
    same(kb, &bare, &sp2, r#"{"garage": {}}"#, |p| matches!(p, ValueProblem::MissingField { name } if name == "c"));
    let garage = one_field(kb, "test.io.Garage.garage", Value::Int(5));
    let err = term_ser::as_instance(kb, &garage, &sp2).expect_err("a number at `Sp`");
    let read = decode_err(kb, r#"{"garage": {"c": 5}}"#, &sp2);
    assert!(matches!(&err.problem, ValueProblem::NoInstance { reason } if reason.contains("it is no")), "{err}");
    assert!(matches!(read.problem, ValueProblem::WrongShape { .. }), "{read}");
    assert_eq!((err.path.to_string(), read.path.to_string()), ("$.garage.c".to_owned(), "$.garage.c".to_owned()));

    let sp = ty(kb, "test.io.Sp");
    let car_sym = sym(kb, "test.io.Car.car");
    let n = kb.entity_field_names(car_sym).expect("car's field")[0];
    let zz = kb.intern("zz");
    let wider = entity(car_sym, vec![(n, Value::Int(1)), (zz, Value::Int(2))]);
    same(kb, &wider, &sp, r#"{"car": {"n": 1, "zz": 2}}"#, |p| matches!(p, ValueProblem::UnknownField { name } if name == "zz"));

    let account_ty = ty(kb, "anthill.reflect.LoadFailed.load_failed");
    let nil = entity(sym(kb, "anthill.prelude.List.nil"), vec![]);
    let account = one_field(kb, "anthill.reflect.LoadFailed.load_failed", nil);
    same(kb, &account, &account_ty, r#"{"load_failed": {"diagnostics": []}}"#, |p| {
        matches!(p, ValueProblem::RuntimeAccount { .. })
    });

    let bin_sym = sym(kb, "test.io.Bin.bin");
    let as_written = kb.entity_field_types(bin_sym).expect("bin's field")[0].1.clone();
    let err = term_ser::as_instance(kb, &Value::Int(1), &as_written).expect_err("`V` unbound");
    let read = term_ser::decode_value(kb, &json("1"), &as_written, CodecOptions::default()).expect_err("`V` unbound");
    for e in [&err, &read] {
        assert!(matches!(&e.problem, ValueProblem::UnboundParameter { name } if name == "V"), "{e}");
    }

    // An extra field of a constructor without fields, under its tag; an absent field whose type
    // cannot be read, by that, at the field.
    let red = entity(sym(kb, "test.io.Color.red"), vec![(zz, Value::Int(1))]);
    let color = ty(kb, "test.io.Color");
    same(kb, &red, &color, r#"{"red": {"zz": 1}}"#, |p| matches!(p, ValueProblem::UnknownField { name } if name == "zz"));
    let bin_ty = ty(kb, "test.io.Bin");
    let no_v = entity(bin_sym, vec![]);
    same(kb, &no_v, &bin_ty, r#"{"bin": {}}"#, |p| matches!(p, ValueProblem::UnboundParameter { name } if name == "V"));

    // A variable, wherever it stands: a field's value, a value at a parameter the value would
    // fix, a pair's value or dictionary. A pair inside a pair, by name.
    let sq = ty(kb, "test.io.Sq");
    let x = kb.intern("x");
    let mut var = || Value::Var(Var::Global(kb.fresh_var(x)));
    let (v1, v2, v3, v4) = (var(), var(), var(), var());
    let open = one_field(kb, "test.io.Car.car", v1);
    let err = term_ser::as_instance(kb, &open, &sp).expect_err("a variable");
    assert!(matches!(err.problem, ValueProblem::Variable), "{err}");
    assert_eq!(err.path.to_string(), "$.car.n");
    let open = one_field(kb, "test.io.Bin.bin", v2);
    let err = term_ser::as_instance(kb, &open, &sq).expect_err("a variable at `V`");
    assert!(matches!(err.problem, ValueProblem::Variable), "{err}");
    let instance = sym(kb, "anthill.realization.runtime.Instance");
    let c = car(kb, 1);
    let car_pair = held(kb, &c, &sp);
    let dict = car_pair.pos_arg(kb, 0).expect("the pair's dictionary").to_value();
    let pair_of = |d: Value, v: Value| Value::Entity {
        functor: instance,
        pos: Rc::from(vec![d, v]),
        named: Rc::from(Vec::new()),
    };
    for (what, inside) in [("its value", pair_of(dict.clone(), v3)), ("its dictionary", pair_of(v4, c.clone()))] {
        let garage = one_field(kb, "test.io.Garage.garage", inside);
        let err = term_ser::as_instance(kb, &garage, &sp2).expect_err(what);
        assert!(matches!(err.problem, ValueProblem::Variable), "{what}: {err}");
        assert_eq!(err.path.to_string(), "$.garage.c", "{what}");
    }
    let nested = one_field(kb, "test.io.Garage.garage", pair_of(dict, car_pair));
    let err = term_ser::as_instance(kb, &nested, &sp2).expect_err("a pair in a pair");
    assert!(matches!(&err.problem, ValueProblem::NoInstance { reason } if reason.contains("a pair itself")), "{err}");
}
