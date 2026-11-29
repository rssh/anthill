//! WI-20261129-5AZSK — `term_ser::instance_of`: a provider's value at a type headed by a sort
//! with abstract values (proposal 073 §2), paired with the provider's dictionary there,
//! `Instance(dict, value)`, on the carrier-neutral side. Before it, a caller that builds its
//! values as `Value`s (anthill-traces' generator) had no public way to make the pair: the
//! decoder paired through `typing::instance_dictionary_of_read_value`, `pub(crate)`, and a call at
//! the abstract sort refuses the plain value ("holds no instance", measured through
//! anthill-traces' test binary on 70f12d945). The decoder now pairs through the same function.
//!
//! Each row builds the provider's value as a `Value::Entity`, pairs it, and holds the pair to the
//! term `decode_value` reads for the same value (by hash-consed identity, once lowered) and to a
//! call at the abstract sort. The back-outs were MEASURED one at a time and are said at the rows.
use std::rc::Rc;

use anthill_core::eval::{HostValue, Interpreter, Value};
use anthill_core::intern::Symbol;
use anthill_core::kb::term::TermId;
use anthill_core::kb::term_view::{views_structurally_equal, TermView};
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::term_ser::{self, CodecOptions, ValueProblem};

use crate::common::interp_for;

const SRC: &str = r#"
namespace test.io
  import anthill.prelude.{List, Int64, String}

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

fn decode(kb: &mut KnowledgeBase, text: &str, at: TermId) -> TermId {
    let json = serde_json::from_str(text).unwrap_or_else(|e| panic!("`{text}`: {e}"));
    term_ser::decode_value(kb, &json, &at, CodecOptions::default()).unwrap_or_else(|e| panic!("`{text}`: {e}"))
}

/// `ctor(n: n)` as the interpreter builds a value: an entity, its one field named.
fn built(kb: &KnowledgeBase, ctor: &str, n: i64) -> Value {
    let functor = sym(kb, ctor);
    let field = kb.entity_field_names(functor).expect("declared fields")[0];
    Value::Entity {
        functor,
        pos: Rc::from(Vec::new()),
        named: Rc::from(vec![(field, Value::Int(n))]),
    }
}

fn no_instance(problem: &ValueProblem) -> &str {
    match problem {
        ValueProblem::NoInstance { reason } => reason,
        other => panic!("not NoInstance: {other:?}"),
    }
}

/// `car(n: 1)` and `van(n: 2)`, built as `Value`s, are paired at `Sp` as the decoder pairs the
/// same values: lowered, each pair is the very term `decode_value` reads from `{"car": {"n": 1}}`
/// (`{"van": {"n": 2}}`), and a call of `one` at `Sp` takes it and answers its provider's `size`.
/// A provider's value given as a term pairs the same. The control: the plain value, which the
/// call refuses.
///
/// FAILS when backed out (measured, one at a time): `instance_of` answering the value unpaired,
/// the decoder still pairing (at the decoder's pair); the two components swapped in the one
/// pairing, the decoder's with it (this row and the list's fail, and `wi_scpw9`'s three
/// spec-value rows).
#[test]
fn a_providers_value_is_paired_as_the_decoder_pairs_it() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let sp = ty(kb, "test.io.Sp");
    let mut pairs = Vec::new();
    for (ctor, n, json, size) in [("test.io.Car.car", 1, r#"{"car": {"n": 1}}"#, 40), ("test.io.Van.van", 2, r#"{"van": {"n": 2}}"#, 2)] {
        let kb = interp.kb_mut();
        let value = built(kb, ctor, n);
        let pair = term_ser::instance_of(kb, &value, &sp).unwrap_or_else(|e| panic!("{ctor}: {e}"));
        let read = decode(kb, json, sp);
        assert!(views_structurally_equal(kb, &pair, &Value::term(read)), "{ctor}: the decoder's pair");
        assert_eq!(kb.alloc_from_value(&pair).expect("the pair lowers"), read, "{ctor}: the decoder's very term");
        let as_term = kb.alloc_from_value(&value).expect("a term");
        let from_term = term_ser::instance_of(kb, &as_term, &sp).expect("a term pairs");
        assert_eq!(kb.alloc_from_value(&from_term).expect("lowers"), read, "{ctor}: on the term carrier");
        let answer = interp
            .call("test.io.one", &[HostValue::typed(pair.clone(), Value::term(sp))])
            .unwrap_or_else(|e| panic!("{ctor}: `one` runs on the pair: {e:?}"));
        assert_eq!(answer.value.literal_int64(interp.kb()), Some(size), "{ctor}");
        pairs.push((ctor, value));
    }
    // The control: the plain value is no value a call at `Sp` takes.
    let (_, plain) = &pairs[0];
    let refused = interp
        .call("test.io.one", &[HostValue::typed(plain.clone(), Value::term(sp))])
        .expect_err("no instance");
    assert!(format!("{refused:?}").contains("holds no instance"), "{refused:?}");
}

/// A list at `List[T = Sp]` paired element by element is the list the decoder reads: a `Fleet`
/// built of the two pairs lowers to the term `decode_value` reads from `{"Fleet": [{"car": …},
/// {"van": …}]}` and to the one `fleet()`'s body builds, and `fleetTotal` answers 42 on it.
///
/// FAILS when backed out (measured): `instance_of` answering the value unpaired, the decoder
/// still pairing (at the decoder's fleet); the two components swapped (see the row above).
#[test]
fn a_list_of_values_at_the_sort_is_paired_element_by_element() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let sp = ty(kb, "test.io.Sp");
    let fleet_ty = ty(kb, "test.io.Fleet");
    let cons = sym(kb, "anthill.prelude.List.cons");
    let nil = sym(kb, "anthill.prelude.List.nil");
    let fields = kb.entity_field_names(cons).expect("cons's fields").to_vec();
    let (head, tail) = (fields[0], fields[1]);
    let entity = |functor: Symbol, named: Vec<(Symbol, Value)>| Value::Entity {
        functor,
        pos: Rc::from(Vec::new()),
        named: Rc::from(named),
    };
    let car = built(kb, "test.io.Car.car", 1);
    let van = built(kb, "test.io.Van.van", 2);
    let car = term_ser::instance_of(kb, &car, &sp).expect("car pairs");
    let van = term_ser::instance_of(kb, &van, &sp).expect("van pairs");
    let list = entity(cons, vec![(head, car), (tail, entity(cons, vec![(head, van), (tail, entity(nil, vec![]))]))]);
    let fleet_sym = sym(kb, "test.io.Fleet");
    let xs = kb.entity_field_names(fleet_sym).expect("Fleet's fields")[0];
    let fleet = entity(fleet_sym, vec![(xs, list)]);
    let fleet_term = kb.alloc_from_value(&fleet).expect("the fleet lowers");
    let read = decode(kb, r#"{"Fleet": [{"car": {"n": 1}}, {"van": {"n": 2}}]}"#, fleet_ty);
    assert_eq!(fleet_term, read, "the decoder's fleet");
    let body = interp.call("test.io.fleet", &[]).expect("fleet runs").value;
    let body_term = interp.kb_mut().alloc_from_value(&body).expect("lowers");
    assert_eq!(fleet_term, body_term, "the fleet an operation body builds");
    let total = interp.call("test.io.fleetTotal", &HostValue::all(&[fleet])).expect("fleetTotal runs");
    assert_eq!(total.value.literal_int64(interp.kb()), Some(42));
}

/// What `instance_of` refuses, each by its reason: a provider's value at an application its
/// provision does not answer at (`bike`, `Bike provides Sk[T = String]`, at `Sk[T = Int64]`), with
/// the control `cart` there; a type that is no sort with abstract values (`Car` itself, `Int64`);
/// a value that is a pair already. Each is refused as `decode_value` refuses it where it reads one.
///
/// FAILS when backed out (measured): the pair-already check, at its reason only — a pair is
/// refused without it too, but as "a value at `Instance`, a type nothing fixes, so no instance
/// of `Sp` is known for it", which names neither what the value is nor the repair.
#[test]
fn what_pairing_refuses() {
    let mut interp = interp();
    let kb = interp.kb_mut();
    let sk_int = ty(kb, "test.io.Sk[T = anthill.prelude.Int64]");
    let cart = built(kb, "test.io.Cart.cart", 1);
    term_ser::instance_of(kb, &cart, &sk_int).expect("`Cart` provides `Sk[T = Int64]`");
    let bike = built(kb, "test.io.Bike.bike", 1);
    let err = term_ser::instance_of(kb, &bike, &sk_int).expect_err("`Bike` at `Sk[T = Int64]`");
    assert!(no_instance(&err).contains("it is no"), "{err}");

    let car_ty = ty(kb, "test.io.Car");
    let car = built(kb, "test.io.Car.car", 1);
    let err = term_ser::instance_of(kb, &car, &car_ty).expect_err("Car is no abstract sort");
    assert!(no_instance(&err).contains("is no sort with abstract values"), "{err}");
    let int = ty(kb, "anthill.prelude.Int64");
    let err = term_ser::instance_of(kb, &Value::Int(1), &int).expect_err("Int64 is no abstract sort");
    assert!(no_instance(&err).contains("is no sort with abstract values"), "{err}");

    let sp = ty(kb, "test.io.Sp");
    let pair = term_ser::instance_of(kb, &car, &sp).expect("car pairs");
    let err = term_ser::instance_of(kb, &pair, &sp).expect_err("a pair already");
    assert!(no_instance(&err).contains("a pair already"), "{err}");
}
