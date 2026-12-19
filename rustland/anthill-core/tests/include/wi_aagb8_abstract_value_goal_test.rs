//! WI-20261129-AAGB8 — A GOAL HOLDING A VALUE OF AN ABSTRACT TYPE, AS `decode_value` READS IT.
//!
//! A value at a sort with abstract values (proposal 073 §2: a spec `Sp` its providers `Car` and
//! `Van` provide) is read by `term_ser::decode_value` as the pair `Instance(dict, value)`, the
//! one a call takes. A host that checks traces (anthill-traces) builds goals over such values term
//! to term, and every one was refused by the typer — `type mismatch in <bottom>.expr: expected
//! surface expression, got bottom / post-elaboration form` — the pair's dictionary read as the
//! construction an elaborated body holds under the same functor.
//!
//! Decided with the user (2026-12-02):
//! * `=` at a sort with abstract values is the equality the program declares for it (here the
//!   witness `SpEq provides PartialEq[T = Sp]`, which compares through `Sp`'s own operations),
//!   and is refused where none is declared, as in an operation body: nothing compares two
//!   instances by which provider built them.
//! * A pair names its provider, not the sort it is held at, so its type is its place's — a
//!   parameter or a field typed at the sort, or a query variable declared at it (`?x: Sp`, with
//!   `?x <=> pair`, WI-20261124-C6VN0). A pair no place types (`PartialEq.eq(p, p)`, its `T`
//!   free) is refused, saying to give it one.
//!
//! What changed, each with the rows its back-out fails (MEASURED one at a time, listed at the
//! end of this file): the typer types a pair at its place and holds it to the place as
//! `term_ser::as_instance` does (D1); an entity constructor written as an application gives a
//! field holding a pair the field's type (D2); a query does not refuse a call the typer pinned
//! to its member, which read a sort with abstract values as no carrier (D3); and a query's call
//! of a spec operation on an instance reads the instance's own dictionary, as a rule body's
//! does, where the carrier is a pair, a call's result or a variable the query declares (D4).
//! Beside them: a dictionary node lowers to its term, so a proof can write a goal holding a pair;
//! and `=` at a sort with abstract values that declares none is refused naming the sort, in a
//! rule body at load (where it had failed only when it ran) and in a query.

use anthill_core::eval::Value;
use anthill_core::kb::execute::{ExecuteOptions, LowerError, Refutation};
use anthill_core::kb::load::QueryPattern;
use anthill_core::kb::node_occurrence::{for_each_child, Expr};
use anthill_core::kb::resolve::ResolveConfig;
use anthill_core::kb::term::{TermId, Var};
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;
use anthill_core::persistence::print::TermPrinter;
use anthill_core::persistence::term_ser::{self, CodecOptions};

use crate::common::{assert_refused_naming, load_kb_with, query_pattern_term, run_time_goals};

/// `Sp` and two providers; `SpEq` gives `Sp` an equality through `Sp.size`, so two cars are
/// equal (both 40) though their values differ, and a car and a van are not.
const SRC: &str = r#"
namespace aagb8
  import anthill.prelude.{Int64, Bool, PartialEq}

  sort Sp
    operation size(s: Sp) -> Int64
  end
  sort SpEq
    provides PartialEq[T = Sp]
    operation eq(a: Sp, b: Sp) -> Bool = Sp.size(a) = Sp.size(b)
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
  -- A sort with abstract values `Car` does not provide.
  sort Sp2
    operation k(s: Sp2) -> Int64
  end

  entity Holder(x: Sp)

  operation mkCar() -> Sp = car(n: 1)
  operation mkCar2() -> Sp = car(n: 2)
  operation mkVan() -> Sp = van(n: 1)
  operation hold(s: Sp) -> Holder = Holder(x: s)

  -- A relation whose column is at `Sp`: its answers are instances.
  rule src(?s) :- ?s <=> mkCar()
end
"#;

/// The same, with no equality declared for `Sp`.
const NO_EQ: &str = r#"
namespace aagb8n
  import anthill.prelude.{Int64}
  sort Sp
    operation size(s: Sp) -> Int64
  end
  sort Car
    entity car(n: Int64)
    provides Sp
    operation size(c: Car) -> Int64 = 40
  end
  entity Holder(x: Sp)
end
"#;

const EQ: &str = "anthill.prelude.PartialEq.eq";

fn sym(kb: &KnowledgeBase, qn: &str) -> anthill_core::intern::Symbol {
    kb.try_resolve_symbol(qn).unwrap_or_else(|| panic!("`{qn}` resolves"))
}

/// The term `decode_value` reads from `json` at the type `ty`, with its default options — for a
/// value at `Sp`, the pair.
fn decode(kb: &mut KnowledgeBase, json: &str, ty: &str) -> TermId {
    let ty = term_ser::type_from_text(kb, ty).unwrap_or_else(|e| panic!("`{ty}`: {e}"));
    let json: serde_json::Value = serde_json::from_str(json).expect("json");
    term_ser::decode_value(kb, &json, &ty, CodecOptions::default()).unwrap_or_else(|e| panic!("{e}"))
}

/// `functor(pos…, named…)`, built term to term as a host builds a goal.
fn app(kb: &mut KnowledgeBase, functor: &str, pos: Vec<Value>, named: Vec<(&str, Value)>) -> Value {
    let f = sym(kb, functor);
    let named = named.into_iter().map(|(k, v)| (kb.intern(k), v)).collect();
    kb.fn_value(f, pos, named)
}

fn logical(kb: &mut KnowledgeBase, ctor: &str, fields: Vec<(&str, Value)>) -> Value {
    app(kb, &format!("anthill.reflect.LogicalQuery.{ctor}"), Vec::new(), fields)
}

/// One `pattern_query` per goal, joined by `conjunction`.
fn conj(kb: &mut KnowledgeBase, goals: Vec<Value>) -> Value {
    let mut parts: Vec<Value> = goals.into_iter().map(|g| logical(kb, "pattern_query", vec![("term", g)])).collect();
    let mut q = parts.pop().expect("a query has a goal");
    while let Some(left) = parts.pop() {
        q = logical(kb, "conjunction", vec![("left", left), ("right", q)]);
    }
    q
}

/// The variable `?name` of `goals`.
fn var(kb: &KnowledgeBase, goals: &[QueryPattern], name: &str) -> Value {
    let mut stack: Vec<QueryPattern> = goals.to_vec();
    while let Some(n) = stack.pop() {
        let Some(expr) = n.as_expr() else { continue };
        if let Expr::Var(Var::Global(vid)) = expr {
            if kb.local_name_of(vid.name()) == name {
                return Value::Var(Var::Global(*vid));
            }
        }
        for_each_child(expr, |c| stack.push(c.clone()));
    }
    panic!("the goals hold `?{name}`")
}

/// The query `goals` (text over `?` variables), each `?v` of `binds` bound to its value term to
/// term (`?v <=> value`, ahead of the goals), each `?v: T` of `declared` declared with
/// `typed_query` — how a host binds a step's values and decides a clause over them.
fn bound(kb: &mut KnowledgeBase, declared: &[(&str, &str)], binds: &[(&str, TermId)], goals: &[&str]) -> Value {
    bound_with_goals(kb, declared, binds, goals).0
}

/// [`bound`], with the goals it was built of, whose variables are the query's.
fn bound_with_goals(
    kb: &mut KnowledgeBase,
    declared: &[(&str, &str)],
    binds: &[(&str, TermId)],
    goals: &[&str],
) -> (Value, Vec<QueryPattern>) {
    let written = run_time_goals(kb, goals);
    let mut parts = Vec::new();
    for (name, value) in binds {
        let v = var(kb, &written, name);
        parts.push(app(kb, "anthill.kernel.unify", vec![v, Value::term(*value)], Vec::new()));
    }
    parts.extend(written.iter().map(|g| Value::Node(g.clone())));
    let mut q = conj(kb, parts);
    for (name, ty) in declared {
        let v = var(kb, &written, name);
        let ty = term_ser::type_from_text(kb, ty).unwrap_or_else(|e| panic!("`{ty}`: {e}"));
        q = logical(kb, "typed_query", vec![("var", v), ("type", Value::term(ty)), ("query", q)]);
    }
    (q, written)
}

/// The verdict of `q` through the typed refutation: `"answered"`, `"refuted"`, `"undecided"`, or
/// `"refused: …"`.
fn verdict(kb: &mut KnowledgeBase, q: &Value) -> String {
    match kb.refute_typed_logical_query_with(q, &ExecuteOptions::default()) {
        Err(e) => format!("refused: {e}"),
        Ok(outcome) => match outcome.verdict {
            Refutation::Answered(_) => "answered".to_string(),
            Refutation::Refuted(_) => "refuted".to_string(),
            Refutation::Undecided(_) => "undecided".to_string(),
        },
    }
}

/// The definite answers of `q` through the typed execute, each answer's value of `?out` printed
/// where `out` names one; refused as the execute refuses it. A conditional answer fails the row.
fn answers(kb: &mut KnowledgeBase, q: &Value, out: Option<&Value>) -> Result<Vec<String>, LowerError> {
    let mut stream = kb.execute_typed_logical_query_with(q, &ExecuteOptions::default())?;
    let mut found = Vec::new();
    while let Some(answer) = stream.next_solution(kb).expect("the search does not fault") {
        assert!(answer.is_definite(), "every answer is definite");
        found.push(out.map_or_else(String::new, |o| {
            let v = kb.reify_value(o, &answer.subst);
            TermPrinter::new(kb).print_value(&v)
        }));
    }
    Ok(found)
}

fn refusal(kb: &mut KnowledgeBase, q: &Value) -> String {
    match kb.execute_typed_logical_query_with(q, &ExecuteOptions::default()) {
        Err(e) => e.to_string(),
        Ok(_) => panic!("the query is refused"),
    }
}

/// The definite answers of the written query `pattern`, typed where it is read.
fn written(kb: &mut KnowledgeBase, pattern: &str) -> usize {
    let goal = query_pattern_term(kb, pattern);
    kb.resolve_typed(&goal, &ResolveConfig::default()).iter().filter(|s| s.is_definite()).count()
}

/// A fresh variable `?name`, a goal's unbound output.
fn fresh(kb: &mut KnowledgeBase, name: &str) -> Value {
    let name = kb.intern(name);
    Value::Var(Var::Global(kb.fresh_var(name)))
}

struct Values {
    /// `{"car": 1}`, `{"car": 2}` and `{"van": 1}` read at `Sp`.
    car1: TermId,
    car2: TermId,
    van1: TermId,
}

fn values(kb: &mut KnowledgeBase) -> Values {
    Values {
        car1: decode(kb, r#"{"car": 1}"#, "aagb8.Sp"),
        car2: decode(kb, r#"{"car": 2}"#, "aagb8.Sp"),
        van1: decode(kb, r#"{"van": 1}"#, "aagb8.Sp"),
    }
}

/// DONE WHEN (1) — `=` over two pairs bound to variables declared at `Sp` is the declared
/// equality: two cars are equal (`SpEq` compares sizes, 40 and 40) though their values differ,
/// which `===` refutes — the control that `SpEq` decided, not the structure — and a car and a van
/// are not. Through the typed execute and the refutation alike. Each was refused before, the pair
/// aside: the query read `Sp` as no carrier and refused the call the typer had pinned to
/// `SpEq.eq` ("a type nothing fixes").
#[test]
fn equality_at_declared_variables_is_the_declared_equality() {
    let mut kb = load_kb_with(SRC);
    let v = values(&mut kb);
    let sp = [("a", "aagb8.Sp"), ("b", "aagb8.Sp")];
    for (a, b, compare, expected) in [
        (v.car1, v.car1, format!("{EQ}(?a, ?b)"), "answered"),
        (v.car1, v.car2, format!("{EQ}(?a, ?b)"), "answered"),
        (v.car1, v.van1, format!("{EQ}(?a, ?b)"), "refuted"),
        (v.car1, v.car2, "?a === ?b".to_string(), "refuted"),
    ] {
        let q = bound(&mut kb, &sp, &[("a", a), ("b", b)], &[&compare]);
        assert_eq!(verdict(&mut kb, &q), expected, "`{compare}`");
        let n = answers(&mut kb, &q, None).unwrap_or_else(|e| panic!("`{compare}` types: {e}")).len();
        assert_eq!(n, usize::from(expected == "answered"), "`{compare}` through the execute");
    }
}

/// A pair no place types is refused, naming it and saying how to give it a type: under
/// `PartialEq.eq`, whose `T` nothing fixes. Its dictionary says `Car`, which provides more than one
/// spec as well as `Sp`, so nothing is read from it.
#[test]
fn a_pair_no_place_types_is_refused() {
    let mut kb = load_kb_with(SRC);
    let v = values(&mut kb);
    let goal = app(&mut kb, EQ, vec![Value::term(v.car1), Value::term(v.car1)], Vec::new());
    let q = conj(&mut kb, vec![goal]);
    let why = refusal(&mut kb, &q);
    assert_refused_naming(
        &[why],
        &["Instance.place", "Instance(Dictionary(impl: Car, ops: (_1: (size, size))), car(n: 1))", "no type", "`?x: Sp`"],
        "a bare pair under `eq`",
    );
}

/// A pair at a parameter typed `Sp` takes its type there, and the call reads the pair's own
/// dictionary: `Sp.size(<car>, ?n)` answers `Car`'s 40, `Sp.size(<van>, ?n)` `Van`'s 2.
#[test]
fn a_pair_at_a_parameter_takes_its_type_there() {
    let mut kb = load_kb_with(SRC);
    let v = values(&mut kb);
    for (pair, expected) in [(v.car1, "40"), (v.van1, "2")] {
        let n = fresh(&mut kb, "n");
        let goal = app(&mut kb, "aagb8.Sp.size", vec![Value::term(pair), n.clone()], Vec::new());
        let q = conj(&mut kb, vec![goal]);
        let got = answers(&mut kb, &q, Some(&n)).unwrap_or_else(|e| panic!("`Sp.size` types: {e}"));
        assert_eq!(got, [expected]);
    }
}

/// DONE WHEN (2) — pairs in an entity's field, compared whole as a state is: `Holder(x: <car>)`
/// and `Holder(x: <car 2>)` are equal by `Holder`'s derived equality, which compares `x` by
/// `SpEq`; a car's and a van's holders are not. Written in the goal (the field is the pair's
/// place) and bound to variables declared `Holder`.
#[test]
fn pairs_in_a_field_compare_as_a_whole() {
    let mut kb = load_kb_with(SRC);
    let v = values(&mut kb);
    let holders = |kb: &mut KnowledgeBase, a: TermId, b: TermId| {
        let ha = app(kb, "aagb8.Holder", Vec::new(), vec![("x", Value::term(a))]);
        let hb = app(kb, "aagb8.Holder", Vec::new(), vec![("x", Value::term(b))]);
        (ha, hb)
    };
    for (a, b, expected) in [(v.car1, v.car2, "answered"), (v.car1, v.van1, "refuted")] {
        let (ha, hb) = holders(&mut kb, a, b);
        let goal = app(&mut kb, EQ, vec![ha.clone(), hb.clone()], Vec::new());
        let q = conj(&mut kb, vec![goal]);
        assert_eq!(verdict(&mut kb, &q), expected, "written in the goal");
        let (ta, tb) = (kb.alloc_from_value(&ha).expect("a term"), kb.alloc_from_value(&hb).expect("a term"));
        let decl = [("h", "aagb8.Holder"), ("k", "aagb8.Holder")];
        let q = bound(&mut kb, &decl, &[("h", ta), ("k", tb)], &[&format!("{EQ}(?h, ?k)")]);
        assert_eq!(verdict(&mut kb, &q), expected, "bound to variables declared `Holder`");
    }
    // The same state read whole by the codec.
    let read = decode(&mut kb, r#"{"Holder": {"x": {"car": 1}}}"#, "aagb8.Holder");
    let goal = app(&mut kb, EQ, vec![Value::term(read), Value::term(read)], Vec::new());
    let q = conj(&mut kb, vec![goal]);
    assert_eq!(verdict(&mut kb, &q), "answered", "a state the codec read");
}

/// DONE WHEN (3) — a `requires` clause over a parameter at `Sp`, decided on a pair: `Sp.size(x) =
/// 40` holds of a car and not of a van, and `x = x` holds of each, by `SpEq`. The parameter is a
/// variable declared at `Sp` and bound to the pair, as a host decides a step's clause. Unbound,
/// the read waits and the clause is undecided, not refuted.
#[test]
fn a_requires_clause_over_a_parameter_at_sp_is_decided() {
    let mut kb = load_kb_with(SRC);
    let v = values(&mut kb);
    let sp = [("x", "aagb8.Sp")];
    for (pair, clause, expected) in [
        (Some(v.car1), "aagb8.Sp.size(?x) = 40", "answered"),
        (Some(v.van1), "aagb8.Sp.size(?x) = 40", "refuted"),
        (None, "aagb8.Sp.size(?x) = 40", "undecided"),
        (Some(v.car1), "?x = ?x", "answered"),
        (Some(v.van1), "?x = ?x", "answered"),
    ] {
        let binds: Vec<(&str, TermId)> = pair.map(|p| ("x", p)).into_iter().collect();
        let q = bound(&mut kb, &sp, &binds, &[clause]);
        assert_eq!(verdict(&mut kb, &q), expected, "`{clause}` over {pair:?}");
    }
}

/// DONE WHEN (1), its second route — a written query over values an operation body builds, typed
/// where it is read: two cars `mkCar()` and `mkCar2()` are equal, a car and a van are not, and so
/// are holders of them. Refused before, as the declared variables were.
#[test]
fn a_written_query_over_values_an_operation_body_builds() {
    let mut kb = load_kb_with(SRC);
    for (pattern, expected) in [
        (format!("{EQ}(aagb8.mkCar(), aagb8.mkCar2())"), 1),
        (format!("{EQ}(aagb8.mkCar(), aagb8.mkVan())"), 0),
        (format!("{EQ}(aagb8.hold(aagb8.mkCar()), aagb8.hold(aagb8.mkCar2()))"), 1),
        (format!("{EQ}(aagb8.hold(aagb8.mkCar()), aagb8.hold(aagb8.mkVan()))"), 0),
    ] {
        assert_eq!(written(&mut kb, &pattern), expected, "`{pattern}`");
    }
}

/// A pair is held to its place as `term_ser::as_instance` holds one: a car paired with `Van`'s
/// dictionary (hand-made) is refused at `Sp`, where it would run `Van.size` on a car; and a car's
/// pair at `Sp2`, which `Car` does not provide, is refused.
#[test]
fn a_pair_that_does_not_fit_its_place_is_refused() {
    let mut kb = load_kb_with(SRC);
    let v = values(&mut kb);
    let vans_dict = TermView::pos_arg(&Value::term(v.van1), &kb, 0).expect("a pair's dictionary").to_value();
    let car = TermView::pos_arg(&Value::term(v.car1), &kb, 1).expect("a pair's value").to_value();
    let forged = app(&mut kb, "anthill.realization.runtime.Instance", vec![vans_dict, car], Vec::new());
    let n = fresh(&mut kb, "n");
    let goal = app(&mut kb, "aagb8.Sp.size", vec![forged, n], Vec::new());
    let q = conj(&mut kb, vec![goal]);
    let why = refusal(&mut kb, &q);
    assert_refused_naming(&[why], &["Instance.place", "fits its place", "Van"], "a car with `Van`'s dictionary");

    let n = fresh(&mut kb, "n");
    let goal = app(&mut kb, "aagb8.Sp2.k", vec![Value::term(v.car1), n], Vec::new());
    let q = conj(&mut kb, vec![goal]);
    let why = refusal(&mut kb, &q);
    assert_refused_naming(&[why], &["Instance.place", "`Sp2`"], "a car's pair at `Sp2`");
}

/// With no equality declared for `Sp`, `=` at it is refused, as in an operation body (`Sp`
/// provides no `PartialEq`), and so is `=` over a `Holder`, which derives none from its field.
#[test]
fn without_a_declared_equality_eq_at_sp_is_refused() {
    let mut kb = load_kb_with(NO_EQ);
    let car = decode(&mut kb, r#"{"car": 1}"#, "aagb8n.Sp");
    let q = bound(
        &mut kb,
        &[("a", "aagb8n.Sp"), ("b", "aagb8n.Sp")],
        &[("a", car), ("b", car)],
        &[&format!("{EQ}(?a, ?b)")],
    );
    let why = refusal(&mut kb, &q);
    assert_refused_naming(&[why], &["`aagb8n.Sp` provides no `anthill.prelude.PartialEq`"], "`=` at `Sp`");
    let h = app(&mut kb, "aagb8n.Holder", Vec::new(), vec![("x", Value::term(car))]);
    let goal = app(&mut kb, EQ, vec![h.clone(), h], Vec::new());
    let q = conj(&mut kb, vec![goal]);
    let why = refusal(&mut kb, &q);
    assert_refused_naming(&[why], &["aagb8n.Holder", "provides no", "PartialEq"], "`=` over a `Holder`");
}

/// A rule body's `=` at `Sp` is refused at load where `Sp` declares no equality, as an operation
/// body's is: it loaded, and failed where it ran ("compares two values with no `eq` member"). With
/// `SpEq` declared it loads, and decides over pairs.
#[test]
fn a_rule_body_equality_at_sp_is_the_declared_one() {
    let at_the_end = NO_EQ.rfind("end").expect("the namespace ends");
    let undeclared = format!("{}  rule same(?a: Sp, ?b: Sp) :- ?a = ?b\nend\n", &NO_EQ[..at_the_end]);
    assert_refused_naming(
        &crate::common::load_errors_of(&undeclared),
        &["`aagb8n.Sp` provides no `anthill.prelude.PartialEq`"],
        "`?a = ?b` at `Sp` with no equality declared",
    );
    let declared = SRC.replacen("  rule src(?s)", "  rule same(?a: Sp, ?b: Sp) :- ?a = ?b\n  rule src(?s)", 1);
    let mut kb = load_kb_with(&declared);
    let v = values(&mut kb);
    for (a, b, expected) in [(v.car1, v.car2, "answered"), (v.car1, v.van1, "refuted")] {
        let goal = app(&mut kb, "aagb8.same", vec![Value::term(a), Value::term(b)], Vec::new());
        let q = conj(&mut kb, vec![goal]);
        assert_eq!(verdict(&mut kb, &q), expected);
    }
}

/// A query's variable only another goal's column puts at `Sp` stays refused at a call on it, as
/// at a relation's column (073 §6.2: a query has no caller to pass the instance, and another of
/// its goals is none): `src(?s), Sp.size(?s, ?n)`. Only a variable the query declares at `Sp` is
/// read as an instance at such a call (`a_requires_clause_over_a_parameter_at_sp_is_decided`).
#[test]
fn a_variable_only_a_column_types_stays_refused() {
    let mut kb = load_kb_with(SRC);
    let q = bound(&mut kb, &[], &[], &["aagb8.src(?s)", "aagb8.Sp.size(?s, ?n)"]);
    let why = refusal(&mut kb, &q);
    assert_refused_naming(&[why], &["aagb8.Sp.size", "a type nothing fixes"], "`?s` typed by `src`'s column");
}

// BACK-OUTS, MEASURED one at a time over these rows (the source patched, a binary of this file
// alone run, the source restored and checked by hash). Each change fails a row; every row fails
// under some back-out.
//
// * D1, the typer's pair arm (`visit.rs`, `type_instance_pair`) taken out: the pair's dictionary
//   is typed as a construction again ("expected surface expression, got bottom") —
//   `a_pair_at_a_parameter_takes_its_type_there`, `a_pair_no_place_types_is_refused`,
//   `a_pair_that_does_not_fit_its_place_is_refused`, `pairs_in_a_field_compare_as_a_whole`,
//   `without_a_declared_equality_eq_at_sp_is_refused` fail.
// * D2, an entity constructor's field hint to a pair (`instance_pair_field_hints`): the pair under
//   `Holder(x: …)` has no place — `pairs_in_a_field_compare_as_a_whole`,
//   `without_a_declared_equality_eq_at_sp_is_refused` fail.
// * D3, a query's pinned call not left to a clause (`calls_left_to_a_clause`'s `PinNow` arm):
//   `=` at `Sp` is refused "a type nothing fixes" — `equality_at_declared_variables_is_the_declared_equality`,
//   `a_requires_clause_over_a_parameter_at_sp_is_decided`,
//   `a_written_query_over_values_an_operation_body_builds` fail.
// * D4, the query's read of an instance's dictionary (`weave_query_instance_reads`): `Sp.size` on
//   a pair or a declared variable is refused — `a_pair_at_a_parameter_takes_its_type_there`,
//   `a_requires_clause_over_a_parameter_at_sp_is_decided` fail.
// * D4's declared-only condition (`no_undeclared_variable`) dropped: `src(?s), Sp.size(?s, ?n)`
//   answers — `a_variable_only_a_column_types_stays_refused` fails.
// * The pair held to its place by `as_instance` (in `type_instance_pair`) replaced by `Ok`: a car
//   with `Van`'s dictionary runs `Van.size` — `a_pair_that_does_not_fit_its_place_is_refused` fails.
// * A dictionary node's term (`try_occurrence_to_term`'s `Expr::Dictionary` arm) taken out: a
//   refutation over a goal holding a pair faults ("a goal has no term form to write in a proof")
//   and reads as undecided — `equality_at_declared_variables_is_the_declared_equality`,
//   `a_requires_clause_over_a_parameter_at_sp_is_decided`, `pairs_in_a_field_compare_as_a_whole`,
//   `a_rule_body_equality_at_sp_is_the_declared_one` fail.
// * The refusal of `=` at a sort with abstract values that declares no equality
//   (`check_one_spec_op_requirement`, which a query's calls are checked by too): a rule body's
//   loads and faults where it runs, a query's is refused "give the argument a known type" —
//   `a_rule_body_equality_at_sp_is_the_declared_one`, `without_a_declared_equality_eq_at_sp_is_refused`
//   and `wi818_executable_backing_test::sld_head_law_still_proves_once` (`=` over two streams) fail.
