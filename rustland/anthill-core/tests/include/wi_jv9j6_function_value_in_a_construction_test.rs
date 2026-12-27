//! WI-20261020-JV9J6 — A FUNCTION VALUE WRITTEN IN A CONSTRUCTION IS TYPED AT THE INSTANCE THE
//! CONSTRUCTION STANDS AT, at any depth (kernel-language §5.4: "A lambda or an operation name in
//! a construction's field is typed at the instance the construction states, by its bracket or by
//! the type it is expected at, the field written by name or by position").
//!
//! The ticket was filed on 9a33a2c4 for a construction passed straight to a call. That depth
//! answers since WI-20261105-89J6K; one construction, tuple or literal further in, and anywhere
//! in a clause, it did not. A construction that mixes positional and named arguments is the
//! second half: it was typed at other fields than it fills.
//!
//! ── WHICH ROWS FAIL WHEN EACH PART IS BACKED OUT — measured 2026-12-27, one at a time ──
//!
//! * The gate asked one construction deep (`instance_types_a_function_value_in`):
//!   [`a_construction_inside_a_construction_types_the_function_value_in_it`],
//!   [`a_literal_or_a_tuple_in_between_carries_the_instance`].
//! * The instance not handed on to what is written further in (`Env::typed_at`): those two and
//!   [`a_clause_types_it_as_an_operation_body_does`]; not handed to a literal, the last two of the
//!   three; not handed to a tuple, [`a_literal_or_a_tuple_in_between_carries_the_instance`].
//! * A clause's construction giving its fields no instance (`function_value_field_hints`):
//!   [`a_clause_types_it_as_an_operation_body_does`].
//! * The instance handed on as an EXPECTATION, as the first two cuts did:
//!   [`an_instance_does_not_declare_a_literals_element_type`].
//! * A positional argument typed at the field of its own index: in the check
//!   (`check_constructor_iter`), both mixed rows; in the field's hint, and in the walk that
//!   pairs a value with its dictionary (`constructor_fields`), each
//!   [`a_mixed_construction_is_typed_at_the_fields_it_fills`].
//!
//! [`a_construction_passed_to_a_call_types_the_function_value_in_it`] passes under every one of
//! them, by design: it is the ticket's acceptance, and the control that its own spellings did
//! not move.

use crate::common::{assert_refused_naming, interp_for, load_errors_of, load_kb_with, query_unary, show_value};
use anthill_core::eval::HostValue;

/// `dsc` requires what one provision answers, so a binder typed at nothing is refused there;
/// `tyOf` answers the type it is called at, so its answer IS the instance the lambda was typed
/// at (`?` where nothing said one: 077 S3b); `q.n` in a lambda reads its binder's type and
/// requires nothing.
const DECLS: &str = r#"
  import anthill.prelude.{Cell, Int64, String, Type, Option, List, some, none, cons, nil}
  import anthill.reflect.{TypeValue}
  import anthill.kernel.{unify}
  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]
  sort Desc[P]
    operation desc(x: P) -> Int64
  end
  sort IntDesc
    provides Desc[P = Int64]
    operation desc(x: Int64) -> Int64 = x + 100
  end
  operation dsc[B](x: B) -> Int64 requires Desc[P = B] = Desc.desc(x)

  sort H[A]
    entity h(f: (x: A) -> Type)
  end
  operation apply(v: H[A = Int64]) -> Type =
    match v
      case h(g) -> g(1)
  operation mkh() -> H[A = Int64] = h(f: lambda (x) -> tyOf(x))
  operation applyG[X](y: X, v: H[A = X]) -> Type =
    match v
      case h(g) -> g(y)
  sort HD[A]
    entity hd(f: (x: A) -> Int64)
  end
  operation applyD(v: HD[A = Int64]) -> Int64 =
    match v
      case hd(g) -> g(1)
  sort Foo
    entity foo(n: Int64)
  end
  sort K[A]
    entity k(f: (q: A) -> Int64)
  end
  operation runK(v: K[A = Foo]) -> Int64 =
    match v
      case k(g) -> g(foo(n: 7))
  operation applyO(o: Option[T = (x: Int64) -> Type]) -> Type =
    match o
      case some(g) -> g(1)
      case none() -> String

  sort Box[V]
    entity box(v: V)
  end
  sort W[E]
    entity w(i: H[A = E])
  end
  sort HL[A]
    entity hl(fs: List[T = (x: A) -> Type])
  end
  sort TT[A]
    entity tt(p: (a: H[A = A], b: Int64))
  end
  operation applyB(b: Box[V = H[A = Int64]]) -> Type =
    match b
      case box(v) -> apply(v)
  operation applyBG[X](y: X, b: Box[V = H[A = X]]) -> Type =
    match b
      case box(v) -> applyG(y, v)
  operation applyBB(b: Box[V = Box[V = H[A = Int64]]]) -> Type =
    match b
      case box(v) -> applyB(v)
  operation applyBD(b: Box[V = HD[A = Int64]]) -> Int64 =
    match b
      case box(v) -> applyD(v)
  operation runBK(b: Box[V = K[A = Foo]]) -> Int64 =
    match b
      case box(v) -> runK(v)
  operation applyW(b: W[E = Int64]) -> Type =
    match b
      case w(v) -> apply(v)
  operation applyOO(o: Option[T = Option[T = (x: Int64) -> Type]]) -> Type =
    match o
      case some(i) -> applyO(i)
      case none() -> String
  operation applyLH(l: List[T = H[A = Int64]]) -> Type =
    match l
      case cons(v, r) -> apply(v)
      case nil() -> String
  operation applyBL(b: Box[V = List[T = H[A = Int64]]]) -> Type =
    match b
      case box(l) -> applyLH(l)
  operation applyFs(gs: List[T = (x: Int64) -> Type]) -> Type =
    match gs
      case cons(g, r) -> g(1)
      case nil() -> String
  operation applyHL(v: HL[A = Int64]) -> Type =
    match v
      case hl(gs) -> applyFs(gs)
  sort LL[A]
    entity ll(fss: List[T = List[T = (x: A) -> Type]])
  end
  sort TL[A]
    entity tl(p: (fs: List[T = (x: A) -> Type], n: Int64))
  end
  operation applyLL(v: LL[A = Int64]) -> Type =
    match v
      case ll(gss) ->
        match gss
          case cons(gs, r) -> applyFs(gs)
          case nil() -> String
  operation applyTL(v: TL[A = Int64]) -> Type =
    match v
      case tl(p) -> applyFs(p.fs)
  operation applyT(t: (a: H[A = Int64], b: Int64)) -> Type = apply(t.a)
  operation applyTT(v: TT[A = Int64]) -> Type =
    match v
      case tt(p) -> applyT(p)
  operation applyBT(v: Box[V = (a: H[A = Int64], b: Int64)]) -> Type =
    match v
      case box(p) -> applyT(p)
  operation applyBBT(v: Box[V = Box[V = (a: H[A = Int64], b: Int64)]]) -> Type =
    match v
      case box(p) -> applyBT(p)
"#;

const AT_INT: &str = "Cell[V = Int64]";
const AT_STRING: &str = "Cell[V = String]";

/// Load `rows`' operations beside [`DECLS`] and call each: `(result type, body, answer)`.
fn each_answers(ns: &str, rows: &[(&str, &str, &str)]) {
    let ops: String = rows
        .iter()
        .enumerate()
        .map(|(i, (ty, body, _))| format!("  operation go{i}() -> {ty} = {body}\n"))
        .collect();
    let mut interp = interp_for(&format!("namespace {ns}\n{DECLS}\n{ops}end\n"));
    let wrong: Vec<String> = rows
        .iter()
        .enumerate()
        .filter_map(|(i, (_, body, want))| {
            let got = match interp.call(&format!("{ns}.go{i}"), &HostValue::all(&[])) {
                Ok(h) => show_value(interp.kb(), &h.value),
                Err(e) => format!("{e:?}"),
            };
            (got != *want).then(|| format!("`{body}` answered {got}, not {want}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// THE TICKET'S OWN PROGRAMS, and the spellings it says must not move. They answer since
/// WI-20261105-89J6K (its `a_function_value_is_typed_at_the_instance_its_call_fixes` holds two of
/// them); refused before it, at a call where the bracket, the result type and the annotation
/// loaded.
#[test]
fn a_construction_passed_to_a_call_types_the_function_value_in_it() {
    each_answers(
        "test.jv9j6.straight",
        &[
            ("Type", "apply(h(f: lambda (x) -> tyOf(x)))", AT_INT),
            ("Type", "apply(h(lambda (x) -> tyOf(x)))", AT_INT),
            ("Int64", "runK(k(f: lambda (q) -> q.n))", "7"),
            ("Type", "applyO(some(lambda (x) -> tyOf(x)))", AT_INT),
            ("Int64", "applyD(hd(f: lambda (x) -> dsc(x)))", "101"),
            ("Type", "apply(h(f: tyOf))", AT_INT),
            ("Type", "applyO(some(tyOf))", AT_INT),
            ("Type", "apply(h[A = Int64](f: lambda (x) -> tyOf(x)))", AT_INT),
            ("Type", "apply(mkh())", AT_INT),
            ("Type", "\n    let v: H[A = Int64] = h(f: lambda (x) -> tyOf(x))\n    apply(v)", AT_INT),
        ],
    );
}

/// ONE CONSTRUCTION FURTHER IN, however the outer one's instance is stated: by the parameter,
/// a bracket, an annotation, a sibling argument; through a field typed at the sort's parameter
/// (`box`, `some`) and one that names a sort at it (`w`).
#[test]
fn a_construction_inside_a_construction_types_the_function_value_in_it() {
    each_answers(
        "test.jv9j6.nested",
        &[
            ("Int64", "applyBD(box(hd(f: lambda (x) -> dsc(x))))", "101"),
            ("Int64", "runBK(box(k(f: lambda (q) -> q.n)))", "7"),
            ("Type", "applyB(box(h(f: lambda (x) -> tyOf(x))))", AT_INT),
            ("Type", "applyB(box(v: h(lambda (x) -> tyOf(x))))", AT_INT),
            ("Type", "applyB(box(h(f: tyOf)))", AT_INT),
            ("Type", "applyB(box[V = H[A = Int64]](h(f: lambda (x) -> tyOf(x))))", AT_INT),
            ("Type", "\n    let b: Box[V = H[A = Int64]] = box(h(f: lambda (x) -> tyOf(x)))\n    applyB(b)", AT_INT),
            ("Type", "applyBG(\"s\", box(h(f: lambda (x) -> tyOf(x))))", AT_STRING),
            ("Type", "applyBB(box(box(h(f: lambda (x) -> tyOf(x)))))", AT_INT),
            ("Type", "applyW(w(h(f: lambda (x) -> tyOf(x))))", AT_INT),
            ("Type", "applyW(w(h(f: tyOf)))", AT_INT),
            ("Type", "applyOO(some(some(lambda (x) -> tyOf(x))))", AT_INT),
            ("Type", "applyOO(some(some(tyOf)))", AT_INT),
        ],
    );
}

/// A LITERAL'S ELEMENT AND A TUPLE'S COMPONENT, which declare no field of their own: read off
/// the type the literal or the tuple stands at.
#[test]
fn a_literal_or_a_tuple_in_between_carries_the_instance() {
    each_answers(
        "test.jv9j6.literals",
        &[
            ("Type", "applyHL(hl([lambda (x) -> tyOf(x)]))", AT_INT),
            ("Type", "applyHL(hl([tyOf]))", AT_INT),
            ("Type", "applyHL(hl(cons(tyOf, [lambda (x) -> tyOf(x)])))", AT_INT),
            ("Type", "applyHL(hl(cons(nil(), head: lambda (x) -> tyOf(x))))", AT_INT),
            ("Type", "applyLL(ll([[lambda (x) -> tyOf(x)]]))", AT_INT),
            ("Type", "applyLL(ll(cons([tyOf], nil())))", AT_INT),
            ("Type", "applyTL(tl((fs: [lambda (x) -> tyOf(x)], n: 1)))", AT_INT),
            ("Type", "applyBL(box([h(f: lambda (x) -> tyOf(x))]))", AT_INT),
            ("Type", "applyBL(box(cons(h(f: lambda (x) -> tyOf(x)), nil())))", AT_INT),
            ("Type", "applyT((a: h(f: lambda (x) -> tyOf(x)), b: 1))", AT_INT),
            ("Type", "applyTT(tt((a: h(f: lambda (x) -> tyOf(x)), b: 1)))", AT_INT),
            ("Type", "applyBT(box((a: h(f: lambda (x) -> tyOf(x)), b: 1)))", AT_INT),
            ("Type", "applyBBT(box(box((a: h(f: lambda (x) -> tyOf(x)), b: 1))))", AT_INT),
            // CONTROL: the literal at a parameter whose element type is said outright.
            ("Type", "applyLH([h(f: lambda (x) -> tyOf(x))])", AT_INT),
        ],
    );
}

/// THE INSTANCE TYPES THE FUNCTION VALUES IN A LITERAL AND DOES NOT DECLARE ITS ELEMENT TYPE: a
/// parameter the construction instantiates is its arguments' to say (kernel-language §4.6), in a
/// literal as at a field. Functions that write nothing, at an annotation that says they write
/// `q`, are refused at the annotation in every spelling, and one that writes at `{}` is.
#[test]
fn an_instance_does_not_declare_a_literals_element_type() {
    let src = |row: &str, sort: &str, arg: &str| {
        format!(
            "namespace test.jv9j6.rows
  import anthill.prelude.{{Int64, Cell, Modify, List, Option, some, cons, nil}}
  operation put(c: Cell[V = Int64], n: Int64) -> Int64 effects Modify[c] =
    let _ = Cell.set(c, n)
    n
  sort Arrow
    effects E = ?
    entity ar(g: (z: Cell[V = Int64]) -> Int64 @ {{E}})
  end
  sort Opt
    effects E = ?
    entity op(g: Option[T = (z: Cell[V = Int64]) -> Int64 @ {{E}}])
  end
  sort Lst
    effects E = ?
    entity ls(g: List[T = (z: Cell[V = Int64]) -> Int64 @ {{E}}])
  end
  sort Bx[V]
    entity bx(v: V)
  end
  sort OptLst
    effects E = ?
    entity ol(g: Option[T = List[T = (z: Cell[V = Int64]) -> Int64 @ {{E}}]])
  end
  sort BoxLst
    effects E = ?
    entity bl(g: Bx[V = List[T = (z: Cell[V = Int64]) -> Int64 @ {{E}}]])
  end
  sort BoxTup
    effects E = ?
    entity bt(g: Bx[V = (a: List[T = (z: Cell[V = Int64]) -> Int64 @ {{E}}], n: Int64)])
  end
  operation use(q: Cell[V = Int64]) -> Int64 =
    let b: {sort}[E = {row}] = {arg}
    7
  operation go() -> Int64 = use(Cell.new(1))
end
"
        )
    };
    let pure = "lambda (z: Cell[V = Int64]) -> 2";
    let writes = "lambda (z: Cell[V = Int64]) -> put(q, 5)";
    let spellings = |f: &str| {
        [
            ("Arrow", format!("ar(g: {f})")),
            ("Opt", format!("op(g: some({f}))")),
            ("Lst", format!("ls(g: [{f}])")),
            ("Lst", format!("ls(g: cons({f}, nil()))")),
            // With the literal in another construction.
            ("OptLst", format!("ol(g: some([{f}]))")),
            ("OptLst", format!("ol(g: some(cons({f}, nil())))")),
            ("BoxLst", format!("bl(g: bx(v: [{f}]))")),
            ("BoxTup", format!("bt(g: bx(v: (a: [{f}], n: 1)))")),
        ]
    };
    for (row, f) in [("{Modify[q]}", pure), ("{}", writes)] {
        for (sort, arg) in spellings(f) {
            let errs = load_errors_of(&src(row, sort, &arg));
            assert_refused_naming(&errs, &["b.annotation (let-binding)"], &format!("{arg} at {row}"));
        }
    }
    // CONTROL: the row the functions have.
    for (row, f) in [("{Modify[q]}", writes), ("{}", pure)] {
        for (sort, arg) in spellings(f) {
            let got = crate::common::run_int64(&src(row, sort, &arg), "test.jv9j6.rows.go");
            assert_eq!(got, Ok(7), "{arg} at {row}");
        }
    }
}

/// IN A CLAUSE, where a construction is written as the term that applies its constructor and
/// takes no bracket: a call there is typed as an operation body's is (068 §3).
#[test]
fn a_clause_types_it_as_an_operation_body_does() {
    let rows = [
        "apply(h(f: lambda (x) -> tyOf(x)))",
        "apply(h(lambda (x) -> tyOf(x)))",
        "apply(h(f: tyOf))",
        "applyO(some(lambda (x) -> tyOf(x)))",
        "applyB(box(h(f: lambda (x) -> tyOf(x))))",
        "applyLH([h(f: lambda (x) -> tyOf(x))])",
        "applyHL(hl(fs: [lambda (x) -> tyOf(x)]))",
        "applyHL(hl([tyOf]))",
        "applyHL(hl(cons(nil(), head: lambda (x) -> tyOf(x))))",
        "applyLL(ll([[tyOf]]))",
        "applyT((a: h(f: lambda (x) -> tyOf(x)), b: 1))",
    ];
    let rules: String = rows
        .iter()
        .enumerate()
        .map(|(i, call)| format!("  rule r{i}(?t) :- unify(?t, {call})\n"))
        .collect();
    let mut kb = load_kb_with(&format!("namespace test.jv9j6.clause\n{DECLS}\n{rules}end\n"));
    for (i, call) in rows.iter().enumerate() {
        let got = query_unary(&mut kb, &format!("test.jv9j6.clause.r{i}"));
        let got: Vec<(String, bool)> = got.iter().map(|(v, d)| (show_value(&kb, v), *d)).collect();
        assert_eq!(got, [(AT_INT.to_string(), true)], "`{call}`");
    }
}

// ── A positional argument beside a named one ──────────────────────────────────────────────

/// `two(2, a: 1)` gives 2 to `b` (kernel-language §6.3, "Mixing positional and named
/// arguments"). The construction was BUILT so and TYPED at the field of the argument's own
/// index; both fields of the rows that hold the rule being `Int64` (`wi_1f0qp_…`), nothing told
/// the two apart.
const MIXED: &str = r#"
  import anthill.prelude.{Int64, String, Option, some, none}
  entity plain(a: Int64, b: String)
  entity tri(a: Int64, b: String, c: Option[T = Int64])
  sort Pr[X, Y]
    entity pr(x: X, y: Y)
  end
  operation sndOf(p: Pr[X = Int64, Y = String]) -> String =
    match p
      case pr(x, y) -> y
  sort F[A]
    entity ff(n: String, g: (x: A) -> Int64)
  end
  operation runF(f: F[A = Int64]) -> Int64 =
    match f
      case ff(n, g) -> g(1)
  operation inc(x: Int64) -> Int64 = x + 1
  sort Sp
    operation sz(x: Sp) -> Int64
  end
  sort Car
    entity car(n: Int64)
    provides Sp
    operation sz(x: Car) -> Int64 = x.n
  end
  entity ma(n: Int64, c: Sp)
  operation szOf(m: ma) -> Int64 = Sp.sz(m.c)
  operation bOf(p: plain) -> String = p.b
  operation cOf(t: tri) -> Int64 =
    match t.c
      case some(n) -> n
      case none() -> 0
"#;

#[test]
fn a_mixed_construction_is_typed_at_the_fields_it_fills() {
    let ns = "test.jv9j6.mixed";
    let rows = [
        ("String", "bOf(plain(\"x\", a: 1))", "\"x\""),
        ("String", "sndOf(pr(\"s\", x: 1))", "\"s\""),
        // The `some` a bare value is wrapped in (WI-408) is the one its own field takes.
        ("Int64", "cOf(tri(\"s\", 5, a: 1))", "5"),
        ("Int64", "runF(ff(inc, n: \"s\"))", "2"),
        ("Int64", "runF(ff(lambda (q) -> q + 1, n: \"s\"))", "2"),
        // A value at a field typed at a sort with abstract values is paired there.
        ("Int64", "szOf(ma(car(n: 4), n: 5))", "4"),
        // CONTROLS: not mixed.
        ("String", "bOf(plain(1, \"x\"))", "\"x\""),
        ("String", "bOf(plain(b: \"x\", a: 1))", "\"x\""),
    ];
    let ops: String = rows
        .iter()
        .enumerate()
        .map(|(i, (ty, body, _))| format!("  operation go{i}() -> {ty} = {body}\n"))
        .collect();
    let mut interp = interp_for(&format!("namespace {ns}\n{MIXED}\n{ops}end\n"));
    for (i, (_, body, want)) in rows.iter().enumerate() {
        let got = interp
            .call(&format!("{ns}.go{i}"), &HostValue::all(&[]))
            .map(|h| h.value)
            .unwrap_or_else(|e| panic!("`{body}`: {e:?}"));
        assert_eq!(show_value(interp.kb(), &got), *want, "`{body}`");
    }
}

/// THE WRONG ACCEPTANCE: `plain(2, a: 1)` loaded, `2` being checked against `a: Int64` and
/// stored in `b: String`, and an operation declared `-> String` answered the `Int64` 2. The
/// field named is the one the argument fills.
#[test]
fn a_mixed_construction_of_the_wrong_type_is_refused_at_the_field_it_fills() {
    for (body, field) in [
        ("bOf(plain(2, a: 1))", "plain.b"),
        ("sndOf(pr(7, x: 1))", "sndOf"),
        ("cOf(tri(5, a: 1))", "tri.b"),
    ] {
        let errs = load_errors_of(&format!(
            "namespace test.jv9j6.mixedbad\n{MIXED}\n  operation go() -> Int64 =\n    let r = {body}\n    1\nend\n"
        ));
        assert_refused_naming(&errs, &[field, "String", "Int64"], body);
    }
    // More positional arguments than the names leave fields for: the arity, and nothing said
    // of a field no argument can be told to fill.
    let errs = load_errors_of(&format!(
        "namespace test.jv9j6.mixedover\n{MIXED}\n  operation go() -> String = bOf(plain(\"x\", \"y\", a: 1))\nend\n"
    ));
    assert_eq!(errs.len(), 1, "the arity alone: {errs:?}");
    assert_refused_naming(&errs, &["plain", "2 positional", "1 unfilled"], "over-arity");
}
