//! WI-20261124-H31PJ — A SUBSTITUTION FOR A TYPE PARAMETER IS OF THE PARAMETER'S KIND, written
//! or inferred (kernel-language §5.2; decided with the user 2026-12-19).
//!
//! A type parameter is a logical variable and its kind is a constraint on it. A row is a type, so
//! a type parameter (`sort T = ?`) takes any type, a row included. An effect-row parameter
//! (`effects E = ?`, `sort E = ?` with `requires EffectsRuntime[Effects = E]`) takes an effect
//! or a row, and that requirement is checked as every requirement is — at a call, a construction
//! and an operation used as a function value — though it holds no dictionary slot (proposal 073
//! §6.3). A higher-kinded parameter takes a constructor leaving its parameters open by name; one
//! of another kind is refused where it is written. And a type compared with a row is a row only
//! where it is one effect: it was read as the empty row.
//!
//! Each refusal below is DRIVEN by a well-kinded twin that loads and runs. CONTROLS — the
//! back-out ledger at the end of this file.

use anthill_core::eval::Interpreter;

use crate::common::{interp_for, load_errors_of, show_value};

fn call(interp: &mut Interpreter, op: &str) -> String {
    match interp
        .call(op, &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value)
    {
        Ok(v) => show_value(interp.kb(), &v),
        Err(e) => panic!("`{op}`: {e:?}"),
    }
}

/// A spec over a constructor and its provider at `Option`; a sort over a constructor slot; a
/// sort with an effect-row parameter; and a sort with a type parameter, which no field fills.
const DECLS: &str = "
  sort Mon[M[T]]
    operation pure[A](a: A) -> M[T = A]
  end
  sort OptionMon
    provides Mon[M = Option]
    operation pure[A](a: A) -> Option[T = A] = some(a)
  end
  sort OptionT[F[T]]
    sort T = ?
    entity optT(run: F[Option[T]])
  end
  sort Eff
    effects E = ?
    entity eff(n: Int64)
  end
  sort Box
    sort V = ?
    entity box(n: Int64)
  end
";

fn program(ns: &str, body: &str) -> String {
    format!(
        "namespace h31pj.{ns}\n  import anthill.prelude.{{Int64, String, Option, List, Error, EffectsRuntime}}\n  import anthill.prelude.Option.{{some, none}}\n{DECLS}{body}\nend\n"
    )
}

/// `body` is refused, each of `needles` in one of its refusals.
fn refused(ns: &str, body: &str, needles: &[&str]) {
    let errors = load_errors_of(&program(ns, body));
    for needle in needles {
        assert!(
            errors.iter().any(|e| e.contains(needle)),
            "{ns}: no refusal names {needle:?}: {errors:#?}"
        );
    }
}

/// `body` loads, and each operation answers as given.
fn runs(ns: &str, body: &str, ops: &[(&str, &str)]) {
    let mut interp = interp_for(&program(ns, body));
    for (op, want) in ops {
        assert_eq!(call(&mut interp, &format!("h31pj.{ns}.{op}")), *want, "{ns}.{op}");
    }
}

// ── A higher-kinded slot takes a constructor ──────────────────────────────────────────────

/// What is no constructor at a higher-kinded slot is refused where it is written, naming the
/// parameter and the kind it takes. MEASURED before H31PJ, each LOADED: `requires Mon[M =
/// Int64]` of a sort and of an operation, `OptionT[F = Int64, T = Int64]` as a parameter, a
/// field and an annotation, `sort Bad = OptionT[F = Int64]` (where `f(optT(run: 5))` loaded, a
/// value at a malformed type), `m: Mon[M = Int64]`, `requires Mon[M = X]` with `X` a type, and
/// a higher-kinded parameter over two (`UseM2[F[A, B]] requires Mon[M = F]`).
#[test]
fn what_is_no_constructor_at_a_higher_kinded_slot_is_refused_where_written() {
    let takes = "which takes a constructor leaving `T` open";
    for (ns, body, who) in [
        (
            "sortreq",
            "  sort UseBad\n    requires Mon[M = Int64]\n    operation k() -> Int64 = 1\n  end",
            "`h31pj.sortreq.UseBad requires Mon[M = Int64]` binds `h31pj.sortreq.Mon`'s `M`",
        ),
        (
            "opreq",
            "  operation g() -> Int64 requires Mon[M = Int64] = 1",
            "`h31pj.opreq.g`'s `requires Mon[M = Int64]` binds `h31pj.opreq.Mon`'s `M`",
        ),
        (
            "sigparam",
            "  operation f(x: OptionT[F = Int64, T = Int64]) -> Int64 = 1",
            "a written type argument binds `h31pj.sigparam.OptionT`'s `F`",
        ),
        (
            "field",
            "  sort W\n    entity w(x: OptionT[F = Int64, T = Int64])\n  end",
            "a written type argument binds `h31pj.field.OptionT`'s `F`",
        ),
        (
            "annot",
            "  operation go() -> Int64 =\n    let b: OptionT[F = Int64, T = Int64] = optT(run: 5)\n    1",
            "a written type argument binds `h31pj.annot.OptionT`'s `F`",
        ),
        (
            "alias",
            "  sort Bad = OptionT[F = Int64]",
            "a written type argument binds `h31pj.alias.OptionT`'s `F`",
        ),
        (
            "dictparam",
            "  operation h(m: Mon[M = Int64]) -> Int64 = 1",
            "a written type argument binds `h31pj.dictparam.Mon`'s `M`",
        ),
        (
            "ownparam",
            "  operation g[X](x: X) -> Int64 requires Mon[M = X] = 1",
            "`h31pj.ownparam.g`'s `requires Mon[M = X]` binds `h31pj.ownparam.Mon`'s `M`",
        ),
        (
            "hkarity",
            "  sort UseM2[F[A, B]]\n    requires Mon[M = F]\n    operation k() -> Int64 = 1\n  end",
            "`h31pj.hkarity.UseM2 requires Mon[M = F]` binds `h31pj.hkarity.Mon`'s `M`",
        ),
    ] {
        refused(ns, body, &[who, takes]);
    }
}

/// The twins: a constructor at each of those slots loads, and the value written at it runs.
#[test]
fn a_constructor_at_a_higher_kinded_slot_loads_and_runs() {
    runs(
        "hktwins",
        "  sort UseGood\n    requires Mon[M = Option]\n    operation k() -> Int64 = 1\n  end
  operation g() -> Int64 requires Mon[M = Option] = 1
  operation f(x: OptionT[F = List, T = Int64]) -> Int64 = 2
  sort Good = OptionT[F = List]
  operation h(m: Mon[M = Option]) -> Int64 = 3
  operation viaF() -> Int64 = f(optT(run: [some(1)]))
  operation viaAlias(x: Good) -> Int64 = 4
  operation viaPure() -> Option[T = Int64] = Mon.pure[M = Option](7)",
        &[("g", "1"), ("viaF", "2"), ("viaPure", "some(value: 7)")],
    );
}

/// A constructor fills a higher-kinded slot BY NAME: at `F[T]` it leaves `T` open and nothing
/// else. `Two` over `E` and `T` leaves `E` open too, and `Box` over `V` leaves one of another
/// name, so each is refused where a type writes it; `Two[E = Int64]` leaves `T`, and the value
/// written at it runs. FAILS with `judge_at`'s `constructor_fits_slot_names` backed out
/// (MEASURED: `twofield` loads). (`anthill-cpp-gen`'s
/// `an_unapplied_mapped_sort_stands_as_its_template_name` wrote the bare `Result` at `F[T]`,
/// and moved to `F[E, T]`.)
#[test]
fn a_constructor_leaving_other_names_open_is_refused_where_written() {
    let two = "  sort Two\n    sort E = ?\n    sort T = ?\n    entity two(n: Int64)\n  end\n";
    for (ns, body, leaves) in [
        ("twofield", "  sort W\n    entity w(x: OptionT[F = Two, T = Int64])\n  end", "which leaves `E`, `T` open"),
        ("boxparam", "  operation f(x: OptionT[F = Box, T = Int64]) -> Int64 = 1", "which leaves `V` open"),
    ] {
        let binds = format!("a written type argument binds `h31pj.{ns}.OptionT`'s `F`");
        refused(ns, &format!("{two}{body}"), &[&binds, "leaving `T` open", leaves]);
    }
    runs(
        "twotwin",
        &format!(
            "{two}  operation f(x: OptionT[F = Two[E = Int64], T = Int64]) -> Int64 = 2
  operation viaF() -> Int64 = f(optT(run: two(n: 1)))"
        ),
        &[("viaF", "2")],
    );
}

/// A key the sort does not declare is refused under a `requires`, an operation's and a sort's,
/// as it is in a signature and an alias. MEASURED before: both loaded — the sort's binding
/// dropped where the loader completed the clause (the sort's found by /code-review).
#[test]
fn a_key_that_names_no_parameter_is_refused_under_requires() {
    refused(
        "unknownkey",
        "  sort Sp[X]\n    operation get(x: X) -> Int64\n  end\n  operation g() -> Int64 requires Sp[Q = Int64] = 1",
        &["`h31pj.unknownkey.g`'s `requires Sp[Q = Int64]` binds a parameter that is none", "no type parameter named 'Q'"],
    );
    refused(
        "unknownsortkey",
        "  sort Sp[X]\n    operation get(x: X) -> Int64\n  end\n  sort User\n    requires Sp[Q = Int64]\n    operation u() -> Int64 = 1\n  end",
        &["`User requires h31pj.unknownsortkey.Sp[Q = …]` binds a parameter that is none", "no type parameter named 'Q'"],
    );
}

// ── A type parameter takes any type, a row included ───────────────────────────────────────

/// A row at a type parameter loads and runs: `Option[T = E]` over an effect-row parameter, a
/// field of that type, and `Box[V = {}]`. Refused between WI-20261124-H31PJ's first and second
/// readings (a row was taken to be of no type parameter's kind), which the user withdrew
/// (2026-12-19: a row is a `Type`, `TypeExtractor.EffectsRows`).
#[test]
fn a_row_at_a_type_parameter_loads_and_runs() {
    runs(
        "rowattype",
        "  sort W
    effects E = ?
    entity w(o: Option[T = E])
  end
  operation mk() -> W[E = {Error[T = String]}] = w(o: none)
  operation n() -> Int64 =
    match mk()
      case w(o) -> 1
  operation k(b: Box[V = {}]) -> Int64 = 2
  operation viaBox() -> Int64 = k(box(n: 0))",
        &[("n", "1"), ("viaBox", "2")],
    );
}

// ── An effect-row parameter takes an effect or a row, checked as every requirement is ──────

/// A call binding an operation's row parameter to a type that is no effect and no row is
/// refused, as an unmet requirement: by inference from an argument (`g(5)`, over `g[X](a: X) ->
/// Eff[E = X]`) and by a bracket (`g2[X = Int64]()`). MEASURED before: both loaded — the anchor
/// was left out of every call's requirements, and `Eff[E = Int64]` was the call's type.
#[test]
fn a_call_binding_a_row_parameter_to_another_type_is_refused() {
    refused(
        "callinfer",
        "  operation g[X](a: X) -> Eff[E = X] requires EffectsRuntime[Effects = X] = eff(n: 1)\n  operation c() -> Eff[E = Int64] = g(5)",
        &[
            "requirement `anthill.prelude.EffectsRuntime[Effects = Int64]` cannot be supplied for call to `h31pj.callinfer.g`",
            "`Int64` is no effect and no effect row",
        ],
    );
    refused(
        "callbracket",
        "  operation g2[X]() -> Eff[E = X] requires EffectsRuntime[Effects = X] = eff(n: 1)\n  operation c() -> Int64 =\n    match g2[X = Int64]()\n      case eff(n) -> n",
        &["requirement `anthill.prelude.EffectsRuntime[Effects = Int64]` cannot be supplied for call to `h31pj.callbracket.g2`"],
    );
}

/// Another sort's row parameter written in a signature gives the variable no requirement: `Eff`'s
/// own `EffectsRuntime` is checked where `Eff` is applied, as every requirement of a sort is
/// (`Holder[T = Y]` gives `Y` no `Ordy`). So `g[X](a: X) -> Eff[E = X] = eff(n: 1)` is refused
/// where its body applies `Eff` at `X`, and loads requiring the anchor or writing `X` at an effect
/// position (decided with the user 2026-12-19). Before, H31PJ read the slot as making `X` a row,
/// and `eff(n: 1)` loaded.
#[test]
fn a_row_parameters_slot_gives_its_value_no_requirement() {
    refused(
        "slotnoreq",
        "  operation g[X](a: X) -> Eff[E = X] = eff(n: 1)",
        &[
            "requirement `anthill.prelude.EffectsRuntime[Effects = X]` of `h31pj.slotnoreq.Eff` cannot be supplied for the construction `h31pj.slotnoreq.Eff.eff`",
            "`X` is a type parameter that is no effect row",
        ],
    );
    runs(
        "slottwins",
        "  operation viaRequires[X]() -> Eff[E = X] requires EffectsRuntime[Effects = X] = eff(n: 1)
  operation viaArrow[X](f: () -> Int64 @ X) -> Eff[E = X] = eff(n: 2)
  operation a() -> Int64 =
    match viaRequires[X = {}]()
      case eff(n) -> n
  operation b() -> Int64 =
    match viaArrow(lambda () -> 1)
      case eff(n) -> n",
        &[("a", "1"), ("b", "2")],
    );
}

/// The twins: one effect and a row each fit the row parameter, and run.
#[test]
fn a_call_binding_a_row_parameter_to_an_effect_or_a_row_runs() {
    runs(
        "calltwins",
        "  operation g2[X]() -> Eff[E = X] requires EffectsRuntime[Effects = X] = eff(n: 1)
  operation viaEffect() -> Int64 =
    match g2[X = Error[T = String]]()
      case eff(n) -> n
  operation viaRow() -> Int64 =
    match g2[X = {Error[T = String]}]()
      case eff(n) -> n
  operation viaEmpty() -> Int64 =
    match g2[X = {}]()
      case eff(n) -> n",
        &[("viaEffect", "1"), ("viaRow", "1"), ("viaEmpty", "1")],
    );
}

/// A construction is held to its sort's row parameter the same way: `w(o: some(5))` makes `E`
/// `Int64`. Its twin, `w(o: none)` at `W[E = {}]`, runs. MEASURED before: loaded.
#[test]
fn a_construction_binding_a_row_parameter_to_another_type_is_refused() {
    let w = "  sort W\n    effects E = ?\n    entity w(o: Option[T = E])\n  end\n";
    refused(
        "ctor",
        &format!("{w}  operation c() -> Int64 =\n    match w(o: some(5))\n      case w(o) -> 1"),
        &["requirement `anthill.prelude.EffectsRuntime[Effects = Int64]` of `h31pj.ctor.W` cannot be supplied for the construction `h31pj.ctor.W.w`"],
    );
    runs(
        "ctortwin",
        &format!("{w}  operation c() -> Int64 =\n    match W[E = {{}}].w(o: none)\n      case w(o) -> 1"),
        &[("c", "1")],
    );
}

/// In a body, the caller's own type parameter fits a row parameter only where it is a row
/// itself: a sort's `sort T = ?` is refused at `Eff[E = T]`, naming `T` and the repair; its
/// `effects T = ?` twin loads, and so does an operation's parameter its signature writes at an
/// effect position (`h3[R](f: () -> Int64 @ R)`). A body that writes its operation's parameter
/// at a row the signature does not owes the requirement the ordinary way: `requires
/// EffectsRuntime[Effects = R]`.
#[test]
fn a_callers_type_parameter_fits_a_row_parameter_where_it_is_a_row() {
    refused(
        "rigidsort",
        "  sort S\n    sort T = ?\n    operation mk() -> Eff[E = T] = eff(n: 1)\n  end",
        &[
            "requirement `anthill.prelude.EffectsRuntime[Effects = T]`",
            "`T` is a type parameter that is no effect row",
            "`effects T = ?`",
        ],
    );
    refused(
        "rigidop",
        "  operation u[R]() -> Int64 =\n    match Eff[E = R].eff(n: 1)\n      case eff(n) -> n",
        &["`R` is a type parameter that is no effect row"],
    );
    runs(
        "rigidtwins",
        "  sort S\n    effects T = ?\n    operation mk() -> Eff[E = T] = eff(n: 1)\n  end
  operation h3[R](f: () -> Int64 @ R) -> Eff[E = R] = eff(n: 1)
  operation u[R]() -> Int64 requires EffectsRuntime[Effects = R] =
    match Eff[E = R].eff(n: 2)
      case eff(n) -> n
  operation viaH3() -> Int64 =
    match h3[R = {}](lambda () -> 1)
      case eff(n) -> n
  operation viaU() -> Int64 = u[R = {}]()",
        &[("viaH3", "1"), ("viaU", "2")],
    );
}

/// An operation's parameter written at a row slot of its `requires` is a row in every shape of
/// the clause: one of several goals (`requires Src[E = R2], Other[T = Int64]`, one stored
/// conjunction) and a positional binding (`requires Src[R2]`), as `requires Src[E = R2]` alone
/// is — so a body binding a row parameter to it loads, and runs. Found by /code-review: the
/// clause was walked whole, so both read `R2` as a type and refused `callee[E2 = R2]()`.
#[test]
fn a_parameter_at_a_row_slot_of_any_requires_goal_is_a_row() {
    let decl = "  sort Src\n    effects E = ?\n    operation ping() -> Int64\n  end
  sort Other\n    sort T = ?\n    operation pong() -> Int64\n  end
  operation callee[E2]() -> Eff[E = E2] requires EffectsRuntime[Effects = E2] = eff(n: 1)\n";
    for (ns, clause) in [
        ("reqone", "Src[E = R2]"),
        ("reqconj", "Src[E = R2], Other[T = Int64]"),
        ("reqpos", "Src[R2]"),
    ] {
        let errors = load_errors_of(&program(
            ns,
            &format!(
                "{decl}  operation go[R2]() -> Int64 requires {clause} =\n    match callee[E2 = R2]()\n      case eff(n) -> n"
            ),
        ));
        assert!(errors.is_empty(), "{ns}: `requires {clause}`: {errors:#?}");
    }
}

/// An operation used as a function value is held to it too: `app(g2)` where `app` takes `() ->
/// Eff[E = Int64]`. Its twin at `Eff[E = {}]` runs.
#[test]
fn a_function_value_binding_a_row_parameter_to_another_type_is_refused() {
    refused(
        "eta",
        "  operation g2[X]() -> Eff[E = X] requires EffectsRuntime[Effects = X] = eff(n: 1)\n  operation app(f: () -> Eff[E = Int64]) -> Int64 = 1\n  operation c() -> Int64 = app(g2)",
        &["requirement `anthill.prelude.EffectsRuntime[Effects = Int64]` cannot be supplied for `h31pj.eta.g2` used as a function value"],
    );
    runs(
        "etatwin",
        "  operation g2[X]() -> Eff[E = X] requires EffectsRuntime[Effects = X] = eff(n: 1)
  operation app(f: () -> Eff[E = {}]) -> Int64 =
    match f()
      case eff(n) -> n
  operation c() -> Int64 = app(g2)",
        &[("c", "1")],
    );
}

// ── A type compared with a row is a row only where it is one effect ───────────────────────

/// `5` is no value of a row: `g(5, bx)` over `g[X](a: X, b: Box[V = X])` with `bx` at `Box[V =
/// {}]` or `Box[V = {Error[T = String]}]`, and `f(some(5))` at `Option[T = {}]`, are refused at
/// the argument. MEASURED before: all three LOADED — a type compared with a row was read as the
/// empty row, under every row. The twin at `Box[V = Int64]` runs.
#[test]
fn a_type_is_no_row_where_it_is_no_effect() {
    let g = "  operation g[X](a: X, b: Box[V = X]) -> Int64 = 1\n";
    for (ns, row) in [("emptyrow", "{}"), ("onerow", "{Error[T = String]}")] {
        refused(
            ns,
            &format!("{g}  operation c(bx: Box[V = {row}]) -> Int64 = g(5, bx)"),
            &[&format!("type mismatch in g.a (op-arg): expected {row}, got Int64")],
        );
    }
    refused(
        "optionrow",
        "  operation f(o: Option[T = {}]) -> Int64 = 1\n  operation c() -> Int64 = f(some(5))",
        &["type mismatch in f.o (op-arg): expected Option[T = {}], got Option[T = Int64]"],
    );
    runs(
        "rowtwin",
        &format!("{g}  operation c() -> Int64 = g(5, Box[V = Int64].box(n: 0))"),
        &[("c", "1")],
    );
}

// ── CONTROLS ───────────────────────────────────────────────────────────────────────────────
//
// MEASURED 2026-12-19, each part backed out alone and this file run:
// - the call-site check of the anchor (`check_call_effect_rows` answering `Ok(())`): 4 fail —
//   `a_call_binding_…_is_refused`, `a_construction_…_is_refused`, `a_callers_type_parameter_…`
//   and `a_function_value_…_is_refused`.
// - the row reading (`type_read_as_a_row` answering the empty row, as before):
//   `a_type_is_no_row_where_it_is_no_effect` fails.
// - the judgement of a higher-kinded slot (`judge_at`'s constructor arm answering `None`):
//   `what_is_no_constructor_…` fails.
// - its name check alone (`constructor_fits_slot_names` there): `a_constructor_leaving_other_
//   names_open_…` fails (`twofield` loads), and so does `what_is_no_constructor_…` — `Int64` is
//   read as a constructor that leaves nothing open, and refused by the same check.
// - the unknown-key refusal under an operation's `requires`: `a_key_that_names_no_parameter_…`
//   fails (and, measured by probe, the sort's `requires Sp[Q = Int64]` loaded with
//   `resolve_requires_bindings`' refusal absent).
// - a row parameter's slot read as an effect position (`Eff[E = X]` giving `X` the anchor, as
//   before the user's decision of 2026-12-19): `a_row_parameters_slot_gives_its_value_no_
//   requirement` fails; the rest pass.
// - `requires` read whole in `op_param_used_at_row` (before /code-review's fix):
//   `a_parameter_at_a_row_slot_of_any_requires_goal_is_a_row` fails at `reqconj` and `reqpos`
//   (MEASURED by probe, the same programs: "`R2` is a type parameter that is no effect row").
// The rest pass either way by design: `a_constructor_at_a_higher_kinded_slot_loads_and_runs`,
// `a_row_at_a_type_parameter_loads_and_runs` and `a_call_binding_…_to_an_effect_or_a_row_runs`
// are the well-kinded programs the refusals are held against, as is each refusing test's own
// twin.
