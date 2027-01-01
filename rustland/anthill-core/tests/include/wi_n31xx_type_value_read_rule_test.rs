//! WI-20260919-N31XX (proposal 065, "The rule") — A RIGID TYPE IS A VALUE ONLY WHERE A
//! REQUIREMENT SAYS SO.
//!
//! TWO HALVES, and the second is not decoration. The READ half refuses
//! `operation bad[B](x: B) -> Type = Cell[V = B]`, which inspects `B` without saying so.
//! The FORWARD half refuses `mid[U](y: U) = tyOf(y)`, which inspects nothing but hands
//! its own rigid to an operation that does, holding no evidence and having declared none.
//! With only the first, a signature could still quietly depend on a type it promises
//! nothing about — see [`a_middle_level_that_drops_the_clause_is_refused_at_the_call`].
//!
//! `operation bad[B](x: B) -> Type = Cell[V = B]` reads `B` in VALUE position. Under 065
//! that is a LOAD error unless `TypeValue[T = B]` stands among the requirements in scope,
//! and the refusal names the parameter, the read's line and column, and the clause to
//! add. The point is not tidiness: without it a signature `f[B](x: B) -> R` promises
//! nothing about whether `f` inspects `B`, so parametricity is false, a provider's own
//! parameter entered through a slot has no call site that could supply it, and an
//! erasing backend has nothing to read (065's opening paragraph).
//!
//! BACK-OUTS — each a MUTATION run on its own (the site still runs, its answer is
//! discarded), never a deletion, and each count is of a run over this file plus the five
//! census files the migration touched:
//!
//! * **the rule off** — the `TypeValueReadUnbacked` push in `check_operation_bodies`
//!   neutralized: **1 red**, [`a_value_read_with_no_clause_is_refused`]. Nothing else in
//!   any of the six files moves, and that isolation is the point — it says the migration
//!   added clauses that were NEEDED and not clauses that merely silenced something.
//!   [`the_operation_level_subset_rule_is_065_3`] stays green: `check_override_refinement`
//!   is a separate leg, so that row measures §3 and this rule independently.
//! * **the clause reader's op-level half off** — `type_value_backed_params` reads only
//!   `direct_requires`: **31 red across the six files, 4 of them here** —
//!   [`the_clause_admits_the_read_and_the_answer_is_the_ground_type`],
//!   [`the_clause_reaches_through_two_generic_levels`],
//!   [`a_middle_level_that_drops_the_clause_still_loads_today`] and
//!   [`a_simp_expanded_type_position_is_not_a_value_read`], because every clause in this
//!   file that admits a read is written on an OPERATION. MEASURED, and it was the first
//!   cut's actual defect: an op-level clause arrives as the bare application the author
//!   wrote, not as a `SortView`, and `unwrap_spec_view_value` answers "no bindings" for
//!   it — so `operation ty[T]() -> Type requires TypeValue[T = T]` was refused with its
//!   own clause written two columns away.
//! * **the FORWARD leg off** — the `TypeValue` arm in `build_op_scoped_dicts` removed:
//!   **1 red**, [`a_middle_level_that_drops_the_clause_is_refused_at_the_call`], which
//!   is now red on its MESSAGE rather than on the load. Since WI-20260920-XSVCS the
//!   program is still refused with the arm gone — the caller-rigid park catches the same
//!   shape — but with the other arm's wording, and the row asserts 065's. Its plain-spec
//!   half is that other arm, and was this leg's narrowness control until XSVCS closed
//!   the wider gap; see the row's own doc.
//! * **the post-simp placement off** — the rule reading `op.body_node` (the tree the
//!   typer was handed) instead of `result.node` (the tree it wrote back): **2 red** —
//!   [`a_simp_expanded_type_position_is_not_a_value_read`] and, in the census file
//!   itself, `wi_h054k_type_position_subst_test::a_binding_that_denotes_no_type_is_bottom_and_says_so`.
//!   That second one is why the placement is the rule and not a detail: 065 §6's
//!   nineteenth site is a real program in the corpus, and judging it before `@[simp]`
//!   inlining refuses it for a `K` that only ever reaches a TYPE position.
//!
//! PASS EITHER WAY BY DESIGN — controls, stated at their sites:
//! [`a_type_position_read_needs_no_clause`],
//! [`a_concrete_sort_in_value_position_needs_no_clause`].

use anthill_core::eval::Value;
use anthill_core::persistence::print::TermPrinter;

use crate::common::{interp_for, try_load_kb_with};

fn load_errors(src: &str) -> Vec<String> {
    match try_load_kb_with(src) {
        Ok(_) => Vec::new(),
        Err(e) => e,
    }
}

fn eval_type(src: &str, op: &str) -> String {
    let mut interp = interp_for(src);
    match interp.call(op, &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(ty) => TermPrinter::new(interp.kb()).print_value(&ty),
        Err(e) => panic!("{op}: {e:?}"),
    }
}

// ── THE RULE ─────────────────────────────────────────────────────────────────────────

/// 065's own example, refused with 065's own message. The `-> Type` return is what makes
/// this a VALUE read and not a type one: `B` is the thing being produced.
#[test]
fn a_value_read_with_no_clause_is_refused() {
    let errs = load_errors(
        r#"
namespace test.n31xx.bad
  import anthill.prelude.{Cell, Type}

  operation bad[B](x: B) -> Type = Cell[V = B]
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    let e = &errs[0];
    // THE PARAMETER, THE CLAUSE TO ADD, AND THE OPERATION THAT MUST CARRY IT — a
    // refusal that named only "a type parameter is read as a value" would leave the
    // author to work out which one and where the clause goes.
    for want in [
        "`B` is read as a VALUE",
        "anthill.reflect.TypeValue[T = B]",
        "test.n31xx.bad.bad",
    ] {
        assert!(e.contains(want), "expected {want:?} in the refusal; got {e:?}");
    }
    // AND THE READ'S LINE AND COLUMN, which 065 asks for by name. The read is on the
    // fixture's fifth line; the column is the `B` inside `Cell[V = B]`, not the
    // operation's own line, because the repair is read at the signature but the FAULT is
    // at the read.
    assert!(
        e.starts_with("5:"),
        "the refusal must be located at the read's line; got {e:?}"
    );
}

/// THE CONTROL, and it asserts the ANSWER and not merely that the program loads: the
/// clause must admit the read AND leave the value the read delivers intact. One generic
/// level — the caller pins `B` at the call site.
#[test]
fn the_clause_admits_the_read_and_the_answer_is_the_ground_type() {
    let src = r#"
namespace test.n31xx.one
  import anthill.prelude.{Cell, Int64, String, Type}
  import anthill.reflect.{TypeValue}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]

  operation ask_int() -> Type = tyOf(5)
  operation ask_str() -> Type = tyOf("s")
end
"#;
    assert_eq!(eval_type(src, "test.n31xx.one.ask_int"), "Cell[V = Int64]");
    // The SECOND instantiation is not decoration: a single row cannot tell a correct
    // answer from a first binding that leaked.
    assert_eq!(eval_type(src, "test.n31xx.one.ask_str"), "Cell[V = String]");
}

/// …and THROUGH TWO GENERIC LEVELS, which is where the rule earns its keep: the middle
/// operation has to declare the clause too, because it passes its own rigid down. That
/// propagation IS 065's parametricity claim — an operation that cannot name the evidence
/// cannot hand it on.
#[test]
fn the_clause_reaches_through_two_generic_levels() {
    let src = r#"
namespace test.n31xx.two
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]
  operation mid[U](y: U) -> Type requires TypeValue[T = U] = tyOf(y)

  operation ask() -> Type = mid(5)
end
"#;
    assert_eq!(eval_type(src, "test.n31xx.two.ask"), "Cell[V = Int64]");
}

/// A RULE BODY THAT FORWARDS A TYPE NOTHING FIXES INTO A `TypeValue` READER — `tyOf(?x)` over
/// `tyOf[B](x: B) requires TypeValue[T = B]`, with `?x` untyped — owes the reader a
/// `TypeValue` the argument's value carries, which the clause derives when the goal runs.
/// WI-20261013-RYDNV decides the call in an operand of `=` as the same call written as a
/// goal: a condition of the clause in both. The goal spelling answers `Cell[V = Int64]` at
/// `1`; the `=` spelling is undecided: `=` never binds `?t` (kernel-language §8.3), so the
/// compare waits for it. Before RYDNV the `=` spelling was refused at load
/// as an unevidenced forward (this row's old subject, 065 §1's synthesized read), while the
/// goal spelling loaded. A read nothing could ever supply is still refused: a spec no sort
/// provides, below ([`a_user_typeclass_of_the_same_shape_is_refused_too`]).
#[test]
fn a_rule_body_forward_is_the_clauses_condition() {
    let mut kb = crate::common::load_kb_with(
        r#"
namespace test.n31xx.rulebody
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]

  rule names[B](?x: B, ?t: Type) :- TypeValue[T = B], ?t = tyOf(?x)
  rule asGoal[B](?x: B, ?t: Type) :- TypeValue[T = B], tyOf(?x, ?t)
  rule viaEq(?t: Type) :- names(1, ?t)
  rule viaGoal(?t: Type) :- asGoal(1, ?t)
end
"#,
    );
    let goal = crate::common::shown_rows(&mut kb, "test.n31xx.rulebody.viaGoal");
    assert_eq!(goal, vec![("Cell[V = Int64]".to_string(), true)], "the goal spelling");
    let eq = crate::common::query_unary(&mut kb, "test.n31xx.rulebody.viaEq");
    assert!(eq.len() == 1 && !eq[0].1, "the `=` spelling is undecided; got {eq:?}");
}

/// WI-20260921-3G1YT — **THE SAME DEFECT AT A USER TYPECLASS, WHICH IS WHY THE RULE IS
/// NOT `TypeValue`'s.** `Stamp` is `TypeValue` in miniature and shares nothing with it but
/// its SHAPE: it DECLARES an operation, so it is not a marker spec and its callers really
/// would miss the slot, and nothing in the KB provides it, so the provider facts determine
/// no dictionary. Both halves are readable at LOAD, which is the point.
///
/// MEASURED BEFORE THE FIX: this program LOADED CLEAN while the byte-identical shape
/// spelled `TypeValue` was refused — because N31XX's arm asked
/// `dep.required_sort == anthill.reflect.TypeValue` and nothing asked the general
/// question. That hardcode is deleted; the rule keys on the spec's SHAPE and on the
/// provider facts — `spec_is_a_marker` and `dep_completes_to_a_unique_provider` — and
/// `TypeValue` is an instance of it like any other spec. (It keyed on
/// `spec_has_value_directed_route` between WI-20260921-3G1YT and WI-20260922-0DK3H, which
/// deleted that predicate for appealing to what a value might name at fire time.)
///
/// WHICH TESTS FAIL IF THE RULE IS BACKED OUT: this one, and — until WI-20261013-RYDNV made
/// that read the clause's condition, `TypeValue` having providers — the `TypeValue` spelling
/// of the same site ([`a_rule_body_forward_is_the_clauses_condition`]). The refusal here is
/// RYDNV's too now: `Stamp` has no provider, so no value could derive the read, and the goal
/// spelling `stampOf(?x, ?n)` is refused with it.
#[test]
fn a_user_typeclass_of_the_same_shape_is_refused_too() {
    let errs = load_errors(
        r#"
namespace test.n31xx.userclass
  import anthill.prelude.{Int64}

  sort Stamp
    sort T = ?
    operation stamp() -> Int64
  end

  operation stampOf[B](x: B) -> Int64 requires Stamp[T = B] = Stamp.stamp[T = B]()

  rule names(?x, ?n) :- ?n = stampOf(?x)
end
"#,
    );
    assert!(
        !errs.is_empty(),
        "a rule body forwarding an unevidenced rigid into a NULLARY user typeclass must \
         be refused, exactly as the `TypeValue` spelling is"
    );
    assert!(
        errs.iter().any(|e| e.contains("test.n31xx.userclass.Stamp")
            && e.contains("nothing in the clause determines")),
        "the refusal must name the user spec and say why the clause determines no \
         instance; got {errs:#?}"
    );
}

/// THE SORT HALF OF THE SAME SITE: a `requires` on the SORT, reached from a rule body at an
/// element the argument carries — `Holder.get(?x)` under `requires TypeValue[T = U]` — is a
/// condition of the clause in every spelling, as the operation half's is
/// ([`a_rule_body_forward_is_the_clauses_condition`]; WI-20261013-RYDNV). The goal spelling
/// answers `Cell[V = Int64]` at `1`; the `=` spelling is undecided, `=` never binding `?t`
/// (kernel-language §8.3). Both were refused at load. A sort-level requirement no value could supply is still
/// refused ([`a_sort_level_user_typeclass_is_refused_too`] below).
#[test]
fn a_sort_level_rule_body_forward_is_the_clauses_condition() {
    let mut kb = crate::common::load_kb_with(
        r#"
namespace test.n31xx.sortlevel
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}

  sort Holder
    sort U = ?
    requires TypeValue[T = U]
    operation get(x: U) -> Type = Cell[V = U]
  end

  rule names[U](?x: U, ?t: Type) :- TypeValue[T = U], ?t = Holder.get(?x)
  rule asGoal[U](?x: U, ?t: Type) :- TypeValue[T = U], Holder.get(?x, ?t)
  rule viaEq(?t: Type) :- names(1, ?t)
  rule viaGoal(?t: Type) :- asGoal(1, ?t)
end
"#,
    );
    let goal = crate::common::shown_rows(&mut kb, "test.n31xx.sortlevel.viaGoal");
    assert_eq!(goal, vec![("Cell[V = Int64]".to_string(), true)], "the goal spelling");
    let eq = crate::common::query_unary(&mut kb, "test.n31xx.sortlevel.viaEq");
    assert!(eq.len() == 1 && !eq[0].1, "the `=` spelling is undecided; got {eq:?}");
}

/// WI-20260921-3G1YT — **THE SORT HALF, GENERAL.** The same shape as
/// [`a_sort_level_rule_body_forward_is_the_clauses_condition`] with a USER typeclass in place
/// of `TypeValue`, which is what says the sort-half rule is keyed on a spec's PROPERTY and not
/// on one spec's name. Since WI-20261013-RYDNV the two differ by that property: `TypeValue` has
/// providers, so its read is the clause's condition; `Stamp` has none, so no value could derive
/// it, and the call is refused.
///
/// MEASURED AS A GAP THIS CLOSES, and it is older than this ticket: while the sort half
/// asked `dep.required_sort == anthill.reflect.TypeValue`, this program LOADED CLEAN
/// while the `TypeValue` spelling of it was refused. Both are refused now.
///
/// WHICH TESTS FAIL IF THE SORT-HALF RULE IS BACKED OUT: this one, and the `TypeValue`
/// spelling's until RYDNV made that read the clause's condition.
#[test]
fn a_sort_level_user_typeclass_is_refused_too() {
    let errs = load_errors(
        r#"
namespace test.n31xx.sluser
  import anthill.prelude.{Int64}

  sort Stamp
    sort T = ?
    operation stamp() -> Int64
  end

  sort Holder
    sort U = ?
    requires Stamp[T = U]
    operation get(x: U) -> Int64 = Stamp.stamp()
  end

  rule names(?x, ?n) :- ?n = Holder.get(?x)
end
"#,
    );
    assert!(
        !errs.is_empty(),
        "a SORT-level clause at a nullary USER typeclass, forwarded from a rule body, \
         must be refused exactly as the `TypeValue` spelling is"
    );
    assert!(
        errs.iter().any(|e| e.contains("test.n31xx.sluser.Stamp")
            && e.contains("nothing in the clause determines")),
        "the refusal must name the user spec and say why the clause determines no \
         instance; got {errs:#?}"
    );
}

/// WI-20260921-3G1YT — **CONTROL: A NULLARY SPEC WITH A PINNED ELEMENT STILL LOADS.**
/// The third rescue route, and the counterexample that sharpened the rule. `Tag` declares
/// only a NULLARY operation, so no value can name its carrier — but the call pins
/// `M = Alpha` concretely, and the SLD bridge answers the goal from that element off
/// `Alpha provides Tag[M = Alpha, N = Beta]`. "No value-directed route" is therefore not
/// enough to refuse; the dep must also carry NOTHING searchable.
///
/// MEASURED: with `dep_has_searchable_pin` dropped, this row fails and so does
/// `wi_nx4fd …a_completion_selects_the_provider_the_pinned_element_names` — which is the
/// row that caught it, on the full workspace, after the narrower rule passed every
/// targeted test.
///
/// THE CONTRAST WITH [`a_sort_level_user_typeclass_is_refused_too`] IS THE WHOLE RULE:
/// there the element is the CALLER'S OWN RIGID, which is determined but abstract, so no
/// provider fact can match it and nothing can ever supply the slot.
#[test]
fn a_nullary_spec_with_a_pinned_element_still_loads() {
    let errs = load_errors(
        r#"
namespace test.n31xx.pinned
  import anthill.prelude.{Int64}

  sort Tag
    sort M = ?
    sort N = ?
    operation code() -> Int64
  end

  sort Alpha
    entity alpha
    provides Tag[M = Alpha, N = Beta]
    operation code() -> Int64 = 11
  end

  sort Beta
    entity beta
    provides Tag[M = Beta, N = Alpha]
    operation code() -> Int64 = 22
  end

  sort Ghost
    sort GM = ?
    sort GN = ?
    requires Tag[M = GM, N = GN]
    operation probe(x: GM) -> Int64 = Tag.code[M = GM, N = GN]()
  end

  rule ra(?n: Int64) :- Ghost.probe(alpha(), ?n)
end
"#,
    );
    assert!(
        errs.is_empty(),
        "the call pins `M = Alpha`, so the resolver can complete the goal from a provider \
         fact at fire time even though `Tag` has no receiver; got {errs:#?}"
    );
}

/// WI-20260922-0DK3H — **INVERTED, AND THE INVERSION IS THE TICKET.** This row used to
/// assert that the program LOADS, on the reason `spec_has_value_directed_route` gave:
/// `shown(x: T)` receives on its carrier, so eval could classify a value and recover the
/// provider at fire time. That predicate is deleted — "we can't have runtime dispatch
/// because it is a runtime error instead of a loading error" (user, 2026-09-22) — and
/// with it the reason this row stood.
///
/// NOTHING PINS `U` AND THE CLAUSE DECLARES NOTHING, so no route reaches the slot: the
/// caller's own `requires` (Strategies 1/2) is a rule body's `require[…]` and there is
/// none, the clause holds no spec-typed value (route 4), and the provider facts decide
/// nothing ([`dep_completes_to_a_unique_provider`] — `Shown` has no provider at all
/// here). The dep is owed and unfillable, so it is refused where it is written.
///
/// ITS CONTROL IS [`a_sort_level_call_that_pins_the_carrier_still_loads`], one fixture
/// down: the SAME spec and the SAME forwarding operation, differing only in that the call
/// names a concrete argument. That pair is what says this refusal is about the missing
/// evidence and not about the shape.
#[test]
fn a_sort_level_user_typeclass_with_a_receiver_is_refused() {
    let errs = load_errors(
        r#"
namespace test.n31xx.sluserrecv
  import anthill.prelude.{Int64}

  sort Shown
    sort T = ?
    operation shown(x: T) -> Int64
  end

  sort Holder
    sort U = ?
    requires Shown[T = U]
    operation get(x: U) -> Int64 = Shown.shown(x)
  end

  rule names(?x, ?n) :- ?n = Holder.get(?x)
end
"#,
    );
    assert!(
        errs.iter().any(|e| e.contains("test.n31xx.sluserrecv.Shown")),
        "a rule-body goal that pins nothing and declares nothing must be refused AT LOAD, \
         and the refusal must name the spec whose evidence is missing; got {errs:#?}"
    );
}

/// CONTROL for the row above, and the half that says the refusal is about EVIDENCE rather
/// than about a spec with a receiver. Same `Shown`, same `Holder.get`, but the call names
/// `leaf()`, so the dep is `Shown[T = Leaf]` and `Leaf provides Shown` answers it
/// statically. It passes on both trees.
#[test]
fn a_sort_level_call_that_pins_the_carrier_still_loads() {
    let errs = load_errors(
        r#"
namespace test.n31xx.sluserpin
  import anthill.prelude.{Int64}

  sort Shown
    sort T = ?
    operation shown(x: T) -> Int64
  end

  sort Leaf
    entity leaf
    provides Shown[T = Leaf]
    operation shown(x: Leaf) -> Int64 = 7
  end

  sort Holder
    sort U = ?
    requires Shown[T = U]
    operation get(x: U) -> Int64 = Shown.shown(x)
  end

  rule names(?n: Int64) :- ?n = Holder.get(leaf())
end
"#,
    );
    assert!(
        errs.is_empty(),
        "the call pins `U = Leaf` and `Leaf provides Shown`, so the dictionary is \
         determined at load; got {errs:#?}"
    );
}

/// WI-20260922-0DK3H — **INVERTED, the OP-half twin of
/// [`a_sort_level_user_typeclass_with_a_receiver_is_refused`].** Same deletion, same
/// reason: `shown(x: T)` receiving on its carrier used to rescue this through
/// `spec_has_value_directed_route`, and a rescue that says "eval will recover it" is the
/// runtime dispatch this ticket removes.
///
/// THE TWO HALVES ARE BOTH HERE ON PURPOSE. WI-855 legislates that the sort-level and
/// op-level spellings of one requirement give ONE verdict; an inversion that moved only
/// one of them would split that, and this pair is what catches it.
#[test]
fn a_user_typeclass_with_a_receiver_is_refused() {
    let errs = load_errors(
        r#"
namespace test.n31xx.userclassrecv
  import anthill.prelude.{Int64}

  sort Shown
    sort T = ?
    operation shown(x: T) -> Int64
  end

  operation shownOf[B](x: B) -> Int64 requires Shown[T = B] = Shown.shown(x)

  rule names(?x, ?n) :- ?n = shownOf(?x)
end
"#,
    );
    assert!(
        errs.iter().any(|e| e.contains("test.n31xx.userclassrecv.Shown")),
        "the op-half spelling must be refused exactly as the sort-half one is, and name \
         the same spec; got {errs:#?}"
    );
}

/// CONTROL for the row above — the SAME rule body with the clause DECLARED on the
/// forwarding operation, so the evidence is in scope and nothing is refused. Without it
/// the row above would pass for a program that is refused for some unrelated reason.
#[test]
fn a_rule_body_forward_with_the_clause_loads() {
    let errs = load_errors(
        r#"
namespace test.n31xx.rulebodyok
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]

  rule names(?t: Type) :- ?t = tyOf(5)
end
"#,
    );
    assert!(errs.is_empty(), "a CONCRETE argument needs no forwarded clause; got {errs:#?}");
}

#[test]
fn a_middle_level_that_drops_the_clause_is_refused_at_the_call() {
    let type_value = load_errors(
        r#"
namespace test.n31xx.twobad
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]
  operation mid[U](y: U) -> Type = tyOf(y)

  operation ask() -> Type = mid(5)
end
"#,
    );
    assert_eq!(type_value.len(), 1, "exactly one refusal, got {type_value:#?}");
    let e = &type_value[0];
    for want in [
        "anthill.reflect.TypeValue",
        "cannot be supplied for call to",
        "test.n31xx.twobad.tyOf",
        // WI-20260921-3G1YT — XSVCS's wording, shared with the plain-spec half below.
        // 065's arm was a hardcoded `dep.required_sort == anthill.reflect.TypeValue` and
        // is deleted; this clause IS "answered only by the dispatching dictionary", said
        // for any spec, and it additionally names WHERE to declare the evidence.
        "the caller's frame is the only thing that could ever fill this slot",
        "test.n31xx.twobad.mid",
    ] {
        assert!(e.contains(want), "expected {want:?} in the refusal; got {e:?}");
    }
    // LOCATED AT THE CALL inside `mid` (the fixture's seventh line), not at `tyOf`'s
    // declaration on the sixth: `tyOf` is well-formed, and the caller is what is wrong.
    assert!(
        e.starts_with("7:"),
        "the refusal belongs at the forwarding call; got {e:?}"
    );

    // THE SAME SHAPE OVER A PLAIN SPEC — refused since WI-20260920-XSVCS, by the OTHER
    // arm. See the doc above.
    let plain_spec = load_errors(
        r#"
namespace test.n31xx.othersp
  import anthill.prelude.{Type, Int64}

  sort TT
    import anthill.prelude.Type
    sort T = ?
    operation valueOf() -> Type
  end

  operation tyOf[B](x: B) -> Type requires TT[T = B] = TT.valueOf[T = B]()
  operation mid[U](y: U) -> Type = tyOf(y)
  operation ask() -> Type = mid(5)
end
"#,
    );
    assert_eq!(plain_spec.len(), 1, "exactly one refusal, got {plain_spec:#?}");
    let p = &plain_spec[0];
    // THE OTHER ARM'S MESSAGE, asserted rather than just the count: a row that checked
    // only "one error" would keep passing if 065's arm started answering for this shape
    // too, which is the thing the doc above says does NOT happen.
    for want in [
        "cannot be supplied for call to `test.n31xx.othersp.tyOf`",
        "type parameter of the CALLING operation `test.n31xx.othersp.mid`",
        "Declare `requires test.n31xx.othersp.TT[T = U]` on `test.n31xx.othersp.mid`",
    ] {
        assert!(p.contains(want), "expected {want:?} in the refusal; got {p:?}");
    }
    assert!(
        !p.contains("proposal 065"),
        "the plain-spec shape must NOT get the TypeValue arm's message; got {p:?}"
    );
}

// ── 065 §1, THE LOWERING ─────────────────────────────────────────────────────────────

/// THE LOWERING IS REAL AND THE ANSWER COMES FROM THE DICTIONARY, NOT THE CHANNEL.
///
/// 065 §1: a value-position read of a rigid IS a slot dispatch —
/// `TypeValue[T = B].type_value()`, through the requirement slot. Every row above would
/// pass equally against the pre-065 frame type-argument channel, so none of them measures
/// this; that is what this row is for.
///
/// THE CONTROL IS THE BACKED-OUT CHANNEL, and it was RUN. Neutralize the `find_type_arg`
/// lookup in eval's `Expr::TypeValue` bare-head arm — the thing that served every one of
/// these reads before 065 — and the measurement is exact:
///
///  * this row, [`a_bare_read_and_a_nested_read_lower_alike`],
///    [`the_clause_admits_the_read_and_the_answer_is_the_ground_type`] and
///    [`the_clause_reaches_through_two_generic_levels`] stay GREEN, so their answers come
///    from the DICTIONARY and not from the channel;
///  * **`wi708_body_type_arg_read_test` passes in full with the channel OFF** — the file
///    whose entire subject is that channel, because its reads are op-level and therefore
///    lowered. That is the sharpest statement of what changed;
///  * 16 rows go red, every one of them a SORT-half read —
///    `wi_r541x_body_read_of_type_param_test`'s (A)/(B) rows,
///    `wi_rs2g4_receiver_bracket_binds_sort_params_test`'s eval half, and this file's own
///    [`the_operation_level_subset_rule_is_065_3`], whose `Box.valueOf` reads `V` under a
///    SORT-level clause.
///
/// So the channel is still load-bearing for exactly the half `lower_rigid_read_to_slot`
/// declines to lower, and for nothing else. 065 §1's "the channel stops being consulted"
/// is now true of op-level reads; WI-20260919-H20YY is what makes it true of the rest.
///
/// WHAT IT DRIVES: a read one level deep (`tyOf`) and a read TWO levels deep (`mid`
/// forwards its own rigid, so the evidence must travel caller → callee as a DICTIONARY,
/// which is precisely what the channel could not do for a provider entered through a
/// slot). Both answer the ground type.
///
/// AND A NESTED READ — `Pair[A = B, B = C]` reads two distinct rigids in one type
/// expression, so the argument pump has to resolve two different slots. A single-rigid
/// row cannot tell a correct slot lookup from one that always picks slot 0.
#[test]
fn a_lowered_read_answers_through_its_slot() {
    let src = r#"
namespace test.n31xx.lower
  import anthill.prelude.{Int64, String, Bool, Type}
  import anthill.reflect.{TypeValue}

  sort Pair2[A, B]
    entity pr(x: A, y: B)
  end

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = B
  operation mid[U](y: U) -> Type requires TypeValue[T = U] = tyOf(y)

  operation both[A, B](a: A, b: B) -> Type
    requires TypeValue[T = A], TypeValue[T = B] = Pair2[A = A, B = B]

  operation one_level() -> Type = tyOf(5)
  operation two_levels() -> Type = mid("s")
  operation two_slots() -> Type = both(5, true)
end
"#;
    assert_eq!(eval_type(src, "test.n31xx.lower.one_level"), "Int64");
    assert_eq!(eval_type(src, "test.n31xx.lower.two_levels"), "String");
    // TWO DISTINCT SLOTS IN ONE EXPRESSION — `A` is slot 0 and `B` is slot 1, and a
    // lookup that ignored the parameter would answer `Pair2(A: Int64, B: Int64)`.
    assert_eq!(
        eval_type(src, "test.n31xx.lower.two_slots"),
        "Pair2[A = Int64, B = Bool]"
    );
}

/// THE BARE READ AND THE NESTED READ ARE THE SAME NODE, which is why 065 §1 says only the
/// LEAF changes: `= B` and `= Cell[V = B]` differ by who consumes the `Type` the read
/// produces, and the argument pump was always the builder for the second.
#[test]
fn a_bare_read_and_a_nested_read_lower_alike() {
    let src = r#"
namespace test.n31xx.leaf
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}

  operation bare[B](x: B) -> Type requires TypeValue[T = B] = B
  operation nested[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]

  operation ask_bare() -> Type = bare(5)
  operation ask_nested() -> Type = nested(5)
end
"#;
    assert_eq!(eval_type(src, "test.n31xx.leaf.ask_bare"), "Int64");
    assert_eq!(eval_type(src, "test.n31xx.leaf.ask_nested"), "Cell[V = Int64]");
}

// ── 065 §3, THE OPERATION-LEVEL SUBSET RULE ──────────────────────────────────────────

/// AN IMPLEMENTATION MAY NOT ADD AN OPERATION-LEVEL CLAUSE, AND MAY ADD AN INSTANCE ONE.
///
/// 065 §3's table in one program. An operation-level `requires` is an extra INPUT the
/// caller supplies per call, and a caller dispatching through the spec knows only the
/// spec's signature — so `Box.valueOf requires TypeValue[T = V]` is refused. The SAME
/// evidence written on the SORT rides the instance, which the spec's caller never sees,
/// and loads.
///
/// MEASURED, not reasoned: this is the refusal the r541x migration actually hit, and
/// moving the clause from the operation to the sort is what cleared it.
///
/// TWO INDEPENDENT LEGS, so this row is not a duplicate of part 1's: part 1 made a
/// RESTATED clause load (`check_override_refinement`'s type-parameter alignment); this
/// asserts that an ADDED one still does not.
#[test]
fn the_operation_level_subset_rule_is_065_3() {
    const SPEC: &str = r#"
namespace test.n31xx.sub
  import anthill.prelude.{Type, String}
  import anthill.reflect.{TypeValue}

  sort TT
    import anthill.prelude.Type
    sort T = ?
    operation valueOf() -> Type
  end

  sort Boom
    entity boom(why: String)
  end

  sort Box
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    sort V = ?
    entity box(v: V)
@CLAUSE@
    provides TT[T = Box[V = V]]
    operation valueOf() -> Type @OPCLAUSE@= Box[V = V]
  end

  operation ask() -> Type = Box[V = Boom].valueOf()
end
"#;
    // (a) the OPERATION-level addition — refused.
    let added = SPEC.replace("@CLAUSE@\n", "").replace(
        "@OPCLAUSE@",
        "requires TypeValue[T = V] ",
    );
    let errs = load_errors(&added);
    assert!(
        errs.iter()
            .any(|e| e.contains("strengthens the precondition")),
        "an implementation may not ADD an operation-level clause the spec lacks; got {errs:#?}"
    );

    // (b) the INSTANCE-level spelling — loads, and answers.
    let instance = SPEC
        .replace("@CLAUSE@", "    requires TypeValue[T = V]")
        .replace("@OPCLAUSE@", "");
    assert_eq!(
        eval_type(&instance, "test.n31xx.sub.ask"),
        "Box[V = Boom]",
        "a clause over the provider's OWN parameter rides the instance and is permitted"
    );
}

// ── CONTROLS — green with or without the rule ────────────────────────────────────────

/// A TYPE POSITION IS NOT A READ. `x: B` and `-> List[T = B]` are static and erasable,
/// and nothing reads them at run time — 065's first exclusion. This operation mentions
/// `B` three times and carries no clause.
#[test]
fn a_type_position_read_needs_no_clause() {
    let src = r#"
namespace test.n31xx.typepos
  import anthill.prelude.{List, Int64}
  import anthill.prelude.List.{cons, nil}

  operation single[B](x: B) -> List[T = B] = cons(x, nil())
  operation ask() -> Int64 = 1
end
"#;
    assert_eq!(load_errors(src), Vec::<String>::new(), "no clause is needed");
    let mut interp = interp_for(src);
    // DRIVEN, not merely loaded: a signature-only assertion would stay green if the
    // operation resolved to nothing.
    assert!(matches!(
        interp.call("test.n31xx.typepos.ask", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value),
        Ok(Value::Int(1))
    ));
}

/// A CONCRETE SORT IN VALUE POSITION READS NO RIGID — 065's second exclusion. Its
/// `TypeValue` is the derived instance, discharged statically at no cost to the author,
/// so `Cell[V = Int64]` as a value needs nothing declared.
#[test]
fn a_concrete_sort_in_value_position_needs_no_clause() {
    let src = r#"
namespace test.n31xx.concrete
  import anthill.prelude.{Cell, Int64, Type}

  operation ty() -> Type = Cell[V = Int64]
end
"#;
    assert_eq!(eval_type(src, "test.n31xx.concrete.ty"), "Cell[V = Int64]");
}

/// 065 §6's NINETEENTH CENSUS SITE, and the reason the rule is judged on the tree the
/// typer WROTE BACK rather than the one it was handed.
///
/// `dq[K]()` passes `K` as an ARGUMENT to a `@[simp]` equation whose RHS puts it in a
/// TYPE position. Before expansion `K` looks like a value read and the rule would refuse
/// a program whose only use of `K` is as a type; after expansion there is no value read
/// at all. `dq` therefore carries NO `TypeValue` clause — that absence is the assertion; the
/// `Hash` it requires is the one its map is built under.
///
/// THE CONTROL IS THE SECOND OPERATION, which reads `K` as a genuine value and does
/// carry the clause: without it this row would pass equally against a rule that never
/// fired in this file at all.
#[test]
fn a_simp_expanded_type_position_is_not_a_value_read() {
    let src = r#"
namespace test.n31xx.simp
  import anthill.prelude.{Map, Int64, String, Cell, Type, Hash}
  import anthill.prelude.Map.{put, size}
  import anthill.reflect.{TypeValue}

  rule mkq(?k) <=> Map[K = ?k, V = Int64].empty() @[simp]

  operation dq[K]() -> Int64 requires Hash[T = K] = size(put(mkq(K), "a", 1))
  operation genuine[K]() -> Type requires TypeValue[T = K] = Cell[V = K]

  operation ask() -> Int64 = dq[K = String]()
  operation ask_ty() -> Type = genuine[K = String]()
end
"#;
    assert_eq!(
        load_errors(src),
        Vec::<String>::new(),
        "a `K` that @[simp] inlining places in a TYPE position is not a value read"
    );
    let mut interp = interp_for(src);
    assert!(
        matches!(interp.call("test.n31xx.simp.ask", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value), Ok(Value::Int(1))),
        "and the program still answers"
    );
    assert_eq!(
        eval_type(src, "test.n31xx.simp.ask_ty"),
        "Cell[V = String]",
        "the control: a genuine value read in the same file, under its clause"
    );
}

// ── PROPOSAL 065 OPEN QUESTION 3 — A FORMER CARRIER ──────────────────────────────────

/// A REQUIREMENT AT A STRUCTURAL FORMER IS REFUSED AT LOAD, where it used to load and
/// PANIC — proposal 065 open question 3, fixed inline 2026-09-22.
///
/// §2's derivation was SORTS ONLY: a tuple or an arrow has no sort to carry a `provides`
/// row, so no `TypeValue` instance named one. (A tuple's instance is its components' since
/// WI-20261116-411A7, and an arrow's its parts' since 077 S3b step 6b: the row is now at an
/// arrow over `s.V`, the slot `Src`'s type leaves unwritten in a parameter's type, which has no
/// `TypeValue` — over `Term` until 077 S3b gave every sort one — and
/// [`a_plain_arrow_is_handed_its_dictionary`] runs the arrow it was.) 065 predicted this shape needed "either an
/// effect-row analogue or a refusal" and proposed refusing. What actually happened was
/// neither. MEASURED before the fix, and it is why this is a defect and not a deferral:
///
/// ```text
/// bridge_op_to_eval: internal evaluator error bridging `tyOf`:
/// DeferToRequirement: requirement param `__req_typevalue` not bound in caller frame
/// ```
///
/// — a PANIC, from a program that LOADED CLEAN. Both arms beside the new one answer
/// `None` here and neither is wrong to: `unprovided_provision` bails at
/// `sort_functor_of_view` (a former has no sort to name in a repair line) and
/// `caller_rigid_carrier` bails because the carrier is ground, not a caller parameter.
/// With both silent the slot fell through to the silent-absence rule, which exists for
/// the 29 stdlib bodies that declare a chain and never read it — and this body reads it.
///
/// THE REPAIR IS THE ONE THAT WORKS FOR THE SPEC. For a spec of the program's own it is the
/// row some sort could write (`control_a_former_carrier_with_a_provision_loads` writes it
/// and loads); for `TypeValue` that row is itself refused — every instance is derived — so
/// the refusal names a value of a sort instead. MEASURED: the row it used to advise here
/// was refused "every `TypeValue` instance is DERIVED and none may be written".
///
/// BACK-OUT: delete the `former_carrier` arm in `build_op_scoped_dicts` and this row is
/// red BY PANIC, not by a wrong message — the abort is the pre-fix behaviour (measured at a
/// plain arrow, before 077 S3b step 6b; not measured again over `Term` or `s.V`). Red too under
/// that step's back-out `p`, the part finder reading only a former: the program loads, and run,
/// dies as above (MEASURED over `Term`).
#[test]
fn a_requirement_at_a_former_is_refused_rather_than_aborting() {
    let errs = load_errors(
        r#"
namespace test.n31xx.former
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}

  sort Src
    sort V = ?
    entity src(v: V)
  end

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]

  operation ask(s: Src) -> Type = tyOf(lambda (x: s.V) -> 1)
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    let e = &errs[0];
    for want in [
        "anthill.reflect.TypeValue",
        "test.n31xx.former.tyOf",
        "its carrier `s.V -> Int64` is an arrow",
        // THE REASON, not just the verdict: what the refusal says is that NOTHING
        // PROVIDES the spec at this former's part — not that a former is unprovidable,
        // which /code-review measured to be false (see
        // [`control_a_former_carrier_with_a_provision_loads`]). A row asserting only
        // "refused" would keep passing against a refusal that blamed the wrong thing,
        // and these two strings are exactly what the first cut got wrong.
        "nothing provides it at its part `s.V`",
        // AND THE REPAIR THAT WORKS for `TypeValue`, which cannot be provided.
        "Pass a value whose type has a `TypeValue` at each of its parts: every type's \
         `TypeValue` is made from the type",
    ] {
        assert!(e.contains(want), "expected {want:?} in the refusal; got {e:?}");
    }
    assert!(
        !e.contains("Give some sort the row"),
        "a `TypeValue` row would be refused in turn; got {e:?}"
    );
    // AT THE CALL (the fixture's thirteenth line), not at `tyOf`'s declaration on the eleventh:
    // `tyOf` is well-formed and it is this argument that cannot supply its clause.
    assert!(
        e.starts_with("13:"),
        "the refusal belongs at the call that passes the former; got {e:?}"
    );

    // A spec of the program's own: the row is the repair, and it works.
    let errs = load_errors(
        r#"
namespace test.n31xx.formertt
  import anthill.prelude.{Int64, Type}

  sort TT
    import anthill.prelude.Type
    sort T = ?
    operation valueOf() -> Type
  end

  operation tyOf[B](x: B) -> Type requires TT[T = B] = TT.valueOf[T = B]()

  operation ask() -> Type = tyOf((1, 2))
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    for want in [
        "a STRUCTURAL FORMER",
        "nothing provides `test.n31xx.formertt.TT` at it",
        "Give some sort the row that names this former",
    ] {
        assert!(errs[0].contains(want), "expected {want:?} in the refusal; got {:?}", errs[0]);
    }
}

/// 077 S3b step 6b — A PLAIN ARROW IS HANDED ITS DICTIONARY, where the row above used to load
/// and panic: an arrow is the `Function` application it is (kernel-language §4.4), whose
/// `TypeValue` holds where each of its parts has one, so `tyOf(lambda (x: Int64) -> x)` answers
/// `Cell` at that application, its row `{}`; and so does the sort-level clause, at `Holder`'s `U`.
/// Compared by value with the type written out (the term holds a type application's arguments in
/// interning order, `Function`'s `E` first), and, the control, with one whose result differs.
///
/// Fails with the arrow not read as the `Function` it is (the temporary back-out `a`): both are
/// refused at load, as every arrow was before the step. Fails under `r` too: `same` answers
/// `false`, `E` being `Nothing`.
#[test]
fn a_plain_arrow_is_handed_its_dictionary() {
    let src = r#"
namespace test.n31xx.formerarrow
  import anthill.prelude.{Bool, Cell, Function, Int64, PartialEq, String, Type}
  import anthill.reflect.{TypeValue}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]

  sort Holder[U]
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    requires TypeValue[T = U]
    entity hold(u: U)
    operation tyb() -> Type = Cell[V = U]
  end

  operation ask() -> Type = tyOf(lambda (x: Int64) -> x)
  operation askSort() -> Type = Holder[U = (Int64) -> Int64].tyb()
  operation same() -> Bool = PartialEq.eq(ask(), Cell[V = Function[A = Int64, B = Int64, E = {}]])
  operation sameSort() -> Bool =
    PartialEq.eq(askSort(), Cell[V = Function[A = Int64, B = Int64, E = {}]])
  operation other() -> Bool = PartialEq.eq(ask(), Cell[V = Function[A = Int64, B = String, E = {}]])
end
"#;
    assert_eq!(load_errors(src), Vec::<String>::new(), "a plain arrow loads");
    let mut interp = interp_for(src);
    for (op, want) in [("same", true), ("sameSort", true), ("other", false)] {
        let v = interp
            .call(&format!("test.n31xx.formerarrow.{op}"), &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value);
        assert!(matches!(v, Ok(Value::Bool(b)) if b == want), "`{op}`: {v:?}");
    }
}

/// CONTROL — THE SORT-LEVEL SPELLING WAS NEVER BROKEN, and that is why the fix is one
/// arm in the OP half rather than a rule in both.
///
/// `build_dispatching_dict_from_chain` is all-or-nothing: `require_complete` drops an
/// incomplete dictionary whole, so a former carrier there was already a load refusal.
/// The op half is best-effort and PER-SLOT — a discharged dep leaves its own slot empty
/// and its siblings supplied — which is exactly how one unfillable slot could stay
/// silent. This row is GREEN EITHER WAY BY DESIGN; it fails only if the fix widened into
/// the sort half and changed a verdict that was already right. (At an arrow over `s.V` since 077
/// S3b, which gave `Term` a `TypeValue`; over `Term` since step 6b, which gave a plain arrow the
/// instance its parts have.)
#[test]
fn control_a_former_under_a_sort_level_clause_was_already_refused() {
    let errs = load_errors(
        r#"
namespace test.n31xx.formersort
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}
  sort Src
    sort V = ?
    entity src(v: V)
  end

  sort Holder[U]
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    requires TypeValue[T = U]
    entity hold(u: U)
    operation tyb() -> Type = Cell[V = U]
  end

  operation ask(s: Src) -> Type = Holder[U = (s.V) -> Int64].tyb()
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    assert!(
        errs[0].contains("anthill.reflect.TypeValue"),
        "the sort half's own refusal, unchanged; got {:?}",
        errs[0]
    );
}

/// CONTROL — A SORT CARRIER KEEPS ITS OWN DIAGNOSTIC, which is the thing a new arm is
/// most likely to steal.
///
/// `Plain` is a sort with no `TypeValue` provision. That is `unprovided_provision`'s
/// case, and its message can name the declaration to repair — `provides` on the carrier
/// — where the former arm's cannot, because a former has no declaration. The new arm is
/// ordered LAST and guards on `sort_functor_of_view(...).is_none()` for exactly this;
/// this row is what says the ordering holds.
///
/// BACK-OUT: ask `former_carrier` BEFORE the other two arms, or drop its sort-functor
/// guard, and this row goes red with the former arm's wording on a carrier that has a
/// perfectly good sort.
#[test]
fn control_a_sort_carrier_with_no_instance_keeps_its_own_message() {
    let errs = load_errors(
        r#"
namespace test.n31xx.plainsort
  import anthill.prelude.{Cell, Int64, Type}

  sort TT
    import anthill.prelude.Type
    sort T = ?
    operation valueOf() -> Type
  end

  sort Plain
    entity plain(n: Int64)
  end

  operation tyOf[B](x: B) -> Type requires TT[T = B] = TT.valueOf[T = B]()

  operation ask() -> Type = tyOf(plain(1))
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    let e = &errs[0];
    assert!(
        !e.contains("STRUCTURAL FORMER"),
        "a SORT carrier must not be reported as a former; got {e:?}"
    );
    assert!(
        e.contains("test.n31xx.plainsort.Plain") && e.contains("provides"),
        "it keeps the repair that names the carrier's own declaration; got {e:?}"
    );
}

/// CONTROL — THE POSITIVE SIDE, so the arm above is not passing against a rule that
/// refuses every concrete carrier. A SORT with a derived `TypeValue` still answers
/// through the same slot the former could not fill.
#[test]
fn control_a_sort_carrier_with_an_instance_still_answers() {
    let src = r#"
namespace test.n31xx.formerok
  import anthill.prelude.{Cell, Int64, Type}
  import anthill.reflect.{TypeValue}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = Cell[V = B]

  operation ask() -> Type = tyOf(1)
end
"#;
    assert_eq!(load_errors(src), Vec::<String>::new(), "the control must load");
    assert_eq!(eval_type(src, "test.n31xx.formerok.ask"), "Cell[V = Int64]");
}

/// A BODY-LESS CALLEE IS HELD TO THE REFUSAL TOO (user, 2026-10-16).
///
/// `Error.reify` declares `requires TypeValue[T = T1]` (`TypePattern[T = T1]` from
/// WI-20261016-YM8HD until 077 S3b, `ErrorTag[T = T1]` before) and has NO anthill body on purpose:
/// the boundary is a frame the interpreter installs by symbol. It was exempt, its host catching
/// WIDE where the evidence was missing, on the reading that the row guarantees what it may catch.
/// MEASURED false for a row holding a second `Error` label: `tupOp(7)`, then over a tuple, caught
/// `other(n: 7)` as the tuple's `err`, past a boundary at `Other` around it. So a reify at a
/// payload with no `TypeValue` is refused at the call, as a requirement at any former is, and the
/// repair it names is a type with a `TypeValue` at each of its parts: no row of `TypeValue` may be
/// written. A tuple has one since WI-20261116-HWD8A, and an arrow whose parts have one since 077
/// S3b step 6b ([`a_boundary_at_an_arrow_lets_another_label_pass`]); the rows are written at an
/// arrow over `s.V`, the slot `Src`'s type leaves unwritten in a parameter's type, which has
/// none. They were written over `Term` until 077 S3b gave every sort a `TypeValue`, and their
/// repair was `TypePattern`'s, "Name a type that has a `TypeValue` at each of its parts — for an
/// `Error.reify`, raise a value of one in the thunk"; it is `TypeValue`'s now, as at any call.
///
/// The thunks DECLARE the arrow label and raise none: since proposal 071 stage (d) a raise
/// at such an arrow is refused at the raise (`wi_5cdn5_raise_carries_its_type_test`), and this
/// row is the boundary's refusal, alone.
///
/// BACK-OUT: `former_carrier`'s `op_body_node` guard put back, and both programs load
/// clean — the exemption this row was the control of, inverted (measured at a plain arrow,
/// before 077 S3b step 6b; not measured again over `Term` or `s.V`). Fails under that step's
/// back-out `p`, the part finder reading only a former: both load (MEASURED over `Term`).
#[test]
fn a_body_less_callee_is_held_to_the_former_refusal() {
    for (shape, src) in [
        (
            "the one label",
            r#"
namespace test.n31xx.formerhost
  import anthill.prelude.{Error, Int64, Result, String}
  sort Src
    sort V = ?
    entity src(v: V)
  end

  -- DECLARES the arrow label and raises nothing: a raise at this arrow is refused at the
  -- raise since proposal 071 stage (d), and this row is about the boundary.
  operation raisesArrow(s: Src, n: Int64) -> Int64 effects {Error[(s.V) -> Int64]} = n

  operation caughtArrow(s: Src) -> Result[E = (s.V) -> Int64, T = Int64] =
    Error.reify(lambda () -> raisesArrow(s, 0 - 1))
end
"#,
        ),
        (
            "beside another label",
            r#"
namespace test.n31xx.formerhost2
  import anthill.prelude.{Error, Int64, Result, String}
  sort Src
    sort V = ?
    entity src(v: V)
  end

  sort Other
    entity other(n: Int64)
  end

  operation raiseArrow(s: Src, n: Int64) -> Int64 effects {Error[(s.V) -> Int64], Error[Other]} =
    Error.raise(other(n))

  operation arrowOp(s: Src, n: Int64) -> Result[E = (s.V) -> Int64, T = Int64]
      effects {Error[Other]} =
    Error.reify[T1 = (s.V) -> Int64](lambda () -> raiseArrow(s, n))
end
"#,
        ),
    ] {
        let errs = load_errors(src);
        assert_eq!(errs.len(), 1, "{shape}: exactly one refusal, got {errs:#?}");
        for want in [
            "anthill.reflect.TypeValue[T = s.V -> Int64]",
            "its carrier `s.V -> Int64` is an arrow",
            "nothing provides it at its part `s.V`",
            "Pass a value whose type has a `TypeValue` at each of its parts",
        ] {
            assert!(errs[0].contains(want), "{shape}: expected {want:?}; got {:?}", errs[0]);
        }
    }
}

/// 077 S3b step 6b — A BOUNDARY AT AN ARROW LETS ANOTHER LABEL PASS. The hazard the row above
/// guards, a boundary that catches wide where it has no pattern, does not come back where an
/// arrow has one: `arrowOp`'s boundary at `(Int64) -> Int64` lets the `Other` its thunk raises
/// pass, and the boundary at `Other` around it catches it, `"outer"`.
///
/// Fails with the arrow not read as the `Function` it is (the temporary back-out `a`): the
/// program is refused at load, the arrow having no pattern.
#[test]
fn a_boundary_at_an_arrow_lets_another_label_pass() {
    let mut interp = crate::common::interp_for(
        r#"
namespace test.n31xx.arrowpass
  import anthill.prelude.{Error, Int64, Result, String}
  import anthill.prelude.Result.{ok, err}

  sort Other
    entity other(n: Int64)
  end

  operation raiseArrow(n: Int64) -> Int64 effects {Error[(Int64) -> Int64], Error[Other]} =
    Error.raise(other(n))

  operation arrowOp(n: Int64) -> Result[E = (Int64) -> Int64, T = Int64]
      effects {Error[Other]} =
    Error.reify[T1 = (Int64) -> Int64](lambda () -> raiseArrow(n))

  operation outer(n: Int64) -> String =
    match Error.reify[T1 = Other](lambda () -> arrowOp(n))
      case ok(_) -> "inner"
      case err(_) -> "outer"
end
"#,
    );
    let v = interp
        .call("test.n31xx.arrowpass.outer", &anthill_core::eval::HostValue::all(&[Value::Int(7)]))
        .map(|h| h.value)
        .expect("`outer(7)` answers");
    assert_eq!(crate::common::scalar_str(interp.kb(), &v).as_deref(), Some("outer"));
}

/// A REQUIREMENT OF THE LIBRARY'S SPEC AT A SORT HOLDING A FORMER WITH NO INSTANCE is refused
/// naming a value. A sort's `TypeValue` holds only where each of its type arguments has one, so
/// `Option[T = (s.V) -> Int64]` has none, `s.V` having none — the slot `Src`'s type leaves
/// unwritten in a parameter's type — and the refusal advised a `provides TypeValue[…]` row, which
/// is refused at load, and (when the boundary required `ErrorTag`, before WI-20261016-YM8HD) a
/// `provides ErrorTag[…]` row, which loaded and which no boundary read.
///
/// The requirement is a sort's (`Holder requires TypeValue[T = U]`), at `Holder[U = Option[T =
/// (s.V) -> Int64]]`. At an operation's own `requires` (`tyOf(some(lambda (x: s.V) -> 1))`) the
/// refusal is the caller's: `s.V` is a slot of the caller's parameter, and the account says to
/// declare `requires TypeValue[T = s.V]` on the caller, which covers it. The type was
/// `Option[T = (Term) -> Int64]` until 077 S3b gave every sort a `TypeValue`, an opaque one
/// included; a second row, the boundary's, was `TypePattern`'s, gone with that spec.
///
/// Until 077 S3b step 6b the row was at `Option[T = (Int64) -> Int64]`, refused as a sort
/// holding a former (`FormerCarrier::Within`: "has a STRUCTURAL FORMER — an arrow — among its
/// type arguments"). An arrow is now the `Function` application it is, which has an instance
/// where its parts do, so that walk is gone: a sort holding an arrow over a type with no
/// instance is refused as at any type argument with none, by the library's no-row text.
///
/// BACK-OUT: that text taken out, and the refusal carries the row advice again (measured with the
/// walk before the step; not measured again). Passes under each of step 6b's back-outs, by design.
#[test]
fn a_library_spec_at_a_former_inside_a_sort_is_refused_naming_a_value() {
    let errs = load_errors(
        r#"
namespace test.n31xx.within
  import anthill.prelude.{Cell, Int64, Option, Type}
  import anthill.reflect.{TypeValue}
  sort Src
    sort V = ?
    entity src(v: V)
  end
  sort Holder[U]
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    requires TypeValue[T = U]
    entity hold(u: U)
    operation tyb() -> Type = Cell[V = U]
  end

  operation ask(s: Src) -> Type = Holder[U = Option[T = (s.V) -> Int64]].tyb()
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    for want in [
        "`anthill.reflect.TypeValue[T = anthill.prelude.Option[T = s.V -> Int64]]` of `test.n31xx.within.Holder`",
        "no `anthill.reflect.TypeValue` can be made here, and `TypeValue` cannot be provided",
    ] {
        assert!(errs[0].contains(want), "expected {want:?}; got {:?}", errs[0]);
    }
    assert_names_no_row_advice("a sort's requirement", &errs[0]);
}

/// The advice a library spec's refusal must not give: a written row, which is refused at
/// load (`TypeValue`), and a `requires` in scope, which
/// hands the same refusal to the caller, every element being written.
const ROW_ADVICE: [&str; 3] = [
    "declare `provides",
    "needs a row at this instantiation",
    "in scope to take it from the caller",
];

fn assert_names_no_row_advice(shape: &str, err: &str) {
    for advice in ROW_ADVICE {
        assert!(!err.contains(advice), "{shape}: no row can stand in, so none is advised; got {err:?}");
    }
}

/// THE ADVISED REPAIR ANSWERS: the tuple replaced by a sort, the payload is caught.
///
/// CONTROL — PASSES EITHER WAY BY DESIGN: the repair was a program that runs before the
/// refusal named it.
#[test]
fn the_advised_value_of_a_sort_is_caught() {
    let mut interp = crate::common::interp_for(
        r#"
namespace test.n31xx.withinok
  import anthill.prelude.{Error, Int64, Option, Result, String}
  import anthill.prelude.Result.{ok, err}
  import anthill.prelude.Option.{some}

  sort Pair
    import anthill.prelude.{Int64, String}
    entity pair(a: Int64, b: String)
  end

  operation raisesOpt() -> Int64 effects {Error[Option[T = Pair]]} =
    Error.raise(some(pair(1, "x")))

  operation caught() -> String =
    match Error.reify(lambda () -> raisesOpt())
      case ok(_) -> "ok"
      case err(_) -> "caught"
end
"#,
    );
    let v = interp
        .call("test.n31xx.withinok.caught", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the boundary catches the payload");
    assert_eq!(crate::common::scalar_str(interp.kb(), &v).as_deref(), Some("caught"));
}

/// A LIBRARY SPEC WITH NO ROW THAT ANSWERS, AND NO FORMER IN SIGHT, gets the same kind of
/// repair: a value. Two shapes, at `Option[T = s.V]`, `s.V` being the slot `Src`'s type leaves
/// unwritten in a parameter's type, which has no `TypeValue`: through a sort's requirement at a
/// call (`Holder[U = …].tyb()`), and at a construction (`box(some(k))`). Neither advises a written
/// row — "declare `provides …`", or "… needs a row at this instantiation" — nor a `requires` in
/// scope.
///
/// The shapes were at an abstract sort (`anthill.reflect.Term`, declared `sort Term = ?`) until
/// 077 S3b gave every sort a `TypeValue`, an opaque one included: as the carrier of
/// `tyOf(t)`, which now answers `Term`, and as a declared payload, now caught (`caughtTerm`
/// answers 1). A spec was the example before that step (the step after 6b++), and a raised
/// spec is caught (`caught()` answers 1). A type argument nothing writes (`tyOf(none())`) is
/// answered since proposal 074 stage 8 (H5): the argument left unwritten, the type is `Option`.
///
/// BACK-OUT: the library arm of `RequirementRefusal::render` taken out, and the shapes carry the
/// row advice again (measured over `Term`; not measured again over `s.V`).
#[test]
fn a_library_spec_with_no_answering_row_is_refused_naming_a_value() {
    let type_value = "no `anthill.reflect.TypeValue` can be made here, and `TypeValue` cannot \
                      be provided";
    let errs = load_errors(
        r#"
namespace test.n31xx.libspec
  import anthill.prelude.{Cell, Int64, Option, Type}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{TypeValue}
  sort Src
    sort V = ?
    entity src(v: V)
  end

  sort Holder[U]
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    requires TypeValue[T = U]
    entity hold(u: U)
    operation tyb() -> Type = Cell[V = U]
  end

  sort Box
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    sort T = ?
    requires TypeValue[T = T]
    entity box(v: T)
    operation tyOf(b: Self) -> Type = TypeValue.type_value[T = T]()
  end

  operation atCall(s: Src) -> Type = Holder[U = Option[T = s.V]].tyb()
  operation atConstruction(s: Src, k: s.V) -> Type = Box.tyOf(box(some(k)))
end
"#,
    );
    assert_eq!(errs.len(), 2, "one refusal per shape, got {errs:#?}");
    for (shape, at) in [("a sort's requirement at a call", "test.n31xx.libspec.Holder.tyb"), ("a construction", "test.n31xx.libspec.Box.box")] {
        let err = errs
            .iter()
            .find(|e| e.contains(&format!("`{at}`")))
            .unwrap_or_else(|| panic!("{shape}: a refusal naming `{at}`; got {errs:#?}"));
        assert!(err.contains("`anthill.reflect.TypeValue[T = anthill.prelude.Option[T = s.V]]`"), "{shape}: {err}");
        assert!(err.contains(type_value), "{shape}: {err}");
        assert_names_no_row_advice(shape, err);
    }
    let mut term = interp_for(
        r#"
namespace test.n31xx.libterm
  import anthill.prelude.{Bool, Error, Int64, PartialEq, Type}
  import anthill.prelude.Result.{ok, err}
  import anthill.reflect.{TypeValue, Term, as_term}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = TypeValue.type_value[T = B]()

  operation ask(t: Term) -> Type = tyOf(t)
  operation askIsTerm() -> Bool = PartialEq.eq(ask(as_term(1)), Term)

  operation declaresTerm() -> Int64 effects {Error[Term]} = 1

  operation caughtTerm() -> Int64 =
    match Error.reify(lambda () -> declaresTerm())
      case ok(n) -> n
      case err(_) -> 0
end
"#,
    );
    let v = term
        .call("test.n31xx.libterm.askIsTerm", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(matches!(v, Ok(Value::Bool(true))), "`tyOf(t)` over `t: Term` answers `Term`: {v:?}");
    let v = term
        .call("test.n31xx.libterm.caughtTerm", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(matches!(v, Ok(Value::Int(1))), "a declared `Term` payload is a boundary's: {v:?}");
    let mut spec_payload = interp_for(
        r#"
namespace test.n31xx.specpayload
  import anthill.prelude.{Error, Int64}
  import anthill.prelude.Result.{ok, err}

  sort Shape
    sort T = ?
    operation area(s: T) -> Int64
  end

  sort Sq
    entity sq(side: Int64)
    provides Shape[T = Sq]
    operation area(s: Sq) -> Int64 = 4
  end

  operation declaresShape() -> Int64 effects {Error[Shape]} = 1

  operation caught() -> Int64 =
    match Error.reify(lambda () -> declaresShape())
      case ok(n) -> n
      case err(_) -> 0
end
"#,
    );
    let v = spec_payload
        .call("test.n31xx.specpayload.caught", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(matches!(v, Ok(Value::Int(1))), "a spec raised as a payload is caught: {v:?}");
    let mut interp = crate::common::interp_for(
        r#"
namespace test.n31xx.libopen
  import anthill.prelude.{Option, Type}
  import anthill.prelude.Option.{none}
  import anthill.reflect.{TypeValue}

  operation tyOf[B](x: B) -> Type requires TypeValue[T = B] = TypeValue.type_value[T = B]()

  operation ask() -> Type = tyOf(none())
end
"#,
    );
    let v = interp
        .call("test.n31xx.libopen.ask", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value)
        .expect("`tyOf(none())` answers");
    assert_eq!(crate::common::show_value(interp.kb(), &v), "Option");
}

/// AT A CONSTRUCTION, the refusals a call gets: a sort whose `requires TypeValue[T = T]` is
/// built at a sort holding a former with no instance, or at a bare one, is refused naming a
/// value — and the bare one naming its part with none. Inside a sort it was given the row
/// advice, and the bare former was told to declare a requirement slot for it, which hands the
/// refusal to the caller. The formers are arrows over `s.V`, the slot `Src`'s type leaves
/// unwritten in a parameter's type, which has no `TypeValue` (over `Term` until 077 S3b gave
/// every sort one); at a plain arrow both constructions run since 077 S3b step 6b
/// ([`a_construction_at_a_plain_arrow_runs`]).
///
/// BACK-OUT: the former check in the construction path's plain no-route arm taken out, and the
/// bare former is told to declare a slot again, and so is `wi_0gyw1_arrow_provision_labels_test::
/// two_lists_of_unrelated_names_stay_two_arrows`, whose sort-level `requires` at an arrow is
/// that shape (measured at a plain arrow, before step 6b; not measured again). The second check,
/// beside `unprovided_provision`, refused a sort holding a former (`FormerCarrier::Within`); it
/// is gone with step 6b, and the `Option` is the library's no-row text's. Fails under step 6b's
/// back-out `p`, the part finder reading only a former: the bare arrow over `Term` loaded
/// (measured before 077 S3b; not measured again over `s.V`).
#[test]
fn a_construction_at_a_former_is_refused_as_a_call_is() {
    let errs = load_errors(
        r#"
namespace test.n31xx.construct
  import anthill.prelude.{Int64, Option, Type}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{TypeValue}
  sort Src
    sort V = ?
    entity src(v: V)
  end

  sort Box
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    sort T = ?
    requires TypeValue[T = T]
    entity box(v: T)
    operation tyOf(b: Self) -> Type = TypeValue.type_value[T = T]()
  end

  operation inside(s: Src) -> Type = Box.tyOf(box(some(lambda (x: s.V) -> 1)))
  operation bare(s: Src) -> Type = Box.tyOf(box(lambda (x: s.V) -> 1))
end
"#,
    );
    assert_eq!(errs.len(), 2, "one refusal per construction, got {errs:#?}");
    for (shape, want, repair) in [
        (
            "within a sort",
            "`anthill.reflect.TypeValue[T = anthill.prelude.Option[T = s.V -> Int64]]`",
            "no `anthill.reflect.TypeValue` can be made here, and `TypeValue` cannot be provided",
        ),
        (
            "a bare former",
            "its carrier `s.V -> Int64` is an arrow, which provides `anthill.reflect.TypeValue` \
             where each of its parts does, as the `Function` application it is, and nothing \
             provides it at its part `s.V`",
            "Pass a value whose type has a `TypeValue` at each of its parts",
        ),
    ] {
        let err = errs
            .iter()
            .find(|e| e.contains(want))
            .unwrap_or_else(|| panic!("{shape}: expected {want:?}; got {errs:#?}"));
        assert!(err.contains("for the construction `test.n31xx.construct.Box.box`"), "{shape}: {err}");
        assert!(err.contains(repair), "{shape}: {err}");
        assert!(!err.contains("declare a requirement slot"), "{shape}: {err}");
        assert_names_no_row_advice(shape, err);
    }
}

/// 077 S3b step 6b — A CONSTRUCTION AT A PLAIN ARROW RUNS, inside a sort and bare: the
/// construction is handed the `TypeValue` the arrow has as the `Function` application it is, and
/// `Box.tyOf` answers it — compared by value with the type written out, and, the control, with
/// the bare arrow's answer against the `Option` one.
///
/// Fails with the arrow not read as the `Function` it is (the temporary back-out `a`): both
/// constructions are refused at load. Fails under `r` too, `E` being `Nothing`.
#[test]
fn a_construction_at_a_plain_arrow_runs() {
    let src = r#"
namespace test.n31xx.constructok
  import anthill.prelude.{Bool, Function, Int64, Option, PartialEq, Type}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{TypeValue}

  sort Box
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    sort T = ?
    requires TypeValue[T = T]
    entity box(v: T)
    operation tyOf(b: Self) -> Type = TypeValue.type_value[T = T]()
  end

  operation inside() -> Type = Box.tyOf(box(some(lambda (x: Int64) -> x)))
  operation bare() -> Type = Box.tyOf(box(lambda (x: Int64) -> x))
  operation sameInside() -> Bool =
    PartialEq.eq(inside(), Option[T = Function[A = Int64, B = Int64, E = {}]])
  operation sameBare() -> Bool = PartialEq.eq(bare(), Function[A = Int64, B = Int64, E = {}])
  operation other() -> Bool = PartialEq.eq(bare(), inside())
end
"#;
    let mut interp = interp_for(src);
    for (op, want) in [("sameInside", true), ("sameBare", true), ("other", false)] {
        let v = interp
            .call(&format!("test.n31xx.constructok.{op}"), &anthill_core::eval::HostValue::all(&[]))
            .map(|h| h.value);
        assert!(matches!(v, Ok(Value::Bool(b)) if b == want), "`{op}`: {v:?}");
    }
}

/// THE SEARCH'S OWN ACCOUNT ADVISES NO `TypeValue` ROW EITHER. A `TypeValue` the search cannot
/// make — `TypeValue.type_value[T = (Int64, s.V)]()`, `s.V` being the slot `Src`'s type leaves
/// unwritten in a parameter's type — is refused naming the part beneath that fails,
/// `TypeValue[T = s.V]`, and saying the instances are made from the type, where it was told to
/// declare `provides TypeValue[…]` on the carrier, which is refused at load, and then to add
/// `requires TypeValue[…]` in scope, which a goal at no caller's parameter has no caller to take
/// from.
///
/// Until 077 S3b the row was a provision's contract, `W provides Desc[T = Option[T = (Term) ->
/// Int64]]` with `Desc requires TypeValue[T = T]` (at `(Int64) -> Int64` until step 6b): `Term`
/// had no `TypeValue`. Every sort has one now, an opaque one included, so the contract holds, and
/// the provision answers through `Desc`'s dictionary (`viaW`); a provision names no value whose
/// type could leave a slot unwritten, so no ground contract of `TypeValue` fails any more.
///
/// BACK-OUT: the `TypeValue` arm of the resolver's no-provider hint taken out, and this fails
/// on the row advice; its `requires` tail given at a ground goal again, and it fails on that
/// (measured over the provision's contract; not measured again at the bracket). Since 077 S3b
/// (the step after 6b++) no row of `TypeValue` is stored, and the instance made from the type
/// reports the part that failed (`sort_type_value_instance`'s `TopFailure`): without the report
/// the refusal said only "nothing provides `anthill.reflect.TypeValue[T = anthill.prelude.Option[T
/// = Term -> Int64]]`".
#[test]
fn a_type_value_the_search_cannot_make_names_no_row() {
    let errs = load_errors(
        r#"
namespace test.n31xx.contract
  import anthill.prelude.{Int64, Type}
  import anthill.reflect.{TypeValue}
  sort Src
    sort V = ?
    entity src(v: V)
  end

  operation pj(s: Src) -> Type = TypeValue.type_value[T = (Int64, s.V)]()
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    assert!(
        errs[0].contains(
            "unresolved: anthill.reflect.TypeValue[T = s.V] (no `anthill.reflect.TypeValue` can be \
             made here, and `TypeValue` cannot be provided: every type's `TypeValue` is made from \
             the type, but a type parameter's, which a generic operation is handed by its callers \
             through `requires TypeValue[T = P]`; a parametric sort's, a tuple's or an arrow's is \
             made where each type argument, component or part has one)"
        ),
        "the account names the part and says why: {:?}",
        errs[0]
    );
    // Nor a `requires` in scope: the goal holds no parameter of the caller.
    assert_names_no_row_advice("a `TypeValue` the search cannot make", &errs[0]);

    let mut interp = interp_for(
        r#"
namespace test.n31xx.contractok
  import anthill.prelude.{Bool, Int64, Option, PartialEq, Type}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{TypeValue, Term}

  sort Desc
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    sort T = ?
    requires TypeValue[T = T]
    operation d() -> Type
  end

  sort W
    import anthill.prelude.{Int64, Option, Type}
    import anthill.reflect.{TypeValue, Term}
    provides Desc[T = Option[T = (Term) -> Int64]]
    operation d() -> Type = TypeValue.type_value[T = Option[T = (Term) -> Int64]]()
  end

  operation dOf[B](x: B) -> Type requires Desc[T = B] = Desc.d[T = B]()

  operation viaW() -> Bool =
    PartialEq.eq(dOf(some(lambda (x: Term) -> 1)), TypeValue.type_value[T = Option[T = (Term) -> Int64]]())
end
"#,
    );
    let v = interp
        .call("test.n31xx.contractok.viaW", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(matches!(v, Ok(Value::Bool(true))), "the provision over `Term` answers: {v:?}");
}

/// A SPEC OF THE PROGRAM'S OWN WHOSE CONTRACT HOLDS NOWHERE AT THE CALL is not advised a row
/// either: `Desc requires TypeValue[T = T]`, and at `Option[T = (s.V) -> Int64]` a row of
/// `Desc` would be refused for `TypeValue[T = Option[T = (…)]]`, as a provision's contract is
/// checked. It was told to declare `provides Desc[T = Option[T = (…)]]`, which is then
/// refused; the refusal names the contract and the library's repair. (At `(Int64) -> Int64`
/// until 077 S3b step 6b, where the contract holds and the row advice is right; over `Term`
/// until 077 S3b gave every sort a `TypeValue`.)
///
/// BACK-OUT: the contract check of `unprovided_provision` (`library_contract_unheld`)
/// answering `None`, and this fails on the row advice (measured over `Term`). The row below is
/// the control. Passes under each of step 6b's back-outs, by design.
#[test]
fn a_users_spec_whose_library_contract_holds_nowhere_is_given_its_repair() {
    let errs = load_errors(
        r#"
namespace test.n31xx.contract2
  import anthill.prelude.{Int64, Option, Type}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{TypeValue}
  sort Src
    sort V = ?
    entity src(v: V)
  end

  sort Desc
    import anthill.prelude.Type
    import anthill.reflect.{TypeValue}
    sort T = ?
    requires TypeValue[T = T]
    operation d() -> Type
  end

  operation dOf[B](x: B) -> Type requires Desc[T = B] = Desc.d()

  operation ask(s: Src) -> Type = dOf(some(lambda (x: s.V) -> 1))
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    assert!(
        errs[0].contains(
            "no row of `test.n31xx.contract2.Desc` at these bindings can answer, its own \
             contract asking `anthill.reflect.TypeValue[T = anthill.prelude.Option[T = s.V -> \
             Int64]]`: no `anthill.reflect.TypeValue` can be made here, and `TypeValue` \
             cannot be provided"
        ),
        "the contract and its repair: {:?}",
        errs[0]
    );
    assert_names_no_row_advice("a contract that holds nowhere", &errs[0]);
}

/// CONTROL — PASSES EITHER WAY BY DESIGN: a spec of the program's own at the same type keeps
/// the row advice, since a row naming the whole type answers there.
#[test]
fn control_a_users_spec_at_a_former_inside_a_sort_keeps_the_row_advice() {
    let errs = load_errors(
        r#"
namespace test.n31xx.withinuser
  import anthill.prelude.{Int64, Option, Type}
  import anthill.prelude.Option.{some}

  sort TT
    import anthill.prelude.Type
    sort T = ?
    operation valueOf() -> Type
  end

  operation tyOf[B](x: B) -> Type requires TT[T = B] = TT.valueOf[T = B]()

  operation ask() -> Type = tyOf(some((1, 2)))
end
"#,
    );
    assert_eq!(errs.len(), 1, "exactly one refusal, got {errs:#?}");
    assert!(
        errs[0].contains("declare `provides test.n31xx.withinuser.TT[T = anthill.prelude.Option["),
        "the row naming the whole type is the repair; got {:?}",
        errs[0]
    );
}

/// CONTROL — A FORMER CARRIER **WITH** A PROVISION STILL LOADS, which is what says the
/// arm above refuses "nothing provides it" and not "a former".
///
/// FOUND BY /code-review, as a FALSE CLAIM in the first cut's own message: it said "no
/// instance of `{spec}` can ever name it" and advised wrapping the former in a sort. A
/// former cannot CARRY a provision — a `provides` row is written on a sort — but a SORT
/// may carry one whose spec BINDING is a former, and that satisfies the requirement.
/// The two are different things and the message had conflated them, so its repair sent
/// the author to a different program from the one that works.
///
/// This row is the program that works. It never reaches `former_carrier` at all, because
/// `build_dep_projection` finds `Wrapper`'s row — which is exactly the point: the arm
/// fires on a failed SEARCH, and a widening of it to "a former is unprovidable" would
/// take this row red.
///
/// BACK-OUT: drop the `build_dep_projection` result check and refuse on the carrier's
/// shape alone, and this goes red while the refusal row above stays green — the pair is
/// what distinguishes the two readings.
#[test]
fn control_a_former_carrier_with_a_provision_loads() {
    let errs = load_errors(
        r#"
namespace test.n31xx.formerprov
  import anthill.prelude.{Int64, String, Type}

  sort TT
    import anthill.prelude.Type
    sort T = ?
    operation valueOf() -> Type
  end

  sort Wrapper
    import anthill.prelude.{Int64, String, Type}
    entity wrap(n: Int64)
    provides TT[T = (a: Int64, b: String)]
    operation valueOf() -> Type = Int64
  end

  operation tyOf[B](x: B) -> Type requires TT[T = B] = TT.valueOf[T = B]()

  operation ask() -> Type = tyOf((a: 1, b: "x"))
end
"#,
    );
    assert_eq!(
        errs,
        Vec::<String>::new(),
        "a sort may provide a spec AT a former binding; got {errs:#?}"
    );
}
