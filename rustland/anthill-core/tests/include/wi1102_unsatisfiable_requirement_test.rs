//! WI-1102 — an unsatisfiable `requires` at a CONCRETE carrier is a LOAD DIAGNOSTIC
//! naming the sort and the missing provision, not an internal evaluator error.
//!
//! 058 §3.10's use-site discharge: "'provides nothing at all' stops being an accepting
//! state". WI-1098 delivered the other half of that section (derive `Eq` for a lawful
//! composite, so the common case has a provision to find) and narrowed the population
//! without changing the message. Three classes remained, and all three loaded clean and
//! then answered, from inside `List.contains`:
//!
//!   Err(Internal("DeferToRequirement: requirement param `__req_eq` not bound in caller
//!    frame (running `anthill.prelude.List.contains`, requires-chain owner
//!    `anthill.prelude.List.contains`; frame binds [])"))
//!
//! ── WHICH TESTS FAIL WHEN THE CHANGE IS BACKED OUT ──────────────────────────────
//!
//! Backing out the WI-1102 park in `build_op_scoped_dicts` (its `unprovided_provision`
//! arm) fails the three headline rows here — `a_parametric_field_carrier_is_refused`,
//! `a_witness_only_provision_is_refused_at_the_carrier`, `a_noneq_composite_is_refused`
//! — and the op-scoped arm of `both_spellings_of_one_requirement_agree`. Each reverts to
//! the `Internal` above.
//!
//! Backing out the SORT-half park (`build_dispatching_dict_from_chain`'s `else if`)
//! fails the sort-level arm of `both_spellings_of_one_requirement_agree` here and of
//! `wi855_ambiguous_requirement_test::a_body_that_reads_an_unsuppliable_slot_agrees_on_
//! both_spellings`, and those are the rows that exist to catch it: WI-855 legislates that
//! the two spellings give ONE verdict, and an op-half-only fix splits them.
//!
//! Backing out `carrier_has_provision_row` (i.e. asserting "provides no" from a failed
//! goal instead of looking the row up) fails
//! `a_failing_conditional_provision_is_not_reported_as_a_missing_one` here and the wi855
//! row above. This is what the first cut did, and /code-review found it: a conditional
//! provision whose side condition fails ends `NoMatch` at the top goal exactly as a
//! missing one does.
//!
//! Backing out WHO PROVIDES (2026-11-23: the row-exists sentence chosen by whether any row
//! is at the carrier, `UnprovidedProvision::providers_at` not read for the carrier's own)
//! fails `the_row_exists_sentence_names_who_provides`,
//! `a_failing_conditional_provision_is_not_reported_as_a_missing_one` and
//! `a_witness_row_is_found_for_a_carrier_param_less_spec` here, and outside it wi855's row
//! above, n01py's `an_unmet_witness_condition_is_still_refused` and
//! `an_infinite_source_is_still_refused`, and wi_sqzpq's
//! `an_open_slot_of_a_programs_spec_gets_the_left_out_account` — each a witness's row at
//! the carrier, told "`Box` does provide".
//!
//! Backing out the BUILTIN gate in `OpSlotParkSite::for_call` fails
//! `control_a_builtin_comparison_at_a_no_instance_carrier_still_loads` here, and outside
//! this file `wi642_rule_body_requires_test::builtin_comparison_op_on_concrete_no_
//! instance_loads` plus every test that loads a stdlib-only KB and reaches
//! `SortedSet.insertSorted` — `fact Ord[T = Int64]` lives in the RUST BINDINGS, so
//! `gt(c, 0)` in that body is a fully-pinned `Ord[Int64]` with no provider. Measured
//! before the gate existed.
//!
//! THE ENCLOSING-OP GATE'S CONTROL IS INVERTED (WI-20260922-0DK3H), and the sentence
//! that used to stand here is RETRACTED rather than edited away, because it was the
//! reason the rescue survived three tickets. It read: backing the gate out "refuses the
//! stdlib itself: `platform.needs_rebuild`'s `gt(?t_in, ?t_out)` compares two
//! `Timestamp`s and `Ord[Timestamp]` has no provider anywhere."
//!
//! IT DOES NOT, AND THAT WAS MEASURED RATHER THAN ARGUED. `PartialOrd.gt` is a RESOLVER
//! BUILTIN; its default body, which is what carries the `requires`, is never entered, so
//! no `provides` row would change the outcome. The BUILTIN gate one paragraph up is what
//! covers `needs_rebuild`, and the two gates were conflated because `dep_has_searchable_
//! pin` happened to rescue the builtin shapes too (a `Timestamp` element is ground).
//! Deleting that rescue is what separated them: the sort half now takes the same
//! `!kb.is_builtin` exemption the op half always had, the stdlib loads, and
//! `a_rule_body_goal_with_no_evidence_is_refused_at_load` is refused on its own merits.
//!
//! THE READ GATE IS GONE (WI-20260921-3G1YT), and this file's own row is where it was
//! measured. Backing it out used to fail `control_a_body_that_never_reads_the_slot_still_
//! runs` here and `wi855…::other_unresolvable_causes_still_enter_unsupplied`; the ticket
//! took that as its instruction rather than as a constraint. Every parked entry is now
//! reported, because a declared `requires` is owed by the caller BECAUSE IT IS DECLARED —
//! admitting one on the strength of the callee's present body means it breaks when that
//! body changes, with nothing at the call site having moved. WI-822 LEG 2's line ("has an
//! unpinnable chain" and "needs it" are different questions) is not retracted; what is
//! retracted is answering the second from a walk of someone else's body. The repair for a
//! callee that ignores its own clause is to DELETE the clause —
//! `a_body_that_never_reads_the_slot_is_refused_and_the_clause_is_the_repair` drives it.
//!
//! PASSES EITHER WAY BY DESIGN — controls, not this ticket's evidence:
//! `control_a_derived_provision_still_loads_and_answers` (WI-1098's derivation, which
//! must keep the refusal off every lawful composite) and
//! `control_the_provision_written_on_the_carrier_loads_and_answers` (class (2) with its
//! one repair applied). They are here because the refusal must NOT fire there, which is
//! a claim about this change even though neither test needed it.
//!
//! ── the /code-review follow-ups, each its own back-out ─────────────────────────
//!
//! Backing out the SELF-REPRESENTING gate in `spec_carrier_param_or_sole` fails
//! `a_self_representing_spec_does_not_file_its_element_as_the_carrier`, and only that.
//!
//! Backing out `carrier_has_provision_row`'s use of that same ladder (reverting it to
//! `witness_dispatch_carrier`, which stops at rung 1) fails
//! `a_witness_row_is_found_for_a_carrier_param_less_spec`, and only that.
//!
//! Backing out the row-exists WORDING fails
//! `the_row_exists_sentence_does_not_claim_a_condition_it_never_checked`, and only that.
//!
//! MEASURED one at a time, each over the whole file AS IT STOOD THEN (13 rows — the
//! advice rows at the bottom came later and are outside that count): 12 pass, 1 fails.
//! The three are independent, which is the claim — a shared ladder that only one reader
//! consults is the defect all three descend from.
//!
//! NOT DRIVEN HERE, and pinned elsewhere rather than duplicated: the FULLY-PINNED gate,
//! whose control is an abstract carrier that must still enter unsupplied — `wi822
//! unbound_requirement_message_names_the_running_frame` and `wi855
//! other_unresolvable_causes_still_enter_unsupplied` are both exactly that program and
//! both still expect the eval-time raise.

use anthill_core::eval::value::Value;

// ── the three measured classes ──────────────────────────────────────────────

/// (1) PARAMETRIC FIELD — WI-1098's documented derivation gap. The classifier resolves a
/// field's type to its BASE sort, so it sees `Pair`, not `Pair[A = Float]`, and derives
/// nothing rather than claim a `Float` lawful.
const PARAMETRIC_FIELD: &str = r#"
namespace wi1102.paramfield
  import anthill.prelude.{Bool, Int64, Float, List, Pair}
  import anthill.prelude.List.{cons, nil, contains}
  import anthill.prelude.Pair.{pair}
  sort Hold
    entity hold(p: Pair[A = Float, B = Int64])
  end
  sort Driver
    operation has(n: Int64) -> Int64 =
      if contains(cons(head: hold(p: pair(fst: 1.0, snd: 2)), tail: nil),
                  hold(p: pair(fst: 1.0, snd: 2)))
      then 1 else 0
  end
end
"#;

/// (2) DISPATCHED `eq`, provision filed under the WITNESS. `eq(pebble(1), pebble(2))`
/// dispatches fine — the provision files under `PebbleEq` (WI-1069: provider and carrier
/// are two questions) — so `Pebble` itself has no row to build a dictionary from.
const WITNESS_PROVISION: &str = r#"
namespace wi1102.witness
  import anthill.prelude.{Bool, Int64, List, PartialEq}
  import anthill.prelude.List.{cons, nil, contains}
  sort Pebble
    entity pebble(n: Int64)
  end
  sort PebbleEq
    provides PartialEq[T = Pebble]
    operation eq(a: Pebble, b: Pebble) -> Bool = true
  end
  sort Driver
    operation has(n: Int64) -> Int64 =
      if contains(cons(head: pebble(n: 1), tail: nil), pebble(n: 2)) then 1 else 0
  end
end
"#;

/// (3) GENUINELY NonEq — a `Float` field, so `requires Eq[T]` is UNSATISFIABLE and no
/// provision line can fix it.
const NON_EQ: &str = r#"
namespace wi1102.noneq
  import anthill.prelude.{Bool, Int64, Float, List}
  import anthill.prelude.List.{cons, nil, contains}
  sort Pt
    entity pt(x: Float)
  end
  sort Driver
    operation has(n: Int64) -> Int64 =
      if contains(cons(head: pt(x: 1.0), tail: nil), pt(x: 1.0)) then 1 else 0
  end
end
"#;

// ── helpers ─────────────────────────────────────────────────────────────────

/// The load errors, or a panic naming the program that was supposed to be refused.
fn refusal(src: &str, what: &str) -> String {
    match crate::common::try_load_kb_with(src) {
        Err(errs) => errs.join("\n"),
        Ok(_) => panic!("{what}: expected a LOAD refusal, but the program loaded clean"),
    }
}

/// Every claim the ticket makes about the message, in one place: it must name the CALL,
/// the CARRIER SORT, and the missing PROVISION — the three things the `Internal` named
/// none of.
fn assert_names_carrier_and_provision(text: &str, callee: &str, carrier: &str, spec: &str) {
    assert!(
        text.contains(callee),
        "the refusal must name the call it is about (`{callee}`); got:\n{text}"
    );
    assert!(
        text.contains(&format!("`{carrier}` provides no `{spec}`")),
        "the refusal must name the CARRIER SORT and the provision it lacks \
         (`{carrier}` / `{spec}`) — that is the whole content the `Internal` lacked; \
         got:\n{text}"
    );
    assert!(
        text.contains(&format!("provides {spec}[T = {carrier}]")),
        "…and must spell the repair as a line the author can paste; got:\n{text}"
    );
}

fn eval_int(src: &str, op: &str) -> i64 {
    let mut interp = crate::common::interp_for(src);
    match interp.call(op, &anthill_core::eval::HostValue::all(&[Value::Int(0)])).map(|h| h.value) {
        Ok(Value::Int(n)) => n,
        other => panic!("{op}: expected an Int, got {other:?}"),
    }
}

// ── AXIS 1: the three classes are refused AT LOAD ───────────────────────────

/// Class (1). The carrier named is `Hold` — the composite whose parametric field the
/// derivation cannot see through — not `Pair` and not `Float`.
#[test]
fn a_parametric_field_carrier_is_refused() {
    let text = refusal(PARAMETRIC_FIELD, "the parametric-field carrier");
    assert_names_carrier_and_provision(
        &text,
        "anthill.prelude.List.contains",
        "wi1102.paramfield.Hold",
        "anthill.prelude.Eq",
    );
}

/// Class (2). The refusal names `Pebble` — the CARRIER — and not `PebbleEq`, which is
/// where the provision actually sits and is exactly the confusion the author must be
/// pointed out of.
#[test]
fn a_witness_only_provision_is_refused_at_the_carrier() {
    let text = refusal(WITNESS_PROVISION, "the witness-only provision");
    assert_names_carrier_and_provision(
        &text,
        "anthill.prelude.List.contains",
        "wi1102.witness.Pebble",
        "anthill.prelude.Eq",
    );
    assert!(
        !text.contains("PebbleEq"),
        "the witness sort is not the carrier and naming it would send the author to \
         the declaration that is already there; got:\n{text}"
    );
}

/// Class (3). Refused for the same reason and with the same sentence — see
/// `UnprovidedProvision`'s doc for why the message stops short of "and cannot": the
/// derived `NonEq[Pt]` that would prove impossibility is asserted by `eq_derive::run`,
/// which stands after this diagnostic is rendered.
#[test]
fn a_noneq_composite_is_refused() {
    let text = refusal(NON_EQ, "the NonEq composite");
    assert_names_carrier_and_provision(
        &text,
        "anthill.prelude.List.contains",
        "wi1102.noneq.Pt",
        "anthill.prelude.Eq",
    );
}

/// THE AGREEMENT, on both spellings of one program — WI-855's rule
/// (`a_body_that_reads_an_unsuppliable_slot_agrees_on_both_spellings`) moved to the load
/// side, where it now belongs. The op-scoped `requires` on the callee and the
/// sort-level one on its parent are the same claim written twice; a fix that parked only
/// the op half would refuse one spelling at load and let the other die at eval.
///
/// The two halves are filled from DIFFERENT channels (`op_dicts` vs the parent-bundle
/// dictionary) and read by different predicates, so this is not one code path exercised
/// twice.
#[test]
fn both_spellings_of_one_requirement_agree() {
    const OP_SCOPED: &str = r#"
  sort Reader
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = Desc.describe(x)
  end
"#;
    const SORT_LEVEL: &str = r#"
  sort Reader
    sort HT = ?
    requires Desc[T = HT]
    operation probe(x: HT) -> Int64 = Desc.describe(x)
  end
"#;
    for (which, reader) in [("opscoped", OP_SCOPED), ("sortlevel", SORT_LEVEL)] {
        let ns = format!("wi1102.agree.{which}");
        let src = format!(
            r#"
namespace {ns}
  import anthill.prelude.{{Int64}}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Mystery
    entity mystery
  end
{reader}
  sort Driver
    operation drive(n: Int64) -> Int64 = Reader.probe(mystery())
  end
end
"#
        );
        let text = refusal(&src, &format!("the {which} spelling"));
        assert_names_carrier_and_provision(
            &text,
            &format!("{ns}.Reader.probe"),
            &format!("{ns}.Mystery"),
            &format!("{ns}.Desc"),
        );
    }
}

// ── AXIS 2: the gates — each is a population the refusal must NOT reach ──────

/// **THIS ROW INVERTED AT WI-20260921-3G1YT.** It read `control_a_body_that_never_reads_
/// the_slot_still_runs` and was the READ GATE's own control: `Silent.probe` carries
/// `requires Desc[T = HT]` and answers a constant, so — the argument went — entering it
/// without the slot costs nothing, and WI-822 LEG 2's 29 stdlib bodies would all be
/// refused if it were not excused.
///
/// The gate is deleted and the row drives the repair instead. A declared `requires` is
/// owed by the caller BECAUSE IT IS DECLARED: `Driver.drive` calls `Silent.probe` at
/// `Mystery`, which provides no `Desc`, and whether `probe`'s CURRENT body happens to
/// touch the slot is not something `drive`'s author can see from the call. The clause is
/// noise, and the repair is to delete it — driven below, not asserted, because a row that
/// only pinned the new refusal would leave the author of such a callee with no way out.
///
/// AND THE 29 DID NOT NEED THE EXCUSE: the stdlib loads clean with both walks gone,
/// because those calls are DISCHARGED by route 4 (a caller holding a spec-typed value)
/// rather than excused by a body walk.
#[test]
fn a_body_that_never_reads_the_slot_is_refused_and_the_clause_is_the_repair() {
    const SRC: &str = r#"
namespace wi1102.silent
  import anthill.prelude.{Int64}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Mystery
    entity mystery
  end
  sort Silent
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = 5
  end
  sort Driver
    operation drive(n: Int64) -> Int64 = Silent.probe(mystery())
  end
end
"#;
    let text = refusal(SRC, "a declared-and-unread slot");
    assert!(
        text.contains("wi1102.silent.Desc"),
        "the refusal must name the requirement nothing supplies; got {text:?}"
    );

    // THE REPAIR, DRIVEN TO THE ANSWER: delete the clause the body never uses, and the
    // program loads and still computes 5. Asserting the value rather than the load is
    // what says the slot's absence did not quietly cost the call its body.
    let repaired = SRC.replace(
        "operation probe(x: HT) -> Int64 requires Desc[T = HT] = 5",
        "operation probe(x: HT) -> Int64 = 5",
    );
    assert_ne!(repaired, SRC, "the fixture edit must have applied");
    assert_eq!(eval_int(&repaired, "wi1102.silent.Driver.drive"), 5);
}

/// A COMPARISON AT A CARRIER WITH NO ORDER IS REFUSED, as its neighbour is
/// (WI-20260909-SM910). `PartialOrd.gt` was a resolver builtin answered structurally, and
/// this row asserted that the call loaded; its built-in answer now runs only a member a
/// carrier binds to a primitive (`Int64.gt`), so `gt(a, b)` at `Blob` is a call of
/// `PartialOrd`'s operation, and owes `PartialOrd[T = Blob]`, which nothing provides. (Until
/// WI-20261217-R4G9V the refusal named the `WeakOrd[T = Blob]` `PartialOrd.gt`'s body
/// required; that body now reads `PartialOrd`'s own `partialCompare`.)
/// Restated on an OPERATION body beside `wi642 builtin_comparison_op_on_concrete_no_
/// instance_is_refused`'s rule body.
///
/// `Blob` and NOT `Int64`: `Int64` binds its comparison to the host, and loads.
///
/// THE NEIGHBOUR is the same call shape at the same carrier through a spec op that never
/// was a builtin, refused as before. Fails with `PartialOrd.gt` registered as a builtin
/// again (`register_builtin_tag_as` in place of `register_spec_op_primitive`): the program
/// loads.
#[test]
fn a_comparison_at_a_carrier_with_no_order_is_refused_like_its_neighbour() {
    const BUILTIN: &str = r#"
namespace wi1102.builtincmp
  import anthill.prelude.{Int64, Bool}
  import anthill.prelude.PartialOrd.{gt}
  sort Blob
    entity blob(v: Int64)
  end
  sort Driver
    operation later(a: Blob, b: Blob) -> Bool = gt(a, b)
  end
end
"#;
    let text = refusal(BUILTIN, "the comparison at `Blob`");
    assert!(
        text.contains("`anthill.prelude.PartialOrd[T = wi1102.builtincmp.Blob]` cannot be supplied")
            && text.contains("`anthill.prelude.PartialOrd.gt`"),
        "`gt` at `Blob` owes the `PartialOrd[T = Blob]` nothing provides; got:\n{text}"
    );

    // THE NEIGHBOUR: identical but for the spec op, which is not a builtin.
    const NOT_BUILTIN: &str = r#"
namespace wi1102.builtincmp.nb
  import anthill.prelude.{Int64, Bool}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Blob
    entity blob(v: Int64)
  end
  sort Reader
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = Desc.describe(x)
  end
  sort Driver
    operation later(a: Blob) -> Int64 = Reader.probe(a)
  end
end
"#;
    let text = refusal(NOT_BUILTIN, "the non-builtin neighbour");
    assert!(
        text.contains("`wi1102.builtincmp.nb.Blob` provides no `wi1102.builtincmp.nb.Desc`"),
        "the neighbour must be REFUSED — it is what says the fixture above is inside \
         the population and exempted, rather than never reaching the check; got:\n{text}"
    );
}

/// WI-20260922-0DK3H — **INVERTED.** This was the ENCLOSING-OP GATE's control: a
/// rule-body goal reaches eval through the SLD bridge, which resolves real provider
/// dictionaries from the CONCRETE argument values at fire time, so a carrier that
/// provides nothing was the ORDINARY case there. That premise is deleted.
///
/// ITS STATED REASON DISSOLVED RATHER THAN BEING OVERRULED, which is why this is an
/// inversion and not a regression. The row's own justification was "refusing it at load
/// takes the stdlib's own `needs_rebuild` with it" — `platform.needs_rebuild`'s
/// `gt(?t_in, ?t_out)` over two `Timestamp`s, which no `Ord[Timestamp]` provides.
/// MEASURED: it does NOT. `PartialOrd.gt` is a RESOLVER BUILTIN, whose default body
/// carrying the `requires` is never entered, and the builtin exemption
/// [`OpSlotParkSite::for_call`] already took now also guards the sort half. The stdlib
/// loads; only the shape below, which has no such excuse, is refused.
///
/// WHY IT IS REFUSED: nothing pins `HT`, the clause declares no `require[…]`, `Mystery`
/// provides no `Desc`, and `Desc` has no provider the facts could complete to. The slot
/// has no filler anywhere, and before this ticket that was discovered at eval.
///
/// ITS CONTROL IS [`a_rule_body_goal_that_pins_its_carrier_loads_and_answers`], which is
/// the same clause with the one thing it lacks.
#[test]
fn a_rule_body_goal_with_no_evidence_is_refused_at_load() {
    const SRC: &str = r#"
namespace wi1102.rulebody
  import anthill.prelude.{Int64, Bool}
  import anthill.prelude.PartialEq.{eq}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Mystery
    entity mystery
  end
  sort Holder
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = Desc.describe(x)
  end
  rule described(?x, ?n: Int64) :- eq(Holder.probe(?x), ?n)
end
"#;
    let text = refusal(SRC, "a rule-body goal with no evidence");
    assert!(
        text.contains("wi1102.rulebody.Desc"),
        "the refusal must name the spec whose evidence is missing; got:\n{text}"
    );
}

/// WI-20260922-0DK3H — **THE REPAIR, DRIVEN.** The row above refuses and its message
/// names two repairs; this drives the first — "pin the element at this call" — and it
/// ANSWERS rather than merely loading, because "it loads clean" is not evidence that a
/// dictionary was built.
///
/// THE OTHER REPAIR, the `require[…]` bracket, is driven where the bracket is
/// LOAD-BEARING and deliberately not here: `wi_x9pb4 …::the_woven_spelling_answers_both_
/// boxes` and `wi_nx4fd …::the_woven_spelling_is_the_repair`, whose carriers nothing else
/// types. A bracket written beside the pin below would pass with the bracket DELETED,
/// which is the one thing a row demonstrating a channel must not do.
///
/// The answer `7` is `Leaf`'s own `describe`, so a route that resolved nothing binds
/// nothing here.
#[test]
fn a_rule_body_goal_that_pins_its_carrier_loads_and_answers() {
    const SRC: &str = r#"
namespace wi1102.rulebodyok
  import anthill.prelude.{Int64, Bool}
  import anthill.prelude.PartialEq.{eq}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Leaf
    entity leaf
    provides Desc[T = Leaf]
    operation describe(x: Leaf) -> Int64 = 7
  end
  sort Holder
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = Desc.describe(x)
  end
  rule described(?n: Int64) :- eq(Holder.probe(leaf()), ?n)
end
"#;
    // GROUND queries, for the reason `wi842_bracketless_readers_test::rule_answers`
    // states at its own site: an unbound query var trips the caller-var delay pre-check
    // and the body never runs (the WI-483 pattern), so a free `?n` would measure the
    // delay rather than the dictionary.
    let mut kb = crate::common::load_kb_with(SRC);
    let functor = kb.resolve_symbol("wi1102.rulebodyok.described");
    let mut definite_for = |answer: i64| {
        let a = kb.alloc(anthill_core::kb::term::Term::Const(
            anthill_core::kb::term::Literal::Int(answer),
        ));
        let goal = kb.alloc(anthill_core::kb::term::Term::Fn {
            functor,
            pos_args: smallvec::SmallVec::from_slice(&[a]),
            named_args: smallvec::SmallVec::new(),
        });
        kb.resolve(&[goal], &anthill_core::kb::resolve::ResolveConfig::default()).expect("the query types")
            .iter()
            .filter(|s| s.is_definite())
            .count()
    };
    assert_eq!(
        definite_for(7),
        1,
        "the call pins `HT = Leaf` and `Leaf provides Desc`, so the dictionary is \
         determined at load and the rule must FIRE for `Leaf`'s own answer"
    );
    assert_eq!(
        definite_for(9),
        0,
        "…and REFUTE any other, so the row above is a verdict rather than a search that \
         happened to succeed"
    );
}

/// A CONDITIONAL provision that fails is NOT "the carrier provides nothing", and the
/// message must not say it is (found by /code-review on the first cut, which said it).
///
/// `Quiet` provides `Desc[T = Box[B = E]]` conditional on `Desc[T = E]`, so `Box` HAS a
/// `Desc` provider; the goal `Desc[Box[B = Mystery]]` fails only because `Mystery` has
/// none. Both cases end `NoMatch` at the top goal, which is exactly why inferring the
/// sentence from the failure was wrong — the row has to be LOOKED UP.
///
/// The program is still refused: the requirement genuinely cannot be supplied and the
/// body reads it. What changes is where the author is sent. Told "declare `provides
/// Desc[…]` on `Box`" they would write a second row for a carrier that already has one.
///
/// FAILS IF `carrier_has_provision_row` IS BACKED OUT — the message reverts to "`Box`
/// provides no `Desc`", which the first assertion here rejects by name.
#[test]
fn a_failing_conditional_provision_is_not_reported_as_a_missing_one() {
    const SRC: &str = r#"
namespace wi1102.cond
  import anthill.prelude.{Int64}
  import anthill.prelude.Option.{none}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Mystery
    entity mystery
  end
  sort Box
    sort B = ?
    entity box(inner: B)
  end
  sort Quiet
    sort E = ?
    requires Desc[T = E]
    provides Desc[T = Box[B = E]]
    operation describe(b: Box[B = E]) -> Int64 = 5
  end
  sort Reader
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = Desc.describe(x)
  end
  sort Driver
    operation drive(n: Int64) -> Int64 = Reader.probe(box(inner: mystery()))
  end
end
"#;
    let text = refusal(SRC, "the failing conditional provision");
    assert!(
        !text.contains("`wi1102.cond.Box` provides no `wi1102.cond.Desc`"),
        "`Box` DOES provide `Desc` — conditionally, via `Quiet` — so saying it provides \
         none is false, and the `provides` line it prescribes would be a second row for \
         a carrier that already has one; got:\n{text}"
    );
    assert!(
        text.contains("`wi1102.cond.Quiet` provides `wi1102.cond.Desc` at `wi1102.cond.Box`")
            && text.contains("conditional"),
        "the refusal must still name `Box`, name `Quiet` as who provides there, and say the \
         CONDITION is what failed, so the author looks at the type argument; got:\n{text}"
    );

    // THE NEIGHBOUR, one line different: the same program at an argument that DOES
    // provide `Desc`. It must load and answer — the conditional row is real, and this
    // is what says the refusal above is about the argument rather than about `Box`.
    const SATISFIED: &str = r#"
namespace wi1102.cond.ok
  import anthill.prelude.{Int64}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Leaf
    entity leaf
    provides Desc[T = Leaf]
    operation describe(x: Leaf) -> Int64 = 3
  end
  sort Box
    sort B = ?
    entity box(inner: B)
  end
  sort Quiet
    sort E = ?
    requires Desc[T = E]
    provides Desc[T = Box[B = E]]
    operation describe(b: Box[B = E]) -> Int64 = 5
  end
  sort Reader
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = Desc.describe(x)
  end
  sort Driver
    operation drive(n: Int64) -> Int64 = Reader.probe(box(inner: leaf()))
  end
end
"#;
    assert_eq!(
        eval_int(SATISFIED, "wi1102.cond.ok.Driver.drive"),
        5,
        "with the condition satisfied the conditional provision resolves and the body \
         runs — so the refusal above is about `Mystery`, not about `Box`"
    );
}

// ── AXIS 3: the positives the refusal must not swallow ───────────────────────

/// CONTROL (WI-1098). A `provides`-less composite whose fields are all lawfully `Eq`
/// gets a DERIVED provision, so the goal resolves and nothing is refused. This is the
/// acceptance clause "the refusal must not fire where a provision was derived", and it
/// is driven to an ANSWER rather than to a clean load — a program that loads and cannot
/// run would satisfy the weaker claim.
#[test]
fn control_a_derived_provision_still_loads_and_answers() {
    const SRC: &str = r#"
namespace wi1102.derived
  import anthill.prelude.{Bool, Int64, List}
  import anthill.prelude.List.{cons, nil, contains}
  sort Colour
    entity red
    entity green
    entity blue
  end
  sort Driver
    operation hasRed(n: Int64) -> Int64 =
      if contains(cons(head: red, tail: cons(head: green, tail: nil)), red) then 1 else 0
    operation hasBlue(n: Int64) -> Int64 =
      if contains(cons(head: red, tail: cons(head: green, tail: nil)), blue) then 1 else 0
  end
end
"#;
    assert_eq!(eval_int(SRC, "wi1102.derived.Driver.hasRed"), 1);
    assert_eq!(
        eval_int(SRC, "wi1102.derived.Driver.hasBlue"),
        0,
        "the negative twin: a refusal-free load that answered TRUE everywhere would \
         pass the positive half alone"
    );
}

/// CONTROL, and the tightest one here: class (2) with its ONE repair applied — the
/// `provides` line moved onto the carrier, which is precisely what the refusal tells the
/// author to write. Everything else is byte-identical to `WITNESS_PROVISION`, so this
/// says the diagnostic's advice is correct and not merely well-formed.
#[test]
fn control_the_provision_written_on_the_carrier_loads_and_answers() {
    const SRC: &str = r#"
namespace wi1102.repaired
  import anthill.prelude.{Bool, Int64, List, PartialEq, Eq}
  import anthill.prelude.List.{cons, nil, contains}
  sort Pebble
    entity pebble(n: Int64)
    provides PartialEq[T = Pebble]
    provides Eq[T = Pebble]
  end
  sort Driver
    operation has(n: Int64) -> Int64 =
      if contains(cons(head: pebble(n: 1), tail: nil), pebble(n: 2)) then 1 else 0
    operation hasIt(n: Int64) -> Int64 =
      if contains(cons(head: pebble(n: 1), tail: nil), pebble(n: 1)) then 1 else 0
  end
end
"#;
    assert_eq!(
        eval_int(SRC, "wi1102.repaired.Driver.hasIt"),
        1,
        "with the provision on the CARRIER the dictionary builds and `contains` answers"
    );
    assert_eq!(eval_int(SRC, "wi1102.repaired.Driver.has"), 0);
}

// ── /code-review follow-ups on the carrier-parameter ladder ─────────────────
//
// Three findings on the shipped WI-1102, all about the SECOND rung of "which type
// parameter holds the carrier" (`spec_carrier_param_or_sole`). Fixed inline rather than
// filed, per the repo's follow-up rule.

/// RUNG 2 MUST NOT FIRE FOR A SELF-REPRESENTING SPEC.
///
/// `spec_carrier_param` answers `None` for two different reasons, and only one of them
/// licenses "the sole type parameter is the carrier". A spec with no receiving surface
/// (`Eq`, `NonEq`, `Monad`) has a sole parameter that IS the carrier. A SELF-REPRESENTING
/// one — an operation receiving on the sort itself, `Container.head(c: Container)` — does
/// not: its parameter is the ELEMENT. Reading it as the carrier is WI-1076's measured
/// defect, which filed seven stdlib provisions at the type VARIABLE `T`; here it would
/// send the author to declare `provides Container[T = Mystery]` on `Mystery`, the
/// element, when the provision belongs on whatever sort IS a container of it.
///
/// Every self-representing spec in the stdlib carries a second type parameter, so this
/// needs a written one-parameter spec to reach — which is also why the shipped code was
/// green: the corpus cannot get here (WI-979's shape).
///
/// CONTROL — FAILS with the `spec_is_self_representing` gate removed from
/// `spec_carrier_param_or_sole`: the refusal then names `Mystery` as the sort that
/// provides no `Container`, which the assertion below rejects by name.
#[test]
fn a_self_representing_spec_does_not_file_its_element_as_the_carrier() {
    const SRC: &str = r#"
namespace wi1102.selfrep
  import anthill.prelude.{Int64}
  import anthill.prelude.Option.{none}
  sort Container
    sort T = ?
    -- RECEIVES ON THE SORT: self-representing. `T` is the element type.
    operation head(c: Self) -> T
    -- ... and a non-receiving member, so a requirement holder's body can READ the slot.
    operation tag() -> Int64
  end
  sort Mystery
    entity mystery
  end
  sort Reader
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Container[T = HT] = Container.tag()
  end
  sort Driver
    operation drive(n: Int64) -> Int64 = Reader.probe(mystery())
  end
end
"#;
    let text = match crate::common::try_load_kb_with(SRC) {
        Err(errs) => errs.join("\n"),
        Ok(_) => String::new(),
    };
    assert!(
        !text.contains("`wi1102.selfrep.Mystery` provides no `wi1102.selfrep.Container`"),
        "`Mystery` is `Container`'s ELEMENT, not its carrier — a self-representing spec \
         binds no carrier in its parameters, so no sort can be named here and none must \
         be; got:\n{text}"
    );
    assert!(
        !text.contains("provides Container[T = wi1102.selfrep.Mystery] on"),
        "…and no repair line may prescribe the element as the provider; got:\n{text}"
    );
}

/// THE TWO HALVES OF THE DIAGNOSTIC MUST DECODE THE CARRIER THE SAME WAY.
///
/// `unprovided_provision` picks the carrier off the ladder; `carrier_has_provision_row`
/// then asks whether that sort already has a row, and its answer picks WHICH of the two
/// sentences is rendered. It used to ask through `witness_dispatch_carrier`, which stops
/// at rung 1 — right for its other callers (WI-1076), wrong here, because rung 1 answers
/// `None` for exactly the carrier-param-less family rung 2 exists to serve. Every WITNESS
/// row for such a spec then decoded to the PROVIDER, so `has_a_row` could never be true
/// and a carrier whose provision lives on another sort was told it had none.
///
/// `Lawful` has a sole parameter and no operation receiving on anything, so rung 2 names
/// `T`. `Quiet` provides `Lawful[T = Box[B = E]]` conditionally, so `Box` HAS a row; the
/// goal fails only because `Mystery` has none. This is `a_failing_conditional_provision_
/// is_not_reported_as_a_missing_one` one family over — that fixture's `Desc` has a
/// carrier PARAM (`describe(x: T)`), so it never left rung 1.
///
/// CONTROL — FAILS with `carrier_has_provision_row` reverted to
/// `witness_dispatch_carrier(...).unwrap_or(provider)`: the message becomes "`Box`
/// provides no `Lawful`", rejected by name below.
#[test]
fn a_witness_row_is_found_for_a_carrier_param_less_spec() {
    const SRC: &str = r#"
namespace wi1102.witnessrow
  import anthill.prelude.{Int64}
  sort Lawful
    sort T = ?
    -- Receives on NOTHING (the `NonEq.nonEqRefl` shape): no carrier PARAM, and not
    -- self-representing either — so the sole parameter `T` IS the carrier.
    operation mark() -> Int64
  end
  sort Mystery
    entity mystery
  end
  sort Box
    sort B = ?
    entity box(inner: B)
  end
  sort Quiet
    sort E = ?
    requires Lawful[T = E]
    provides Lawful[T = Box[B = E]]
    operation mark() -> Int64 = 5
  end
  sort Reader
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Lawful[T = HT] = Lawful.mark()
  end
  sort Driver
    operation drive(n: Int64) -> Int64 = Reader.probe(box(inner: mystery()))
  end
end
"#;
    let text = refusal(SRC, "the witness row at a carrier-param-less spec");
    assert!(
        !text.contains("`wi1102.witnessrow.Box` provides no `wi1102.witnessrow.Lawful`"),
        "`Box` DOES provide `Lawful` — via the witness `Quiet` — so the sentence that \
         sends the author to write a row on `Box` is the wrong one; got:\n{text}"
    );
    assert!(
        text.contains(
            "`wi1102.witnessrow.Quiet` provides `wi1102.witnessrow.Lawful` at \
             `wi1102.witnessrow.Box`, but no such row answers"
        ),
        "the refusal must still name `Box` and select the row-exists sentence, naming \
         `Quiet` as who provides there; got:\n{text}"
    );
    assert!(
        !text.contains("`wi1102.witnessrow.Box` does provide"),
        "`Box` provides nothing itself — the row at it is `Quiet`'s; got:\n{text}"
    );
}

/// THE ROW-EXISTS SENTENCE NAMES WHO PROVIDES (decided with the user 2026-11-23). A
/// witness's row at a carrier is no provision BY the carrier: beside `W provides Desc[T =
/// Box[V = Int64]]` alone, a call at `Box[V = String]` was refused "`Box` does provide
/// `Desc`, but no row of it answers", and `Box` provides nothing. Now the witness is named —
/// "`W` provides `Desc` at `Box`, but no such row answers" — two witnesses both, and the
/// carrier's own row, beside a witness's, keeps "`Box` does provide".
///
/// FAILS backed out (the sentence chosen by whether ANY row is at the carrier, as before):
/// the first two programs, each refused "`…Box` does provide `…Desc`". The third passes
/// either way by design: the carrier's own row is the case the old sentence was true of.
#[test]
fn the_row_exists_sentence_names_who_provides() {
    let program = |witnesses: &str, own: &str| {
        format!(
            r#"
namespace wi1102.who
  import anthill.prelude.{{Int64, String, Bool}}
  sort Desc
    sort T = ?
    operation d(x: T) -> Int64
  end
  sort Box
    sort V = ?
    entity box(v: V)
{own}  end
{witnesses}  operation mk() -> Box[V = String] = box(v: "s")
  operation go() -> Int64 = Desc.d(mk())
end
"#
        )
    };
    let witness = |name: &str, at: &str| {
        format!(
            "  sort {name}\n    import wi1102.who.{{Desc, Box}}\n    provides Desc[T = Box[V = {at}]]\n    \
             operation d(x: Box[V = {at}]) -> Int64 = 1\n  end\n"
        )
    };
    let one = refusal(&program(&witness("W", "Int64"), ""), "one witness at `Box`");
    assert!(
        one.contains(
            "`wi1102.who.W` provides `wi1102.who.Desc` at `wi1102.who.Box`, but no such row \
             answers at these bindings"
        ) && one.contains("on `wi1102.who.Box` or on a witness sort"),
        "one witness: named as who provides, both repairs named; got:\n{one}"
    );
    assert!(!one.contains("`wi1102.who.Box` does provide"), "`Box` provides nothing:\n{one}");
    let two = refusal(
        &program(&format!("{}{}", witness("W1", "Int64"), witness("W2", "Bool")), ""),
        "two witnesses at `Box`",
    );
    assert!(
        two.contains("`wi1102.who.W1` and `wi1102.who.W2` provide `wi1102.who.Desc` at `wi1102.who.Box`"),
        "two witnesses: both named; got:\n{two}"
    );
    let own = refusal(
        &program(
            &witness("W", "Bool"),
            "    provides Desc[T = Box[V = Int64]]\n    operation d(x: Box[V = Int64]) -> Int64 = 2\n",
        ),
        "the carrier's own row beside a witness's",
    );
    assert!(
        own.contains("`wi1102.who.Box` does provide `wi1102.who.Desc`, but no row of it answers"),
        "the carrier's own row: the carrier does provide; got:\n{own}"
    );
}

/// THE ROW-EXISTS SENTENCE MUST NOT NAME A MECHANISM THE LOOKUP NEVER CHECKED.
///
/// `carrier_has_provision_row` proves only that SOME row keyed by this base exists —
/// deliberately, per its doc. It used to select a sentence asserting the row is
/// CONDITIONAL and that "the missing provision belongs on that argument's sort, not on
/// `{carrier}`". An UNCONDITIONAL row at a different instantiation makes the lookup true
/// too, and there the ruled-out repair — a second row on the carrier — is the correct
/// one.
///
/// `Box` provides `Desc` at `B = Int64` only, unconditionally; the call needs it at
/// `B = Mystery`.
///
/// CONTROL — FAILS against the shipped wording, which tells this author the gap is on
/// `Mystery`'s sort and explicitly not on `Box`. Both repairs are now named, because
/// which one applies is precisely what this lookup does not know.
#[test]
fn the_row_exists_sentence_does_not_claim_a_condition_it_never_checked() {
    const SRC: &str = r#"
namespace wi1102.uncond
  import anthill.prelude.{Int64}
  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64
  end
  sort Mystery
    entity mystery
  end
  sort Box
    sort B = ?
    entity box(inner: B)
    provides Desc[T = Box[B = Int64]]
    operation describe(x: Box[B = Int64]) -> Int64 = 5
  end
  sort Reader
    sort HT = ?
    operation probe(x: HT) -> Int64 requires Desc[T = HT] = Desc.describe(x)
  end
  sort Driver
    operation drive(n: Int64) -> Int64 = Reader.probe(box(inner: mystery()))
  end
end
"#;
    let text = refusal(SRC, "the unconditional row at another instantiation");
    assert!(
        !text.contains("belongs on that argument's sort, not on"),
        "the lookup proved only that a row EXISTS; `Box`'s row here is unconditional and \
         at another instantiation, so ruling out a second row on `Box` rules out the \
         correct repair; got:\n{text}"
    );
    assert!(
        text.contains("no row of it answers at these bindings"),
        "the sentence must say what was actually established; got:\n{text}"
    );
}

// ── the advice must be a REPAIR (WI-20260917-S8JYF's follow-up) ──────────────
//
// S8JYF retired `fact Spec[…]` as a provision — "a `fact` is an ordinary fact and
// nothing else" — and left this refusal offering it twice: the generic hint said "add
// `fact Eq[…]`" and the carrier clause "(or assert the `fact`)". MEASURED while filing
// WI-20260918-CKD4J: an author who did what the refusal said got the same refusal back.
//
// WHICH ROWS FAIL WHEN THE MESSAGE CHANGE IS BACKED OUT:
// `the_refusal_advises_provides_and_never_the_retired_fact_spelling`, and the TEXT
// assertion of `control_the_provision_written_in_a_namespace_block_loads_and_answers`
// (the old message named no `namespace` block). Everything else here passes EITHER WAY
// BY DESIGN — the loads are what makes the printed advice TRUE (each place it names
// loads and answers; the spelling it dropped, and the NESTED placement it warns
// against, do not), and all of that was true before anything printed it.
//
// ONE CLASS IS EXCEPTED, and on purpose: for a carrier that is genuinely `NonEq` (class
// (3), `NON_EQ`) no provision line is a repair — applying the advice trades this refusal
// for `IncompatibleEqNonEq`. The sentence is the same there because this diagnostic
// renders BEFORE `eq_derive::run` asserts the `NonEq` half; `UnprovidedProvision`'s doc
// says why that is left as-is rather than half-answered. "A REPAIR" above is a claim
// about classes (1) and (2).

/// The refusal names `provides`, names EVERY place one can be written — the carrier's
/// declaration, a TOP-LEVEL `namespace` block at its address, a witness sort — and
/// offers the retired `fact` spelling in neither of its two sentences.
#[test]
fn the_refusal_advises_provides_and_never_the_retired_fact_spelling() {
    let text = refusal(WITNESS_PROVISION, "the witness-only provision");
    assert!(
        text.contains("declare `provides anthill.prelude.Eq[…]` on the carrier"),
        "the generic hint must advise `provides`; got:\n{text}"
    );
    assert!(
        text.contains("in its own declaration")
            && text.contains("`namespace wi1102.witness.Pebble` block at the file's TOP LEVEL"),
        "the carrier clause must name both places a provision is written ON the carrier — \
         its declaration, and a `namespace` block at its QUALIFIED address for an author \
         who cannot edit it, which is a repair only at the file's top level; got:\n{text}"
    );
    assert!(
        text.contains("on the carrier or on a witness sort;")
            && text.contains("or on a witness sort — or call an operation"),
        "BOTH sentences must offer the witness route (058) — the generic hint and the \
         carrier clause; got:\n{text}"
    );
    // The requirement is ground, so no caller could say it: a `requires` in scope would move
    // the refusal to the caller (WI-20260908-9WVT7's seventh review).
    assert!(
        !text.contains("add `requires"),
        "a ground requirement is advised no `requires` in scope; got:\n{text}"
    );
    assert!(
        !text.contains("`fact"),
        "a `fact` provides nothing since WI-20260917-S8JYF, so no sentence of this \
         refusal may offer one; got:\n{text}"
    );
}

/// The THIRD place the message names, driven, and here the smallest repair there is:
/// `PebbleEq` already holds the `PartialEq` row, so ONE line on it answers the refusal.
/// Passes either way BY DESIGN (see the section header) — what it guards is the advice
/// staying true. `contains` answers 1 through `PebbleEq`'s always-true `eq`, which a
/// structural compare of `pebble(1)` and `pebble(2)` would not.
#[test]
fn control_the_provision_written_on_a_witness_sort_loads_and_answers() {
    let repaired = WITNESS_PROVISION
        .replace("wi1102.witness", "wi1102.witnessfixed")
        .replace(
            "{Bool, Int64, List, PartialEq}",
            "{Bool, Int64, List, PartialEq, Eq}",
        )
        .replace(
            "    provides PartialEq[T = Pebble]\n",
            "    provides PartialEq[T = Pebble]\n    provides Eq[T = Pebble]\n",
        );
    assert!(
        repaired.contains("provides Eq[T = Pebble]"),
        "the fixture edit must have landed, or this row drives the refused program"
    );
    assert_eq!(eval_int(&repaired, "wi1102.witnessfixed.Driver.has"), 1);
}

/// The SECOND place the message names, driven: the carrier is declared in one namespace
/// and the provision is written from OUTSIDE it, in a `namespace` block at the carrier's
/// qualified address. `control_the_provision_written_on_the_carrier_loads_and_answers`
/// drives the first place.
///
/// THE CARRIER IS A BOUNDARY ON PURPOSE. `Pebble` declares its own `eq`, so `eq_derive`
/// leaves it alone now and after WI-20260918-CKD4J alike — with a carrier the derivation
/// reaches, the block would not be load-bearing and this would measure nothing. Both
/// halves are asserted for that reason: WITHOUT the block the program is refused, WITH it
/// the program loads and `contains` answers through the carrier's own always-true `eq`
/// (`pebble(2)` is "found" in `[pebble(1)]`), which a structural compare would not.
#[test]
fn control_the_provision_written_in_a_namespace_block_loads_and_answers() {
    // `block` lands at the FILE'S TOP LEVEL, `nested` inside `namespace {ns}.app` — the
    // two placements of one and the same text.
    let program = |ns: &str, block: &str, nested: &str| {
        format!(
            r#"
namespace {ns}.lib
  import anthill.prelude.{{Int64, Bool}}
  sort Pebble
    entity pebble(n: Int64)
    operation eq(a: Pebble, b: Pebble) -> Bool = true
  end
end
{block}
namespace {ns}.app
  import anthill.prelude.{{Bool, Int64, List}}
  import anthill.prelude.List.{{cons, nil, contains}}
  import {ns}.lib.Pebble
  import {ns}.lib.Pebble.{{pebble}}
{nested}
  sort Driver
    operation has(n: Int64) -> Int64 =
      if contains(cons(head: pebble(n: 1), tail: nil), pebble(n: 2)) then 1 else 0
  end
end
"#
        )
    };
    let text = refusal(
        &program("wi1102.outside.no", "", ""),
        "the boundary carrier with no provision anywhere",
    );
    assert!(
        text.contains("`namespace wi1102.outside.no.lib.Pebble` block"),
        "the refusal must print the very address the repair below is written at; \
         got:\n{text}"
    );
    let block = |ns: &str| {
        format!(
            "namespace {ns}.lib.Pebble\n  import anthill.prelude.{{Eq}}\n  \
             provides Eq[T = Pebble]\nend"
        )
    };
    assert_eq!(
        eval_int(
            &program("wi1102.outside.yes", &block("wi1102.outside.yes"), ""),
            "wi1102.outside.yes.app.Driver.has"
        ),
        1,
        "with the provision written from outside, at the carrier's address, the \
         dictionary builds and `contains` dispatches to `Pebble`'s own `eq`"
    );

    // WHY THE MESSAGE SAYS "AT THE FILE'S TOP LEVEL": the SAME block, pasted inside the
    // author's own namespace, is no repair. A nested `namespace` name is read relative to
    // the enclosing one, so it opens `…app.wi1102.outside.nested.lib.Pebble` — a namespace
    // with no sort at it — and the original refusal stands beside the new one. Passes
    // either way BY DESIGN: it is what makes the qualifier in the advice TRUE.
    let text = refusal(
        &program("wi1102.outside.nested", "", &block("wi1102.outside.nested")),
        "the qualified `namespace` block nested in another namespace",
    );
    assert!(
        text.contains("wi1102.outside.nested.app.wi1102.outside.nested.lib.Pebble"),
        "the nested block must open a RELATIVE namespace, not the carrier's address; \
         got:\n{text}"
    );
    assert_names_carrier_and_provision(
        &text,
        "anthill.prelude.List.contains",
        "wi1102.outside.nested.lib.Pebble",
        "anthill.prelude.Eq",
    );
}

/// The spelling the message DROPPED, driven: it is still refused, which is the whole
/// reason the message may not offer it. `WITNESS_PROVISION` with the old advice applied
/// verbatim — a namespace-level `fact Eq[T = Pebble]` — and nothing else changed.
#[test]
fn control_the_retired_fact_spelling_is_still_refused() {
    const SRC: &str = r#"
namespace wi1102.factadvice
  import anthill.prelude.{Bool, Int64, List, PartialEq, Eq}
  import anthill.prelude.List.{cons, nil, contains}
  sort Pebble
    entity pebble(n: Int64)
  end
  sort PebbleEq
    provides PartialEq[T = Pebble]
    operation eq(a: Pebble, b: Pebble) -> Bool = true
  end
  fact Eq[T = Pebble]
  sort Driver
    operation has(n: Int64) -> Int64 =
      if contains(cons(head: pebble(n: 1), tail: nil), pebble(n: 2)) then 1 else 0
  end
end
"#;
    let text = refusal(SRC, "the old advice, applied verbatim");
    assert_names_carrier_and_provision(
        &text,
        "anthill.prelude.List.contains",
        "wi1102.factadvice.Pebble",
        "anthill.prelude.Eq",
    );
}
