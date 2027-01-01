//! WI-20260917-NR6FJ DEFECT B — A DEFAULTED SPEC OP AND ITS BODY-LESS TWIN ANSWER THE SAME
//! at the instance the call names; it no longer folds the spec's own default.
//!
//! The call names its instance in its bracket (user, 2026-10-17):
//!
//! ```text
//! operation viaop() -> Int64 requires Desc[T = Rich] = Desc.tag[T = Rich]()
//! ```
//!
//! and `Rich`'s `tag` answers, whether the spec's `tag` carries a default body or not. A
//! `requires` in scope supplies the evidence for the instance a call names and does not
//! stand in for the bracket: `Desc.tag()` beside the same clause is refused at load,
//! advising `Desc.tag[T = Rich]()`. Until 2026-10-17 the clause decided — the declared
//! slot was a carrier source (`carrier_from_declared_slot`, this ticket's), and the two
//! spellings were made to agree by reading it.
//!
//! ## The measurement that made this a defect and not a policy
//!
//! Same program, and the ONLY difference between the two rows is whether the spec's
//! operation happens to carry a default body:
//!
//! | `Desc.tag`                     | before NR6FJ | now (bracket written) |
//! |--------------------------------|--------------|-----------------------|
//! | `operation tag() -> Int64`     | 7 ✓          | 7                     |
//! | `operation tag() -> Int64 = 1` | **1**        | **7**                 |
//!
//! Adding a default to a spec silently changed a caller's answer from 7 to 1 — and the
//! caller cannot see the thing that decided it. That contradicts the rule the codebase
//! states at [`spec_op_parent_sort`]: *"defaults fill gaps, they do not shadow"*.
//!
//! ## Since WI-20261105-CBRD2
//!
//! A static operation with a body is the spec's own, and no provider overrides it (decided with
//! the user 2026-11-14): the `DEFAULTED` spelling beside `Rich`'s and `Other`'s own `tag` is
//! refused at load, naming the override, and the two spellings no longer meet at one program.
//! The rows run the `BODY_LESS` spelling, which each provider supplies, and keep its answers;
//! defaults fill gaps as the spec's own body, which every provider then runs.
//!
//! ## Back-out
//!
//! MEASURED with the refusal of a call that names no instance off: the bare-call halves of
//! `a_defaulted_spec_op_reads_the_declared_slot`, `two_slots_that_disagree_pin_nothing` and
//! `with_no_slot_declared_the_default_still_runs` load. The bracketed calls answer through
//! the slot their bracket's clause holds, so they pass whichever carrier source is off; the
//! carrier the bracket binds where no clause holds it is
//! `wi_9wvt7_type_value_bracket_test::a_defaulted_member_runs_at_the_instance_its_bracket_names`.

use anthill_core::eval::Value;

/// `Rich` overrides `tag` with 7, `Other` with 9. `Bare` provides but overrides NOTHING,
/// so it is only legal beside a DEFAULTED spec op — with a body-less one the loader
/// refuses it outright (*"provides `Desc` but backs no operation `Desc.tag`"*), which is
/// why it rides in `extra` rather than in the fixture body.
fn fixture_with(ns: &str, spec_op: &str, extra: &str, tail: &str) -> String {
    format!(
        r#"namespace {ns}
  import anthill.prelude.Int64

  sort Desc
    sort T = ?
{spec_op}  end

  sort Rich
    import anthill.prelude.Int64
    entity rich
    provides Desc[T = Rich]
    operation tag() -> Int64 = 7
  end

  sort Other
    import anthill.prelude.Int64
    entity other
    provides Desc[T = Other]
    operation tag() -> Int64 = 9
  end

{extra}
{tail}end
"#
    )
}

const DEFAULTED: &str = "    operation tag() -> Int64 = 1\n";
const BODY_LESS: &str = "    operation tag() -> Int64\n";

/// The override-less carrier, legal only beside [`DEFAULTED`] — see [`fixture_with`].
const BARE: &str = "  sort Bare\n    entity bare\n    provides Desc[T = Bare]\n  end\n";

/// The fixture as every row but the `Bare` one wants it.
fn fixture(ns: &str, spec_op: &str, tail: &str) -> String {
    fixture_with(ns, spec_op, "", tail)
}

fn answer(ns: &str, spec_op: &str, tail: &str) -> Option<i64> {
    let mut kb = crate::common::load_kb_with(&fixture(ns, spec_op, tail));
    match crate::common::query_unary(&mut kb, &format!("{ns}.answer")).as_slice() {
        [(Value::Int(i), true)] => Some(*i),
        other => panic!("expected one integer answer, got {other:?}"),
    }
}

/// The call under test, parameterised by what the operation declares and the bracket the
/// call writes.
fn via(requires: &str, bracket: &str) -> String {
    format!(
        "  operation viaop() -> Int64 {requires}= Desc.tag{bracket}()\n  \
         rule answer(?r: Int64) :- viaop(?r)\n"
    )
}

/// The call written with no bracket is refused, advising `advice`.
#[track_caller]
fn assert_names_no_instance(ns: &str, spec_op: &str, tail: &str, advice: &str) {
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&fixture(ns, spec_op, tail)),
        &[&format!("a call of `{ns}.Desc.tag` that names no instance of `{ns}.Desc`"), advice],
        "the call with no bracket",
    );
}

/// THE ACCEPTANCE — the instance the call names answers through the carrier's own `tag`,
/// and the same call with no bracket is refused, advising it.
///
/// FAILS WITH THE CHANGE BACKED OUT by answering `1`: `Desc`'s own `= 1` folded in place of
/// `Rich`'s written `= 7` — an implementation the program contains — at the instance the
/// call names.
#[test]
fn a_defaulted_spec_op_reads_the_declared_slot() {
    assert_eq!(
        answer("test.defb.acc", BODY_LESS, &via("requires Desc[T = Rich] ", "[T = Rich]")),
        Some(7),
    );
    assert_names_no_instance(
        "test.defb.acc",
        BODY_LESS,
        &via("requires Desc[T = Rich] ", ""),
        "`test.defb.acc.Desc.tag[T = test.defb.acc.Rich]()`",
    );
    assert_static_override_refused("test.defb.acc", &via("requires Desc[T = Rich] ", "[T = Rich]"));
}

/// The `DEFAULTED` spelling beside the providers' own `tag` is refused at load: a static
/// operation with a body is the spec's own (WI-20261105-CBRD2).
#[track_caller]
fn assert_static_override_refused(ns: &str, tail: &str) {
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&fixture(ns, DEFAULTED, tail)),
        &[&format!("`{ns}.Rich.tag` overrides `{ns}.Desc.tag`"), "a static operation with a body"],
        "a provider's own `tag` beside the spec's body",
    );
}

/// THE DISCRIMINATOR — the two spellings of the SAME spec now agree.
///
/// This is the row that states the defect rather than an instance of it: the two
/// programs differ in exactly one character sequence, `= 1` on the spec's declaration,
/// which is invisible to the caller and used to decide its answer.
///
/// FAILS WITH THE CHANGE BACKED OUT on the `DEFAULTED` half only; the `BODY_LESS` half
/// passed before and still does, which is what pins the disagreement as the defect.
///
/// SINCE WI-20261105-CBRD2 the `DEFAULTED` half is refused at load, its providers overriding a
/// static operation with a body; the caller can no longer be handed either answer by it.
#[test]
fn both_spellings_of_the_spec_now_answer_the_same() {
    assert_static_override_refused("test.defb.d", &via("requires Desc[T = Rich] ", "[T = Rich]"));
    let body_less = answer("test.defb.b", BODY_LESS, &via("requires Desc[T = Rich] ", "[T = Rich]"));
    assert_eq!(body_less, Some(7));
}

/// NO SLOT AND NO BRACKET: the call names no instance, and `Rich` and `Other` both provide
/// `Desc`, so it is refused. It ran the spec's own default (1) until 2026-10-17, which is a
/// reading of `Desc.tag()` at no instance where two would answer.
///
/// SINCE WI-20261105-CBRD2: over the `BODY_LESS` spelling the call reaches `Desc.tag` itself,
/// which runs nothing, and is refused advising the bracket; over the spec's body, which no
/// provider overrides, it runs that body, at no instance, `1`.
#[test]
fn with_no_slot_declared_the_default_still_runs() {
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&fixture("test.defb.nos", BODY_LESS, &via("", ""))),
        &[
            "a call of `test.defb.nos.Desc.tag` that nothing can run",
            "`test.defb.nos.Desc.tag[T = …](…)`",
        ],
        "the call with no bracket",
    );
    let own = fixture("test.defb.nosd", DEFAULTED, &via("", ""))
        .replace("    operation tag() -> Int64 = 7\n", "")
        .replace("    operation tag() -> Int64 = 9\n", "");
    let mut kb = crate::common::load_kb_with(&own);
    assert!(
        matches!(
            crate::common::query_unary(&mut kb, "test.defb.nosd.answer").as_slice(),
            [(Value::Int(1), true)]
        ),
        "the spec's own body, at no instance",
    );
}

/// CONTROL — DEFAULTS FILL GAPS. A carrier that PROVIDES the spec but writes no `tag`
/// of its own still gets the spec's default.
///
/// PASSES EITHER WAY BY DESIGN, and it is the other half of the rule the acceptance
/// enforces: reading the slot means "use the carrier's implementation if it has one",
/// not "never use the default". Without this row the acceptance would be satisfied by a
/// change that refused or mis-dispatched every defaulted call with a slot.
///
/// SINCE WI-20261105-CBRD2 no provider writes its own `tag` beside the spec's body, so every
/// provider takes it: `Rich` and `Other` here write none.
#[test]
fn a_providing_carrier_with_no_override_still_takes_the_default() {
    let mut kb = crate::common::load_kb_with(
        &fixture_with(
            "test.defb.bare",
            DEFAULTED,
            BARE,
            &via("requires Desc[T = Bare] ", "[T = Bare]"),
        )
        .replace("    operation tag() -> Int64 = 7\n", "")
        .replace("    operation tag() -> Int64 = 9\n", ""),
    );
    assert!(
        matches!(
            crate::common::query_unary(&mut kb, "test.defb.bare.answer").as_slice(),
            [(Value::Int(1), true)]
        ),
        "`Bare` provides `Desc` and writes no `tag`; the spec's default is exactly what \
         fills that gap",
    );
}

/// CONTROL — AN ARGUMENT THAT PINS THE CARRIER STILL WINS over the declared slot.
///
/// `describe(x: T)` called at a `Plain` inside an operation whose slot names `Rich`
/// answers `Plain`'s `3`, not `Rich`'s `7`: the value being described is the carrier.
///
/// PASSES EITHER WAY BY DESIGN — before the change the argument pinned it and the slot
/// was never consulted; after, the slot is an `.or_else` BEHIND the argument. This row
/// is what makes that ordering a decision rather than an accident, and it fails against
/// the same change written with the two sources swapped.
#[test]
fn an_argument_pinned_carrier_outranks_the_declared_slot() {
    let src = r#"namespace test.defb.arg
  import anthill.prelude.Int64

  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64 = 1
  end

  sort Plain
    import anthill.prelude.Int64
    entity plain
    provides Desc[T = Plain]
    operation describe(x: Plain) -> Int64 = 3
  end

  sort Rich
    import anthill.prelude.Int64
    entity rich
    provides Desc[T = Rich]
    operation describe(x: Rich) -> Int64 = 7
  end

  operation viaop(x: Plain) -> Int64 requires Desc[T = Rich] = Desc.describe(x)
  rule answer(?r: Int64) :- viaop(plain(), ?r)
end
"#;
    let mut kb = crate::common::load_kb_with(src);
    assert!(
        matches!(
            crate::common::query_unary(&mut kb, "test.defb.arg.answer").as_slice(),
            [(Value::Int(3), true)]
        ),
        "the ARGUMENT names the carrier here; the slot speaks only where the arguments \
         are silent",
    );
}

/// TWO SLOTS: THE BRACKET SAYS WHICH. With `requires Desc[T = Rich], Desc[T = Other]` the
/// call that names neither is refused, advising no clause in particular, and the one that
/// names `Other` answers `Other`'s 9. Taking the FIRST matching entry of the chain would
/// make the answer depend on the order two `requires` were written.
#[test]
fn two_slots_that_disagree_pin_nothing() {
    let two = "requires Desc[T = Rich], Desc[T = Other] ";
    assert_names_no_instance("test.defb.two", BODY_LESS, &via(two, ""), "`test.defb.two.Desc.tag[T = …]()`");
    assert_eq!(answer("test.defb.two", BODY_LESS, &via(two, "[T = Other]")), Some(9));
}

/// A PARAMETERIZED CARRIER IN THE SLOT dispatches to the carrier's own `tag`.
///
/// `requires Desc[T = Box[E = Int64]]` answers `Box`'s `5`, not the spec's `1`.
///
/// PASSES EITHER WAY? NO — it FAILS WITH THE CHANGE BACKED OUT, by answering `1`. It is
/// listed among the controls because what it CONTROLS is a construction choice, not the
/// defect: `carrier_the_call_binds` hands back a [`GoalCarrier::bare`], which drops
/// the carrier's type ARGUMENTS (`E = Int64`) and keeps only the base `Box`. That is the
/// documented shape for "a carrier whose arguments this route cannot see", and this row
/// is the measurement that it is harmless here rather than an assumption that it is: a
/// NULLARY spec op has no argument position for the element to reach, so the join
/// `carrier_arg_impl_subst` would make has nothing to do. Should this function ever be
/// widened to a call that DOES take the carrier's elements, that reasoning expires and
/// this row is where a reader will look for it.
#[test]
fn a_parameterized_carrier_in_the_slot_dispatches_to_its_own_member() {
    let src = r#"namespace test.defb.param
  import anthill.prelude.Int64

  sort Desc
    sort T = ?
    operation tag() -> Int64
  end

  sort Box
    import anthill.prelude.Int64
    sort E = ?
    entity boxed(v: E)
    provides Desc[T = Self]
    operation tag() -> Int64 = 5
  end

  operation viaop() -> Int64 requires Desc[T = Box[E = Int64]] = Desc.tag[T = Box[E = Int64]]()
  rule answer(?r: Int64) :- viaop(?r)
end
"#;
    let mut kb = crate::common::load_kb_with(src);
    assert!(
        matches!(
            crate::common::query_unary(&mut kb, "test.defb.param.answer").as_slice(),
            [(Value::Int(5), true)]
        ),
        "the slot names `Box` at an instantiation; the base is what dispatches",
    );
}

/// A CALL AT A TYPE PARAMETER OWES ITS INSTANCE, the default notwithstanding (proposal 073
/// §6.2): `operation viaop[U](x: U) -> Int64 requires Desc[T = Rich] = Desc.describe(x)` is a
/// call at `T = U`, and the `Desc[T = Rich]` in scope is no instance at `U`, so it is refused
/// at load as its body-less twin is, naming the `requires` it needs. A slot naming `Rich`
/// still decides nothing for it. It loaded and answered `Plain`'s `3` from the `plain()` value.
///
/// THE FIRST CUT OF WI-NR6FJ ANSWERED 7 HERE — `Rich`'s `describe` run on a `plain()` value —
/// because it consulted the slot whenever `statically_pinned_carrier` returned `None`; the
/// carrier sources past the arguments ask the DECLARATION (`call_names_no_carrier`). Written
/// with `requires Desc[T = U]`, the call is through that requirement: `3`.
#[test]
fn an_abstract_argument_owes_its_instance() {
    let src = r#"namespace test.defb.abs
  import anthill.prelude.Int64

  sort Desc
    sort T = ?
    operation describe(x: T) -> Int64 = 1
  end

  sort Plain
    import anthill.prelude.Int64
    entity plain
    provides Desc[T = Plain]
    operation describe(x: Plain) -> Int64 = 3
  end

  sort Rich
    import anthill.prelude.Int64
    entity rich
    provides Desc[T = Rich]
    operation describe(x: Rich) -> Int64 = 7
  end

  operation viaop[U](x: U) -> Int64 REQUIRES = Desc.describe(x)
  rule answer(?r: Int64) :- viaop(plain(), ?r)
end
"#;
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&src.replace("REQUIRES", "requires Desc[T = Rich]")),
        &["missing `requires Desc[T = …]` on `test.defb.abs.viaop`"],
        "a call at `U` the `Desc[T = Rich]` in scope does not answer",
    );
    let mut kb = crate::common::load_kb_with(&src.replace("REQUIRES", "requires Desc[T = U]"));
    assert!(
        matches!(
            crate::common::query_unary(&mut kb, "test.defb.abs.answer").as_slice(),
            [(Value::Int(3), true)]
        ),
        "through the requirement at `U`, the caller's `Plain` instance answers",
    );
}

/// THE RESIDUE, NOW CLOSED — WI-20260919-H20YY. A slot over a TYPE PARAMETER reaches the
/// provider too, and the two spellings finally agree at every shape.
///
/// `operation viaop[U](x: U) -> Int64 requires Desc[T = U] = Desc.tag()` called at a
/// `Rich`. This row asserted `(1, 7)` — the DEFAULTED spelling folding to the spec's own
/// default while the BODY-LESS one dispatched — and was written so that closing the
/// residue would FAIL IT. This is that failure, taken as the flip it was built to be.
///
/// WHY NR6FJ COULD NOT CLOSE IT, and what changed. Its instrument was a CARRIER:
/// `carrier_from_declared_slot` admits only a sort-like binding, and over `Desc[T = U]`
/// there is no carrier to name — which provider `U` stands for is settled per call. This
/// row's own doc drew the right conclusion at the time: *"with no concrete carrier the
/// dispatch belongs at the call, where the frame holds the dictionary"*. H20YY is that,
/// and the ROUTE is what makes it safe — the call is classified
/// `CallClass::DeferToRequirement`, exactly as a body-less op's is, so eval walks the
/// slot's dictionary and `resolve_op_target` yields the provider's override when it has
/// one and the SPEC OP ITSELF when it does not.
///
/// THAT LAST CLAUSE IS WHY THE REJECTED FIX'S THREE CASUALTIES SURVIVE. The instrument
/// rejected here was a static reroute of every defaulted call whose chain merely NAMES
/// the spec into the WI-210 dispatch block, which broke three shipped rows where the
/// default is the right answer: `wi886_cpp_mapping_language_test::
/// eval_runs_the_spec_default_when_the_only_implementation_is_cpp`,
/// `wi876_operation_mapping_test::the_whole_comparison_surface_works_from_one_operation`
/// and `wi869_per_provision_conditions_test::
/// the_inherited_comparison_surface_works_from_compare_alone`. A deferral does not
/// reroute anything: a provider with no override still runs the default, through the
/// same dictionary. All three are green, and
/// [`a_providing_carrier_with_no_override_still_takes_the_default`] is this file's own
/// row for that rule.
///
/// BACK-OUT: make `defer_defaulted_call_to_slot` return `false` at entry and this
/// returns to `(1, 7)`, the state it pinned before.
#[test]
fn a_type_variable_slot_now_reaches_the_provider_too() {
    let tv = "  operation viaop[U](x: U) -> Int64 requires Desc[T = U] = Desc.tag[T = U]()\n  \
              rule answer(?r: Int64) :- viaop(rich(), ?r)\n";
    // The `DEFAULTED` spelling is refused at load since WI-20261105-CBRD2.
    assert_static_override_refused("test.defb.tvd", tv);
    assert_eq!(answer("test.defb.tvb", BODY_LESS, tv), Some(7));
}
