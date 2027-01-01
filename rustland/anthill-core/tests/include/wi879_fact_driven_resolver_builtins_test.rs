//! WI-879 — the resolver's builtin registry is FACT-DRIVEN, and `builtin_cmp` no longer
//! fails silently on operands it cannot compare.
//!
//! THE TWO HALVES, and they are two because WI-876 could only move one of them.
//!
//! (1) THE REGISTRY. `KnowledgeBase::register_builtin_tags` runs BEFORE `load_all`, so it
//! cannot read facts — and WI-876 and WI-880 therefore hand-wrote a `(qualified name ->
//! BuiltinTag)` array for the scalar carriers (sixteen comparisons, nine arithmetic
//! entries), hand-synced with four `.anthill` files in another crate, plus two lines beside
//! it for `Int64.div` / `Int64.mod`. Those twenty-seven rows are now DERIVED post-load
//! (`load::derive_carrier_builtin_tags`) by MIRRORING each spec op's tag onto the carrier
//! members a binding block gave a host implementation — and the derivation yields THIRTY,
//! which is the measurement: `BigInt.div`, `Float.div` and `BigInt.mod` were never in the
//! array, so those goals stopped computing in a rule body while `Int64.div` answered.
//!
//! (2) THE COMPARISON. `builtin_cmp` read NUMERIC operands only (`value_num`: Int / BigInt
//! / Float) and returned `BuiltinResult::Failure` on anything else. So an SLD
//! `PartialOrd.gt("b", "a")` yielded NO SOLUTIONS — indistinguishable from `"b" <= "a"` —
//! while the same comparison in an operation body answered `true`. One program, two
//! engines, opposite answers. It now reads every ORDERED LITERAL through the view
//! (`value_ord`, the set eval's `value_compare` already answered), and a pair it still has
//! no order for is UNDECIDED and traced, never a silent false.
//!
//! Reference: `docs/design/058-implementation.md` §10; kb/mod.rs `register_builtin_tags`;
//! kb/load.rs `derive_carrier_builtin_tags`; kb/resolve.rs `builtin_cmp` / `value_ord`.

use anthill_core::kb::KnowledgeBase;

/// A rule body holding `goals`, answering `?r` from `unify` so a SUCCESS is one definite
/// row and a FAILURE is none. `unify` is written, so it takes an import (WI-909).
fn probe(goals: &str) -> String {
    format!(
        "namespace wi879.probe\n  \
           import anthill.prelude.{{Int64, BigInt, Float, String, Bool, PartialOrd, \
             Divisible, EuclideanDomain}}\n  \
           import anthill.kernel.{{unify}}\n\n  \
         rule answer(?r) :- {goals}\nend\n"
    )
}

/// The rows of `wi879.probe.answer`, rendered so a failure message says which of the three
/// outcomes happened: a definite value, an UNDECIDED residual (WI-879's new arm — the row
/// exists and `definite` is false), or nothing at all.
fn answer(goals: &str) -> String {
    let mut kb = crate::common::load_kb_with(&probe(goals));
    rows_of(&mut kb, "wi879.probe.answer")
}

/// Rendered CARRIER-NEUTRALLY, through `TermView::as_literal`. A builtin's computed result
/// arrives as a hash-consed `Value::Term(Const)` while a written literal arrives native, so
/// a `match` on the `Value` variant reports `Term` for exactly the rows this file measures
/// — which is how the first draft of `the_derived_arithmetic_…` test read a working
/// `Float.div` as a failure.
fn rows_of(kb: &mut KnowledgeBase, qn: &str) -> String {
    use anthill_core::kb::term::Literal;
    use anthill_core::kb::term_view::TermView;
    let rows = crate::common::query_unary(kb, qn);
    if rows.is_empty() {
        return "[]".to_string();
    }
    rows.iter()
        .map(|(v, definite)| {
            if !definite {
                return "UNDECIDED".to_string();
            }
            match v.as_literal(kb) {
                Some(Literal::Int(n)) => n.to_string(),
                Some(Literal::BigInt(n)) => n.to_string(),
                Some(Literal::Float(f)) => format!("{}", f.into_inner()),
                Some(Literal::String(s)) => format!("{s:?}"),
                Some(Literal::Bool(b)) => b.to_string(),
                None => format!("non-literal {}", v.type_name()),
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

// ── (2) the comparison ─────────────────────────────────────────────────────────

/// **THE TICKET'S HEADLINE ACCEPTANCE.** An SLD comparison of two STRINGS answers, and
/// answers CORRECTLY — both directions, which is what tells "compares strings" from
/// "always succeeds".
///
/// CONTROL, RUN: restore `builtin_cmp`'s numeric-only read (`value_ord` refusing
/// `String`/`Bool`, `NoOrder` returning `Failure`) and SIX of this file's eight tests fail,
/// plus `wi1036…::a_supplied_override_of_a_builtin_mapped_spec_op_is_unreachable_from_a_
/// rule_body_goal`. The two that pass are the derivation's own —
/// `the_mirror_declines_three_members_it_must_not_tag` and
/// `the_derived_arithmetic_closes_a_gap_the_array_had` — which is the split that says the
/// two halves of this ticket are independent. Within this test the `gt("b","a")` row goes to
/// `[]` while `gt("a","b")` stays `[]` — the PAIR is what pins the direction. The `Int64`
/// row passes either way BY DESIGN: it is the both-ways half saying the numeric comparison
/// this widening rides on was not disturbed.
#[test]
fn an_sld_string_comparison_answers_and_answers_correctly() {
    assert_eq!(
        answer("PartialOrd.gt(\"b\", \"a\"), unify(?r, 1)"),
        "1",
        "`\"b\" > \"a\"` is TRUE, and before WI-879 the resolver answered nothing — \
         `builtin_cmp` read numeric operands only and returned Failure on a string pair",
    );
    assert_eq!(
        answer("PartialOrd.gt(\"a\", \"b\"), unify(?r, 1)"),
        "[]",
        "`\"a\" > \"b\"` is FALSE; without this row the test above would pass on a \
         comparison that merely stopped refusing",
    );
    assert_eq!(
        answer("PartialOrd.lt(\"a\", \"b\"), unify(?r, 1)"),
        "1",
        "`lt` is the spelling the ticket's acceptance names",
    );
    assert_eq!(
        answer("PartialOrd.lte(\"a\", \"a\"), unify(?r, 1)"),
        "1",
        "the non-strict pair reads the EQUAL ordering, which a `Failure`-on-non-numeric \
         comparison could never reach",
    );
    assert_eq!(
        answer("PartialOrd.gt(3, 1), unify(?r, 1)"),
        "1",
        "CONTROL, both ways by design: the numeric comparison is undisturbed",
    );
}

/// `Bool` provides no order, so a comparison of two `Bool`s is refused at load
/// (WI-20260909-SM910). It answered `true > false` while `PartialOrd.gt` was a resolver
/// builtin, the order `value_compare` gives two literals; the comparison is now the
/// carrier's member, and `Bool` has none. Loads with `PartialOrd.gt` a builtin again.
#[test]
fn a_bool_comparison_is_refused_for_want_of_an_order() {
    let errs = crate::common::load_errors_of(
        "namespace wi879.sld\n  import anthill.prelude.{Int64, Bool, PartialOrd}\n  \
         import anthill.kernel.{unify}\n\n  \
         rule answer(?r) :- PartialOrd.gt(true, false), unify(?r, 1)\nend\n",
    );
    crate::common::assert_refused_naming(
        &errs,
        // WI-20261217-R4G9V: the requirement the refusal names is `PartialOrd[T = Bool]`, the
        // spec of the call (it was the `WeakOrd` `PartialOrd.gt`'s body required), so the
        // operation is named as the place of the requirement, `….PartialOrd.gt.requires`.
        &["anthill.prelude.PartialOrd.gt", "`anthill.prelude.Bool` provides no `anthill.prelude.PartialOrd`"],
        "`true > false`",
    );
}

// ── (1) the registry ───────────────────────────────────────────────────────────

/// **THE DERIVATION, DRIVEN**, and the spelling matters — the 2-ARY form would measure
/// NOTHING. MEASURED with the derivation disabled: `String.gt("b", "a")` as a two-place
/// goal still answers, because a tag-LESS body-less Bool operation is read as its
/// relational view (§5, `bare_bodied_bool_relation`) and decided through the eval bridge.
/// It is the RESULT-COLUMN form that needs the tag: at three positional args the
/// relational reading is declined at the operation's declared arity, so with no tag the
/// goal has no clauses and answers nothing.
///
/// CONTROL, RUN: neutralize the `derive_carrier_builtin_tags(kb)` call in
/// `load_phase_inner` and every `{carrier}.gt(…, ?r)` row here goes to `[]`. FOUR tests
/// fail on that back-out: this one, `the_derived_arithmetic_closes_a_gap_the_array_had`,
/// `a_new_carriers_binding_block_is_enough`, and — the one that is not this file's —
/// `wi1036…::the_stdlib_family_runs_its_primitive_behind_the_pin`, which asserts
/// `is_builtin` for eight of the carrier members the deleted array used to register. The
/// `PartialOrd.gt` rows pass either way BY DESIGN: that is the spec op, whose primitive is
/// registered in `register_builtin_tags` to run behind dispatch, and they are here to say
/// that deleting the carrier array did not take the generic caller's comparison with it.
#[test]
fn a_carrier_member_gets_its_tag_from_the_binding_block() {
    for (carrier, a, b) in [
        ("String", "\"b\"", "\"a\""),
        ("Int64", "3", "1"),
        ("Float", "3.0", "1.0"),
        ("BigInt", "?big3", "?big1"),
    ] {
        // `BigInt` literals come from a conversion, not from source.
        let pre = if carrier == "BigInt" {
            "BigInt.to_bigint(3, ?big3), BigInt.to_bigint(1, ?big1), "
        } else {
            ""
        };
        assert_eq!(
            answer(&format!("{pre}?r <=> {carrier}.gt({a}, {b})")),
            "true",
            "`{carrier}.gt` is host-mapped and overrides `PartialOrd.gt`, so the mirror \
             gives it `BuiltinTag::Gt`",
        );
        assert_eq!(
            answer(&format!("{pre}?r <=> {carrier}.gt({b}, {a})")),
            "false",
            "and it COMPUTES the comparison rather than merely answering",
        );
    }
    assert_eq!(
        answer("?r <=> PartialOrd.gt(3, 1)"),
        "true",
        "CONTROL, both ways by design: the SPEC-op registrations stay — a bare `gt` \
         written outside a scalar carrier resolves there",
    );
    assert_eq!(
        answer("?r <=> PartialOrd.gt(1, 3)"),
        "false",
        "CONTROL for the control: the spec op computes too",
    );
}

/// **THE GAP THE HAND-WRITTEN ARRAY HAD.** `BigInt.div`, `Float.div` and `BigInt.mod` were
/// never in it, though `builtin_arith`'s `Div` fills the Int, BigInt AND Float slots and
/// its `Mod` fills Int and BigInt. So these goals stopped computing in a rule body while
/// `Int64.div` — the one line somebody remembered to write — answered. Nothing said so.
///
/// CONTROL, RUN: neutralize the derivation and the three rows this ticket adds go to `[]`;
/// the `Int64` rows go to `[]` too, since their hand-written lines are deleted with the
/// array.
#[test]
fn the_derived_arithmetic_closes_a_gap_the_array_had() {
    assert_eq!(
        answer("?r <=> Float.div(7.0, 2.0)"),
        "3.5",
        "NEW: `Float.div` had no tag, so this goal answered nothing",
    );
    assert_eq!(
        answer("BigInt.to_bigint(7, ?a), BigInt.to_bigint(2, ?b), ?r <=> BigInt.div(?a, ?b)"),
        "3",
        "NEW: `BigInt.div` had no tag either",
    );
    assert_eq!(
        answer("BigInt.to_bigint(7, ?a), BigInt.to_bigint(2, ?b), ?r <=> BigInt.mod(?a, ?b)"),
        "1",
        "NEW: `BigInt.mod` — `builtin_arith`'s `Mod` has always filled the BigInt slot",
    );
    assert_eq!(
        answer("?r <=> Int64.div(7, 2)"),
        "3",
        "the one the array DID hold, now derived from the same `operation_map` entry",
    );
    assert_eq!(answer("?r <=> Int64.mod(7, 2)"), "1", "likewise");
}

/// **THE THREE THINGS THE MIRROR MUST *NOT* TAG**, each a distinct condition of the
/// derivation, and each one a wrong answer if the condition were dropped.
///
/// TWO CONTROLS, BOTH RUN, and this is the only test in the file either one moves — which
/// is why the conditions are asserted here rather than left to the driven tests:
///   * ADD a short-name lookup beside the `directly_provided_specs` walk (`anthill.kernel.
///     <short>`, the namespace holding the free-operation tags) and the CONDITION 3
///     assertion fails: `Bool.not` becomes `BuiltinTag::Not`, negation-as-failure.
///   * REPLACE the `host_op_mappings` population with `sorts_and_own_ops` — condition 1
///     backed out — and the CONDITION 1 assertion fails: `Point.gt`, an ordinary anthill
///     body, gets `BuiltinTag::Gt` and `builtin_cmp` shadows it.
/// Every other test in this file passes under both back-outs.
#[test]
fn the_mirror_declines_three_members_it_must_not_tag() {
    let kb = crate::common::load_kb_with(&own_gt_program());
    let builtin = |qn: &str| {
        let s = kb
            .try_resolve_symbol(qn)
            .unwrap_or_else(|| panic!("no symbol `{qn}`"));
        kb.is_builtin(s)
    };
    assert!(
        !builtin("anthill.prelude.Bool.not"),
        "CONDITION 3 — the spec op must be reached through a spec the CARRIER PROVIDES, \
         never by a short-name match: `anthill.kernel.not` is `BuiltinTag::Not` \
         (negation-as-failure) and `Bool`'s binding maps a member spelled `not`. `Bool` \
         provides `PartialEq`/`Eq` and neither declares `not`, so nothing leads there",
    );
    assert!(
        !builtin("wi879.own.Point.gt"),
        "CONDITION 1 — the `operation_map` entry is the enablement. `Point.gt` is an \
         ordinary anthill body; tagging it would make `builtin_cmp` SHADOW the body it \
         was written to run",
    );
    assert!(
        !builtin("anthill.prelude.Int64.compare"),
        "AN UNTAGGED SPEC OP DERIVES NOTHING: `Int64.compare` is host-mapped like its \
         four ordering neighbours, but `Ordered.compare` carries no tag (the resolver has \
         no `compare` primitive), so the mirror correctly gives it none",
    );
    assert!(
        builtin("anthill.prelude.Int64.divExact"),
        "AND THE ONE HAND-WRITTEN CARRIER ENTRY THAT STAYS, for the reason that makes the \
         mirror a mirror: `divExact` is an Int64-only ALIAS declared by no spec, so there \
         is nothing to mirror — its line in `register_builtin_tags` is load-bearing",
    );
}

/// **THE ACCEPTANCE SENTENCE, ON A NAME THE RUST LIST NEVER HELD**: "adding
/// `operation_map { lt: … }` to a new carrier's binding is enough". `Tick` declares a
/// body-less `lt`, provides `PartialOrd`, and names a host function for `lt` in its binding
/// block — and NOTHING else. That is the whole of what a carrier now does to reach the
/// resolver's comparison primitive; before WI-879 it also took an edit to a `&'static str`
/// array in `kb/mod.rs`.
///
/// THE ANSWER IS THE WITHHELD ONE, and that is the fixture exercising both halves at once:
/// `Tick`'s values are ENTITIES, which `builtin_cmp` has no order for, so the routed goal
/// residualizes rather than claiming `false`. The trace observed at this fixture names the
/// DERIVED functor — `` `wi879.newc.Tick.lt` has no order for this operand pair (tick and
/// tick) `` — which is what says the tag reached a brand-new name rather than some
/// neighbouring reading answering by accident.
///
/// CONTROL, RUN: the `unmapped` arm is the same program with the `operation_map` clause
/// replaced by a `carrier` one — no mapping, no mirror, and the goal answers `lt`'s anthill
/// body, `false` (it answered `[]` while a body-less `lt` with no mapping still loaded;
/// WI-20260909-M8QWJ refuses that at load). It is
/// the control the stdlib carriers cannot be: their members are mapped in files this test
/// does not write. This test also fails on the OTHER half's back-out (restore the
/// numeric-only comparison and the mapped arm goes to `[]` too), which is what "exercises
/// both halves" means here — it is not a control for either half ALONE, and the two tests
/// that are appear in the derivation control above.
#[test]
fn a_new_carriers_binding_block_is_enough() {
    // WI-20260922-BRT4Y: the CLAIM travels with the mapping. `lt` is `@[host_implemented]`
    // in the mapped arm; the control arm drops the mapping, and a claim no binding
    // supplies is a load error, so it drops the claim with it — and, since
    // WI-20260909-M8QWJ, a member with neither is a load error too, so the control gives
    // `lt` an anthill body in the claim's place. The program is otherwise the same, which
    // is what keeps the arm a control.
    let program = |entry: &str, claim: &str| {
        format!(
            r#"namespace wi879.newc
  import anthill.prelude.{{Int64, Bool, PartialOrd, PartialEq, Eq, WeakOrd, Ord}}
  import anthill.kernel.{{unify}}

  sort Tick
    import anthill.prelude.{{Int64, Bool, PartialOrd, PartialEq, Eq, WeakOrd, Ord}}
    entity tick(v: Int64)
    operation eq(a: Tick, b: Tick) -> Bool = true
    -- BODY-LESS: its implementation is the host's, named below and nowhere else.
    operation lt(a: Tick, b: Tick) -> Bool{claim}
    -- `gt`, `gte` and `lte` take `PartialOrd`'s bodies, which require `WeakOrd`
    -- (WI-20260909-SM910); `compare` is what they read.
    operation compare(a: Tick, b: Tick) -> Int64 = 0
    provides PartialEq[T = Tick]
    provides Eq[T = Tick]
    provides PartialOrd[T = Tick, partialCompare = WeakOrd.partialCompareByCompare]
    provides WeakOrd[T = Tick]
  end

  provides Tick language rust
    artifact "nowhere.rs"
    {entry}
  end

  rule answer(?r: Bool) :- Tick.lt(tick(1), tick(2), ?r)
end
"#
        )
    };
    let rows = |entry: &str, claim: &str| {
        let mut kb = crate::common::load_kb_with(&program(entry, claim));
        rows_of(&mut kb, "wi879.newc.answer")
    };
    assert_eq!(
        rows("operation_map { lt: \"ordered_lt\" }", " @[host_implemented]"),
        "UNDECIDED, UNDECIDED",
        "the mapping alone routes `Tick.lt` to the resolver's comparison primitive, which \
         then withholds an answer for two entities — one conditional row for each value of `?r: Bool`",
    );
    assert_eq!(
        rows("carrier { Tick: \"i64\" }", " = false"),
        "false",
        "CONTROL: the same program with no `operation_map` derives no tag, so the \
         three-place goal runs `lt`'s anthill body rather than the comparison primitive",
    );
}

/// **THE TWO-ENGINE DIVERGENCE THIS TICKET EXISTS FOR, both sides in one file.** The same
/// string comparison, written twice: once in an OPERATION BODY (eval) and once as a
/// rule-body GOAL (SLD). Before WI-879 the first answered `true` and the second answered
/// nothing.
///
/// CONTROL, RUN, and it came out exactly this way: restore `builtin_cmp`'s numeric-only
/// read and the GOAL row alone fails, `[]` against `true`. The operation-body row passes
/// either way BY DESIGN — eval's `value_compare` has always ordered strings, and it is the
/// row that says which of the two engines was wrong.
#[test]
fn the_two_engines_now_agree_on_a_string_comparison() {
    let mut kb = crate::common::load_kb_with(
        "namespace wi879.eng\n  \
           import anthill.prelude.{String, Bool, PartialOrd}\n  \
           import anthill.kernel.{unify}\n\n  \
         operation sgt() -> Bool = PartialOrd.gt(\"b\", \"a\")\n\n  \
         rule from_body(?r) :- unify(?r, sgt())\n  \
         rule from_goal(?r: Bool) :- PartialOrd.gt(\"b\", \"a\", ?r)\nend\n",
    );
    assert_eq!(
        rows_of(&mut kb, "wi879.eng.from_body"),
        "true",
        "EVAL has always answered this — `value_compare` orders strings",
    );
    assert_eq!(
        rows_of(&mut kb, "wi879.eng.from_goal"),
        "true",
        "and SLD now answers the same. It used to answer NOTHING, indistinguishably from \
         `\"b\" <= \"a\"`: one program, two engines, opposite answers",
    );
}

// ── the three defects /code-review found in this ticket's own first draft ──────

/// **A NaN OPERAND IN THE THREE-PLACE FORM.** IEEE says every partial comparison over NaN
/// is false, and eval's `float_gt` says `false` — but this ticket's first draft returned
/// `BuiltinResult::Failure` from the `Unordered` arm, which jumped PAST the result column it
/// had just added. So `Float.gt(nan, 1.0, ?r)` answered NOTHING while `Float.gt(1.0, 2.0,
/// ?r)` answered `false`: two spellings of false, observably different, in the very form the
/// fix introduced — and the WI-645 acceptance (resolver == interpreter == codegen on Float)
/// broken by the fix. Raised by /code-review.
///
/// THE NaN COMES FROM `Float.div(0.0, 0.0, ?n)`, and that is the reachable route rather
/// than a convenience: the float `Div` slot is `|a, b| Some(a / b)` with NO zero guard (its
/// int and bigint siblings have one), so IEEE division produces the value. The `Float.nan`
/// CONST does not work here — measured, a rule-body `nan` stays an unforced `Value::Node`
/// and lands in the no-order arm instead, which is a separate pre-existing thing about
/// consts in SLD and not this ticket's.
///
/// CONTROL, RUN: restore `OrdVerdict::Unordered => return BuiltinResult::Failure` and all
/// three 3-place rows go to `[]`. The 2-place row passes either way BY DESIGN — it is the
/// row that says IEEE's `false` still FAILS a test, which is what a stdlib guard needs.
#[test]
fn a_nan_operand_answers_false_in_the_result_column() {
    let src = "namespace wi879.nan\n  \
                 import anthill.prelude.{Float, Bool, PartialOrd, Divisible}\n  \
                 import anthill.kernel.{unify}\n\n  \
               rule gt3(?r) :- Float.div(0.0, 0.0, ?n), Float.gt(?n, 1.0, ?r)\n  \
               rule lte3(?r) :- Float.div(0.0, 0.0, ?n), Float.lte(?n, 1.0, ?r)\n  \
               rule gt2(?r) :- Float.div(0.0, 0.0, ?n), Float.gt(?n, 1.0), unify(?r, 7)\n  \
               rule plain3(?r) :- Float.gt(1.0, 2.0, ?r)\nend\n";
    let mut kb = crate::common::load_kb_with(src);
    assert_eq!(
        rows_of(&mut kb, "wi879.nan.gt3"),
        "false",
        "IEEE: `nan > 1.0` is FALSE, and the result column must carry it — eval's \
         `float_gt` answers `false` for exactly this pair",
    );
    assert_eq!(
        rows_of(&mut kb, "wi879.nan.lte3"),
        "false",
        "the NON-STRICT comparison is false over NaN too; `Unordered` is not `Equal`",
    );
    assert_eq!(
        rows_of(&mut kb, "wi879.nan.gt2"),
        "[]",
        "CONTROL, both ways by design: at TWO args an IEEE-false comparison still FAILS \
         the test — a stdlib guard's whole content",
    );
    assert_eq!(
        rows_of(&mut kb, "wi879.nan.plain3"),
        "false",
        "and the ordinary false is the same `false`, which is the point: before the fix \
         these two rows were `[]` and `false`",
    );
}

/// **A CROSS-SORT LITERAL PAIR REACHED THE RESOLVER, from a program that LOADS.** This
/// ticket's first draft asserted it could not — "`PartialOrd.lt(a: T, b: T)` cannot type
/// it" — and /code-review measured that false: a rule variable bound by a predicate that
/// declared no argument types had no stamped type, so the typer had nothing to refuse.
/// The fact `tag` writes no type, so the value has none, and an operation takes no such value
/// (proposal 060 §3): that clause is refused at load (the last arm); since a query is typed where it
/// is read (proposal 073 §6.2), so is the query (the first arm); and since 077 S3.5c so is the
/// goal built at run time, typed where it is asked (the second arm). No goal reaches the
/// resolver's comparison with the pair now.
///
/// What the run-time goal reached before was an UNDECIDED answer, and the point of the
/// finding was the DIAGNOSIS: the message used to send the reader after ordering dispatch,
/// which would not have helped an ill-typed comparison. `OrdVerdict` separates the two causes,
/// and the trace observed at this fixture read `` `anthill.prelude.PartialOrd.gt` compares
/// String against Int64 — two DIFFERENT literal sorts ``. That arm is reached by no goal of
/// this row now.
///
/// CONTROL, RUN: the fourth arm is the same comparison written DIRECTLY, which the typer
/// refuses wherever it can see the operand types.
#[test]
fn a_cross_sort_literal_pair_is_refused_at_every_door() {
    let tagged = "namespace wi879.mix\n  \
                    import anthill.prelude.{Int64, String, Bool, PartialOrd}\n  \
                    import anthill.kernel.{unify}\n\n  \
                  fact tag(\"a\")\n";
    let mut kb = crate::common::load_kb_with(&format!("{tagged}end\n"));
    let pattern = "anthill.kernel.and(wi879.mix.tag(?x), anthill.prelude.PartialOrd.gt(?x, 1))";
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(&mut kb, pattern),
        &["type mismatch in gt.b (op-arg): expected String, got Int64"],
        "the query, typed where it is read",
    );
    let goal = crate::common::run_time_goal(&mut kb, pattern);
    let refused = kb
        .resolve(&[goal], &anthill_core::kb::resolve::ResolveConfig::default())
        .expect_err("the goal built at run time is typed where it is asked, and refused");
    crate::common::assert_refused_naming(
        refused.refusals(),
        &["type mismatch in gt.b (op-arg): expected String, got Int64"],
        "the goal built at run time, as the query",
    );

    let written_directly = "namespace wi879.mix2\n  \
                              import anthill.prelude.{Int64, String, Bool, PartialOrd}\n\n  \
                            rule answer(?r: Bool) :- PartialOrd.gt(\"a\", 1, ?r)\nend\n";
    let errs = crate::common::try_load_kb_with(written_directly)
        .err()
        .unwrap_or_else(|| panic!("the DIRECTLY written mismatch must be a load error"));
    assert!(
        errs.iter().any(|e| e.contains("type mismatch")),
        "CONTROL: the typer refuses the pair wherever it can SEE the operand types — which \
         is what made the first draft's claim look true. Got: {errs:?}",
    );

    let errs = crate::common::load_errors_of(&format!(
        "{tagged}  rule answer(?r) :- tag(?x), PartialOrd.gt(?x, 1), unify(?r, 5)\nend\n"
    ));
    assert!(
        errs.len() == 1
            && errs[0].contains("type mismatch in gt.a (op-arg): expected a value whose type is proven, a `Int64`, got the value of `?x`, which comes from `tag`"),
        "the clause that reads `tag` is refused at load: {errs:#?}"
    );
}

/// **AN EAGER GUARD MUST NOT DECIDE FROM A COMPARISON THAT NEVER RAN.** The `NoOrder` arm's
/// whole justification for delaying instead of failing is that a NAF/guard consumer reading
/// an empty result as refutation would decide from nothing — and this ticket's first draft
/// returned a plain `delay()`, which protects only `step_naf`. The three EAGER consumers
/// (`eval_negation_guard`, `eval_forall_guard`, the counting-quantifier config) resolve with
/// `Residuals::DropAndRecord`, so the residual never reaches them and
/// `GuardStatus::from_emptiness` reads the empty result as a verdict unless `truncated` is
/// set (or, since WI-20261202-KDHQQ, a branch was dropped). Raised by /code-review; the arm
/// now sets it.
///
/// CONTROL, RUN: change the arm back to `BuiltinResult::delay()` and this program LOADS
/// CLEAN with one registered guard — the constraint reporting HOLDS off a comparison that
/// produced no answer. That measurement is the finding.
#[test]
fn an_eager_constraint_guard_cannot_decide_from_a_comparison_with_no_order() {
    let src = r#"namespace wi879.guard
  import anthill.prelude.{Int64, Bool, PartialOrd, PartialEq, Eq, WeakOrd}

  sort Pt
    import anthill.prelude.{Int64, Bool, PartialOrd, PartialEq, Eq, WeakOrd}
    entity p(v: Int64)
    provides PartialEq[T = Pt]
    provides Eq[T = Pt]
    provides PartialOrd[T = Pt, partialCompare = WeakOrd.partialCompareByCompare]
    provides WeakOrd[T = Pt]
    operation eq(a: Pt, b: Pt) -> Bool = true
    operation compare(a: Pt, b: Pt) -> Int64 = 0
    -- The comparison primitive at two entities, which has no order for them.
    operation gt(a: Pt, b: Pt) -> Bool @[host_implemented]
  end

  provides Pt language rust
    artifact "nowhere.rs"
    operation_map { gt: "ordered_gt" }
  end

  fact has(p(1))
  fact has(p(2))

  constraint no_bigger: no ?x: has(?x: Pt) -: PartialOrd.gt(?x, ?x)
end
"#;
    let errs = crate::common::try_load_kb_with(src)
        .err()
        .expect("the constraint must not be DECIDED from a comparison that answered nothing");
    assert!(
        errs.iter()
            .any(|e| e.contains("no_bigger") && e.contains("undecidable")),
        "the guard must report the constraint UNDECIDABLE. (Its message says \"within the \
         resolver depth budget\", which is imprecise for this cause — nothing was cut short \
         — and is why the arm also traces the real one.) Got: {errs:?}",
    );
}

/// WI-1036's `Point`: a carrier that provides `PartialOrd` and supplies its own `gt` as an
/// anthill body. Kept here (rather than reached across files) because the two conditions
/// above need it in the same KB as the stdlib carriers.
fn own_gt_program() -> String {
    r#"namespace wi879.own
  import anthill.prelude.{Int64, Bool, Ord, WeakOrd, PartialOrd, PartialEq, Eq}
  import anthill.kernel.{unify}

  sort Point
    import anthill.prelude.{Int64, Bool, Ord, WeakOrd, PartialOrd, PartialEq, Eq}
    entity pt(x: Int64, y: Int64)

    provides PartialEq[Point]
    provides Eq[Point]
    provides PartialOrd[T = Point, partialCompare = WeakOrd.partialCompareByCompare]
    provides Ord[Point]

    operation eq(a: Point, b: Point) -> Bool =
      match a
        case pt(ax, ay) ->
          match b
            case pt(bx, by) ->
              if PartialEq.eq(ax, bx) then PartialEq.eq(ay, by) else false

    operation compare(a: Point, b: Point) -> Int64 =
      match a
        case pt(ax, ay) ->
          match b
            case pt(bx, by) ->
              let c = WeakOrd.compare(ax, bx)
              if PartialEq.eq(c, 0) then WeakOrd.compare(ay, by) else c

    operation gt(a: Point, b: Point) -> Bool = false
  end

  rule answer(?r: Bool) :- PartialOrd.gt(pt(2, 1), pt(1, 9), ?r)
end
"#
    .to_string()
}

/// **A CARRIER'S OWN `gt`, FROM A RULE-BODY GOAL** (WI-20260909-SM910). `PartialOrd.gt` over
/// two `Point`s answers `false`, the carrier's member, where WI-879 left it UNDECIDED —
/// `builtin_cmp` has no order for two entities, and its arm residualizes rather than
/// answering `[]`, a refutation of a comparison that never ran (that arm is driven by
/// `a_new_carriers_binding_block_is_enough`). The goal now reads the typer's pin to
/// `Point.gt`. UNDECIDED with `PartialOrd.gt` a builtin again.
#[test]
fn a_carriers_own_gt_answers_a_rule_body_goal() {
    let mut kb = crate::common::load_kb_with(&own_gt_program());
    assert_eq!(
        rows_of(&mut kb, "wi879.own.answer"),
        "false",
        "the goal answers `Point.gt`'s `false`",
    );
}
