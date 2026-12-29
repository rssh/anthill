//! WI-20260925-SHED7 (proposal 060 §2.3, proposal 067) — `SortDomain provides Fillable` (until
//! `Fillable` was removed, 2026-12-19: `SortDomain` declares `fill` since):
//! a sort's domain is its `SortDomain`'s `fill`, derived PER ENTITY and PER FIELD, reached
//! through a DICTIONARY, and a typed head is its FILL after the body — with, for a fillable
//! bound, the TYPE TEST in front of it (code review, rounds 2 and 3):
//!
//! ```text
//! rule p(?x: T) :- body      ≡      rule p(?x) :- __domain_guard(?x, T), body, SortDomainFill[T].fill(?x)
//! ```
//!
//! THE MEASURED DEFECT this closes (on `861b3013`): `rule el(?x: T) :- true` in `sort Wrap[T]`
//! answered NOTHING for `Wrap.el(7)` and `Wrap.el([red()])`, and undecided for `[1, 2]`,
//! `none()` and `[]`; `q(?h) :- Wrap.same([?h], [red()])` answered nothing;
//! `Wrap[T = Colour].dom.takeN(5)` floundered and `List[T = Letter].domain` was refused at
//! load. Each row below is one of those, driven.
//!
//! AN INFINITE GENERATOR IS READ LAZILY (`common::first_unary`), never drained: an eager
//! drain stops only at the resolver's depth cap, and a count taken there is a truncation.
//!
//! BACK-OUT, measured one axis at a time over the domain suites of `wi_tests` (`wi743`,
//! `wi_5g28a`, `wi_wt8wg`, `wi_shed7`, `wi_pw9a0`, `wi1040`, `wi742`, `wi476` — 153 rows), each
//! run, not predicted:
//!  * [P] the OPEN pin (`typing::pin_bound_from_value_open` → the closed one) — 0 red since
//!    the guard in front of the body (code review, rounds 2 and 3): it pins `?e` from `?b`
//!    before any fill waits on the open pin. `wi_5g28a_rule_head_type_variables_test`'s axis
//!    B — all three pin sites together — reddens `the_second_column_pins_the_first_columns_
//!    element` and ten rows more (round 3, measured).
//!  * [G] the GUARD (`__domain_guard`, not prepended) — 3: the two round-2 rows it was written
//!    for and round 3's cut row. Its WAIT on an unbound `?x` (standing aside instead, as round
//!    2 did) — 1, `a_value_bound_after_the_body_opened_is_type_tested_first`; its pass for a
//!    GROUND value the closed reading cannot type (waiting instead) — 2,
//!    `conditions_are_per_field` (now `every_parameter_is_a_condition`) and
//!    `a_condition_is_the_parameter_the_sort_declares_for_it`.
//!  * [L] the SHARED LAYOUT (`SortDomainEntry::sub_offset` forced to 0, the row pass's
//!    layout check off) — exactly `a_dictionary_the_typer_builds_is_read_at_its_layout`, until
//!    `Fillable` was removed (2026-12-19); since, exactly
//!    `wi_v69ps_s3b6pp_provider_chains_test::a_named_requirements_parameter_is_read_off_its_own_slot`
//!    (MEASURED over 348 domain rows: the row's own doc says why).
//!  * [C] PER-FIELD conditions (every parameter a condition) — exactly
//!    `conditions_are_per_field`. 077 S3b.6b++ made every parameter a condition (decided with
//!    the user 2026-12-13, "WE CAN CHAIN IMPLICITS WITHOUT TYPEVALUE"); the row moved with it,
//!    as `every_parameter_is_a_condition`.
//!  * [F] the bound's FILLABILITY test in the sweep (a bound filled whenever its head has a
//!    domain) — 3, all `wi_pw9a0`'s introducer rows: a spec-recorded bound, filled, errors.
//!  * [S] the STRUCTURAL route of a `SortDomain` read at a citation (the general search) — 3:
//!    `a_citation_at_a_concrete_instance_enumerates`, `a_parameterised_value_face_is_cited` (now
//!    `a_parameterised_domain_is_cited_through_a_typed_rule`) and WT8WG's `a_parameterised_sorts_value_face_is_cited_through_its_bracket` — no
//!    provision row exists for the search to find, so nothing is routed. (077 S3b removed the
//!    value face: the second row cites a typed rule at `List[T = Letter]` now, not measured
//!    under [S], and WT8WG's row went with the face.)
//!  * [T] TRUSTING a filled `SortDomain` read (checked instead, against the value's type) — 6:
//!    every row whose dictionary a citation or a caller hands in.
//!
//! The rows no axis reddens — the six `Wrap.el` values, `[]`-first skeletons, a field that
//! cannot be filled — are the ticket's measured baseline: each answered wrongly on
//! `861b3013`, and each is the mechanism as a whole rather than one of its parts.

use anthill_core::eval::Value;

const PROGRAM: &str = r#"
namespace shed7
  import anthill.prelude.{List, Int64, String, Option, Error, EmptyStream}

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Letter
    entity a
    entity b
  end

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
    rule same(?a: T, ?b: T) :- true
    rule dom(?x: Wrap[T = T]) :- true
  end

  rule elRed(1)     :- Wrap.el(red())
  rule elInt(1)     :- Wrap.el(7)
  rule elColours(1) :- Wrap.el([red()])
  rule elInts(1)    :- Wrap.el([1, 2])
  rule elNone(1)    :- Wrap[T = Option[T = Colour]].el(Option.none())
  rule elNil(1)     :- Wrap[T = List[T = Colour]].el([])
  rule q(?h)        :- Wrap.same([?h], [red()])

  rule ints(?w: List[T = Int64]) :- true
  rule letterLists(?l: List[T = Letter]) :- true

  sort Driver
    operation concrete() -> Int64 effects {Error} = Wrap[T = Colour].dom.takeN(5).length()
    operation letters() -> Int64 effects {Error} = letterLists.takeN(5).length()
    operation oneInt() -> Int64 effects {Error} = ints.takeN(1).length()
    operation threeInts() -> Int64 effects {Error} = ints.takeN(3).length()
  end
end
"#;

fn drive(entry: &str) -> Result<i64, String> {
    let mut interp = crate::common::interp_for(PROGRAM);
    match interp.call(&format!("shed7.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => Ok(n),
        other => Err(format!("{other:?}")),
    }
}

/// THE CASE — a type-variable bound reached with no caller DECIDES every value it is handed:
/// one definite row each. Proposal 060 §2's table holds a bound value that conforms and is a
/// member of its type's domain, and every type has one (user, 2026-09-25): `7` is filled by
/// `Int64`'s waiting check, `[red()]` by `List`'s `fill` through its element's, and `[]` and
/// `none()` take the case that reads no element.
///
/// `[]` and `none()` are values at every element type, so cited bare (`Wrap.el([])`) they are
/// refused at load: no `SortDomain` can be passed for the element (WI-20261216-N0XG2). They are
/// cited with the element in the bracket, `Wrap[T = List[T = Colour]].el([])`. Until N0XG2 the
/// bare goal loaded, and the closed pin read `[]`'s `List[T = <placeholder>]` as determined, so
/// the row passed under [P] BY MEASUREMENT; that was measured on the bare goals.
#[test]
fn a_type_variable_bound_decides_every_value_it_is_handed() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    for r in ["elRed", "elInt", "elColours", "elInts", "elNone", "elNil"] {
        assert_eq!(
            crate::common::shown_rows(&mut kb, &format!("shed7.{r}")),
            vec![("1".to_string(), true)],
            "`{r}`: one definite row",
        );
    }
    let bare = PROGRAM
        .replace("Wrap[T = Option[T = Colour]].el(Option.none())", "Wrap.el(Option.none())")
        .replace("Wrap[T = List[T = Colour]].el([])", "Wrap.el([])");
    let errs = crate::common::load_errors_of(&bare);
    assert_eq!(errs.len(), 2, "{errs:?}");
    crate::common::assert_refused_naming(
        &errs,
        &["a part of `Option[T = ?]`, which `el` reads", "a part of `List[T = ?]`, which `el` reads"],
        "the two bare goals",
    );
}

/// THE TIE — one bound on two columns. `?a = [?h]` reads `T` as `List[T = ?e]`, the element
/// unknown, and `?h`'s element fill WAITS on `?e`; `?b = [red()]` pins `?e := Colour`, and
/// the fill resumes: `?h` ranges over `Colour`. Filling `?h` from "the domain of any value"
/// instead would answer `?h` free and definite, which is wrong — `?b` makes it a `Colour`.
///
/// All three pin sites backed out together (`wi_5g28a_rule_head_type_variables_test`'s axis
/// B) redden it — the row flounders — and so do the two pins together; [P] alone does not,
/// since the guard pins `?e` from `?b` before any fill waits on `[?h]`'s open type. And so does
/// 077 S3b.4's G, where a value with an unbound part runs no fill: one answer, `?h` not generated.
/// And 077 S3b.5's [E]: `q`'s `?h` is a check-only column at `Colour`, and taken as evidence for
/// `same`'s columns, which fill, `[?h]` is trusted: one conditional `?_`.
#[test]
fn the_second_column_pins_the_first_columns_element() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    assert_eq!(
        crate::common::shown_rows(&mut kb, "shed7.q"),
        vec![
            ("red".to_string(), true),
            ("green".to_string(), true),
            ("blue".to_string(), true),
        ],
    );
}

/// A CITATION AT A CONCRETE INSTANCE: the typer routes `dom`'s `SortDomain` read at
/// `Wrap[T = Colour]` — a dictionary CONSTRUCTED from the type, no provider searched
/// (`typing::sort_domain_route`) — and `Wrap`'s `fill` reads its element's sub-dictionary
/// out of it. On `861b3013` this floundered.
///
/// [S] reddens it: searched among providers instead, the read finds no provision row — none
/// is derived for a program that writes no `SortDomain` requirement — routes nothing, and
/// the citation flounders.
#[test]
fn a_citation_at_a_concrete_instance_enumerates() {
    assert_eq!(drive("concrete"), Ok(3));
}

/// A PARAMETERISED DOMAIN CITED AS A VALUE — a typed rule at `List[T = Letter]`, cited like any
/// relation (`List.domain`, the value face this row cited until 077 S3b removed it, was a load
/// error naming 5G28A before SHED7). Lists come out by length: `[]`, `[a]`, `[b]`, `[a, a]`,
/// `[b, a]`.
#[test]
fn a_parameterised_domain_is_cited_through_a_typed_rule() {
    assert_eq!(drive("letters"), Ok(5));
}

/// A PRIMITIVE HAS NO CASES: `Int64`'s `fill` is the waiting type check, so
/// `List[T = Int64]` fills to skeletons — `[]` definitely, then `[?a]`, undecided until
/// something binds `?a`. Read lazily; through a `Relation` the definite prefix is one row
/// and the first undecided row raises, as it did before this ticket.
#[test]
fn a_primitive_fills_to_skeletons() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let first = crate::common::first_unary(&mut kb, "shed7.ints", 3);
    let rendered: Vec<(String, bool)> = first.iter().map(|(v, d)| (crate::common::show_value(&kb, v), *d)).collect();
    assert_eq!(rendered.len(), 3, "an infinite generator yields its prefix: {rendered:?}");
    assert!(rendered[0].1, "`[]` is definite: {rendered:?}");
    assert!(
        !rendered[1].1 && !rendered[2].1,
        "`[?a]` and `[?a, ?b]` wait on the `Int64` check: {rendered:?}",
    );
    assert_eq!(drive("oneInt"), Ok(1));
    let three = drive("threeInts").expect_err("a conditional row raises through a `Relation`");
    assert!(three.contains("Raised"), "{three}");
}

/// A RIGID instantiated at a PARAMETRIC sort: `countAt[X = Wrap[T = Colour]]()` resolves
/// `SortDomain[T = Wrap[T = Colour]]` at its call site through the provision rows — the one
/// place the general requirement machinery builds a `SortDomain` dictionary — and `el`'s
/// `fill` reads `Wrap`'s element out of it.
const RIGID: &str = r#"
namespace shed7r
  import anthill.prelude.{Int64, Error, EmptyStream}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(9).length()
    operation firstAt[X]() -> X effects {Error, Error[EmptyStream]} requires SortDomain[T = X] =
      Wrap[T = X].el.head.x
    operation wrapped() -> Int64 effects {Error} = countAt[X = Wrap[T = Colour]]()
    operation firstWrapped() -> Wrap[T = Colour] effects {Error, Error[EmptyStream]} =
      firstAt[X = Wrap[T = Colour]]()
  end
end
"#;

/// ONE LAYOUT FOR EVERY `SortDomain` DICTIONARY. The typer lays the call site's dictionary out
/// by its requirement chain — `SortDomain`'s own chain, then the sort's named requirements, then
/// the condition — and `Wrap`'s derived `fill` reads its element at that offset.
///
/// [L] reddened it while `SortDomain` provided `Fillable`, and the VALUE showed it: read at sub
/// 0, the element was handed `Wrap`'s own `Fillable` dictionary, which filled it as a `Wrap`
/// again — three rows still, every one `wrap(wrap(…))`; a count alone passed under the back-out.
/// Since `Fillable` was removed (2026-12-19) `SortDomain`'s chain is empty, `Wrap`'s offset is 0,
/// and this row passes under [L] by design. The offset is not 0 where a sort has a named
/// requirement, whose slot comes first: [L] reddens
/// `wi_v69ps_s3b6pp_provider_chains_test::a_named_requirements_parameter_is_read_off_its_own_slot`,
/// the one failure among the 348 domain rows (MEASURED 2026-12-19). A plain `requires PartialEq[T
/// = T]` on `Wrap` puts no slot there: that program passes under [L] too (MEASURED).
#[test]
fn a_dictionary_the_typer_builds_is_read_at_its_layout() {
    let mut interp = crate::common::interp_for(RIGID);
    match interp.call("shed7r.Driver.wrapped", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => assert_eq!(n, 3, "`wrap(red())`, `wrap(green())`, `wrap(blue())`"),
        other => panic!("expected an Int64, got {other:?}"),
    }
    let first = interp
        .call("shed7r.Driver.firstWrapped", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value)
        .expect("the first row");
    let rendered = crate::common::show_value(interp.kb(), &first);
    assert_eq!(
        rendered.matches("wrap").count(),
        1,
        "one `wrap` around a colour, got `{rendered}`",
    );
    assert!(rendered.contains("red"), "the first colour, got `{rendered}`");
}

/// A sort with no constructors that is no primitive — nothing fills it.
const FIELDS: &str = r#"
namespace shed7f
  import anthill.prelude.{List, Int64}

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Opaque = ?

  -- `O` is a parameter no field fills; since 077 S3b.6b++ it is a condition all the same
  sort Tagged[T, O]
    entity tag(v: T)
  end

  sort Holder
    entity hold(o: Opaque)
  end

  sort Box
    entity box(c: Colour, n: Int64)
  end

  rule tagged(?x: Tagged[T = Colour, O = Opaque]) :- true
  rule taggedInt(?x: Tagged[T = Colour, O = Int64]) :- true
  rule held(?x: Holder) :- true
end
"#;

/// EVERY PARAMETER IS A CONDITION, one no field fills too (077 S3b.6b++, decided with the user
/// 2026-12-13: a provider is built from its parameters' providers, so the type read off it names
/// each). `Tagged[T = Colour, O = Opaque]` provides no `SortDomain`, since `Opaque` provides none:
/// the bound keeps its conformance check, which no row passes, so no row is definite. It provides
/// `SortDomainFill` (proposal 077.1 §1), as `Opaque` does, so there is one row for each colour;
/// before 077.1's stage 2 the column was not filled, and there was one row with no value. At `O =
/// Int64` each row is definite. Before 6b++ the row was `conditions_are_per_field` (060 §2.3): `O`,
/// which no field of `Tagged` is, took no condition, and `O = Opaque` gave three definite rows.
///
/// FAILS under 6b++'s [C] (`wi_v69ps_s3b6pp_provider_chains_test`): `tagged`'s rows are definite.
#[test]
fn every_parameter_is_a_condition() {
    let mut kb = crate::common::load_kb_with(FIELDS);
    let answers = crate::common::shown_rows(&mut kb, "shed7f.tagged");
    assert_eq!(answers.len(), 3, "one row per colour: {answers:?}");
    assert!(answers.iter().all(|(_, d)| !*d), "not definite: {answers:?}");
    let answers = crate::common::shown_rows(&mut kb, "shed7f.taggedInt");
    assert_eq!(answers.len(), 3, "one `tag` per colour: {answers:?}");
    assert!(answers.iter().all(|(_, d)| *d), "every row definite: {answers:?}");
}

/// A FIELD WHOSE VALUES NOTHING CAN TEST leaves its sort without a `SortDomain`, and says why —
/// S3a gave such a sort a row it could not honour. A concrete field that can be tested — `Box`'s
/// `Colour` and `Int64` — is no obstacle.
#[test]
fn a_field_that_cannot_be_tested_leaves_its_sort_without_a_domain() {
    let mut kb = crate::common::load_kb_with(FIELDS);
    let holder = kb.try_resolve_symbol("shed7f.Holder").expect("Holder");
    assert!(!kb.has_sort_domain(holder));
    let why = kb
        .sort_domain_decline_reason(holder)
        .expect("a declined sort says why");
    assert!(why.contains("cannot be tested"), "{why}");
    let boxed = kb.try_resolve_symbol("shed7f.Box").expect("Box");
    assert!(kb.has_sort_domain(boxed), "a `Colour` and an `Int64` field can both be tested");
    // The `fill` gives `hold(o: ?)`, its field with no value (proposal 077.1 §1), and the
    // conformance check waits for it: undecided, never an empty answer.
    let held = crate::common::shown_rows(&mut kb, "shed7f.held");
    assert!(
        !held.is_empty() && held.iter().all(|(_, d)| !*d),
        "undecided rows only: {held:?}",
    );
}

// ── Review fixes: each row drives one fix, and fails with it backed out ─────

/// A sort's OWN operation named `fill` beside its derived domain. The `fill` row the operation
/// table once held for the domain relation overwrote the operation's, so `Filler.fill(tank(…))`
/// dispatched to a relation. FAILS with that row recorded over the operation's (`go` raises);
/// and with `lower_apply_domain` reading the provider's `fill` from the operation table instead
/// of its `SortDomain` entry, `tanks` loses its row (the table names the operation).
#[test]
fn a_sorts_own_fill_operation_keeps_its_row() {
    const TANK: &str = r#"
namespace shed7tank
  import anthill.prelude.{List, Int64}

  sort Filler
    sort T = ?
    operation fill(x: T) -> Int64
  end

  sort Tank
    entity tank(level: Int64)
    provides Filler[T = Tank]
    operation fill(x: Tank) -> Int64 = 100
  end

  rule tanks(?w: List[T = Tank]) :- ?w <=> [tank(level: 3)]

  sort Driver
    operation useFill[X](x: X) -> Int64 requires Filler[T = X] = Filler.fill(x)
    operation go() -> Int64 = useFill(tank(level: 1))
  end
end
"#;
    let mut interp = crate::common::interp_for(TANK);
    match interp.call("shed7tank.Driver.go", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => assert_eq!(n, 100, "`Tank`'s own `fill`"),
        other => panic!("expected an Int64, got {other:?}"),
    }
    let mut kb = crate::common::load_kb_with(TANK);
    let answers = crate::common::shown_rows(&mut kb, "shed7tank.tanks");
    assert!(answers.len() == 1 && answers[0].1, "`Tank`'s domain still fills the element: {answers:?}");
}

/// A value whose type has NO domain — a tuple — reached by a derived `fill` and by a
/// type-variable bound. What such a type answers is the CONFORMANCE question, as the retired
/// `domain_leaf` did: `[(1, 2)]` is a `List` whose element conforms, and `(1, 2)` a `T` — and
/// the CONTROL, `tieBad`: an element bound AFTER its tuple type was pinned by the other column
/// is checked when it arrives, and `("x", "y")`, handed in by the query, is refused.
/// FAILS with the 2-ary `apply_domain` refusing a no-domain type again (`tupleList` becomes an
/// error and a conditional row); with the typed head's read FAILING on one (`elTuple` answers
/// nothing); and with the 2-ary conformance arm answering `Holds` unchecked (`tieBad` answers).
#[test]
fn a_type_with_no_domain_is_checked_not_refused() {
    const NO_DOMAIN: &str = r#"
namespace shed7nd
  import anthill.prelude.{List, Int64}

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  rule anyList(?w: List) :- true
  rule tie(?a: List[T = ?t], ?b: List[T = ?t]) :- true

  rule tupleList(1) :- anyList([(1, 2)])
  rule elTuple(1)   :- Wrap.el((1, 2))
  rule tieBad(?h, ?v) :- tie([(1, 2)], [?h]), ?h <=> ?v
end
"#;
    let mut kb = crate::common::load_kb_with(NO_DOMAIN);
    for rel in ["shed7nd.tupleList", "shed7nd.elTuple"] {
        let answers = crate::common::shown_rows(&mut kb, rel);
        assert!(answers.len() == 1 && answers[0].1, "{rel}: one definite row, got {answers:?}");
    }
    // The bad element comes from the QUERY, through `?v`, and still reaches `?h` AFTER `tie`
    // pinned its type: written in the clause, `?h <=> ("x", "y")` is refused at load since
    // WI-20261124-YFD7F S0 — its sides cannot be one type.
    let goal = crate::common::query_pattern_term(&mut kb, "shed7nd.tieBad(?h, (\"x\", \"y\"))");
    let refused = kb.resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    assert!(refused.is_empty(), "`(\"x\", \"y\")` is no `(Int64, Int64)`: {} answer(s)", refused.len());
}

/// A typed head over a body with a CUT. A cut commits before a test AFTER it runs:
/// `classify(5, ?c)` pruned the untyped clause, then failed the appended check — no answers.
/// The guard tests the bound `5` before the body. FAILS with the guard not prepended (`cls`
/// answers nothing where it answers `2`).
#[test]
fn a_cut_does_not_commit_before_the_type_check() {
    const CUT: &str = r#"
namespace shed7cut
  import anthill.prelude.Int64

  sort Colour
    entity red
    entity green
  end

  rule classify(?x: Colour, ?c) :- ?c <=> 1, !
  rule classify(?x, ?c) :- ?c <=> 2
  rule cls(?c) :- classify(5, ?c)
end
"#;
    let mut kb = crate::common::load_kb_with(CUT);
    let answers = crate::common::shown_rows(&mut kb, "shed7cut.cls");
    // `2`, not `Int(2)`: `show_value` renders a literal's surface spelling on every
    // carrier since WI-20260907-VM9Q7; this row had pinned the old `Debug` fallback.
    assert_eq!(answers, vec![("2".to_string(), true)], "`5` is no `Colour`: the second clause answers");
}

// ── Review fixes, round 2: each row drives one fix, and fails with it backed out ─────

/// THE TYPE TEST RUNS BEFORE THE BODY on a value the call already bound — the guard.
/// `inc`'s body `add(?x, 1, ?y)` FAULTS on a `Float` — an arithmetic carrier mismatch is not a
/// refutation — so were the test only after the body, `not(incs(2.5))` would be undecided;
/// with it, `2.5` is refused before `add` runs and the negation holds. FAILS with the guard
/// not prepended (the fill alone, after the body): `noInc` has no definite row.
#[test]
fn a_bound_value_is_type_tested_before_the_body() {
    const EARLY: &str = r#"
namespace shed7early
  import anthill.prelude.{Int64, Float}
  import anthill.prelude.Numeric.{add}

  fact reading(2.5)
  rule inc(?x: Int64, ?y) :- add(?x, 1, ?y)
  rule incs(?x) :- inc(?x, ?)
  rule noInc(?z) :- reading(?v), not(incs(?v)), ?z <=> 1
end
"#;
    let mut kb = crate::common::load_kb_with(EARLY);
    assert_eq!(
        crate::common::one_definite_int(&mut kb, "shed7early.noInc"),
        Some(1),
        "`2.5` is no `Int64`, refused before `add` runs",
    );
}

/// A type argument a field's type leaves UNWRITTEN holds a bound value at some type: `Holder`'s
/// field is `Pair2[A = Int64]`, `B` unwritten, and `holder(p: pr(a: 1, b: 2))` fills (077 S3.5e,
/// question 8 (a)). Nothing is read off `2`. Before S3.5e the row was
/// `an_unwritten_type_argument_is_read_off_the_value`: `B` was pinned from `2`, and filled.
/// FAILS with the condition answering nothing there (Q8; R3's read not put back): `okOne` is a
/// floundered, conditional row (MEASURED 2026-12-09). Passes with R3's read put back, by design: it
/// reads `Int64` off `2`, and `2` fills at it.
#[test]
fn an_unwritten_type_argument_fills_a_bound_value() {
    const UNWRITTEN: &str = r#"
namespace shed7unwritten
  import anthill.prelude.Int64

  sort Pair2
    sort A = ?
    sort B = ?
    entity pr(a: A, b: B)
  end

  sort Holder
    entity holder(p: Pair2[A = Int64])
  end

  rule ok(?h: Holder) :- true
  rule okOne(1) :- ok(holder(p: pr(a: 1, b: 2)))
end
"#;
    let mut kb = crate::common::load_kb_with(UNWRITTEN);
    assert_eq!(
        crate::common::one_definite_int(&mut kb, "shed7unwritten.okOne"),
        Some(1),
        "a ground, well-typed value, definitely",
    );
}

/// A field typed by an ALIAS has its target's domain: under `sort Radius = Int64`, `Shape`'s
/// `circle(r: Radius)` fills as `circle(r: Int64)` would, so `anyShape` enumerates `dot`
/// definitely and accepts `circle(r: 3)`. FAILS with `dealias_type` backed out in the
/// derivation: `Radius` has no `SortDomain`, `Shape` is declined, and `anyShape`'s bound keeps
/// only the waiting conformance check — no definite row at all.
#[test]
fn an_aliased_field_is_filled_as_its_target() {
    const ALIAS: &str = r#"
namespace shed7alias
  import anthill.prelude.Int64

  sort Radius = Int64

  sort Shape
    entity dot
    entity circle(r: Radius)
  end

  rule anyShape(?x: Shape) :- true
  rule isCircle(1) :- anyShape(circle(r: 3))
end
"#;
    let mut kb = crate::common::load_kb_with(ALIAS);
    let answers = crate::common::shown_rows(&mut kb, "shed7alias.anyShape");
    assert!(
        answers.iter().any(|(r, d)| *d && r.contains("dot")),
        "`Shape` has a domain, and `dot` is in it: {answers:?}",
    );
    assert_eq!(crate::common::one_definite_int(&mut kb, "shed7alias.isCircle"), Some(1));
}

/// A sort with a WI-452 MARKED structured parameter declared before the one a field fills: the
/// condition is `A`, `Tagged`'s SECOND declared type parameter. The written `requires
/// SortDomain[T = X]` resolves `SortDomain[T = Tagged[F = List, A = Colour]]` through the
/// provision row, and `el`'s `fill` fills `value` from `Colour`: three rows. FAILS with the row
/// conditioned on the `j`-th declared parameter — `F` — where `A` is meant.
#[test]
fn a_condition_is_the_parameter_the_sort_declares_for_it() {
    const MARKED: &str = r#"
namespace shed7marked
  import anthill.prelude.{Int64, Error, List}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Tagged[F[T], A]
    entity tag(value: A)
  end

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Wrap[T = X].el.takeN(9).length()
    operation tagged() -> Int64 effects {Error} = countAt[X = Tagged[F = List, A = Colour]]()
  end
end
"#;
    let mut interp = crate::common::interp_for(MARKED);
    match interp.call("shed7marked.Driver.tagged", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => assert_eq!(n, 3, "`tag(value: red())`, `…green()`, `…blue()`"),
        other => panic!("expected an Int64, got {other:?}"),
    }
}

/// A provider's `fill` is found through its `SortDomain` entry, and no operation of the
/// provider stands for its domain relation: `Int64`'s scope, which the supplier walk reads a
/// provider's own member from, holds no operation named `fill`, `__fill` or `domain`. It was
/// the operation table's `(S, fill) ↦ S.domain` rows that made the relation a provider's
/// `fill`; since WI-20261216-70TBJ no table maps a short name to an operation, and the
/// behaviour is driven by `a_later_phases_fill_operation_is_not_shadowed`. The control: the
/// same reader answers `Int64`'s own `add`.
#[test]
fn a_domain_relation_is_no_operation_of_its_provider() {
    let interp = crate::common::interp_for(PROGRAM);
    let kb = interp.kb();
    let int64 = kb.resolve_symbol("anthill.prelude.Int64");
    for name in ["fill", "__fill", "domain"] {
        assert_eq!(
            kb.operation_declared_in(int64, name).map(|op| kb.qualified_name_of(op).to_string()),
            None,
            "no operation of `Int64` is named `{name}`",
        );
    }
    assert_eq!(
        kb.operation_declared_in(int64, "add").map(|op| kb.qualified_name_of(op).to_string()),
        Some("anthill.prelude.Int64.add".to_string()),
        "the control: `Int64` declares its own `add`",
    );
}

/// A sort from an EARLIER load phase that a later phase makes provide a spec with an
/// operation named `fill` dispatches that operation: `Filler.fill(red())` answers the
/// provision's `42`. FAILS with the `fill` rows recorded again: phase 1's `(Colour, fill) ↦
/// Colour.domain` row stands where phase 2's provision would bind `fill`, and the call runs
/// the relation.
#[test]
fn a_later_phases_fill_operation_is_not_shadowed() {
    const PHASE1: &str = r#"
namespace shed7phase
  sort Colour
    entity red
    entity blue
  end
end
"#;
    const PHASE2: &str = r#"
namespace shed7phase2
  import anthill.prelude.Int64
  import shed7phase.Colour
  import shed7phase.Colour.{red}

  sort Filler
    sort T = ?
    operation fill(x: T) -> Int64
  end

  operation colourFill(x: Colour) -> Int64 = 42

  sort Driver
    operation go() -> Int64 = Filler.fill(red())
  end
end

namespace shed7phase.Colour
  import shed7phase2.{Filler, colourFill}
  provides Filler[T = Colour, fill = colourFill]
end
"#;
    let mut kb = crate::common::load_kb_with(PHASE1);
    let second = anthill_core::parse::parse(PHASE2).expect("parse the second phase");
    if let Err(errs) =
        anthill_core::kb::load::load_all(&mut kb, &[&second], &anthill_core::kb::load::NullResolver)
    {
        panic!("the second phase loads: {:?}", errs.iter().map(|e| e.to_string()).collect::<Vec<_>>());
    }
    let mut interp = anthill_core::eval::Interpreter::new(kb);
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    match interp.call("shed7phase2.Driver.go", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => assert_eq!(n, 42, "the provision's `fill`"),
        other => panic!("expected an Int64, got {other:?}"),
    }
}

// ── Review fixes, round 3: each row drives one fix, and fails with it backed out ─────

/// THE GUARD WAITS for a value a LATER goal binds, so a cut body's goal that faults on the wrong
/// carrier is never re-asked first: `inc`'s `add(?x, 1, ?y)` delays on the unbound `?x`, `b`
/// binds it to `2.5`, and rotation re-asks the guard — delayed before `add` — which refuses a
/// `Float` cleanly: `b` is empty, so `not(b(1))` holds, definitely. `good` binds `?x` to `2` and
/// answers `3`. FAILS with the guard standing aside on an unbound `?x` (round 2's early guard):
/// `add(2.5, 1, ?y)` runs first and FAULTS — an arithmetic carrier mismatch, not a refutation —
/// so `nb` is undecided.
///
/// The `2.5` is the query's: written in `b`'s body, `?x <=> 2.5` beside `inc`'s `Int64` column
/// is refused at load (068-implementation §6.2, decision 3), so `b` binds `?x` to the value
/// it is asked with.
#[test]
fn a_value_bound_after_the_body_opened_is_type_tested_first() {
    const LATE: &str = r#"
namespace shed7late
  import anthill.prelude.{Int64, Float}
  import anthill.prelude.Numeric.{add}

  rule inc(?x: Int64, ?y) :- add(?x, 1, ?y), !
  rule b(?v, ?z) :- inc(?x, ?), ?x <=> ?v, ?z <=> 1
  rule good(?z) :- inc(?x, ?z), ?x <=> 2
end
"#;
    use anthill_core::kb::resolve::ResolveConfig;
    let mut kb = crate::common::load_kb_with(LATE);
    let goal = crate::common::query_pattern_term(&mut kb, "anthill.kernel.not(shed7late.b(2.5, 1))");
    let sols = kb.resolve_typed(&goal, &ResolveConfig::default());
    assert!(
        sols.len() == 1 && sols[0].is_definite(),
        "`2.5` is refused, not faulted on: {} solution(s)",
        sols.len()
    );
    assert_eq!(crate::common::one_definite_int(&mut kb, "shed7late.good"), Some(3), "`add(2, 1)`");
    let errs = crate::common::load_errors_of(&LATE.replace(
        "rule b(?v, ?z) :- inc(?x, ?), ?x <=> ?v, ?z <=> 1",
        "rule b(?z) :- inc(?x, ?), ?x <=> 2.5, ?z <=> 1",
    ));
    assert!(
        errs.len() == 1 && errs[0].contains("type mismatch in inc._1 (rule-column): expected Int64, got Float"),
        "written in the clause, the value is refused at load: {errs:#?}"
    );
}

/// A WRITTEN `domain(…)` asked one question, of two operands: a stray one was a located ERROR,
/// never read. `domain(?x, Int64, early: false)` once made the check stand aside — the `early`
/// label turned it into the typed head's guard — and `chk` answered `"s"` definitely, a
/// `String` through an `Int64` check. The guard is its own internal builtin now
/// (`__domain_guard`), and `domain` refuses the shape at run time.
///
/// 077 S3b step 2 (user, 2026-12-10): the kernel's `domain` is not written in a program or a query,
/// whatever its operands. The query is refused where it is typed, and the refusal says what it
/// got: two positional operands and one named. The test a program writes is
/// `SortDomain[T = X].check(?x)`: at `String` it holds of `"s"`, and at `Int64` it narrows `?x`, so
/// `gen`'s `String` column refuses it, in a query and in a clause (068-implementation §6.2,
/// decision 3; "Yes, check narrows"). FAILS with the refusal backed out (`refuse_written_type_test`):
/// the query types, and the builtin reports the stray operand at run time instead. The run-time
/// report is a fault check now: every goal that reaches it was built by the kernel.
#[test]
fn a_written_domain_with_a_stray_operand_is_an_error() {
    const WRITTEN: &str = r#"
namespace shed7written
  import anthill.prelude.Int64
  import anthill.reflect.{SortDomain, SortDomainFill}
  import anthill.kernel.*

  fact gen("s")
end
"#;
    let mut kb = crate::common::load_kb_with(WRITTEN);
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(
            &mut kb,
            "anthill.kernel.and(anthill.kernel.domain(?x, anthill.prelude.String, early: false), \
             shed7written.gen(?x))",
        ),
        &["got `anthill.kernel.domain`, the kernel's own test, which a program does not write, \
           with 2 positional and 1 named operands"],
        "the stray operand, where the query is typed",
    );
    // CONTROL — passes either way, BY DESIGN: the test a program writes holds of `"s"`.
    assert_eq!(
        crate::common::pattern_answer_counts(
            &mut kb,
            "anthill.kernel.and(anthill.reflect.SortDomain[T = anthill.prelude.String].check(?x), \
             shed7written.gen(?x))"
        ),
        (1, 1),
        "`\"s\"` is a `String`"
    );
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(
            &mut kb,
            "anthill.kernel.and(anthill.reflect.SortDomain[T = anthill.prelude.Int64].check(?x), \
             shed7written.gen(?x))",
        ),
        &["gen._1 (rule-column): expected String, got Int64"],
        "the check at `Int64`, asked where it is read",
    );
    let errs = crate::common::load_errors_of(&WRITTEN.replace(
        "  fact gen(\"s\")\n",
        "  fact gen(\"s\")\n  rule chkPlain(?x) :- SortDomain[T = Int64].check(?x), gen(?x)\n",
    ));
    assert!(
        errs.len() == 1 && errs[0].contains("type mismatch in gen._1 (rule-column): expected String, got Int64"),
        "written in the clause, the test is refused at load: {errs:#?}"
    );
}

/// A typed head whose bound is an ALIAS fills as its target: `pick(?x: Hue)` under `sort Hue =
/// Colour` enumerates `Colour`'s three, definitely, and so does the alias at an ARGUMENT
/// (`List[T = Hue]`). FAILS with `dealias_type` backed out of the typed-head sweep
/// (`install_typed_head_domain_goals`): `Hue` has no `SortDomain`, the bound keeps only the
/// waiting conformance check, and both relations flounder.
#[test]
fn a_typed_head_alias_bound_fills_as_its_target() {
    const ALIAS_HEAD: &str = r#"
namespace shed7aliashead
  import anthill.prelude.List

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Hue = Colour

  rule pick(?x: Hue) :- true
  rule pickL(?x: List[T = Hue]) :- ?x <=> [?]
end
"#;
    let mut kb = crate::common::load_kb_with(ALIAS_HEAD);
    let colours = vec![
        ("red".to_string(), true),
        ("green".to_string(), true),
        ("blue".to_string(), true),
    ];
    assert_eq!(crate::common::shown_rows(&mut kb, "shed7aliashead.pick"), colours);
    assert_eq!(
        crate::common::shown_rows(&mut kb, "shed7aliashead.pickL"),
        vec![
            ("[red]".to_string(), true),
            ("[green]".to_string(), true),
            ("[blue]".to_string(), true),
        ],
    );
}

/// A CITATION at an alias routes its target's domain: `Wrap[T = Hue].el` enumerates `Colour`'s
/// three. FAILS with the alias arm of the citation's `SortDomain` route (`sort_domain_route`)
/// backed out: no row is routed for `Hue`, and the read waits on an unbound value.
#[test]
fn a_citation_at_an_alias_routes_its_targets_domain() {
    const ALIAS_CITE: &str = r#"
namespace shed7aliascite
  import anthill.prelude.{Int64, Error}

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Hue = Colour

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  sort Driver
    operation hues() -> Int64 effects {Error} = Wrap[T = Hue].el.takeN(9).length()
  end
end
"#;
    let mut interp = crate::common::interp_for(ALIAS_CITE);
    match interp.call("shed7aliascite.Driver.hues", &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => assert_eq!(n, 3, "`red`, `green`, `blue`"),
        other => panic!("expected an Int64, got {other:?}"),
    }
}

/// An UNWRITTEN type argument is ANY type there, for the domain (077 S3.5e, question 8 (a), user
/// 2026-12-09: "Any type there"): a condition at a type nothing pinned holds for a bound value and
/// binds nothing, so two positions at it are not held to one type. `Duo[A = Int64]` leaves `B`
/// unwritten; `duo(… x: circle(r: 1), y: circle(r: 2))` fills, and so does `duo(… x: circle(r:
/// 1), y: square(s: 2))`. Before S3.5e the second did not, and this row asserted so: `B` was read
/// as `Circle` off `x`'s value, and a `Square` is none. The TYPER reads `B` as one type (kernel-
/// language §8: an unwritten parameter is a variable that was not written), and refuses the same
/// value in an operation body, "expected Circle, got Square"; the rule's goal loads, as a rule
/// column's misfit does (WI-20261207-BGPXB). FAILS with the type read off the value again (R3):
/// `mixed` answers nothing. FAILS with the condition answering nothing there (Q8): `same` is a
/// conditional row (both MEASURED 2026-12-09).
#[test]
fn an_unwritten_argument_is_any_type_there() {
    const DUO: &str = r#"
namespace shed7duo
  import anthill.prelude.Int64

  sort Shape
    operation area(s: Shape) -> Int64
  end

  sort Circle
    entity circle(r: Int64)
    provides Shape
    operation area(s: Circle) -> Int64 = 1
  end

  sort Square
    entity square(s: Int64)
    provides Shape
    operation area(s: Square) -> Int64 = 2
  end

  sort Duo
    sort A = ?
    sort B = ?
    entity duo(a: A, x: B, y: B)
  end

  sort Holder
    entity holder(d: Duo[A = Int64])
  end

  rule ok(?h: Holder) :- true
  rule same(1) :- ok(holder(d: duo(a: 1, x: circle(r: 1), y: circle(r: 2))))
  rule mixed(1) :- ok(holder(d: duo(a: 1, x: circle(r: 1), y: square(s: 2))))
end
"#;
    let mut kb = crate::common::load_kb_with(DUO);
    assert_eq!(crate::common::one_definite_int(&mut kb, "shed7duo.same"), Some(1), "one `B`, a `Circle`");
    assert_eq!(
        crate::common::one_definite_int(&mut kb, "shed7duo.mixed"),
        Some(1),
        "`B` is no one type here: `x` is a `Circle`, `y` a `Square`",
    );
    let typed = format!(
        "{}\n  sort Driver\n    operation mk() -> Holder = holder(d: duo(a: 1, x: circle(r: 1), y: square(s: 2)))\n  end\nend\n",
        DUO.trim_end().trim_end_matches("end").trim_end(),
    );
    let errs = crate::common::try_load_kb_with(&typed).err().expect("the typer refuses the value");
    assert!(
        errs.iter().any(|e| e.contains("expected Circle, got Square")),
        "the typer reads `B` as one type: {errs:?}",
    );
}

/// A WRITTEN `apply_domain` at an ALIAS fills its target's domain: `apply_domain(Hue, ?x)` under
/// `sort Hue = Colour` enumerates `Colour`'s three. Every GENERATED evidence is dealiased where it
/// is made (the derivation, the typed-head sweep, the citation route); a written one reaches the
/// resolver as the author spelled it, and its type evidence is read there. FAILS with the alias
/// arm of `domain_evidence_of_type` backed out: `Hue` reads as a type with no domain, and an
/// unbound `?x` waits on the conformance check for ever.
#[test]
fn a_written_apply_domain_at_an_alias_fills_its_target() {
    const WRITTEN_ALIAS: &str = r#"
namespace shed7writtenalias
  import anthill.kernel.*

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Hue = Colour

  rule viaAlias(?x) :- apply_domain(Hue, ?x)
end
"#;
    let mut kb = crate::common::load_kb_with(WRITTEN_ALIAS);
    assert_eq!(
        crate::common::shown_rows(&mut kb, "shed7writtenalias.viaAlias"),
        vec![
            ("red".to_string(), true),
            ("green".to_string(), true),
            ("blue".to_string(), true),
        ],
    );
}

/// A typed-head `apply_domain(?d, ?x, B)` whose evidence names NO domain — `7` is neither a
/// dictionary nor a type — is a FAULT, reported as the two-operand form's always was
/// (WI-20260925-YNCY3), never a type with no domain that the conformance check alone decides.
/// FAILS with the typed-head arms reading `NoDomain` as `NoDomainType` again: `1` is checked
/// against `7` and refused quietly, with no fault reported.
#[test]
fn a_typed_head_evidence_that_names_no_domain_is_a_fault() {
    const NO_DOMAIN: &str = r#"
namespace shed7nodomain
  import anthill.prelude.Int64
  import anthill.kernel.*

  rule bad(?r) :- ?x <=> 1, apply_domain(?d, ?x, 7), ?r <=> 1
  rule good(?r) :- ?x <=> 1, apply_domain(?d, ?x, Int64), ?r <=> 1
end
"#;
    use anthill_core::kb::resolve::ResolveConfig;
    let mut kb = crate::common::load_kb_with(NO_DOMAIN);
    let goal = crate::common::query_pattern_term(&mut kb, "shed7nodomain.bad(?r)");
    let (sols, stats) = kb.resolve_typed_with_stats(&goal, &ResolveConfig::default());
    assert!(sols.iter().all(|s| !s.is_definite()), "no definite answer through a fault");
    assert!(
        stats.errors.iter().any(|e| e.message.contains("not a dictionary or a type")),
        "the evidence that names no domain is reported: {:?}",
        stats.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>(),
    );
    // CONTROL — passes either way, BY DESIGN: a TYPE with a domain fills, `1` is an `Int64`.
    assert_eq!(crate::common::one_definite_int(&mut kb, "shed7nodomain.good"), Some(1));
}

/// THE TYPED HEAD INTERNS NOTHING PER FIRING (code review, 2026-09-25). The bound the sweep
/// splices into the clause — `List[T = ?t]` for `?w: List`, the sort's own `T` for
/// `el(?x: T)`, the shared `?t` of a tie — is De Bruijn-closed against the rule's frame, and
/// opening the clause opened it with the interning `term_from_debruijn`. A fresh variable
/// never deduplicates, so every firing interned the variable and each node above it, for
/// ever. It is opened off the store now, as an answer link is (WI-20260905-N20EZ).
///
/// Each typed rule is measured against its UNTYPED twin, so the query's own cost — its fresh
/// variable and its goal term — cancels: a typed head may cost what its twin costs and no more.
///
/// FAILS WHEN BACKED OUT (the splice opened by `term_from_debruijn` again), MEASURED: `typed`
/// 4 terms a query against its twin's 2, `elRed` / `elNil` / `elInts` 3 against 2, `tieq` 4
/// against 2 — and over the whole `anthill-core` crate this row alone. `elNil` was measured on the
/// bare `Wrap.el([])`, refused at load since WI-20261216-N0XG2; it and its twin write the element
/// in the bracket now, and are not measured again under this back-out. `typed`'s count was
/// measured on the bare `typed(?r)`. Since 077 S3.5c its query writes the element's type, and is
/// not measured again under this back-out; the other shapes are asked as they were measured.
/// (`tie`'s body was `?x <=> [1], ?r <=> [2]` until 060.1 §9 item 3 quantified the tie's `?t`,
/// which a body may not fix; the citation `tie([1], [2])` fixes it.) The σ half of the
/// change (a spliced spine read on every carrier) is driven by
/// `wi_tcsgt_structural_bracket_entry_test::an_entry_under_a_rules_let_and_if_is_the_type`. A goal ARGUMENT holding a fresh variable (`same([?h], [red()])`) still interns
/// when the head is matched, typed or not — the clause-head path, not the typed head — so no
/// shape here passes one.
#[test]
fn a_typed_head_interns_nothing_per_firing() {
    const GROWTH: &str = r#"
namespace shed7growth
  import anthill.prelude.{List, Int64}

  sort Colour
    entity red
    entity green
  end

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
    rule elU(?x) :- true
  end

  rule typed(?w: List) :- ?w <=> []
  rule typedU(?w) :- ?w <=> []
  rule elRed(1)   :- Wrap.el(red())
  rule elRedU(1)  :- Wrap.elU(red())
  rule elNil(1)   :- Wrap[T = List[T = Int64]].el([])
  rule elNilU(1)  :- Wrap[T = List[T = Int64]].elU([])
  rule elInts(1)  :- Wrap.el([1, 2])
  rule elIntsU(1) :- Wrap.elU([1, 2])
  rule tie(?x: List[T = ?t], ?r: List[T = ?t]) :- true
  rule tieU(?x, ?r) :- true
  rule tieq(1)  :- tie([1], [2])
  rule tieqU(1) :- tieU([1], [2])
end
"#;
    let mut kb = crate::common::load_kb_with(GROWTH);
    // Interned over four queries once the first query has interned the shared vocabulary —
    // the TOTAL, so a leak of less than one term a query is not rounded away.
    let mut per_query = |kb: &mut anthill_core::kb::KnowledgeBase, rule: &str| {
        let qn = format!("shed7growth.{rule}");
        let rows = crate::common::shown_rows(kb, &qn);
        assert_eq!(rows.len(), 1, "`{rule}`: one row, {rows:?}");
        assert!(rows[0].1, "`{rule}`: the row is definite");
        let before = kb.term_store_len();
        for _ in 0..4 {
            crate::common::shown_rows(kb, &qn);
        }
        kb.term_store_len() - before
    };
    // `typed`'s column leaves its element to the citation, so its query writes it (077 S3.5c), and
    // its twin's query is written the same way, so the query's own cost still cancels.
    let mut per_pattern = |kb: &mut anthill_core::kb::KnowledgeBase, rule: &str| {
        let pattern = format!("shed7growth.{rule}(?r: anthill.prelude.List[T = anthill.prelude.Int64])");
        let rows = crate::common::shown_pattern_rows(kb, &pattern);
        assert_eq!(rows.len(), 1, "`{rule}`: one row, {rows:?}");
        assert!(rows[0].1, "`{rule}`: the row is definite");
        let before = kb.term_store_len();
        for _ in 0..4 {
            crate::common::shown_pattern_rows(kb, &pattern);
        }
        kb.term_store_len() - before
    };
    let t = per_pattern(&mut kb, "typed");
    let u = per_pattern(&mut kb, "typedU");
    assert_eq!(t, u, "`typed` interns {t} terms over four queries, its untyped twin `typedU` {u}");
    for (typed, untyped) in [
        ("elRed", "elRedU"),
        ("elNil", "elNilU"),
        ("elInts", "elIntsU"),
        ("tieq", "tieqU"),
    ] {
        let t = per_query(&mut kb, typed);
        let u = per_query(&mut kb, untyped);
        assert_eq!(t, u, "`{typed}` interns {t} terms over four queries, its untyped twin `{untyped}` {u}");
    }
}

/// THE PARAMETER FORM OF A TYPE-VARIABLE BOUND IS THE SIGIL FORM. `x: C` in `sort S[C]` named
/// `C` bare, and the loader's bare-name arm made it a SORT REFERENCE where the sigil spelling
/// `?x: C` lowers it, through the type door, to the parameter's variable. The generated goal
/// then checked the value against `C` itself — a sort no value has — and never against the
/// caller's type: `S[C = Bit].par` floundered on `domain(?_, C)` where `S[C = Bit].sig`
/// answers 2.
///
/// FAILS WHEN BACKED OUT (the bare arm's `type_param_var` removed), MEASURED: `par` raises
/// `relation_floundered`; `sig` passes either way, by design (the sigil form never took that
/// arm).
///
/// A BODY THAT MAKES `C` A LIST IS REFUSED AT LOAD (068-implementation §6.2, decision 3): the
/// clause holds at every `C`, and `vs <=> [?p, ?q, ?r]` says `vs` is a `List`. The solver
/// written once over its collection, `Sat[C = List[T = Bit]].model`, answered tiny-sat's 2
/// through this form before; `S.parPattern`, `Sat.model` and `Sat.unsat` are each refused,
/// naming the parameter. The repair builds `vs` as a `C` from the list
/// (WI-20260925-SHED7's step 3, `PersistentCollection.fromList`, which the stdlib does not
/// have yet — `Builds` stands in), and it answers: a call with no argument at its carrier
/// parameter reads the instance the sort's `requires` states, at what the citation fixes `C`
/// to (WI-20261013-RYDNV). `Sat[C = List[T = Bit]].model` has tiny-sat's 2 models; given
/// `[t, t, f]` it holds once, given `[t, t, t]` never. It floundered, the call's dictionary
/// read by nothing. FAILS with the call left without its condition (`dispatch_to_the_clause`
/// stamping no `SortRequires`): `model` raises `relation_floundered`.
#[test]
fn the_parameter_form_of_a_type_variable_bound_is_the_sigil_form() {
    const PARAM: &str = r#"
namespace shed7param
  import anthill.prelude.{List, Int64, Error}

  sort Bit
    entity t
    entity f
  end
  fact neg(t(), f())
  fact neg(f(), t())
  rule or2(?a, ?)  :- ?a <=> t()
  rule or2(?a, ?b) :- ?a <=> f(), ?b <=> t()

  sort S[C]
    rule sig(?x: C) :- true
    rule par(x: C) :- true
  end

  sort Driver
    operation sig() -> Int64 effects {Error} = S[C = Bit].sig.takeN(5).length()
    operation par() -> Int64 effects {Error} = S[C = Bit].par.takeN(5).length()
  end
end
"#;
    let mut interp = crate::common::interp_for(PARAM);
    for (entry, want) in [("sig", 2), ("par", 2)] {
        match interp.call(&format!("shed7param.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
            Ok(Value::Int(n)) => assert_eq!(n, want, "`{entry}`"),
            other => panic!("`{entry}`: expected {want}, got {other:?}"),
        }
    }
    let with = |sorts: &str| PARAM.replace("  sort Driver\n", &format!("{sorts}  sort Driver\n"));
    let errs = crate::common::load_errors_of(&with(
        "  sort P[C]\n    rule parPattern(x: C) :- x <=> [?y]\n  end\n\
         \x20 sort Sat[C]\n    rule model(vs: C)\n      :- vs <=> [?p, ?q, ?r],\n         \
         neg(?p, ?np), neg(?q, ?nq), neg(?r, ?nr),\n         \
         or2(?p, ?nq), or2(?q, ?r), or2(?np, ?nr)\n    \
         rule unsat(vs: C)\n      :- vs <=> [?p, ?q, ?r], neg(?p, ?np), or2(?p, ?p), or2(?np, ?np)\n  end\n",
    ));
    assert!(
        errs.len() == 3
            && errs[0].contains("type mismatch in P.C (sort-parameter): expected C, got List[T = ?_]")
            && errs[1].contains("type mismatch in Sat.C (sort-parameter): expected C, got List[T = Bit]")
            && errs[2].contains("type mismatch in Sat.C (sort-parameter): expected C, got List[T = Bit]"),
        "{errs:#?}"
    );
    let repaired = with(
        "  sort Builds\n    sort C = ?\n    operation fromList(l: List[T = Bit]) -> C\n  end\n  \
         sort ListBuilds\n    provides Builds[C = List[T = Bit]]\n    \
         operation fromList(l: List[T = Bit]) -> List[T = Bit] = l\n  end\n  \
         sort Sat[C]\n    requires Builds[C = C]\n    rule model(vs: C)\n      \
         :- vs <=> Builds.fromList([?p, ?q, ?r]),\n         \
         neg(?p, ?np), neg(?q, ?nq), neg(?r, ?nr),\n         \
         or2(?p, ?nq), or2(?q, ?r), or2(?np, ?nr)\n  end\n",
    )
    .replace(
        "  end\nend\n",
        "    operation model() -> Int64 effects {Error} = Sat[C = List[T = Bit]].model.takeN(100).length()\n    \
         operation given() -> Int64 effects {Error} = \
         Sat[C = List[T = Bit]].model([t(), t(), f()]).takeN(5).length()\n    \
         operation refuted() -> Int64 effects {Error} = \
         Sat[C = List[T = Bit]].model([t(), t(), t()]).takeN(5).length()\n  end\nend\n",
    );
    let mut interp = crate::common::interp_for(&repaired);
    for (entry, want) in [("model", 2), ("given", 1), ("refuted", 0)] {
        match interp.call(&format!("shed7param.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
            Ok(Value::Int(n)) => assert_eq!(n, want, "`{entry}`"),
            other => panic!("`{entry}`: expected {want}, got {other:?}"),
        }
    }
}
