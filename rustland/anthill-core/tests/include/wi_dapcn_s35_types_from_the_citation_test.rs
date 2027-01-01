//! WI-20261127-DAPCN with WI-20261127-V69PS — 077 S3.5a: A CLAUSE TAKES ITS TYPES FROM WHAT ITS
//! CITATION PASSED (proposal 060.1 §9 items 5 and 6; `docs/design/077-s3-domains-by-head-and-typed-facts.md`,
//! "S3.5 — measured" and the build sections after it).
//!
//! Each type variable of a typed column's bound has a `SortDomain` parameter read in its clause
//! (S3.3), and each citation passes it. When the clause opens, the variable is bound to the type
//! that dictionary names: a part it names no type for stays a fresh variable, and a type passed
//! itself (one with no domain) is bound as itself. (A citation whose argument is at every instance
//! of a variable is refused at load, WI-20261216-N0XG2: it passed an absence, which bound
//! nothing.) The guard in front of the
//! body, the check and the fill then find the variable bound, and check the value against it:
//! none reads the type off the value.
//!
//! A column under a guard other than `SortDomain` is no exception any more (decided 2026-12-06):
//! its `SortDomain` is implicit beside the guard's requirement, a citation passes both, and the
//! column fills as any typed column does.
//!
//! Each pin of a type off a value was counted, as each fill that read one was (S3.3), and each row
//! here asserted none. 077 S3.5e deleted the pins and the reads, and the counters with them (the
//! design doc's "S3.5e — built"): the rows assert their answers.
//!
//! BACK-OUTS, measured over `wi_tests` (2026-12-06; one build, a switch per mechanism, removed
//! after). Each fails the rows it names and no other row of the binary. The control passed under
//! each, by design. Since 077 S3.5d the control's program is refused at load: no program passes
//! nothing, and the counters' mover is that refusal backed out (the design doc's "S3.5d — built").
//!
//!   * [G] a guarded column keeps its conformance check and gets no parameter read (S3.3's
//!     taken by default 2): the guarded fill and the guarded binding. Outside this file, the three
//!     rows rewritten for the layout: wi1045's two (`sigma_dictionary`) and p7vp4's
//!     `a_body_less_operand_is_the_clauses_condition`.
//!   * [B] the clause binds no variable from its dictionary at the opening: the guarded binding,
//!     the refutation, the tuple and the type itself, each by its pins.
//!   * [T] a tuple's dictionary names no components: the tuple, by its pins.
//!
//! S3.5b — THE ROUTES S3.3 LEFT. A goal's citation passes each typed column of its callee the
//! `SortDomain` at the type its clause's typing puts the column at. The typing writes those types
//! on the goal (`typing::goal_column_types`), and the routing meets the callee's bounds with them.
//! Before, the route read the shapes of the goal's arguments, and passed nothing for an open
//! compound, a tuple written in the goal, a compound at the caller's variable, or a variable bound
//! to a value at every instance. An operation's citation at a type with no domain passes the type
//! itself, as a rule goal's does (s33's no-domain row).
//!
//! BACK-OUTS, measured over `wi_tests` (2026-12-06; one build, a switch per mechanism, removed
//! after; 10 632 rows pass with none). Each fails the rows it names and no other row of the
//! binary.
//!
//!   * [S] the routing reads no column types, every goal by its arguments' shapes: the open
//!     compound, the tuple, the compound at the caller's variable and the every-instance
//!     variable, each by its pins and reads.
//!   * [P] an operation's citation passes nothing at a type with no domain: s33's
//!     `an_operations_ground_part_with_no_domain_passes_the_type_itself`, by its count.
//!   * [Q] the typed variables' check of a query writes its goals' fact keys and column types
//!     again, which clears them: the typed query row, by its count of clauses matched by type.

const PROGRAM: &str = r#"
namespace s35a
  import anthill.prelude.{List, Int64, String, Result, Error}
  import anthill.prelude.Result.{ok}

  sort Colour
    entity red
    entity green
    entity blue
    provides Marker[T = Colour]
    operation tag(x: Colour) -> Int64 = 3
  end

  -- A requirement other than `SortDomain`, at a column's own variable.
  sort Marker
    sort T = ?
    operation tag(x: T) -> Int64
  end

  -- A guarded column the body binds: cited at `Int64` and at `Colour`.
  rule tagged[A](?x: A, ?t: Int64) :- Marker[T = A], Marker.tag(?x, ?t)
  rule viaInt(?t: Int64) :- tagged(1, ?t)
  rule viaColour(?t: Int64) :- tagged(red, ?t)

  -- A guarded column the body leaves open: it fills through its own `SortDomain`.
  rule anyOf[A](?x: A) :- Marker[T = A], true
  rule colours(?x: Colour) :- anyOf[A = Colour](?x)

  -- A value of another type reaches a clause cited at a type: `src` is an untyped whole column
  -- (S3.4's taken by default 7), so the clause opens on all three facts.
  fact src(1)
  fact src(red)
  fact src("a")
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- anthill.reflect.SortDomain[T], src(?x)
  end
  rule atInt(?x: Int64) :- Wrap[T = Int64].el(?x)

  -- A variable cited at a tuple, by a column typed at it. (A tuple written in the goal,
  -- `anyP((red, blue))`, routes nothing yet: S3.5b's kind 4.)
  rule anyP[P](?p: P) :- true
  rule viaPair(?p: (Colour, Colour)) :- anyP(?p)

  -- A type with no domain, passed itself: `?t` at `Bag`.
  sort Bag
    entity bag(items: List)
  end
  rule n4(?r: Result[T = ?t, E = String]) :- true
  rule viaBag(1) :- n4(ok(value: bag(items: [1])))
end

namespace anthill.prelude.Int64
  import s35a.Marker
  provides Marker[T = Int64]
  operation tag(x: Int64) -> Int64 = 1
end
"#;

/// The rendered answers of the unary relation `qn`, each with whether it is definite.
fn answers(kb: &mut anthill_core::kb::KnowledgeBase, qn: &str) -> Vec<(String, bool)> {
    crate::common::shown_rows(kb, qn)
}

fn definite(shown: &[&str]) -> Vec<(String, bool)> {
    shown.iter().map(|s| (s.to_string(), true)).collect()
}

/// A GUARDED COLUMN FILLS THROUGH ITS OWN `SortDomain`. `anyOf[A](?x: A) :- Marker[T = A], true`
/// leaves `?x` open, and `anyOf[A = Colour](?x)` passes `Colour`'s `SortDomain` beside its
/// `Marker`: the column's fill generates the three colours. Before S3.5 the guard kept the column
/// to its conformance check, which cannot generate: one undecided answer. Fails under [G]. And
/// under 077 S3b.5's [E]: `colours`' `?x` is a check-only column at `Colour`, and taken as
/// evidence for `anyOf`'s column, which fills, it answers one conditional `?_`.
#[test]
fn a_guarded_column_fills_through_its_sort_domain() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let rows = answers(&mut kb, "s35a.colours");
    assert_eq!(rows, definite(&["red", "green", "blue"]), "the three colours, each definite");
}

/// A GUARDED CLAUSE BINDS ITS TYPE FROM THE DICTIONARY IT WAS PASSED. `tagged(1, ?t)` and
/// `tagged(red, ?t)` pass `Int64`'s and `Colour`'s `SortDomain`, built at load; `tagged`'s `A` is
/// bound to the type each names when the clause opens, and `Marker.tag` answers through the guard
/// (`1`, `3`). Before S3.5 the citation passed the guard's dictionary alone, and the column's check
/// pinned `A` off `1` and off `red`. Fails under [G] (no read: the check pins) and [B] (the read
/// passed, `A` not bound from it: the guard pins).
#[test]
fn a_guarded_clause_binds_its_type_from_what_it_was_passed() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    for (qn, want) in [("s35a.viaInt", "1"), ("s35a.viaColour", "3")] {
        let rows = answers(&mut kb, qn);
        assert_eq!(rows, definite(&[want]), "{qn}");
    }
}

/// A VALUE OF ANOTHER TYPE IS REFUTED AT THE GUARD. `Wrap[T = Int64].el(?x)` opens
/// `el(?x: T) :- src(?x)` on `1`, `red` and `"a"`. `T` is `Int64` from the clause's opening, so
/// the column refutes `red` and `"a"` against it. Before S3.5 the guard pinned `T` off each value,
/// and the fill refuted the two through `Int64`'s dictionary: the same answer, read off the
/// values. Fails under [B] (by its pins).
#[test]
fn a_value_of_another_type_is_refuted_against_the_passed_type() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let rows = answers(&mut kb, "s35a.atInt");
    assert_eq!(rows, definite(&["1"]), "the `Int64` fact alone");
}

/// A TUPLE'S DICTIONARY NAMES ITS COMPONENTS. `viaPair(?p: (Colour, Colour)) :- anyP(?p)` puts
/// `P` at `(Colour, Colour)` and passes the tuple's `SortDomain`, which bundles its components'.
/// `P` is bound to the tuple type when the clause opens, and `anyP`'s column fills the nine pairs
/// through it. Fails under [T]: the tuple named no type, `P` stayed open, and the guard pinned it
/// off each pair. Fails under [B] too: nothing was bound from what was passed.
#[test]
fn a_tuples_dictionary_names_its_components() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let rows = answers(&mut kb, "s35a.viaPair");
    assert_eq!(rows.len(), 9, "the nine pairs of colours: {rows:?}");
    assert!(rows.iter().all(|(_, definite)| *definite), "each definite: {rows:?}");
}

/// A TYPE WITH NO DOMAIN IS PASSED, AND BOUND, AS ITSELF. `n4(ok(value: bag(items: [1])))` puts
/// `n4`'s `?t` at `Bag`, whose domain is declined, and passes the type itself (077 S3.3). `?t` is
/// bound to `Bag` when the clause opens; `n4`'s head writes `E` (it was open, and passed an absence,
/// until WI-20261216-N0XG2). Fails under [B]: the guard pinned `?t` off the value.
#[test]
fn a_type_passed_itself_is_bound_as_itself() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let rows = answers(&mut kb, "s35a.viaBag");
    assert_eq!(rows, definite(&["1"]));
}

/// AN OPERATION THAT HOLDS THE GUARD'S SPEC AND NOT THE COLUMN'S DOMAIN IS REFUSED AT LOAD (077
/// S3.5d): `viaOp[A]` cites `tagged` at its own `A` holding `Marker[T = A]` alone, and the refusal
/// names the `SortDomainFill[T = A]` to add. With it, `viaOp[A = Int64](1)` answers `1`, and nothing
/// is pinned or read off the value: the citation passes `A`'s domain, which the clause binds `A`
/// to when it opens.
///
/// Until S3.5d this was THE CONTROL, passing either way BY DESIGN: `viaOp` loaded, its citation
/// passed the column nothing, and the clause read `A` off the value (counted), the control that
/// the counters the rows above hold at zero are ones a citation that passes nothing moves. No
/// program passes nothing now: the counters' mover is this refusal backed out (measured on s33's
/// `countUnheldAt`, in the design doc's "S3.5d — built"). FAILS with S3.5d's operation refusal
/// backed out: the program loads.
#[test]
fn an_operation_holding_no_sort_domain_is_refused() {
    let via_op = |requires: &str| {
        let anchor = "  rule viaBag(1) :- n4(ok(value: bag(items: [1])))\n";
        PROGRAM.replace(
            anchor,
            &format!(
                "{anchor}  sort Driver\n    \
                 operation viaOp[A](x: A) -> Int64 effects {{Error}} requires {requires} =\n      \
                 tagged(x).head.t\n    \
                 operation intOp() -> Int64 effects {{Error}} = viaOp[A = Int64](1)\n  end\n"
            ),
        )
    };
    let errs = crate::common::load_errors_of(&via_op("Marker[T = A]"));
    assert_eq!(errs.len(), 1, "{errs:?}");
    crate::common::assert_refused_naming(
        &errs,
        &[
            "`viaOp` cites `s35a.tagged` at its type parameter `A`, and holds no `SortDomainFill` there",
            "add `SortDomainFill[T = A]` to the `requires` of `viaOp`",
        ],
        "viaOp",
    );
    let src = via_op("Marker[T = A], anthill.reflect.SortDomainFill[T = A]");
    assert_eq!(crate::common::run_int64(&src, "s35a.Driver.intOp"), Ok(1));
}

// ── S3.5b — the routes S3.3 left ────────────────────────────────────────────────────────────

const ROUTES: &str = r#"
namespace s35b
  import anthill.prelude.{List, Int64, String, Result, Option}
  import anthill.prelude.Result.{ok}
  import anthill.prelude.Option.{none}

  sort Colour
    entity red
    entity green
    entity blue
  end

  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- true
  end

  -- A compound that leaves a part open, written in the goal, and the part written in the bracket.
  rule elNil(1) :- Wrap[T = List[T = Colour]].el([])
  rule elNone(1) :- Wrap[T = Option[T = Colour]].el(none())

  -- A tuple written in the goal.
  rule anyP[P](?p: P) :- true
  rule viaPair(1) :- anyP((red, blue))

  -- A compound at the caller's own variable.
  rule pickL[E](?x: List[T = E]) :- Wrap.el(?x)
  rule viaPickL(1) :- pickL([red])

  -- Relations a variable bound to a value at every instance is cited at (refused at load).
  rule lst(?l: List[T = ?e]) :- true
  rule n2(?r: Result[T = String, E = ?e]) :- true

  -- An entity's facts at two instances of `Holder`, for a typed query variable.
  sort Holder[E]
    entity holder(h: Wrap[T = E])
  end
  fact holder(h: wrap(1))
  fact holder(h: wrap(red))
end
"#;

/// [`answers`] over [`ROUTES`]: each of `qns` answers `1`, definite.
fn each_answers_one_reading_nothing(qns: &[&str]) {
    let mut kb = crate::common::load_kb_with(ROUTES);
    for qn in qns {
        let rows = answers(&mut kb, &format!("s35b.{qn}"));
        assert_eq!(rows, definite(&["1"]), "{qn}");
    }
}

/// AN OPEN COMPOUND IS REFUSED AT LOAD (WI-20261216-N0XG2), AND ITS PART WRITTEN IN THE BRACKET
/// ANSWERS. `Wrap.el([])` and `Wrap.el(none())` put `el`'s `T` at `List[T = ?]` and at `Option[T =
/// ?]`: each value is a value at every element type (060.1 §8.20), whose `SortDomain` no citation
/// can pass. Each goal is refused, naming the open part. Written in the bracket —
/// `Wrap[T = List[T = Colour]].el([])` — the part is fixed, and each answers `1`. Until N0XG2 the
/// goal passed `List`'s and `Option`'s `SortDomain` over WI-857's absence, and `T` was bound to
/// the open type when `el` opened (then failing under [S]; before S3.5b the goal passed nothing,
/// and the guard pinned `T` off the value). FAILS with N0XG2's rule-goal refusal backed out: the
/// bare goals load.
#[test]
fn an_open_compound_is_refused_at_load() {
    let bare = ROUTES
        .replace("Wrap[T = List[T = Colour]].el([])", "Wrap.el([])")
        .replace("Wrap[T = Option[T = Colour]].el(none())", "Wrap.el(none())");
    let errs = crate::common::load_errors_of(&bare);
    assert_eq!(errs.len(), 2, "{errs:?}");
    crate::common::assert_refused_naming(
        &errs,
        &["a part of `List[T = ?]`, which `el` reads", "a part of `Option[T = ?]`, which `el` reads"],
        "the two bare goals",
    );
    each_answers_one_reading_nothing(&["elNil", "elNone"]);
}

/// A TUPLE WRITTEN IN THE GOAL IS PASSED ITS TYPE. `anyP((red, blue))` puts `P` at `(Colour,
/// Colour)`, as the clause's typing types the tuple, and passes the tuple's `SortDomain`, which
/// bundles its components'. Before S3.5b the route read the argument's shape, which names no type
/// for a tuple, and passed nothing. Fails under [S].
#[test]
fn a_tuple_written_in_the_goal_is_passed_its_type() {
    each_answers_one_reading_nothing(&["viaPair"]);
}

/// A COMPOUND AT THE CALLER'S VARIABLE IS BUILT FROM THE CALLER'S DICTIONARY. In `pickL[E](?x:
/// List[T = E]) :- Wrap.el(?x)` the goal puts `el`'s `T` at `List[T = E]`, and passes `List`'s
/// `SortDomain` over `pickL`'s own read of `E`. `viaPickL` cites `pickL([red])` at `Colour`, so `T`
/// is bound to `List[T = Colour]` when `el` opens. Before S3.5b a caller's variable was passed its
/// read only where it was the whole type. Fails under [S].
#[test]
fn a_compound_at_the_callers_variable_is_built_from_its_dictionary() {
    each_answers_one_reading_nothing(&["viaPickL"]);
}

/// A VARIABLE BOUND TO A VALUE AT EVERY INSTANCE IS REFUSED AS THE VALUE IS (WI-20261216-N0XG2).
/// `?l <=> [], lst(?l)` puts `lst`'s `?e` at every element type, as `lst([])` would, and `?o <=>
/// ok(value: "s"), n2(?o)` puts `n2`'s `?e` at every error type: each goal is refused at load,
/// naming its `?e`. Until N0XG2 each passed WI-857's absence (then failing under [S]; before
/// S3.5b the route read `?l`'s and `?o`'s types off the typer's stamps on their leaves, where the
/// open slot is a variable of the clause, and passed nothing). FAILS with N0XG2's rule-goal
/// refusal backed out: the two load.
#[test]
fn a_variable_bound_to_a_value_at_every_instance_is_refused_at_load() {
    let errs = crate::common::load_errors_of(&ROUTES.replace(
        "  rule n2(?r: Result[T = String, E = ?e]) :- true\n",
        "  rule n2(?r: Result[T = String, E = ?e]) :- true\n  \
         rule viaEmpty(1) :- ?l <=> [], lst(?l)\n  \
         rule viaOk(1) :- ?o <=> ok(value: \"s\"), n2(?o)\n",
    ));
    assert_eq!(errs.len(), 2, "{errs:?}");
    crate::common::assert_refused_naming(
        &errs,
        &["at every instance of `lst`'s `?e`", "at every instance of `n2`'s `?e`"],
        "the two goals",
    );
}

/// A TYPED QUERY VARIABLE'S GOAL OVER FACTS SELECTS THEM AT ITS TYPE. `holder(?w: Wrap[T =
/// Int64])` fixes `Holder`'s `E` at `Int64` through its typed variable, and the goal is matched
/// against `wrap(1)` alone (S3.4). The variable's own check types the query a second time with
/// nothing read, and that second typing cleared the key the first one wrote: the goal was matched
/// against both facts, and the check refuted `wrap(red)` — the same answer, by another way. Fails
/// under [Q] (no clause matched by type).
#[test]
fn a_typed_query_variables_goal_selects_its_facts_at_its_type() {
    let mut kb = crate::common::load_kb_with(ROUTES);
    let goal = crate::common::query_pattern_term(
        &mut kb,
        "s35b.Holder.holder(?w: s35b.Wrap[T = anthill.prelude.Int64])",
    );
    let (solutions, stats) = kb.resolve_typed_with_stats(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    assert_eq!(solutions.len(), 1, "`wrap(1)` alone");
    assert_eq!(stats.candidates_at_type, 1, "`wrap(red)` is not matched");
}
