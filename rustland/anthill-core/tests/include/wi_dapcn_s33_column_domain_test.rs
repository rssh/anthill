//! WI-20261127-DAPCN with WI-20261127-V69PS — 077 S3.3: EVERY CITATION OF A TYPED COLUMN PASSES
//! ITS `SortDomain` (proposal 060.1 §9 items 4 and 6, 077 §4;
//! `docs/design/077-s3-domains-by-head-and-typed-facts.md`, S3.3).
//!
//! A typed column whose bound names a type variable — a declared parameter, or a slot S3.2 made
//! one — fills through the `SortDomain` of each variable. The clause holds one PARAMETER READ per
//! variable; the citation passes it; the clause builds the column's own dictionary from those at
//! load, through the carrier's provision. What the citation passes:
//!
//!   * at a CONCRETE type, the dictionary built at load;
//!   * at the CALLER's own type variable, the caller's parameter read of it (or its written
//!     `SortDomain` guard);
//!   * through a BRACKET, or from an operation holding `requires SortDomain[T = X]`, what the
//!     bracket fixes, or the operation's own;
//!   * at a variable the argument is at EVERY instance of (`[]`, `ok(value: "s")`; 060.1 §8.20),
//!     nothing: the citation is refused at load, naming the variable and the type to write
//!     (WI-20261216-N0XG2). Until then it passed WI-857's absence, which no fill read and which
//!     was refused, naming why, where one did.
//!
//! Where nothing was passed, the fill read the type off the value, and a counter counted each such
//! read; each row here counted none. Since 077 S3.5d a citation that would pass nothing is refused
//! at load (`a_citation_that_would_pass_nothing_is_refused`), and since S3.5e the read and its
//! counter are gone: a fill passed nothing reads its bound as the clause fixed it, and is a fault
//! where it is still open (the design doc's "S3.5e — built"). The rows assert their answers.
//!
//! A `SortDomain` guard no longer keeps a column to its conformance check: it is the domain the
//! column fills through. So 077's row 2 as 077 wrote it — `?w <=> [?]` with no `fill` — answers
//! the three colours, where it answered one conditional `[?_]`.
//!
//! A construction puts a variable at what its fields write, where its type leaves another
//! parameter open: `ok(value: 5)` puts `Result`'s `T` at `Int64`. S2's guards read the same type,
//! so a requirement there is built, where the goal was refused.
//!
//! WI-20261216-N0XG2 (2026-12-17) rewrote the rows that passed an absence: `n4`'s head writes
//! the `E` a construction leaves open, the every-instance arguments are given a type, and the
//! three rows about them assert the load refusal. The lists below were measured on the rows as
//! they were then; [E] and [A], the absence's, went with it.
//!
//! BACK-OUTS, measured at these rows (2026-12-04; one build, a switch per mechanism; the design
//! doc's "S3.3 — built" has the table). The type-itself row came after the switches, from the
//! review, and was measured by an edit in place under [C] and [Y]. The control (then
//! `a_fill_with_nothing_passed_reads_the_value`, refused at load since S3.5d) and
//! `an_operation_passes_the_sort_domain_it_holds` pass under every one, by design (each says why).
//!
//!   * [P] no parameter reads (the clause builds no dictionary), and [D] the run time ignoring
//!     the built one: the nine rows that pass a dictionary or an absence through a parameter read
//!     — all but the two above, row 2, S2's guard, the no-domain row and the scope row (the
//!     type-itself row was not measured under them).
//!   * [R] a goal passes no parameter read anything: the concrete type, the construction, the
//!     caller's own, the every-instance row and the absence's refusal.
//!   * [C] a goal at a concrete type passes nothing: the concrete type, the construction, the
//!     caller's own (the caller is passed nothing to pass on), and the type itself. [Y] a goal at
//!     a concrete type with no domain passes nothing, where it passed the type: the type itself.
//!   * [O] a goal passes no caller's own: the caller's own.
//!   * [E] a goal passes no absence: the construction (its `?e`), the every-instance row and the
//!     absence's refusal.
//!   * [K] the type a goal puts a variable at read only off an argument whose type is whole: the
//!     construction, and S2's guard at it (refused at load, as before).
//!   * [B] an operation's citation passes its parameter reads nothing: `mixedN`, and the
//!     no-domain row by its count. A citation that routes nothing is the goal the operation asks
//!     when it runs, routed as a query's, which passes `everyE`'s, `okRed`'s and `okFive`'s, and
//!     `Bag` itself. [B] with [R]: [P]'s nine.
//!   * [V] an operation's citation passes nothing at its own parameter: `okRed`.
//!   * [T] the operation typer's `TypeVar` mark read as a ground type: `mixedN`, `okRed`,
//!     `okFive`, and the no-domain row by its count.
//!   * [G] an operation's ground part routed as a rule goal's, the type itself where no domain is
//!     built: the no-domain row (eval refuses a type where it builds a dictionary).
//!   * [7] a `SortDomain` guard keeps the column to its check: row 2.
//!   * [A] an absence read as a dictionary: the absence's refusal (the fault names no reason).
//!   * [N] a column in a goal the query does not commit to read for the goals around it: the
//!     scope row's negand, branch and inner body. [W] a branch of `|` and a quantifier's body read
//!     as goals the query commits to: its branch and inner body. [F] a `forall`'s condition typed
//!     with its body: its three `forall`s, and S2's
//!     `a_constraint_guard_is_decided_as_its_clause_was_typed`. 077 S3.5c made [F] the reading,
//!     by the user's choice (a) (kernel-language §6.2), and rewrote those rows: the scope row's
//!     constraints now have a body that fixes nothing. The scope row says what S3.5c's own
//!     switches move.

const PROGRAM: &str = r#"
namespace s33
  import anthill.prelude.{List, Int64, String, Result, Error}
  import anthill.prelude.Result.{ok}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
    entity blue
  end

  -- A generator over its column's element domain. The element is the rule's parameter (`x.T`,
  -- S3.2): only what a citation passes for it fills the cell.
  rule pick(?x: List) :- ?x <=> [?]

  -- A concrete type at the goal: `?x` is a list of `Colour` where `pick` is cited.
  rule viaColour(?x: List[T = Colour]) :- pick(?x)

  -- The caller's own, at the caller's parameter: a slot S3.2 made one, and a declared one.
  rule pick2(?x: List) :- pick(?x)
  rule viaSlot(?x: List[T = Colour]) :- pick2(?x)
  rule pickE[E](?x: List[T = E]) :- pick(?x)
  rule viaDeclared(?x: List[T = Colour]) :- pickE(?x)

  -- 077's row 2 as 077 wrote it: a bracket, and a written `SortDomain` guard.
  rule declaredSD[A](?w: List[T = A]) :- SortDomain[T = A], ?w <=> [?]
  rule row2(?w: List[Colour]) :- declaredSD[A = Colour](?w)

  -- An argument at every instance of a slot: `ok(value: "s")` is a `Result` of every `E`. The
  -- citation `n2(ok(value: "s"))` is refused at load (WI-20261216-N0XG2), and the argument
  -- given a type fixes `?e`: through a relation's typed column, or the clause's own head.
  rule n2(?r: Result[T = String, E = ?e]) :- true
  rule okS(?o: Result[T = String, E = String]) :- ?o <=> ok(value: "s")
  rule viaN2(1) :- okS(?o), n2(?o)
  rule viaN2Head(?o: Result[T = String, E = String]) :- ?o <=> ok(value: "s"), n2(?o)

  -- Beside a column the citation routes: `?a` at `List[T = Colour]`, `?t` at the operation's own.
  -- `n4`'s head writes the `E` a construction leaves open.
  rule mixed(?a: List[T = Colour], ?r: Result[T = String, E = ?e]) :- ?a <=> [?]
  rule n4(?r: Result[T = ?t, E = String]) :- true

  -- A construction that leaves a parameter open: `ok(value: 5)` is at `Result[T = Int64, E = ?]`.
  rule viaN4Five(1) :- n4(ok(value: 5))

  -- A sort with no domain: its field names a parameterised sort with no type arguments, which
  -- has no element domain to fill, so its derived domain is declined.
  sort Bag
    entity bag(items: List)
  end

  -- A concrete type with no domain: `?t` at `Bag`.
  rule viaBag(1) :- n4(ok(value: bag(items: [1])))

  -- An operation holding `SortDomain` at its own parameter, citing a sort's rule there.
  sort Gen[T]
    rule cell(?x: List[T = T]) :- ?x <=> [?]
  end
  sort Driver
    operation countAt[X]() -> Int64 effects {Error} requires SortDomain[T = X] =
      Gen[T = X].cell.takeN(9).length()
    operation colours() -> Int64 effects {Error} = countAt[X = Colour]()
    operation everyE() -> Int64 effects {Error} =
      let r: Result[T = String, E = String] = ok(value: "s")
      n2(r).takeN(9).length()
    operation mixedN() -> Int64 effects {Error} =
      let r: Result[T = String, E = String] = ok(value: "s")
      mixed([red], r).takeN(9).length()
    operation okAt[X](v: X) -> Int64 effects {Error} requires SortDomain[T = X] =
      n4(ok(value: v)).takeN(9).length()
    operation okRed() -> Int64 effects {Error} = okAt[X = Colour](red)
    operation okFive() -> Int64 effects {Error} = n4(ok(value: 5)).takeN(9).length()
    operation okBag() -> Int64 effects {Error} = n4(ok(value: bag(items: [1]))).takeN(9).length()
  end
end
"#;

/// The rendered answers of the unary relation `qn`, each with whether it is definite.
fn answers(kb: &mut anthill_core::kb::KnowledgeBase, qn: &str) -> Vec<(String, bool)> {
    crate::common::shown_rows(kb, qn)
}

fn colours() -> Vec<(String, bool)> {
    ["[red]", "[green]", "[blue]"].iter().map(|s| (s.to_string(), true)).collect()
}

/// A CITATION THAT WOULD PASS NOTHING IS REFUSED AT LOAD (077 S3.5d; 060.1 §8.23, §9 item 5).
/// `countUnheldAt[X]` cites `Gen[T = X].cell` at its own type parameter, and holds no `SortDomain`
/// there: refused, naming the line to write. With it, `countAt` answers the three colours
/// ([`an_operation_passes_the_sort_domain_it_holds`]). A goal asked with no citation is typed
/// where it is asked, as a written query is (077 S3.5c): the bare `pick(?r)` fixes no element
/// type, and is refused before anything runs.
///
/// Until S3.5d this was THE INSTRUMENT'S CONTROL, passing either way BY DESIGN: `countUnheldAt`
/// loaded, its citation passed the cell nothing, and the cell's fill read the element's type off
/// the value (counted), and could not generate it. Until S3.5c the mover was the bare `pick(?r)`,
/// a goal no load routed. No program passes nothing now, so the rows below hold the counter at
/// zero with no row of the suite moving it: its mover is this refusal backed out, measured in the
/// design doc's "S3.5d — built". FAILS with S3.5d's operation refusal backed out: the program
/// loads.
#[test]
fn a_citation_that_would_pass_nothing_is_refused() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let refused = crate::common::try_query_unary(&mut kb, "s33.pick")
        .expect_err("a bare `pick(?r)` fixes no element type");
    assert!(refused.to_string().contains("nothing fixes its `T`"), "{refused}");
    let unheld = PROGRAM.replace(
        "    operation okBag()",
        "    operation countUnheldAt[X]() -> Int64 effects {Error} = Gen[T = X].cell.takeN(9).length()\n    \
         operation okBag()",
    );
    let errs = crate::common::load_errors_of(&unheld);
    assert_eq!(errs.len(), 1, "{errs:?}");
    crate::common::assert_refused_naming(
        &errs,
        &[
            "`countUnheldAt` cites `s33.Gen.cell` at its type parameter `X`, and holds no `SortDomainFill` there",
            "write `requires SortDomainFill[T = X]` on `countUnheldAt`",
        ],
        "countUnheldAt",
    );
}

/// A CONCRETE TYPE AT THE GOAL. `viaColour`'s `pick(?x)` puts `pick`'s element at `Colour`, and
/// passes `Colour`'s dictionary, built at load: `pick`'s fill generates the three colours through
/// it, and reads nothing off the value. Before S3.3 the goal passed nothing at that column (S1's
/// gap: a rule-body goal routed a typed column by a bracket alone), and `pick`'s fill waited on the
/// cell, read its type off the value once the caller's own fill had bound it, and counted. Fails
/// under [P], [D], [R], [C].
#[test]
fn a_concrete_type_at_a_goal_passes_its_dictionary() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let rows = answers(&mut kb, "s33.viaColour");
    assert_eq!(rows, colours(), "the three colours, each definite");
}

/// THE CALLER'S OWN, AT THE CALLER'S PARAMETER. `pick2(?x)` and `pickE(?x)` cite `pick` at their
/// own element type — a slot S3.2 made a parameter, and a declared `[E]` — and pass the dictionary
/// their own citation passed them: `Colour`'s, two goals down. Fails under [P], [D], [R], [C],
/// [O].
#[test]
fn the_callers_own_dictionary_at_its_parameter() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    for qn in ["s33.viaSlot", "s33.viaDeclared"] {
        let rows = answers(&mut kb, qn);
        assert_eq!(rows, colours(), "{qn}: the three colours, each definite");
    }
}

/// 077'S ROW 2 AS 077 WROTE IT. `declaredSD[A = Colour](?w)`'s bracket fixes `A`, and the column
/// `?w: List[T = A]` fills through the dictionary the bracket passes: `?w <=> [?]` answers the three
/// colours. Before S3.3 the written `SortDomain[T = A]` guard kept the column to its conformance
/// check, which cannot generate: one conditional `[?_]`, `domain([?_], List[T = Colour])` left.
/// Fails under [7] alone: the bracket routes the column's own read, as before S3.3. And under 077
/// S3b.5's [E]: `row2`'s `?w` is a check-only column at `List[T = Colour]`, and taken as evidence
/// for `declaredSD`'s column, which fills, it answers one conditional `[?_]`.
#[test]
fn a_sort_domain_guard_is_the_domain_the_column_fills_through() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let rows = answers(&mut kb, "s33.row2");
    assert_eq!(rows, colours(), "the three colours, each definite");
}

/// AN ARGUMENT AT EVERY INSTANCE OF A SLOT IS REFUSED AT LOAD (060.1 §8.20; WI-20261216-N0XG2).
/// `ok(value: "s")` fixes `n2`'s `?e` as an operation call's argument does, and holds nothing of
/// its type: no `SortDomain` can be passed for it, so the goal `n2(ok(value: "s"))` is refused,
/// naming `?e` and the repair. Given a type, the argument fixes `?e`: `viaN2` through `okS`'s
/// typed column, `viaN2Head` through its own head, each answering. Until N0XG2 the bare goal
/// passed WI-857's absence for `?e`, which no fill read (then failing under [P], [D], [R], [E]).
/// FAILS with N0XG2's rule-goal refusal backed out: the bare goal loads.
#[test]
fn an_argument_at_every_instance_is_refused_at_load() {
    let bare = PROGRAM.replace("  rule viaN2(1) :- okS(?o), n2(?o)\n", "  rule viaN2(1) :- n2(ok(value: \"s\"))\n");
    let errs = crate::common::load_errors_of(&bare);
    assert_eq!(errs.len(), 1, "{errs:?}");
    crate::common::assert_refused_naming(
        &errs,
        &["at every instance of `n2`'s `?e`", "give the argument a type"],
        "the bare `n2(ok(value: \"s\"))`",
    );
    let mut kb = crate::common::load_kb_with(PROGRAM);
    assert_eq!(answers(&mut kb, "s33.viaN2"), vec![("1".to_string(), true)], "through `okS`'s column");
    assert_eq!(
        answers(&mut kb, "s33.viaN2Head"),
        vec![("ok(value: \"s\")".to_string(), true)],
        "through the clause's own head",
    );
}

/// A CONSTRUCTION THAT LEAVES A PARAMETER OPEN FIXES THE ONES ITS FIELDS WRITE. `ok(value: 5)` is
/// at `Result[T = Int64, E = ?]`: `viaN4Five`'s goal `n4(ok(value: 5))` puts `n4`'s `?t` at `Int64`
/// and passes `Int64`'s dictionary, beside `String`'s for the `E` `n4`'s head writes; a typed query
/// of the same goal does too. The type a goal puts a variable at was read only off an argument
/// whose type is whole, so the goal put `?t` at nothing, and the fill read the type off the value.
/// Fails under [P], [D], [R], [C], and [K] (and under [E] while `n4`'s `E` was open, before
/// WI-20261216-N0XG2).
///
/// Fails under 077 S3.5c's [X] (`KB.execute` runs its query untyped); the design doc's "S3.5c —
/// built" has the table.
#[test]
fn a_construction_that_leaves_a_parameter_open_fixes_the_ones_it_writes() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let rows = answers(&mut kb, "s33.viaN4Five");
    assert_eq!(rows, vec![("1".to_string(), true)], "`n4` holds of `ok(value: 5)`");
    let rows = executed(&mut kb, &["?x <=> 1", "s33.n4(anthill.prelude.Result.ok(value: 5))"]).expect("typed");
    assert_eq!(rows, vec![("1".to_string(), true)], "the query's `n4` holds of `ok(value: 5)`");
}

/// A CONCRETE TYPE WITH NO DOMAIN PASSES THE TYPE ITSELF. `viaBag`'s goal
/// `n4(ok(value: bag(items: [1])))` puts `n4`'s `?t` at `Bag`, whose derived domain is declined:
/// there is no dictionary to build, and the goal passes `Bag`, which the fill reads as its
/// conformance check, as a dictionary built from the type when the goal runs does. No fill reads
/// a type off the value. Fails with the type not passed (the goal passes nothing, and the fill
/// reads the value: one read) and with a goal at a concrete type passing nothing ([C]); measured
/// 2026-12-04, each by an edit in place.
#[test]
fn a_concrete_type_with_no_domain_passes_the_type_itself() {
    let mut kb = crate::common::load_kb_with(PROGRAM);
    let rows = answers(&mut kb, "s33.viaBag");
    assert_eq!(rows, vec![("1".to_string(), true)], "`n4` holds of `ok(value: bag(items: [1]))`");
}

/// S2'S GUARD AT SUCH A CONSTRUCTION. A requirement at a parameter a construction writes is built
/// there, as the bracket builds it: `eqAt(ok(value: 5))` builds `PartialEq[T = Int64]` for `eqAt`'s
/// `A`, and answers as `eqAt[A = Int64](ok(value: 5))` does. It was refused at load ("the goal puts
/// it at a type nothing fixes"), with the column's `E = String` written. Both answer
/// conditionally, as the bracketed goal did before S3.3 (measured at fc1086bc8): the guarded column
/// keeps its conformance check, which waits on the `E` the value leaves open — not S3.3's (the
/// design doc's "Found building it"). Fails under [K] alone: the load is refused, as before.
#[test]
fn a_requirement_at_a_parameter_a_construction_writes_is_built_there() {
    let src = r#"
namespace s33eq
  import anthill.prelude.{Int64, String, Result, PartialEq}
  import anthill.prelude.Result.{ok}
  rule eqAt[A](?r: Result[T = A, E = String]) :- PartialEq[T = A]
  rule viaEq(1) :- eqAt(ok(value: 5))
  rule viaEqBracket(1) :- eqAt[A = Int64](ok(value: 5))
end
"#;
    let mut kb = crate::common::load_kb_with(src);
    let written = crate::common::shown_rows(&mut kb, "s33eq.viaEq");
    let values: Vec<&str> = written.iter().map(|(r, _)| r.as_str()).collect();
    assert_eq!(values, ["1"], "`eqAt` holds of `ok(value: 5)`");
    assert_eq!(written, crate::common::shown_rows(&mut kb, "s33eq.viaEqBracket"), "as its bracketed twin answers");
}

/// A VALUE AT EVERY INSTANCE OF A WRITTEN DOMAIN'S PARAMETER IS REFUSED AT LOAD (WI-20261216-N0XG2).
/// `box` is a `Box` of every `T`, and `nb`'s column `?b: Box` reads the `SortDomain` of `b.T`,
/// which no citation of `nb(box)` can pass: the goal is refused at load, naming `b.T`, though the
/// written domain's `fill` is the only reader of it and nothing has run. Until N0XG2 the citation
/// passed an absence for `T`, and the search recorded a fault where the `fill` read it, naming why
/// (then failing under [P], [D], [R], [E], [A]). FAILS with N0XG2's rule-goal refusal backed out:
/// the program loads.
#[test]
fn a_value_at_every_instance_of_a_written_domain_is_refused_at_load() {
    let src = r#"
namespace s33abs
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Box[T]
    entity box
    provides SortDomainFill[T = Box[T = T]] :- SortDomainFill[T = T] where
      rule fill(?x) :- ?x <=> box, SortDomainFill[T = T].fill(?y)
    end
  end
  rule nb(?b: Box) :- true
  rule viaNb(1) :- nb(box)
end
"#;
    let errs = crate::common::load_errors_of(src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    crate::common::assert_refused_naming(&errs, &["at every instance of `nb`'s `b.T`"], "`nb(box)`");
}

/// Call the operation `qn` of `PROGRAM`: its value.
fn call(qn: &str) -> Result<anthill_core::eval::Value, String> {
    let mut interp = crate::common::interp_for(PROGRAM);
    interp
        .call(qn, &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value)
        .map_err(|e| format!("{e:?}"))
}

/// AN OPERATION HOLDING `SortDomain` AT ITS OWN PARAMETER. `countAt[X]` cites `Gen[T = X].cell`, and
/// passes the `SortDomain[T = X]` it holds for the element: three colours at `X = Colour`. Passes
/// with S3.3 backed out, BY DESIGN: the column's own read was routed from the operation's
/// `requires` before (WI-20260925-SHED7), and the parameter read is passed the same dictionary.
/// The row is the guard that S3.3 left that source as it was.
#[test]
fn an_operation_passes_the_sort_domain_it_holds() {
    let n = call("s33.Driver.colours");
    assert!(
        matches!(n, Ok(anthill_core::eval::Value::Int(3))),
        "the three colours, through the operation's own dictionary: got {n:?}",
    );
}

/// The `PROGRAM` with `operation`'s `let`-typed argument `r` written bare, as `ok(value: "s")`, in
/// its citation, which `call` begins up to the argument (`mixed([red], `).
fn with_bare_argument(operation: &str, call: &str) -> String {
    let typed = format!(
        "    operation {operation}() -> Int64 effects {{Error}} =\n      \
         let r: Result[T = String, E = String] = ok(value: \"s\")\n      {call}r)"
    );
    assert!(PROGRAM.contains(&typed), "`{operation}` is written with its `let`");
    PROGRAM.replace(
        &typed,
        &format!("    operation {operation}() -> Int64 effects {{Error}} =\n      {call}ok(value: \"s\"))"),
    )
}

/// AN OPERATION'S CITATION AT EVERY INSTANCE IS REFUSED AT LOAD (060.1 §8.20; WI-20261216-N0XG2).
/// `n2(ok(value: "s"))` in an operation's body leaves `n2`'s `?e` at every error type, as the
/// rule-body goal does, and is refused at load, naming `?e` and the `let` to write. With the
/// argument's type written by a `let`, the citation passes `String`'s dictionary: one answer.
/// Until N0XG2 the bare citation passed the absence for `?e` (then failing under [P], [D], and [B]
/// with [R]). FAILS with N0XG2's operation-body refusal backed out: the bare citation loads.
#[test]
fn an_operations_citation_at_every_instance_is_refused_at_load() {
    let errs = crate::common::load_errors_of(&with_bare_argument("everyE", "n2("));
    assert_eq!(errs.len(), 1, "{errs:?}");
    crate::common::assert_refused_naming(
        &errs,
        &["at every instance of `n2`'s `?e`", "with a `let` that writes it"],
        "the bare `n2(ok(value: \"s\"))`",
    );
    let n = call("s33.Driver.everyE");
    assert!(
        matches!(n, Ok(anthill_core::eval::Value::Int(1))),
        "`n2` holds of `ok(value: \"s\")` at `E = String`: got {n:?}",
    );
}

/// AN OPERATION'S ROUTES ARE ALL ITS CALLEE IS PASSED, AND ONE IT CANNOT PASS REFUSES THE CITATION.
/// `mixed([red], ok(value: "s"))` routes the column `?a`; the operation's typer writes
/// `ok(value: "s")`'s open `E` as its mark for a type it could not infer (`TypeVar`), which the
/// citation reads as the open variable it is: `mixed`'s `?e`, at every instance, refused at load
/// (WI-20261216-N0XG2), once, and not for `?a`. With the argument's type written by a `let`, both
/// columns are routed: one answer. Until N0XG2 the bare citation passed the absence for `?e`
/// beside `?a`'s route (then failing under [P], [D], [B], [T]). FAILS with N0XG2's
/// operation-body refusal backed out: the bare citation loads.
#[test]
fn an_operations_citation_beside_a_routed_column_is_refused_for_the_open_one() {
    let errs = crate::common::load_errors_of(&with_bare_argument("mixedN", "mixed([red], "));
    assert_eq!(errs.len(), 1, "{errs:?}");
    crate::common::assert_refused_naming(&errs, &["at every instance of `mixed`'s `?e`"], "the bare `mixed`");
    let n = call("s33.Driver.mixedN");
    assert!(
        matches!(n, Ok(anthill_core::eval::Value::Int(1))),
        "`mixed` holds of `[red]` and `ok(value: \"s\")`: got {n:?}",
    );
}

/// THE OPERATION'S OWN, AT ITS PARAMETER. `n4(ok(value: v))` in `okAt[X]` puts `n4`'s `?t` at the
/// operation's `X`, whose `SortDomain` the operation holds, and `n4`'s head writes `E`. Each
/// parameter's read is what fills the column: `X`'s from the operation's frame, `E`'s `String`'s.
/// At `X = Colour`, `red` is checked through `Colour`'s domain, and nothing is read off the value.
/// Until WI-20261216-N0XG2 `n4`'s `E` was open, `?e` at every instance, and its read passed an
/// absence.
///
/// FOUND by the [B] back-out (the citation's parameter routes off): the goal the operation asks at
/// run time was routed instead, and its every-instance test read `ok(value: red)` — a value with
/// no variable in it — as at every instance of `T` too, so the fill raised the absence for a value
/// that holds a `Colour`. The test reads the argument's TYPE now, and a value spliced in at run
/// time, which nothing at the goal types, is at no instance it can name.
///
/// Fails under [P], [D], [V], [T], and [B] with [R] (measured while `E` was open). Under [B] alone
/// the citation routes nothing, and the goal the operation asks when it runs is routed as a
/// query's, which reads `ok(value: red)` at `Result[T = Colour, E = ?]` and passed `Colour`'s
/// dictionary and the absence.
#[test]
fn an_operation_passes_its_own_dictionary_at_its_parameter() {
    let n = call("s33.Driver.okRed");
    assert!(
        matches!(n, Ok(anthill_core::eval::Value::Int(1))),
        "`n4` holds of `ok(value: red)`: got {n:?}",
    );
}

/// AN OPERATION'S GROUND PART PASSES ITS DICTIONARY. `n4(ok(value: 5))` puts `n4`'s `?t` at
/// `Int64`, whose domain is built at load; the citation passes it, and `String`'s for the `E`
/// `n4`'s head writes. Failed under [P], [D], [T] (the `E` the operation's typer could not infer,
/// read as a ground type, built nothing, so the citation passed nothing for it), and [B] with [R],
/// while `E` was open (before WI-20261216-N0XG2).
#[test]
fn an_operations_ground_part_passes_its_dictionary() {
    let n = call("s33.Driver.okFive");
    assert!(
        matches!(n, Ok(anthill_core::eval::Value::Int(1))),
        "`n4` holds of `ok(value: 5)`: got {n:?}",
    );
}

/// AN OPERATION'S GROUND PART WITH NO DOMAIN PASSES THE TYPE ITSELF (077 S3.5b; until S3.5b,
/// nothing). `n4(ok(value: bag(items: [1])))` puts `n4`'s `?t` at `Bag`, whose domain is declined.
/// A rule goal passes the type itself there, which the fill reads as its conformance check. An
/// operation's route is a dictionary eval builds, and a type is none: the citation passes
/// `__passed_type(Bag)`, which eval passes as the type (`typing::passed_type_of_route`), and
/// `String`'s dictionary for the `E` `n4`'s head writes. No fill reads a type off the value. Until S3.5b the citation passed nothing
/// for `?t`, and the fill read `Bag` off the value: one read, this row's count then. Fails under
/// S3.5b's [P] (the read is back; measured, the one row of `wi_tests` that does). Under this
/// file's [G] the type itself is passed unwrapped, as a rule goal's route passes it, and eval
/// refuses it ("expected requirement-chain Expr"): measured at S3.3 on the row as it was, whose
/// switch is gone, and not again since.
#[test]
fn an_operations_ground_part_with_no_domain_passes_the_type_itself() {
    let n = call("s33.Driver.okBag");
    assert!(
        matches!(n, Ok(anthill_core::eval::Value::Int(1))),
        "`n4` holds of `ok(value: bag(items: [1]))`: got {n:?}",
    );
}

/// `holder`'s two facts stand at two instances of `Wrap`; `tagV` holds each, its `?t` fixed by
/// what cites it; `isInt` holds the `Int64` one.
const NEGAND: &str = r#"
namespace s33neg
  import anthill.prelude.{Int64}
  sort Colour
    entity red
  end
  sort Wrap[T]
    entity wrap(v: T)
  end
  sort Holder[E]
    entity holder(h: Wrap[T = E])
  end
  import s33neg.Colour.{red}
  import s33neg.Wrap.{wrap}
  import s33neg.Holder.{holder}
  fact holder(h: wrap(1))
  fact holder(h: wrap(red))
  rule tagV(?x: Wrap[T = ?t]) :- holder(h: ?x)
  rule isInt(?x: Wrap[T = Int64]) :- holder(h: ?x)
end
"#;

/// The answers `KB.execute` gives the conjunction of `goals` (each written in full), each the
/// value of its `?x`, printed, with whether it is definite; `Err` with the refusal where the
/// typing refuses the query (077 S3.5c: a query assembled at run time is typed as written).
fn executed(kb: &mut anthill_core::kb::KnowledgeBase, goals: &[&str]) -> Result<Vec<(String, bool)>, String> {
    use anthill_core::eval::value::Value;
    use anthill_core::kb::node_occurrence::{for_each_child, Expr};
    use anthill_core::kb::term::Var;
    let written = crate::common::run_time_goals(kb, goals);
    let mut x = None;
    let mut stack = written.to_vec();
    while let Some(n) = stack.pop() {
        let Some(expr) = n.as_expr() else { continue };
        if let Expr::Var(Var::Global(vid)) = expr {
            if kb.local_name_of(vid.name()) == "x" {
                x = Some(Value::Var(Var::Global(*vid)));
            }
        }
        for_each_child(expr, |c| stack.push(c.clone()));
    }
    let x = x.expect("the goals hold `?x`");
    let mut query = None;
    for goal in written.iter().rev() {
        let pattern = kb.try_resolve_symbol("anthill.reflect.LogicalQuery.pattern_query").expect("reflect");
        let term = kb.intern("term");
        let part = kb.fn_value(pattern, Vec::new(), vec![(term, Value::Node(goal.clone()))]);
        query = Some(match query {
            None => part,
            Some(right) => {
                let conjunction = kb.try_resolve_symbol("anthill.reflect.LogicalQuery.conjunction").expect("reflect");
                let (l, r) = (kb.intern("left"), kb.intern("right"));
                kb.fn_value(conjunction, Vec::new(), vec![(l, part), (r, right)])
            }
        });
    }
    let query = query.expect("a query has a goal");
    let mut stream = kb
        .execute_typed_logical_query_with(&query, &anthill_core::kb::execute::ExecuteOptions::default())
        .map_err(|e| e.to_string())?;
    let mut found = Vec::new();
    while let Some(answer) = stream.next_solution(kb).expect("the search does not fault") {
        let v = kb.reify_value(&x, &answer.subst);
        found.push((anthill_core::persistence::print::TermPrinter::new(kb).print_value(&v), answer.is_definite()));
    }
    Ok(found)
}

/// A GOAL THE QUERY DOES NOT COMMIT TO FIXES NOTHING OF THE GOALS AROUND IT. A clause's typing
/// reads a column in a negand, in a branch of `|` or in a quantifier's body for that goal's own
/// variables alone (§5.3). Since S3.3 a typed column fills through the domain its citation's types
/// fix, so a type read from the wrong goal narrows what it answers:
///
///   * `KB.execute` of `tagV(?x), not(isInt(?x))` is refused where it runs: a query assembled at
///     run time is typed as a written one is (077 S3.5c, question 4 (a)), and nothing outside the
///     negand fixes `tagV`'s `T`. With the negand's column read for `?x`
///     (`stamp_query_variable_types`), `tagV` was routed at `isInt`'s `Int64`, and answered
///     nothing. (Until S3.5c the query was typed in a drained reading, which refuses nothing, and
///     answered `wrap(red)`.) The control: the conjunct `isInt(?x)` does fix `?x`, and
///     `tagV(?x), isInt(?x)` answers `wrap(1)` alone either way.
///   * A quantified constraint's goals are one query (§6.2, 077 S3.5c), read the same way. Its
///     condition `tagV(?x), (isInt(?x) | true)`, or `tagV(?x), (forall ?y in []: isInt(?x))`,
///     with a body that fixes nothing, leaves `tagV`'s `T` open, and the constraint is refused at
///     load (§9 item 2). With the branch's column, or the inner body's, read for `?x`, `T` is
///     fixed at `Int64`, and the constraint loads. The control: with the conjunct `isInt(?x)` in
///     its condition, the constraint loads and holds either way.
///
/// Failed under S3.3's [N] (the negand, the branch, the inner body) and [W] (the branch, the inner
/// body); the controls passed under each. Those switches are gone. Of 077 S3.5c's (the design
/// doc's "S3.5c — built"), [X] fails the negand: `KB.execute` running its query untyped refuses
/// nothing. None fails the two constraints. What refuses them is older than S3.5c: a goal the
/// constraint does not commit to fixes nothing around it. And at the top of a clause a
/// connective's slots are one scope, whichever way S3.5c's [WB] reads its branches. Until S3.5c
/// the constraints' body was `isInt(?x)` and the guard typed the condition alone, so each was
/// violated by `wrap(red)`. Now the body types `?x` too, and such a constraint holds: S2's
/// [`a_constraint_guard_runs_the_goals_its_typing_gave`].
#[test]
fn a_goal_the_query_does_not_commit_to_fixes_nothing_around_it() {
    let mut kb = crate::common::load_kb_with(NEGAND);
    let refused = executed(&mut kb, &["s33neg.tagV(?x)", "not(s33neg.isInt(?x))"])
        .expect_err("the negand fixes nothing outside it");
    assert!(
        ["`tagV`'s column `_1`", "left open at this goal", "its `T`"].iter().all(|w| refused.contains(w)),
        "the negand's: {refused}"
    );
    let one = vec![("wrap(v: 1)".to_string(), true)];
    assert_eq!(executed(&mut kb, &["s33neg.tagV(?x)", "s33neg.isInt(?x)"]), Ok(one), "the conjunct's");
    let with = |name: &str, condition: &str| {
        NEGAND.replace("\nend\n", &format!("\n  constraint {name}: forall ?x: {condition} -: true\nend\n"))
    };
    for (name, condition) in [
        ("orBranch", "tagV(?x), (isInt(?x) | true)"),
        ("innerBody", "tagV(?x), (forall ?y in []: isInt(?x))"),
    ] {
        crate::common::assert_refused_naming(
            &crate::common::load_errors_of(&with(name, condition)),
            &["`tagV`'s column `_1`", "left open at this goal", "its `T`"],
            &format!("`{name}`: nothing outside its scope fixes `T`"),
        );
    }
    crate::common::load_kb_with(&with("conjunct", "tagV(?x), isInt(?x)"));
}
