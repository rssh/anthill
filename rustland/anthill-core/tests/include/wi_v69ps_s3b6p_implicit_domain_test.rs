//! 077 S3b step 6b+ (proposal 077 §9; WI-20261127-V69PS) — A RULE TAKES THE `SortDomain` ITS
//! GOALS NEED, WITH NO LINE WRITTEN; AN OPERATION WRITES IT. Since proposal 077.1 stage 3 a rule
//! that tests a value at its type parameter, with `SortDomain[A].check(?x)` or at a goal's column,
//! writes the requirement too, `SortDomain[A]`: the rows below write it, and the ones with no
//! value to test (`counted`, `polyH`) do not. Decided with the user (2026-12-12):
//! "We can make exception for SortDomain and say, that rule implicitly require SortDomain. When
//! operation use rule, it should require SortDomain."
//!
//! A rule's implicit `SortDomain` is a hidden column of the clause, which each citation fills as
//! it fills a typed column (the user: "we can think about requirements as a columns which should
//! be filled"). The citation fills it at the type it fixes: at a complete type, built at load from
//! the provisions; at a goal of a rule at the rule's own type, passed on from the rule's own read;
//! at an operation's type variable, from the operation's `requires`, or refused at load naming the
//! line. A citation that fixes nothing there is refused at load. Until this step, a rule of a sort
//! whose goal needed the `SortDomain` at its sort's parameter was refused unless a column of the
//! rule carried the parameter: "`go` cites `el` at its sort's parameter `A`, which no column of
//! `go` carries" (077 S3.5d).
//!
//! BACK-OUTS, measured at these rows (2026-12-13; one build, a switch per part, removed after;
//! `docs/design/077-s3b-check-member.md`, "S3b.6b+ — back-outs", has the runs). Each row names the
//! switches that fail it, and those it passes by design: [I] no implicit read taken; [S] a goal
//! with no bracket on a relation of its clause's own sort read at the type the clause's typing
//! stamps there, not at the clause's parameter; [G] the same goal, in the check of a citation's
//! cited clause, left at a fresh variable; [K] a recursion at a larger type taken for the
//! clause's own; [W] a type built from its variables' domains read whole; [U] a parameter of the
//! cited sort that no column names left out of the check of the cited clause's goals; [O] an
//! operation's whole-type test not routed through its `requires`; [D] no bound on the type an
//! implicit read is taken at. Found in review and fixed in this step: [N] a goal of a cited
//! clause whose parameter stands at one the citation fixes nothing for refused again; [Y] a
//! written type that names the parameter itself bound to it; [L] the parameters a citation writes
//! bound only where an outer citation of the sort left them unbound, as read before the review;
//! [C] a closed type refused as one the clause holds no `SortDomain` of.
//!
//! Since 077 S3b step 6b++ a read at a type built of the parameter (`(A) -> A`) is built from
//! `A`'s, and the test reads the type off the provider; two rows here fail under that step's [P]
//! (the provider's sort read alone): `a_rule_of_a_sort_takes_the_domain_at_its_sorts_parameter` and
//! `an_operation_writes_the_domain_it_passes_a_rule` (`wi_v69ps_s3b6pp_provider_chains_test`).
//! Those two rows read at `Marker[T = A]` until the same step made a marker checked only at load
//! ("No, typer only", 2026-12-14): its provider holds nothing from `A`, and a value of some type
//! there is refused at load. They read at `(A) -> A` since, a function value's type being read at
//! run time (step 6a), over `inc` and `shout`. Since proposal 077.1 stage 3 nothing tests a
//! function value, and they select the facts of `FH` by the type `(A) -> A`.

use crate::common::{load_errors_of, run_int64, shown_rows, assert_refused_naming, load_kb_with};

/// The values the rows read, two function values at two types, and a rule written once for every
/// type, `el`. Each row loads this base with its own part ([`program`]).
const BASE: &str = r#"
namespace s3b6p
  import anthill.prelude.{Int64, String, Option, List, Error, EmptyStream}
  import anthill.prelude.Option.{some}
  import anthill.reflect.{SortDomain, SortDomainFill}
  fact vals("v", 1)
  fact vals("s", "a")
  fact opts("o", some(value: 1))
  fact opts("so", some(value: "a"))
  operation inc(x: Int64) -> Int64 = x + 1
  operation shout(x: String) -> String = x
  sort FH[E]
    entity fh(t: String, h: E)
  end
  fact fh(t: "inc", h: inc)
  fact fh(t: "shout", h: shout)
  sort Wrap
    sort T = ?
    entity w
    rule el(?x: T) :- true
  end
PART
end
"#;

/// [`BASE`] with `part` inside its namespace.
fn program(part: &str) -> String {
    BASE.replace("PART\n", part)
}

/// The answers of the unary relation `s3b6p.<name>`, each asserted definite, as printed.
fn answers(src: &str, name: &str) -> Vec<String> {
    let mut kb = load_kb_with(src);
    let rows = shown_rows(&mut kb, &format!("s3b6p.{name}"));
    rows.iter()
        .map(|(answer, definite)| {
            assert!(*definite, "{name}: a definite answer, got {rows:?}");
            answer.clone()
        })
        .collect()
}

/// A RULE OF A SORT READS THE `SortDomain` AT ITS SORT'S PARAMETER, the requirement it writes.
/// `go` tests its value with a written `check` at `A`; `goO` with the value's type declared in the
/// head, at `Option[T = A]`, built from `A`'s; `goF` selects facts by the function type `(A) -> A`,
/// read off `A`'s. A goal of a rule of the sort with no bracket stands at the rule's own parameters
/// and passes its own read on (`viaGo`, `viaGoF`). Each citation fills it at its type: `Fwd[A = Int64]` answers the `Int64`
/// value alone, `inc` at the arrow, `Fwd[A = String]` the `String` one, `shout`.
///
/// Measured with no requirement written, before proposal 077.1 stage 3: FAILS under [I]: the three are refused at load, "which no column of `go` carries". Passes [S]
/// by design (a hidden read's goal reads the clause's parameter on its own), and [W] (the read
/// at `Option[T = A]` taken whole answers alike), [K], [G], [U], [O] and [D] (nothing here
/// recurses at a larger type, cites from an operation, or grows). Measured at the marker.
#[test]
fn a_rule_of_a_sort_takes_the_domain_at_its_sorts_parameter() {
    let src = program(
        r#"
  sort Fwd
    sort A = ?
    entity fw
    rule go(?t) :- SortDomain[A], vals(?t, ?x), SortDomain[T = A].check(?x), Wrap[T = A].el(?x)
    rule goO(?x: Option[T = A], ?t) :- SortDomain[A], opts(?t, ?x), Wrap[T = Option[T = A]].el(?x)
    rule goF(?t: String) :- SortDomain[A], FH[E = (A) -> A].fh(t: ?t)
    rule viaGo(?t) :- SortDomain[A], go(?t)
    rule viaGoF(?t) :- SortDomain[A], goF(?t)
  end
  rule goInt(?t) :- Fwd[A = Int64].viaGo(?t)
  rule goStr(?t) :- Fwd[A = String].viaGo(?t)
  rule optInt(?t) :- Fwd[A = Int64].goO(?, ?t)
  rule optStr(?t) :- Fwd[A = String].goO(?, ?t)
  rule fnInt(?t) :- Fwd[A = Int64].viaGoF(?t)
  rule fnStr(?t) :- Fwd[A = String].viaGoF(?t)
"#,
    );
    for (name, want) in [
        ("goInt", "\"v\""),
        ("goStr", "\"s\""),
        ("optInt", "\"o\""),
        ("optStr", "\"so\""),
        ("fnInt", "\"inc\""),
        ("fnStr", "\"shout\""),
    ] {
        assert_eq!(answers(&src, name), [want], "{name}: the value at its citation's type alone");
    }
}

/// A GOAL WITH NO BRACKET ON A RELATION OF ITS CLAUSE'S OWN SORT STANDS AT THE CLAUSE'S INSTANCE:
/// `counted`'s goal `dom(?w)` reads `dom` at `Pair`'s `T`, and `counted` takes `T`'s `SortDomain`
/// implicitly, which `Pair[T = Colour]` fills, from a rule (`colours`) and from an operation
/// (`Driver.cited`). `dom`'s column then generates `Box[T = Colour]`'s three boxes, and not the box
/// at `Int64`. A citation that fixes nothing for `T` is refused at load, naming the bracket to
/// write. Before, `counted` was refused at load: "`counted` cites `dom` at its sort's parameter
/// `T`, which no column of `counted` carries".
///
/// FAILS under [I] and [S]: `counted` is refused at load. FAILS under [G]: the operation's
/// citation is refused, "the goal of `s3b6p.Pair.dom` in `counted` is given a variable of its body
/// that nothing types". Passes [K], [W], [U], [O] and [D] by design.
#[test]
fn a_goal_with_no_bracket_on_its_own_sort_stands_at_the_clauses_own_parameters() {
    let part = r#"
  sort Colour
    entity red
    entity green
    entity blue
  end
  sort Box[T]
    entity box(v: T)
  end
  sort Pair[T]
    rule dom(?w: Box[T = T]) :- true
    rule counted(?n) :- dom(?w), rank(?w, ?n)
  end
  fact rank(Box.box(v: Colour.red), 1)
  fact rank(Box.box(v: Colour.green), 2)
  fact rank(Box.box(v: Colour.blue), 3)
  fact rank(Box.box(v: 7), 4)
  rule colours(?n) :- Pair[T = Colour].counted(?n)
  sort Driver
    operation cited() -> Int64 effects {Error, Error[EmptyStream]} = Pair[T = Colour].counted.takeN(9).length()
  end
"#;
    let src = program(part);
    let mut got = answers(&src, "colours");
    got.sort();
    assert_eq!(got, ["1", "2", "3"], "`Colour`'s three boxes, not the box at `Int64`");
    assert_eq!(run_int64(&src, "s3b6p.Driver.cited"), Ok(3), "from an operation, the same three");
    let open = program(&format!("{part}  rule open(?n) :- Pair.counted(?n)\n"));
    let errs = load_errors_of(&open);
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(
        &errs,
        &[
            "expected a `SortDomain` at a type the goal of `s3b6p.Pair.counted` fixes",
            "`counted` takes the `SortDomain` of a type that names `Pair`'s `T`, and nothing at the \
             goal fixes it: write it in the goal's bracket, `Pair[T = …].counted(…)`",
        ],
        "a citation that fixes no `T`",
    );
}

/// A RECURSION AT A LARGER INSTANCE PASSES THE LARGER TYPE'S `SortDomain`: `poly`'s third clause
/// cites `poly` at `Option[T = A]`, which is not the clause's own `A`, so it fills `poly`'s
/// read at `Option[T = A]`, built from the clause's read at `A`. At depth 0 the citation's
/// `Int64` answers the `Int64` value (`"v"`); one level down `Option[T = Int64]` answers the
/// `Option` one (`"o"`), and two levels down nothing is at `Option[T = Option[T = Int64]]`.
///
/// FAILS under [W]: the read at `Option[T = A]` taken whole grows with each level, and the
/// recursion is refused at load. FAILS under [I]: `poly` is refused at load. Passes [K] by design:
/// a route at the larger type is found before the clause's own reads would be handed on, so
/// taking the recursion for the clause's own changes nothing here (it does at a type no route
/// builds, the next row). Passes [S], [G], [U], [O] (no bracket-less goal of its sort, no
/// operation), and [D] (a read at `A` alone).
///
/// 077 S3b: the two clauses over `vals` and `opts` prove their value with a written `check` at
/// `A`, which reads at the larger type through the recursion (`typing::bracket_param_at`; before,
/// the check was handed no domain there and held of every value). FAILS under [B] of
/// `wi_v69ps_s3b_clause_params_test` (MEASURED 2026-12-19).
#[test]
fn a_recursion_at_a_larger_type_passes_the_larger_types_domain() {
    let src = program(
        r#"
  sort Nat
    entity zero
    entity succ(p: Nat)
  end
  sort Fwd
    sort A = ?
    entity fw
    rule poly(?t, ?d) :- SortDomain[A], ?d <=> Nat.zero, vals(?t, ?x), SortDomain[T = A].check(?x), Wrap[T = A].el(?x)
    rule poly(?t, ?d) :- SortDomain[A], ?d <=> Nat.zero, opts(?t, ?x), SortDomain[T = A].check(?x), Wrap[T = A].el(?x)
    rule poly(?t, ?d) :- SortDomain[A], ?d <=> Nat.succ(p: ?n), Fwd[A = Option[T = A]].poly(?t, ?n)
  end
  rule depth0(?t) :- Fwd[A = Int64].poly(?t, Nat.zero)
  rule depth1(?t) :- Fwd[A = Int64].poly(?t, Nat.succ(p: Nat.zero))
  rule depth2(?t) :- Fwd[A = Int64].poly(?t, Nat.succ(p: Nat.succ(p: Nat.zero)))
"#,
    );
    assert_eq!(answers(&src, "depth0"), ["\"v\""], "at `Int64`");
    assert_eq!(answers(&src, "depth1"), ["\"o\""], "at `Option[T = Int64]`");
    assert_eq!(answers(&src, "depth2"), Vec::<String>::new(), "at `Option[T = Option[T = Int64]]`");
}

/// A RECURSION AT A LARGER INSTANCE OVER A TYPE TAKEN WHOLE IS REFUSED AT LOAD: `polyH` takes the
/// `SortDomain` of `Stream[T = A]` whole, `Stream` having no domain to build from `A`'s, and its
/// recursion at `Option[T = A]` needs one at `Stream[T = Option[T = A]]`, the next level one
/// deeper again, with no end. A rule takes no implicit read at a type deeper than any a program
/// writes, and the goal is refused, naming the bracket. Until 077 S3b.6b++ the row was over
/// `Marker[T = A]`, then taken whole too; a recursion over a type built from `A`'s loads now
/// (`wi_v69ps_s3b6pp_provider_chains_test`, at `(A) -> Int64`).
///
/// Measured at `Marker[T = A]`, before 6b++ moved the row: FAILS under [D], the load does not end
/// (MEASURED by hand, `anthill load` killed at 20 s; not run here); under [K], the recursion is
/// taken for the clause's own and passes the clause's own read, and the program loads; under [I],
/// refused for another reason, "which no column of `polyM` carries". Passes [S], [G], [W], [U] and
/// [O] by design. Passes every 6b++ back-out by design: none touches a type with no domain.
#[test]
fn a_recursion_over_a_type_taken_whole_that_grows_is_refused() {
    let src = program(
        r#"
  import anthill.prelude.{Stream}
  sort Fwd
    sort A = ?
    entity fw
    rule polyH(?t) :- vals(?t, ?), Wrap[T = Stream[T = A, E = {}]].el(?y)
    rule polyH(?t) :- Fwd[A = Option[T = A]].polyH(?t)
  end
"#,
    );
    let errs = load_errors_of(&src);
    assert_eq!(errs.len(), 1, "one refusal: {errs:?}");
    assert_refused_naming(
        &errs,
        &[
            "`polyH` cites `s3b6p.Fwd.polyH` at `Fwd[A = Option[T = A]]`, a larger type than its \
             own: the `SortDomain` `polyH` takes implicitly grows with each citation of the \
             recursion, with no end",
            "cite the recursion at the clause's own parameters, or at a closed type",
        ],
        "the growing recursion",
    );
}

/// A CITATION THAT FIXES NOTHING FOR THE PARAMETER A RULE TAKES ITS `SortDomain` AT IS REFUSED
/// ONCE, naming the bracket to write. `Fwd.go` from an operation: `go` takes `A`'s `SortDomain`
/// implicitly, and the citation writes nothing for `A`; `Wrap`'s `T` in `go`'s goal stands at that
/// `A` and says nothing more. `Fwd.goN`, whose goal cites `go` at `Option[T = A]`: the bracket
/// names `A` itself, and the citation of `goN` fixes nothing for it either. Found in review
/// (2026-12-13), not in the suite: the second refusal of `Fwd.go`, and the stack the load of
/// `Fwd.goN` overflowed.
///
/// FAILS under [N]: each is refused twice, the second time for `Wrap`'s `T`, "the goal of
/// `s3b6p.Wrap.el` in `go` is given a variable of its body that nothing types". FAILS under [Y]
/// and [L]: the load of `Fwd.goN` overflows its stack (MEASURED on the CLI, the probe of this
/// row: exit 134), `A` bound to a type that names `A`. FAILS under [I]: `go` is refused at load,
/// "which no column of `go` carries". Passes [S], [G], [K], [W], [U], [O], [D] and [C] by design.
///
/// 077 S3b: `go` proves its value with a written `check` at `A`, whose parameter, unwritten at
/// the citation, is refused as the implicit read's is; without that, the refusal named `Wrap`'s
/// `T` at `el`'s goal. MEASURED 2026-12-19, the switches of `wi_v69ps_s3b_clause_params_test`:
/// FAILS under [N] and [B].
#[test]
fn a_citation_that_fixes_nothing_for_the_parameter_is_refused_once() {
    let part = r#"
  sort Fwd
    sort A = ?
    entity fw
    rule go(?t) :- SortDomain[A], vals(?t, ?x), SortDomain[T = A].check(?x), Wrap[T = A].el(?x)
    rule goN(?t) :- SortDomain[A], Fwd[A = Option[T = A]].go(?t)
  end
  sort Driver
    operation cited() -> Int64 effects {Error, Error[EmptyStream]} = CITE.takeN(5).length()
  end
"#;
    for relation in ["go", "goN"] {
        let errs = load_errors_of(&program(&part.replace("CITE", &format!("Fwd.{relation}"))));
        assert_eq!(errs.len(), 1, "`Fwd.{relation}`: one refusal, got {errs:?}");
        assert_refused_naming(
            &errs,
            &[
                &format!(
                    "type parameter 'A' of `s3b6p.Fwd` is not determined at this citation of \
                     `s3b6p.Fwd.{relation}`"
                ),
                &format!("write it: `Fwd[A = …].{relation}`"),
            ],
            relation,
        );
    }
}

/// AN OPERATION WRITES THE `SortDomain` IT PASSES A RULE: `cnt[X]` cites `go` at its own `X`
/// and holds `requires SortDomain[T = X]`; so does `cntF[X]`, which cites `goF`, whose read is
/// at `X` too: `(X) -> X`'s provider is built from `X`'s (077 S3b.6b++). Each answers the
/// one value at `Int64`. A citation at a closed type builds both from the provisions (`closed`:
/// `"s"` and `shout` at `String`). Without the line, each is refused at load, naming it; with
/// `SortDomain[T = (X) -> X]` in its place, `cntF` is refused naming `X`'s, which the whole type's
/// does not give. Until 6b++'s typer-only rule the second read was at `Marker[T = X]`, and 6b+
/// wrote `SortDomain[T = Marker[T = X]]` there.
///
/// FAILS under [U]: every citation is refused, "type parameter 'T' of `s3b6p.Wrap` is not
/// determined at this citation", the goal's `A` read as free. FAILS under [I]: `go` and `goM` are
/// refused at load. Passes [S], [G], [K] and [D] by design. Measured before 6b++, at the marker
/// ([O] and [W] were measured at the read 6b+ took whole, `Marker[T = X]`).
///
/// 077 S3b: `go` writes its `check` at `A`; `goF` selects facts by `(A) -> A`.
#[test]
fn an_operation_writes_the_domain_it_passes_a_rule() {
    let part = r#"
  sort Fwd
    sort A = ?
    entity fw
    rule go(?t) :- SortDomain[A], vals(?t, ?x), SortDomain[T = A].check(?x), Wrap[T = A].el(?x)
    rule goF(?t: String) :- SortDomain[A], FH[E = (A) -> A].fh(t: ?t)
  end
  sort Driver
    operation cnt[X]() -> Int64 effects {Error, Error[EmptyStream]} REQ1= Fwd[A = X].go.takeN(5).length()
    operation cntF[X]() -> Int64 effects {Error, Error[EmptyStream]} REQ2= Fwd[A = X].goF.takeN(5).length()
    operation atInt() -> Int64 effects {Error, Error[EmptyStream]} = cnt[X = Int64]()
    operation atIntF() -> Int64 effects {Error, Error[EmptyStream]} = cntF[X = Int64]()
    operation closed() -> Int64 effects {Error, Error[EmptyStream]} =
      Fwd[A = String].go.takeN(5).length() * 10 + Fwd[A = String].goF.takeN(5).length()
  end
"#;
    let with = |req1: &str, req2: &str| program(&part.replace("REQ1", req1).replace("REQ2", req2));
    let held = with("requires SortDomain[T = X] ", "requires SortDomain[T = X] ");
    assert_eq!(run_int64(&held, "s3b6p.Driver.atInt"), Ok(1), "`go` at `Int64`: `\"v\"`");
    assert_eq!(run_int64(&held, "s3b6p.Driver.atIntF"), Ok(1), "`goF` at `Int64`: `inc`");
    assert_eq!(run_int64(&held, "s3b6p.Driver.closed"), Ok(11), "both at `String`");
    for (src, words, count, label) in [
        (
            with("", "requires SortDomain[T = X] "),
            "`cnt` cites `s3b6p.Fwd.go` at its type parameter `X`, and holds no `SortDomain` there. \
             A relation reads no type off a value (proposal 060.1 §9): write `requires SortDomain[T \
             = X]` on `cnt`",
            1,
            "`cnt` without its line",
        ),
        (
            with("requires SortDomain[T = X] ", ""),
            "`cntF` cites `s3b6p.Fwd.goF` at its type parameter `X`, and holds no `SortDomain` there. \
             A relation reads no type off a value (proposal 060.1 §9): write `requires SortDomain[T \
             = X]` on `cntF`",
            1,
            "`cntF` without its line",
        ),
        (
            with("requires SortDomain[T = X] ", "requires SortDomain[T = (X) -> X] "),
            "add `SortDomain[T = X]` to the `requires` of `cntF`",
            // The call `cntF[X = Int64]()` too: a function type provides no `SortDomain`.
            2,
            "`cntF` with the whole type's domain alone",
        ),
    ] {
        let errs = load_errors_of(&src);
        assert_eq!(errs.len(), count, "{label}: {errs:?}");
        assert_refused_naming(&errs, &[words], label);
    }
}
