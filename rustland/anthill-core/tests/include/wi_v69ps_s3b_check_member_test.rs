//! WI-20261127-V69PS — proposal 077 §9, S3b step 1: `SortDomain`'S SECOND RULE MEMBER, `check`,
//! BESIDE `fill`. `SortDomain[T = X].check(?x, [], ?)` holds where `?x` is an `X`: a bound value is walked
//! constructor by constructor, an unbound part is waited on, and nothing is generated. Its one
//! clause waits, `check(?x) :- nonvar(?x), checkCase(?x)` (`kernel-language.md` §8.3), and its cases
//! are `fill`'s, the constructor in the head. It is reached as `fill` is, through the same evidence:
//! `apply_check(D, ?x)` beside `apply_domain(D, ?x)` (`resolve::BuiltinTag::ApplyCheck`).
//!
//! BY KIND OF DOMAIN (`fill_derive`): derived from the constructors, cases beside `fill`'s, the
//! waiting clause handing them the dictionary where they read it; `Bool`, a case per literal; an
//! infinite primitive, the `check` its block writes over the type's own test (077 S4: until
//! then the kernel's type test, which its `fill` was); a sort with no constructors, no test; a WRITTEN
//! domain, the block's own `check` where it writes one, else derived from its `fill` (decision (A),
//! user 2026-12-10): each `fill` clause copied into a case, its `fill` goals made `check` goals. So
//! a written domain that lists fewer values than its type has checks the others false. A block's
//! own `check` stands behind the waiting clause as derived cases do, and its calls of itself are
//! calls of that clause: it generates nothing either (the second review, 2026-12-10).
//!
//! Nothing calls `check` but a goal that names it. Since WI-20261221-KRBX3 the load runs it on a value
//! that a program or a query writes at a typed position, and a variable with no value gets its `fill`
//! there: so a value the domain leaves out, and a part with no value, come here from facts that write
//! no type.
//!
//! BACK-OUTS, MEASURED 2026-12-10 over wi_tests and anthill-core's unit tests (10 712 and 718 rows),
//! one switch at a time (`docs/measurements/077-s3b/s3b1-backouts.py`, run by `s3b1-backouts.sh`),
//! each failing the rows its letter is named at and no other; and again over this file's rows once
//! `Wg` had a program of its own. Two fail every row that loads `PROGRAM`, at its load, and are
//! named here alone: [A], by the panic that a written domain's `check` has no case (`Tr`), and
//! [L], by the refusal of `Tr`'s copied `SortDomain[T = T].check`, which no lowering read — the
//! copy's own fault, so reported. [A] fails four rows of `wi_v69ps_provision_rule_members_test`
//! and `wi_dapcn_s33_column_domain_test` the same way, and [L] three. The fourth,
//! `a_block_this_stage_does_not_load_is_refused`'s block refused for a helper that calls `fill`,
//! failed under [L] until a refused block's `check` was taken out with it ([TC]). Since 2026-12-19
//! that helper is refused before its domain is derived, and the taking out went with it.
//!  * [D] no `check` cases derived beside `fill`'s (constructors, `Bool`);
//!  * [W] the waiting clause asks no `nonvar` first;
//!  * [H] the waiting clause hands the cases no dictionary;
//!  * [A] no `check` derived from a written `fill`;
//!  * [R] a copied case's own recursion left a call of `fill`;
//!  * [M] a copied case's `SortDomainFill[T = …].fill` left `fill`;
//!  * [K] no waiting clause for a conditional written domain;
//!  * [L] a conditional block's `check` relations not lowered with it;
//!  * [O] a block's own `check` not read;
//!  * [V] a `check` goal dispatched as any rule member (`apply_member`), at a bracket and at a
//!    requirement: every row that writes one fails, `apply_member` finding no `check` filed;
//!  * [Y] a block's `check` arity not checked;
//!  * [Rg] the `check` relations not the sort's own domain relations;
//!  * [B] a copied case not given its clause's written bounds (the unit row
//!    `fill_derive::tests::a_copied_case_keeps_its_clauses_bound`);
//!  * [WC] a block's own `check` dispatched as written, with no waiting clause in front;
//!  * [WR] a block's own `check`'s calls of itself left calls of it, not of the waiting clause;
//!  * [TC] a refused block's derived `check` left in when the block is taken out (gone 2026-12-19,
//!    with the refusal at the drain it served);
//!  * [N] the derivation's `check` relations printed by their internal names;
//!
//!  * [G] the waiting clause's case goal written plain, where the cases read no dictionary: this
//!    file's row at a parameter no field reads, and 49 rows of 22 other files (listed in the design
//!    doc, "S3b.1 — built").
//!
//! One more fails a row of another file, named there: [C] a copy's refusal reported where its clause
//! drew one too, `wi_v69ps_provision_rule_members_test`'s `a_block_this_stage_does_not_load_is_refused`
//! (`Pair`, refused twice).

use anthill_core::kb::KnowledgeBase;

const PROGRAM: &str = r#"
namespace s3b1
  import anthill.prelude.{Int64, Bool, List, String}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Colour
    entity red
    entity green
    entity blue
  end

  -- A written domain that lists fewer values than its type has.
  sort Hue
    entity hr
    entity hg
    entity hb
    provides SortDomainFill[T = Hue] where
      rule fill(hr) :- true
      rule fill(hg) :- true
    end
  end

  -- A block that writes its own `check`, which disagrees with its `fill` on `ob`.
  sort Own
    entity oa
    entity ob
    provides SortDomainFill[T = Own] where
      rule fill(oa) :- true
      rule fill(ob) :- true
      end
    provides SortDomain[T = Own] where
      rule check(?x, ?rest, ?rest) :- ?x <=> oa()
    end
  end

  -- A block whose `fill` is one clause with a body (until 077 S3b, the older spelling: a
  -- `domain` rule in the sort's body).
  sort Pal
    entity pr
    entity pg
    entity pb
    provides SortDomainFill[Pal] where
      rule fill(?x) :- ?x <=> pr() | ?x <=> pg()
    end
  end

  -- An unconditional block with its own recursion; `w` is no value of its domain.
  sort Nat
    entity z
    entity s(p: Nat)
    entity w
    provides SortDomainFill[T = Nat] where
      rule fill(z) :- true
      rule fill(s(p: ?p)) :- fill(?p)
    end
  end

  sort Box[T]
    entity nobox
    entity box(v: T)
  end

  -- A written `fill` clause that builds its value in the body, and fills a part of it.
  sort Bx
    entity bx(v: Hue)
    provides SortDomainFill[T = Bx] where
      rule fill(?b) :- ?b <=> bx(v: ?v), SortDomainFill[T = Hue].fill(?v)
    end
  end

  -- A conditional written domain, with its own recursion.
  sort Tr[T]
    entity leaf(v: T)
    entity node(l: Tr[T = T], r: Tr[T = T])
    provides SortDomainFill[T = Tr[T = T]] :- SortDomainFill[T = T] where
      rule fill(leaf(v: ?v)) :- SortDomainFill[T = T].fill(?v)
      rule fill(node(l: ?l, r: ?r)) :- fill(?l), fill(?r)
    end
  end

  -- A block's own recursive `check`: it waits on an unbound part.
  sort Wc
    entity ws
    entity wl(v: Hue, next: Wc)
    provides SortDomainFill[T = Wc] where
      rule fill(ws) :- true
      rule fill(wl(v: ?v, next: ?n)) :- SortDomainFill[T = Hue].fill(?v), fill(?n)
      end
    provides SortDomain[T = Wc] where
      rule check(ws, ?rest, ?rest) :- true
      rule check(wl(v: ?v, next: ?n), ?rest, ?open) :- SortDomain[T = Hue].check(?v, ?o, ?open), check(?n, ?rest, ?o)
    end
  end

  import s3b1.Colour.{red, green, blue}
  import s3b1.Hue.{hr, hg, hb}
  import s3b1.Own.{oa, ob}
  import s3b1.Pal.{pr, pg, pb}
  import s3b1.Nat.{z, s, w}
  import s3b1.Box.{nobox, box}
  import s3b1.Bx.{bx}
  import s3b1.Tr.{leaf, node}
  import s3b1.Wc.{ws, wl}

  rule chkC(?x) :- SortDomain[T = Colour].check(?x, [], ?)
  rule chkH(?x) :- SortDomain[T = Hue].check(?x, [], ?)
  rule chkO(?x) :- SortDomain[T = Own].check(?x, [], ?)
  rule chkP(?x) :- SortDomain[T = Pal].check(?x, [], ?)
  rule chkN(?x) :- SortDomain[T = Nat].check(?x, [], ?)
  rule chkBH(?x) :- SortDomain[T = Box[T = Hue]].check(?x, [], ?)
  rule chkBx(?x) :- SortDomain[T = Bx].check(?x, [], ?)
  rule chkTH(?x) :- SortDomain[T = Tr[T = Hue]].check(?x, [], ?)
  rule chkLB(?x) :- SortDomain[T = List[T = Bool]].check(?x, [], ?)
  rule chkB(?x) :- SortDomain[T = Bool].check(?x, [], ?)
  rule chkI(?x) :- SortDomain[T = Int64].check(?x, [], ?)
  rule chkT(?x) :- SortDomain[T = (a: Hue, b: Hue)].check(?x, [], ?)
  rule chkWc(?x) :- SortDomain[T = Wc].check(?x, [], ?)

  -- The waiting clause runs once a later goal binds the value.
  rule lateHr(?b) :- chkBH(?b), ?b <=> box(v: ?w), ?w <=> hr()
  rule lateHb(?b) :- chkBH(?b), ?b <=> box(v: ?w), ?w <=> hb()
  rule lateTr(?t) :- chkTH(?t), ?t <=> leaf(v: ?w), ?w <=> hr()
  rule lateTb(?t) :- chkTH(?t), ?t <=> leaf(v: ?w), ?w <=> hb()

  -- `check` at a requirement, woven as `fill` is.
  rule viaReq[A](?x: A) :- SortDomain[T = A], SortDomain.check(?x, [], ?)
  rule useReq(?x: Hue) :- viaReq(?x)

  -- Values with a part that has none, and the part: a goal after the `check` gives it one. The
  -- facts write no type, so neither gets a `fill` or a test there.
  fact ofC(?)
  fact ofN(s(p: ?p), ?p)
  fact ofBx(bx(v: ?v), ?v)
  fact ofTr(node(l: leaf(v: hr), r: leaf(v: ?v)), ?v)
  fact ofWv(wl(v: ?v, next: ws), ?v)
  fact ofWn(wl(v: hr, next: ?n), ?n)
  fact ofL([?a, true], ?a)
  fact out(hb)
  fact outN(w)
  rule waitC(1) :- ofC(?x), chkC(?x)
  rule waitN(1) :- ofN(?x, ?), chkN(?x)
  rule waitBx(1) :- ofBx(?x, ?), chkBx(?x)
  rule waitTr(1) :- ofTr(?x, ?), chkTH(?x)
  rule waitWn(1) :- ofWn(?x, ?), chkWc(?x)
  rule waitL(1) :- ofL(?x, ?), chkLB(?x)
  rule outOfN(1) :- ofN(?x, ?p), chkN(?x), outN(?p)
  rule outOfBx(1) :- ofBx(?x, ?p), chkBx(?x), out(?p)
  rule outOfTr(1) :- ofTr(?x, ?p), chkTH(?x), out(?p)
  rule outOfWv(1) :- ofWv(?x, ?p), chkWc(?x), out(?p)
end
"#;

fn kb() -> KnowledgeBase {
    crate::common::load_kb_with(PROGRAM)
}

/// `(definite, total)` answers of `pattern`, its names written in full.
fn counts(kb: &mut KnowledgeBase, pattern: &str) -> (usize, usize) {
    crate::common::pattern_answer_counts(kb, pattern)
}

/// A DERIVED DOMAIN'S `check` WALKS A BOUND VALUE AND GENERATES NOTHING: `red` holds, and an
/// unbound value is ONE conditional answer, the waiting clause's — where `fill` gives three. FAILS
/// under [D] (`red` is refuted), [W] (`?x` is three definite answers) and [V].
#[test]
fn a_derived_domains_check_walks_a_bound_value_and_waits_on_an_unbound_one() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkC(s3b1.Colour.red)"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.waitC(?)"), (0, 1), "one waiting answer, nothing generated");
    assert_eq!(counts(&mut kb, "s3b1.chkLB([true, false])"), (1, 1));
    assert_eq!(
        counts(&mut kb, "s3b1.waitL(?)"),
        (0, 1),
        "the walk checks `true` and waits on `?a`"
    );
}

/// A CONDITION'S `check` RUNS THROUGH THE DICTIONARY THE CASES ARE HANDED: `Box[T = Hue]`'s derived
/// cases read `Hue`'s written domain, so `box(v: hb)` is refuted and `box(v: hr)` holds; a value
/// bound by a later goal is checked once it is (`lateHr`, definite), and refuted once it is
/// (`lateHb`). So are `Tr[T = Hue]`'s cases, copied from its conditional block's `fill`, whose
/// waiting clause is handed the dictionary by the scan at the call (`lateTr`, `lateTb`). FAILS
/// under [D] (`box(v: hr)` is refuted), [K] (`Tr`'s waiting clause is not emitted: `lateTr` answers
/// nothing), [V], and [H]: handed nothing, the cases read the dictionary off `box(v: ?w)`'s type,
/// whose element is open, so `hb` holds there at some type — a type read off a value.
#[test]
fn a_conditions_check_reads_the_dictionary_the_cases_are_handed() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkBH(s3b1.Box.box(v: s3b1.Hue.hr))"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkBH(s3b1.Box.box(v: s3b1.Hue.hb))"), (0, 0));
    assert_eq!(counts(&mut kb, "s3b1.chkBH(s3b1.Box.nobox)"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.lateHr(?b)"), (1, 1), "the waiting clause ran once `?w` was bound");
    assert_eq!(counts(&mut kb, "s3b1.lateHb(?b)"), (0, 0), "`hb` is no value of `Hue`'s domain");
    assert_eq!(counts(&mut kb, "s3b1.lateTr(?t)"), (1, 1), "a written domain's waiting clause ran");
    assert_eq!(counts(&mut kb, "s3b1.lateTb(?t)"), (0, 0), "through the dictionary it was handed");
}

/// A WRITTEN DOMAIN'S `check` IS DERIVED FROM ITS `fill` (decision (A)): `Hue`'s block lists `hr`
/// and `hg`, so `check(hb)` is false though `hb` is a `Hue`, and `check(?x)` waits; a block whose
/// `fill` is one clause with a body (`Pal`), alike. FAILS under [W] (`?x` is two definite answers) and
/// [V].
#[test]
fn a_written_domains_check_agrees_with_its_fill() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkH(s3b1.Hue.hr)"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkH(s3b1.Hue.hb)"), (0, 0));
    assert_eq!(counts(&mut kb, "s3b1.chkH(?x)"), (0, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkP(s3b1.Pal.pr)"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkP(s3b1.Pal.pb)"), (0, 0));
}

/// A COPIED CASE'S `fill` GOALS ARE `check` GOALS: `Nat`'s own recursion and `Tr`'s condition and
/// recursion. So a value with an open part waits on it, where `fill` would generate it. FAILS under
/// [R] (the recursion generates), [M] (a condition's `fill` generates), [K] (`Tr`'s checks answer
/// nothing), [W] and [V].
#[test]
fn a_copied_cases_fill_goals_are_check_goals() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkN(s3b1.Nat.s(p: s3b1.Nat.s(p: s3b1.Nat.z)))"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.outOfN(?)"), (0, 0), "`w` is in no `Nat` of its domain");
    assert_eq!(counts(&mut kb, "s3b1.waitN(?)"), (0, 1), "waits on the part");
    let ok = "s3b1.chkTH(s3b1.Tr.node(l: s3b1.Tr.leaf(v: s3b1.Hue.hr), r: s3b1.Tr.leaf(v: s3b1.Hue.hg)))";
    assert_eq!(counts(&mut kb, ok), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.outOfTr(?)"), (0, 0), "a leaf of `hb`");
    assert_eq!(counts(&mut kb, "s3b1.waitTr(?)"), (0, 1), "waits on the part");
}

/// A COPIED CASE WHOSE CLAUSE WRITES A BOUND (`?b: Bx`) is the sort's own domain relation, as the
/// clause is: the typed-head pass puts a written domain's guard alone on it, with no `fill` after
/// its body. So `bx(v: ?q)` waits on `?q`. FAILS under [Rg] (the `check` relations not registered:
/// the pass puts `SortDomainFill[T = Bx].fill(?b)` after the copy's body, and `bx(v: ?q)` is two
/// definite answers), and under [M] (the copy's `SortDomainFill[T = Hue].fill` generates `?q`), [W] and
/// [V].
#[test]
fn a_copied_cases_written_bound_is_a_guard_alone() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkBx(s3b1.Bx.bx(v: s3b1.Hue.hr))"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.outOfBx(?)"), (0, 0), "a box of `hb`");
    assert_eq!(counts(&mut kb, "s3b1.waitBx(?)"), (0, 1), "waits on the part");
}

/// A BLOCK'S OWN `check` IS ITS `check`, not one derived from its `fill`: `Own`'s holds for `oa`
/// alone, though its `fill` lists `ob` too. FAILS under [O] (`ob` holds, by the `check` derived
/// from `fill`) and [V].
#[test]
fn a_blocks_own_check_is_used() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkO(s3b1.Own.oa)"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkO(s3b1.Own.ob)"), (0, 0));
}

/// A BLOCK'S OWN `check` WAITS ON AN UNBOUND VALUE, as a derived one does (§5.3: `check` generates
/// nothing): `Own`'s, whose one clause binds `oa`, answers `chkO(?x)` with one waiting answer, and
/// `Wc`'s, which calls itself, waits on an unbound part. FAILS under [WC] and [W] (`chkO(?x)`
/// answers `oa`, definite), [WR] (`Wc`'s call of itself generates the rest of the value: `?n` is
/// `ws`, definite, and 97 conditional answers before the search stops) and [V]. PASSES under [O]
/// BY DESIGN: a `check` derived from `fill` waits too.
#[test]
fn a_blocks_own_check_waits_on_an_unbound_value() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkO(?x)"), (0, 1), "one waiting answer");
    let wl = "s3b1.Wc.wl";
    assert_eq!(counts(&mut kb, &format!("s3b1.chkWc({wl}(v: s3b1.Hue.hr, next: s3b1.Wc.ws))")), (1, 1));
    assert_eq!(
        counts(&mut kb, "s3b1.outOfWv(?)"),
        (0, 0),
        "`hb` is no value of `Hue`'s written domain"
    );
    assert_eq!(counts(&mut kb, "s3b1.waitWn(?)"), (0, 1), "the part waits");
}

/// `Wg`, a conditional block that writes its own recursive `check`.
const OWN_CONDITIONAL: &str = r#"
namespace s3b1g
  import anthill.prelude.{Bool}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Wg[T]
    entity gs
    entity gl(v: T, next: Wg[T = T])
    provides SortDomainFill[T = Wg[T = T]] :- SortDomainFill[T = T] where
      rule fill(gs) :- true
      rule fill(gl(v: ?v, next: ?n)) :- SortDomainFill[T = T].fill(?v), fill(?n)
      end
    provides SortDomain[T = Wg[T = T]] :- SortDomain[T = T] where
      rule check(gs, ?rest, ?rest) :- true
      rule check(gl(v: ?v, next: ?n), ?rest, ?open) :- SortDomain[T = T].check(?v, ?o, ?open), check(?n, ?rest, ?o)
    end
  end
  import s3b1g.Wg.{gs, gl}
  rule chkWg(?x) :- SortDomain[T = Wg[T = Bool]].check(?x, [], ?)
  fact heldW(gl(v: true, next: gs))
  fact heldW(gl(v: 5, next: gs))
  rule viaHeld(?x) :- heldW(?x), chkWg(?x)
  fact openW(gl(v: true, next: ?))
  fact anyW(?)
  rule waitOpen(1) :- openW(?x), chkWg(?x)
  rule waitWhole(1) :- anyW(?x), chkWg(?x)
end
"#;

/// A CONDITIONAL BLOCK'S OWN `check` WAITS TOO: its call of itself is read through the block's
/// dictionary (`typing::block_members`), which reaches the waiting clause, and the waiting clause
/// hands the cases the element's dictionary. `Wg[T = Bool]`'s holds for `gl(v: true, next: gs)`,
/// refutes `gl(v: 5, …)`, and waits on an unbound part and on an unbound value. A program of its
/// own, so a refused load fails this row alone. `gl(v: 5, …)` reaches the `check` through
/// `heldW`, which holds both values, and in the query `chkWg(gl(v: 5, …))`: `chkWg` writes no type,
/// so the query is not refused (proposal 060 §3), and has no answer. FAILS under [D] (`gl(v: true, …)` is refuted:
/// `Bool` has no case), [H] (`gl(v: 5, …)` holds: handed nothing, the cases read the dictionary off
/// the value's type — a type read off a value), [K] (no waiting clause: the first goal answers
/// nothing), [WC] (`?n` is `gs`, definite, and 98 conditional answers), [W] (`?n` is generated:
/// 740 747 definite answers before the search stops), [V], and at its load under [O] and [L],
/// which leave the block's `SortDomain[T = T].check` read by no lowering ("type mismatch in
/// check.rule …"). PASSES under [WR] BY DESIGN: a conditional block's call of its own member is
/// read through its dictionary, so it reaches the waiting clause unrewritten.
#[test]
fn a_conditional_blocks_own_check_waits_too() {
    let mut kb = crate::common::load_kb_with(OWN_CONDITIONAL);
    let (gl, gs) = ("s3b1g.Wg.gl", "s3b1g.Wg.gs");
    assert_eq!(counts(&mut kb, &format!("s3b1g.chkWg({gl}(v: true, next: {gs}))")), (1, 1));
    assert_eq!(
        crate::common::shown_rows(&mut kb, "s3b1g.viaHeld"),
        [("gl(v: true, next: gs)".to_string(), true)],
        "`gl(v: 5, …)` refuted"
    );
    assert_eq!(counts(&mut kb, &format!("s3b1g.chkWg({gl}(v: 5, next: {gs}))")), (0, 0));
    assert_eq!(counts(&mut kb, "s3b1g.waitOpen(?)"), (0, 1), "the part waits");
    assert_eq!(counts(&mut kb, "s3b1g.waitWhole(?)"), (0, 1), "waits whole");
}

/// A HELPER RULE IN A `SortDomain` BLOCK IS REFUSED WHERE THE BLOCK IS ADMITTED, before its domain
/// is derived (proposal 066 §5 question 2, for a rule; user, 2026-12-19, "Refuse them now"): once,
/// and nothing is said of a `check`, since none was derived. Until then this conditional block was
/// refused at the drain, for a helper that calls `fill`, and the `check` its domain had derived was
/// taken out with it ([TC]). FAILS under [HR] of `wi_v69ps_s3b_line_rule_members_test`: it is
/// refused all the same, by the typer, at `step`'s goal: "a sort's type bracket on
/// `anthill.reflect.SortDomainFill.fill` in a rule body is not read". And under its [RS]: a second
/// error, the same bracket "not read here" (MEASURED).
#[test]
fn a_blocks_helper_is_refused_before_its_domain_is_derived() {
    let program = "namespace s3b1h
  import anthill.reflect.{SortDomain, SortDomainFill}
                     sort Ch[T]
    entity stop
    entity link(v: T, next: Ch[T = T])
                       provides SortDomainFill[T = Ch[T = T]] :- SortDomainFill[T = T] where
                         rule fill(stop) :- true
                         rule fill(?c) :- ?c <=> link(v: ?v, next: ?n), step(?v, ?n)
                         rule step(?v, ?n) :- SortDomainFill[T].fill(?v), fill(?n)
    end
  end
end
";
    let errors = crate::common::load_errors_of(program);
    assert_eq!(errors.len(), 1, "one fault, one refusal: {errors:#?}");
    assert!(errors[0].contains("`SortDomainFill` declares no rule `step`"), "{errors:?}");
}

/// A WAITING `check`'S ANSWER NAMES ITS CASES AS §5.3 WRITES THE CLAUSE, `nonvar(?x), checkCase(?x)`:
/// the derivation's relations are printed `check` and `checkCase`, and found by internal names no
/// program declares. FAILS under [N] (the residual reads `__checkCase(?_)`), [D] (`Colour` has no
/// case: `chkC(?x)` has no answer), [W] (three definite answers) and [V].
#[test]
fn a_waiting_checks_answer_names_its_cases_as_the_spec_does() {
    let mut kb = kb();
    let goal = crate::common::query_pattern_term(&mut kb, "s3b1.chkC(?x)");
    let sols = kb.resolve_typed(&goal, &anthill_core::kb::resolve::ResolveConfig::default());
    assert_eq!(sols.len(), 1, "one waiting answer");
    let printer = anthill_core::persistence::print::TermPrinter::new(&kb);
    let residual: Vec<String> = sols[0].residual.iter().map(|v| printer.print_value(v)).collect();
    let residual = residual.join(", ");
    assert!(residual.contains("checkCase("), "{residual}");
    assert!(!residual.contains("__"), "{residual}");
}

/// A PRIMITIVE'S `check`: `Bool`'s is a case per literal and generates nothing; `Int64`'s is the
/// one its block writes, over `is_int64` (077 S4), which waits for a value. FAILS under
/// [D] (`true` is refuted), [W] (`?b` is two definite answers) and [V].
#[test]
fn a_primitives_check() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkB(true)"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkB(?b)"), (0, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkI(5)"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkI(?n)"), (0, 1));
}

/// A SORT WITH NO CONSTRUCTORS HAS NO `check` (proposal 077.1 stage 3): a written one at `Base` is
/// refused at load, whatever sorts require `Base`. Until the stage it loaded and held of any value.
/// The control, `Colour` in its place, loads.
#[test]
fn a_check_at_a_sort_with_no_constructors_is_refused() {
    let program = |at: &str| {
        format!(
            "namespace s3b1b\n  import anthill.reflect.{{SortDomain}}\n  sort Colour\n    entity red\n  end\n  \
             sort Base\n  end\n  sort Boom\n    requires Base\n    entity boom\n  end\n  \
             rule chk(?x) :- SortDomain[{at}].check(?x, [], ?)\nend\n"
        )
    };
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&program("Base")),
        &["no provider answers `anthill.reflect.SortDomain[T = s3b1b.Base]`"],
        "a check at `Base`",
    );
    assert_eq!(crate::common::load_errors_of(&program("Colour")), Vec::<String>::new());
}

/// A TUPLE'S `check` is each component's, read by label; at an unbound tuple it waits (a tuple
/// has no `check` relation yet: S3b step 6), at the dispatch. FAILS under [W], through its
/// components' `Hue`, and [V]; the dispatch's own reading of a tuple has no switch.
#[test]
fn a_tuples_check_is_its_components() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.chkT((a: s3b1.Hue.hr, b: s3b1.Hue.hg))"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkT((a: s3b1.Hue.hr, b: s3b1.Hue.hb))"), (0, 0));
    assert_eq!(counts(&mut kb, "s3b1.chkT((a: ?p, b: s3b1.Hue.hr))"), (0, 1));
    assert_eq!(counts(&mut kb, "s3b1.chkT(?t)"), (0, 1));
}

/// A TYPE PARAMETER NO FIELD READS: `Ph[T]`'s cases are facts at `Ph[T]`, `T` open, and its
/// waiting clause reads no dictionary. Its case goal rides the citation marker all the same, so
/// the typer does not ask the goal to fix `T`: `ph` holds at `Ph[T = Int64]`, and `?x` waits. A
/// program of its own, so a refused load fails this row alone. FAILS under [G] (the case goal
/// written plain where the cases read no dictionary): the load is refused, "this goal over
/// `__checkCase`'s facts leaves the type of its column `_1` open: it is `Ph[T = ?_]` …", as 49
/// older rows of other files are, each at a sort whose parameter no field reads. FAILS under
/// [D] (`ph` is refuted), [W] (`?x` is one definite answer, `ph`) and [V] as well.
#[test]
fn a_check_at_a_parameter_no_field_reads() {
    let program = "namespace s3b1p\n  import anthill.prelude.{Int64}\n  import anthill.reflect.{SortDomain, SortDomainFill}\n  \
                   sort Ph[T]\n    entity ph\n  end\n  import s3b1p.Ph.{ph}\n  \
                   rule chkPh(?x) :- SortDomain[T = Ph[T = Int64]].check(?x, [], ?)\nend\n";
    let mut kb = crate::common::load_kb_with(program);
    assert_eq!(counts(&mut kb, "s3b1p.chkPh(s3b1p.Ph.ph)"), (1, 1));
    assert_eq!(counts(&mut kb, "s3b1p.chkPh(?x)"), (0, 1), "one waiting answer");
}

/// `check` AT A REQUIREMENT is woven as `fill` is, through the requirement's dictionary: `useReq(hr)`
/// holds, and `useReq(hb)` is refused where it is written, `Hue`'s written domain leaving `hb` out.
/// FAILS under [V] (`apply_member` finds no `check` filed for `Hue`, and the goal faults).
#[test]
fn check_at_a_requirement_is_woven_as_fill_is() {
    let mut kb = kb();
    assert_eq!(counts(&mut kb, "s3b1.useReq(s3b1.Hue.hr)"), (1, 1));
    crate::common::assert_refused_naming(
        &crate::common::query_pattern_refusals(&mut kb, "s3b1.useReq(s3b1.Hue.hb)"),
        &["got `hb`, which the `fill` rules of `Hue` leave out"],
        "`hb`",
    );
}

/// A `SortDomain` BLOCK THAT WRITES `check` AND NO `fill` IS REFUSED at load, as a block with no
/// `fill` was before (`Loader::block_refusal`): `check` answers for the values `fill` lists. And a
/// block's `check` takes one argument, as its `fill` does — FAILS under [Y] (the block loads, its
/// two-argument `check` read as its `check`). The first half passes under every switch, BY DESIGN:
/// the refusal is older than `check`.
#[test]
fn a_blocks_check_is_refused_without_fill_or_at_another_arity() {
    let no_fill = "namespace s3b1r\n  import anthill.reflect.{SortDomain, SortDomainFill}\n  sort K\n    entity ka\n    \
                   provides SortDomain[T = K] where\n      rule check(?x, ?rest, ?rest) :- true\n    end\n  end\nend\n";
    let errors = crate::common::load_errors_of(no_fill);
    assert_eq!(errors.len(), 1, "one fault, one refusal: {errors:#?}");
    assert!(errors[0].contains("writes its `check` in a `SortDomain` block, and no `fill`"), "{errors:?}");
    let two = "namespace s3b1r\n  import anthill.reflect.{SortDomain, SortDomainFill}\n  sort K\n    entity ka\n    \
               provides SortDomainFill[T = K] where\n      rule fill(ka) :- true\n    end\n    \
               provides SortDomain[T = K] where\n      rule check(?x, ?y) :- true\n    \
               end\n  end\nend\n";
    let errors = crate::common::load_errors_of(two);
    assert!(
        errors.iter().any(|e| e.contains("its `check`") && e.contains("takes three arguments")),
        "{errors:?}"
    );
}
