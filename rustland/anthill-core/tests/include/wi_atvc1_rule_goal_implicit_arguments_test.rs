//! WI-20261102-ATVC1 — RULE → RULE IMPLICIT ARGUMENTS (060-implementation §7.3, S7): a goal of
//! another rule receives its caller's requirement dictionaries, and a sort's bracket on a
//! rule-body goal is read.
//!
//! A clause whose goal calls a relation that takes dictionaries hands the goal what proposal
//! 060.1 §1 supplies there: the requirement the clause declares, at the instance the goal is
//! at, or the dictionary built at load where the goal's arguments or its bracket fix the
//! instance. The goal rides in a citation marker that carries them. Each rule a row reaches
//! its callee through declares `[A]` and the callee's guard; until 060.1 stage 2 none did,
//! and the marker held forward slots — parameters the clause took from whoever cited it,
//! declared nowhere. The rows check the answers those gave.
//!
//! BACK-OUT, measured one axis at a time (each a temporary switch in one build, removed):
//!  * [P] the pass off — no goal carries anything: every row through a rule answers the
//!    callee's own (`-1`), the recursion rows `(0, 0)`, every bracket row reads all
//!    instances, and the bracket refusals load;
//!  * [D] a goal passing nothing where its clause declares the requirement — every row
//!    through a rule but the bracket rows;
//!  * [B] a bracket's instance not built — the decision-B rows;
//!  * [M] the edge reading a goal's argument type alone, not met with its column's — the
//!    decision-B rows, and the row (g) refusals, which then name no column;
//!  * [X] no refusal of an unread bracket — the two refusal rows;
//!  * [U] no refusal of a citation whose goal leaves a parameter of its callee's sort free —
//!    the row (g) refusals.
//!
//! The direct citations, a goal at literals and a goal whose callee takes nothing pass under
//! every axis, by design: they are the controls. So does every row with a recursive goal's
//! own hand-on backed out: the recursion rows declare the requirement, and the declared route
//! passes it first.

use anthill_core::eval::Value;

const ORD_PRELUDE: &str = r#"
  import anthill.prelude.{Int64, String, List, Bool, Error, EmptyStream, Relation, Ord, WeakOrd, PartialOrd, PartialEq, Eq}
  import anthill.prelude.List.{nil, cons}
  import anthill.reflect.{SortDomain, SortDomainFill}

  sort Ascending
    import anthill.prelude.Numeric.{sub}
    provides Ord[T = Int64]
    operation compare(a: Int64, b: Int64) -> Int64 = sub(a, b)
  end
  sort Descending
    import anthill.prelude.Numeric.{sub}
    provides Ord[T = Int64]
    operation compare(a: Int64, b: Int64) -> Int64 = sub(b, a)
  end
  sort Util
    operation sign[A](x: A, y: A) -> Int64 requires WeakOrd[T = A] = WeakOrd.compare(x, y)
  end
  sort Pr[T]
    entity pr(a: T, b: T)
  end
"#;

fn program(ns: &str, body: &str) -> String {
    format!("namespace {ns}\n{ORD_PRELUDE}\n{body}end\n")
}

/// An operation of `ns` returning an `Int64`; a trap fails the row at its own call.
fn int(interp: &mut anthill_core::eval::Interpreter, ns: &str, op: &str) -> i64 {
    match interp.call(&format!("{ns}.{op}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Ok(Value::Int(n)) => n,
        other => panic!("{op}: expected an Int64, got {other:?}"),
    }
}

/// `driver[A](x: A, y: A) requires WeakOrd[T = A], SortDomain[T = A] = <rule>(x, y).head.c`, and
/// its two rivals' calls at `(1, 5)`: `Descending` answers `4`, `Ascending` `-4`, `Int64`'s own
/// `-1`. The cited columns are typed at `A`, so the citation passes `A`'s `SortDomain`, which the
/// driver holds (077 S3.5d: without it the citation is refused at load).
fn cite_pair(op: &str, rule: &str) -> String {
    format!(
        "  operation {op}[A](x: A, y: A) -> Int64 effects {{Error, Error[EmptyStream]}}\n    \
         requires WeakOrd[T = A], SortDomain[T = A] = {rule}(x, y).head.c\n  \
         operation {op}D() -> Int64 effects {{Error, Error[EmptyStream]}} =\n    \
         {op}[A = Int64, WeakOrd = Descending](1, 5)\n  \
         operation {op}A() -> Int64 effects {{Error, Error[EmptyStream]}} =\n    \
         {op}[A = Int64, WeakOrd = Ascending](1, 5)\n"
    )
}

fn pair(interp: &mut anthill_core::eval::Interpreter, ns: &str, op: &str) -> (i64, i64) {
    (int(interp, ns, &format!("{op}D")), int(interp, ns, &format!("{op}A")))
}

/// THE TICKET'S PROGRAM. `outer` has no condition of its own and calls `cmp`, whose condition
/// is `compare`'s: cited through `outer`, `cmp` is handed the rival its caller chose, and so
/// through a second rule (`outer2`). Uncited, `outer` derives `Int64`'s own and hands it to
/// `cmp`. FAILS under [P] and [D]: `(-1, -1)` through `outer` and `outer2`. The direct citation
/// `(4, -4)` and the uncited `-1` pass under every axis — the controls.
#[test]
fn a_rule_goal_hands_its_callee_the_callers_dictionary() {
    let ns = "atvc1.ord";
    let body = format!(
        "  rule cmp[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)\n  \
         rule outer[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], cmp(?a, ?b, ?c)\n  \
         rule outer2[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], outer(?a, ?b, ?c)\n{}{}{}  \
         operation plain() -> Int64 effects {{Error, Error[EmptyStream]}} = outer(1, 5).head.c\n",
        cite_pair("viaCmp", "cmp"),
        cite_pair("viaOuter", "outer"),
        cite_pair("viaOuter2", "outer2"),
    );
    let mut interp = crate::common::interp_for(&program(ns, &body));
    assert_eq!(pair(&mut interp, ns, "viaCmp"), (4, -4), "CONTROL: cited directly");
    assert_eq!(pair(&mut interp, ns, "viaOuter"), (4, -4), "through `outer`");
    assert_eq!(pair(&mut interp, ns, "viaOuter2"), (4, -4), "through `outer2` and `outer`");
    assert_eq!(int(&mut interp, ns, "plain"), -1, "CONTROL: uncited, `cmp` derives its own");
}

/// EVERY KIND OF READ A CALLEE TAKES, handed on through a rule: a DECLARED requirement (the
/// introducer's guard; it was `?d = require[WeakOrd[T]]`, removed by proposal 060.1 §5), the
/// SLOTS of an operation's own `requires` (`Util.sign`), and a read witnessed by a variable
/// that is no column (`?x` of `?p <=> pr(a: ?x, b: ?y)`), whose instance the callee's clause
/// typing gives from the column the goal binds. FAILS under [P] and [D]: `(-1, -1)` each.
#[test]
fn every_kind_of_read_is_handed_on() {
    let ns = "atvc1.kinds";
    let body = format!(
        "  rule cmpW[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)\n  \
         rule outW[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], cmpW(?a, ?b, ?c)\n  \
         rule cmpS[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], Util.sign(?a, ?b, ?c)\n  \
         rule outS[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], cmpS(?a, ?b, ?c)\n  \
         rule order[A](?p: Pr[T = A], ?c: anthill.prelude.Int64) :- WeakOrd[T = A], ?p <=> pr(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)\n  \
         rule outO[A](?p: Pr[T = A], ?c: anthill.prelude.Int64) :- WeakOrd[T = A], order(?p, ?c)\n{}{}  \
         operation viaO[A](p: Pr[T = A]) -> Int64 effects {{Error, Error[EmptyStream]}}\n    \
         requires WeakOrd[T = A], SortDomain[T = A] = outO(p).head.c\n  \
         operation viaOD() -> Int64 effects {{Error, Error[EmptyStream]}} =\n    \
         viaO[A = Int64, WeakOrd = Descending](Pr.pr(a: 1, b: 5))\n  \
         operation viaOA() -> Int64 effects {{Error, Error[EmptyStream]}} =\n    \
         viaO[A = Int64, WeakOrd = Ascending](Pr.pr(a: 1, b: 5))\n",
        cite_pair("viaW", "outW"),
        cite_pair("viaS", "outS"),
    );
    let mut interp = crate::common::interp_for(&program(ns, &body));
    assert_eq!(pair(&mut interp, ns, "viaW"), (4, -4), "a declared requirement");
    assert_eq!(pair(&mut interp, ns, "viaS"), (4, -4), "an operation's own `requires`");
    assert_eq!(pair(&mut interp, ns, "viaO"), (4, -4), "a read witnessed by a body variable");
}

/// A GOAL IN A CONNECTIVE'S SLOT is handed on as a body goal is: a branch of `|`, a negand.
/// FAILS under [P] and [D]: `ord` `(-1, -1)`, `notGreater` `(1, 1)`.
///
/// AND UNCITED, a negand whose clause's caller passed nothing is decided, alone or in a
/// connective: the clause's guard derives `Int64`'s own, and the negand is handed it. The
/// connective's other goal is a comparison at `A`: it was `Int64.lt(?a, ?b)`, which fixed `A` at
/// `Int64`, and the guarded `A` is rigid in the body since 077 S3.4 (kernel-language §5.3).
#[test]
fn a_goal_in_a_connective_is_handed_on() {
    let ns = "atvc1.conn";
    let body = format!(
        "  rule cmp[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)\n  \
         rule ord[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], cmp(?a, ?b, ?c) | cmp(?b, ?a, ?c)\n  \
         rule notGreater[A](?a: A, ?b: A) :- WeakOrd[T = A], not(cmp(?a, ?b, 4))\n  \
         rule notBoth[A](?a: A, ?b: A) :- WeakOrd[T = A], not(cmp(?a, ?b, 4) & cmp(?b, ?a, -4))\n  \
         rule uncited(1) :- notGreater(1, 5), notBoth(1, 5)\n{}  \
         operation viaNot[A](x: A, y: A) -> Int64 effects {{Error}}\n    \
         requires WeakOrd[T = A], SortDomain[T = A] = notGreater(x, y).takeN(5).length()\n  \
         operation viaNotD() -> Int64 effects {{Error}} = viaNot[A = Int64, WeakOrd = Descending](1, 5)\n  \
         operation viaNotA() -> Int64 effects {{Error}} = viaNot[A = Int64, WeakOrd = Ascending](1, 5)\n",
        cite_pair("viaOrd", "ord"),
    );
    let src = program(ns, &body);
    let mut interp = crate::common::interp_for(&src);
    assert_eq!(pair(&mut interp, ns, "viaOrd"), (4, -4), "a branch of `|`");
    assert_eq!(
        pair(&mut interp, ns, "viaNot"),
        (0, 1),
        "a negand: `Descending` compares `(1, 5)` to 4, `Ascending` to -4",
    );
    let mut kb = crate::common::load_kb_with(&src);
    assert_eq!(
        crate::common::one_definite_int(&mut kb, &format!("{ns}.uncited")),
        Some(1),
        "uncited: `Int64`'s own compares to -1, and the negand is decided",
    );
}

/// A RECURSIVE GOAL HANDS ON WHAT ITS CLAUSE TOOK: each comparing clause declares `[E]` and
/// `WeakOrd[T = E]`, and `sorted(?t)` with `?t` at `List[T = E]` hands on the clause's own
/// requirement. So across a mutual recursion: `evenS` and `oddS` call each other, and each
/// passes the other what it holds, at every turn — `(1, 0)`. FAILS under [P] and [D]: `(0, 0)`
/// each, every level below the top deriving `Int64`'s own. Before 060.1 stage 2 the mutual pair
/// was the stated limit, `(0, 0)`: a forward slot could not cross the recursion.
#[test]
fn a_recursive_goal_hands_on_what_its_clause_took() {
    let ns = "atvc1.rec";
    let body = "  \
        rule sorted(?l: List) :- ?l <=> nil()\n  \
        rule sorted(?l: List) :- ?l <=> cons(?h, nil())\n  \
        rule sorted[E](?l: List[T = E]) :- WeakOrd[T = E], ?l <=> cons(?h, ?t), ?t <=> cons(?h2, ?r), WeakOrd.compare(?h, ?h2, ?c), \
             Int64.lte(?c, 0), sorted(?t)\n  \
        rule evenS(?l: List) :- ?l <=> nil()\n  \
        rule evenS[E](?l: List[T = E]) :- WeakOrd[T = E], ?l <=> cons(?h, ?t), ?t <=> cons(?h2, ?r), WeakOrd.compare(?h, ?h2, ?c), \
             Int64.lte(?c, 0), oddS(?t)\n  \
        rule oddS(?l: List) :- ?l <=> cons(?h, nil())\n  \
        rule oddS[E](?l: List[T = E]) :- WeakOrd[T = E], ?l <=> cons(?h, ?t), ?t <=> cons(?h2, ?r), WeakOrd.compare(?h, ?h2, ?c), \
             Int64.lte(?c, 0), evenS(?t)\n  \
        operation isSorted[A](l: List[T = A]) -> Int64 effects {Error}\n    \
          requires WeakOrd[T = A], SortDomain[T = A] =\n    \
          sorted(l).takeN(1).length()\n  \
        operation isEven[A](l: List[T = A]) -> Int64 effects {Error}\n    \
          requires WeakOrd[T = A], SortDomain[T = A] =\n    \
          evenS(l).takeN(1).length()\n  \
        operation sortedD() -> Int64 effects {Error} = isSorted[A = Int64, WeakOrd = Descending]([5, 3, 1])\n  \
        operation sortedA() -> Int64 effects {Error} = isSorted[A = Int64, WeakOrd = Ascending]([5, 3, 1])\n  \
        operation evenD() -> Int64 effects {Error} = isEven[A = Int64, WeakOrd = Descending]([5, 3, 1, 0])\n  \
        operation evenA() -> Int64 effects {Error} = isEven[A = Int64, WeakOrd = Ascending]([5, 3, 1, 0])\n";
    let mut interp = crate::common::interp_for(&program(ns, body));
    assert_eq!(pair(&mut interp, ns, "sorted"), (1, 0), "the rival reaches every level");
    assert_eq!(pair(&mut interp, ns, "even"), (1, 0), "across a mutual recursion, at every turn");
}

/// A GOAL AT LITERALS is at an instance fixed where it is written: `cmp(1, 5, ?c)` compares
/// `Int64`s, whichever `WeakOrd[T = A]` the citer holds, as `WeakOrd.compare(1, 5)` in an
/// operation body that `requires WeakOrd[T = A]` would. CONTROL, passes under every axis.
#[test]
fn a_goal_at_literals_reads_its_own_instance() {
    let ns = "atvc1.lit";
    let body = "  \
        rule cmp[A](?a: A, ?b: A, ?c: anthill.prelude.Int64) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)\n  \
        rule atLit(?c: anthill.prelude.Int64) :- cmp(1, 5, ?c)\n  \
        operation viaLit[A](x: A) -> Int64 effects {Error, Error[EmptyStream]} requires WeakOrd[T = A] =\n    \
          atLit.head.c\n  \
        operation litD() -> Int64 effects {Error, Error[EmptyStream]} = viaLit[A = Int64, WeakOrd = Descending](1)\n";
    let mut interp = crate::common::interp_for(&program(ns, body));
    assert_eq!(int(&mut interp, ns, "litD"), -1);
}

const BRACKET: &str = r#"
namespace atvc1.br
  import anthill.prelude.{Int64, String, Map, Relation, Error}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
  end
  sort Wrap[T]
    entity wrap(v: T)
    rule el(?x: T) :- src(?x), SortDomain[T]
  end
  sort WI = Wrap[T = Int64]
  fact src(1)
  fact src("a")
  fact src(red)
"#;

fn bracket(rules: &str) -> String {
    format!("{BRACKET}{rules}end\n")
}

/// DECISION B — A SORT'S BRACKET ON A RULE-BODY GOAL IS READ: the goal hands its callee the
/// bracket's instance, so `Wrap[T = Int64].el(?x)` answers `1` alone over `src`'s `1`, `"a"`
/// and `red`, and `Wrap[T = Colour].el(?x)` `red` alone — in a negand too, and through the
/// spellings that are the same goal: an alias fixing the parameter (`WI.el`) and a dot on a
/// written type (`(Wrap[T = Int64]).el`). Each was refused at load from 2827691a, because a
/// rule goal passed its callee nothing. FAILS under [P], [B] and [M]: every instance answers.
/// An operation's goal reads its own bracket as it always did — the control.
///
/// The bare goal `bare(?x) :- Wrap.el(?x)` answered all three under every axis, each value read
/// at its own type. Since 077 S3.5d it is refused at load (question 6 (a) of its design doc): it
/// cites `el` at the type of its untyped column, which no citation of `bare` can say. The repair
/// the refusal names, `bare[A](?x: A)`, answers one instance a citation, as the bracket does; `el`
/// tests a value at its parameter, so `bare` writes `SortDomain[A]` (proposal 077.1 stage 3).
#[test]
fn a_bracket_on_a_rule_body_goal_is_read() {
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&bracket("  rule bare(?x) :- Wrap.el(?x)\n")),
        &["`bare` cites `atvc1.br.Wrap.el` at the type of its column `?x`", "write the type of `?x` in `bare`'s head"],
        "the bare goal",
    );
    let mut kb = crate::common::load_kb_with(&bracket(
        "  rule atInt(?x: Int64) :- Wrap[T = Int64].el(?x)\n  \
         rule atColour(?x: Colour) :- Wrap[T = Colour].el(?x)\n  \
         rule negated(1) :- not(Wrap[T = Int64].el(\"a\"))\n  \
         rule alias(?x: Int64) :- WI.el(?x)\n  \
         rule dotted(?x: Int64) :- (Wrap[T = Int64]).el(?x)\n  \
         rule bare[A](?x: A) :- anthill.reflect.SortDomain[A], Wrap.el(?x)\n  \
         rule bareInt(?x: Int64) :- bare[A = Int64](?x)\n  \
         rule op(?m) :- ?m <=> Map[K = String, V = Int64].empty()\n",
    ));
    let ints = |kb: &mut anthill_core::kb::KnowledgeBase, rel: &str| -> Vec<Option<i64>> {
        crate::common::definite_unary(kb, &format!("atvc1.br.{rel}"))
            .iter()
            .map(|v| crate::common::scalar_int(kb, v))
            .collect()
    };
    for rel in ["atInt", "alias", "dotted"] {
        assert_eq!(ints(&mut kb, rel), [Some(1)], "{rel}: the `Int64` instance alone");
    }
    let colour = crate::common::definite_unary(&mut kb, "atvc1.br.atColour");
    assert_eq!(colour.len(), 1, "the `Colour` instance alone: {colour:?}");
    assert_eq!(crate::common::constructor_qn(&kb, &colour[0]), "atvc1.br.Colour.red");
    assert_eq!(
        crate::common::one_definite_int(&mut kb, "atvc1.br.negated"),
        Some(1),
        "`\"a\"` is no `Int64`, so the negand holds"
    );
    assert_eq!(ints(&mut kb, "bareInt"), [Some(1)], "the bare goal's repair, cited at `Int64`");
    assert_eq!(
        crate::common::definite_unary(&mut kb, "atvc1.br.op").len(),
        1,
        "CONTROL: an operation's goal reads its own bracket"
    );
}

/// WHERE NOTHING READS A BRACKET IT IS REFUSED: on a relation named as a VALUE in a rule
/// body. FAILS under [P] and [X]: it loads. Each advised repair is run: the value written as a
/// goal (the row above), or cited from an operation body, which answers `1`. A goal of a spec's
/// rule at a CONCRETE bracket, `SortDomainFill[T = Colour].fill(?x)`, was refused here too, as a
/// relation with no clause of its own. Since proposal 077 S3.1 it reads the dictionary built at
/// load, and answers both colours, as its advised repair does — a variable typed at the sort,
/// `rule colours(?x: Colour) :- true` (`wi_v69ps_s3_domain_by_head_test`, where the member goals
/// still refused are rowed). That last repair, `filled(?x: Colour) :- colours(?x)`, FAILS under 077
/// S3b.5's [E]: `filled`'s `?x` is a check-only column at `Colour`, and taken as evidence for
/// `colours`' column, which fills, it answers nothing definite.
#[test]
fn a_bracket_nothing_reads_is_refused_and_its_repairs_answer() {
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&bracket("  rule asValue(?v) :- ?v <=> Wrap[T = Int64].el\n")),
        &[
            "type bracket on `atvc1.br.Wrap.el` in a rule body is not read where the relation is no goal",
            "Write it as a goal",
        ],
        "a relation as a value",
    );
    let mut kb = crate::common::load_kb_with(&bracket("  rule filled(?x) :- SortDomainFill[T = Colour].fill(?x)\n"));
    assert_eq!(crate::common::definite_unary(&mut kb, "atvc1.br.filled").len(), 2, "a spec's rule");
    let mut interp = crate::common::interp_for(&bracket(
        "  operation cited() -> Int64 effects {Error} = Wrap[T = Int64].el.takeN(5).length()\n",
    ));
    assert_eq!(int(&mut interp, "atvc1.br", "cited"), 1, "cited from an operation body");
    let mut kb = crate::common::load_kb_with(&bracket(
        "  rule colours(?x: Colour) :- true\n  rule filled(?x: Colour) :- colours(?x)\n",
    ));
    assert_eq!(crate::common::definite_unary(&mut kb, "atvc1.br.filled").len(), 2);
}

const FREE: &str = r#"
namespace atvc1.free
  import anthill.prelude.{Int64, String, Error, EmptyStream}
  import anthill.reflect.{SortDomain, SortDomainFill}
  sort Colour
    entity red
    entity green
    entity blue
  end
  sort Wrap[T]
    entity wrap(v: T)
    rule dom(?x: Wrap[T = T]) :- true
    rule again(?y: Wrap) :- dom(?y)
    rule againT(?y: Wrap[T = T]) :- dom(?y)
    rule again2(?z: Wrap) :- again(?z)
    rule el(?x: T) :- src(?x), SortDomain[T]
    rule twice(?y: Wrap) :- dom(?y), dom(?y)
    rule twice(?y: Wrap) :- dom(?y)
  end
  fact src(1)
  fact src("a")
  fact src(red)
  rule anyDom(?y: Wrap) :- Wrap.dom(?y)
"#;

fn free(ops: &str) -> String {
    format!("{FREE}  sort Program\n{ops}  end\nend\n")
}

/// `operation <name>() -> Int64 … = <expr>`, for [`free`].
fn free_op(name: &str, expr: &str) -> String {
    format!("    operation {name}() -> Int64 effects {{Error, Error[EmptyStream]}} = {expr}\n")
}

/// ROW (g) — A CITATION THROUGH A GOAL THAT REACHES ITS CALLEE WITH A PARAMETER NOTHING TYPES IS
/// REFUSED, at the citation (user, 2026-11-04): `again`'s `?y` has no type of its own, so the
/// goal `dom(?y)` reaches `dom` with `Wrap`'s `T` free, and the bracket on `Wrap[T =
/// Colour].again` fixes nothing `again` reads. It is the refusal the goal written as a
/// citation in an operation gets (`Wrap.dom` with no bracket). Refused: the bracket, no
/// bracket, two rules deep, a rule outside the sort, a bracket at a caller's own parameter, and
/// a relation reaching `dom` from three goals in two clauses (refused once). The clause is not
/// refused: a citation that types the goal's argument answers — the column's type written
/// (`againT`, 3), a value for it (1, two rules deep too, and outside the sort), the caller's own
/// parameter carried by the value (1). FAILS under [M]: the refusals say "a variable of its body
/// that nothing types", naming no column. FAILS under [U]: every refused program loads, and each
/// floundered at run time (measured). The answering rows pass under every axis.
///
/// SINCE 060.1 §9 (WI-20261127-DAPCN S2) a citation fixes the types of the relation it cites
/// or is refused (`refuse_unfixed_citation`): where the cited column's type holds the free `T`
/// — `again`'s `?y` is a `Wrap[T = ?]` — that is the refusal, at the same citation, naming the
/// column.
///
/// SINCE 077 S3.5d a clause whose goal cites a typed column at a type the clause holds no
/// `SortDomain` at is refused at load, cited or not, once (question 6 (a) of its design doc). Row
/// (g)'s citations of such a clause were refused at the citation; each is refused at the clause
/// now, and the citation adds nothing: a column passed whole to goals under `|`, each typing it
/// for its branch alone (`againOr`, its column named); a goal over facts at an untyped column
/// (`bare`, which answered 3 before, as each value's type was read off the value); a column
/// inside a construction (`dom(wrap(?v))`, its column named). With `?y`'s type written,
/// `againOr(?y: Self)`, cited at `Colour` each branch answers its three values. FAILS with
/// S3.5d's rule-body refusal backed out: the three clauses load, and their citations are refused
/// as row (g)'s were.
///
/// A goal on a relation of the clause's own sort stands at the clause's instance, as an
/// operation's sibling call does: `rule counted(1) :- dom(?w)` reads `dom` at `counted`'s own `T`.
/// From S3.5d until 077 S3b.6b+ it was refused at the clause, naming the sort's `T`, which no
/// column of `counted` carried. Since S3b.6b+ a rule takes the `SortDomain` there implicitly
/// (decided with the user 2026-12-12), and each citation fills it: `Wrap[T = Colour].counted`
/// answers `Colour`'s three, and `countedOr`, whose two branches each read `dom`, six. With a
/// column at `T`, `counted(1, ?w: Self)`, it answers the same. FAILS under S3b.6b+'s [I] and [S]
/// (`wi_v69ps_s3b6p_implicit_domain_test`): the two clauses are refused again, and under its [G]
/// the citations are refused, "is given a variable of its body that nothing types".
#[test]
fn a_citation_through_a_goal_that_leaves_a_parameter_free_is_refused() {
    let at_the_column = [
        ("Wrap[T = Colour].again.takeN(5).length()", "probe", "again", "y"),
        ("Wrap.again.takeN(5).length()", "noBracket", "again", "y"),
        ("Wrap[T = Colour].again2.takeN(5).length()", "twoDeep", "again2", "z"),
        ("anyDom.takeN(5).length()", "outside", "anyDom", "y"),
        ("Wrap[T = Colour].twice.takeN(5).length()", "twice", "twice", "y"),
    ];
    for (expr, name, clause, column) in at_the_column {
        let errs = crate::common::load_errors_of(&free(&free_op(name, expr)));
        assert_eq!(errs.len(), 1, "{name}: one refusal, got {errs:?}");
        crate::common::assert_refused_naming(
            &errs,
            &[&format!("`{clause}`'s column `{column}`"), "left open at this citation", "its `T`"],
            name,
        );
    }
    let errs = crate::common::load_errors_of(&free(
        "    operation atB[A]() -> Int64 effects {Error, Error[EmptyStream]} requires SortDomain[T = A] =\n      \
         Wrap[T = A].again.takeN(5).length()\n",
    ));
    assert_eq!(errs.len(), 1, "a bracket at the caller's parameter: {errs:?}");
    crate::common::assert_refused_naming(&errs, &["`again`'s column `y`", "left open at this citation"], "atB");

    // 077 S3.5d — refused at the clause, once, cited or not.
    let in_wrap = |clause: &str, op: &str| {
        free(op).replace("    rule twice(?y: Wrap) :- dom(?y), dom(?y)\n", &format!("    {clause}\n    rule twice(?y: Wrap) :- dom(?y), dom(?y)\n"))
    };
    let at_the_clause = [
        (
            in_wrap("rule againOr(?y) :- dom(?y) | dom(?y)", ""),
            in_wrap("rule againOr(?y) :- dom(?y) | dom(?y)", &free_op("orGoal", "Wrap[T = Colour].againOr.takeN(5).length()")),
            "`againOr` cites `atvc1.free.Wrap.dom` at the type of its column `?y`, which it leaves open",
        ),
        (
            free("").replace("  rule anyDom(?y: Wrap) :- Wrap.dom(?y)\n", "  rule anyDom(?y: Wrap) :- Wrap.dom(?y)\n  rule bare(?x) :- Wrap.el(?x)\n"),
            free(&free_op("facts", "bare.takeN(5).length()"))
                .replace("  rule anyDom(?y: Wrap) :- Wrap.dom(?y)\n", "  rule anyDom(?y: Wrap) :- Wrap.dom(?y)\n  rule bare(?x) :- Wrap.el(?x)\n"),
            "`bare` cites `atvc1.free.Wrap.el` at the type of its column `?x`, which it leaves open",
        ),
        (
            in_wrap("rule inner(?v) :- dom(wrap(?v))", ""),
            in_wrap("rule inner(?v) :- dom(wrap(?v))", &free_op("inner", "Wrap[T = Colour].inner.takeN(5).length()")),
            "`inner` cites `atvc1.free.Wrap.dom` at the type of its column `?v`, which it leaves open",
        ),
    ];
    for (uncited, cited, words) in at_the_clause {
        for src in [uncited, cited] {
            let errs = crate::common::load_errors_of(&src);
            assert_eq!(errs.len(), 1, "one refusal, at the clause: {errs:?}");
            crate::common::assert_refused_naming(&errs, &[words], words);
        }
    }
    for clause in ["rule counted(1, ?w: Self) :- dom(?w)", "rule counted(1) :- dom(?w)"] {
        let counted = in_wrap(clause, &free_op("countedCited", "Wrap[T = Colour].counted.takeN(5).length()"));
        let mut interp = crate::common::interp_for(&counted);
        assert_eq!(int(&mut interp, "atvc1.free.Program", "countedCited"), 3, "{clause}: `Colour`'s three");
    }
    let counted_or = in_wrap(
        "rule countedOr(1) :- dom(?w) | dom(?w)",
        &free_op("countedOr", "Wrap[T = Colour].countedOr.takeN(9).length()"),
    );
    let mut interp = crate::common::interp_for(&counted_or);
    assert_eq!(int(&mut interp, "atvc1.free.Program", "countedOr"), 6, "`Colour`'s three in each branch");
    let again_or = in_wrap(
        "rule againOr(?y: Self) :- dom(?y) | dom(?y)",
        &free_op("orGoal", "Wrap[T = Colour].againOr.takeN(10).length()"),
    );
    let mut interp = crate::common::interp_for(&again_or);
    assert_eq!(int(&mut interp, "atvc1.free.Program", "orGoal"), 6, "with `?y` typed, `Colour`'s three in each branch");

    let ops = [
        free_op("typed", "Wrap[T = Colour].againT.takeN(5).length()"),
        free_op("valued", "Wrap.again(wrap(red)).takeN(5).length()"),
        free_op("valuedDeep", "Wrap.again2(wrap(red)).takeN(5).length()"),
        free_op("valuedOutside", "anyDom(wrap(red)).takeN(5).length()"),
        "    operation at[A](w: Wrap[T = A]) -> Int64 effects {Error, Error[EmptyStream]} \
         requires SortDomain[T = A] = Wrap.again(w).takeN(5).length()\n"
            .to_string(),
        free_op("rigid", "at[A = Colour](wrap(red))"),
    ]
    .concat();
    let mut interp = crate::common::interp_for(&free(&ops));
    let ns = "atvc1.free.Program";
    assert_eq!(int(&mut interp, ns, "typed"), 3, "the column's type written");
    for op in ["valued", "valuedDeep", "valuedOutside", "rigid"] {
        assert_eq!(int(&mut interp, ns, op), 1, "{op}: a value types the column");
    }
}

/// A LATER LOAD THAT GIVES A CALLEE ANOTHER CLAUSE routes its callers' goals again: `cmp`'s
/// layout gains the new clause's guard, `outer`'s marker is routed for it, and the citation is
/// handed on through `outer` to both clauses, each position `outer`'s own guard. FAILS under [P]
/// and [D]. Before the stale marker was routed again, a marker one slot short of its callee's
/// layout reached the resolver.
#[test]
fn a_later_load_routes_a_goal_again_for_its_callees_new_clause() {
    let ns = "atvc1.later";
    let body = format!(
        "  rule cmp[A](?a: A, ?b: A, ?c: Int64) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)\n  \
         rule outer[A](?a: A, ?b: A, ?c: Int64) :- WeakOrd[T = A], cmp(?a, ?b, ?c)\n{}  \
         operation count[A](x: A, y: A) -> Int64 effects {{Error}}\n    \
         requires WeakOrd[T = A], SortDomain[T = A] = outer(x, y).takeN(5).length()\n  \
         operation countD() -> Int64 effects {{Error}} = count[A = Int64, WeakOrd = Descending](1, 5)\n",
        cite_pair("viaOuter", "outer"),
    );
    let mut kb = crate::common::load_kb_with(&program(ns, &body));
    let outer = kb.rule_id_by_qn(&format!("{ns}.outer")).expect("`outer` is loaded");
    let frame = kb.rule_globals(outer).len();
    let later = format!(
        "namespace {ns}\n  import anthill.prelude.{{Int64, WeakOrd}}\n  \
         rule cmp[A](?a: A, ?b: A, ?c: Int64) :- WeakOrd[T = A], WeakOrd.compare(?b, ?a, ?c)\nend\n"
    );
    crate::common::expect_loaded(crate::common::load_in_a_later_call(
        &mut kb,
        &later,
        Default::default(),
    ));
    assert_eq!(
        kb.rule_globals(outer).len(),
        frame,
        "the re-routed goal passes `outer`'s own guard to the new clause too",
    );
    let mut interp = anthill_core::eval::Interpreter::new(kb);
    anthill_core::eval::builtins::register_standard_builtins(&mut interp);
    assert_eq!(int(&mut interp, ns, "viaOuterD"), 4, "the first clause, through `Descending`");
    assert_eq!(int(&mut interp, ns, "countD"), 2, "both clauses answer");
}

/// AN OPERATION BODY CITES THROUGH AN ALIAS as the rule-body goal `WI.el(?x)` does: a relation
/// named through `sort WI = Wrap[T = Int64]` as the receiver of a further dot is cited at the
/// alias's parameters, as the whole name `WI.el` and the applied `WI.el()` are. FAILS on the tree
/// before (measured on 97973301): `WI.el.takeN(5)` was refused, "type parameter `T` of `Wrap` is
/// not determined at this citation". The bare `Wrap.el.takeN(5)` stays refused for it — the
/// control.
#[test]
fn an_operation_body_cites_through_an_alias_as_a_goal_does() {
    let mut interp = crate::common::interp_for(&bracket(
        "  operation viaAlias() -> Int64 effects {Error} = WI.el.takeN(5).length()\n  \
         operation viaAliasApplied() -> Int64 effects {Error} = WI.el().takeN(5).length()\n",
    ));
    assert_eq!(int(&mut interp, "atvc1.br", "viaAlias"), 1);
    assert_eq!(int(&mut interp, "atvc1.br", "viaAliasApplied"), 1);
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&bracket(
            "  operation bare() -> Int64 effects {Error} = Wrap.el.takeN(5).length()\n",
        )),
        &["is not determined at this citation of `atvc1.br.Wrap.el`"],
        "CONTROL: nothing fixes `T`",
    );
}

/// A RESIDUAL IS PRINTED AS WRITTEN: a goal riding in its citation marker, delayed and left
/// undischarged, prints as the goal it carries — `not(cmp(1, 5, ?_))`, the residual of a
/// negand held open by its anonymous variable. FAILS with the printer's marker reading backed
/// out: it prints the marker, `not(__within_requirements(cmp(1, 5, ?_), cmp, …))`.
#[test]
fn a_residual_goal_prints_as_written() {
    use anthill_core::kb::resolve::ResolveConfig;
    use anthill_core::kb::term::{Term, Var};
    use anthill_core::persistence::print::TermPrinter;
    let mut kb = crate::common::load_kb_with(
        "namespace atvc1.res\n  import anthill.prelude.{Int64, WeakOrd}\n  \
         rule cmp[A](?a: A, ?b: A, ?c: Int64) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)\n  \
         rule notCmp(1) :- not(cmp(1, 5, ?))\nend\n",
    );
    let sym = kb.try_resolve_symbol("atvc1.res.notCmp").expect("`notCmp` is loaded");
    let x = kb.intern("x");
    let x = kb.fresh_var(x);
    let x = kb.alloc(Term::Var(Var::Global(x)));
    let goal = kb.alloc(Term::Fn {
        functor: sym,
        pos_args: smallvec::SmallVec::from_elem(x, 1),
        named_args: smallvec::SmallVec::new(),
    });
    let solutions = kb.resolve(&[goal], &ResolveConfig::default()).expect("the query types");
    let printer = TermPrinter::new(&kb);
    let printed: Vec<String> = solutions
        .iter()
        .flat_map(|sol| sol.residual.iter().map(|g| printer.print_value(g)))
        .collect();
    // The second is what the `fill` of the anonymous variable, an `Int64`, waits for.
    assert_eq!(printed, ["not(cmp(1, 5, ?_))", "is_int64(?_)"], "the residual as written");
}

const PATTERN: &str = r#"
namespace atvc1.pat
  import anthill.reflect.{TypeValue, SortDomain, SortDomainFill}
  import anthill.prelude.{Int64, String, List, Error, Result}

  -- `Base` declares no constructor: a `requires` naming one is refused (proposal 074 stage 5).
  sort Base
  end
  -- A provider of `Base`: a `requires` searches for one (077 S3b.6b++, one search).
  sort BaseProvider
    provides Base
  end
  sort Boom
    requires Base
    entity boom(why: String)
  end
  sort Other
    requires Base
    entity other(n: Int64)
  end

  operation raiseEither[P](p: P, n: Int64) -> Int64 effects {Error[P], Error[Other]}
      requires TypeValue[T = P] =
    if n < 0 then Error.raise(p) else Error.raise(other(n))

  operation catchP[P](p: P, n: Int64) -> Result[E = P, T = Int64] effects {Error[Other]}
      requires TypeValue[T = P] =
    Error.reify[T1 = P](lambda () -> raiseEither(p, n))

  rule either[P](?p: P, ?n: Int64, ?r: Result[E = P, T = Int64]) :- TypeValue[T = P], catchP(?p, ?n, ?r)
  rule outer[P](?p: P, ?n: Int64, ?r: Result[E = P, T = Int64]) :- TypeValue[T = P], either(?p, ?n, ?r)

  operation viaEither[P](p: P, n: Int64) -> Int64 effects {Error}
      requires TypeValue[T = P], SortDomain[T = P] = either(p, n).takeN(5).length()
  operation viaOuter[P](p: P, n: Int64) -> Int64 effects {Error}
      requires TypeValue[T = P], SortDomain[T = P] = outer(p, n).takeN(5).length()

  operation directCaught() -> Int64 effects {Error} = viaEither[P = List[T = Int64]]([], 0 - 1)
  operation outerCaught() -> Int64 effects {Error} = viaOuter[P = List[T = Int64]]([], 0 - 1)
  operation outerDeclined() -> Int64 effects {Error} = viaOuter[P = List[T = Int64]]([], 7)

  operation wideDirect() -> Int64 effects {Error} = either[P = Base](boom("b"), 7).takeN(5).length()
  operation wideOuter() -> Int64 effects {Error} = outer[P = Base](boom("b"), 7).takeN(5).length()
  operation narrowOuter() -> Int64 effects {Error} = viaOuter[P = Boom](boom("b"), 7)
end
"#;

/// THE PATTERN EVIDENCE: a caller's `TypeValue` reaches an `Error.reify` two rules down (its
/// `TypePattern` until 077 S3b made the one spec `TypeValue`). The
/// reify is in `catchP`, which `either` cites and `outer` reaches through `either`; the payload
/// `[]` carries no element type, so the clause cannot build `TypeValue[T = List[T = Int64]]`
/// from the value, and only the operation's `requires` has it. Raised at `n < 0`, the `[]` is
/// caught: one answer, cited directly and through `outer`. Raised at `n = 7`, `other(n: 7)` is
/// outside `reify[T1 = P]` and is not caught, through `outer` too. FAILS under [P] and [D]:
/// `outerCaught` answers 0, as the binary before this ticket answers it, and so does
/// `outerDeclined`. `directCaught` (S2's citation) passes under every axis — the control.
#[test]
fn a_callers_pattern_reaches_a_reify_through_a_rule() {
    let mut interp = crate::common::interp_for(PATTERN);
    let ns = "atvc1.pat";
    assert_eq!(int(&mut interp, ns, "directCaught"), 1, "cited directly");
    assert_eq!(int(&mut interp, ns, "outerCaught"), 1, "through `outer`");
    other_escapes(&mut interp, ns, "outerDeclined");
}

/// A raise of `other(n: 7)` that no pattern on the way admits.
fn other_escapes(interp: &mut anthill_core::eval::Interpreter, ns: &str, op: &str) {
    match interp.call(&format!("{ns}.{op}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
        Err(e) => {
            let e = format!("{e:?}");
            assert!(e.contains("other(n: 7)"), "{op}: the `Other` is not caught: {e}");
        }
        Ok(v) => panic!("{op}: the `Other` is not caught, got {v:?}"),
    }
}

/// A PATTERN WIDER THAN THE PAYLOAD'S TYPE: `Boom` and `Other` both refine `Base`, and the
/// caller chooses `P = Base` with the payload `boom("b")` (each operation cites the rule at `Base`
/// itself: `viaEither` is callable only at a type that provides `SortDomain`, which `Base` does not
/// since proposal 077.1 stage 3). At `n = 7` the thunk raises
/// `other(n: 7)`, which `Base` admits and `Boom` does not: caught cited directly and through
/// `outer`, and the caught `err(error: other(n: 7))` is a `Result[E = Base]`, the clause's `P`
/// being the citation's (060.1 §8.10). FAILS under [P] and [D]: through `outer` the clause reads
/// the pattern off the value, `Boom`, and `other(n: 7)` escapes, as on the binary before this
/// ticket. `Base` declares no constructor since proposal 074 stage 5 (WI-20261113-DY84V), so
/// it has no derived domain and the result column checks the caught `Other` as a value of an
/// abstract sort is checked, its conformance; with constructors, `Base` was a derived domain
/// and the row went through the refining case of its `fill`, removed with the stage (it failed,
/// `wideDirect` and `wideOuter` answering 0, with that case backed out). `narrowOuter` (`P =
/// Boom`, the `Other` not caught) passes under every axis.
#[test]
fn a_callers_wider_pattern_reaches_a_reify_through_a_rule() {
    let mut interp = crate::common::interp_for(PATTERN);
    let ns = "atvc1.pat";
    other_escapes(&mut interp, ns, "narrowOuter");
    assert_eq!(int(&mut interp, ns, "wideDirect"), 1, "`Base` admits the `Other`, cited directly");
    assert_eq!(int(&mut interp, ns, "wideOuter"), 1, "`Base` admits the `Other`, through `outer`");
}
