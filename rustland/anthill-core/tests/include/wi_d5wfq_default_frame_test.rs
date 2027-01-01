//! WI-20261103-D5WFQ — A RECEIVER-LESS CALL OF A SPEC'S DEFAULT BODY IS REFUSED WHERE ITS
//! BRACKET NAMES NO ONE INSTANCE, AND IS READ AT THE REQUIREMENT IT IS ANSWERED BY.
//!
//! Measured on 372ec4fa, the two programs below.
//!
//! 1. `Pc2[C = Bag].both()` beside `WInt provides Pc2[C = Bag, Element = Int64]` and `WStr
//!    provides Pc2[C = Bag, Element = String]` loaded clean and died "operation has no body:
//!    Pc2.emp" (floundered in a rule): the provisions answering the bracket's `C` say its
//!    `Element` apart, so nothing completed it, and the refusal of a bracket naming no
//!    instance asked only a complete one. Now the bracket is refused where it is written,
//!    naming the parameter and the providers (`OpenSlotsNamedApart::of_bracket`), in an
//!    operation body, a const, and a rule body's call, which is typed as an operation body is
//!    (068 §3) — so is a full bracket at an instance nothing provides, refused before in an
//!    operation body alone.
//!
//! 2. Under `sort Sat[C] requires Pc2[C = C, Element = Bit]`, the default `both() -> C
//!    requires Unit[T = Element]` called as `Pc2.both()` — in a rule, and in an operation body
//!    — was entered with no `__req_unit` once `Unit` had a second provider: the call's
//!    `Element` was left open, so its own requirement was `Unit[T = ?]`, stamped nothing, and
//!    the derivation from the argument values (there are none) could not choose. Now the
//!    parameters the call leaves open are those the requirement answering it writes
//!    (`bind_params_the_requirement_says`) — the deferral's entry in an operation body, the
//!    one requirement of the spec the rule's sort writes in a rule — so the requirement is
//!    `Unit[T = Bit]` and is stamped; the woven route carries the stamps to the default it
//!    enters (`WovenDispatch::Dispatched.stamps`).
//!
//! 3. The same, where the requirement writes `Element` as the caller's own parameter (`sort
//!    GSat[C, E] requires Pc2[C = C, Element = E]`, `viaG[X, Y]() requires Pc2[C = X, Element
//!    = Y]`), measured on c0444525: in an operation body the call died `__req_unit not bound`
//!    whether or not the caller declared `requires Unit[T = E]`, and its rule twin floundered
//!    at `find_dictionary(Pc2, …)`. Now the parameter is read at the body's rigid for it
//!    (`bind_params_the_requirement_says`, at any depth), so the call's own requirement is
//!    `Unit[T = E]`, forwarded from the caller where it holds one, and refused where the
//!    caller holds none, naming the clause to add (WI-20261216-P0R3N, kernel-language §8.7;
//!    from WI-20260909-SM910 until then a call through the caller's dictionary of `Pc2` owed
//!    the body's `requires` nothing, each provision taking the body owing it instead). In a
//!    rule, the citation's bracket writes `E`, which no column mentions: it reaches the route
//!    of the clause's read of `Pc2` (`bracket_params_no_column_reads`), and the call carries
//!    the clause's read of its sort's `Unit[T = E]` after that dictionary
//!    (`own_conditions_of_dispatched_call`), which the citation fills. Until P0R3N it was
//!    passed by the provider's provision where the default was entered
//!    (`push_spec_body_slots`), and read off the arguments until WI-20261105-89J6K.
//!
//! 4. A citation at an instance where nothing provides the cited sort's requirement —
//!    `Sat[C = Foo].model(foo())` under `sort Sat[C] requires Pc2[C = C, Element = Bit]`,
//!    measured on e93e17e2 — loaded and floundered at `find_dictionary(Pc2, …)` when run,
//!    while a call of the sort's operation there is refused at load (§5.2): the route of the
//!    clause's read found no provision and routed nothing, silently. Now it is refused where
//!    it is written, naming the requirement (`CarriedMisfit::Unprovided`). So is a citation at
//!    a caller's own parameter its `requires` does not cover (`GSat[C = Bag, E = Y]` in
//!    `a[Y]()`), whose read is now routed from that `requires` where it does; and one that
//!    fixes nothing for a parameter no column mentions and the read needs (`GSat[C =
//!    Bag].model(…)`, `CarriedMisfit::Unfixed`), refused as an unfixed citation parameter is
//!    (§8.1). Each loaded and floundered when run.
//!
//! ## Back-out
//!
//! Measured 2026-11-03 in one build, a temporary switch each:
//!
//! - the bracket's refusal out (`OpenSlotsNamedApart::of_bracket` not asked): every row of
//!   `a_bracket_the_provisions_say_apart_is_refused` loads clean;
//! - the rule body's call out of the refusal (the block gated on an evaluated body, as
//!   before): its `rule`, `ruleArg`, `ruleIf` and `ruleLambda` rows, and
//!   `a_full_bracket_no_provision_answers_is_refused_in_a_rule`, load clean;
//! - the refusal asked where a requirement of the spec is in scope:
//!   `a_requirement_in_scope_answers_the_bracket` is refused, and so is every woven call
//!   whose `Element` the sort's requirement says — `Pc2[C = ?, Element = Bit]`, which `Bag`
//!   and `Rev` answer naming different `C`s: `the_default_is_read_at_the_requirement_
//!   answering_it` and `wi_me8wr…::a_woven_default_derives_its_own_requirement`;
//! - the deferral's binding out: the operation-body rows of
//!   `the_default_is_read_at_the_requirement_answering_it` (`opSat`, `opRev`, `opNum`,
//!   `opReq`) die `__req_unit not bound`;
//! - the rule sort's binding out, and the woven route's stamps out:
//!   `a_parametric_provision_takes_the_call_sites_evidence` panics `__req_unit not bound`.
//!   The rule rows of `the_default_is_read_at_the_requirement_answering_it` answer either way
//!   since the provision read below: `Bag`'s provision says `Element = Bit` too;
//! - the rigid reading out (the requirement's binding taken where ground, as before):
//!   `the_default_is_read_at_the_callers_parameter` dies `__req_unit not bound`;
//! - the bracket's unopened parameters out of the citation's route: the rows of
//!   `a_rule_reads_the_parameter_its_citation_writes` cited from outside the sort flounder at
//!   `find_dictionary(Pc2, …)` (`ruleInner` answers either way, its citation reads the
//!   enclosing instance);
//! - the provision read out: every row of `a_rule_reads_the_parameter_its_citation_writes`
//!   panics `__req_unit not bound` (the first, `ruleT`, ends the test);
//! - the rule's exemption out (the full bracket refused in a rule whatever its sort
//!   requires): `a_rule_whose_sort_requires_the_instance_is_not_refused`'s rule row is
//!   refused `no impl matches`;
//! - the citation's refusal out (the read left to the routes below, as before): every row of
//!   `a_citation_at_an_instance_nothing_provides_is_refused` loads clean;
//! - the read at a caller's parameter out (the instance asked ground, as before): its
//!   `callerParam` row loads clean;
//! - the unfixed parameter's refusal out: every row of
//!   `a_citation_leaving_a_parameter_its_read_needs_is_refused` loads clean.
//!
//! PASS EITHER WAY, BY DESIGN: `the_full_bracket_and_a_lone_provision_answer` (a bracket that
//! names one instance, by writing it or by one provision completing it), and the
//! operation-body row of `a_rule_whose_sort_requires_the_instance_is_not_refused` (the
//! caller's `requires` covers it, `op_requires_covers_call`),
//! `a_citation_is_refused_once_for_two_reads` (the load reports identical refusals once), and
//! `a_citation_the_caller_supplies_or_a_rule_body_holds_loads`: its rule-body row is a
//! subgoal, which is never typed as a citation (the citation sites are built outside a rule
//! body), so the refusal cannot reach it, and its `generic` row, whose read the caller's
//! `requires` answers, is also answered by the bridge's derivation from the value.
//!
//! NOT COVERED: a rule of `GSat[C, E]` cited at `GSat[C = PBox[T = Bit], E = Bit]` — a
//! provision whose `Element` is its own parameter, under a requirement that writes `Element`
//! as the sort's — panics `__req_unit not bound` where it floundered at `find_dictionary(Pc2,
//! …)` before: neither the clause's typing nor the provision says `Element`, and only the
//! citation knows it.

use anthill_core::eval::value::Value;

const APART: &str = r#"
namespace d5wfq.apart
  import anthill.prelude.{Int64, String, Error, Bool, Function, List}
  import anthill.prelude.List.{length}

  sort Pc2
    sort C = ?
    sort Element = ?
    operation emp() -> C
    operation both() -> C = emp()
  end
  sort Bag
    entity bint
    entity bstr
  end
  sort WInt
    provides Pc2[C = Bag, Element = Int64]
    operation emp() -> Bag = bint()
  end
  sort WStr
    provides Pc2[C = Bag, Element = String]
    operation emp() -> Bag = bstr()
  end
  rule rUse(?b: Bag) :- ?b = bint()
  operation ap(f: Function[(), Bag]) -> Bag = f()

  sort Driver
    operation opFull() -> Bag = Pc2[C = Bag, Element = String].both()
    operation opFullInt() -> Bag = Pc2[C = Bag, Element = Int64].both()
  end
end
"#;

const WOVEN: &str = r#"
namespace d5wfq.woven
  import anthill.prelude.{Int64, Error, List}
  import anthill.prelude.List.{length, nil, cons}

  sort Unit
    sort T = ?
    operation unit() -> T
  end
  sort Bit
    entity t
    entity f
    provides Unit[T = Bit]
    operation unit() -> Bit = t()
  end
  sort Num
    entity num(n: Int64)
    provides Unit[T = Num]
    operation unit() -> Num = num(n: 0)
  end
  sort Pc2
    sort C = ?
    sort Element = ?
    operation fill(xs: List[T = Element]) -> C
    operation both() -> C requires Unit[T = Element] = fill([Unit.unit[T = Element]()])
  end
  sort Bag
    entity bnil
    entity bsome(b: Bit)
    provides Pc2[C = Bag, Element = Bit]
    operation fill(xs: List[T = Bit]) -> Bag = match xs
      case nil() -> bnil()
      case cons(x, rest) -> bsome(b: x)
  end
  sort Rev
    entity rnil
    entity rsome(b: Bit)
    provides Pc2[C = Rev, Element = Bit]
    operation fill(xs: List[T = Bit]) -> Rev = match xs
      case nil() -> rnil()
      case cons(x, rest) -> rsome(b: x)
  end
  sort NBag
    entity nnil
    entity nsome(n: Num)
    provides Pc2[C = NBag, Element = Num]
    operation fill(xs: List[T = Num]) -> NBag = match xs
      case nil() -> nnil()
      case cons(x, rest) -> nsome(n: x)
  end
  sort Sat[C]
    requires Pc2[C = C, Element = Bit]
    rule model(vs: C) :- vs <=> Pc2.both()
    operation m() -> C = Pc2.both()
  end
  sort NSat[C]
    requires Pc2[C = C, Element = Num]
    rule model(vs: C) :- vs <=> Pc2.both()
    operation m() -> C = Pc2.both()
  end
  operation viaReq[X]() -> X requires Pc2[C = X, Element = Bit] = Pc2.both()

  sort Driver
    operation woven() -> Int64 effects {Error} = Sat[C = Bag].model(bsome(b: t())).takeN(5).length()
    operation wovenOther() -> Int64 effects {Error} =
      Sat[C = Bag].model(bsome(b: f())).takeN(5).length()
    operation wovenOpen() -> Int64 effects {Error} = Sat[C = Bag].model.takeN(5).length()
    operation wovenRev() -> Int64 effects {Error} = Sat[C = Rev].model(rsome(b: t())).takeN(5).length()
    operation wovenNum() -> Int64 effects {Error} =
      NSat[C = NBag].model(nsome(n: num(n: 0))).takeN(5).length()
    operation opSat() -> Bag = Sat[C = Bag].m()
    operation opRev() -> Rev = Sat[C = Rev].m()
    operation opNum() -> NBag = NSat[C = NBag].m()
    operation opReq() -> Bag = viaReq[X = Bag]()
  end
end
"#;

/// The requirement answering the call writes `Element` as the caller's own parameter, which a
/// citation's bracket or a call's arguments fix: two providers of `Unit` throughout, three of
/// `Pc2`, a witness among them, and a provision whose `Element` is its own parameter.
const GENERIC: &str = r#"
namespace d5wfq.generic
  import anthill.prelude.{Int64, Error, List}
  import anthill.prelude.List.{length, nil, cons}

  sort Unit
    sort T = ?
    operation unit() -> T
  end
  sort Bit
    entity t
    entity f
    provides Unit[T = Bit]
    operation unit() -> Bit = t()
  end
  sort Num
    entity num(n: Int64)
    provides Unit[T = Num]
    operation unit() -> Num = num(n: 0)
  end
  sort Pc2
    sort C = ?
    sort Element = ?
    operation fill(xs: List[T = Element]) -> C
    operation both() -> C requires Unit[T = Element] = fill([Unit.unit[T = Element]()])
    operation fillOne(xs: List[T = Element]) -> C requires Unit[T = Element] =
      fill([Unit.unit[T = Element]()])
  end
  sort Bag
    entity bnil
    entity bsome(b: Bit)
    provides Pc2[C = Bag, Element = Bit]
    operation fill(xs: List[T = Bit]) -> Bag = match xs
      case nil() -> bnil()
      case cons(x, rest) -> bsome(b: x)
  end
  sort NBag
    entity nnil
    entity nsome(n: Num)
    provides Pc2[C = NBag, Element = Num]
    operation fill(xs: List[T = Num]) -> NBag = match xs
      case nil() -> nnil()
      case cons(x, rest) -> nsome(n: x)
  end
  sort WBag
    entity wnil
    entity wsome(n: Num)
  end
  sort W
    provides Pc2[C = WBag, Element = Num] where
      operation fill(xs: List[T = Num]) -> WBag = match xs
        case nil() -> wnil()
        case cons(x, rest) -> wsome(n: x)
    end
  end
  sort PBox[T]
    entity pnil
    entity psome(x: T)
    provides Pc2[C = PBox[T = T], Element = T] :- Unit[T = T]
    operation fill(xs: List[T = T]) -> PBox[T = T] = match xs
      case nil() -> pnil()
      case cons(x, rest) -> psome(x: x)
  end
  sort GSat[C, E]
    requires Pc2[C = C, Element = E]
    requires Unit[T = E]
    operation m() -> C = Pc2.both()
    rule model(vs: C) :- vs <=> Pc2.both()
    rule modelArg(vs: C) :- vs <=> Pc2.fillOne([])
    operation count() -> Int64 effects {Error} requires anthill.reflect.SortDomain[T = C] = model.takeN(5).length()
  end
  sort OSat[C, E]
    requires Pc2[C = C, Element = E]
    operation m() -> C requires Unit[T = E] = Pc2.both()
  end
  sort Sat[C]
    requires Pc2[C = C, Element = Bit]
    rule model(vs: C) :- vs <=> Pc2.both()
  end
  operation viaG[X, Y]() -> X requires Pc2[C = X, Element = Y], Unit[T = Y] = Pc2.both()

  sort Driver
    operation opBag() -> Bag = GSat[C = Bag, E = Bit].m()
    operation opNum() -> NBag = GSat[C = NBag, E = Num].m()
    operation opWit() -> WBag = GSat[C = WBag, E = Num].m()
    operation opOwn() -> Bag = OSat[C = Bag, E = Bit].m()
    operation opFn() -> Bag = viaG[X = Bag, Y = Bit]()
    operation ruleT() -> Int64 effects {Error} = GSat[C = Bag, E = Bit].model(bsome(b: t())).takeN(5).length()
    operation ruleF() -> Int64 effects {Error} = GSat[C = Bag, E = Bit].model(bsome(b: f())).takeN(5).length()
    operation ruleOpen() -> Int64 effects {Error} = GSat[C = Bag, E = Bit].model.takeN(5).length()
    operation ruleNum() -> Int64 effects {Error} =
      GSat[C = NBag, E = Num].model(nsome(n: num(n: 0))).takeN(5).length()
    operation ruleWit() -> Int64 effects {Error} =
      GSat[C = WBag, E = Num].model(wsome(n: num(n: 0))).takeN(5).length()
    operation ruleInner() -> Int64 effects {Error} = GSat[C = Bag, E = Bit].count()
    operation ruleArg() -> Int64 effects {Error} =
      GSat[C = Bag, E = Bit].modelArg(bsome(b: t())).takeN(5).length()
    operation boxT() -> Int64 effects {Error} = Sat[C = PBox[T = Bit]].model(psome(x: t())).takeN(5).length()
    operation boxF() -> Int64 effects {Error} = Sat[C = PBox[T = Bit]].model(psome(x: f())).takeN(5).length()
  end
end
"#;

/// One provider of `Unit`, and a generic caller holding no `Unit[T = E]`.
const ONE_UNIT: &str = r#"
namespace d5wfq.one
  import anthill.prelude.{List}
  import anthill.prelude.List.{nil, cons}

  sort Unit
    sort T = ?
    operation unit() -> T
  end
  sort Bit
    entity t
    provides Unit[T = Bit]
    operation unit() -> Bit = t()
  end
  sort Pc2
    sort C = ?
    sort Element = ?
    operation fill(xs: List[T = Element]) -> C
    operation both() -> C requires Unit[T = Element] = fill([Unit.unit[T = Element]()])
  end
  sort Bag
    entity bnil
    entity bsome(b: Bit)
    provides Pc2[C = Bag, Element = Bit]
    operation fill(xs: List[T = Bit]) -> Bag = match xs
      case nil() -> bnil()
      case cons(x, rest) -> bsome(b: x)
  end
  sort NoUnit[C, E]
    requires Pc2[C = C, Element = E]
    operation m() -> C = Pc2.both()
  end
  sort Driver
    operation op() -> Bag = NoUnit[C = Bag, E = Bit].m()
  end
end
"#;

/// Citations of a sort's rule whose requirement no provision answers at the cited instance.
const CITE: &str = r#"
namespace d5wfq.cite
  import anthill.prelude.{Int64, Error, Bool}

  sort Pc2
    sort C = ?
    sort Element = ?
    operation emp() -> C
    operation both() -> C = emp()
  end
  sort Bit
    entity t
  end
  sort Bag
    entity bnil
    provides Pc2[C = Bag, Element = Bit]
    operation emp() -> Bag = bnil()
  end
  sort Foo
    entity foo
  end
  sort Sat[C]
    requires Pc2[C = C, Element = Bit]
    rule model(vs: C) :- vs <=> Pc2.both()
  end
  sort GSat[C, E]
    requires Pc2[C = C, Element = E]
    rule model(vs: C) :- vs <=> Pc2.both()
    rule plain(vs: C) :- vs === vs
    operation count() -> Int64 effects {Error} requires anthill.reflect.SortDomain[T = C] = model.takeN(5).length()
  end
  sort DSat[C, E = Bit]
    requires Pc2[C = C, Element = E]
    rule model(vs: C) :- vs <=> Pc2.both()
  end
  operation viaY[Y]() -> Int64 effects {Error} requires Pc2[C = Bag, Element = Y] =
    GSat[C = Bag, E = Y].model(bnil()).takeN(5).length()
  sort Driver
    operation good() -> Int64 effects {Error} = Sat[C = Bag].model(bnil()).takeN(5).length()
    operation written() -> Int64 effects {Error} =
      GSat[C = Bag, E = Bit].model(bnil()).takeN(5).length()
    operation plain() -> Int64 effects {Error} = GSat[C = Bag].plain(bnil()).takeN(5).length()
    operation dflt() -> Int64 effects {Error} = DSat[C = Bag].model(bnil()).takeN(5).length()
    operation dfltBare() -> Int64 effects {Error} = DSat.model(bnil()).takeN(5).length()
    operation inner() -> Int64 effects {Error} = GSat[C = Bag, E = Bit].count()
    operation generic() -> Int64 effects {Error} = viaY[Y = Bit]()
  end
end
"#;

/// A fixture edit whose anchor must occur exactly once: one that has drifted fails here, instead
/// of leaving the program it was meant to change as it was.
trait Swap {
    fn swap(&self, from: &str, to: &str) -> String;
}

impl Swap for str {
    fn swap(&self, from: &str, to: &str) -> String {
        assert_eq!(
            self.matches(from).count(),
            1,
            "the anchor occurs once: {from:?}"
        );
        self.replace(from, to)
    }
}

/// What each entry answered, as `Int` or the entity's constructor name, beside the one it
/// should have: every mismatch reported at once.
fn assert_answers(src: &str, ns: &str, rows: &[(&str, &str)]) {
    let mut interp = crate::common::interp_for(src);
    let wrong: Vec<String> = rows
        .iter()
        .filter_map(|&(entry, want)| {
            let got = match interp.call(&format!("{ns}.Driver.{entry}"), &anthill_core::eval::HostValue::all(&[])).map(|h| h.value) {
                Ok(Value::Int(n)) => n.to_string(),
                Ok(v @ Value::Entity { .. }) => {
                    anthill_core::eval::error::render_raised_payload(interp.kb(), &v)
                }
                other => format!("{other:?}"),
            };
            (got != want).then(|| format!("`{entry}`: expected {want}, got {got}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// `APART` with `decl` written before the driver.
fn apart_with(decl: &str) -> String {
    APART.swap("  sort Driver\n", &format!("{decl}  sort Driver\n"))
}

/// The bracket leaves `Element` out, and the two provisions answering `C = Bag` say it apart:
/// refused at every site that runs the call, each of which loaded and died, or never ran it.
#[test]
fn a_bracket_the_provisions_say_apart_is_refused() {
    let sites = [
        ("op", "  operation op() -> Bag = Pc2[C = Bag].both()\n"),
        ("const", "  const k: Bag = Pc2[C = Bag].both()\n"),
        (
            "opIf",
            "  operation opIf(b: Bool) -> Bag = if b then Pc2[C = Bag].both() else bint()\n",
        ),
        (
            "opLambda",
            "  operation opLambda() -> Bag = ap(lambda () -> Pc2[C = Bag].both())\n",
        ),
        ("rule", "  rule r(?n) :- ?n <=> Pc2[C = Bag].both()\n"),
        (
            "ruleArg",
            "  rule r(?n: Int64) :- rUse(Pc2[C = Bag].both()), ?n = 1\n",
        ),
        (
            "ruleIf",
            "  rule r(?n: Int64) :- rUse(if true then Pc2[C = Bag].both() else bint()), ?n = 1\n",
        ),
        (
            "ruleLambda",
            "  rule r(?n: Int64) :- ?f <=> (lambda () -> Pc2[C = Bag].both()), ?n = 1\n",
        ),
    ];
    let wrong: Vec<String> = sites
        .iter()
        .filter_map(|(site, decl)| {
            let errors = crate::common::load_errors_of(&apart_with(decl));
            let named = errors.len() == 1
                && errors[0].contains("the bracket leaves `Element` unwritten")
                && errors[0].contains("d5wfq.apart.WInt")
                && errors[0].contains("d5wfq.apart.WStr");
            (!named).then(|| format!("{site}: {errors:#?}"))
        })
        .collect();
    assert!(
        wrong.is_empty(),
        "one refusal naming `Element` and both providers; {wrong:#?}"
    );
}

/// A full bracket at an instance nothing provides, in a rule body's call: refused as in an
/// operation body (WI-20261102-ME8WR), where it floundered at run time before.
#[test]
fn a_full_bracket_no_provision_answers_is_refused_in_a_rule() {
    let src = apart_with(
        "  sort Foo\n    entity foo\n  end\n  rule r(?n) :- ?n <=> Pc2[C = Foo, Element = Int64].both()\n",
    );
    let errors = crate::common::load_errors_of(&src);
    assert!(
        errors.len() == 1
            && errors[0].contains("no impl matches")
            && errors[0].contains("C = d5wfq.apart.Foo"),
        "one refusal naming the bracket's instance; got {errors:#?}"
    );
}

/// A rule whose sort requires the instance the bracket names is not refused: the citation
/// supplies its dictionary, as the caller's `requires` does for the operation-body twin, which
/// loads too. Refused at first by the rule body's refusal, which reads no sort's `requires`
/// (found by /code-review).
#[test]
fn a_rule_whose_sort_requires_the_instance_is_not_refused() {
    for body in [
        "    rule r(?n) :- ?n <=> Pc2[C = Foo, Element = Int64].both()\n",
        "    operation g() -> Foo = Pc2[C = Foo, Element = Int64].both()\n",
    ] {
        let src = apart_with(&format!(
            "  sort Foo\n    entity foo\n  end\n  sort Gen\n    \
             requires Pc2[C = Foo, Element = Int64]\n{body}  end\n"
        ));
        let errors = crate::common::load_errors_of(&src);
        assert!(errors.is_empty(), "`{body}` loads clean; got {errors:#?}");
    }
}

/// CONTROL: a bracket that names one instance — written in full, or completed by the one
/// provision answering it — answers as it did.
#[test]
fn the_full_bracket_and_a_lone_provision_answer() {
    assert_answers(
        APART,
        "d5wfq.apart",
        &[("opFull", "bstr"), ("opFullInt", "bint")],
    );
    let lone = APART
        .swap(
            "  sort WStr\n    provides Pc2[C = Bag, Element = String]\n    \
             operation emp() -> Bag = bstr()\n  end\n",
            "",
        )
        .swap(
            "    operation opFull() -> Bag = Pc2[C = Bag, Element = String].both()\n",
            "    operation opFull() -> Bag = Pc2[C = Bag].both()\n",
        );
    assert_answers(&lone, "d5wfq.apart", &[("opFull", "bint")]);
}

/// CONTROL: a requirement of the spec in scope answers what the bracket leaves out, so the
/// bracket is not refused there, and the call runs at the requirement.
#[test]
fn a_requirement_in_scope_answers_the_bracket() {
    let src = apart_with(
        "  sort Gen\n    requires Pc2[C = Bag, Element = String]\n    \
         operation g() -> Bag = Pc2[C = Bag].both()\n  end\n",
    )
    .swap(
        "    operation opFull() -> Bag = Pc2[C = Bag, Element = String].both()\n",
        "    operation opFull() -> Bag = Gen.g()\n",
    );
    assert_answers(&src, "d5wfq.apart", &[("opFull", "bstr")]);
}

/// The default's own `requires Unit[T = Element]`, read at the `Element` the requirement
/// answering the call writes, with two providers of `Unit`: in a rule through the clause's
/// dictionary, in an operation body through the sort's requirement and the operation's own,
/// at two providers of `Pc2` and at a requirement naming the second provider of `Unit`.
#[test]
fn the_default_is_read_at_the_requirement_answering_it() {
    assert_answers(
        WOVEN,
        "d5wfq.woven",
        &[
            ("woven", "1"),
            ("wovenOther", "0"),
            ("wovenOpen", "1"),
            ("wovenRev", "1"),
            ("wovenNum", "1"),
            ("opSat", "bsome(b: t)"),
            ("opRev", "rsome(b: t)"),
            ("opNum", "nsome(n: num(n: 0))"),
            ("opReq", "bsome(b: t)"),
        ],
    );
}

/// An operation body: the requirement answering the call writes `Element` as the caller's
/// parameter, so the call's own requirement is `Unit[T = E]`, which the caller's `requires`
/// answers — the sort's, the operation's own, a generic operation's — at both providers of
/// `Unit`, and at a witness.
#[test]
fn the_default_is_read_at_the_callers_parameter() {
    assert_answers(
        GENERIC,
        "d5wfq.generic",
        &[
            ("opBag", "bsome(b: t)"),
            ("opNum", "nsome(n: num(n: 0))"),
            ("opWit", "wsome(n: num(n: 0))"),
            ("opOwn", "bsome(b: t)"),
            ("opFn", "bsome(b: t)"),
        ],
    );
}

/// The same calls where the caller holds no `Unit[T = E]` are refused, naming it: `both`'s
/// `requires Unit[T = Element]` is the call's to meet, a call through the caller's dictionary of
/// `Pc2` included (WI-20261216-P0R3N, kernel-language §8.7) — in an operation of a sort, a
/// generic operation, a sort with one provider of `Unit`, and a rule, whose sort requires none.
/// Declaring the requirement answers, as `GSat` and `OSat` do above. Until P0R3N each loaded and
/// answered: the requirement was owed by the provision taking the body (WI-20260909-SM910) and
/// resolved where the body was entered (`push_spec_body_slots`); before SM910 each was refused
/// as here, and before WI-20261105-89J6K each loaded and died `__req_unit not bound`.
#[test]
fn a_call_through_the_callers_dictionary_owes_the_bodys_requirement() {
    let decl = "  sort NoUnit[C, E]\n    requires Pc2[C = C, Element = E]\n    \
                operation m() -> C = Pc2.both()\n  end\n  \
                operation viaNo[X, Y]() -> X requires Pc2[C = X, Element = Y] = Pc2.both()\n";
    let drivers = "  sort Driver\n    operation opNoUnit() -> Bag = NoUnit[C = Bag, E = Bit].m()\n    \
                   operation opViaNo() -> Bag = viaNo[X = Bag, Y = Bit]()\n";
    let src = GENERIC.swap("  sort Driver\n", &format!("{decl}{drivers}"));
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&src),
        &["`d5wfq.generic.Unit[T = E]`", "`d5wfq.generic.Unit[T = Y]`"],
        "a call of `both` through `Pc2` with no `Unit`",
    );
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(ONE_UNIT),
        &["`d5wfq.one.Unit[T = E]`"],
        "a call of `both` through `Pc2` with no `Unit`, one provider of it",
    );
    let declared = ONE_UNIT.swap(
        "    requires Pc2[C = C, Element = E]\n    operation m() -> C = Pc2.both()\n",
        "    requires Pc2[C = C, Element = E]\n    requires Unit[T = E]\n    operation m() -> C = Pc2.both()\n",
    );
    assert_answers(&declared, "d5wfq.one", &[("op", "bsome(b: t)")]);
    let rule = GENERIC.swap(
        "  sort Driver\n",
        "  sort RSat[C, E]\n    requires Pc2[C = C, Element = E]\n    \
         rule model(vs: C) :- vs <=> Pc2.both()\n  end\n  sort Driver\n",
    );
    crate::common::assert_refused_naming(
        &crate::common::load_errors_of(&rule),
        &["a requirement of `Unit`", "d5wfq.generic.Pc2.both"],
        "a rule's call of `both` through its sort's `Pc2`, the sort requiring no `Unit`",
    );
}

/// A rule: the citation's bracket writes `E`, which no column of the clause mentions, so the
/// clause's read of `Pc2` is routed at it, and the default entered through that dictionary
/// is given its `Unit` by the call — the clause's read of its sort's `requires Unit[T = E]`,
/// which the citation fills (WI-20261216-P0R3N) — from outside the sort and from a member of it,
/// at two providers of `Pc2`, at a witness, and through a call with an argument.
#[test]
fn a_rule_reads_the_parameter_its_citation_writes() {
    assert_answers(
        GENERIC,
        "d5wfq.generic",
        &[
            ("ruleT", "1"),
            ("ruleF", "0"),
            ("ruleOpen", "1"),
            ("ruleNum", "1"),
            ("ruleWit", "1"),
            ("ruleInner", "1"),
            ("ruleArg", "1"),
        ],
    );
}

/// A provision whose `Element` is its own parameter says no type for it, so the default is
/// read at the call's stamps: the rule sort's requirement writes `Element = Bit`, and the call
/// meets `both`'s `requires Unit[T = Bit]` at that concrete type, where `Bit` provides it. So the
/// provision states nothing for it: written with its condition `Unit[T = T]` or without, both
/// answer (WI-20261216-P0R3N). Until P0R3N the provision owed the body's requirement
/// (WI-20260909-SM910), and without its condition was refused naming `Unit[T =
/// d5wfq.generic.PBox.T]`.
#[test]
fn a_parametric_provision_takes_the_call_sites_evidence() {
    assert_answers(GENERIC, "d5wfq.generic", &[("boxT", "1"), ("boxF", "0")]);
    let unconditional = GENERIC.swap(
        "provides Pc2[C = PBox[T = T], Element = T] :- Unit[T = T]\n",
        "provides Pc2[C = PBox[T = T], Element = T]\n",
    );
    assert_answers(&unconditional, "d5wfq.generic", &[("boxT", "1"), ("boxF", "0")]);
}

/// A citation in an operation body at an instance where nothing provides the cited sort's
/// requirement is refused where it is written, as a call of the sort's operation there is
/// (kernel-language §5.2): the applied citation, the bare one, one in an `if` branch, one whose
/// argument fixes the instance, and a generic sort's `E` written at a type nothing provides
/// `Pc2` at. Each loaded and floundered at `find_dictionary(Pc2, …)` when run.
#[test]
fn a_citation_at_an_instance_nothing_provides_is_refused() {
    let sites = [
        (
            "applied",
            "    operation a() -> Int64 effects {Error} = Sat[C = Foo].model(foo()).takeN(5).length()\n",
            "d5wfq.cite.Pc2[C = d5wfq.cite.Foo, Element = d5wfq.cite.Bit]",
            "d5wfq.cite.Sat",
        ),
        (
            "bare",
            "    operation a() -> Int64 effects {Error} = Sat[C = Foo].model.takeN(5).length()\n",
            "d5wfq.cite.Pc2[C = d5wfq.cite.Foo, Element = d5wfq.cite.Bit]",
            "d5wfq.cite.Sat",
        ),
        (
            "if",
            "    operation a(b: Bool) -> Int64 effects {Error} =\n      \
             if b then Sat[C = Foo].model(foo()).takeN(5).length() else 0\n",
            "d5wfq.cite.Pc2[C = d5wfq.cite.Foo, Element = d5wfq.cite.Bit]",
            "d5wfq.cite.Sat",
        ),
        (
            "argument",
            "    operation a() -> Int64 effects {Error} = Sat.model(foo()).takeN(5).length()\n",
            "d5wfq.cite.Pc2[C = d5wfq.cite.Foo, Element = d5wfq.cite.Bit]",
            "d5wfq.cite.Sat",
        ),
        (
            "generic",
            "    operation a() -> Int64 effects {Error} =\n      \
             GSat[C = Bag, E = Foo].model(bnil()).takeN(5).length()\n",
            "d5wfq.cite.Pc2[C = d5wfq.cite.Bag, Element = d5wfq.cite.Foo]",
            "d5wfq.cite.GSat",
        ),
        (
            "callerParam",
            "    operation a[Y]() -> Int64 effects {Error} =\n      \
             GSat[C = Bag, E = Y].model(bnil()).takeN(5).length()\n",
            "d5wfq.cite.Pc2[C = d5wfq.cite.Bag, Element = ?Y]",
            "d5wfq.cite.GSat",
        ),
    ];
    let wrong: Vec<String> = sites
        .iter()
        .filter_map(|(site, decl, requirement, owner)| {
            let src = CITE.swap("  sort Driver\n", &format!("  sort Driver\n{decl}"));
            let errors = crate::common::load_errors_of(&src);
            let named = errors.len() == 1
                && errors[0].contains(&format!(
                    "requirement `{requirement}` of `{owner}` cannot be supplied for the citation \
                     of `{owner}.model`"
                ));
            (!named).then(|| format!("{site}: {errors:#?}"))
        })
        .collect();
    assert!(
        wrong.is_empty(),
        "one refusal naming the requirement; {wrong:#?}"
    );
}

/// A citation that fixes nothing for a parameter of the cited sort a read of its requirement
/// needs, and no column mentions, is refused naming the parameter and the spelling that fixes
/// it: `E` of `GSat[C = Bag].model(…)`, applied, bare and fixed by the argument alone. Each
/// loaded and floundered at `find_dictionary(Pc2, …)` when run.
#[test]
fn a_citation_leaving_a_parameter_its_read_needs_is_refused() {
    let sites = [
        (
            "applied",
            "    operation a() -> Int64 effects {Error} = GSat[C = Bag].model(bnil()).takeN(5).length()\n",
        ),
        (
            "bare",
            "    operation a() -> Int64 effects {Error} = GSat[C = Bag].model.takeN(5).length()\n",
        ),
        (
            "argument",
            "    operation a() -> Int64 effects {Error} = GSat.model(bnil()).takeN(5).length()\n",
        ),
    ];
    let wrong: Vec<String> = sites
        .iter()
        .filter_map(|(site, decl)| {
            let src = CITE.swap("  sort Driver\n", &format!("  sort Driver\n{decl}"));
            let errors = crate::common::load_errors_of(&src);
            let named = errors.len() == 1
                && errors[0].contains(
                    "type parameter 'E' of `d5wfq.cite.GSat` is not determined at this citation \
                     of `d5wfq.cite.GSat.model`",
                )
                && errors[0].contains("`GSat[E = …].model`");
            (!named).then(|| format!("{site}: {errors:#?}"))
        })
        .collect();
    assert!(wrong.is_empty(), "one refusal naming `E`; {wrong:#?}");
}

/// Two clauses of the cited relation read the requirement: the citation is refused once. Each
/// read is a misfit of its own, and the load reports the identical refusals as one.
#[test]
fn a_citation_is_refused_once_for_two_reads() {
    let src = CITE
        .swap(
            "    rule model(vs: C) :- vs <=> Pc2.both()\n  end\n  sort GSat",
            "    rule model(vs: C) :- vs <=> Pc2.both()\n    \
             rule model(vs: C) :- vs <=> Pc2.emp()\n  end\n  sort GSat",
        )
        .swap(
            "  sort Driver\n",
            "  sort Driver\n    operation a() -> Int64 effects {Error} = \
             Sat[C = Foo].model(foo()).takeN(5).length()\n",
        );
    let errors = crate::common::load_errors_of(&src);
    assert!(
        errors.len() == 1 && errors[0].contains("cannot be supplied for the citation"),
        "one refusal; got {errors:#?}"
    );
}

/// CONTROL: a citation the caller's `requires` covers, and the relation as a subgoal of a rule
/// body — where the requirement is not owed at load (§5.2) — load as before; a citation at a
/// provided instance runs.
#[test]
fn a_citation_the_caller_supplies_or_a_rule_body_holds_loads() {
    for decl in [
        "    operation a() -> Int64 effects {Error} requires Pc2[C = Foo, Element = Bit] =\n      \
         Sat[C = Foo].model(foo()).takeN(5).length()\n",
        "  end\n  rule r(?n: Int64) :- Sat.model(foo()), ?n = 1\n  sort Rest\n",
    ] {
        let src = CITE.swap("  sort Driver\n", &format!("  sort Driver\n{decl}"));
        let errors = crate::common::load_errors_of(&src);
        assert!(errors.is_empty(), "`{decl}` loads clean; got {errors:#?}");
    }
    assert_answers(
        CITE,
        "d5wfq.cite",
        &[
            ("good", "1"),
            ("written", "1"),
            ("plain", "1"),
            ("dflt", "1"),
            ("dfltBare", "1"),
            ("inner", "1"),
            ("generic", "1"),
        ],
    );
}
