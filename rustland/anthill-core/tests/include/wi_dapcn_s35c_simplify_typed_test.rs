//! 077 S3.5c item 5 (060.1 §8.24 (i), question 2 (a), WI-20261127-DAPCN) — `kb.simplify` TYPES
//! ITS TERM, and the rewrite reads its types off that typing.
//!
//! A term handed to `kb.simplify` is typed as eval types a host's call, which is how a file types
//! an operation body (`typing::host_call_env`). A refusal is the answer, an `Err`, and nothing is
//! rewritten. The typing applies the equations a file's typing applies, where it proves they
//! apply. The resolver's rewriter then runs over the typed occurrence, so a typed equation
//! (`?x: T`) reads its bound off the types the typing wrote, and nothing off the value (user,
//! 2026-12-06: "Then this typing should be one for both methods. So (a).").
//!
//! The fixture's law `keep[A](?x: List[T = A], ?y) <=> ?y :- Summable[A]` fires where `?x` is a
//! list of a type that provides `Summable`. `Mk.empty()` is a call: the typing reads it at its
//! declared result, `List[T = Int64]`. Read off the value, a call is no list at all.
//!
//! BACK-OUTS, MEASURED 2026-12-06 (one switch each; this file's rows here, every other
//! `kb.simplify` caller's in 077's design doc, "S3.5c item 5 — built"):
//!
//! | back out | red | green |
//! |---|---|---|
//! | `simplify` rewrites its term untyped, as before | `a_call_is_read_at_its_declared_result`, `a_requirement_nothing_at_the_call_supplies_is_refused`, `a_term_its_typing_refuses_is_refused` | the control |
//! | `simplify` types its term, and rewrites the term as handed in | `a_call_is_read_at_its_declared_result` | the other three |
//! | a requirement the typing parks is no refusal (`type_host_call`) | `a_requirement_nothing_at_the_call_supplies_is_refused` | the other three |

use anthill_core::kb::term::{Literal, Term, TermId};
use anthill_core::kb::KnowledgeBase;
use smallvec::SmallVec;

const SRC: &str = r#"
namespace s35cs.list
  import anthill.prelude.{Int64, Bool, Eq, List}

  sort Summable
    sort T = ?
    requires Eq[T]
  end

  sort Lib
    sort E = ?
    operation {
      keep(x: List[T = E], y: E) -> E
    }
    rule {
      keep_id: keep[A](?x: List[T = A], ?y) <=> ?y :- Summable[A] @[simp]
    }
  end

  sort Mk
    operation empty() -> List[T = Int64] = []
  end

  sort Use
    operation f() -> Int64 = Lib.keep(Mk.empty(), 5)
  end
end

namespace anthill.prelude.Int64
  import anthill.prelude.List
  import s35cs.list.{Summable, Lib}
  provides Summable[T = Int64]
  provides Lib[E = Int64]
  operation keep(x: List[T = Int64], y: Int64) -> Int64 = 0
end
"#;

/// `keep(x, y)`.
fn keep_call(kb: &mut KnowledgeBase, x: TermId, y: TermId) -> TermId {
    let keep = kb.try_resolve_symbol("s35cs.list.Lib.keep").expect("keep");
    kb.alloc(Term::Fn {
        functor: keep,
        pos_args: SmallVec::from_slice(&[x, y]),
        named_args: SmallVec::new(),
    })
}

/// A list of ints, as a term.
fn int_list(kb: &mut KnowledgeBase, items: &[i64]) -> TermId {
    let items: Vec<TermId> = items
        .iter()
        .map(|&n| kb.alloc(Term::Const(Literal::Int(n))))
        .collect();
    kb.build_list(&items)
}

/// THE ROW. `keep(Mk.empty(), 5)`: the typing reads `Mk.empty()` at its declared result,
/// `List[T = Int64]`, so `A` is `Int64`, `Int64` provides `Summable`, and the law fires to `5`.
/// A file's typing does the same: `Use.f`'s body is `Lib.keep(Mk.empty(), 5)`, and it runs to
/// `5`, not to `Int64.keep`'s `0`. Read off the value (both back-outs), a call has no list type,
/// the law declines, and the term stood.
#[test]
fn a_call_is_read_at_its_declared_result() {
    let mut interp = crate::common::interp_for(SRC);
    let from_the_file = interp
        .call("s35cs.list.Use.f", &anthill_core::eval::HostValue::all(&[]))
        .map(|h| h.value);
    assert!(
        matches!(from_the_file, Ok(anthill_core::eval::Value::Int(5))),
        "a file's body fires the law: {from_the_file:?}"
    );
    let kb = interp.kb_mut();
    let empty = kb.try_resolve_symbol("s35cs.list.Mk.empty").expect("empty");
    let call = kb.alloc(Term::Fn {
        functor: empty,
        pos_args: SmallVec::new(),
        named_args: SmallVec::new(),
    });
    let five = kb.alloc(Term::Const(Literal::Int(5)));
    let term = keep_call(kb, call, five);
    let out = kb.simplify(term).expect("the term types");
    assert_eq!(
        out,
        five,
        "`keep(Mk.empty(), 5)` fires as the file's body does: got {:?}",
        kb.get_term(out)
    );
}

/// THE CONTROL, passing either way by design: `keep([1], 5)` holds its element type in its
/// value too, so the law fires whether the type is read off the typing or off the value.
#[test]
fn control_a_list_that_says_its_element_type_fires_either_way() {
    let mut kb = crate::common::load_kb_with(SRC);
    let list = int_list(&mut kb, &[1]);
    let five = kb.alloc(Term::Const(Literal::Int(5)));
    let term = keep_call(&mut kb, list, five);
    let out = kb.simplify(term).expect("the term types");
    assert_eq!(out, five, "`keep([1], 5)` fires: got {:?}", kb.get_term(out));
}

/// WI-945's shape at `Int64`: `Holder requires Scaling[V, F]`, and two providers of `Scaling`
/// at `V = Int64` disagree on `F`.
const PARKED: &str = r#"
namespace s35cs.parked
  import anthill.prelude.{Int64, Bool}

  sort Scaling
    sort V = ?
    sort F = ?
    operation doubled(a: V) -> V
  end

  sort OverBool
    provides Scaling[V = Int64, F = Bool]
    operation doubled(a: Int64) -> Int64 = a
  end

  sort OverInt
    provides Scaling[V = Int64, F = Int64]
    operation doubled(a: Int64) -> Int64 = a
  end

  sort Holder
    sort V = ?
    sort F = ?
    requires Scaling[V, F]
    operation twice(a: V) -> V = Scaling.doubled(a)
  end
"#;

/// A requirement nothing at the call supplies is refused. `Holder.twice(5)` puts `V` at
/// `Int64` and nothing puts `F` anywhere, so no dictionary of `Scaling` can be built for the
/// call. A file's body refuses the call so, after its typing (`report_unsuppliable_requirements`);
/// `kb.simplify` refuses it as eval refuses a host's call (`type_host_call`). With the parked
/// refusal backed out there, the term types and `simplify` answers it as it stood.
#[test]
fn a_requirement_nothing_at_the_call_supplies_is_refused() {
    let in_a_body = crate::common::load_errors_of(&format!(
        "{PARKED}\n  sort Driver\n    operation drive(a: Int64) -> Int64 = Holder.twice(a)\n  end\nend\n"
    ));
    assert!(
        in_a_body.iter().any(|e| e.contains("cannot be supplied")),
        "a file's body refuses the call: {in_a_body:?}"
    );
    let mut kb = crate::common::load_kb_with(&format!("{PARKED}end\n"));
    let twice = kb.try_resolve_symbol("s35cs.parked.Holder.twice").expect("twice");
    let five = kb.alloc(Term::Const(Literal::Int(5)));
    let term = kb.alloc(Term::Fn {
        functor: twice,
        pos_args: SmallVec::from_slice(&[five]),
        named_args: SmallVec::new(),
    });
    let refused = kb.simplify(term).expect_err("nothing at the call supplies `Scaling`'s `F`");
    let refused = refused.to_string();
    assert!(
        refused.contains("cannot be supplied") && refused.contains("unconstrained"),
        "the refusal is the body's: {refused}"
    );
}

/// A term its typing refuses is refused, and nothing is rewritten. `keep([1], true)` puts a
/// `Bool` where the list's element type goes; a file's body refuses the call so. Rewritten
/// untyped, the law declined and `simplify` answered the term as it stood (the first back-out).
#[test]
fn a_term_its_typing_refuses_is_refused() {
    let mut kb = crate::common::load_kb_with(SRC);
    let list = int_list(&mut kb, &[1]);
    let tru = kb.alloc(Term::Const(Literal::Bool(true)));
    let term = keep_call(&mut kb, list, tru);
    let refused = kb.simplify(term).expect_err("`keep([1], true)` does not type");
    assert!(
        refused.to_string().contains("keep.y (op-arg): expected Int64, got Bool"),
        "the refusal is the misfit at `keep`'s `y`: {refused}"
    );
}
