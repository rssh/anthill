//! 077 S3.5c (060.1 §8.24 (i), WI-20261127-DAPCN) — A TYPED QUERY IS A TYPE.
//!
//! The resolver runs goals a typing gave, and nothing else. A written query is typed where the
//! load reads it ([`super::load::convert_query_terms`]). A clause's body is typed where its
//! clause is, and what is built from it keeps that typing: a `@[simp]` guard typed at its redex,
//! a body opened at a clause's values, the goal under a `not`. So do a quantified constraint's
//! goals, typed as one query at load and run by its guard, and a relation an operation body
//! cites, its goal opened at the call's values. A goal built at run time from
//! parts is typed where it is asked ([`KnowledgeBase::type_query`]), as a written query is,
//! refusals included. Each of them hands on a [`TypedQuery`], and the lazy doors
//! ([`KnowledgeBase::resolve_lazy`]) and the typed doors ([`KnowledgeBase::resolve_typed`]) take
//! only that. The raw doors (`kb.resolve` and its siblings) type the goals they are handed and
//! return a refusal as an `Err` ([`QueryRefused`]; question 3 (a)).
//!
//! A GOAL IS NOT TOLD TYPED BY LOOKING AT IT. A `@[simp]` guard typed at its redex carries no
//! citation marker; the measuring probe took one for untyped, typed it again as a query, and the
//! typing refused it, but it had rewritten the call's classification first: map_keys'
//! `the_laws_guard_compares_at_the_maps_key_type` answered `false` (measured,
//! `docs/design/077-s3-domains-by-head-and-typed-facts.md`, "S3.5c — measured"). So the typing a
//! goal has is said by the type it travels in, not read off its shape.
//!
//! A RAW QUERY'S TYPING IS KEPT, keyed by its goals, until the next load (question 5 (a)): typing
//! a goal interns its fresh type variables, 2 to 6 entries, and the store is monotone (WI-SPGBP),
//! so a goal typed at every call grew it at every call. [`KnowledgeBase::invalidate_rule_goal_columns`]
//! drops the kept typings where a clause is stored or taken out, and at a typer run. The map is
//! bounded: a query built afresh at each call is never found again, so it is emptied when full.

use std::rc::Rc;

use crate::eval::Value;
use crate::kb::node_occurrence::NodeOccurrence;
use crate::kb::term::TermId;
use crate::kb::term_view::TermView;
use crate::kb::KnowledgeBase;

/// Goals a typing gave, in their order: the only goals the resolver runs. Built by the
/// typer ([`KnowledgeBase::type_query`], [`super::load::convert_query_terms`]) and, inside the
/// crate, by what hands on a typing it already has ([`TypedQuery::from_typing`]).
#[derive(Clone, Debug)]
pub struct TypedQuery {
    goals: Rc<[Value]>,
    /// How many of them the query was asked with; the `fill` goals that the typing adds at its end
    /// (proposal 060, "The rule", item 2) stand after these.
    asked: usize,
}

impl TypedQuery {
    /// The query without the `fill` goals that its typing added: for a read of a relation's rows,
    /// where a field with no value is the answer (`KnowledgeBase::read_facts_resolved`).
    pub(crate) fn as_asked(&self) -> TypedQuery {
        TypedQuery { goals: self.goals[..self.asked].into(), asked: self.asked }
    }

    /// Goals a typing already gave, handed on: a clause's body, opened or substituted at an
    /// answer's values; a `@[simp]` guard typed at its redex; the goal under a `not`, a proof's
    /// sub-goal, each a part of a query or a body typed as a whole; the goals the query typer
    /// returned. NOT for a goal no typing reached: that one is typed by
    /// [`KnowledgeBase::type_query`].
    ///
    /// A goal under a `not`, a `|` or a quantifier is typed with the whole it is a part of, in its
    /// scope (`typing::rule_constraints::settle_scoped_goals`), so the negand a sub-search runs is
    /// typed as it is stored. A quantified constraint's goals are typed as one query by the load's
    /// typer (`typing::type_constraint_goals`), and its guard runs them: the condition's, then
    /// the body's at each binding. A relation's citation is typed where its body is, and its
    /// goal is handed on, opened at the call's values (`Value::Relation`'s `typed`).
    pub(crate) fn from_typing(goals: Vec<Value>) -> Self {
        TypedQuery { asked: goals.len(), goals: goals.into() }
    }

    /// The goals the query typer returned for a query of `asked` goals: those, and the `fill` goals
    /// it adds at the end.
    pub(crate) fn of_query(goals: Vec<Value>, asked: usize) -> Self {
        assert!(asked <= goals.len(), "the typing returns each goal it is asked");
        TypedQuery { asked, goals: goals.into() }
    }

    /// The typer's own search, over the relations the declarations are stored in (a sort's
    /// provisions, its subtyping): no program wrote it, and typing it would ask the typer of
    /// itself. `typing::gamma` and `typing::sort_goals` hand theirs on so.
    pub(crate) fn typers_own(goals: Vec<Value>) -> Self {
        TypedQuery { asked: goals.len(), goals: goals.into() }
    }

    /// The goals that run, in their order: those asked, and the `fill` goals after them.
    pub fn goals(&self) -> &[Value] {
        &self.goals
    }

    /// How many goals the query was asked with.
    pub fn len(&self) -> usize {
        self.asked
    }

    /// No goal: the query every answer set has one empty answer for.
    pub fn is_empty(&self) -> bool {
        self.goals.is_empty()
    }

    /// The `i`-th goal as the occurrence the typing read — every goal the query typer returns
    /// is one. `None` past the end, or for a goal handed on in another carrier.
    pub fn occurrence(&self, i: usize) -> Option<&Rc<NodeOccurrence>> {
        match self.goals.get(i) {
            Some(Value::Node(occ)) => Some(occ),
            _ => None,
        }
    }

    /// The `i`-th goal alone, a query of its own: a part of a typed query, with the typing the
    /// whole gave it (a variable at the type a sibling's column fixes stays at it). What
    /// `anthill query` runs for each goal of a `--pattern`. `None` past the end.
    /// With it stand the `fill` goals of its own variables.
    pub fn goal_alone(&self, kb: &KnowledgeBase, i: usize) -> Option<TypedQuery> {
        let goal = self.goals[..self.asked].get(i)?;
        let vars = |g: &Value| super::typing::variables_of_goal(kb, g);
        let own = vars(goal);
        let fills = self.goals[self.asked..].iter().filter(|f| vars(f).iter().any(|v| own.contains(v)));
        Some(TypedQuery::of_query(std::iter::once(goal).chain(fills).cloned().collect(), 1))
    }
}

/// 077 S3.5c, question 3 (a) — the goals a raw door was handed, refused by their typing: a
/// requirement at a type nothing fixes, a call nothing provides, a bracket nothing reads. Each
/// refusal in the words a written query's gets ([`super::load::query_refusal_detail`]). The raw
/// doors return it as an `Err`, as `KB.execute` returns its refusal
/// ([`super::execute::LowerError::QueryRefused`]); nothing was searched.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryRefused {
    refusals: Vec<String>,
}

impl QueryRefused {
    pub(crate) fn new(refusals: Vec<String>) -> Self {
        assert!(!refusals.is_empty(), "a refused query names what refuses it");
        QueryRefused { refusals }
    }

    /// Each refusal, rendered.
    pub fn refusals(&self) -> &[String] {
        &self.refusals
    }
}

impl std::fmt::Display for QueryRefused {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.refusals.join("; "))
    }
}

impl std::error::Error for QueryRefused {}

impl From<QueryRefused> for super::execute::LowerError {
    fn from(refused: QueryRefused) -> Self {
        super::execute::LowerError::QueryRefused(refused.to_string())
    }
}

/// What a kept typing is found by: each goal by its identity. A term is its `TermId` (the
/// store hash-conses it, so the same goal is the same id; a retract, which can free an id, drops
/// every kept typing); an occurrence is its address, the key holding the occurrence so the
/// address is not reused while it is kept.
#[derive(Clone, Debug)]
pub(crate) enum GoalKey {
    Term(TermId),
    Node(Rc<NodeOccurrence>),
}

impl PartialEq for GoalKey {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (GoalKey::Term(a), GoalKey::Term(b)) => a == b,
            (GoalKey::Node(a), GoalKey::Node(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Eq for GoalKey {}

impl std::hash::Hash for GoalKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            GoalKey::Term(id) => {
                0u8.hash(state);
                id.hash(state);
            }
            GoalKey::Node(occ) => {
                1u8.hash(state);
                (Rc::as_ptr(occ) as usize).hash(state);
            }
        }
    }
}

/// How many raw queries' typings are kept at most ([`KnowledgeBase::type_query_values`]). A
/// query asked again is found while fewer than this many others were asked since the map was
/// last emptied.
const TYPED_QUERY_CACHE_CAP: usize = 4096;

/// The key a raw query's typing is kept by, or `None` where a goal rides a carrier with no
/// identity to find it by (an entity, a tuple, a scalar): that query is typed at each call.
fn query_key(goals: &[Value]) -> Option<Vec<GoalKey>> {
    goals
        .iter()
        .map(|g| match g {
            Value::Term { id, .. } => Some(GoalKey::Term(*id)),
            Value::Node(occ) => Some(GoalKey::Node(Rc::clone(occ))),
            _ => None,
        })
        .collect()
}

impl KnowledgeBase {
    /// 077 S3.5c — goals no typing reached, typed as a written query is ("a query is a rule
    /// body with no head", §8.15): one typing for a query from a file and for one built at run
    /// time (question 2 (a)). Each goal is read through its view, as the raw doors read it. A goal of a relation
    /// whose clauses take a dictionary is passed the one its own types build here; a type the
    /// query leaves open, a call nothing provides, a bracket nothing reads is refused, and
    /// nothing is read off a value when the goal runs.
    ///
    /// The typing is kept, keyed by the goals, until the next load ([`KnowledgeBase::
    /// invalidate_rule_goal_columns`]), and a refusal with it: asked again, the same goals are
    /// not typed again (question 5 (a)).
    pub fn type_query<V: TermView>(&mut self, goals: &[V]) -> Result<TypedQuery, QueryRefused> {
        let goals: Vec<Value> = goals.iter().map(|g| super::resolve::goal_value(g)).collect();
        self.type_query_values(goals)
    }

    /// [`Self::type_query`] over goals already in a `Vec<Value>`, taken as they are: a goal
    /// riding a spliced occurrence is not unwrapped to the value it carries, as the view would.
    pub fn type_query_values(&mut self, goals: Vec<Value>) -> Result<TypedQuery, QueryRefused> {
        let key = query_key(&goals);
        if let Some(key) = &key {
            if let Some(kept) = self.typed_query_cache.borrow().get(key) {
                return kept.clone();
            }
        }
        let occs: Vec<Rc<NodeOccurrence>> = goals
            .iter()
            .map(|g| super::node_occurrence::value_as_occurrence(self, g))
            .collect();
        let typed = match super::typing::route_query_goals(self, &occs) {
            Ok(routed) => Ok(TypedQuery::of_query(routed.into_iter().map(Value::Node).collect(), occs.len())),
            Err(refused) => Err(QueryRefused::new(
                refused
                    .iter()
                    .map(|(e, _)| super::load::query_refusal_detail(self, e))
                    .collect(),
            )),
        };
        if let Some(key) = key {
            let mut kept = self.typed_query_cache.borrow_mut();
            // A query built afresh at each call — an occurrence per `KB.execute`, a term with
            // fresh variables — is never asked again, and nothing else drops what is kept until
            // a clause is stored: bounded, the map is emptied when it is full.
            if kept.len() >= TYPED_QUERY_CACHE_CAP {
                kept.clear();
            }
            kept.insert(key, typed.clone());
        }
        typed
    }

    /// How many raw queries' typings are kept. Test inspector (question 5 (a)).
    pub fn typed_query_cache_len(&self) -> usize {
        self.typed_query_cache.borrow().len()
    }
}

#[cfg(test)]
mod tests {
    use super::TYPED_QUERY_CACHE_CAP;
    use crate::kb::term::{Literal, Term};
    use smallvec::SmallVec;

    /// Question 5 (a) — a raw query's typing is kept, and the map that keeps it is bounded.
    /// The same goal asked twice is typed once; a run of goals built afresh, each asked once,
    /// does not grow the map past [`TYPED_QUERY_CACHE_CAP`]. Backed out — the `clear` at the
    /// cap removed — the second assertion fails (the map holds `CAP + 1`); the first passes
    /// either way.
    #[test]
    fn a_raw_querys_typing_is_kept_and_the_map_is_bounded() {
        let mut kb = crate::kb::test_support::load_stdlib(Some(
            "namespace tq.cap\n  sort Num\n    entity num(v: Int64)\n  end\n  fact num(v: 1)\nend\n",
        ));
        let num = kb.try_resolve_symbol("tq.cap.Num.num").expect("the constructor");
        let v = kb.intern("v");
        let mut goal = |kb: &mut crate::kb::KnowledgeBase, n: i64| {
            let n = kb.alloc(Term::Const(Literal::Int(n)));
            kb.alloc(Term::Fn {
                functor: num,
                pos_args: SmallVec::new(),
                named_args: SmallVec::from_elem((v, n), 1),
            })
        };
        let one = goal(&mut kb, 1);
        let base = kb.typed_query_cache_len();
        kb.type_query(&[one]).expect("the query types");
        kb.type_query(&[one]).expect("the query types");
        assert_eq!(kb.typed_query_cache_len(), base + 1, "the same goal is typed once");
        for n in 0..=TYPED_QUERY_CACHE_CAP as i64 {
            let g = goal(&mut kb, 1000 + n);
            kb.type_query(&[g]).expect("the query types");
        }
        assert!(
            kb.typed_query_cache_len() <= TYPED_QUERY_CACHE_CAP,
            "the kept typings are bounded: {}",
            kb.typed_query_cache_len()
        );
    }
}
