//! Proposal 060 §6 — A CLAUSE'S HEAD IS ONE KERNEL TERM,
//! `anthill.kernel.TypedHead(relation, HeadTypes(…), HeadArgs(…))`: the relation's name, the type of
//! each column, and the arguments as the program wrote them.
//!
//! | the program | its head |
//! |---|---|
//! | `rule p(?x: Int64, ?y: String) :- …` | `TypedHead(p, HeadTypes(Int64, String), HeadArgs(?x, ?y))` |
//! | `rule r(?a, ?b) :- …` | `TypedHead(r, HeadTypes(?, ?), HeadArgs(?a, ?b))` |
//! | `fact seed(5)` | `TypedHead(seed, HeadTypes(?), HeadArgs(5))` |
//!
//! The discrimination tree files this term as it files any other
//! ([`super::discrim::SubstTree::query_heads`] reads it back), so no type is kept beside a head. A
//! clause is stored with `?` at each column, and the typer writes the types it reads
//! ([`super::KnowledgeBase::file_head_types`]): what a rule's head writes, and the type of a fact of
//! a relation whose facts are at several types (`typing::fact_goals`).
//!
//! A `?` is a variable of the KB's own ([`super::KnowledgeBase::untyped_column`]), one for each
//! column's place, in every head: no clause's variable, so nothing in a head reads as tied to it,
//! and all the untyped heads of a relation share one path in the tree. A type parameter of the
//! clause in a type is its frame's De Bruijn variable, as in the arguments.

use super::term::{Term, TermId, Var};
use super::term_view::{TermView, ViewHead};
use super::KnowledgeBase;
use crate::eval::value::Value;
use crate::intern::Symbol;
use smallvec::SmallVec;

/// The three functors of a head's term.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HeadSymbols {
    pub(crate) typed_head: Symbol,
    pub(crate) head_types: Symbol,
    pub(crate) head_args: Symbol,
}

impl HeadSymbols {
    pub(super) fn interned(symbols: &mut crate::intern::SymbolTable) -> HeadSymbols {
        HeadSymbols {
            typed_head: symbols.intern("anthill.kernel.TypedHead"),
            head_types: symbols.intern("anthill.kernel.HeadTypes"),
            head_args: symbols.intern("anthill.kernel.HeadArgs"),
        }
    }
}

/// A clause's head ([module doc](self)), with the application it is the head of, `p(?x, ?y)`, which
/// most readers ask for. The application is read off the term's first and third parts and kept so
/// that no reader builds it: the two are made together, here alone, and neither can be set.
#[derive(Clone, Debug)]
pub(super) struct StoredHead {
    term: Value,
    application: Value,
}

impl StoredHead {
    /// The head of a clause on `application`, its column types `types`, `HeadTypes(…)`.
    pub(super) fn new(kb: &mut KnowledgeBase, application: Value, types: TermId) -> StoredHead {
        let syms = kb.head_symbols;
        let head = application.head(kb);
        let (relation, pos, named) = match &head {
            ViewHead::Functor { functor, pos_arity, .. } => {
                let pos: Vec<Value> = (0..*pos_arity)
                    .map(|i| application.pos_arg(kb, i).expect("a head's argument in range").to_value())
                    .collect();
                let named: Vec<(Symbol, Value)> = application
                    .named_keys(kb)
                    .into_iter()
                    .map(|k| (k, application.named_arg(kb, k).expect("a head's named argument").to_value()))
                    .collect();
                (Value::term(kb.alloc(Term::Ref(*functor))), pos, named)
            }
            // `⊥`, a denial's head: no application, so it is the relation's part itself.
            _ => (application.clone(), Vec::new(), Vec::new()),
        };
        assert_eq!(
            pos.len() + named.len(),
            head_types_arity(kb, types),
            "a head has one type for each argument (060 §6)",
        );
        let args = kb.fn_value(syms.head_args, pos, named);
        let term = kb.fn_value(syms.typed_head, vec![relation, Value::term(types), args], Vec::new());
        StoredHead { term, application }
    }

    /// `TypedHead(relation, HeadTypes(…), HeadArgs(…))`.
    pub(super) fn term(&self) -> &Value {
        &self.term
    }

    /// `relation(args…)`.
    pub(super) fn application(&self) -> &Value {
        &self.application
    }

    /// `HeadTypes(…)`.
    pub(super) fn types(&self, kb: &KnowledgeBase) -> TermId {
        self.term
            .pos_arg(kb, 1)
            .and_then(|types| types.as_term_id())
            .expect("a head's types are a term")
    }

    /// A copy whose parts `copy` makes ([`KnowledgeBase::deep_clone`]).
    pub(super) fn copied(&self, mut copy: impl FnMut(&Value) -> Value) -> StoredHead {
        StoredHead {
            term: copy(&self.term),
            application: copy(&self.application),
        }
    }
}

fn types_view(types: TermId) -> super::term_view::TermIdView {
    super::term_view::TermIdView(types)
}

fn head_types_arity(kb: &KnowledgeBase, types: TermId) -> usize {
    match types_view(types).head(kb) {
        ViewHead::Functor { functor, pos_arity, .. } if functor == kb.head_symbols.head_types => pos_arity,
        _ => panic!("a head's types are a `HeadTypes(…)` term, not {:?}", kb.get_term(types)),
    }
}

impl KnowledgeBase {
    /// `HeadTypes(types…)`.
    pub(crate) fn head_types_term(&mut self, types: &[TermId]) -> TermId {
        let functor = self.head_symbols.head_types;
        self.alloc(Term::Fn {
            functor,
            pos_args: SmallVec::from_slice(types),
            named_args: SmallVec::new(),
        })
    }

    /// The `?` of the `i`-th place of a head's types ([module doc](self)).
    pub(crate) fn untyped_column(&mut self, i: usize) -> TermId {
        while self.untyped_columns.len() <= i {
            let name = self.intern("untyped");
            let var = self.fresh_var(name);
            let term = self.alloc(Term::Var(Var::Global(var)));
            self.terms.incref(term);
            self.untyped_columns.push(term);
        }
        self.untyped_columns[i]
    }

    /// The types of a head of `application` that writes none: `HeadTypes(?, …, ?)`.
    pub(super) fn untyped_head_types(&mut self, application: &Value) -> TermId {
        let columns = match application.head(self) {
            ViewHead::Functor {
                pos_arity,
                named_arity,
                ..
            } => pos_arity + named_arity,
            _ => 0,
        };
        let types: SmallVec<[TermId; 8]> = (0..columns).map(|i| self.untyped_column(i)).collect();
        self.head_types_term(&types)
    }

    /// Does the head of `id` write a type at some column?
    pub(crate) fn head_writes_a_type(&self, id: super::RuleId) -> bool {
        let types = self.head_types(id);
        (0..head_types_arity(self, types)).any(|i| {
            let column = types_view(types).pos_arg(self, i).and_then(|t| t.as_term_id());
            column != self.untyped_columns.get(i).copied()
        })
    }
}
