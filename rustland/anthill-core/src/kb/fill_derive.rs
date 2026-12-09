//! WI-20260925-SHED7 (proposal 060 §2.3, proposal 067) — derive every sort's `SortDomain`:
//! the relation its `fill` runs, `<Sort>.__fill`, PER ENTITY and PER FIELD.
//!
//! ```text
//! List provides SortDomain[T = List[T = T]] :- SortDomain[T = T]        -- the row
//! List.__fill(nil)                                                      -- a case per constructor
//! List.__fill(cons(head: ?h, tail: ?t)) :-
//!     find_dictionary(SortDomain, SortDomain, cons(head: ?h, tail: ?t), out: ?self),
//!     apply_domain(?self, ?t),                                          -- the tail first
//!     apply_domain(__domain_sub(?self, 0), ?h)                         -- then the head
//! List.domain(?x: List[T = ?T]) :-                                      -- the value face
//!     find_dictionary(SortDomain, SortDomain, ?x, out: ?self), apply_domain(?self, ?x)
//! ```
//!
//! **THE HEAD DECIDES THE MODE** (WI-20261115-YR3N7, 060 §2.3): ONE CLAUSE PER CONSTRUCTOR,
//! the constructor in the head. A bound value selects the one clause its constructor heads —
//! a CHECK: no case is proposed to it and refuted, and none is left to try. An unbound one
//! matches every head, in clause order — GENERATION, in the order below. The shape first
//! derived was one clause whose body was a choice over the constructors, which proposed each
//! of them to a bound value too: 16 resolution steps per `Product` of a checked list where the
//! same domain written a clause per constructor took 6 (YR3N7's measurements).
//!
//! **EVERY FIELD IS FILLED THROUGH `apply_domain`, NEVER A `fill` BY NAME**: the dictionary
//! names whose `fill` runs. A derived domain is its own sort's constructors and nothing else.
//! YR3N7 added at the call (`KnowledgeBase::lower_apply_domain`) a value of a sort that REFINES
//! the asked one, which no clause could hold; proposal 074 stage 5 (WI-20261113-DY84V) refuses
//! the `requires` that made a sort with constructors refined, and the case went with it.
//!
//! **THE VALUE FACE `<Sort>.domain` IS A CLAUSE OF ITS OWN** over the fill, typed at the
//! sort: a relation citation builds its query from its first clause's head and takes no
//! constructor there, so the cases cannot be its clauses. It reads the dictionary a citation
//! routes (or builds one from its value's type) and hands it to the fill, which is the face's
//! answer; WT8WG retires it. A sort whose `.domain` names something else has no face, and
//! keeps its fill.
//!
//! **EACH FIELD'S TYPE DECIDES HOW IT IS FILLED** (060 §2.3's table): the sort itself is the
//! recursion, through the same dictionary; a type PARAMETER is filled through the
//! sub-dictionary its CONDITION places (the provision is conditional on it); a CONCRETE type
//! is filled through its own `SortDomain` — and the sort has one only if every field of every
//! entity can be filled. So the conditions are PER FIELD, not per parameter: `SortedSet`'s
//! `O`, which no field fills, is no condition.
//!
//! **THE ORDER IS THE ORDER INSIDE ONE SIZE, two rules, both WI-743's measurements**: the
//! cases with no recursive field first (`nil` before `cons`), and inside a case the recursive
//! fields first (`tail` before `head`). They were what made a free list fair — head first, it
//! descended one spine for ever; `nil` last, an infinite first operand starved the second — and
//! could not make two recursive fields fair. Since WI-20260911-09E6M the RESOLVER generates a value
//! by size, in rounds (`resolve::FrameState::SizeRounds`; kernel-language §5.3), over these clauses
//! as they are, and the two rules order the members of one size: `List[T = Letter]` still comes
//! out `[]`, `[a]`, `[b]`, `[c]`, `[a, a]`, `[b, a]`, …. A round pays for a case WITH FIELDS
//! ([`SortDomainEntry::fielded`]); a sort of nullary constructors only is generated whole without
//! rounds.
//!
//! **AN INFINITE PRIMITIVE HAS NO CASES** (user, 2026-09-25: every type has a `SortDomain`): its
//! `fill` is the waiting type check, `anthill.kernel.domain(?x, Int64)` — it leaves `?x` free and
//! decides once something binds it, so `List[T = Int64]` fills to skeletons. A FINITE one —
//! `Bool` alone, [`FINITE_PRIMITIVES`] — gets the shape a sort's constructors get, ONE CLAUSE PER
//! LITERAL, the literal in the head (WI-20260911-5TK6B): `Bool.__fill(true)`,
//! `Bool.__fill(false)`, so a bound `Bool` selects its one clause and an unbound one enumerates
//! `true`, then `false`. Not a hand-written domain: that is domain-defining, and a disjunction in
//! its body would propose each literal to a bound value in turn (WI-20261115-YR3N7).
//!
//! **NOR HAS A SORT WITH NO CONSTRUCTORS** (proposal 077 question 9): `sort Base end`, whose
//! values are those of the sorts that require it, gets the same waiting check,
//! `Base.__fill(?x) :- anthill.kernel.domain(?x, Base)` ([`derive_no_constructors`]).
//!
//! **THE DICTIONARY IS HANDED IN, NEVER A HEAD ARGUMENT** (060 §5): `?self` is the clause's
//! implicit parameter — a requirement READ, which `apply_domain` fills through the citation
//! channel (`resolve::within_requirements_goal`), handing the WHOLE dictionary to each clause
//! that reads it ([`SortDomainEntry::reads`]). Only a clause that reads a condition reads it
//! (`fill(nil)` is a fact), and its witness is the head's constructor pattern, the value
//! itself once the head has matched. A read of `SortDomain` that arrives filled is TRUSTED,
//! not checked: a domain involves no choice among providers, and `fill` itself refuses a value
//! its dictionary does not describe.
//!
//! **A DICTIONARY'S SUB MAY BE A TYPE.** The layout recorded here is what lets the resolver
//! build a dictionary from a TYPE, one level at a time and only when `fill` reads it
//! (060 §2.3, decided: a condition is resolved when `fill` reads it, and a read waits while
//! its type is unpinned — `[]` is a `List[?]`, and its `nil` case never reads the element).

use std::collections::{BTreeSet, HashMap, HashSet};

use smallvec::SmallVec;

use crate::intern::Symbol;
use crate::kb::load::{DomainJob, LoadError};
use crate::kb::term::{Literal, Term, TermId, Var, VarId};
use crate::kb::term_view::{TermView, ViewHead, ViewItem};
use crate::kb::{ClauseKind, ClauseLabel, KnowledgeBase, SymbolKind};

/// The marker a derived `fill` clause spells "the `k`-th sub-dictionary of `?self`" with —
/// `__domain_sub(?self, k)` — evaluated by `apply_domain` when it reads its dictionary
/// operand, never run as a goal (`resolve::BuiltinTag::DomainSub`).
pub(crate) const DOMAIN_SUB: &str = "anthill.kernel.__domain_sub";

/// Where a sort's `SortDomain` comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SortDomainKind {
    /// Derived here, one clause per case: from the sort's constructors, or from a finite
    /// primitive's literals ([`FINITE_PRIMITIVES`]).
    Derived,
    /// The sort's own written `domain(?x)`, or its `SortDomain` block's `fill` (proposal 077
    /// §1) — it IS the generator, and replaces the derivation (060 §2.2). A block's may have
    /// conditions, which its clauses read where a derived clause does ([`WrittenDomain`]).
    Written,
    /// `fill` is the OUTER-TYPE TEST, `anthill.kernel.domain(?x, T)`: it waits on an unbound
    /// value and generates nothing ([`derive_outer_type_test`]). An INFINITE literal sort's,
    /// and a sort's with no constructors that declares no operation (`sort Base end`, proposal
    /// 077 question 9).
    OuterTypeTest,
}

/// The primitives whose values are FINITELY MANY literals, each with its literals in generation
/// order, and the name each literal's case is labeled by — `Bool` alone today. Its `fill` is
/// derived one clause per literal ([`derive_literal_cases`]). Every other primitive
/// ([`crate::kb::load::PRELUDE_SORTS`]: `Int64`, `BigInt`, `Float`, `String`) is INFINITE, the
/// line `Bool` sits on the other side of, and keeps the waiting check.
const FINITE_PRIMITIVES: &[(&str, &[(&str, Literal)])] = &[(
    "Bool",
    &[("true", Literal::Bool(true)), ("false", Literal::Bool(false))],
)];

/// Is `qn` the qualified name of a [`FINITE_PRIMITIVES`] entry? Such a sort gets no
/// `<Sort>.domain` name at all (`load::DefinePass::exit_scope`): see [`derive_literal_cases`].
pub(crate) fn is_finite_primitive_qn(qn: &str) -> bool {
    qn.strip_prefix("anthill.prelude.")
        .is_some_and(|name| FINITE_PRIMITIVES.iter().any(|(n, _)| *n == name))
}

/// One of a sort's `sort T = ?` type parameters, as its domain reads it — collected by the
/// loader in declaration order (`collect_domain_job`), in ONE walk with the field types, so
/// `var` is the very variable `entity cons(head: T, …)`'s field type carries.
#[derive(Clone, Copy, Debug)]
pub(crate) struct DomainParam {
    /// The binding key a written `List[T = …]` uses: the parameter's short name, interned.
    pub(crate) key: Symbol,
    /// The parameter the sort DECLARES — what a provision row conditions on. Not the `j`-th
    /// of the sort's type parameters, which counts a WI-452 marked structured one too.
    pub(crate) decl: Symbol,
    /// The parameter's canonical variable.
    pub(crate) var: TermId,
}

/// `(key, var)` per parameter — the bindings `make_parameterized_type` applies a sort at.
pub(crate) fn param_bindings(params: &[DomainParam]) -> Vec<(Symbol, TermId)> {
    params.iter().map(|p| (p.key, p.var)).collect()
}

/// One sort's `SortDomain` — see `KnowledgeBase::sort_domains`.
#[derive(Clone, Debug)]
pub(crate) struct SortDomainEntry {
    /// The relation `fill` runs at this sort: `<Sort>.domain`.
    pub(crate) fill: Symbol,
    /// The sort's declared type parameters in declaration order.
    pub(crate) params: Vec<DomainParam>,
    /// The CONDITIONS, as indices into `params`, in the order the dictionary holds them: the
    /// dictionary's sub `sub_offset + k` is the evidence for `params[conditions[k]]`. A derived
    /// entry's are the parameters some field fills, in declaration order; a `SortDomain`
    /// block's are its provision's, in the order written — the typer's layout
    /// ([`WrittenDomain`]), which declaration order would not be (`Pair[A, B] … :-
    /// SortDomain[T = B], SortDomain[T = A]`).
    pub(crate) conditions: Vec<usize>,
    /// Where the conditions start among the dictionary's subs — after `SortDomain`'s own
    /// chain and the sort's sort-level `requires`, the TYPER's layout
    /// (`typing::sort_domain_sub_offset`), which every `SortDomain` dictionary follows.
    pub(crate) sub_offset: usize,
    pub(crate) kind: SortDomainKind,
    /// How many of a DERIVED `fill`'s clauses read the dictionary — one read each, so the
    /// marker that hands the dictionary in carries this many copies of it, one per slot of
    /// the relation's layout (`resolve::bind_citation_reads`). 0 for a primitive's; a written
    /// domain's reads are scanned where it is called.
    pub(crate) reads: usize,
    /// WI-20260911-09E6M — does a DERIVED `fill` have a case whose constructor has fields, a
    /// case a round of generation pays for? `false` for a written or primitive domain.
    pub(crate) fielded: bool,
}

impl SortDomainEntry {
    /// WI-20260911-09E6M — does generating through this `fill` go ROUND BY ROUND, by size
    /// (`resolve::FrameState::SizeRounds`)? A derived `fill` with a case with fields does — the
    /// only kind of case a round pays for; one of nullary constructors only is answered whole in
    /// a round of size 0, so it opens none. A written domain does: its own relation may reach
    /// fills that pay, and they then share one round. The outer-type test generates nothing.
    pub(crate) fn generates_by_size(&self) -> bool {
        match self.kind {
            SortDomainKind::Derived => self.fielded,
            SortDomainKind::Written => true,
            SortDomainKind::OuterTypeTest => false,
        }
    }
}

/// A sort's WRITTEN domain, as `load::derive_sort_domains` classified it: the relation its
/// `fill` runs, and the conditions it reads — empty for a `domain` rule, which is refused on a
/// parameterised sort; for a `SortDomain` block, the conditions its provision writes, as
/// indices into the sort's parameters in the order written (proposal 077 S2b). The block's
/// clauses read them through their own dictionary, as a derived clause does
/// (`typing::lower_block_condition_goals`).
pub(crate) struct WrittenDomain {
    pub(crate) fill: Symbol,
    pub(crate) conditions: Vec<usize>,
}

/// A derivation candidate: a sort with constructors and no written domain.
struct Candidate {
    job: DomainJob,
    /// `List[T = ?T]` — the head type of the sort's own values.
    self_type: TermId,
    /// Per constructor (declaration order), per field: name and repaired type.
    fields: Vec<Vec<(Symbol, TermId)>>,
}

/// Derive the `SortDomain` of every sort in `pending` — a sort with constructors, each with
/// its written `domain` when it has one, and a sort with no constructors and no type parameter
/// ([`derive_no_constructors`]) — and of every primitive.
///
/// Runs at the drain, after every file's sorts are loaded: a field type naming a
/// parameterised sort bare is repaired against that sort's parameter list, which a forward
/// reference does not have at its use site (WI-743).
pub(crate) fn run(
    kb: &mut KnowledgeBase,
    pending: Vec<(DomainJob, Option<WrittenDomain>)>,
) -> Vec<LoadError> {
    let mut errors = Vec::new();
    derive_primitives(kb, &mut errors);
    let mut candidates: Vec<Candidate> = Vec::new();
    for (job, written) in pending {
        if written.is_none() && job.ctors.is_empty() {
            derive_no_constructors(kb, &job, &mut errors);
            continue;
        }
        if let Some(WrittenDomain { fill, conditions }) = written {
            // A WRITTEN domain is the sort's `fill` as it stands, read at the conditions it
            // writes — where the typer lays them out, after `SortDomain`'s own chain and the
            // sort's sort-level `requires`, as for a derived one.
            let sub_offset = if conditions.is_empty() {
                0
            } else {
                crate::kb::typing::sort_domain_sub_offset(kb, job.sort)
            };
            kb.record_sort_domain(
                job.sort,
                SortDomainEntry {
                    fill,
                    params: job.params.clone(),
                    conditions,
                    sub_offset,
                    kind: SortDomainKind::Written,
                    reads: 0,
                    fielded: false,
                },
            );
            continue;
        }
        let self_type = domain_self_type(kb, job.sort, &job.params);
        let mut fields: Vec<Vec<(Symbol, TermId)>> = Vec::with_capacity(job.ctors.len());
        let mut unfillable: Option<(Symbol, Symbol, Symbol)> = None;
        'ctors: for c in &job.ctors {
            let mut fs = Vec::with_capacity(c.fields.len());
            for &(f, t) in &c.fields {
                // A field typed by an ALIAS is filled as its target is (`dealias_type`).
                let t = crate::kb::typing::dealias_type(kb, t);
                if let Some(bare) = super::load::bare_parameterised_sort_in(kb, t) {
                    unfillable = Some((c.ctor, f, bare));
                    break 'ctors;
                }
                fs.push((f, t));
            }
            fields.push(fs);
        }
        if let Some((ctor, field, bare)) = unfillable {
            // A BARE reference to a parameterised sort names no element type
            // (`bare_parameterised_sort_in`, WI-743) — the sort's own name included, which
            // is any instance of it; the author who meant this one writes `Self`.
            let own = if bare == kb.canonical_sort_sym(job.sort) {
                format!(
                    " (inside its own definition the sort's bare name is any instance of it; \
                     `{}` is this one)",
                    crate::intern::SELF_TYPE_NAME
                )
            } else {
                String::new()
            };
            decline(
                kb,
                job.sort,
                format!(
                    "field `{}` of constructor `{}` names a parameterised sort with no type \
                     arguments, which has no element domain to fill{own}",
                    kb.qualified_name_of(field),
                    kb.qualified_name_of(ctor),
                ),
            );
            continue;
        }
        candidates.push(Candidate {
            job,
            self_type,
            fields,
        });
    }
    if candidates.is_empty() {
        return errors;
    }
    let conditions = condition_fixpoint(kb, &candidates);
    let Some(syms) = ClauseSyms::resolve(kb) else {
        errors.push(LoadError::Other {
            message: "WI-20260925-SHED7: `apply_domain`, the resolver primitive the derived \
                      `fill` clauses are built from, is not registered"
                .to_string(),
        });
        return errors;
    };
    // A PARAMETRIC `fill` reads its dictionary (the `SortDomain` read and the runtime
    // `Dictionary`), which a KB that never loaded `anthill.reflect` cannot spell. Such a sort
    // has no domain there — said, not skipped — and the fixpoint below carries that to every
    // sort whose field it fills.
    let mut declined: HashSet<Symbol> = HashSet::new();
    if syms.reads.is_none() {
        for c in &candidates {
            let canon = kb.canonical_sort_sym(c.job.sort);
            if conditions.get(&canon).is_some_and(|s| !s.is_empty()) {
                decline(
                    kb,
                    c.job.sort,
                    "a parametric sort's `fill` reads its `SortDomain` dictionary, and this KB \
                     never loaded `anthill.reflect.SortDomain` / the runtime `Dictionary`"
                        .to_string(),
                );
                declined.insert(canon);
            }
        }
    }
    let alive = fillable_fixpoint(kb, &candidates, &conditions, &declined);
    // Record every surviving entry BEFORE emitting any clause: a field of a later sort in
    // this batch is filled through an earlier one's `fill`, and the other way round.
    let mut faces: HashMap<Symbol, Symbol> = HashMap::new();
    for c in &candidates {
        let canon = kb.canonical_sort_sym(c.job.sort);
        if !alive.contains(&canon) {
            continue;
        }
        let fill = internal_fill_symbol(kb, c.job.sort);
        if let Some(face) = value_face_symbol(kb, c.job.sort) {
            faces.insert(canon, face);
        }
        let conds: Vec<usize> = conditions
            .get(&canon)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        let sub_offset = if conds.is_empty() {
            0
        } else {
            crate::kb::typing::sort_domain_sub_offset(kb, c.job.sort)
        };
        kb.record_sort_domain(
            c.job.sort,
            SortDomainEntry {
                fill,
                params: c.job.params.clone(),
                conditions: conds,
                sub_offset,
                kind: SortDomainKind::Derived,
                // Counted as the clauses are emitted, below.
                reads: 0,
                fielded: c.fields.iter().any(|fs| !fs.is_empty()),
            },
        );
    }
    for c in &candidates {
        let Some(entry) = kb
            .sort_domain(c.job.sort)
            .filter(|e| e.kind == SortDomainKind::Derived)
            .cloned()
        else {
            continue;
        };
        let reads = emit_fill_clauses(kb, &syms, c, &entry);
        kb.sort_domain_mut(c.job.sort)
            .expect("the entry was recorded above")
            .reads = reads;
        if let Some(&face) = faces.get(&kb.canonical_sort_sym(c.job.sort)) {
            emit_value_face(kb, &syms, c, &entry, face);
        }
    }
    errors
}

/// Record that `sort` has no `SortDomain`, and why — the reason a typed head over it, and a
/// citation of its `.domain`, report.
fn decline(kb: &mut KnowledgeBase, sort: Symbol, reason: String) {
    kb.forget_domain_params(sort);
    kb.record_sort_domain_declined(sort, reason);
}

/// `sort`'s VALUE FACE, `<sort>.domain`, minted in pass 1 — what a citation reads
/// (`Colour.domain.takeN(5)`) — when it is still a relation with no clauses.
///
/// WHERE SOMETHING ELSE HOLDS THAT NAME — kernel-language §5.3's case: an operation, a
/// const, the author's own relation at another arity — the sort KEEPS ITS DOMAIN, and has no
/// `.domain` to cite it by; the reason is recorded, so a citation says why rather than
/// answering through an unrelated relation (WT8WG's `/code-review` finding: a 3-ary `domain`
/// once took the value face over in silence).
fn value_face_symbol(kb: &mut KnowledgeBase, sort: Symbol) -> Option<Symbol> {
    let qn = kb.qualified_name_of(sort).to_string();
    let name = format!("{qn}.domain");
    let reason = match kb.symbols.by_qualified_name.get(&name).copied() {
        Some(sym) if kb.has_kind(sym, SymbolKind::Goal) && !kb.has_clauses_under(sym) => {
            return Some(sym);
        }
        Some(sym) if kb.has_kind(sym, SymbolKind::Goal) => {
            let arity = kb.clause_ids_of(sym).first().and_then(|&rid| {
                match crate::kb::term_view::TermView::head(kb.rule_head_value(rid), kb) {
                    crate::kb::term_view::ViewHead::Functor { pos_arity, .. } => Some(pos_arity),
                    _ => None,
                }
            });
            match arity {
                Some(n) => format!(
                    "`{name}` already names a relation of arity {n}, which is not the member \
                     shape — a sort's own domain is written `domain(?x)`"
                ),
                None => format!("`{name}` already names a relation that is not the member shape"),
            }
        }
        Some(sym) => format!("the name `{name}` is already bound (as {:?})", kb.kind_of(sym)),
        None => format!("the name `{name}` is not available for the derived relation"),
    };
    kb.record_domain_value_face_declined(sort, reason);
    None
}

/// The internal relation `<sort>.__fill`, which only `sort`'s `SortDomain` entry names: a
/// DERIVED `fill`'s cases, one clause per constructor, a primitive's waiting check where its
/// `.domain` names something else ([`value_face_symbol`]), and the outer-type test of a sort
/// with no constructors ([`derive_no_constructors`]).
fn internal_fill_symbol(kb: &mut KnowledgeBase, sort: Symbol) -> Symbol {
    let qn = kb.qualified_name_of(sort).to_string();
    let internal = format!("{qn}.__fill");
    if let Some(&sym) = kb.symbols.by_qualified_name.get(&internal) {
        return sym;
    }
    let scope = kb.symbols.scope_id(sort);
    kb.symbols
        .define_qualified_only("__fill", &internal, SymbolKind::Goal, scope)
}

/// Every PRIMITIVE sort this KB declares — a sort whose values are LITERALS, not constructor
/// applications ([`crate::kb::load::PRELUDE_SORTS`]) — gets its `fill`. An INFINITE one's is the
/// waiting type check, `Int64.domain(?x) :- anthill.kernel.domain(?x, Int64)`; a FINITE one's
/// ([`FINITE_PRIMITIVES`]) is a clause per literal ([`derive_literal_cases`]).
fn derive_primitives(kb: &mut KnowledgeBase, errors: &mut Vec<LoadError>) {
    debug_assert!(
        FINITE_PRIMITIVES
            .iter()
            .all(|(n, _)| crate::kb::load::PRELUDE_SORTS.contains(n)),
        "a finite primitive is a prelude sort, or the loop below never reaches it",
    );
    for name in crate::kb::load::PRELUDE_SORTS {
        let qn = crate::kb::load::prelude_sort_qn(name);
        let Some(sort) = kb.try_resolve_symbol(&qn) else {
            continue;
        };
        if !kb.has_kind(sort, SymbolKind::Sort) || kb.has_sort_domain(sort) {
            continue;
        }
        let domain = kb
            .symbols
            .declaring_scope(sort)
            .map(|s| s.owner())
            .unwrap_or(sort);
        if let Some(&(_, literals)) = FINITE_PRIMITIVES.iter().find(|(n, _)| n == name) {
            derive_literal_cases(kb, sort, domain, literals);
            continue;
        }
        // A primitive's one clause is its face too: it has a variable head.
        let fill = value_face_symbol(kb, sort).unwrap_or_else(|| internal_fill_symbol(kb, sort));
        if !derive_outer_type_test(kb, sort, domain, fill, errors) {
            return;
        }
    }
}

/// Proposal 077 question 9 (decided 2026-11-27; for `sort Base end`, user 2026-12-08) — the
/// `SortDomain` of a sort with no constructors and no type parameter, the only such sort the
/// loader queues (`load::exit_sort_with_body`), and only one that takes the outer-type test
/// ([`why_no_outer_type_test`]): `load::derive_sort_domains` declined every other
/// ([`declined_with_no_constructors`]). It has no constructor to walk, so its `fill` is the
/// outer-type test, which accepts a value of a sort that requires it (`domain(boom("b"), Base)`
/// holds where `Boom requires Base`), refutes another, and waits on an unbound one. Its relation
/// is the internal `<Sort>.__fill`: it gets no `.domain` to cite, as `Bool` gets none
/// ([`derive_literal_cases`]).
fn derive_no_constructors(kb: &mut KnowledgeBase, job: &DomainJob, errors: &mut Vec<LoadError>) {
    debug_assert!(
        why_no_outer_type_test(kb, job.sort).is_none(),
        "a sort with no constructors that takes no outer-type test is declined before it is derived",
    );
    let fill = internal_fill_symbol(kb, job.sort);
    derive_outer_type_test(kb, job.sort, job.domain, fill, errors);
}

/// Proposal 077 question 9 — why `sort`, a sort with no constructors and no type parameter, takes
/// NO outer-type test as its `fill`; `None` where it takes one. It takes one where its values are
/// those of the sorts that require it: its chain declares no operation (`SortClass::OperationFree`),
/// or its values of its own come from a provision at itself alone
/// (`typing::own_values_by_a_provision_alone`: `Handle provides PartialEq[T = Handle]`, which makes
/// no value; user, 2026-12-08). A spec (`SortClass::Dictionary`) is checked by its value's
/// provider, a deep test (077 question 9, refined 2026-12-05) not built; a sort an operation of
/// its own returns or receives values of (`SortClass::OwnValues`) holds values the outer-type
/// test has not been measured on. ONE RULE for the derivation ([`declined_with_no_constructors`])
/// and for a later load ([`refuse_outer_type_tests_given_an_operation`]), so a program has the
/// test in one load exactly where it has it in two.
fn why_no_outer_type_test(kb: &KnowledgeBase, sort: Symbol) -> Option<&'static str> {
    use crate::kb::typing::SortClass;
    match crate::kb::typing::sort_class(kb, sort) {
        SortClass::OperationFree => None,
        SortClass::OwnValues if crate::kb::typing::own_values_by_a_provision_alone(kb, sort) => None,
        SortClass::Dictionary => Some(
            "a value typed at it is its provider, which checks it — a test not built yet (proposal \
             077 question 9, refined 2026-12-05)",
        ),
        SortClass::OwnValues => Some(
            "its values are its own (an operation of its own returns or receives one), and no \
             check of them is built yet (proposal 077 question 9)",
        ),
        // The loader queues this job for a sort body that declares no constructor, and the
        // class says it has one.
        SortClass::Data => Some(
            "it declares no constructor in its body, and has constructors: its domain is not \
             derived from one declaration of them",
        ),
    }
}

/// Proposal 077 question 9 — does `sort`, a sort with no constructors and no type parameter, have
/// NO domain ([`why_no_outer_type_test`])? Then the reason is recorded and `true` is answered,
/// before its own `domain` relation or a `SortDomain` block of it is read as its domain
/// (`load::derive_sort_domains`' first pass): a domain written there would stand beside a value
/// no outer-type test was measured on. A citation at such a sort is refused at load, as before
/// (proposal 077 S3.5d).
pub(crate) fn declined_with_no_constructors(kb: &mut KnowledgeBase, sort: Symbol) -> bool {
    let Some(why) = why_no_outer_type_test(kb, sort) else {
        return false;
    };
    decline(kb, sort, format!("a sort with no constructors has no domain when {why}"));
    true
}

/// Proposal 077 question 9 — A SORT WHOSE DOMAIN IS THE OUTER-TYPE TEST IS GIVEN NO OPERATION
/// LATER. The test was derived where the sort took it ([`why_no_outer_type_test`]: its chain
/// declared no operation), and a domain once derived is not derived again
/// (`load::derive_sort_domains`). A later load that declares one — a secondary entry's operation
/// (`namespace q9.Base operation tick() -> Int64 = 1 end`), or one on a sort it requires — makes
/// the sort a spec, whose value is its provider, or a sort an operation of its own makes values
/// of, and the test checks neither. So that load is refused, naming the sort, and so is every load
/// after it while the sort stands so (`/code-review`). The primitives are not asked: their test is
/// what their values are.
///
/// A later PROVISION at the sort itself is not refused (`namespace Handle provides PartialEq[T =
/// Handle] end`, `wi_szkv7`'s abstract `Handle` given an equality): the sort still takes the test,
/// by the same rule that gives it the test when the provision is in its own load. MEASURED, the
/// refusal's first form, any change of the sort's class, failed two of `wi_szkv7`'s rows.
pub(crate) fn refuse_outer_type_tests_given_an_operation(kb: &mut KnowledgeBase) -> Vec<LoadError> {
    let mut sorts: Vec<Symbol> = kb
        .sort_domains
        .iter()
        .filter(|(_, e)| e.kind == SortDomainKind::OuterTypeTest)
        .map(|(s, _)| s.sym())
        .filter(|&s| !crate::kb::load::is_prelude_sort_qn(kb.qualified_name_of(s)))
        .collect();
    sorts.sort_by_key(|s| s.to_bits());
    sorts
        .into_iter()
        .filter_map(|s| {
            let why = why_no_outer_type_test(kb, s)?;
            Some(LoadError::Other {
                message: format!(
                    "`{qn}`'s domain is the outer-type test, derived when its chain declared no \
                     operation (proposal 077 question 9). A later load changes that: {why}. The \
                     test does not check the values `{qn}` has then. Declare its operations in \
                     the load that declares `{qn}`",
                    qn = kb.qualified_name_of(s),
                ),
            })
        })
        .collect()
}

/// Give `sort` the OUTER-TYPE TEST as its `fill` — `fill(?x) :- anthill.kernel.domain(?x,
/// Sort)`, asserted under `domain`, the clause typed at the sort — and record it as the sort's
/// `SortDomain` entry ([`SortDomainKind::OuterTypeTest`]). `false`, said in `errors`, when
/// this KB never declared the test.
fn derive_outer_type_test(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    domain: Symbol,
    fill: Symbol,
    errors: &mut Vec<LoadError>,
) -> bool {
    let Some(check) = kb.try_resolve_symbol(crate::kb::typing::TYPE_DOMAIN_GOAL) else {
        errors.push(LoadError::Other {
            message: format!(
                "WI-20260925-SHED7: `{}` is not declared, so the sort `{}` has no `fill`",
                crate::kb::typing::TYPE_DOMAIN_GOAL,
                kb.qualified_name_of(sort),
            ),
        });
        return false;
    };
    let self_type = kb.make_sort_ref(sort);
    let (x_var, x) = fresh_global_var(kb, "x");
    let head = pos_fn(kb, fill, &[x]);
    let body = vec![pos_fn(kb, check, &[x, self_type])];
    let body_nodes = kb.term_body_to_nodes(&body);
    // WI-20261121-G8E02 — the one clause, labeled by the relation it is the clause of
    // (`Int64.domain`, `Base.__fill`), which names it alone.
    let rid = kb.assert_rule_debruijn_with_nodes(
        head,
        body_nodes,
        ClauseKind::Rule,
        domain,
        None,
        ClauseLabel::Derived(fill),
    );
    kb.install_rule_type_bounds(rid, &[(x_var, crate::eval::value::Value::term(self_type))]);
    kb.record_sort_domain(
        sort,
        SortDomainEntry {
            fill,
            params: Vec::new(),
            conditions: Vec::new(),
            sub_offset: 0,
            kind: SortDomainKind::OuterTypeTest,
            reads: 0,
            fielded: false,
        },
    );
    true
}

/// A FINITE primitive's `fill`, in the shape a sort's nullary constructors get
/// (WI-20260911-5TK6B; 060 §2.3, "The head decides the mode"): ONE CLAUSE PER LITERAL, the
/// literal in the head, in `literals`' order — `Bool.__fill(true)`, `Bool.__fill(false)`. A bound
/// value selects the one clause its literal heads, a check with no case proposed and refuted; an
/// unbound one matches both heads in turn. Each case is a fact: a literal has no field, so no
/// clause reads a dictionary and none is a case a round of generation pays for.
///
/// NO VALUE FACE, AND NO NAME FOR ONE (user, 2026-11-27: "why we need Bool.domain?").
/// `<Sort>.domain` is superseded by `SortDomain[T].fill` (060 §2.3): it names a sort, so it
/// cannot take a domain from a type parameter's dictionary, and nothing reaches this `fill`
/// through it — a typed head, a field and a dictionary all call `apply_domain`. The loader mints
/// `<Sort>.domain` only for a face's citation to find, so it mints none here
/// ([`is_finite_primitive_qn`]): a goal or a citation of `Bool.domain` names nothing, refused
/// at load as any unknown name is, where a minted name with no clause would answer nothing.
fn derive_literal_cases(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    domain: Symbol,
    literals: &[(&str, Literal)],
) {
    let fill = internal_fill_symbol(kb, sort);
    kb.record_sort_domain(
        sort,
        SortDomainEntry {
            fill,
            params: Vec::new(),
            conditions: Vec::new(),
            sub_offset: 0,
            kind: SortDomainKind::Derived,
            reads: 0,
            fielded: false,
        },
    );
    for (name, lit) in literals {
        let value = kb.alloc(Term::Const(lit.clone()));
        let head = pos_fn(kb, fill, &[value]);
        let body_nodes = kb.term_body_to_nodes(&[]);
        // WI-20261121-G8E02 — a case is labeled by the domain and its literal,
        // `<Sort>.domain-<literal>`, as a constructor's case is by its constructor.
        let case_label = format!("domain-{name}");
        let case_label = kb.derived_label(sort, &case_label);
        kb.assert_rule_debruijn_with_nodes(
            head,
            body_nodes,
            ClauseKind::Rule,
            domain,
            None,
            ClauseLabel::Derived(case_label),
        );
    }
}

/// The CONDITIONS of every candidate — the parameters some field fills — as a LEAST
/// fixpoint: a field of type `H[args]` fills the arguments at `H`'s own conditions, and `H`
/// may be a candidate of this batch whose conditions are still growing.
fn condition_fixpoint(
    kb: &KnowledgeBase,
    candidates: &[Candidate],
) -> HashMap<Symbol, BTreeSet<usize>> {
    let mut conds: HashMap<Symbol, BTreeSet<usize>> = candidates
        .iter()
        .map(|c| (kb.canonical_sort_sym(c.job.sort), BTreeSet::new()))
        .collect();
    let params_of: HashMap<Symbol, &[DomainParam]> = candidates
        .iter()
        .map(|c| (kb.canonical_sort_sym(c.job.sort), c.job.params.as_slice()))
        .collect();
    loop {
        let mut changed = false;
        for c in candidates {
            let canon = kb.canonical_sort_sym(c.job.sort);
            let mut found: BTreeSet<usize> = BTreeSet::new();
            for fs in &c.fields {
                for &(_, t) in fs {
                    collect_conditions(kb, t, c, &conds, &params_of, &mut found);
                }
            }
            let entry = conds.get_mut(&canon).expect("every candidate is seeded");
            for i in found {
                changed |= entry.insert(i);
            }
        }
        if !changed {
            return conds;
        }
    }
}

/// The parameters of `c` a field of type `t` fills — see [`condition_fixpoint`].
fn collect_conditions(
    kb: &KnowledgeBase,
    t: TermId,
    c: &Candidate,
    conds: &HashMap<Symbol, BTreeSet<usize>>,
    params_of: &HashMap<Symbol, &[DomainParam]>,
    out: &mut BTreeSet<usize>,
) {
    if t == c.self_type {
        return;
    }
    if let Some(i) = param_index(kb, t, &c.job.params) {
        out.insert(i);
        return;
    }
    // A tuple fills each of its components.
    if let Some(components) = tuple_components(kb, t) {
        for (_, component) in components {
            collect_conditions(kb, component, c, conds, params_of, out);
        }
        return;
    }
    let Some(head) = type_head(kb, t) else {
        return;
    };
    let hc = kb.canonical_sort_sym(head);
    let (params, filled): (&[DomainParam], Vec<usize>) = match (conds.get(&hc), params_of.get(&hc)) {
        (Some(set), Some(ps)) => (ps, set.iter().copied().collect()),
        _ => match kb.sort_domain(hc) {
            Some(e) => (e.params.as_slice(), e.conditions.clone()),
            None => return,
        },
    };
    for j in filled {
        if let Some(arg) = condition_arg_term(kb, t, &params[j]) {
            collect_conditions(kb, arg, c, conds, params_of, out);
        }
    }
}

/// The candidates that CAN be filled, as a GREATEST fixpoint: a sort drops out when some
/// field of some entity names a type with no `SortDomain` — a function type, a sort with no
/// constructors that is no primitive, a sort that itself dropped out, or a tuple holding one
/// — at a position `fill` reads. Mutually recursive sorts keep each other.
fn fillable_fixpoint(
    kb: &mut KnowledgeBase,
    candidates: &[Candidate],
    conds: &HashMap<Symbol, BTreeSet<usize>>,
    declined: &HashSet<Symbol>,
) -> HashSet<Symbol> {
    let mut alive: HashSet<Symbol> = candidates
        .iter()
        .map(|c| kb.canonical_sort_sym(c.job.sort))
        .filter(|s| !declined.contains(s))
        .collect();
    let params_of: HashMap<Symbol, Vec<DomainParam>> = candidates
        .iter()
        .map(|c| (kb.canonical_sort_sym(c.job.sort), c.job.params.clone()))
        .collect();
    loop {
        let mut dropped: Vec<(Symbol, String)> = Vec::new();
        for c in candidates {
            let canon = kb.canonical_sort_sym(c.job.sort);
            if !alive.contains(&canon) {
                continue;
            }
            'fields: for (ci, fs) in c.fields.iter().enumerate() {
                for &(f, t) in fs {
                    if !field_fillable(kb, t, c, &alive, conds, &params_of) {
                        dropped.push((
                            c.job.sort,
                            format!(
                                "field `{}` of constructor `{}` has a type with no \
                                 `SortDomain`, so the field cannot be filled",
                                kb.qualified_name_of(f),
                                kb.qualified_name_of(c.job.ctors[ci].ctor),
                            ),
                        ));
                        break 'fields;
                    }
                }
            }
        }
        if dropped.is_empty() {
            return alive;
        }
        for (s, reason) in dropped {
            alive.remove(&kb.canonical_sort_sym(s));
            decline(kb, s, reason);
        }
    }
}

/// Can a field of type `t` of candidate `c` be filled, given the sorts still `alive`?
fn field_fillable(
    kb: &KnowledgeBase,
    t: TermId,
    c: &Candidate,
    alive: &HashSet<Symbol>,
    conds: &HashMap<Symbol, BTreeSet<usize>>,
    params_of: &HashMap<Symbol, Vec<DomainParam>>,
) -> bool {
    if t == c.self_type || param_index(kb, t, &c.job.params).is_some() {
        return true;
    }
    // A tuple can be filled where each of its components can.
    if let Some(components) = tuple_components(kb, t) {
        return components
            .into_iter()
            .all(|(_, component)| field_fillable(kb, component, c, alive, conds, params_of));
    }
    let Some(head) = type_head(kb, t) else {
        return false;
    };
    let hc = kb.canonical_sort_sym(head);
    let (params, filled): (Vec<DomainParam>, Vec<usize>) = if alive.contains(&hc) {
        (
            params_of.get(&hc).cloned().unwrap_or_default(),
            conds
                .get(&hc)
                .map(|s| s.iter().copied().collect())
                .unwrap_or_default(),
        )
    } else if let Some(e) = kb.sort_domain(hc) {
        (e.params.clone(), e.conditions.clone())
    } else {
        return false;
    };
    filled.into_iter().all(|j| match condition_arg_term(kb, t, &params[j]) {
        Some(arg) => field_fillable(kb, arg, c, alive, conds, params_of),
        // An argument the type does not write is a fresh type — filled when something pins
        // it, as `[]`'s element is.
        None => true,
    })
}

/// The resolver primitive a derived clause is spelled with.
struct ClauseSyms {
    apply: Symbol,
    /// What a PARAMETRIC `fill` needs to read its dictionary — `None` in a KB that never
    /// loaded `anthill.reflect`, where no parametric sort has a domain.
    reads: Option<ReadSyms>,
}

struct ReadSyms {
    find_dictionary: Symbol,
    spec: Symbol,
    out_label: Symbol,
    sub: Symbol,
    dict_ctor: Symbol,
    dict_impl: Symbol,
}

impl ClauseSyms {
    fn resolve(kb: &mut KnowledgeBase) -> Option<Self> {
        let reads = (|| {
            let (dict_ctor, dict_impl) = crate::kb::term_view::dictionary_view_syms(kb)?;
            Some(ReadSyms {
                find_dictionary: crate::kb::typing::find_dictionary_symbol(kb)?,
                spec: kb.try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_SPEC)?,
                out_label: kb.intern(crate::kb::typing::REQUIREMENT_OUT_LABEL),
                sub: kb.try_resolve_symbol(DOMAIN_SUB)?,
                dict_ctor,
                dict_impl,
            })
        })();
        Some(Self {
            apply: kb.try_resolve_symbol(crate::kb::typing::APPLY_DOMAIN_GOAL)?,
            reads,
        })
    }

    /// The read symbols — present whenever a clause needs them, because a parametric sort
    /// is declined above where they are absent.
    fn reads(&self) -> &ReadSyms {
        self.reads
            .as_ref()
            .expect("a sort whose `fill` reads a dictionary is declined where the read symbols are absent")
    }
}

/// How one field is filled — see [`fill_goal`].
enum Evidence {
    /// The dictionary the clause was handed: the recursion.
    SelfDict,
    /// Sub-dictionary `k` of it: a parameter's condition.
    Sub(usize),
    /// A type: its dictionary is built from the type when read — a type with no parameter of
    /// the sort's in it, or the sort's own type where the sort has no conditions. No caller
    /// can hand a sub-domain for it, so this builds none below a handed one.
    Type(TermId),
    /// `Dictionary(subs…, impl: H)` for a type `H[args]` mentioning the sort's parameters.
    Dict(Symbol, Vec<Evidence>),
    /// A tuple mentioning the sort's parameters: its `SortDomain` dictionary, which holds its
    /// `Fillable`, `Dictionary(subs…, impl: NamedTuple, labels: (…))`, one sub per component,
    /// and its labels.
    Tuple(Vec<Symbol>, Vec<Evidence>),
    /// A slot of the layout no `fill` reads — `SortDomain`'s own chain, a sort-level
    /// `requires` — in a dictionary built here.
    Placeholder,
}

impl Evidence {
    /// Does filling through this read the clause's own dictionary?
    fn reads_self(&self) -> bool {
        match self {
            Evidence::SelfDict | Evidence::Sub(_) => true,
            Evidence::Dict(_, subs) | Evidence::Tuple(_, subs) => {
                subs.iter().any(Evidence::reads_self)
            }
            Evidence::Type(_) | Evidence::Placeholder => false,
        }
    }
}

/// Emit `c`'s `fill`: ONE CLAUSE PER CONSTRUCTOR, the constructor over fresh fields in its
/// head, base constructors first and each group in declaration order (the module doc's
/// order rules). Returns how many of the clauses read the dictionary.
fn emit_fill_clauses(
    kb: &mut KnowledgeBase,
    syms: &ClauseSyms,
    c: &Candidate,
    entry: &SortDomainEntry,
) -> usize {
    let recursive: Vec<bool> = c
        .fields
        .iter()
        .map(|fs| fs.iter().any(|&(_, t)| mentions_sort(kb, t, c.job.sort)))
        .collect();
    let mut order: Vec<usize> = (0..c.fields.len()).collect();
    order.sort_by_key(|&i| recursive[i]);
    let mut reading = 0;
    for i in order {
        let ctor = c.job.ctors[i].ctor;
        let fs = &c.fields[i];
        let self_var = fresh_global(kb, "self");
        let vars: Vec<TermId> = fs
            .iter()
            .map(|&(f, _)| {
                let name = kb.symbols.local_name(f).to_owned();
                fresh_global(kb, &name)
            })
            .collect();
        let ctor_term = if fs.is_empty() {
            kb.alloc(Term::Ref(ctor))
        } else {
            let named: SmallVec<[(Symbol, TermId); 2]> =
                fs.iter().map(|&(f, _)| f).zip(vars.iter().copied()).collect();
            kb.make_entity_term(ctor, SmallVec::new(), named)
        };
        let mut fills: Vec<TermId> = Vec::with_capacity(fs.len());
        let mut reads_self = false;
        // RECURSIVE FIELDS FIRST inside the case — the other half of fairness.
        for want_rec in [true, false] {
            for (k, &(_, t)) in fs.iter().enumerate() {
                if mentions_sort(kb, t, c.job.sort) != want_rec {
                    continue;
                }
                let ev = evidence(kb, t, c, entry);
                reads_self |= ev.reads_self();
                fills.push(fill_goal(kb, syms, ev, vars[k], self_var));
            }
        }
        let mut body: Vec<TermId> = Vec::with_capacity(fills.len() + 1);
        if reads_self {
            // The clause's IMPLICIT PARAMETER: its own dictionary, a requirement read the
            // citation channel fills — only where the clause reads a condition, so `fill(nil)`
            // is a fact. Witnessed by the head's constructor pattern, the value itself once
            // the head has matched: an unfilled read derives the dictionary from its type.
            body.push(dictionary_read(kb, syms, ctor_term, self_var));
            reading += 1;
        }
        body.extend(fills);
        let head = pos_fn(kb, entry.fill, &[ctor_term]);
        let body_nodes = kb.term_body_to_nodes(&body);
        // WI-20261121-G8E02 — a case is labeled by the domain and its constructor,
        // `<Sort>.domain-<ctor>`: the derivation makes one clause of `fill` per
        // constructor, and the constructor is what tells them apart.
        let case_label = format!("domain-{}", kb.local_name_of(ctor));
        let case_label = kb.derived_label(c.job.sort, &case_label);
        let rid = kb.assert_rule_debruijn_with_nodes(
            head,
            body_nodes,
            ClauseKind::Rule,
            c.job.domain,
            None,
            ClauseLabel::Derived(case_label),
        );
        kb.set_rule_head_span(rid, c.job.span);
    }
    reading
}

/// Emit `c`'s VALUE FACE, `face(?x: Self) :- apply_domain(evidence, ?x)` — the sort's
/// dictionary read (and handed to the fill) where it has conditions, its type otherwise. The
/// bound is the column type a citation reads; the typed-head sweep adds nothing to it
/// (`typing::install_typed_head_domain_goals`: a sort's own domain relation), the fill being
/// its body already.
fn emit_value_face(
    kb: &mut KnowledgeBase,
    syms: &ClauseSyms,
    c: &Candidate,
    entry: &SortDomainEntry,
    face: Symbol,
) {
    let (x_var, x) = fresh_global_var(kb, "x");
    let mut body: Vec<TermId> = Vec::with_capacity(2);
    let evidence = if entry.conditions.is_empty() {
        c.self_type
    } else {
        // Witnessed by `?x`, so a citation routes it from the column's type and an unfilled
        // read derives it from `?x`'s carried type.
        let self_var = fresh_global(kb, "self");
        body.push(dictionary_read(kb, syms, x, self_var));
        self_var
    };
    body.push(pos_fn(kb, syms.apply, &[evidence, x]));
    let head = pos_fn(kb, face, &[x]);
    let body_nodes = kb.term_body_to_nodes(&body);
    // WI-20261121-G8E02 — the face's one clause is labeled by the face, `<Sort>.domain`,
    // which names it alone ([`value_face_symbol`] answers only a relation with no clause).
    let rid = kb.assert_rule_debruijn_with_nodes(
        head,
        body_nodes,
        ClauseKind::Rule,
        c.job.domain,
        None,
        ClauseLabel::Derived(face),
    );
    kb.install_rule_type_bounds(rid, &[(x_var, crate::eval::value::Value::term(c.self_type))]);
    kb.set_rule_head_span(rid, c.job.span);
    kb.record_domain_value_face(face, c.job.sort);
}

/// `find_dictionary(SortDomain, SortDomain, witness, out: out)` — a `fill`'s read of its own
/// `SortDomain` dictionary.
fn dictionary_read(kb: &mut KnowledgeBase, syms: &ClauseSyms, witness: TermId, out: TermId) -> TermId {
    let reads = syms.reads();
    let spec_ref = kb.alloc(Term::Ref(reads.spec));
    kb.alloc(Term::Fn {
        functor: reads.find_dictionary,
        pos_args: SmallVec::from_slice(&[spec_ref, spec_ref, witness]),
        named_args: SmallVec::from_slice(&[(reads.out_label, out)]),
    })
}

/// How a field of type `t` of candidate `c` is filled.
fn evidence(kb: &mut KnowledgeBase, t: TermId, c: &Candidate, entry: &SortDomainEntry) -> Evidence {
    if t == c.self_type {
        return if entry.conditions.is_empty() {
            Evidence::Type(t)
        } else {
            Evidence::SelfDict
        };
    }
    if let Some(i) = param_index(kb, t, &c.job.params) {
        let k = entry
            .conditions
            .iter()
            .position(|&j| j == i)
            .expect("a parameter a field fills is a condition");
        return Evidence::Sub(entry.sub_offset + k);
    }
    if let Some(components) = tuple_components(kb, t) {
        if !term_mentions_params(kb, t, &c.job.params) {
            return Evidence::Type(t);
        }
        let (labels, subs) = components
            .into_iter()
            .map(|(label, component)| (label, evidence(kb, component, c, entry)))
            .unzip();
        return Evidence::Tuple(labels, subs);
    }
    let head = type_head(kb, t).expect("a fillable field type has a nominal head");
    let target = kb
        .sort_domain(head)
        .cloned()
        .expect("a fillable field type's sort has a SortDomain");
    // A sort whose `fill` reads no dictionary is filled through its type, whatever its
    // arguments; so is a type that names none of the sort's parameters.
    if target.conditions.is_empty() || !term_mentions_params(kb, t, &c.job.params) {
        return Evidence::Type(t);
    }
    // THE TYPER'S LAYOUT: the prefix `sub_offset` slots are never read by a `fill`, and a
    // placeholder holds them; the conditions follow.
    let mut subs: Vec<Evidence> = (0..target.sub_offset).map(|_| Evidence::Placeholder).collect();
    for &j in &target.conditions {
        subs.push(match condition_arg_term(kb, t, &target.params[j]) {
            Some(arg) => evidence(kb, arg, c, entry),
            // Unwritten: a fresh type, pending until pinned.
            None => Evidence::Type(fresh_global(kb, "T")),
        });
    }
    Evidence::Dict(head, subs)
}

/// The goal that fills `v` through `ev`: `apply_domain`, the one dispatch — the evidence names
/// whose `fill` runs, never a relation named here.
fn fill_goal(kb: &mut KnowledgeBase, syms: &ClauseSyms, ev: Evidence, v: TermId, self_var: TermId) -> TermId {
    let e = evidence_term(kb, syms, ev, self_var);
    pos_fn(kb, syms.apply, &[e, v])
}

/// The TERM `apply_domain` reads its dictionary from.
fn evidence_term(kb: &mut KnowledgeBase, syms: &ClauseSyms, ev: Evidence, self_var: TermId) -> TermId {
    match ev {
        Evidence::SelfDict => self_var,
        Evidence::Sub(k) => {
            let idx = kb.alloc(Term::Const(Literal::Int(k as i64)));
            pos_fn(kb, syms.reads().sub, &[self_var, idx])
        }
        Evidence::Type(t) => t,
        Evidence::Placeholder => kb.alloc(Term::Bottom),
        Evidence::Dict(head, subs) => {
            let subs: SmallVec<[TermId; 4]> = subs
                .into_iter()
                .map(|s| evidence_term(kb, syms, s, self_var))
                .collect();
            let reads = syms.reads();
            crate::kb::typing::dictionary_term(kb, (reads.dict_ctor, reads.dict_impl), head, &subs)
        }
        Evidence::Tuple(labels, subs) => {
            let subs: SmallVec<[TermId; 4]> = subs
                .into_iter()
                .map(|s| evidence_term(kb, syms, s, self_var))
                .collect();
            let reads = syms.reads();
            let named_tuple = kb
                .named_tuple_sort()
                .expect("a tuple field is filled only where the prelude declares `NamedTuple`");
            // The labels' tuple is viewed by `_N` keys (`term_view::labels_of_view`).
            kb.intern_positional_labels(labels.len());
            let fillable = crate::kb::typing::labelled_dictionary_term(
                kb,
                (reads.dict_ctor, reads.dict_impl),
                named_tuple,
                &subs,
                &labels,
            )
            .expect("a tuple's dictionary is built only where `Dictionary.labels` is declared");
            crate::kb::typing::dictionary_term(kb, (reads.dict_ctor, reads.dict_impl), named_tuple, &[fillable])
        }
    }
}

/// The components of the tuple type `t`, label and type, in the type's order; `None` where `t`
/// is no tuple.
fn tuple_components(kb: &KnowledgeBase, t: TermId) -> Option<Vec<(Symbol, TermId)>> {
    let fields = crate::kb::typing::schema_fields(kb, &crate::eval::value::Value::term(t))?;
    Some(
        fields
            .into_iter()
            .map(|(label, component)| (label, component.expect_term()))
            .collect(),
    )
}

/// Is `t` the canonical variable of one of `params`, and which?
fn param_index(kb: &KnowledgeBase, t: TermId, params: &[DomainParam]) -> Option<usize> {
    let Term::Var(Var::Global(v)) = kb.get_term(t) else {
        return None;
    };
    params
        .iter()
        .position(|p| matches!(kb.get_term(p.var), Term::Var(Var::Global(pv)) if pv == v))
}

/// Does `t` mention any of `params`' canonical variables?
fn term_mentions_params(kb: &KnowledgeBase, t: TermId, params: &[DomainParam]) -> bool {
    let vars: Vec<VarId> = params
        .iter()
        .filter_map(|p| match kb.get_term(p.var) {
            Term::Var(Var::Global(v)) => Some(*v),
            _ => None,
        })
        .collect();
    kb.collect_vars(&t).iter().any(|v| vars.contains(v))
}

/// Does `t` mention the sort `s` (at any depth) — a recursive field?
fn mentions_sort(kb: &KnowledgeBase, t: TermId, s: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(s);
    crate::kb::typing::term_any_subterm(kb, t, &|_, term| match term {
        Term::Ref(h) => kb.canonical_sort_sym(*h) == canon,
        Term::Fn { functor, .. } => kb.canonical_sort_sym(*functor) == canon,
        _ => false,
    })
}

/// The nominal head of a type term, or `None` for a variable, an arrow, a tuple.
fn type_head(kb: &KnowledgeBase, t: TermId) -> Option<Symbol> {
    match kb.get_term(t) {
        Term::Ref(s) => Some(*s),
        Term::Fn { functor, .. } if kb.has_kind(*functor, SymbolKind::Sort) => Some(*functor),
        _ => None,
    }
}

/// The argument the type `ty` writes for the domain parameter `p` — THE reader of a
/// condition's argument, over any carrier: the fill derivation and the typed-head sweep read a
/// type TERM ([`condition_arg_term`]), the resolver and the citation route a `Value`. By the
/// binding key's SHORT NAME (the two sides reach their keys through different resolutions,
/// `pin_type_vars`' rule).
///
/// NAMED ONLY. Every type argument a sort is applied at is written NAMED
/// (`make_parameterized_type`), so no positional application reaches here — debug-asserted
/// rather than read by position, which would have to know where the sort DECLARES `p` among
/// its type parameters (a WI-452 marked structured one shifts it).
pub(crate) fn condition_arg<'a, V: TermView>(
    kb: &'a KnowledgeBase,
    ty: &'a V,
    p: &DomainParam,
) -> Option<ViewItem<'a>> {
    let arg = ty.named_field(kb, kb.local_name_of(p.key));
    debug_assert!(
        arg.is_some() || !matches!(ty.head(kb), ViewHead::Functor { pos_arity, .. } if pos_arity > 0),
        "a sort's type arguments are written named, never positionally",
    );
    arg
}

/// [`condition_arg`] over a type TERM, whose children are terms.
pub(crate) fn condition_arg_term(kb: &KnowledgeBase, t: TermId, p: &DomainParam) -> Option<TermId> {
    condition_arg(kb, &t, p).and_then(|a| a.as_term_id())
}

/// `List[T = ?T]` — the type of the sort's own values, at its canonical parameters.
fn domain_self_type(kb: &mut KnowledgeBase, sort: Symbol, params: &[DomainParam]) -> TermId {
    let base = kb.make_sort_ref(sort);
    if params.is_empty() {
        return base;
    }
    kb.make_parameterized_type(base, &param_bindings(params))
}

fn fresh_global(kb: &mut KnowledgeBase, name: &str) -> TermId {
    fresh_global_var(kb, name).1
}

fn fresh_global_var(kb: &mut KnowledgeBase, name: &str) -> (VarId, TermId) {
    let sym = kb.intern(name);
    let vid = kb.fresh_var(sym);
    (vid, kb.alloc(Term::Var(Var::Global(vid))))
}

fn pos_fn(kb: &mut KnowledgeBase, f: Symbol, args: &[TermId]) -> TermId {
    kb.alloc(Term::Fn {
        functor: f,
        pos_args: SmallVec::from_slice(args),
        named_args: SmallVec::new(),
    })
}
