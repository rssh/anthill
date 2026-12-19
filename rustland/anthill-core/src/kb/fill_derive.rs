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

/// The pass that stamps the outer-type test it gives a sort as its `fill`
/// ([`derive_outer_type_test`]): the kernel's own goal, which a program does not write.
const OUTER_TYPE_TEST_PASS: &str = "anthill.kb.passes.outer_type_test";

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
    /// value and generates nothing ([`derive_outer_type_test`]). An INFINITE literal sort's.
    OuterTypeTest,
    /// Proposal 077 S3b step 6b — the WHOLE-TYPE TEST of `Function` ([`derive_type_test`]): its
    /// values are function values, whose type the test reads (step 6a). Its dictionary holds the
    /// `SortDomain` provider of each of `A`, `B` and `E` (`Function provides SortDomain[T =
    /// Function[A = A, B = B, E = E]] :- SortDomain[T = A], …`, made at the call,
    /// `typing::domain_made_at_the_call`; S3b.6b++,
    /// decided with the user 2026-12-13: "WE CAN CHAIN IMPLICITS WITHOUT TYPEVALUE"), and
    /// `apply_domain` and `apply_check` read the type off them and test a bound value against it,
    /// waiting on an unbound one (`resolve`'s `lower_apply_domain`). No relation runs it: `fill`
    /// and `check` name `<Sort>.__fill`, which has no clause.
    TypeTest,
    /// Proposal 077 S3b.6b++ (decided with the user 2026-12-14: "No, typer only", "Refuse at
    /// load", "Into 6b++") — a sort with no constructors on which no operation is declared, with
    /// or without type parameters (`sort Base end`, `sort Marker[T] end`): IT IS CHECKED ONLY AT
    /// LOAD ([`derive_typer_only`]). Its values are those of the sorts that require it, and
    /// it cannot list them; a run-time test could tell `Marker[T = Int64]` from `Marker[T =
    /// String]` only by reading a value's sort, which nothing at run time does. So the typer
    /// refuses at load a value whose sort does not require the type, and one whose type it does
    /// not know there (`typing::typer_only_type`), and nothing tests the value at run time: its
    /// provider has no condition, and its `check` and `fill` hold of any value, bound or not
    /// (`resolve`'s `lower_apply_domain`; the user: "I'm not sure, that check should wait"). A
    /// column typed at one gets no goal (`typing::install_typed_head_domain_goals`). `fill` and
    /// `check` name `<Sort>.__fill`, which has no clause.
    TyperOnly,
    /// Proposal 077 S3b.6b++ — the provider of an EFFECT KIND with no constructors
    /// (`typing::is_registered_effect_kind`: `Error`, `Modify`): a function type's provider holds
    /// one at each effect of its row, built from the effect's parameters' (`Error`'s from `T`'s),
    /// and the whole-type test reads the row off them. No value has an effect's type, so its
    /// `check` holds for no value and its `fill` waits (`resolve`'s `lower_apply_domain`); the
    /// test reads the provider and never runs it. `fill` and `check` name `<Sort>.__fill`, which
    /// has no clause.
    Effect,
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

/// Proposal 077 §9, S3b — which of `SortDomain`'s two rule members a dispatch runs: `fill`
/// (`apply_domain`), which generates, or `check` (`apply_check`), which walks a bound value and
/// waits on an unbound part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DomainMember {
    Fill,
    Check,
}

impl DomainMember {
    /// The member's name, as a program writes it.
    pub(crate) fn name(self) -> &'static str {
        match self {
            DomainMember::Fill => "fill",
            DomainMember::Check => "check",
        }
    }

    /// The kernel goal that dispatches to it, by its short name.
    pub(crate) fn goal_name(self) -> &'static str {
        match self {
            DomainMember::Fill => "apply_domain",
            DomainMember::Check => "apply_check",
        }
    }

    /// The kernel goal that dispatches to it, qualified.
    pub(crate) fn goal_qn(self) -> &'static str {
        match self {
            DomainMember::Fill => crate::kb::typing::APPLY_DOMAIN_GOAL,
            DomainMember::Check => crate::kb::typing::APPLY_CHECK_GOAL,
        }
    }
}

/// One sort's `SortDomain` — see `KnowledgeBase::sort_domains`.
#[derive(Clone, Debug)]
pub(crate) struct SortDomainEntry {
    /// The relation `fill` runs at this sort: `<Sort>.domain`.
    pub(crate) fill: Symbol,
    /// Proposal 077 §9, S3b — the relation `check` runs at this sort: the waiting clause
    /// `check(?x) :- nonvar(?x), checkCase(?x)` in front of the cases ([`Self::check_cases`]); the
    /// `fill` relation itself where it is the outer-type test, which waits on its own.
    pub(crate) check: Symbol,
    /// How many of the `check` relation's clauses read the dictionary — 0 or 1, the waiting
    /// clause reading it only to hand it to cases that read it. As [`Self::reads`] is for `fill`,
    /// and scanned instead for a written domain's.
    pub(crate) check_reads: usize,
    /// The relation of `check`'s CASES, the constructor in the head (`checkCase`, §9): derived from
    /// the constructors, copied from a written `fill` (decision (A)), or a `SortDomain` block's
    /// own `check`, which the waiting clause stands in front of as it does of derived cases.
    /// `None` where `check` is the outer-type test.
    pub(crate) check_cases: Option<Symbol>,
    /// The sort's declared type parameters in declaration order.
    pub(crate) params: Vec<DomainParam>,
    /// The CONDITIONS, as indices into `params`, in the order the dictionary holds them: the
    /// dictionary's sub `sub_offset + k` is the evidence for `params[conditions[k]]`. A derived
    /// entry's, and a whole-type test's, are every parameter but one a named requirement
    /// introduces (077 S3b.6b++, [`condition_params`]), in declaration order; a `SortDomain`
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
    /// 077 S3b, the `SortDomain` step — the sort's own type, `S[P = P, …]` (`S` where it has no
    /// parameter): the type its `SortDomain` and `Fillable` made at the call are at
    /// (`typing::made_domain_view`), as the row stored for it until that step was
    /// (`eq_derive::carrier_at_own_params`).
    pub(crate) own_type: TermId,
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
            SortDomainKind::OuterTypeTest
            | SortDomainKind::TypeTest
            | SortDomainKind::Effect
            | SortDomainKind::TyperOnly => false,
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
    /// 077 S3b — the block's own `check`, where it writes one; `None` derives it from `fill`
    /// ([`derive_written_check`]).
    pub(crate) check: Option<Symbol>,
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
/// its written `domain` when it has one, and a sort with no constructors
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
            derive_no_constructors(kb, &job);
            continue;
        }
        if let Some(WrittenDomain { fill, check, conditions }) = written {
            // A WRITTEN domain is the sort's `fill` as it stands, read at the conditions it
            // writes — where the typer lays them out, after `SortDomain`'s own chain and the
            // sort's sort-level `requires`, as for a derived one.
            let sub_offset = if conditions.is_empty() {
                0
            } else {
                crate::kb::typing::sort_domain_sub_offset(kb, job.sort)
            };
            // 077 S3b — its `check`: the waiting clause, in front of the block's own `check` or
            // of the cases derived from `fill` (decision (A)). A written `check` waits as a
            // derived one does (§5.3: `check` generates nothing).
            let check_rel = check_symbol(kb, job.sort);
            let cases = match check {
                Some(written) => written,
                None => check_case_symbol(kb, job.sort),
            };
            let unconditional = conditions.is_empty();
            let own_type = crate::kb::eq_derive::carrier_at_own_params(kb, job.sort);
            let entry = SortDomainEntry {
                fill,
                check: check_rel,
                // A written domain's reads are scanned where it is called (`resolve::fill_goal`).
                check_reads: 0,
                check_cases: Some(cases),
                params: job.params.clone(),
                conditions,
                sub_offset,
                kind: SortDomainKind::Written,
                reads: 0,
                fielded: false,
                own_type,
            };
            kb.record_sort_domain(job.sort, entry.clone());
            match check {
                None => derive_written_check(kb, job.sort, &entry),
                Some(written) => wait_in_written_check(kb, fill, written, check_rel),
            }
            // The waiting clause hands the cases nothing where no condition is read; where one
            // is, it is emitted once the typer has lowered the cases' goals
            // ([`emit_written_check_waits`]), which gives them their reads.
            if unconditional {
                let wait = WaitSyms::resolve(kb);
                emit_check_wait_with(kb, &wait, None, &entry, job.domain, Some(job.span), 0);
            }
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
    // 077 S3b.6b++ — EVERY PARAMETER IS A CONDITION, one no field fills (a phantom, `Ph[T]`'s)
    // too: a provider is built from its parameters' providers (decided with the user
    // 2026-12-13, "WE CAN CHAIN IMPLICITS WITHOUT TYPEVALUE"), so the type read off it names each
    // of them, and the whole-type test tells `Ph[T = Int64]` from `Ph[T = String]`. Before, the
    // conditions were the parameters some field fills, a least fixpoint over the batch.
    let conditions: HashMap<Symbol, BTreeSet<usize>> = candidates
        .iter()
        .map(|c| (kb.canonical_sort_sym(c.job.sort), condition_params(kb, c.job.sort, &c.job.params)))
        .collect();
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
        let (check, cases) = (check_symbol(kb, c.job.sort), check_case_symbol(kb, c.job.sort));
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
        let own_type = crate::kb::eq_derive::carrier_at_own_params(kb, c.job.sort);
        kb.record_sort_domain(
            c.job.sort,
            SortDomainEntry {
                fill,
                check,
                // Counted as the clauses are emitted, below, as `reads` is.
                check_reads: 0,
                check_cases: Some(cases),
                params: c.job.params.clone(),
                conditions: conds,
                sub_offset,
                kind: SortDomainKind::Derived,
                // Counted as the clauses are emitted, below.
                reads: 0,
                fielded: c.fields.iter().any(|fs| !fs.is_empty()),
                own_type,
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
        let check_reads = emit_check_wait(kb, &syms, &entry, c.job.domain, Some(c.job.span), reads);
        let recorded = kb.sort_domain_mut(c.job.sort).expect("the entry was recorded above");
        recorded.reads = reads;
        recorded.check_reads = check_reads;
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
/// `.domain` names something else ([`value_face_symbol`]), and the relation of a sort with no
/// constructors, which has no clause ([`derive_no_constructors`]).
fn internal_fill_symbol(kb: &mut KnowledgeBase, sort: Symbol) -> Symbol {
    internal_symbol(kb, sort, "__fill", "__fill")
}

/// 077 S3b — `<Sort>.__check`, `check`'s waiting clause, printed `check`.
fn check_symbol(kb: &mut KnowledgeBase, sort: Symbol) -> Symbol {
    internal_symbol(kb, sort, "__check", "check")
}

/// 077 S3b — `<Sort>.__checkCase`, `check`'s derived or copied cases, printed `checkCase`.
fn check_case_symbol(kb: &mut KnowledgeBase, sort: Symbol) -> Symbol {
    internal_symbol(kb, sort, "__checkCase", "checkCase")
}

/// `<Sort>.<name>`, a relation of the derivation's own that no program names: `__fill`, and
/// `check`'s `__check`, `__checkCase` and the copies of the rules a written `fill` reaches (077
/// S3b). Printed `shown`: a waiting `check` is an answer's residual, `nonvar(?_), checkCase(?_)`,
/// which reads as §5.3 writes the clause. Only the printed name: the symbol is found by its
/// qualified name, which no program declares, and no scope holds it under `shown`.
fn internal_symbol(kb: &mut KnowledgeBase, sort: Symbol, name: &str, shown: &str) -> Symbol {
    let qn = kb.qualified_name_of(sort).to_string();
    let internal = format!("{qn}.{name}");
    if let Some(&sym) = kb.symbols.by_qualified_name.get(&internal) {
        return sym;
    }
    let scope = kb.symbols.scope_id(sort);
    kb.symbols
        .define_qualified_only(shown, &internal, SymbolKind::Goal, scope)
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

/// Proposal 077 question 9 (decided 2026-11-27) — the `SortDomain` of a sort with no
/// constructors that has one ([`why_no_outer_type_test`]): `load::derive_sort_domains` declined
/// every other ([`declined_with_no_constructors`]). It has no constructor to walk. An effect kind
/// takes the effect's provider, `Function` the whole-type test, and every other such sort, one
/// on which no operation is declared, is checked only at load ([`SortDomainKind::TyperOnly`];
/// S3b.6b++, decided with the user 2026-12-14). Its relation is the internal `<Sort>.__fill`: it
/// gets no `.domain` to cite, as `Bool` gets none ([`derive_literal_cases`]).
fn derive_no_constructors(kb: &mut KnowledgeBase, job: &DomainJob) {
    debug_assert!(
        why_no_outer_type_test(kb, job.sort).is_none(),
        "a sort with no constructors that has no domain is declined before it is derived",
    );
    let fill = internal_fill_symbol(kb, job.sort);
    if crate::kb::typing::is_registered_effect_kind(kb, job.sort) {
        derive_type_test(kb, job, fill, SortDomainKind::Effect);
        return;
    }
    if kb.qualified_name_of(kb.canonical_sort_sym(job.sort)) == crate::kb::typing::FUNCTION_SPEC_QNAME {
        derive_type_test(kb, job, fill, SortDomainKind::TypeTest);
        return;
    }
    derive_typer_only(kb, job, fill);
}

/// Proposal 077 S3b.6b++ (decided with the user 2026-12-14) — the `SortDomain` of a sort with no
/// constructors on which no operation is declared ([`SortDomainKind::TyperOnly`]): a provider
/// with NO CONDITION, whatever parameters the sort has. Nothing at run time reads the type it is
/// for, so it holds no provider of a parameter: `Marker provides SortDomain[T = Marker[T = T]]`,
/// with no `:- SortDomain[T = T]` (the user: "Why SortDomain[Marker[T]].check should ask T ?").
fn derive_typer_only(kb: &mut KnowledgeBase, job: &DomainJob, fill: Symbol) {
    let sub_offset = crate::kb::typing::sort_domain_sub_offset(kb, job.sort);
    let own_type = crate::kb::eq_derive::carrier_at_own_params(kb, job.sort);
    kb.record_sort_domain(
        job.sort,
        SortDomainEntry {
            fill,
            check: fill,
            check_reads: 0,
            check_cases: None,
            params: job.params.clone(),
            conditions: Vec::new(),
            sub_offset,
            kind: SortDomainKind::TyperOnly,
            reads: 0,
            fielded: false,
            own_type,
        },
    );
}

/// Is `sort` checked only at load ([`SortDomainKind::TyperOnly`])?
pub(crate) fn is_typer_only_sort(kb: &KnowledgeBase, sort: Symbol) -> bool {
    kb.sort_domain(kb.canonical_sort_sym(sort))
        .is_some_and(|entry| entry.kind == SortDomainKind::TyperOnly)
}

/// 077 S3b.6b++ — does the `SortDomain` of `sort` compare a value's whole type with the type
/// tested ([`SortDomainKind::TypeTest`], [`SortDomainKind::Effect`]): `Function`'s, which reads a
/// function value's type, its parts included.
pub(crate) fn tests_the_whole_type(kb: &KnowledgeBase, sort: Symbol) -> bool {
    kb.sort_domain(kb.canonical_sort_sym(sort))
        .is_some_and(|entry| matches!(entry.kind, SortDomainKind::TypeTest | SortDomainKind::Effect))
}

/// Proposal 077 S3b step 6b — the `SortDomain` of `Function`: the WHOLE-TYPE TEST
/// ([`SortDomainKind::TypeTest`]); and (S3b.6b++) of an effect kind with no constructors
/// ([`SortDomainKind::Effect`]). Its conditions are every parameter, in declaration
/// order, each its argument's `SortDomain` provider (made at the call,
/// `typing::domain_made_at_the_call`): the test reads the
/// argument, as a type, off the provider held there, and compares it with what the value's sort
/// declares — a `tag` holds no `T` value. The layout is the typer's
/// (`typing::sort_domain_sub_offset`), as for every `SortDomain` dictionary. No clause is
/// emitted: `fill` names `<Sort>.__fill`, which nothing calls.
fn derive_type_test(kb: &mut KnowledgeBase, job: &DomainJob, fill: Symbol, kind: SortDomainKind) {
    let sub_offset = crate::kb::typing::sort_domain_sub_offset(kb, job.sort);
    let conditions = condition_params(kb, job.sort, &job.params).into_iter().collect();
    let own_type = crate::kb::eq_derive::carrier_at_own_params(kb, job.sort);
    kb.record_sort_domain(
        job.sort,
        SortDomainEntry {
            fill,
            check: fill,
            check_reads: 0,
            check_cases: None,
            params: job.params.clone(),
            conditions,
            sub_offset,
            kind,
            reads: 0,
            fielded: false,
            own_type,
        },
    );
}

/// Proposal 077 question 9 — why `sort`, a sort with no constructors, has NO domain
/// ([`derive_no_constructors`]); `None` where it has one. `Function` has one (077 S3b step 6b),
/// and an effect kind (S3b.6b++). Every other has one where its values are those of the sorts that
/// require it, which is checked only at load (S3b.6b++, [`SortDomainKind::TyperOnly`]): its chain
/// declares no operation (`SortClass::OperationFree`), or its values of its own come from a
/// provision at itself alone (`typing::own_values_by_a_provision_alone`: `Handle provides
/// PartialEq[T = Handle]`, which makes no value; user, 2026-12-08). A spec (`SortClass::Dictionary`)
/// is checked by its value's provider, a deep test (077 question 9, refined 2026-12-05) not built;
/// a sort an operation of its own returns or receives values of (`SortClass::OwnValues`) holds
/// values of its own, which the typer's test does not cover. ONE RULE for the derivation
/// ([`declined_with_no_constructors`]) and for a later load
/// ([`refuse_outer_type_tests_given_an_operation`]), so a program has the domain in one load
/// exactly where it has it in two.
fn why_no_outer_type_test(kb: &KnowledgeBase, sort: Symbol) -> Option<&'static str> {
    use crate::kb::typing::SortClass;
    // 077 S3b step 6b — `Function`'s values are function values, whose type the type test reads
    // (step 6a): it takes the whole-type test, though it declares `apply`.
    if kb.qualified_name_of(kb.canonical_sort_sym(sort)) == crate::kb::typing::FUNCTION_SPEC_QNAME {
        return None;
    }
    // 077 S3b.6b++ — an effect kind takes the effect's provider ([`SortDomainKind::Effect`]),
    // which a function type's provider holds at its row: no value has its type, whatever
    // operations it declares.
    if crate::kb::typing::is_registered_effect_kind(kb, sort) {
        return None;
    }
    // 077 S3b step 6b — a type constructor (`Concat`, `Without`, …) is no marker: a type written
    // with it reduces to another type, whose values are the ones it holds. The whole-type test
    // reads no reduction, and at `Concat[A = (x: Int64), B = (y: Int64)]` it refused `(x: 1, y:
    // 2)` (MEASURED); with no domain, the written test there is refused at load, as before.
    if crate::kb::typing::is_type_ctor_sort(kb, sort) {
        return Some(
            "it is a type constructor: a type written with it reduces to another type, whose \
             values are the ones it holds, and the whole-type test reads no reduction",
        );
    }
    // 077 S3b.6b++ (decided with the user 2026-12-15, "Yes, count rules") — A RULE IS AN
    // OPERATION, one that returns a `Relation`: a sort that declares one — in its body, in a block
    // that adds to it, or in a sort it requires —, with or without type parameters, is a spec, its
    // members run through its provider's dictionary (`SortDomain`'s `fill` and `check`,
    // `Classical`'s `excluded_middle`). Until then a sort's class read its `operation`s alone, and
    // 6b kept a sort with rules and no type parameter at the test it had before
    // (`sort Pickable rule pick(?x) end`), which 6b++ made the test at load alone.
    if crate::kb::typing::chain_declares_a_rule(kb, sort) {
        return Some(
            "it declares a rule, an operation that returns a `Relation`, which runs through its \
             provider's dictionary: a value typed at it is its provider, which checks it — a test \
             not built yet (proposal 077 question 9, refined 2026-12-05)",
        );
    }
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

/// Proposal 077 question 9 — does `sort`, a sort with no constructors, have NO domain
/// ([`why_no_outer_type_test`])? Then the reason is recorded and `true` is answered, before its
/// own `domain` relation or a `SortDomain` block of it is read as its domain
/// (`load::derive_sort_domains`' first pass): a domain written there would stand beside a value
/// no test was measured on. A citation at such a sort is refused at load, as before
/// (proposal 077 S3.5d).
pub(crate) fn declined_with_no_constructors(kb: &mut KnowledgeBase, sort: Symbol) -> bool {
    let Some(why) = why_no_outer_type_test(kb, sort) else {
        return false;
    };
    decline(kb, sort, format!("a sort with no constructors has no domain when {why}"));
    true
}

/// Proposal 077 question 9 — A SORT WITH NO CONSTRUCTORS WHOSE DOMAIN WAS DERIVED IS GIVEN NO
/// OPERATION LATER. Its test — the outer-type test, the whole-type test, or since S3b.6b++ the
/// check made only at load — was derived where the sort took it ([`why_no_outer_type_test`]: its chain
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
    // 077 S3b step 6b — a marker's whole-type test is held to the same rule.
    let mut sorts: Vec<(Symbol, &'static str)> = kb
        .sort_domains
        .iter()
        .filter_map(|(s, e)| match e.kind {
            SortDomainKind::OuterTypeTest => Some((s.sym(), "outer-type test")),
            SortDomainKind::TypeTest => Some((s.sym(), "whole-type test")),
            SortDomainKind::TyperOnly => Some((s.sym(), "check made only at load")),
            SortDomainKind::Derived | SortDomainKind::Written | SortDomainKind::Effect => None,
        })
        .filter(|&(s, _)| !crate::kb::load::is_prelude_sort_qn(kb.qualified_name_of(s)))
        .collect();
    sorts.sort_by_key(|(s, _)| s.to_bits());
    sorts
        .into_iter()
        .filter_map(|(s, test)| {
            let why = why_no_outer_type_test(kb, s)?;
            Some(LoadError::Other {
                message: format!(
                    "`{qn}`'s domain is the {test}, derived when its chain declared no \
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
    // 077 S3b step 2 — the goal is the kernel's, and says so: stamped by the pass that builds it,
    // so the typer's refusal of a written kernel test (`refuse_written_type_test`) passes it.
    let pass = kb.register_pass(OUTER_TYPE_TEST_PASS);
    let body_nodes: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> = kb
        .term_body_to_nodes(&body)
        .into_iter()
        .map(|goal| {
            let expr = goal.as_expr().expect("a goal built from a term is an expression").clone();
            crate::kb::node_occurrence::NodeOccurrence::synthesized_expr(expr, goal, pass, None)
        })
        .collect();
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
    let own_type = crate::kb::eq_derive::carrier_at_own_params(kb, sort);
    kb.record_sort_domain(
        sort,
        SortDomainEntry {
            fill,
            // 077 §9: a primitive's `check` is the outer-type test, the clause its `fill` is —
            // it waits on an unbound value and walks nothing.
            check: fill,
            check_reads: 0,
            check_cases: None,
            params: Vec::new(),
            conditions: Vec::new(),
            sub_offset: 0,
            kind: SortDomainKind::OuterTypeTest,
            reads: 0,
            fielded: false,
            own_type,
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
    let (check, cases) = (check_symbol(kb, sort), check_case_symbol(kb, sort));
    let own_type = crate::kb::eq_derive::carrier_at_own_params(kb, sort);
    let entry = SortDomainEntry {
        fill,
        check,
        check_reads: 0,
        check_cases: Some(cases),
        params: Vec::new(),
        conditions: Vec::new(),
        sub_offset: 0,
        kind: SortDomainKind::Derived,
        reads: 0,
        fielded: false,
        own_type,
    };
    kb.record_sort_domain(sort, entry.clone());
    for (name, lit) in literals {
        // 077 S3b — `check`'s case beside `fill`'s, the literal in the head of each (§9: `Bool`'s
        // `check` is `List`'s shape).
        for (relation, prefix) in [(fill, "domain"), (cases, "check")] {
            let value = kb.alloc(Term::Const(lit.clone()));
            let head = pos_fn(kb, relation, &[value]);
            let body_nodes = kb.term_body_to_nodes(&[]);
            // WI-20261121-G8E02 — a case is labeled by the domain and its literal,
            // `<Sort>.domain-<literal>`, as a constructor's case is by its constructor;
            // `check`'s, `<Sort>.check-<literal>`.
            let case_label = format!("{prefix}-{name}");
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
    let wait = WaitSyms::resolve(kb);
    emit_check_wait_with(kb, &wait, None, &entry, domain, None, 0);
}

/// Proposal 077 S3b.6b++ — a provider's CONDITIONS: every parameter of `sort`, in declaration
/// order, but one a named requirement introduces (`SortedSet`'s `O`, by `requires O: WeakOrd[T]`),
/// whose provider the layout holds in that requirement's slot (`typing::sort_domain_binder_slots`;
/// decided with the user 2026-12-13, "Hold O's provider"): `SortDomain[T = ByLength]` is not asked.
fn condition_params(kb: &mut KnowledgeBase, sort: Symbol, params: &[DomainParam]) -> BTreeSet<usize> {
    let binders: HashSet<Symbol> = crate::kb::typing::sort_domain_binder_slots(kb, sort)
        .into_iter()
        .map(|(key, _, _)| key)
        .collect();
    (0..params.len()).filter(|&j| !binders.contains(&params[j].key)).collect()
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
                        let field = kb.qualified_name_of(f);
                        let ctor = kb.qualified_name_of(c.job.ctors[ci].ctor);
                        let why = format!(
                            "field `{field}` of constructor `{ctor}` has a type with no \
                             `SortDomain`, so the field cannot be filled",
                        );
                        dropped.push((c.job.sort, why));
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
    kb: &mut KnowledgeBase,
    t: TermId,
    c: &Candidate,
    alive: &HashSet<Symbol>,
    conds: &HashMap<Symbol, BTreeSet<usize>>,
    params_of: &HashMap<Symbol, Vec<DomainParam>>,
) -> bool {
    // 077 S3b.6b++ — a value in a type's bracket (`3` in `Vec[T = T, N = 3]`, a `Denoted` type)
    // has its one-value provider.
    if t == c.self_type
        || param_index(kb, t, &c.job.params).is_some()
        || crate::kb::typing::is_denoted_type(kb, &t)
    {
        return true;
    }
    // 077 S3b.6b++ — an arrow is `Function` applied, and is filled as any sort's application is:
    // through its provider, built from its arguments' (a marker's the same way). A closed effect
    // row can be where each of its effects can; an open one cannot.
    if let Some(applied) = crate::kb::typing::arrow_as_function_term(kb, t) {
        return field_fillable(kb, applied, c, alive, conds, params_of);
    }
    match crate::kb::typing::effect_row_of(kb, &t) {
        Some(crate::kb::typing::EffectRow::Closed(labels)) => {
            return labels.iter().all(|label| {
                !crate::kb::typing::effect_leaves_a_parameter_open(kb, label)
                    && crate::kb::node_occurrence::value_to_term(kb, label)
                        .is_ok_and(|l| field_fillable(kb, l, c, alive, conds, params_of))
            })
        }
        Some(crate::kb::typing::EffectRow::Tail(var)) => return field_fillable(kb, var, c, alive, conds, params_of),
        Some(crate::kb::typing::EffectRow::Open) => return false,
        None => {}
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
    /// `apply_check`, the dispatch `check`'s cases write (077 S3b).
    apply_check: Symbol,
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
            apply_check: kb.try_resolve_symbol(crate::kb::typing::APPLY_CHECK_GOAL)?,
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
#[derive(Clone)]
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
        let mut checks: Vec<TermId> = Vec::with_capacity(fs.len());
        let mut reads_self = false;
        // RECURSIVE FIELDS FIRST inside the case — the other half of fairness.
        for want_rec in [true, false] {
            for (k, &(_, t)) in fs.iter().enumerate() {
                if mentions_sort(kb, t, c.job.sort) != want_rec {
                    continue;
                }
                let ev = evidence(kb, t, c, entry);
                reads_self |= ev.reads_self();
                // 077 S3b — `check`'s case reads each field as `fill`'s does, through the same
                // evidence, and runs its `check`.
                checks.push(domain_goal(kb, syms, syms.apply_check, ev.clone(), vars[k], self_var));
                fills.push(fill_goal(kb, syms, ev, vars[k], self_var));
            }
        }
        if reads_self {
            reading += 1;
        }
        let ctor_name = kb.local_name_of(ctor).to_string();
        // `fill`'s case, then `check`'s (077 S3b, §9: "the derivation emits `fill`, `check` and
        // `checkCase` from one walk of the constructors").
        let cases = entry.check_cases.expect("a derived domain's `check` has cases");
        for (relation, goals, prefix) in [(entry.fill, fills, "domain"), (cases, checks, "check")] {
            let mut body: Vec<TermId> = Vec::with_capacity(goals.len() + 1);
            if reads_self {
                // The clause's IMPLICIT PARAMETER: its own dictionary, a requirement read the
                // citation channel fills — only where the clause reads a condition, so `fill(nil)`
                // is a fact. Witnessed by the head's constructor pattern, the value itself once
                // the head has matched: an unfilled read derives the dictionary from its type.
                body.push(dictionary_read(kb, syms, ctor_term, self_var));
            }
            body.extend(goals);
            let head = pos_fn(kb, relation, &[ctor_term]);
            let body_nodes = kb.term_body_to_nodes(&body);
            // WI-20261121-G8E02 — a case is labeled by the domain and its constructor,
            // `<Sort>.domain-<ctor>`: the derivation makes one clause of `fill` per
            // constructor, and the constructor is what tells them apart. `check`'s,
            // `<Sort>.check-<ctor>`.
            let case_label = format!("{prefix}-{ctor_name}");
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
    }
    reading
}

/// What `check`'s waiting clause is spelled with (077 S3b): `nonvar`, and the marker that hands
/// the cases the dictionary — both registered by the bootstrap.
struct WaitSyms {
    nonvar: Symbol,
    within: Symbol,
}

impl WaitSyms {
    fn resolve(kb: &mut KnowledgeBase) -> Self {
        WaitSyms {
            nonvar: kb
                .try_resolve_symbol(NONVAR_GOAL)
                .expect("bootstrap registers `nonvar`"),
            within: kb
                .try_resolve_symbol(crate::kb::resolve::WITHIN_REQUIREMENTS)
                .expect("bootstrap registers the `__within_requirements` marker"),
        }
    }
}

/// The builtin `check`'s waiting clause asks first (`kernel-language.md` §8.3: a clause that asks
/// `nonvar` of an unbound variable of its caller does not run while it is unbound).
const NONVAR_GOAL: &str = "anthill.reflect.nonvar";

/// Proposal 077 §9, S3b — emit `entry`'s `check`, the ONE WAITING CLAUSE in front of its cases:
/// `check(?x) :- nonvar(?x), checkCase(?x)`. It does not run while `?x` is unbound, so `check`
/// waits where `fill` generates, by the ordinary semantics of a rule (§8.3), and each case waits
/// on its own open part through its fields' `check`. The case goal rides in the marker a
/// citation's dictionaries ride (`__within_requirements`), one slot per read of the cases: where
/// `case_reads` of them read the dictionary, the clause reads it too and hands it to them,
/// `check(?x) :- nonvar(?x), find_dictionary(SortDomain, SortDomain, ?x, out: ?self),
/// __within_requirements(checkCase(?x), checkCase, ?self, …)`; where none does, the marker hands
/// nothing, `__within_requirements(checkCase(?x), checkCase)`. Returns how many reads the clause
/// has, 0 or 1 — what `apply_check` hands it ([`SortDomainEntry::check_reads`]).
///
/// ALWAYS IN THE MARKER, as a routed goal is: the rule sweep does not type a clause that holds one
/// (`typing::rules::type_rule_bodies`). The clause is the kernel's, and its `?x` is at the type the
/// dispatch names, which no typing of the clause could fix: read as a written goal, `checkCase(?x)`
/// at a sort whose type parameters no field reads (`Host[A, B]`, `entity host`) is a goal over
/// facts at an open type, which §8.13 refuses. MEASURED with the plain goal where the cases read
/// no dictionary ([G] in `docs/measurements/077-s3b/s3b1-backouts.py`): 49 rows of wi_tests in 22
/// files fail, 45 refused so, two panicking on a sort the loader had refused (WI-954), two
/// comparing load errors; and `wi_v69ps_s3b_check_member_test`'s row at a parameter no field reads.
fn emit_check_wait(
    kb: &mut KnowledgeBase,
    syms: &ClauseSyms,
    entry: &SortDomainEntry,
    domain: Symbol,
    span: Option<crate::span::SourceSpan>,
    case_reads: usize,
) -> usize {
    let wait = WaitSyms::resolve(kb);
    emit_check_wait_with(kb, &wait, syms.reads.as_ref(), entry, domain, span, case_reads)
}

/// [`emit_check_wait`], given its symbols: `reads` is needed only where `case_reads > 0`.
fn emit_check_wait_with(
    kb: &mut KnowledgeBase,
    wait: &WaitSyms,
    reads: Option<&ReadSyms>,
    entry: &SortDomainEntry,
    domain: Symbol,
    span: Option<crate::span::SourceSpan>,
    case_reads: usize,
) -> usize {
    let cases = entry
        .check_cases
        .expect("a waiting clause is emitted in front of cases");
    let x = fresh_global(kb, "x");
    let mut body = vec![pos_fn(kb, wait.nonvar, &[x])];
    let case_goal = pos_fn(kb, cases, &[x]);
    let relation = kb.alloc(Term::Ref(cases));
    let mut marker = vec![case_goal, relation];
    let reading = if case_reads > 0 {
        let reads = reads.expect("cases that read a dictionary are derived only where its read resolves");
        let self_var = fresh_global(kb, "self");
        body.push(dictionary_read_with(kb, reads, x, self_var));
        marker.extend(std::iter::repeat_n(self_var, case_reads));
        1
    } else {
        0
    };
    body.push(pos_fn(kb, wait.within, &marker));
    let head = pos_fn(kb, entry.check, &[x]);
    let body_nodes = kb.term_body_to_nodes(&body);
    // Labeled by the relation it is the one clause of (`<Sort>.__check`).
    let rid = kb.assert_rule_debruijn_with_nodes(
        head,
        body_nodes,
        ClauseKind::Rule,
        domain,
        None,
        ClauseLabel::Derived(entry.check),
    );
    if let Some(span) = span {
        kb.set_rule_head_span(rid, span);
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
    dictionary_read_with(kb, syms.reads(), witness, out)
}

/// [`dictionary_read`], given its symbols.
fn dictionary_read_with(kb: &mut KnowledgeBase, reads: &ReadSyms, witness: TermId, out: TermId) -> TermId {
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
    if !term_mentions_params(kb, t, &c.job.params) {
        return Evidence::Type(t);
    }
    // 077 S3b.6b++ — an arrow over the sort's parameters is filled through `Function`'s provider
    // at the application it is, built from the arguments' ([`field_fillable`]); a closed effect
    // row's holds one provider per effect, under the row's head.
    if let Some(applied) = crate::kb::typing::arrow_as_function_term(kb, t) {
        return evidence(kb, applied, c, entry);
    }
    match crate::kb::typing::effect_row_of(kb, &t) {
        Some(crate::kb::typing::EffectRow::Closed(labels)) => {
            let rows = crate::kb::typing::effects_rows_sym(kb).expect("an effect row names its head");
            let subs = labels
                .iter()
                .map(|label| {
                    let label = crate::kb::node_occurrence::value_to_term(kb, label)
                        .unwrap_or_else(|e| panic!("an effect row's label is a type term: {e:?}"));
                    evidence(kb, label, c, entry)
                })
                .collect();
            return Evidence::Dict(rows, subs);
        }
        // A row that is one row variable is that variable: a parameter's evidence.
        Some(crate::kb::typing::EffectRow::Tail(var)) => return evidence(kb, var, c, entry),
        Some(crate::kb::typing::EffectRow::Open) | None => {}
    }
    let head = type_head(kb, t).expect("a fillable field type has a nominal head");
    let target = kb
        .sort_domain(head)
        .cloned()
        .expect("a fillable field type's sort has a SortDomain");
    // A sort whose `fill` reads no dictionary is filled through its type, whatever its
    // arguments; so is a type that names none of the sort's parameters (above).
    if target.conditions.is_empty() {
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
    domain_goal(kb, syms, syms.apply, ev, v, self_var)
}

/// `apply(evidence, v)` for `apply_domain` or `apply_check` (077 S3b): the evidence names whose
/// member runs.
fn domain_goal(
    kb: &mut KnowledgeBase,
    syms: &ClauseSyms,
    apply: Symbol,
    ev: Evidence,
    v: TermId,
    self_var: TermId,
) -> TermId {
    let e = evidence_term(kb, syms, ev, self_var);
    pos_fn(kb, apply, &[e, v])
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

/// Proposal 077 §9, S3b, decision (A) (user, 2026-12-10: "Derived from its fill") — a WRITTEN
/// domain's `check`, where its block writes none: each clause of `fill` is copied into a case of
/// `check` with the same head, and its `fill` goals are made `check` goals — its own recursion a
/// call of `check`, a condition's `SortDomain[T = …].fill` that condition's `.check`, and a rule
/// `fill` reaches that reaches `fill` back is copied the same way under a name of its own. So
/// `check` and `fill` agree on every value: a written domain that lists fewer values than its type
/// has (`fill(red)`, `fill(green)` at a `Colour` of three) checks `blue` false, as a column typed
/// there answers no `blue`. A goal of another relation is kept as written, so where one binds a part
/// of the value, the copy binds it too.
///
/// The cases are typed by the typer as the clauses they copy are, and a conditional block's are
/// lowered with them (`typing::block_members`); the waiting clause is emitted by the caller
/// (unconditional) or once the cases are lowered ([`emit_written_check_waits`]).
fn derive_written_check(kb: &mut KnowledgeBase, sort: Symbol, entry: &SortDomainEntry) {
    let cases = entry.check_cases.expect("a derived `check` has cases");
    let mut renames: HashMap<Symbol, Symbol> = HashMap::new();
    renames.insert(kb.canonical_sym(entry.fill), entry.check);
    let mut copies: Vec<(Symbol, Symbol)> = vec![(entry.fill, cases)];
    for r in rules_reaching(kb, entry.fill) {
        // Printed as the rule it copies is.
        let shown = kb.local_name_of(r).to_string();
        let twin = internal_symbol(kb, sort, &format!("__check_{shown}"), &shown);
        kb.record_domain_check_twin(twin, sort);
        renames.insert(kb.canonical_sym(r), twin);
        copies.push((r, twin));
    }
    let member = MemberRename::resolve(kb);
    let mut n = 0;
    for (from, to) in copies {
        for rid in kb.rules_by_functor(from) {
            n += 1;
            copy_clause(kb, rid, to, &renames, member, sort, n);
        }
    }
}

/// The rules `fill`'s clauses reach, at any depth, that reach `fill` back — the ones whose copies
/// call `check` where they call `fill`. In interning order, so the copies are named alike on every
/// run.
fn rules_reaching(kb: &KnowledgeBase, fill: Symbol) -> Vec<Symbol> {
    let fill = kb.canonical_sym(fill);
    let calls = call_graph(kb, &[fill]);
    let mut reaching: HashSet<Symbol> = HashSet::new();
    loop {
        let before = reaching.len();
        for (&r, callees) in &calls {
            if r != fill && callees.iter().any(|c| *c == fill || reaching.contains(c)) {
                reaching.insert(r);
            }
        }
        if reaching.len() == before {
            break;
        }
    }
    let mut reaching: Vec<Symbol> = reaching.into_iter().collect();
    reaching.sort_by_key(|s| s.to_bits());
    reaching
}

/// Each relation the clauses of `roots` reach at any depth, `roots` included, by goals written
/// without a bracket, with the relations its own clauses call so: canonical, each once.
fn call_graph(kb: &KnowledgeBase, roots: &[Symbol]) -> HashMap<Symbol, Vec<Symbol>> {
    let mut calls: HashMap<Symbol, Vec<Symbol>> = HashMap::new();
    let mut stack: Vec<Symbol> = roots.iter().map(|&r| kb.canonical_sym(r)).collect();
    let mut seen: HashSet<Symbol> = stack.iter().copied().collect();
    while let Some(r) = stack.pop() {
        let mut callees: Vec<Symbol> = Vec::new();
        for rid in kb.rules_by_functor(r) {
            let mut nodes: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> =
                kb.rule_body_nodes(rid).to_vec();
            while let Some(node) = nodes.pop() {
                let Some(expr) = node.as_expr() else { continue };
                crate::kb::node_occurrence::for_each_child(expr, |c| nodes.push(std::rc::Rc::clone(c)));
                if let crate::kb::node_occurrence::Expr::Apply { functor, recv_type: None, .. } = expr {
                    let callee = kb.canonical_sym(*functor);
                    if !kb.rules_by_functor(callee).is_empty() && !callees.contains(&callee) {
                        callees.push(callee);
                    }
                }
            }
        }
        for &c in &callees {
            if seen.insert(c) {
                stack.push(c);
            }
        }
        calls.insert(r, callees);
    }
    calls
}

/// 077 S3b — a `SortDomain` block's OWN `check` waits as a derived one does: the waiting clause
/// stands in front of it ([`SortDomainEntry::check_cases`]), and each call of it the block's rules
/// write — its own recursion, a helper's, `fill`'s — is made a call of the waiting clause
/// `check_rel`, so an unbound part waits there too. Rewritten in place: the block's rules are its
/// own, and no name outside the block reaches them (kernel-language §8.7). A conditional block's
/// calls are read through its dictionary after this, as calls of its own member
/// (`typing::block_members`, `Lowered::Own`).
fn wait_in_written_check(kb: &mut KnowledgeBase, fill: Symbol, written: Symbol, check_rel: Symbol) {
    let written = kb.canonical_sym(written);
    let graph = call_graph(kb, &[fill, written]);
    let mut callers: Vec<Symbol> = graph
        .iter()
        .filter(|(_, callees)| callees.contains(&written))
        .map(|(&r, _)| r)
        .collect();
    callers.sort_by_key(|s| s.to_bits());
    let renames: HashMap<Symbol, Symbol> = HashMap::from([(written, check_rel)]);
    for r in callers {
        for rid in kb.rules_by_functor(r) {
            let body: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
            let renamed: Vec<_> = body.iter().map(|n| rename_goals(kb, n, &renames, MemberRename::NONE)).collect();
            if renamed.iter().zip(&body).any(|(a, b)| !std::rc::Rc::ptr_eq(a, b)) {
                kb.set_rule_body_nodes(rid, renamed);
            }
        }
    }
}

/// What a copied clause's goal of `Fillable.fill` becomes: `SortDomain.check`, where the goal is
/// `SortDomain`'s — at a `SortDomain` bracket, or at a requirement, with none.
#[derive(Clone, Copy)]
struct MemberRename {
    fill: Option<Symbol>,
    check: Option<Symbol>,
    sort_domain: Option<Symbol>,
}

impl MemberRename {
    /// Renames no member: a block's own `check` keeps the goals it writes.
    const NONE: MemberRename = MemberRename { fill: None, check: None, sort_domain: None };

    fn resolve(kb: &mut KnowledgeBase) -> Self {
        MemberRename {
            fill: kb
                .try_resolve_symbol(&format!("{}.fill", crate::kb::typing::FILLABLE_SPEC))
                .map(|f| kb.canonical_sym(f)),
            check: kb.try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_CHECK),
            sort_domain: kb
                .try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_SPEC)
                .map(|s| kb.canonical_sort_sym(s)),
        }
    }

    fn target(&self, kb: &KnowledgeBase, functor: Symbol, recv: Option<&crate::eval::value::Value>) -> Option<Symbol> {
        if self.fill != Some(kb.canonical_sym(functor)) {
            return None;
        }
        let at_sort_domain = match recv {
            None => true,
            Some(recv) => recv
                .head(kb)
                .functor_sym()
                .is_some_and(|h| Some(kb.canonical_sort_sym(h)) == self.sort_domain),
        };
        at_sort_domain.then_some(self.check).flatten()
    }
}

/// Copy clause `rid` as a clause of `to`: its head's arguments, its written bounds (`?x: Hue`, so
/// the typed-head pass puts a written domain's guard on the copy as on the clause), its body with
/// each goal of a relation in `renames` made a goal of its copy, and each `fill` goal of
/// `SortDomain` made its `check` goal ([`MemberRename`]). Labeled `<Sort>.check-<n>`; at the
/// copied clause's head span; recorded as `rid`'s copy (`KnowledgeBase::written_check_copy_of`).
fn copy_clause(
    kb: &mut KnowledgeBase,
    rid: crate::kb::RuleId,
    to: Symbol,
    renames: &HashMap<Symbol, Symbol>,
    member: MemberRename,
    sort: Symbol,
    n: usize,
) {
    let arity = kb.rule_arity(rid) as usize;
    let fresh: Vec<VarId> = (0..arity)
        .map(|i| {
            let name = kb.intern(&format!("c{i}"));
            kb.fresh_var(name)
        })
        .collect();
    let head = kb.rule_head_value(rid).clone();
    let opened = |kb: &mut KnowledgeBase, item: Option<crate::eval::value::Value>| -> TermId {
        let v = item.expect("a written domain's clause head has the arguments it shows");
        let t = crate::kb::node_occurrence::value_to_term(kb, &v)
            .expect("a written domain's clause head is a term");
        kb.term_from_debruijn(t, &fresh)
    };
    let (pos_arity, keys) = match head.head(kb) {
        ViewHead::Functor { pos_arity, .. } => (pos_arity, head.named_keys(kb)),
        _ => (0, Vec::new()),
    };
    let pos_args: SmallVec<[TermId; 4]> = (0..pos_arity)
        .map(|i| {
            let item = head.pos_arg(kb, i).map(|a| a.to_value());
            opened(kb, item)
        })
        .collect();
    let named_args: SmallVec<[(Symbol, TermId); 2]> = keys
        .into_iter()
        .map(|k| {
            let item = head.named_arg(kb, k).map(|a| a.to_value());
            (k, opened(kb, item))
        })
        .collect();
    let new_head = kb.alloc(Term::Fn {
        functor: to,
        pos_args: pos_args.into_iter().collect(),
        named_args: named_args.into_iter().collect(),
    });
    let body: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let body: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> = body
        .iter()
        .map(|n| {
            let o = crate::kb::node_occurrence::open_debruijn_node(kb, n, &fresh);
            rename_goals(kb, &o, renames, member)
        })
        .collect();
    // The written bounds, opened on the same frame: a bound's own type variables are frame
    // slots (`assert_rule_debruijn_with_bound_vars`), so every slot of the clause's frame is
    // handed to the copy's.
    let bounds: Vec<(VarId, crate::eval::value::Value)> = kb
        .rule_type_bounds(rid)
        .to_vec()
        .into_iter()
        .map(|(d, bound)| {
            let (bound, _) = crate::kb::node_occurrence::open_value_type(kb, &bound, &fresh);
            (fresh[d as usize], bound)
        })
        .collect();
    let domain = kb.rule_domain(rid);
    let label = kb.derived_label(sort, &format!("check-{n}"));
    let copy = kb.assert_rule_debruijn_with_bound_vars(
        new_head,
        body,
        &fresh,
        ClauseKind::Rule,
        domain,
        None,
        ClauseLabel::Derived(label),
    );
    if !bounds.is_empty() {
        kb.install_rule_type_bounds(copy, &bounds);
    }
    if let Some(span) = kb.rule_head_span(rid) {
        kb.set_rule_head_span(copy, span);
    }
    kb.record_written_check_copy(copy, rid);
}

/// `node` with each goal of a relation in `renames` made a goal of its copy, and each `fill` goal of
/// `SortDomain` its `check` goal, at any depth.
fn rename_goals(
    kb: &KnowledgeBase,
    node: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    renames: &HashMap<Symbol, Symbol>,
    member: MemberRename,
) -> std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence> {
    use crate::kb::node_occurrence::Expr;
    let Some(expr) = node.as_expr() else {
        return std::rc::Rc::clone(node);
    };
    let mut children = Vec::new();
    crate::kb::node_occurrence::for_each_child(expr, |c| children.push(std::rc::Rc::clone(c)));
    let renamed: Vec<_> = children.iter().map(|c| rename_goals(kb, c, renames, member)).collect();
    let node = if renamed.iter().zip(&children).all(|(a, b)| std::rc::Rc::ptr_eq(a, b)) {
        std::rc::Rc::clone(node)
    } else {
        crate::kb::simp_rewrite::reassemble(node, &renamed)
    };
    let Some(Expr::Apply {
        recv_type,
        functor,
        pos_args,
        named_args,
        type_args,
    }) = node.as_expr()
    else {
        return node;
    };
    let to = renames
        .get(&kb.canonical_sym(*functor))
        .copied()
        .or_else(|| member.target(kb, *functor, recv_type.as_ref()));
    match to {
        Some(to) => node.rebuilt_expr(Expr::Apply {
            recv_type: recv_type.clone(),
            functor: to,
            pos_args: pos_args.clone(),
            named_args: named_args.clone(),
            type_args: type_args.clone(),
        }),
        None => node,
    }
}

/// Proposal 077 S3b — the waiting clause of each conditional WRITTEN domain, in front of its
/// cases: copied from its `fill` ([`derive_written_check`]), or the block's own `check`
/// ([`wait_in_written_check`]). Emitted once the typer has lowered the cases' goals through the
/// block's dictionary (`typing::block_members`), since it hands the cases that dictionary, one
/// slot per read the lowering gave them. Idempotent: a `check` with a clause is left as it is, so
/// a sealed load's is not emitted again.
pub(crate) fn emit_written_check_waits(kb: &mut KnowledgeBase) {
    let entries: Vec<SortDomainEntry> = kb
        .sort_domains
        .values()
        .filter(|e| e.kind == SortDomainKind::Written && e.check_cases.is_some())
        .cloned()
        .collect();
    let mut todo: Vec<SortDomainEntry> = entries
        .into_iter()
        .filter(|e| kb.rules_by_functor(e.check).is_empty())
        .collect();
    if todo.is_empty() {
        return;
    }
    todo.sort_by_key(|e| e.check.to_bits());
    // A written domain's `check` was derived, so the drain resolved these (`run`).
    let syms = ClauseSyms::resolve(kb).expect("a derived `check` was built where `apply_domain` is registered");
    let wait = WaitSyms::resolve(kb);
    for entry in todo {
        let cases = entry.check_cases.expect("filtered above");
        let reads: usize = crate::kb::typing::requirement_read_counts(kb, cases)
            .iter()
            .map(|(_, c)| c)
            .sum();
        // At the place of the cases it stands in front of. A case is a copy of a `fill` clause,
        // made before the typer ran, so it stays where the load refused the clause it copies
        // (MEASURED: `wi_v69ps_provision_rule_members_test`'s refused `Pair` block). A written
        // domain has a `fill` clause, or its block is refused (`Loader::block_refusal`), so a
        // `check` with no case to wait in front of is a fault of the derivation: loud. But for a
        // block refused after its domain was derived, for a helper that calls a member
        // (`load::file_block_members`): it is taken out whole, its `check` with it, and its
        // refusal is the report. Nothing waits in front of no case there.
        let Some(first) = kb.rules_by_functor(cases).first().copied() else {
            assert!(
                kb.rules_by_functor(entry.fill).is_empty(),
                "077 S3b: the written domain whose `check` is `{}` has no case, and its `fill` has clauses",
                kb.qualified_name_of(entry.check),
            );
            continue;
        };
        let domain = kb.rule_domain(first);
        let span = kb.rule_head_span(first);
        emit_check_wait_with(kb, &wait, syms.reads.as_ref(), &entry, domain, span, reads);
    }
}

#[cfg(test)]
mod tests {
    use crate::eval::Value;
    use crate::kb::resolve::ResolveConfig;
    use crate::kb::{KnowledgeBase, TypedQuery};

    const PROGRAM: &str = "namespace s3b1u\n  import anthill.prelude.{Int64, List}\n  \
                           import anthill.reflect.{SortDomain}\n  \
                           rule chkL(?x) :- SortDomain[T = List[T = Int64]].check(?x)\nend\n";

    /// `(definite, total)` answers of `pattern`, handed to the search as a host hands a value in:
    /// converted with no typing, so no typing refuses it first.
    fn untyped_counts(kb: &mut KnowledgeBase, pattern: &str) -> (usize, usize) {
        let parsed = crate::parse::parse(&format!("fact {pattern}\n")).expect("parse the goal");
        let errs = crate::kb::load::scan_query_definitions(kb, &[&parsed]);
        assert!(errs.is_empty(), "{errs:?}");
        let ids: Vec<_> = parsed
            .items
            .iter()
            .filter_map(|item| match item {
                crate::parse::ir::Item::Fact(f) => Some(f.term),
                _ => None,
            })
            .collect();
        let scope = kb.global_scope();
        let mut var_map = std::collections::HashMap::new();
        let goals = crate::kb::load::convert_patterns_untyped(kb, &parsed, &ids, scope, &mut var_map)
            .unwrap_or_else(|errs| panic!("convert `{pattern}`: {errs:?}"));
        let query = TypedQuery::from_typing(goals.into_iter().map(Value::Node).collect());
        let sols = kb.resolve_typed(&query, &ResolveConfig::default());
        (sols.iter().filter(|s| s.is_definite()).count(), sols.len())
    }

    const BOUND: &str = "namespace s3b1v\n  import anthill.reflect.{SortDomain}\n  sort Pal\n    \
                         entity pr\n    rule domain(?x: Pal) :- true\n  end\n  \
                         rule chkP(?x) :- SortDomain[T = Pal].check(?x)\nend\n";

    /// 077 S3b — A COPIED CASE KEEPS ITS CLAUSE'S WRITTEN BOUND (`copy_clause`): `Pal`'s `domain`
    /// holds for a `Pal` by its bound alone, its body for anything. So `5`, a value no typing
    /// reached, is refuted by the copy's guard, as by the clause's. FAILS under [B] in
    /// `docs/measurements/077-s3b/s3b1-backouts.py` (the bounds not copied: `5` holds), [A] (no
    /// case: `pr` is refuted) and [V].
    #[test]
    fn a_copied_case_keeps_its_clauses_bound() {
        let mut kb = crate::kb::test_support::load_stdlib(Some(BOUND));
        assert_eq!(untyped_counts(&mut kb, "s3b1v.chkP(s3b1v.Pal.pr)"), (1, 1));
        assert_eq!(untyped_counts(&mut kb, "s3b1v.chkP(5)"), (0, 0), "`5` is no `Pal`");
    }

    /// 077 S3b step 1 — `check` WALKS A VALUE NO TYPING REACHED: a host's `cons(head: 5, tail:
    /// "junk")` is no `List[T = Int64]`, and neither is `cons(head: "s", tail: nil)`; `[5]` is. A
    /// written goal cannot carry such a value, since a query is typed where it is read
    /// (`wi_yfd7f_trusted_columns_test`'s `a_query_argument_is_checked_where_it_enters`). FAILS under
    /// three switches of `docs/measurements/077-s3b/s3b1-backouts.py`: [D] (no cases: `[5]` is
    /// refuted), [V], and [H]: handed no dictionary, the case reads the element's off the value,
    /// and `cons(head: "s", tail: nil)` holds — a type read off a value.
    #[test]
    fn check_refutes_a_value_no_typing_reached() {
        let mut kb = crate::kb::test_support::load_stdlib(Some(PROGRAM));
        let list = "anthill.prelude.List";
        assert_eq!(
            untyped_counts(&mut kb, &format!("s3b1u.chkL({list}.cons(head: 5, tail: {list}.nil))")),
            (1, 1),
            "`[5]` is a `List[T = Int64]`"
        );
        assert_eq!(
            untyped_counts(&mut kb, &format!("s3b1u.chkL({list}.cons(head: 5, tail: \"junk\"))")),
            (0, 0),
            "the tail is no list"
        );
        assert_eq!(
            untyped_counts(&mut kb, &format!("s3b1u.chkL({list}.cons(head: \"s\", tail: {list}.nil))")),
            (0, 0),
            "the head is no `Int64`"
        );
    }
}
