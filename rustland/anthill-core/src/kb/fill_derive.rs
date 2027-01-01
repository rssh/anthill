//! WI-20260925-SHED7 (proposal 060 §2.3, proposal 067) — derive every sort's `SortDomainFill`:
//! the relation its `fill` runs, `<Sort>.__fill`, PER ENTITY and PER FIELD.
//!
//! ```text
//! List provides SortDomainFill[T = List[T = T]] :- SortDomainFill[T = T]  -- the row
//! List.__fill(nil)                                                      -- a case per constructor
//! List.__fill(cons(head: ?h, tail: ?t)) :-
//!     List.__fill(?t),                                                  -- the tail first
//!     SortDomainFill[T = T].fill(?h)                                    -- then the head
//! ```
//!
//! **THE CLAUSES ARE MADE AS A `where` BLOCK WOULD WRITE THEM** (077 S4 step 5; proposal 077 §1:
//! "What the loader derives is exactly what an author could write"), and are then read by the
//! passes that read a written block's (`typing::block_members`), which leave the case above as
//!
//! ```text
//! List.__fill(cons(head: ?h, tail: ?t)) :-
//!     find_dictionary(SortDomain, SortDomain, cons(head: ?h, tail: ?t), out: ?self),
//!     apply_domain(?self, ?t),
//!     apply_domain(__domain_sub(?self, 0), ?h)
//! ```
//!
//! Until that step this module had a builder of its own for the second form, which handed a TYPE
//! in place of a provider at every field with no parameter of the sort in its type, to be built
//! into one at each call: 179 of the standard library's 194 field goals
//! (`docs/design/077-s4-plan.md` §9.3).
//!
//! **THE HEAD DECIDES THE MODE** (WI-20261115-YR3N7, 060 §2.3): ONE CLAUSE PER CONSTRUCTOR,
//! the constructor in the head. A bound value selects the one clause its constructor heads —
//! a CHECK: no case is proposed to it and refuted, and none is left to try. An unbound one
//! matches every head, in clause order — GENERATION, in the order below. The shape first
//! derived was one clause whose body was a choice over the constructors, which proposed each
//! of them to a bound value too: 16 resolution steps per `Product` of a checked list where the
//! same domain written a clause per constructor took 6 (YR3N7's measurements).
//!
//! **EVERY FIELD OF ANOTHER TYPE IS FILLED THROUGH ITS TYPE'S `SortDomain`, NEVER A `fill` BY
//! NAME**: the dictionary names whose `fill` runs. A derived domain is its own sort's constructors
//! and nothing else.
//! YR3N7 added at the call (`KnowledgeBase::lower_apply_domain`) a value of a sort that REFINES
//! the asked one, which no clause could hold; proposal 074 stage 5 (WI-20261113-DY84V) refuses
//! the `requires` that made a sort with constructors refined, and the case went with it.
//!
//! **EACH FIELD'S TYPE DECIDES HOW IT IS FILLED** (060 §2.3's table): the sort itself, where it
//! has a condition, is the recursion, the block's own call, through the same dictionary; a type
//! PARAMETER is filled through the sub-dictionary its CONDITION places (the provision is
//! conditional on it); a type with no parameter in it through its own `SortDomain`, whose
//! dictionary is built at load; a type that holds a parameter through a dictionary put together
//! in the clause — and the sort has a domain only if every field of every entity can be filled.
//! So the conditions are PER FIELD, not per parameter: `SortedSet`'s `O`, which no field fills,
//! is no condition.
//!
//! **THE ORDER IS THE ORDER INSIDE ONE SIZE, two rules, both WI-743's measurements**: the
//! cases with no recursive field first (`nil` before `cons`), and inside a case the recursive
//! fields first (`tail` before `head`). They were what made a free list fair — head first, it
//! descended one spine for ever; `nil` last, an infinite first operand starved the second — and
//! could not make two recursive fields fair. Since WI-20260911-09E6M the RESOLVER generates a value
//! by size, in rounds (`resolve::FrameState::SizeRounds`; kernel-language §5.3), over these clauses
//! as they are, and the two rules order the members of one size: `List[T = Letter]` still comes
//! out `[]`, `[a]`, `[b]`, `[c]`, `[a, a]`, `[b, a]`, …. A round pays for a case WITH FIELDS,
//! read off the clause's head (`resolve`'s `is_fielded_fill_case_uncached`), a program's as the
//! load's (077 S4 step 6); a `fill` whose rules are all facts is generated whole without rounds.
//!
//! **A PRIMITIVE TYPE WRITES ITS DOMAIN IN THE LIBRARY** (proposal 077 §1 and stage S4: "A
//! primitive's provision is written in the stdlib's source, not in Rust"). It is a WRITTEN domain
//! ([`crate::kb::DomainAnswer::WrittenRules`]) as any sort's block is, and nothing here knows a primitive type's
//! values: one whose declaration writes no domain has none
//! ([`decline_primitives_that_write_no_domain`]). Until S4 this pass made the five itself.
//!
//! - AN INFINITE ONE HAS NO CASES (`Int64`, `BigInt`, `Float`, `String`; user, 2026-09-25: every
//!   type has a `SortDomain`). Its block writes each member over the reflect library's test,
//!   which holds of a literal of its kind: `rule fill(?x) :- is_int64(?x)`, `rule check(?x, ?rest, ?rest) :-
//!   is_int64(?x)` (`stdlib/anthill/prelude/int64.anthill`; `resolve::BuiltinTag::IsLiteralOf`).
//!   So its `fill` gives no value: it leaves `?x` free and decides once something binds it, and
//!   `List[T = Int64]` fills to skeletons. `fill` IS NOT WRITTEN OVER `check` (user, 2026-12-24;
//!   `docs/design/077-s4-plan.md` question 6): the load puts `nonvar` in front of a written
//!   `check` ([`wait_in_written_check`]), and a `fill` over it ran that too, in front of a test
//!   that waits by itself. It cost time, and a proof made at load, which cannot decide `nonvar`
//!   of a parameter, refused a precondition written over `fill` by name. Until step 3 of S4 the `fill` was the kernel's type test,
//!   `Int64.__fill(?x) :- anthill.kernel.domain(?x, Int64)`, which was handed the type.
//! - THE FINITE ONE, `Bool`, has ONE CLAUSE PER LITERAL, the literal in the head, the shape a
//!   sort's constructors get (`stdlib/anthill/prelude/bool.anthill`; WI-20260911-5TK6B): `rule
//!   fill(true) :- true`, `rule fill(false) :- true`, so a bound `Bool` selects its one clause and
//!   an unbound one enumerates `true`, then `false`. Not one clause whose body is a disjunction:
//!   that would propose each literal to a bound value in turn (WI-20261115-YR3N7). Until step 2
//!   of S4 this pass made the two clauses, from a table of the type's literals.
//!
//! **A SORT WITH NO CONSTRUCTORS HAS NO CASES EITHER** (proposal 077 question 9): `sort Base
//! end`, whose values are those of the sorts that require it, is checked only at load, and no
//! clause runs for it ([`derive_no_constructors`]).
//!
//! **THE DICTIONARY IS HANDED IN, NEVER A HEAD ARGUMENT** (060 §5): `?self` is the clause's
//! implicit parameter — a requirement READ, which `apply_domain` fills through the citation
//! channel (`resolve::within_requirements_goal`), handing each read of a clause what the load
//! laid out for it (`typing::route_member_reads`). Only a clause that reads a condition reads it
//! (`fill(nil)` is a fact), and its witness is the head's constructor pattern, the value
//! itself once the head has matched. A read of `SortDomain` that arrives filled is not
//! checked again: a domain involves no choice among providers.
//!
//! **A DICTIONARY'S SUB MAY BE A TYPE.** The layout recorded here is what lets the resolver
//! build a dictionary from a TYPE, one level at a time and only when `fill` reads it
//! (060 §2.3, decided: a condition is resolved when `fill` reads it, and a read waits while
//! its type is unpinned — `[]` is a `List[?]`, and its `nil` case never reads the element).
//! No clause made here hands a type since 077 S4 step 5; a call by name at a type with no domain does.

use std::collections::{BTreeSet, HashMap, HashSet};

use smallvec::SmallVec;

use crate::intern::Symbol;
use crate::kb::load::{DomainJob, LoadError};
use crate::kb::term::{Term, TermId, Var, VarId};
use crate::kb::term_view::{TermView, ViewHead, ViewItem};
use crate::kb::{ClauseKind, ClauseLabel, KnowledgeBase, SymbolKind};

/// The marker a derived `fill` clause spells "the `k`-th sub-dictionary of `?self`" with —
/// `__domain_sub(?self, k)` — evaluated by `apply_domain` when it reads its dictionary
/// operand, never run as a goal (`resolve::BuiltinTag::DomainSub`).
pub(crate) const DOMAIN_SUB: &str = "anthill.kernel.__domain_sub";

/// Proposal 077.1 — the marker "the `SortDomainFill` evidence that the `SortDomain` evidence `D`
/// holds", `__domain_fill(D)`: what a dictionary built at load from a `SortDomain` read writes
/// where a `SortDomainFill` dictionary goes, and what a rule of a block writes for a `fill` goal
/// at a parameter whose `SortDomain` its provision asks. Evaluated where a dictionary operand is
/// read, never run as a goal (`resolve::BuiltinTag::DomainFillOf`).
pub(crate) const DOMAIN_FILL_OF: &str = "anthill.kernel.__domain_fill";

/// One of a sort's `sort T = ?` type parameters, as its domain reads it — collected by the
/// loader in declaration order (`collect_domain_job`), in ONE walk with the field types, so
/// `var` is the very variable `entity cons(head: T, …)`'s field type carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

/// Proposal 077 §9, S3b — which of a domain's two rules a dispatch runs: `fill`
/// (`apply_domain`), which generates, or `check` (`apply_check`), which walks a bound value and
/// waits on an unbound part.
///
/// AND WHICH OF THE TWO SPECS A DICTIONARY IS OF (proposal 077.1): `fill` is the one rule of
/// `SortDomainFill` and `check` the one rule of `SortDomain`, so the member names the spec too
/// ([`Self::spec_qn`]). A dictionary of `SortDomain` holds the type's dictionary of
/// `SortDomainFill` in the first slot of its chain (`SortDomain requires SortDomainFill[T]`),
/// and the two are laid out apart ([`DomainLayout::of`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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

    /// The spec that declares it, qualified: `SortDomainFill` declares `fill`, `SortDomain`
    /// declares `check` (proposal 077.1).
    pub(crate) fn spec_qn(self) -> &'static str {
        match self {
            DomainMember::Fill => crate::kb::typing::SORT_DOMAIN_FILL_SPEC,
            DomainMember::Check => crate::kb::typing::SORT_DOMAIN_SPEC,
        }
    }

    /// The spec that declares it, as a program writes it.
    pub(crate) fn spec_name(self) -> &'static str {
        match self {
            DomainMember::Fill => "SortDomainFill",
            DomainMember::Check => "SortDomain",
        }
    }

    /// The spec that declares it, resolved; `None` in a KB that does not declare it.
    pub(crate) fn spec(self, kb: &KnowledgeBase) -> Option<Symbol> {
        kb.try_resolve_symbol(self.spec_qn())
    }

    /// The member whose spec `spec` is (canonically), or `None` for any other spec. The SHORT
    /// name screens first, an index off the `Symbol`: this is asked on every requirement read.
    pub(crate) fn of_spec(kb: &KnowledgeBase, spec: Symbol) -> Option<DomainMember> {
        let canon = kb.canonical_sort_sym(spec);
        let member = match kb.local_name_of(canon) {
            "SortDomain" => DomainMember::Check,
            "SortDomainFill" => DomainMember::Fill,
            _ => return None,
        };
        member
            .spec(kb)
            .is_some_and(|s| kb.canonical_sort_sym(s) == canon)
            .then_some(member)
    }

    pub(crate) const BOTH: [DomainMember; 2] = [DomainMember::Fill, DomainMember::Check];
}

/// 077 S4 step 6 — THE LAYOUT OF ONE SORT'S `SortDomain` PROVIDER, READ WHERE IT IS ASKED
/// ([`domain_layout`]) off the sort's declaration and its provision — the one the program writes,
/// or the one the load makes for a sort that writes none. Until that step a copy of it was kept
/// by sort in a table of domains, written when the domain was derived. What is kept since is a
/// cache of this computation and nothing else (`KnowledgeBase::domain_layout_cache`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DomainLayout {
    /// The sort's declared type parameters in declaration order ([`declared_params`]).
    pub(crate) params: Vec<DomainParam>,
    /// The CONDITIONS, as indices into `params`, in the order the dictionary holds them: the
    /// dictionary's sub `sub_offset + k` is the evidence for `params[conditions[k]]`. A made
    /// provision's are every parameter but one a named requirement introduces (077 S3b.6b++,
    /// [`condition_params`]), in declaration order; a `SortDomain` block's are its provision's,
    /// in the order written — the typer's layout ([`WrittenDomain`]), which declaration order
    /// would not be (`Pair[A, B] … :- SortDomain[T = B], SortDomain[T = A]`).
    pub(crate) conditions: Vec<usize>,
    /// Proposal 077.1 — THE SPEC EACH CONDITION ASKS, by its member, beside `conditions`: the
    /// dictionary's sub `sub_offset + k` is a `SortDomainFill` dictionary where
    /// `condition_members[k]` is `Fill` and a `SortDomain` one where it is `Check`. A made
    /// provision asks its own spec of every parameter; a written block asks what its provision
    /// writes, and a `SortDomainFill` block that tests a value at a parameter writes `SortDomain`
    /// there (proposal 077.1 §7).
    pub(crate) condition_members: Vec<DomainMember>,
    /// Where the conditions start among the dictionary's subs — after `SortDomain`'s own
    /// chain and the sort's sort-level `requires`, the TYPER's layout
    /// (`typing::sort_domain_sub_offset`), which every `SortDomain` dictionary follows.
    pub(crate) sub_offset: usize,
}

/// `sort`'s declared type parameters in declaration order, as its domain reads them: each with
/// the key a written type binds it by, and its canonical variable. THE ONE LIST: a domain's
/// clauses are written over it where its job is drained ([`run`]), its provider's layout is read
/// off it ([`domain_layout`]), and the typer lays a dispatch out by the same declaration
/// (`DomainJob`'s doc has what a second list cost).
///
/// ITS KEY IS INTERNED HERE WHERE NO DECLARATION INTERNED IT. The scan registers a parameter
/// before its declaration is read, and the load refuses some declarations without reading them:
/// MEASURED 2026-12-25, `namespace <ns>.Pair sort [G] { sort [T] } end` beside `sort Pair sort A
/// = ? entity pair(a: A) end` is refused, a parameter written in a secondary entry, with `G`
/// registered for `Pair`, its variable published, and its short name interned by no one. The
/// first form of this function looked the name up, and took the load down there. No written
/// type binds such a parameter, so it reads as one left unwritten; a lookup that skipped it would
/// make the list depend on whether some other text spells the name.
///
/// A PARAMETER WITH NO VARIABLE IS LEFT OUT: no type holds it and no field is read with it. No
/// program is known to leave one — a scope's parameters have their variables published before
/// its items are read (`Loader::preload_type_param_aliases`), a refused entry's among them. One
/// that the sort's OWN declaration writes is not left out unsaid: the drain compares ([`run`],
/// `DomainJob::written_params`).
pub(crate) fn declared_params(kb: &mut KnowledgeBase, sort: Symbol) -> Vec<DomainParam> {
    let registered: SmallVec<[Symbol; 4]> = kb.type_param_syms_of(sort).iter().copied().collect();
    registered
        .into_iter()
        .filter_map(|decl| {
            let var = kb.canonical_type_param_var(decl)?;
            // Looked up first: this runs where a provider is built from a type, while a program
            // runs, and the name is there for every parameter but the refused entry's.
            let name = crate::kb::typing::short_name_of(kb.local_name_of(decl));
            let key = match kb.lookup_symbol(name) {
                Some(key) => key,
                None => {
                    let name = name.to_owned();
                    kb.intern(&name)
                }
            };
            Some(DomainParam { key, decl, var })
        })
        .collect()
}

/// 077 S4 step 6 — the layout of `sort`'s provider of `member`'s spec ([`DomainLayout`]), or
/// `None` where it provides that spec not.
///
/// ITS CONDITIONS ARE ITS PROVISION'S. A provision the program writes has the conditions its
/// row writes (`load::written_domain_conditions`). One the load makes is conditional on the
/// `SortDomain` of every parameter but one a named requirement introduces ([`condition_params`]):
/// for the rules made from constructors, for the whole-type test and for an effect's provider,
/// each its argument's `SortDomain` provider — the test reads the argument, as a type, off the
/// provider held there, and compares it with what the value's sort declares (a `tag` holds no
/// `T` value). A sort checked only at load has NO CONDITION, whatever parameters it has: nothing
/// at run time reads the type its provider is for, so it holds no provider of a parameter —
/// `Marker provides SortDomain[T = Marker[T = T]]`, with no `:- SortDomain[T = T]` (the user:
/// "Why SortDomain[Marker[T]].check should ask T ?"). Nor has a sort whose `fill` gives no value
/// ([`crate::kb::SearchAnswer::NoValue`]): that `fill` reads nothing.
///
/// THEY START WHERE THE TYPER PLACES THEM (`typing::sort_domain_sub_offset`), for every sort.
/// Until step 6 the copy kept for a sort that rules answer said 0 where the provision had no
/// condition, and a builder then held no sub at all; a sort whose one parameter a named
/// requirement introduces has no condition and a slot of that requirement's to fill, and its
/// typed column took the load down, index 0 of an empty list (MEASURED 2026-12-25, at 0b3f8a076
/// too: `sort Keyed requires O: WeakOrd[Colour] entity keyed(v: Colour) end`, `rule
/// anyKeyed(?k: Keyed) :- true`).
///
/// COMPUTED ONCE AND KEPT, until something it is computed from changes ([`DomainLayoutCache`],
/// whose doc says what those are and why a kept layout is the computed one). What is kept is
/// this function's own answer for `sort` and nothing writes it but this function, so a kept
/// layout that differed from the computation would be a forgetting that is owed and missing: IN
/// A BUILD WITH DEBUG ASSERTIONS EVERY USE OF A KEPT LAYOUT COMPUTES IT AGAIN AND COMPARES, and
/// the suites run such a build.
///
/// Proposal 077.1 — A SORT HAS TWO PROVIDERS, one of `SortDomainFill` and one of `SortDomain`,
/// and `member` says which is asked: the two start their conditions at different slots
/// (`typing::sort_domain_sub_offset`) and a written sort's two blocks write their own conditions.
pub(crate) fn domain_layout(kb: &mut KnowledgeBase, sort: Symbol, member: DomainMember) -> Option<DomainLayout> {
    // Read in a statement of its own: the computation below takes the KB whole.
    let kept = kb.domain_layout_cache.borrow_mut().kept(NamesRead::of(kb), (sort, member));
    if let Some(kept) = kept {
        debug_assert_eq!(
            Some(&kept),
            compute_domain_layout(kb, sort, member).as_ref(),
            "the layout kept for `{}`'s `SortDomain` provider is not the one its declaration and \
             its provision give now: something that the layout is computed from changed, and \
             the kept layouts were not forgotten there (`DomainLayoutCache`'s doc lists what a \
             layout is computed from, and where each is answered for)",
            kb.qualified_name_of(sort),
        );
        return Some(kept);
    }
    let layout = compute_domain_layout(kb, sort, member)?;
    DOMAIN_LAYOUTS_COMPUTED.with(|n| n.set(n.get() + 1));
    // The names as they read now: the computation may intern a parameter's short name
    // ([`declared_params`]), which moves none of the three counts.
    kb.domain_layout_cache.borrow_mut().keep(NamesRead::of(kb), (sort, member), layout.clone());
    Some(layout)
}

/// What a layout reads of the NAME TABLE, as three counts that move when it could read
/// otherwise: whose domain `sort` names, by its canonical image, and which type parameters it
/// has, those it registered whose variable is published ([`declared_params`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct NamesRead {
    /// `SymbolTable::canonical_moves`.
    canonical_moves: u64,
    /// `SymbolTable::type_param_registrations`.
    registered: usize,
    /// How many type parameters have their variable published
    /// (`KnowledgeBase::record_type_param_var`).
    published: usize,
}

impl NamesRead {
    fn of(kb: &KnowledgeBase) -> Self {
        NamesRead {
            canonical_moves: kb.symbols.canonical_moves(),
            registered: kb.symbols.type_param_registrations(),
            published: kb.type_param_canonical_var.len(),
        }
    }
}

/// 077 S4, after step 6 (the user, 2026-12-25: "we can have cache, but it should be cache, not
/// parrallel source of truth") — THE LAYOUTS [`domain_layout`] COMPUTED, kept by the sort as it
/// was asked.
///
/// A CACHE, AND NOT A SECOND RECORD OF THE LAYOUT. [`domain_layout`] fills it, with its own
/// answer; nothing else writes a row; it can be emptied at any moment and no answer moves. The
/// table of domains that step 6 deleted held the same three fields, but was written by the pass
/// that derived a domain, apart from the typer that lays a provider out, and a check compared
/// the two afterwards. Here the comparison is with the computation itself, at every use of a
/// row, in a build with debug assertions.
///
/// WHY IT IS KEPT: a goal that selects facts by a type reads the layout of each sort in that type
/// while the search runs (`typing::sort_domain_dictionary_type`), as the test of a value against a
/// function type did until proposal 077.1 stage 3, three for `(Int64) -> Int64`.
/// In a release build one computation is 0.13 to 0.44 µs and one read of a kept layout 0.01 to
/// 0.03; a search that is mostly such tests is 10 % shorter (MEASURED 2026-12-25,
/// `docs/design/077-s4-plan.md` 14.3).
///
/// WHAT A LAYOUT IS COMPUTED FROM, and where each is answered for:
///
///  * THE NAME TABLE — [`NamesRead`]. The rows are kept under the counts they were computed
///    at, and are forgotten where a row is asked under other counts ([`Self::kept`]); no
///    writer of the name table owes anything.
///  * THE REQUIREMENT CHAINS — `sort`'s sort-level `requires` with its named slots, and
///    `SortDomain`'s own (`typing::sort_domain_sub_offset`, `sort_domain_binder_slots`). They
///    are read through `provider_dict_chain_cache` and `requires_chain_cache`, and the rows
///    here are forgotten where those are, and nowhere else are those forgotten
///    (`KnowledgeBase::invalidate_requires_chain_cache`): a row is as new as the chains it was
///    computed from. A copy of the KB starts with no chain kept, so it starts with no row kept
///    (`KnowledgeBase::deep_clone`). Two caches of the typer already keep what they read off a
///    layout for the same time (`provision_layout_key_cache`, `provider_dict_chain_cache`).
///  * THE CONDITIONS OF A PROVISION THE PROGRAM WRITES — the clause recorded first
///    (`load::written_domain_conditions`), which a load pass can widen
///    (`KnowledgeBase::condition_provides_clauses`); its caller is followed by that same
///    invalidation, as every producer of a provision is.
///  * WHO ANSWERS THE DOMAIN, as far as a layout tells them apart: rules or the search with
///    the conditions of a provision the load makes, a sort with none (checked only at load, or
///    with a `fill` that gives no value), a provision the program writes. A spec that a sort does
///    not provide is NOT KEPT, and a sort that has a domain keeps its kind: the two writers refuse
///    the other kind beside it (`KnowledgeBase::record_made_domain`, `record_written_domain`).
#[derive(Clone, Debug, Default)]
pub(crate) struct DomainLayoutCache {
    names: NamesRead,
    rows: HashMap<(Symbol, DomainMember), DomainLayout>,
}

impl DomainLayoutCache {
    /// The row kept for `sort`, where the name table reads as it did for the rows that are
    /// kept; where it does not, they are forgotten and the next computation starts them again.
    fn kept(&mut self, names: NamesRead, sort: (Symbol, DomainMember)) -> Option<DomainLayout> {
        self.read_under(names);
        self.rows.get(&sort).cloned()
    }

    fn keep(&mut self, names: NamesRead, sort: (Symbol, DomainMember), layout: DomainLayout) {
        self.read_under(names);
        self.rows.insert(sort, layout);
    }

    fn read_under(&mut self, names: NamesRead) {
        if self.names != names {
            self.rows.clear();
            self.names = names;
        }
    }

    /// Forget every row: the requirement chains they were computed from are forgotten
    /// (`KnowledgeBase::invalidate_requires_chain_cache`, the one caller).
    pub(crate) fn forget(&mut self) {
        self.rows.clear();
    }
}

thread_local! {
    /// How many layouts this thread computed to keep ([`domain_layout`]'s miss): not the
    /// comparison a build with debug assertions makes at each use of a kept one.
    static DOMAIN_LAYOUTS_COMPUTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many `SortDomain` provider layouts this thread has computed and kept so far
/// ([`domain_layout`]) — for a test that a layout was NOT computed again
/// (`wi_v69ps_s4_layout_cache_test`).
pub(crate) fn domain_layouts_computed_by_this_thread() -> usize {
    DOMAIN_LAYOUTS_COMPUTED.with(|n| n.get())
}

/// [`domain_layout`]'s computation, off the sort's declaration and its provision as they stand.
fn compute_domain_layout(kb: &mut KnowledgeBase, sort: Symbol, member: DomainMember) -> Option<DomainLayout> {
    use crate::kb::{DomainAnswer, SearchAnswer};
    let answer = match member {
        DomainMember::Fill => kb.fill_answer(sort)?,
        DomainMember::Check => kb.domain_answer(sort)?,
    };
    let params = declared_params(kb, sort);
    // A provision the load makes asks its own spec of each parameter; a made `fill` asks
    // `SortDomain` of one that the type of a field needs it at ([`record_checks_fields_need`]).
    let checks = kb.made_fill_checks_of(sort);
    let own = |conditions: Vec<usize>| -> (Vec<usize>, Vec<DomainMember>) {
        let members = conditions
            .iter()
            .map(|j| if checks.contains(j) { DomainMember::Check } else { member })
            .collect();
        (conditions, members)
    };
    let (conditions, condition_members) = match answer {
        DomainAnswer::MadeRules | DomainAnswer::Search(SearchAnswer::Function | SearchAnswer::Effect) => {
            own(condition_params(kb, sort, &params).into_iter().collect())
        }
        DomainAnswer::Search(SearchAnswer::TyperOnly | SearchAnswer::NoValue) => own(Vec::new()),
        // As admitted where the domain was recorded (`load::derive_sort_domains`).
        DomainAnswer::WrittenRules(_) => super::load::written_domain_conditions(kb, sort, &params, member)
            .into_iter()
            .unzip(),
    };
    let sub_offset = crate::kb::typing::sort_domain_sub_offset(kb, sort, member);
    Some(DomainLayout {
        params,
        conditions,
        condition_members,
        sub_offset,
    })
}

/// WI-20260925-SHED7; 077 S3b, the `SortDomain` step — CHECK THAT THE TYPER LAYS A `SortDomain`
/// DICTIONARY OUT AS ITS READERS READ IT, once a load's domains are recorded: a domain's clauses,
/// and the builders of a provider from a type, read condition `k` at
/// [`DomainLayout::sub_offset`]` + k`, and the dictionary the typer lays out for a dispatch
/// (`typing::sort_domain_dict_len`) must hold one sub for each there. Checked because a drift
/// would not fail anything — it would hand an element's `fill` the wrong dictionary. Runs after
/// `expand_rule_head_bound_type_params`, the last pass that edits a bound, and before the typer.
///
/// Until 077 S4 step 6 this compared the copy of the layout kept in the table of domains
/// (`kb/sort_domain_derive.rs`). The copy is gone; what the check holds is the same: the typer
/// lays out NO slot for a condition where a later load gives the sort a second clause of
/// `SortDomain` (the clauses are then alternatives, `typing::provision_layout_key`), and shares
/// one where a condition restates a requirement the sort already holds
/// (`typing::condition_requires_entry`).
pub(crate) fn check_domain_layouts(kb: &mut KnowledgeBase) -> Vec<LoadError> {
    if kb.try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_SPEC).is_none() {
        return Vec::new();
    }
    let mut errors = Vec::new();
    // In the sorts' interning order, so the errors come out alike on every run. A sort that
    // declares no type parameter has no condition.
    let sorts: Vec<Symbol> = kb
        .sorts_with_a_domain()
        .into_iter()
        .filter(|&s| !kb.type_param_syms_of(s).is_empty())
        .collect();
    for s in sorts {
        // Each of the sort's dictionaries (proposal 077.1): of `SortDomainFill`, and of
        // `SortDomain` where it provides it.
        for member in DomainMember::BOTH {
            let Some(layout) = domain_layout(kb, s, member) else {
                assert!(
                    member == DomainMember::Check && !kb.has_sort_domain(s),
                    "`{}` provides `{}`, and has no layout of it",
                    kb.qualified_name_of(s),
                    member.spec_name(),
                );
                continue;
            };
            if layout.conditions.is_empty() {
                continue;
            }
            let want = layout.sub_offset + layout.conditions.len();
            let got = crate::kb::typing::sort_domain_dict_len(kb, s, member);
            if got != Some(want) {
                errors.push(LoadError::Other {
                    message: format!(
                        "WI-20260925-SHED7: `{}`'s `{}` dictionary is laid out with {got:?} \
                         subs by the typer, where its `{}` reads {want} (its conditions at offset \
                         {}) — the two layouts disagree",
                        kb.qualified_name_of(s),
                        member.spec_name(),
                        member.name(),
                        layout.sub_offset,
                    ),
                });
            }
        }
    }
    errors
}

/// A sort's WRITTEN domain, its `SortDomain` block, as `load::derive_sort_domains` classified
/// it: the relation its `fill` runs, and the conditions it reads — the conditions its provision
/// writes, as indices into the sort's parameters in the order written (proposal 077 S2b). The block's
/// clauses read them through their own dictionary, as a derived clause does
/// (`typing::lower_block_condition_goals`).
pub(crate) struct WrittenDomain {
    pub(crate) fill: Symbol,
    /// 077 S3b — the domain's own `check`, where it writes one; `None` derives it from `fill`
    /// ([`derive_written_check`]).
    pub(crate) check: Option<Symbol>,
    /// Proposal 077.1 — does the sort's `SortDomain` provision have NO condition: the clause it
    /// writes for its `check`, or, where the load makes the `check` from the `fill` rules, the
    /// `SortDomainFill` clause it is made from (`load::written_domain_conditions`)? Decides how
    /// the waiting clause of `check` reaches its cases ([`run`]). The conditions themselves are
    /// read off the clauses where a layout is asked ([`domain_layout`]).
    pub(crate) check_unconditional: bool,
    /// In the provision's block, or the sort's own (kernel-language §8.7).
    pub(crate) written_in: crate::kb::WrittenIn,
}

/// A derivation candidate: a sort with constructors and no written domain.
struct Candidate {
    job: DomainJob,
    /// The sort's type parameters, as its declaration has them ([`declared_params`]).
    params: Vec<DomainParam>,
    /// `List[T = ?T]` — the head type of the sort's own values.
    self_type: TermId,
    /// Per constructor (declaration order), per field: name and repaired type.
    fields: Vec<Vec<(Symbol, TermId)>>,
}

/// Proposal 077.1 §7 — a sort that writes its `fill` rules and no `check`. For a sort with
/// constructors the load makes the `check` from those rules, where each `fill` goal of them has a
/// `check` goal to become; for one with none it makes no `check` ([`Domains::check_fixpoint`]).
struct WrittenFill {
    job: DomainJob,
    params: Vec<DomainParam>,
    self_type: TermId,
    /// The `fill` rules as the sort writes them, with no `check`.
    rules: crate::kb::DomainRules,
    /// What those rules hold of a value's parts.
    parts: Parts,
    check_unconditional: bool,
    /// `X` of each goal `SortDomainFill[X].fill(…)` those rules, and the rules they reach, write or
    /// are given ([`Parts::given_goals`]).
    filled_at: Vec<TermId>,
}

/// Derive the `SortDomain` of every sort in `pending` — a sort with constructors, each with
/// its `SortDomain` block when it writes one, and a sort with no constructors
/// ([`derive_no_constructors`]). A primitive type's is its block's, as any sort's is; one that
/// writes none is declined here ([`decline_primitives_that_write_no_domain`]).
///
/// Runs at the drain, after every file's sorts are loaded: a field type naming a
/// parameterised sort bare is repaired against that sort's parameter list, which a forward
/// reference does not have at its use site (WI-743).
pub(crate) fn run(
    kb: &mut KnowledgeBase,
    pending: Vec<(DomainJob, Option<WrittenDomain>)>,
) -> Vec<LoadError> {
    let mut errors = Vec::new();
    // The sorts of this batch that WRITE their domain: recorded in the loop below, after the
    // primitives are answered for, so `decline_primitives_that_write_no_domain` is told of them
    // here.
    let written: HashSet<Symbol> = pending
        .iter()
        .filter(|(_, written)| written.is_some())
        .map(|(job, _)| kb.canonical_sort_sym(job.sort))
        .collect();
    decline_primitives_that_write_no_domain(kb, &written);
    // THE RULES OF A DOMAIN ARE RULE MEMBERS OF `SortDomain` (077 S4 step 6): `fill` and `check`
    // are filed under the spec's two rules, where a goal at either finds them
    // (`KnowledgeBase::record_made_domain`, `record_written_domain`). A KB whose `SortDomain`
    // declares neither — it never loaded `anthill.reflect.SortDomain`, or its program declares a
    // sort of that name with no rule — has no rule to file them under, so no sort has rules
    // there, one that WRITES its domain as one the load would make rules for: said
    // ([`NO_RULE_TO_FILE_UNDER`]), not skipped.
    let no_rule_to_file_under = kb.sort_domain_member_syms().is_none();
    let mut candidates: Vec<Candidate> = Vec::new();
    let mut written_fills: Vec<WrittenFill> = Vec::new();
    for (job, written) in pending {
        // ONE LIST: the clauses made here are written over the parameters the sort's declaration
        // has, the list its provider's layout is read off afterwards ([`domain_layout`]).
        let params = declared_params(kb, job.sort);
        // AND IT HOLDS WHAT THE FIELD TYPES CARRY: each parameter the job's own declaration
        // writes stands in it, under the variable that declaration's field types were read with
        // (`DomainJob::written_params`). Where one does not, a clause would name a parameter that
        // no field of it unifies with, and nothing would say so; the sort has no domain, and
        // says why. NO PROGRAM IS KNOWN TO REACH IT. In a load that is admitted the two lists are
        // one — the scan registers the same two kinds of item the walk reads, each name once —
        // and in one that is not, the declaration's has MORE: a parameter that a second
        // declaration or a `namespace <Sort>` entry wrote (`DomainJob`'s doc; MEASURED
        // 2026-12-25, five such programs, each with the answers 0b3f8a076 gives).
        let same = |d: &DomainParam, w: &DomainParam| (d.key, d.decl, d.var) == (w.key, w.decl, w.var);
        if let Some(stray) = job.written_params.iter().find(|w| !params.iter().any(|d| same(d, w))) {
            let reason = format!(
                "its type parameter `{}` is not among the parameters its declaration has, under \
                 the variable its field types carry — the clauses of a domain are written over \
                 the declaration's",
                kb.qualified_name_of(stray.decl),
            );
            fill_gives_no_value(kb, job.sort, reason);
            continue;
        }
        if written.is_none() && job.ctors.is_empty() {
            derive_no_constructors(kb, &job);
            continue;
        }
        if let Some(WrittenDomain { fill, check, check_unconditional, written_in }) = written {
            // Its `fill` stays the rule the sort or its block wrote, which no goal reaches there:
            // a typed column is read by nothing that calls a `fill` where `SortDomain` declares
            // none. (Until 077 S4 step 6 it was recorded in the table of domains all the same,
            // and the step's first build CRASHED here, filing it under rules that are not
            // declared — found reading the step's own code, with a `--no-stdlib` program that
            // declares its own `anthill.reflect.SortDomain`; MEASURED 2026-12-25, the committed
            // build loads it and answers `heldC(?x: C) :- held(?x)` with `red`, as this one does.)
            if no_rule_to_file_under {
                decline(kb, job.sort, NO_RULE_TO_FILE_UNDER.to_string());
                continue;
            }
            // A WRITTEN domain is the sort's `fill` as it stands, read at the conditions it
            // writes — where the typer lays them out, after the sort's sort-level `requires`, as
            // for a derived one ([`domain_layout`]).
            // 077 S3b — its `check`: the waiting clause, in front of the block's own `check` or
            // of the cases derived from `fill` (decision (A)). A written `check` waits as a
            // derived one does (§5.3: `check` generates nothing).
            let Some(cases) = check else {
                // Proposal 077.1 §7 — whether THE LOAD MAKES ITS `check` from the `fill` rules is
                // decided below, once every domain of the load is known.
                let rules = crate::kb::DomainRules { fill, check: None, written_in };
                kb.record_written_domain(job.sort, rules);
                let parts = Parts::of(kb, &job, fill);
                let filled_at = types_filled_by(kb, &parts);
                let self_type = domain_self_type(kb, job.sort, &params);
                written_fills.push(WrittenFill { job, params, self_type, rules, parts, check_unconditional, filled_at });
                continue;
            };
            let of_check = crate::kb::CheckRules { check: check_symbol(kb, job.sort), cases };
            let rules = crate::kb::DomainRules { fill, check: Some(of_check), written_in };
            kb.record_written_domain(job.sort, rules);
            let own = own_check_at(kb, job.sort, &params);
            wait_in_written_check(kb, fill, of_check, own);
            // The waiting clause calls the cases by name where the sort has no type parameter;
            // where it has one, a case may read the provider, by a condition or where it calls
            // itself, and the clause is emitted with the typer's pass over the block
            // ([`emit_written_check_waits`]).
            if check_unconditional && params.is_empty() {
                let wait = WaitSyms::resolve(kb);
                emit_check_wait(kb, &wait, None, of_check, job.domain, Some(job.span), false);
            }
            continue;
        }
        let self_type = domain_self_type(kb, job.sort, &params);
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
            fill_gives_no_value(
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
            params,
            self_type,
            fields,
        });
    }
    if candidates.is_empty() && written_fills.is_empty() {
        return errors;
    }
    // 077 S3b.6b++ — EVERY PARAMETER IS A CONDITION, one no field fills (a phantom, `Ph[T]`'s)
    // too: a provider is built from its parameters' providers (decided with the user
    // 2026-12-13, "WE CAN CHAIN IMPLICITS WITHOUT TYPEVALUE"), so the type read off it names each
    // of them, and the whole-type test tells `Ph[T = Int64]` from `Ph[T = String]`. Before, the
    // conditions were the parameters some field fills, a least fixpoint over the batch.
    let mut conditions: HashMap<Symbol, Conditions> = HashMap::new();
    for c in &candidates {
        conditions.insert(kb.canonical_sort_sym(c.job.sort), Conditions::made(kb, c.job.sort, &c.params));
    }
    for w in &written_fills {
        conditions.insert(kb.canonical_sort_sym(w.job.sort), Conditions::written(kb, w));
    }
    let Some(syms) = ClauseSyms::resolve(kb) else {
        errors.push(LoadError::Other {
            message: "WI-20260925-SHED7: `apply_domain`, the resolver primitive the derived \
                      `fill` clauses are built from, is not registered"
                .to_string(),
        });
        return errors;
    };
    // NO RULE TO FILE THEM UNDER (asked above, before the loop): no sort has rules there. (Until
    // 077 S4 step 6 a sort of constructors with no field had its clauses there, in the table of
    // domains alone; no goal reached them — a typed column is read there by nothing that calls a
    // `fill`. MEASURED 2026-12-25 with `--no-stdlib`, on the build before the step and on this
    // one: `anyC(?x: C)` over two colours gives one answer, its column left not decided, and
    // `anyC(red)` holds.)
    //
    // A `fill` FILLS A FIELD BY A GOAL OF `SortDomain` ([`emit_fill_clauses`]), and a PARAMETRIC
    // one reads its dictionary (the `SortDomain` read and the runtime `Dictionary`): a KB that
    // declares `SortDomain` and never loaded the runtime `Dictionary` can spell neither. A sort
    // with a field, or with a parameter, has no domain there, and the fixpoint below carries
    // that to every sort whose field it fills. (Until 077 S4 step 5 a sort with a field and no
    // parameter had a domain there, its clauses emitted with the kernel's goal.)
    let mut declined: HashSet<Symbol> = HashSet::new();
    if no_rule_to_file_under || syms.reads.is_none() {
        for c in &candidates {
            let canon = kb.canonical_sort_sym(c.job.sort);
            let parametric = !conditions[&canon].at.is_empty();
            let fielded = c.fields.iter().any(|fs| !fs.is_empty());
            let why = if no_rule_to_file_under {
                NO_RULE_TO_FILE_UNDER
            } else if parametric || fielded {
                "a sort's `fill` fills each field by a goal of `SortDomain`, and reads its \
                 `SortDomain` dictionary where the sort has a parameter, and this KB never \
                 loaded `anthill.reflect.SortDomain` / the runtime `Dictionary`"
            } else {
                continue;
            };
            decline(kb, c.job.sort, why.to_string());
            declined.insert(canon);
        }
    }
    // Proposal 077.1 §3 — WHICH SORTS GET A `fill`, AND WHICH OF THEM A `check`: two questions of
    // the types of the fields, asked over the whole load, since a field's type can be a sort of
    // it. Every sort left without rules has its answer recorded by the first.
    let domains = Domains::decide(kb, conditions, &candidates, &declined, &written_fills);
    candidates.retain(|c| domains.filled.contains(&kb.canonical_sort_sym(c.job.sort)));
    // Record every entry BEFORE emitting any clause: a field of a later sort in
    // this batch is filled through an earlier one's `fill`, and the other way round.
    for c in &candidates {
        let canon = kb.canonical_sort_sym(c.job.sort);
        let fill = internal_fill_symbol(kb, c.job.sort);
        let check = domains.checked.contains(&canon).then(|| made_check_rules(kb, c.job.sort));
        let at = crate::kb::eq_derive::carrier_at_own_params(kb, c.job.sort);
        let rules = crate::kb::DomainRules {
            fill,
            check,
            written_in: crate::kb::WrittenIn::Made,
        };
        kb.record_made_domain(c.job.sort, at, Ok(rules));
        kb.record_made_fill_checks(c.job.sort, domains.conditions[&canon].checks.clone());
    }
    for w in &written_fills {
        if !domains.checked.contains(&kb.canonical_sort_sym(w.job.sort)) {
            continue;
        }
        let check = made_check_rules(kb, w.job.sort);
        let rules = crate::kb::DomainRules { check: Some(check), ..w.rules };
        let at = crate::kb::eq_derive::carrier_at_own_params(kb, w.job.sort);
        kb.record_made_check(w.job.sort, at, rules);
        let own = own_check_at(kb, w.job.sort, &w.params);
        derive_written_check(kb, w.job.sort, rules, check, own, Some(&w.parts));
        // As where the sort writes its `check` (above).
        if w.check_unconditional && w.params.is_empty() {
            let wait = WaitSyms::resolve(kb);
            emit_check_wait(kb, &wait, None, check, w.job.domain, Some(w.job.span), false);
        }
    }
    for c in &candidates {
        let canon = kb.canonical_sort_sym(c.job.sort);
        let rules = kb
            .domain_rules(c.job.sort)
            .expect("recorded in the loop above");
        let conditional = !domains.conditions[&canon].at.is_empty();
        emit_fill_clauses(kb, c, rules.fill, conditional);
        let Some(check) = rules.check else { continue };
        // 077 S4 step 5 — ITS `check` IS COPIED FROM ITS `fill`, as a written domain's is
        // (decided with the user 2026-12-24, of the two ways a `check` was made: "We need to
        // remove one"): the derivation walked the constructors twice until then, once for `fill`
        // and once for `check`'s cases. The waiting clause calls the cases by name where the
        // sort has no condition; where it has one, the clause reaches them through the provider,
        // and is emitted with the typer's pass over the block ([`emit_written_check_waits`]).
        let own = own_check_at(kb, c.job.sort, &c.params);
        derive_written_check(kb, c.job.sort, rules, check, own, None);
        if !conditional && c.params.is_empty() {
            let wait = WaitSyms::resolve(kb);
            emit_check_wait(kb, &wait, None, check, c.job.domain, Some(c.job.span), false);
        }
    }
    errors
}

/// Why a sort has no domain where `SortDomain` declares no rule to file its rules under
/// ([`run`]): a KB that never loaded the library's `anthill.reflect.SortDomain`, or one whose
/// program declares a sort of that name with no rule `fill` or no rule `check`.
const NO_RULE_TO_FILE_UNDER: &str = "the rules of a sort's domain are the sort's rules for `SortDomain`'s `fill` and \
     `check`, and this KB declares no `anthill.reflect.SortDomain` with those two rules";

/// The two relations of a `check` the load makes for `sort`.
fn made_check_rules(kb: &mut KnowledgeBase, sort: Symbol) -> crate::kb::CheckRules {
    crate::kb::CheckRules { check: check_symbol(kb, sort), cases: check_case_symbol(kb, sort) }
}

/// Proposal 077.1 §1 — `sort`, a sort of values for which the load makes no `fill` rules, provides
/// `SortDomainFill` all the same, with a `fill` that gives no value
/// ([`crate::kb::SearchAnswer::NoValue`]), and no `SortDomain`, for `reason`. A KB that declares no
/// `SortDomainFill` to provide leaves the sort with neither.
pub(crate) fn fill_gives_no_value(kb: &mut KnowledgeBase, sort: Symbol, reason: String) {
    no_rule_fills(kb, sort, reason, crate::kb::SearchAnswer::NoValue);
}

/// [`fill_gives_no_value`], answered as `answer` says.
fn no_rule_fills(kb: &mut KnowledgeBase, sort: Symbol, reason: String, answer: crate::kb::SearchAnswer) {
    decline(kb, sort, reason);
    if kb.sort_domain_member_syms().is_some() {
        let at = crate::kb::eq_derive::carrier_at_own_params(kb, sort);
        kb.record_made_domain(sort, at, Err(answer));
    }
}

/// Record that `sort` has no `SortDomain`, and why ([`KnowledgeBase::sort_domain_decline_reason`]).
fn decline(kb: &mut KnowledgeBase, sort: Symbol, reason: String) {
    kb.forget_domain_params(sort);
    kb.record_sort_domain_declined(sort, reason);
}

/// The internal relation `<sort>.__fill`, the `fill` THE LOAD MAKES for `sort`, one clause per
/// constructor: filed as the sort's `fill` among `SortDomain`'s rule members, and named by
/// nothing else. A WRITTEN domain's `fill` is the relation its block writes, a primitive type's
/// among them; a sort with no constructors has no relation at all ([`derive_no_constructors`]).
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

/// Every PRIMITIVE type this KB declares — a sort whose values are LITERALS, not constructor
/// applications ([`crate::kb::load::PRELUDE_SORTS`]) — that does not WRITE its domain HAS NONE
/// (`written`: the sorts of this batch that write one, which the caller's loop records).
///
/// Proposal 077 §1 and stage S4: "A primitive's provision is written in the stdlib's source, not
/// in Rust". Nothing here knows a primitive type's values, nor a test of them, so a KB whose
/// `Int64` writes no domain — one that never loaded the library's `int64.anthill` — has no
/// `SortDomain[T = Int64]`, said with its reason ([`KnowledgeBase::sort_domain_decline_reason`]).
/// Until S4 this pass made the
/// five: `Bool`'s two clauses from a table of its literals (step 2), and for each of the other
/// four the kernel's type test as its `fill`, `Int64.__fill(?x) :- anthill.kernel.domain(?x,
/// Int64)` (step 3).
fn decline_primitives_that_write_no_domain(kb: &mut KnowledgeBase, written: &HashSet<Symbol>) {
    for name in crate::kb::load::PRELUDE_SORTS {
        let qn = crate::kb::load::prelude_sort_qn(name);
        let Some(sort) = kb.try_resolve_symbol(&qn) else {
            continue;
        };
        if !kb.has_kind(sort, SymbolKind::Sort)
            || kb.fill_answer(sort).is_some()
            || written.contains(&kb.canonical_sort_sym(sort))
        {
            continue;
        }
        fill_gives_no_value(
            kb,
            sort,
            format!(
                "a primitive type has the domain that its declaration writes, in a `provides \
                 SortDomain[T = {name}] where … end` block (the standard library's `{name}` \
                 writes one), and `{qn}` writes none here"
            ),
        );
    }
}

/// Proposal 077.1 §1 — a sort with no constructors on which no operation is declared, and that
/// writes no block (`sort Base end`): its `fill` gives no value, and its values are checked only
/// at load ([`crate::kb::SearchAnswer::TyperOnly`]).
fn derive_no_constructors(kb: &mut KnowledgeBase, job: &DomainJob) {
    debug_assert!(
        why_no_domain_with_no_constructors(kb, job.sort).is_none(),
        "a sort with no constructors and values of its own is declined before it is derived",
    );
    no_rule_fills(
        kb,
        job.sort,
        "it declares no constructor and no operation: its values are those of the sorts that require \
         it, and nothing tests one when the program runs"
            .to_string(),
        crate::kb::SearchAnswer::TyperOnly,
    );
}

/// Is `sort` checked only at load ([`crate::kb::SearchAnswer::TyperOnly`])?
pub(crate) fn is_typer_only_sort(kb: &KnowledgeBase, sort: Symbol) -> bool {
    kb.fill_answer(sort) == Some(crate::kb::DomainAnswer::Search(crate::kb::SearchAnswer::TyperOnly))
}

/// Proposal 077.1 §1 — does `sort` provide `SortDomainFill` alone, with a `fill` that gives no
/// value ([`crate::kb::SearchAnswer::NoValue`])?
pub(crate) fn fill_of_no_value(kb: &KnowledgeBase, sort: Symbol) -> bool {
    kb.fill_answer(sort) == Some(crate::kb::DomainAnswer::Search(crate::kb::SearchAnswer::NoValue))
}

/// Proposal 077 question 9 — why the load reads no `fill` and `check` rules that `sort`, a sort
/// with no constructors, writes; `None` where it reads them. A sort that writes none provides no
/// `SortDomain` either way (proposal 077.1 §2), and where the answer is `None` its `fill` gives no
/// value ([`derive_no_constructors`], [`crate::kb::SearchAnswer::TyperOnly`]). `None` is for a
/// sort whose values are those of the sorts that require it: its chain
/// declares no operation (`SortClass::OperationFree`), or its values of its own come from a
/// provision at itself alone (`typing::own_values_by_a_provision_alone`: `Handle provides
/// PartialEq[T = Handle]`, which makes no value; user, 2026-12-08). A spec (`SortClass::Dictionary`)
/// is checked by its value's provider, a deep test (077 question 9, refined 2026-12-05) not built;
/// a sort an operation of its own returns or receives values of (`SortClass::OwnValues`) holds
/// values of its own, which the typer's test does not cover. ONE RULE for the derivation
/// ([`declined_with_no_constructors`]) and for a later load
/// ([`refuse_no_constructor_domains_given_an_operation`]), so a program has the domain in one load
/// exactly where it has it in two.
fn why_no_domain_with_no_constructors(kb: &KnowledgeBase, sort: Symbol) -> Option<&'static str> {
    use crate::kb::typing::SortClass;
    if is_function_sort(kb, sort) {
        return Some("its values are functions: whether one is of a function type is typechecked at load");
    }
    if crate::kb::typing::is_registered_effect_kind(kb, sort) {
        return Some("it is an effect, and no value has its type");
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
    //
    // The class counts a rule too since 2026-12-27 (`typing::sort_class`), so the class says it:
    // a sort whose chain declares a rule is a sort with a dictionary, or has values of its own
    // where a rule of it receives on it or it provides a spec at itself (decided with the user
    // 2026-12-28), and it has no domain either way. Not by a provision alone: that reads no
    // operation and no rule in the chain (`typing::own_values_by_a_provision_alone`).
    match crate::kb::typing::sort_class(kb, sort) {
        SortClass::OperationFree => None,
        SortClass::OwnValues if crate::kb::typing::own_values_by_a_provision_alone(kb, sort) => None,
        SortClass::Dictionary if crate::kb::typing::chain_declares_a_rule(kb, sort) => Some(
            "it declares a rule, an operation that returns a `Relation`, which runs through its \
             provider's dictionary: a value typed at it is its provider, which checks it — a test \
             not built yet (proposal 077 question 9, refined 2026-12-05)",
        ),
        SortClass::Dictionary => Some(
            "a value typed at it is its provider, which checks it — a test not built yet (proposal \
             077 question 9, refined 2026-12-05)",
        ),
        SortClass::OwnValues => Some(
            "its values are its own (an operation or a rule of it returns or receives one, or it \
             provides a spec at itself), and no check of them is built yet (proposal 077 question 9)",
        ),
        // The loader queues this job for a sort body that declares no constructor, and the
        // class says it has one.
        SortClass::Data => Some(
            "it declares no constructor in its body, and has constructors: its domain is not \
             derived from one declaration of them",
        ),
    }
}

/// 077 S3b.6b++ — is a type headed by `sort` compared with a value's type whole, its parts
/// included: a function type ([`crate::kb::SearchAnswer::Function`]), and an effect of its row
/// ([`crate::kb::SearchAnswer::Effect`])?
pub(crate) fn compared_as_a_whole_type(kb: &KnowledgeBase, sort: Symbol) -> bool {
    use crate::kb::{DomainAnswer, SearchAnswer};
    matches!(
        kb.fill_answer(sort),
        Some(DomainAnswer::Search(SearchAnswer::Function | SearchAnswer::Effect))
    )
}

/// Is `sort` the prelude's `Function`, the sort of a function type (kernel-language §4.4)?
fn is_function_sort(kb: &KnowledgeBase, sort: Symbol) -> bool {
    kb.qualified_name_of(kb.canonical_sort_sym(sort)) == crate::kb::typing::FUNCTION_SPEC_QNAME
}

/// Proposal 077 question 9 — does `sort`, a sort with no constructors, have NO domain
/// ([`why_no_domain_with_no_constructors`])? Then the reason is recorded and `true` is answered, before a
/// `SortDomain` block of it is read as its domain
/// (`load::derive_sort_domains`' first pass): a domain written there would stand beside a value
/// no test was measured on. A citation at such a sort is refused at load, as before
/// (proposal 077 S3.5d).
///
/// Proposal 077.1 §1 — IT PROVIDES `SortDomainFill` WHERE IT IS A TYPE A TYPED VARIABLE MAY HAVE:
/// a sort with values of its own (`sort Handle = ?`, `Set`, `Stream`). A spec whose value is its
/// provider (`Additive`, `Ticker`) is no such type, and a type constructor (`Concat`) reduces to
/// another type, which has the `fill`.
pub(crate) fn declined_with_no_constructors(kb: &mut KnowledgeBase, sort: Symbol) -> bool {
    use crate::kb::typing::SortClass;
    let Some(why) = why_no_domain_with_no_constructors(kb, sort) else {
        return false;
    };
    let reason = format!("a sort with no constructors has no domain when {why}");
    if is_function_sort(kb, sort) {
        no_rule_fills(kb, sort, reason, crate::kb::SearchAnswer::Function);
    } else if crate::kb::typing::is_registered_effect_kind(kb, sort) {
        no_rule_fills(kb, sort, reason, crate::kb::SearchAnswer::Effect);
    } else if crate::kb::typing::is_type_ctor_sort(kb, sort)
        || crate::kb::typing::sort_class(kb, sort) == SortClass::Dictionary
    {
        decline(kb, sort, reason);
    } else {
        fill_gives_no_value(kb, sort, reason);
    }
    true
}

/// Proposal 077 question 9 — A SORT WITH NO CONSTRUCTORS WHOSE DOMAIN WAS DERIVED IS GIVEN NO
/// OPERATION LATER. Its answer, that nothing tests a value of it when the program runs
/// ([`crate::kb::SearchAnswer::TyperOnly`]), was derived where the sort took it
/// ([`why_no_domain_with_no_constructors`]: its chain declared no operation), and a domain once
/// derived is not derived again
/// (`load::derive_sort_domains`). A later load that declares one — a secondary entry's operation
/// (`namespace q9.Base operation tick() -> Int64 = 1 end`), or one on a sort it requires — makes
/// the sort a spec, whose value is its provider, or a sort an operation of its own makes values
/// of, and that answer is for neither. So that load is refused, naming the sort, and so is every load
/// after it while the sort stands so (`/code-review`). No primitive type is among them: its
/// domain is the one its declaration writes (077 S4).
///
/// A later PROVISION at the sort itself is not refused (`namespace Handle provides PartialEq[T =
/// Handle] end`, `wi_szkv7`'s abstract `Handle` given an equality): the sort keeps that
/// answer, by the same rule that gives it where the provision is in its own load. MEASURED, the
/// refusal's first form, any change of the sort's class, failed two of `wi_szkv7`'s rows.
pub(crate) fn refuse_no_constructor_domains_given_an_operation(kb: &mut KnowledgeBase) -> Vec<LoadError> {
    let mut sorts: Vec<(Symbol, &'static str)> = kb
        .made_domains
        .iter()
        .filter_map(|(s, made)| match made.search {
            Some(crate::kb::SearchAnswer::TyperOnly) => Some((s.sym(), "check made only at load")),
            Some(
                crate::kb::SearchAnswer::Function
                | crate::kb::SearchAnswer::Effect
                | crate::kb::SearchAnswer::NoValue,
            )
            | None => None,
        })
        .collect();
    sorts.sort_by_key(|(s, _)| s.to_bits());
    sorts
        .into_iter()
        .filter_map(|(s, test)| {
            let why = why_no_domain_with_no_constructors(kb, s)?;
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

/// Proposal 077 S3b.6b++ — a provider's CONDITIONS: every parameter of `sort`, in declaration
/// order, but one a named requirement introduces (`SortedSet`'s `O`, by `requires O: WeakOrd[T]`),
/// whose provider the layout holds in that requirement's slot (`typing::sort_domain_binder_slots`;
/// decided with the user 2026-12-13, "Hold O's provider"): `SortDomain[T = ByLength]` is not asked.
fn condition_params(kb: &mut KnowledgeBase, sort: Symbol, params: &[DomainParam]) -> BTreeSet<usize> {
    // The names alone are read, which are the same under both specs of a domain.
    let binders: HashSet<Symbol> = crate::kb::typing::sort_domain_binder_slots(kb, sort, DomainMember::Fill)
        .into_iter()
        .map(|(key, _, _)| key)
        .collect();
    (0..params.len()).filter(|&j| !binders.contains(&params[j].key)).collect()
}

/// The conditions of a sort's two provisions, as indices into its parameters, while the load's
/// domains are being decided ([`Domains`]).
struct Conditions {
    /// The sort's parameters.
    params: Vec<DomainParam>,
    /// The parameters its provisions ask a domain of.
    at: BTreeSet<usize>,
    /// Those at which its `fill` asks `SortDomain` ([`Domains::checks_a_type_needs`], or as the
    /// program writes them); it asks `SortDomainFill` of the others.
    checks: BTreeSet<usize>,
}

impl Conditions {
    /// A sort-level `requires SortDomain[E]` is a condition of the sort's made `fill` too, as it
    /// is of one the sort writes (kernel-language §8.7): `Tag[Set[Int64]]` has no value where
    /// `sort Tag[E] requires SortDomain[E]`.
    fn made(kb: &mut KnowledgeBase, sort: Symbol, params: &[DomainParam]) -> Self {
        let at = condition_params(kb, sort, params);
        let checks = crate::kb::typing::domain_requirements_at_params(kb, sort, params)
            .into_iter()
            .filter(|(j, of)| *of == DomainMember::Check && at.contains(j))
            .map(|(j, _)| j)
            .collect();
        Conditions { params: params.to_vec(), at, checks }
    }

    fn written(kb: &KnowledgeBase, w: &WrittenFill) -> Self {
        let asked = super::load::written_domain_conditions(kb, w.job.sort, &w.params, DomainMember::Fill);
        Conditions {
            params: w.params.clone(),
            at: asked.iter().map(|&(j, _)| j).collect(),
            checks: asked.iter().filter(|(_, of)| *of == DomainMember::Check).map(|&(j, _)| j).collect(),
        }
    }

    /// Which spec the provision of `want`'s spec asks of parameter `j`: a `check` asks
    /// `SortDomain` of each.
    fn asked(&self, want: DomainMember, j: usize) -> DomainMember {
        if want == DomainMember::Check || self.checks.contains(&j) {
            DomainMember::Check
        } else {
            DomainMember::Fill
        }
    }
}

/// The sort whose rules a type is read in, while the load's domains are being decided: a type
/// there that is the sort's own, or a parameter of it, is answered by the rules themselves.
#[derive(Clone, Copy)]
struct Reader<'a> {
    self_type: TermId,
    params: &'a [DomainParam],
    /// Are the rules the program's? A type that a program writes in a rule can hold a variable of
    /// the rule that is no parameter, which is judged where the rule is read
    /// (`typing::refuse_unread_brackets`), and not here.
    written: bool,
}

/// Proposal 077.1 §3 — WHICH SORTS OF THE LOAD GET `fill` RULES, AND WHICH A `check`, while it is
/// being decided. A sort of an earlier load, or one whose domain is recorded already, is read off
/// the KB ([`domain_layout`]).
struct Domains {
    /// Of every sort of the load that gets rules, or writes `fill` rules and no `check`.
    conditions: HashMap<Symbol, Conditions>,
    /// The sorts whose `fill` rules the load makes.
    filled: HashSet<Symbol>,
    /// The sorts whose `check` the load makes.
    checked: HashSet<Symbol>,
    /// Sorts of `filled` read as left out of it, with a `fill` that asks nothing
    /// ([`Self::decide`]).
    left_out: HashSet<Symbol>,
}

impl Domains {
    /// THE TWO SETS, DECIDED TOGETHER: whether a field can be filled can turn on a `check` (a sort
    /// that writes its `fill` rules can ask `SortDomain[E]` for them, so `LBox[Colour]` has a
    /// `fill` where `Colour` has a `check`), and a sort left without a `fill` has no `check`
    /// either. Each set starts with every sort that can be in it and loses the ones that fail, so
    /// a sort of this load is never read as one that provides nothing because its turn has not
    /// come. The order of `candidates` decides nothing.
    ///
    /// The sorts whose `fill` rules the load makes are those each field of which has a type that
    /// provides `SortDomainFill`. Every type that a typed variable may have provides it, so a sort
    /// is left out only for a field at a type that is none — a spec whose value is its provider, a
    /// row of effects left open —, or at one whose own written conditions its arguments do not
    /// meet. A sort left out has a `fill` that gives no value ([`fill_gives_no_value`]) and asks
    /// nothing of its parameters. So the conditions of the others are drawn again after it
    /// ([`Self::draw_checks`]), and a sort that fails only through the conditions of others that
    /// fail beside it waits for them to be left out first.
    fn decide(
        kb: &mut KnowledgeBase,
        conditions: HashMap<Symbol, Conditions>,
        candidates: &[Candidate],
        declined: &HashSet<Symbol>,
        written: &[WrittenFill],
    ) -> Self {
        let filled: HashSet<Symbol> = candidates
            .iter()
            .map(|c| kb.canonical_sort_sym(c.job.sort))
            .filter(|s| !declined.contains(s))
            .collect();
        let mut checked = filled.clone();
        checked.extend(written.iter().map(|w| kb.canonical_sort_sym(w.job.sort)));
        let required: HashMap<Symbol, BTreeSet<usize>> =
            conditions.iter().map(|(&s, of)| (s, of.checks.clone())).collect();
        let mut domains = Domains { conditions, filled, checked, left_out: HashSet::new() };
        loop {
            domains.check_fixpoint(kb, candidates, written);
            for (s, of) in &mut domains.conditions {
                of.checks = required[s].clone();
            }
            domains.draw_checks(kb, candidates);
            let failing = domains.not_filled(kb, candidates);
            if failing.is_empty() {
                return domains;
            }
            domains.left_out = failing.iter().map(|(s, _)| kb.canonical_sort_sym(*s)).collect();
            let alone = domains.not_filled(kb, candidates);
            domains.left_out.clear();
            for (sort, why) in if alone.is_empty() { failing } else { alone } {
                let canon = kb.canonical_sort_sym(sort);
                domains.filled.remove(&canon);
                domains.checked.remove(&canon);
                fill_gives_no_value(kb, sort, why);
            }
        }
    }

    /// The sorts of [`Self::filled`] with a field whose type provides no `SortDomainFill`, each
    /// with the reason.
    fn not_filled(&self, kb: &mut KnowledgeBase, candidates: &[Candidate]) -> Vec<(Symbol, String)> {
        let mut failing = Vec::new();
        for c in candidates {
            if !self.filled.contains(&kb.canonical_sort_sym(c.job.sort)) {
                continue;
            }
            if let Some((ctor, field)) = self.field_with_none(kb, c, DomainMember::Fill) {
                let why = format!(
                    "field `{}` of constructor `{}` has a type with no `SortDomainFill`, so the \
                     field cannot be filled",
                    kb.qualified_name_of(field),
                    kb.qualified_name_of(ctor),
                );
                failing.push((c.job.sort, why));
            }
        }
        failing
    }

    /// WHERE A MADE `fill` ASKS `SortDomain` OF A PARAMETER ([`Conditions::checks`]). The `fill`
    /// that the load makes asks `SortDomainFill` of each parameter of its sort, and fills each
    /// field by the `fill` of the field's type. A field's type can need more: a sort that writes
    /// its `fill` rules can write the condition `SortDomain[E]`, on the provision or on the sort,
    /// because a rule of its block reads one (a goal at a rule with a variable typed at `E`). Over
    /// `sort Crate[T] { entity crate(b: LBox[T]) }`, where `LBox` is such a sort, `Crate`'s own
    /// `fill` then has a `SortDomain[T]` to hand on: its condition at `T` is `SortDomain[T]`,
    /// which holds a `SortDomainFill[T]` too. Without it `Crate` is refused at load for a rule
    /// that nobody wrote. A LEAST fixpoint from the conditions the sorts require themselves, since
    /// a field's type can be a sort of the load.
    fn draw_checks(&mut self, kb: &mut KnowledgeBase, candidates: &[Candidate]) {
        loop {
            let mut moved = false;
            for c in candidates {
                let canon = kb.canonical_sort_sym(c.job.sort);
                if !self.filled.contains(&canon) {
                    continue;
                }
                let mut needs = BTreeSet::new();
                for &(_, t) in c.fields.iter().flatten() {
                    self.checks_a_type_needs(kb, t, DomainMember::Fill, c.reader(), &mut needs);
                }
                let checks = &mut self.conditions.get_mut(&canon).expect("a candidate's conditions").checks;
                let before = checks.len();
                checks.extend(needs);
                moved |= checks.len() != before;
            }
            if !moved {
                return;
            }
        }
    }

    /// Takes out of [`Self::checked`] the sorts whose `check` the load cannot make, as a GREATEST fixpoint: a sort with `fill` rules
    /// drops out where a `check` made from them would ask the test of a type that has none — a
    /// field's at a made `fill`, the type of a `fill` goal at a written one —, and so does a sort with
    /// no constructors that writes its `fill` rules (§7). Mutually recursive
    /// sorts keep each other. A sort that drops out provides `SortDomainFill` alone, and the
    /// reason is recorded ([`KnowledgeBase::sort_domain_decline_reason`]).
    fn check_fixpoint(&mut self, kb: &mut KnowledgeBase, candidates: &[Candidate], written: &[WrittenFill]) {
        loop {
            let mut dropped: Vec<(Symbol, String)> = Vec::new();
            for c in candidates {
                if !self.checked.contains(&kb.canonical_sort_sym(c.job.sort)) {
                    continue;
                }
                if let Some((ctor, field)) = self.field_with_none(kb, c, DomainMember::Check) {
                    let why = format!(
                        "field `{}` of constructor `{}` has a type with no `SortDomain`, so a \
                         value of the field cannot be tested",
                        kb.qualified_name_of(field),
                        kb.qualified_name_of(ctor),
                    );
                    dropped.push((c.job.sort, why));
                }
            }
            for w in written {
                if !self.checked.contains(&kb.canonical_sort_sym(w.job.sort)) {
                    continue;
                }
                if w.job.ctors.is_empty() {
                    let why = "it has no constructors and writes its `fill` rules and no `check`: those rules need \
                               not give every value of the sort, so no `check` is made from them";
                    dropped.push((w.job.sort, why.to_string()));
                    continue;
                }
                let reader = Reader { self_type: w.self_type, params: &w.params, written: true };
                for &t in &w.filled_at {
                    if !self.provides(kb, t, DomainMember::Check, reader) {
                        let shown = crate::kb::typing::type_display_name(kb, t);
                        let why = format!(
                            "its `fill` rules give a part of a value at `{shown}`, which provides no \
                             `SortDomain`, so no `check` is made from them",
                        );
                        dropped.push((w.job.sort, why));
                        break;
                    }
                }
            }
            if dropped.is_empty() {
                return;
            }
            for (s, reason) in dropped {
                self.checked.remove(&kb.canonical_sort_sym(s));
                kb.record_sort_domain_declined(s, reason);
            }
        }
    }

    /// The first field of `c` whose type provides `want`'s spec not, with its constructor. A type
    /// written with a variable that is no parameter of the sort (`a: Box[?x]`) is one: a rule of
    /// the sort is passed no dictionary for the variable.
    fn field_with_none(&self, kb: &mut KnowledgeBase, c: &Candidate, want: DomainMember) -> Option<(Symbol, Symbol)> {
        for (ci, fields) in c.fields.iter().enumerate() {
            for &(f, t) in fields {
                let holds_another_variable = kb.mentions_var(&crate::kb::term_view::TermIdView(t), &|v| {
                    !c.params.iter().any(|p| matches!(kb.get_term(p.var), Term::Var(pv) if *pv == v))
                });
                if holds_another_variable || !self.provides(kb, t, want, c.reader()) {
                    return Some((c.job.ctors[ci].ctor, f));
                }
            }
        }
        None
    }

    /// The parameters of `head`'s provision of `want`'s spec that are its conditions, each with the
    /// spec asked of it; `None` where `head` provides none.
    fn conditions_of(
        &self,
        kb: &mut KnowledgeBase,
        head: Symbol,
        want: DomainMember,
    ) -> Option<Vec<(DomainParam, DomainMember)>> {
        let head = kb.canonical_sort_sym(head);
        if want == DomainMember::Fill && self.left_out.contains(&head) {
            return Some(Vec::new());
        }
        let decided_here = match want {
            DomainMember::Fill => self.filled.contains(&head),
            DomainMember::Check => self.checked.contains(&head),
        };
        if decided_here {
            let of = &self.conditions[&head];
            return Some(of.at.iter().map(|&j| (of.params[j], of.asked(want, j))).collect());
        }
        let layout = domain_layout(kb, head, want)?;
        Some(layout.conditions.iter().map(|&j| layout.params[j]).zip(layout.condition_members).collect())
    }

    /// Does the type `t`, written in the rules of `reader`, provide `want`'s spec?
    fn provides(&self, kb: &mut KnowledgeBase, t: TermId, want: DomainMember, reader: Reader<'_>) -> bool {
        // 077 S3b.6b++ — a value in a type's bracket (`3` in `Vec[T = T, N = 3]`, a `Denoted` type)
        // has its one-value provider.
        if t == reader.self_type
            || param_index(kb, t, reader.params).is_some()
            || crate::kb::typing::is_denoted_type(kb, &t)
        {
            return true;
        }
        if reader.written && matches!(kb.get_term(t), Term::Var(_)) {
            return true;
        }
        // 077 S3b.6b++ — an arrow is `Function` applied, and is filled as any sort's application is:
        // through its provider, built from its arguments' (a marker's the same way). A closed effect
        // row can be where each of its effects can; an open one cannot.
        if let Some(applied) = crate::kb::typing::arrow_as_function_term(kb, t) {
            return self.provides(kb, applied, want, reader);
        }
        match crate::kb::typing::effect_row_of(kb, &t) {
            Some(crate::kb::typing::EffectRow::Closed(labels)) => {
                return labels.iter().all(|label| {
                    !crate::kb::typing::effect_leaves_a_parameter_open(kb, label)
                        && crate::kb::node_occurrence::value_to_term(kb, label)
                            .is_ok_and(|l| self.provides(kb, l, want, reader))
                })
            }
            Some(crate::kb::typing::EffectRow::Tail(var)) => return self.provides(kb, var, want, reader),
            Some(crate::kb::typing::EffectRow::Open) => return false,
            None => {}
        }
        // A tuple can be filled where each of its components can.
        if let Some(components) = tuple_components(kb, t) {
            return components
                .into_iter()
                .all(|(_, component)| self.provides(kb, component, want, reader));
        }
        let Some(asked) = type_head(kb, t).and_then(|head| self.conditions_of(kb, head, want)) else {
            return false;
        };
        asked.into_iter().all(|(param, of)| match condition_arg_term(kb, t, &param) {
            Some(arg) => self.provides(kb, arg, of, reader),
            // An argument the type does not write is a fresh type — filled when something pins
            // it, as `[]`'s element is.
            None => true,
        })
    }

    /// The parameters of `reader`'s sort at which `want`'s provider of the type `t` is built from a
    /// `SortDomain` one, added to `needs` ([`Self::draw_checks`]): the walk of
    /// [`Self::provides`], each part asked as the provision of the sort around it says. A part
    /// with no provider needs nothing here: the sort is left out for it ([`Self::not_filled`]).
    fn checks_a_type_needs(
        &self,
        kb: &mut KnowledgeBase,
        t: TermId,
        want: DomainMember,
        reader: Reader<'_>,
        needs: &mut BTreeSet<usize>,
    ) {
        if let Some(j) = param_index(kb, t, reader.params) {
            if want == DomainMember::Check {
                needs.insert(j);
            }
            return;
        }
        if crate::kb::typing::is_denoted_type(kb, &t) {
            return;
        }
        if let Some(applied) = crate::kb::typing::arrow_as_function_term(kb, t) {
            return self.checks_a_type_needs(kb, applied, want, reader, needs);
        }
        match crate::kb::typing::effect_row_of(kb, &t) {
            Some(crate::kb::typing::EffectRow::Closed(labels)) => {
                for label in &labels {
                    if let Ok(label) = crate::kb::node_occurrence::value_to_term(kb, label) {
                        self.checks_a_type_needs(kb, label, want, reader, needs);
                    }
                }
                return;
            }
            Some(crate::kb::typing::EffectRow::Tail(var)) => {
                return self.checks_a_type_needs(kb, var, want, reader, needs)
            }
            Some(crate::kb::typing::EffectRow::Open) => return,
            None => {}
        }
        if let Some(components) = tuple_components(kb, t) {
            for (_, component) in components {
                self.checks_a_type_needs(kb, component, want, reader, needs);
            }
            return;
        }
        let Some(asked) = type_head(kb, t).and_then(|head| self.conditions_of(kb, head, want)) else {
            return;
        };
        for (param, of) in asked {
            if let Some(arg) = condition_arg_term(kb, t, &param) {
                self.checks_a_type_needs(kb, arg, of, reader, needs);
            }
        }
    }
}

impl Candidate {
    fn reader(&self) -> Reader<'_> {
        Reader { self_type: self.self_type, params: &self.params, written: false }
    }
}

/// `X` of each goal `SortDomainFill[X].fill(…)`, at any depth, of the clauses of `fill` and of the
/// rules they reach that reach `fill` back: the goals a `check` made from `fill` copies to
/// `SortDomain[X].check(…)` ([`derive_written_check`]). `X` as the clause's own frame holds it: a
/// type parameter by its variable.
fn types_filled_by(kb: &mut KnowledgeBase, parts: &Parts) -> Vec<TermId> {
    let member = MemberRename::resolve(kb);
    let mut types = Vec::new();
    let relations: Vec<Symbol> = std::iter::once(parts.fill).chain(parts.reaching.iter().copied()).collect();
    let clauses: Vec<crate::kb::RuleId> = relations.into_iter().flat_map(|r| kb.rules_by_functor(r)).collect();
    for rid in clauses {
        // De Bruijn slot `i` is the frame's variable counted from its end (`copy_clause`).
        let slots: Vec<VarId> = kb.rule_globals(rid).iter().rev().copied().collect();
        if let Some(value) = parts.value_of(kb, rid, &slots) {
            let body: Vec<_> = kb.rule_body_nodes(rid).to_vec();
            let body: Vec<_> =
                body.iter().map(|n| crate::kb::node_occurrence::open_debruijn_node(kb, n, &slots)).collect();
            let given = parts.given(kb, value, &body, &body);
            types.extend(given.into_iter().map(|(_, _, ty)| ty));
        }
        let mut nodes: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        while let Some(node) = nodes.pop() {
            let Some(expr) = node.as_expr() else { continue };
            crate::kb::node_occurrence::for_each_child(expr, |c| nodes.push(std::rc::Rc::clone(c)));
            let crate::kb::node_occurrence::Expr::Apply { functor, recv_type: Some(recv), .. } = expr else {
                continue;
            };
            if member.target(kb, *functor, Some(recv)).is_none() {
                continue;
            }
            // Its one type parameter's argument, as [`MemberRename::check_recv`] reads it.
            let written = crate::kb::node_occurrence::value_to_term(kb, recv)
                .expect("the type parameter list of a `fill` goal is a term");
            if let Term::Fn { named_args, .. } = kb.get_term(written).clone() {
                for (_, at) in named_args {
                    let at = kb.term_from_debruijn(at, &slots);
                    types.push(crate::kb::typing::dealias_type(kb, at));
                }
            }
        }
    }
    types
}

/// THE PARTS OF THE VALUES THAT A SORT'S WRITTEN `fill` RULES GIVE. A rule may hold a part that no
/// goal of it gives a value: over `sort Bx  entity bx(v: Hue)`, `rule fill(bx(?v)) :- true` is the
/// rule `fill(bx(?v)) :- SortDomainFill[Hue].fill(?v)` (proposal 060: a rule gives a variable of its
/// own a value at the variable's type). The typer adds that goal (`typing::add_body_fills`), after the
/// `check` is copied; the copy is made of the rule with it, so the `check` tests the part, and
/// puts it in its list where it has no value.
struct Parts {
    fill: Symbol,
    /// The rules that `fill` reaches and that reach it back ([`rules_reaching`]).
    reaching: Vec<Symbol>,
    /// Each constructor with its fields: name and type.
    ctors: Vec<(Symbol, Vec<(Symbol, TermId)>)>,
}

/// A part with no goal: the goal beside which the part is built, or `None` for one of the rule's head;
/// the part; its type.
type GivenPart = (Option<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>>, TermId, TermId);

impl Parts {
    fn of(kb: &mut KnowledgeBase, job: &DomainJob, fill: Symbol) -> Self {
        let ctors = job
            .ctors
            .iter()
            .map(|c| {
                let fields = c.fields.iter().map(|&(f, t)| (f, crate::kb::typing::dealias_type(kb, t))).collect();
                (c.ctor, fields)
            })
            .collect();
        Parts { fill: kb.canonical_sym(fill), reaching: rules_reaching(kb, fill), ctors }
    }

    /// The argument of `rid`'s head, opened with `slots`, where `rid` is a rule of the `fill`.
    fn value_of(&self, kb: &mut KnowledgeBase, rid: crate::kb::RuleId, slots: &[VarId]) -> Option<TermId> {
        let head = kb.rule_head_value(rid).clone();
        if head.head(kb).functor_sym().map(|f| kb.canonical_sym(f)) != Some(self.fill) {
            return None;
        }
        let value = head.pos_arg(kb, 0)?.to_value();
        let value = crate::kb::node_occurrence::value_to_term(kb, &value).ok()?;
        Some(kb.term_from_debruijn(value, slots))
    }

    /// The parts of `value`, the argument of a `fill` rule's head, that no goal of the rule gives a
    /// value: those of a construction in the head, and of one that a goal of `goals` joins with the
    /// head's variable. `body` is the rule's whole body.
    fn given(
        &self,
        kb: &mut KnowledgeBase,
        value: TermId,
        goals: &[std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>],
        body: &[std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>],
    ) -> Vec<GivenPart> {
        let mut out = Vec::new();
        let Term::Var(crate::kb::term::Var::Global(column)) = *kb.get_term(value) else {
            self.parts_of(kb, None, value, body, &mut out);
            return out;
        };
        let mut stack: Vec<_> = goals.iter().rev().cloned().collect();
        while let Some(goal) = stack.pop() {
            if let Some((_, left, right)) = joined_goals(kb, &goal) {
                stack.extend([right, left]);
                continue;
            }
            let Some(crate::kb::node_occurrence::Expr::Apply { functor, pos_args, .. }) = goal.as_expr() else { continue };
            let unify = kb.builtin_of(*functor) == Some(crate::kb::resolve::BuiltinTag::Unify);
            let (true, [a, b]) = (unify, pos_args.as_slice()) else { continue };
            let is_column = |n: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>| {
                matches!(
                    n.as_expr(),
                    Some(crate::kb::node_occurrence::Expr::Var(crate::kb::term::Var::Global(v))) if *v == column
                )
            };
            let built = match (is_column(a), is_column(b)) {
                (true, false) => b,
                (false, true) => a,
                _ => continue,
            };
            let built = crate::eval::value::Value::Node(std::rc::Rc::clone(built));
            if let Ok(built) = crate::kb::node_occurrence::value_to_term(kb, &built) {
                self.parts_of(kb, Some(&goal), built, body, &mut out);
            }
        }
        out
    }

    /// The fields of the construction `built` that hold a variable with no goal, added to `out`.
    fn parts_of(
        &self,
        kb: &mut KnowledgeBase,
        beside: Option<&std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>>,
        built: TermId,
        body: &[std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>],
        out: &mut Vec<GivenPart>,
    ) {
        let Term::Fn { functor, pos_args, named_args } = kb.get_term(built).clone() else { return };
        let Some((_, fields)) = self.ctors.iter().find(|(ctor, _)| kb.canonical_sym(*ctor) == kb.canonical_sym(functor))
        else {
            return;
        };
        let with_goal = self.with_goal(kb, body);
        for (i, &(field, ty)) in fields.iter().enumerate() {
            let named = named_args.iter().find(|(f, _)| *f == field).map(|(_, part)| *part);
            let Some(part) = named.or_else(|| pos_args.get(i).copied()) else { continue };
            if kb.collect_vars(&part).iter().all(|v| with_goal.contains(v))
                || super::load::bare_parameterised_sort_in(kb, ty).is_some()
            {
                continue;
            }
            out.push((beside.cloned(), part, ty));
        }
    }

    /// The variables that the goals `body` give a value or test whatever else holds: by a `fill` goal,
    /// or by a call of a rule that `fill` reaches, at a column that each rule of it gives one.
    fn with_goal(
        &self,
        kb: &KnowledgeBase,
        body: &[std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>],
    ) -> HashSet<VarId> {
        let fill = kb.try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_FILL);
        self.filled(kb, body, fill, &mut Vec::new())
            .into_iter()
            .filter_map(|v| match v {
                crate::kb::term::Var::Global(v) => Some(v),
                _ => None,
            })
            .collect()
    }

    fn filled(
        &self,
        kb: &KnowledgeBase,
        goals: &[std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>],
        fill: Option<Symbol>,
        asking: &mut Vec<Symbol>,
    ) -> HashSet<crate::kb::term::Var> {
        use crate::kb::node_occurrence::Expr;
        let mut out = HashSet::new();
        for goal in goals {
            match joined_goals(kb, goal) {
                Some((Joined::And, left, right)) => {
                    out.extend(self.filled(kb, &[left, right], fill, asking));
                    continue;
                }
                Some((Joined::Or, left, right)) => {
                    let (left, right) = (self.filled(kb, &[left], fill, asking), self.filled(kb, &[right], fill, asking));
                    out.extend(left.intersection(&right).copied());
                    continue;
                }
                None => {}
            }
            let Some(Expr::Apply { functor, pos_args, .. }) = goal.as_expr() else { continue };
            let var = |i: usize| match pos_args.get(i).and_then(|a| a.as_expr()) {
                Some(Expr::Var(v)) => Some(*v),
                _ => None,
            };
            let functor = kb.canonical_sym(*functor);
            if functor == self.fill || fill.is_some_and(|fill| functor == kb.canonical_sym(fill)) {
                out.extend(var(0));
                continue;
            }
            if !self.reaching.contains(&functor) || asking.contains(&functor) {
                continue;
            }
            asking.push(functor);
            let mut columns: Option<HashSet<usize>> = None;
            for rid in kb.rules_by_functor(functor) {
                let of_rule = self.filled(kb, kb.rule_body_nodes(rid), fill, asking);
                let head = kb.rule_head_value(rid);
                let here: HashSet<usize> = (0..pos_args.len())
                    .filter(|&i| match head.pos_arg(kb, i).map(|a| a.to_value().head(kb)) {
                        Some(ViewHead::Var(v)) => of_rule.contains(&v),
                        _ => false,
                    })
                    .collect();
                columns = Some(match columns {
                    Some(seen) => seen.intersection(&here).copied().collect(),
                    None => here,
                });
            }
            asking.pop();
            out.extend(columns.unwrap_or_default().into_iter().filter_map(var));
        }
        out
    }

    /// `goal` with `fill`, the goal of the part `var`, in each side of an `a | b` that gives the part no
    /// value, where another side of it does. `None` where no side of `goal` gives it one.
    fn in_sides(
        &self,
        kb: &mut KnowledgeBase,
        goal: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
        var: crate::kb::term::Var,
        fill: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
        fill_spec: Option<Symbol>,
    ) -> Option<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> {
        let (joined, left, right) = joined_goals(kb, goal)?;
        let mut sides = [left, right];
        let given = sides.clone().map(|side| self.filled(kb, &[side], fill_spec, &mut Vec::new()).contains(&var));
        let inside = sides.clone().map(|side| self.in_sides(kb, &side, var, fill, fill_spec));
        if joined == Joined::And && given != [false, false] || given == [true, true] {
            return None;
        }
        if given == [false, false] && inside.iter().all(Option::is_none) {
            return None;
        }
        for (i, with) in inside.into_iter().enumerate() {
            match with {
                _ if given[i] => {}
                Some(with) => sides[i] = with,
                None if joined == Joined::Or => {
                    sides[i] = joined_by_and(kb, std::rc::Rc::clone(&sides[i]), std::rc::Rc::clone(fill), &sides[i]);
                }
                None => {}
            }
        }
        Some(crate::kb::simp_rewrite::reassemble(goal, &sides))
    }

    /// `body`, a `fill` rule's whose head has the argument `value`, with the goal of each part that it
    /// gives none: beside the goal that builds the part, or, for a part of the head, last. Where one
    /// side of an `a | b` gives the part a value, the goal is in the other: each part is tested once.
    fn given_goals(
        &self,
        kb: &mut KnowledgeBase,
        value: TermId,
        body: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>>,
        span: crate::span::SourceSpan,
    ) -> Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> {
        use std::rc::Rc;
        let given = self.given(kb, value, &body, &body);
        if given.is_empty() {
            return body;
        }
        let fill_spec = kb.try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_FILL);
        let mut body = body;
        let mut last = Vec::new();
        let mut beside: Vec<(Rc<crate::kb::node_occurrence::NodeOccurrence>, Rc<crate::kb::node_occurrence::NodeOccurrence>)> =
            Vec::new();
        for (goal, part, ty) in given {
            let at = goal.as_ref().map_or(span, |g| g.span);
            let var = match *kb.get_term(part) {
                Term::Var(v) => Some(v),
                _ => None,
            };
            let part = crate::kb::node_occurrence::materialize_at(kb, part, at);
            let fill = crate::kb::typing::written_fill_goal(kb, ty, part, at)
                .expect("a sort has `fill` rules only where `SortDomainFill` is declared");
            let in_sides = var.and_then(|v| {
                let (i, with) = (0..body.len()).find_map(|i| Some((i, self.in_sides(kb, &body[i], v, &fill, fill_spec)?)))?;
                body[i] = with;
                Some(())
            });
            if in_sides.is_some() {
                continue;
            }
            match goal {
                None => last.push(fill),
                Some(goal) => beside.push((goal, fill)),
            }
        }
        fn with_beside(
            kb: &mut KnowledgeBase,
            node: &Rc<crate::kb::node_occurrence::NodeOccurrence>,
            beside: &[(Rc<crate::kb::node_occurrence::NodeOccurrence>, Rc<crate::kb::node_occurrence::NodeOccurrence>)],
        ) -> Rc<crate::kb::node_occurrence::NodeOccurrence> {
            if let Some((_, left, right)) = joined_goals(kb, node) {
                let sides = [with_beside(kb, &left, beside), with_beside(kb, &right, beside)];
                return match Rc::ptr_eq(&sides[0], &left) && Rc::ptr_eq(&sides[1], &right) {
                    true => Rc::clone(node),
                    false => crate::kb::simp_rewrite::reassemble(node, &sides),
                };
            }
            let here = beside.iter().filter(|(goal, _)| Rc::ptr_eq(goal, node));
            here.fold(Rc::clone(node), |all, (_, fill)| joined_by_and(kb, all, Rc::clone(fill), node))
        }
        let mut out: Vec<_> = body.iter().map(|g| with_beside(kb, g, &beside)).collect();
        out.extend(last);
        out
    }
}

/// What the derivation is spelled with.
struct ClauseSyms {
    /// What a `fill`'s goals are written with, and what a PARAMETRIC one needs to read its
    /// dictionary — `None` in a KB that never loaded `anthill.reflect`, where no sort with a
    /// field or a parameter has a domain.
    reads: Option<ReadSyms>,
}

struct ReadSyms {
    find_dictionary: Symbol,
    spec: Symbol,
    out_label: Symbol,
}

impl ClauseSyms {
    fn resolve(kb: &mut KnowledgeBase) -> Option<Self> {
        let reads = (|| {
            // The runtime `Dictionary` and a slot's read: what the passes that read a clause's
            // goals write (`typing::block_members`).
            crate::kb::term_view::dictionary_view_syms(kb)?;
            kb.try_resolve_symbol(DOMAIN_SUB)?;
            Some(ReadSyms {
                find_dictionary: crate::kb::typing::find_dictionary_symbol(kb)?,
                spec: kb.try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_SPEC)?,
                out_label: kb.intern(crate::kb::typing::REQUIREMENT_OUT_LABEL),
            })
        })();
        // The kernel's two dispatches, which a clause's goals are read as.
        kb.try_resolve_symbol(crate::kb::typing::APPLY_DOMAIN_GOAL)?;
        kb.try_resolve_symbol(crate::kb::typing::APPLY_CHECK_GOAL)?;
        Some(Self { reads })
    }
}

/// Emit `c`'s `fill` AS A `SortDomain` BLOCK WOULD WRITE IT (077 S4 step 5; proposal 077 §1: "What
/// the loader derives is exactly what an author could write"): ONE CLAUSE PER CONSTRUCTOR, the
/// constructor over fresh fields in its head, base constructors first and each group in
/// declaration order (the module doc's order rules), and one goal per field — for `sort Pair[A]`
/// with `entity pair(first: A, second: Colour)`,
///
/// ```text
/// rule fill(pair(?first, ?second)) :- SortDomainFill[A].fill(?first), SortDomainFill[Colour].fill(?second)
/// ```
///
/// A field at the sort's own type is the block's own call, `fill(?tail)`, where the sort has a
/// condition — read through the clause's own provider, the recursion — and the goal at the
/// sort's type where it has none, which the load builds the provider of. The goals are then read
/// by the passes that read a written block's, and by nothing else: `typing::block_members` reads
/// a goal at a parameter or at a type that holds one through the provider the clause was handed
/// (`lower_block_condition_goals`) and builds the provider of a type with no parameter at load
/// (`lower_concrete_member_goals`). Until this step a clause was emitted already read, by a
/// builder of its own (`evidence`), which handed a TYPE in place of a provider at each field
/// with no parameter and left the provider to be built at every call.
///
/// NOT WRITABLE WHERE `SortDomain` IS NOT DECLARED, so a sort with a field has no domain there
/// ([`run`] declines it).
fn emit_fill_clauses(kb: &mut KnowledgeBase, c: &Candidate, fill: Symbol, conditional: bool) {
    use crate::kb::node_occurrence::{Expr, NodeOccurrence};
    let recursive: Vec<bool> = c
        .fields
        .iter()
        .map(|fs| fs.iter().any(|&(_, t)| mentions_sort(kb, t, c.job.sort)))
        .collect();
    let mut order: Vec<usize> = (0..c.fields.len()).collect();
    order.sort_by_key(|&i| recursive[i]);
    for i in order {
        let ctor = c.job.ctors[i].ctor;
        let fs = &c.fields[i];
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
        let mut goals: Vec<std::rc::Rc<NodeOccurrence>> = Vec::with_capacity(fs.len());
        // RECURSIVE FIELDS FIRST inside the case — the other half of fairness.
        for want_rec in [true, false] {
            for (k, &(_, t)) in fs.iter().enumerate() {
                if mentions_sort(kb, t, c.job.sort) != want_rec {
                    continue;
                }
                let value = crate::kb::node_occurrence::materialize_from_handle(kb, vars[k]);
                goals.push(if conditional && t == c.self_type {
                    NodeOccurrence::new_expr(
                        Expr::Apply {
                            recv_type: None,
                            functor: fill,
                            pos_args: vec![value],
                            named_args: Vec::new(),
                            type_args: Vec::new(),
                        },
                        c.job.span,
                        None,
                    )
                } else {
                    crate::kb::typing::written_fill_goal(kb, t, value, c.job.span)
                        .expect("a sort with a field is declined where `SortDomain` is not declared")
                });
            }
        }
        let head = pos_fn(kb, fill, &[ctor_term]);
        // WI-20261121-G8E02 — a case is labeled by the domain and its constructor,
        // `<Sort>.domain-<ctor>`: the derivation makes one clause of `fill` per constructor, and
        // the constructor is what tells them apart.
        let case_label = format!("domain-{}", kb.local_name_of(ctor));
        let case_label = kb.derived_label(c.job.sort, &case_label);
        let rid = kb.assert_rule_debruijn_with_nodes(
            head,
            goals,
            ClauseKind::Rule,
            c.job.domain,
            None,
            ClauseLabel::Derived(case_label),
        );
        kb.set_rule_head_span(rid, c.job.span);
    }
}

/// What `check`'s waiting clause is spelled with (077 S3b): `nonvar`, and the marker that hands
/// the cases the dictionary — both registered by the bootstrap.
struct WaitSyms {
    nonvar: Symbol,
    within: Symbol,
    /// `apply_check_open`, where it is registered: what a waiting clause that reaches its cases
    /// through the provider writes.
    apply_check_open: Option<Symbol>,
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
            apply_check_open: kb.try_resolve_symbol(crate::kb::typing::APPLY_CHECK_OPEN_GOAL),
        }
    }
}

/// The builtin `check`'s waiting clause asks first (`kernel-language.md` §8.3: a clause that asks
/// `nonvar` of an unbound variable of its caller does not run while it is unbound).
const NONVAR_GOAL: &str = "anthill.reflect.nonvar";

/// Proposal 077 §9, S3b — emit `entry`'s `check`, the ONE WAITING CLAUSE in front of its cases:
/// `check(?x, ?rest, ?open) :- nonvar(?x), checkCase(?x, ?rest, ?open)`. It does not run while `?x` is unbound, so `check`
/// waits where `fill` generates, by the ordinary semantics of a rule (§8.3), and each case waits
/// on its own open part through its fields' `check`.
///
/// WHERE THE CASES READ THE PROVIDER (`through_the_provider`), the clause reads it too and reaches
/// them through it, as a goal at `check` does: `check(?x, ?rest, ?open) :- nonvar(?x),
/// find_dictionary(SortDomain, SortDomain, ?x, out: ?self), apply_check_open(?self, ?x, ?rest,
/// ?open)`. `?x` has a value there, so the dispatch runs the cases, each of their reads handed what the load laid out
/// for it (`resolve`'s `routed_member_goal`; 077 S4 step 5). Until that step the clause handed
/// `?self` whole to every read of the cases, in the marker below: right for a case's own read,
/// and wrong for the read a case's call of a typed rule of its sort takes, which is at a
/// parameter (`docs/design/077-s4-plan.md` §10.3).
///
/// WHERE NO CASE READS IT, the case goal rides in the marker a citation's dictionaries ride
/// (`__within_requirements`), handed nothing: `__within_requirements(checkCase(?x, ?rest, ?open),
/// checkCase)`.
/// IN THE MARKER, as a routed goal is: the rule sweep does not type a clause that holds one
/// (`typing::rules::type_rule_bodies`). The clause is the kernel's, and its `?x` is at the type the
/// dispatch names, which no typing of the clause could fix: read as a written goal, `checkCase(?x)`
/// at a sort whose type parameters no field reads (`Host[A, B]`, `entity host`) is a goal over
/// facts at an open type, which §8.13 refuses. MEASURED with the plain goal where the cases read
/// no dictionary ([G] in `docs/measurements/077-s3b/s3b1-backouts.py`): 49 rows of wi_tests in 22
/// files fail, 45 refused so, two panicking on a sort the loader had refused (WI-954), two
/// comparing load errors; and `wi_v69ps_s3b_check_member_test`'s row at a parameter no field reads.
fn emit_check_wait(
    kb: &mut KnowledgeBase,
    wait: &WaitSyms,
    reads: Option<&ReadSyms>,
    rules: crate::kb::CheckRules,
    domain: Symbol,
    span: Option<crate::span::SourceSpan>,
    through_the_provider: bool,
) {
    let cases = rules.cases;
    let x = fresh_global(kb, "x");
    // Its two lists are handed to the cases as they are (proposal 077.1).
    let columns = [x, fresh_global(kb, "rest"), fresh_global(kb, "open")];
    let mut body = vec![pos_fn(kb, wait.nonvar, &[x])];
    if through_the_provider {
        let reads = reads.expect("cases that read a dictionary are derived only where its read resolves");
        let apply_check = wait
            .apply_check_open
            .expect("cases that read a dictionary are derived only where `apply_check_open` is registered");
        let self_var = fresh_global(kb, "self");
        body.push(dictionary_read_with(kb, reads, x, self_var));
        let [x, rest, open] = columns;
        body.push(pos_fn(kb, apply_check, &[self_var, x, rest, open]));
    } else {
        let case_goal = pos_fn(kb, cases, &columns);
        let relation = kb.alloc(Term::Ref(cases));
        body.push(pos_fn(kb, wait.within, &[case_goal, relation]));
    }
    let head = pos_fn(kb, rules.check, &columns);
    let body_nodes = kb.term_body_to_nodes(&body);
    // Labeled by the relation it is the one clause of (`<Sort>.__check`).
    let rid = kb.assert_rule_debruijn_with_nodes(
        head,
        body_nodes,
        ClauseKind::Rule,
        domain,
        None,
        ClauseLabel::Derived(rules.check),
    );
    if let Some(span) = span {
        kb.set_rule_head_span(rid, span);
    }
}

/// `find_dictionary(SortDomain, SortDomain, witness, out: out)` — a `check`'s waiting clause's
/// read of its own `SortDomain` dictionary.
fn dictionary_read_with(kb: &mut KnowledgeBase, reads: &ReadSyms, witness: TermId, out: TermId) -> TermId {
    let spec_ref = kb.alloc(Term::Ref(reads.spec));
    kb.alloc(Term::Fn {
        functor: reads.find_dictionary,
        pos_args: SmallVec::from_slice(&[spec_ref, spec_ref, witness]),
        named_args: SmallVec::from_slice(&[(reads.out_label, out)]),
    })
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

/// Proposal 077 §9, S3b, decision (A) (decided with the user 2026-12-10: of the two buttons of
/// the question "At a hand-written domain, which `check`?", the answer was "Derived from its
/// fill") — a WRITTEN domain's `check`, where its block writes none, and since 077 S4 step 5 the
/// `check` of a domain the load makes too (user, 2026-12-24, of the two ways a `check` was made:
/// "We need to remove one"): each clause of `fill` is copied into a case of
/// `check` with the same head, and its `fill` goals are made `check` goals — its own recursion a
/// call of `check`, a condition's `SortDomainFill[T = …].fill` that condition's `.check`, and a rule
/// `fill` reaches that reaches `fill` back is copied the same way under a name of its own. So
/// `check` and `fill` agree on every value: a written domain that lists fewer values than its type
/// has (`fill(red)`, `fill(green)` at a `Colour` of three) checks `blue` false, as a column typed
/// there answers no `blue`. A goal of another relation is kept as written, so where one binds a part
/// of the value, the copy binds it too.
///
/// The cases are typed by the typer as the clauses they copy are, and a conditional block's are
/// lowered with them (`typing::block_members`); the waiting clause is emitted by the caller
/// (unconditional) or once the cases are lowered ([`emit_written_check_waits`]).
fn derive_written_check(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    rules: crate::kb::DomainRules,
    check: crate::kb::CheckRules,
    own: Option<TermId>,
    parts: Option<&Parts>,
) {
    let mut renames: HashMap<Symbol, Symbol> = HashMap::new();
    renames.insert(kb.canonical_sym(rules.fill), check.check);
    let mut copies: Vec<(Symbol, Symbol)> = vec![(rules.fill, check.cases)];
    for r in rules_reaching(kb, rules.fill) {
        // Printed as the rule it copies is.
        let shown = kb.local_name_of(r).to_string();
        let twin = internal_symbol(kb, sort, &format!("__check_{shown}"), &shown);
        kb.record_domain_check_twin(twin, sort);
        renames.insert(kb.canonical_sym(r), twin);
        copies.push((r, twin));
    }
    let member = MemberRename::resolve(kb);
    let copied = Copied { renames, member, check: check.check, own, lists: true };
    let mut n = 0;
    for (from, to) in copies {
        for rid in kb.rules_by_functor(from) {
            n += 1;
            // A case of a domain the load makes is labeled by its constructor, as its `fill`
            // clause is (`<Sort>.check-<ctor>`, WI-20261121-G8E02); a written domain's by its
            // place among the copies.
            let constructor = (rules.written_in == crate::kb::WrittenIn::Made)
                .then(|| head_constructor(kb, rid))
                .flatten();
            let label = match constructor {
                Some(ctor) => format!("check-{}", kb.local_name_of(ctor)),
                None => format!("check-{n}"),
            };
            copy_clause(kb, rid, to, &copied, parts, sort, &label);
        }
    }
}

/// The constructor clause `rid`'s head matches its one argument against, where it is one.
fn head_constructor(kb: &KnowledgeBase, rid: crate::kb::RuleId) -> Option<Symbol> {
    let head = kb.rule_head_value(rid).clone();
    let argument = head.pos_arg(kb, 0)?.to_value();
    match argument.head(kb) {
        ViewHead::Ident(s) | ViewHead::Functor { functor: s, .. } => Some(s),
        _ => None,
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
/// stands in front of it ([`crate::kb::DomainRules::cases`]), and each call of it the block's rules
/// write — its own recursion, a helper's, `fill`'s — is made a call of the waiting clause
/// `check_rel`, so an unbound part waits there too. Rewritten in place: the block's rules are its
/// own, and no name outside the block reaches them (kernel-language §8.7). A conditional block's
/// calls are read through its dictionary after this, as calls of its own member
/// (`typing::block_members`, `Lowered::Own`).
fn wait_in_written_check(
    kb: &mut KnowledgeBase,
    fill: Symbol,
    of_check: crate::kb::CheckRules,
    own: Option<TermId>,
) {
    let check_rel = of_check.check;
    let written = kb.canonical_sym(of_check.cases);
    let graph = call_graph(kb, &[fill, written]);
    let mut callers: Vec<Symbol> = graph
        .iter()
        .filter(|(_, callees)| callees.contains(&written))
        .map(|(&r, _)| r)
        .collect();
    callers.sort_by_key(|s| s.to_bits());
    let copied = Copied {
        renames: HashMap::from([(written, check_rel)]),
        member: MemberRename::NONE,
        check: check_rel,
        own,
        lists: false,
    };
    for r in callers {
        for rid in kb.rules_by_functor(r) {
            let body: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
            let renamed: Vec<_> = body.iter().map(|n| rename_goals(kb, n, &copied)).collect();
            if renamed.iter().zip(&body).any(|(a, b)| !std::rc::Rc::ptr_eq(a, b)) {
                kb.set_rule_body_nodes(rid, renamed);
            }
        }
    }
}

/// What a copied clause's goal of `SortDomainFill.fill` becomes: `SortDomain.check`, where the
/// goal is `SortDomainFill`'s — at a `SortDomainFill` bracket, or at a requirement, with none.
#[derive(Clone, Copy)]
struct MemberRename {
    fill: Option<Symbol>,
    check: Option<Symbol>,
    /// `SortDomainFill`, the spec a `fill` goal's type parameter list names (proposal 077.1).
    fill_spec: Option<Symbol>,
    /// `SortDomain`, which the copy's `check` goal names in its place.
    check_spec: Option<Symbol>,
}

impl MemberRename {
    /// Renames no member: a block's own `check` keeps the goals it writes.
    const NONE: MemberRename = MemberRename { fill: None, check: None, fill_spec: None, check_spec: None };

    fn resolve(kb: &mut KnowledgeBase) -> Self {
        MemberRename {
            fill: kb
                .try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_FILL)
                .map(|f| kb.canonical_sym(f)),
            check: kb.try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_CHECK),
            fill_spec: kb
                .try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_FILL_SPEC)
                .map(|s| kb.canonical_sort_sym(s)),
            check_spec: kb.try_resolve_symbol(crate::kb::typing::SORT_DOMAIN_SPEC),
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
                .is_some_and(|h| Some(kb.canonical_sort_sym(h)) == self.fill_spec),
        };
        at_sort_domain.then_some(self.check).flatten()
    }

    /// The type parameter list of a copied `fill` goal, `SortDomainFill[T = X]`, as its `check`
    /// goal writes it: `SortDomain[T = X]`, the same arguments under the other spec (proposal
    /// 077.1 §7: "`SortDomain[X].check(?v, [], ?)` for each goal `SortDomainFill[X].fill(?v)`").
    fn check_recv(&self, kb: &mut KnowledgeBase, recv: &crate::eval::value::Value) -> crate::eval::value::Value {
        let check_spec = self.check_spec.expect("a `fill` goal was renamed, so both specs resolve");
        let t = crate::kb::node_occurrence::value_to_term(kb, recv)
            .expect("the type parameter list of a `fill` goal is a term");
        // Each of the two specs has the one type parameter, `T`: the argument is kept, under
        // the key of `SortDomain`'s own `T` (a key is a symbol of its spec, not a short name).
        let key = crate::kb::typing::spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(check_spec))
            .expect("`SortDomain` has the one type parameter");
        match kb.get_term(t).clone() {
            Term::Fn { pos_args, named_args, .. } => {
                assert!(
                    named_args.len() <= 1,
                    "a `SortDomainFill` goal names its one type parameter"
                );
                let named_args = named_args.iter().map(|&(_, arg)| (key, arg)).collect();
                crate::eval::value::Value::term(kb.alloc(Term::Fn {
                    functor: check_spec,
                    pos_args,
                    named_args,
                }))
            }
            _ => crate::eval::value::Value::term(kb.alloc(Term::Ref(check_spec))),
        }
    }
}

/// How the goals of a clause are written over: in a copy of a `fill` clause, or of a rule it
/// reaches ([`derive_written_check`]), and in a block that writes its `check`
/// ([`wait_in_written_check`]).
struct Copied {
    renames: HashMap<Symbol, Symbol>,
    member: MemberRename,
    /// The sort's `check`, the waiting relation.
    check: Symbol,
    /// The sort's type, where it has no type parameter ([`own_check_at`]): a call of its `check`
    /// is written as the goal `SortDomain[own].check(…)`.
    own: Option<TermId>,
    /// The renamed goals are `fill` goals, with no lists, and get them ([`thread_lists`]).
    lists: bool,
}

/// Proposal 077.1 — THE GOAL gives the task of a part with no value, for it holds the part's
/// `SortDomain`, so a block's call of its own `check` goes through a provider and not to the
/// relation by its name. At a sort with no type parameter that is the provider of the sort's type,
/// which the load builds for a goal at the type; at one with a parameter, the block's own
/// dictionary (`typing::block_members`, `Lowered::Own`), and `None` here.
fn own_check_at(kb: &mut KnowledgeBase, sort: Symbol, params: &[DomainParam]) -> Option<TermId> {
    params.is_empty().then(|| kb.make_sort_ref(sort))
}

impl Copied {
    /// Is `node` a goal this derivation renamed, which has no lists yet?
    fn takes_lists(&self, kb: &KnowledgeBase, node: &crate::kb::node_occurrence::NodeOccurrence) -> bool {
        let Some(crate::kb::node_occurrence::Expr::Apply { functor, pos_args, .. }) = node.as_expr() else {
            return false;
        };
        let functor = kb.canonical_sym(*functor);
        let is_check = functor == kb.canonical_sym(self.check)
            || self.member.check.is_some_and(|check| functor == kb.canonical_sym(check));
        match is_check {
            true => pos_args.len() == 1,
            false => self.renames.values().any(|&twin| kb.canonical_sym(twin) == functor),
        }
    }

    /// Does `node`, or a goal joined in it by `&` or `|`, take the lists?
    fn takes_lists_in(&self, kb: &KnowledgeBase, node: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>) -> bool {
        match joined_goals(kb, node) {
            Some((_, left, right)) => self.takes_lists_in(kb, &left) || self.takes_lists_in(kb, &right),
            None => self.takes_lists(kb, node),
        }
    }
}

/// How two goals are joined.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Joined {
    And,
    Or,
}

/// The two goals of `a & b` or `a | b`.
fn joined_goals(
    kb: &KnowledgeBase,
    node: &crate::kb::node_occurrence::NodeOccurrence,
) -> Option<(
    Joined,
    std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
)> {
    let Some(crate::kb::node_occurrence::Expr::Apply { functor, pos_args, .. }) = node.as_expr() else {
        return None;
    };
    let [left, right] = pos_args.as_slice() else { return None };
    let joined = if kb.is_goal_conjunction(*functor, 2) {
        Joined::And
    } else if kb.is_goal_connective(*functor, 2)
        || kb.builtin_of(*functor) == Some(crate::kb::resolve::BuiltinTag::PushChoice)
    {
        Joined::Or
    } else {
        return None;
    };
    Some((joined, std::rc::Rc::clone(left), std::rc::Rc::clone(right)))
}

/// Proposal 077.1 — the `check` goals among `goals`, which are proved together, handed the lists:
/// the first gives `open`, the last takes `rest`, and each takes what the one behind it gives. The
/// first is the goal of the first of `fields`, the variables of the clause's head, whatever the
/// order the goals run in: a `fill` the load makes asks a recursive field first. So `open` has the
/// parts in the order of the fields, and nothing appends:
///
/// ```text
/// rule check(cons(?h, ?t), ?rest, ?open) :- SortDomain[T].check(?h, ?o, ?open), SortDomain[List[T]].check(?t, ?rest, ?o)
/// ```
///
/// Each side of `|` gives the same list, by itself. A `check` in a goal that proves nothing to the
/// clause but its truth — under `not`, in a quantifier — lists nothing: `check(?v, [], ?)`.
fn thread_lists(
    kb: &mut KnowledgeBase,
    goals: &[std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>],
    copied: &Copied,
    fields: &[VarId],
    rest: TermId,
    open: TermId,
) -> Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> {
    if !copied.lists {
        return goals.to_vec();
    }
    let mut out: Vec<_> = goals.iter().map(std::rc::Rc::clone).collect();
    let mut taking: Vec<usize> = Vec::new();
    for (i, goal) in goals.iter().enumerate() {
        match copied.takes_lists_in(kb, goal) {
            true => taking.push(i),
            false => out[i] = test_only(kb, goal, copied),
        }
    }
    // A goal of no variable of the head keeps its place among those, behind the fields'.
    taking.sort_by_key(|&i| {
        let mut vars = Vec::new();
        let mut seen = HashSet::new();
        crate::kb::node_occurrence::collect_occurrence_global_vars_ordered(kb, &goals[i], &mut vars, &mut seen);
        fields.iter().position(|f| vars.contains(f)).unwrap_or(fields.len())
    });
    let mut gives = open;
    for (n, &i) in taking.iter().enumerate() {
        let behind = if n + 1 == taking.len() { rest } else { fresh_global(kb, "open") };
        out[i] = with_lists(kb, &goals[i], copied, fields, behind, gives);
        gives = behind;
    }
    out
}

/// `goal`, which takes the lists ([`Copied::takes_lists_in`]), handed them.
fn with_lists(
    kb: &mut KnowledgeBase,
    goal: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    copied: &Copied,
    fields: &[VarId],
    rest: TermId,
    open: TermId,
) -> std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence> {
    match joined_goals(kb, goal) {
        Some((Joined::And, left, right)) => {
            let sides = thread_lists(kb, &[left, right], copied, fields, rest, open);
            crate::kb::simp_rewrite::reassemble(goal, &sides)
        }
        Some((Joined::Or, left, right)) => {
            let sides: Vec<_> = [left, right]
                .iter()
                .map(|side| {
                    if copied.takes_lists_in(kb, side) {
                        return with_lists(kb, side, copied, fields, rest, open);
                    }
                    let side = test_only(kb, side, copied);
                    let same = kernel_goal(kb, "anthill.kernel.unify", [open, rest], goal);
                    joined_by_and(kb, side, same, goal)
                })
                .collect();
            crate::kb::simp_rewrite::reassemble(goal, &sides)
        }
        None => with_columns(kb, goal, rest, open),
    }
}

/// `goal` with each `check` in it, at any depth, one that lists nothing.
fn test_only(
    kb: &mut KnowledgeBase,
    goal: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    copied: &Copied,
) -> std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence> {
    let Some(expr) = goal.as_expr() else {
        return std::rc::Rc::clone(goal);
    };
    let mut children = Vec::new();
    crate::kb::node_occurrence::for_each_child(expr, |c| children.push(std::rc::Rc::clone(c)));
    let tested: Vec<_> = children.iter().map(|c| test_only(kb, c, copied)).collect();
    let goal = match tested.iter().zip(&children).all(|(a, b)| std::rc::Rc::ptr_eq(a, b)) {
        true => std::rc::Rc::clone(goal),
        false => crate::kb::simp_rewrite::reassemble(goal, &tested),
    };
    if !copied.takes_lists(kb, &goal) {
        return goal;
    }
    let nil = kb.resolve_symbol("anthill.prelude.List.nil");
    let nil = kb.alloc(Term::Ref(nil));
    let open = fresh_global(kb, "open");
    with_columns(kb, &goal, nil, open)
}

/// The call `goal` with `rest` and `open` as its last two arguments.
fn with_columns(
    kb: &mut KnowledgeBase,
    goal: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    rest: TermId,
    open: TermId,
) -> std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence> {
    use crate::kb::node_occurrence::Expr;
    let Some(Expr::Apply { recv_type, functor, pos_args, named_args, type_args }) = goal.as_expr() else {
        unreachable!("a `check` goal is an application");
    };
    let mut pos_args = pos_args.clone();
    for list in [rest, open] {
        pos_args.push(crate::kb::node_occurrence::materialize_at(kb, list, goal.span));
    }
    goal.rebuilt_expr(Expr::Apply {
        recv_type: recv_type.clone(),
        functor: *functor,
        pos_args,
        named_args: named_args.clone(),
        type_args: type_args.clone(),
    })
}

/// A goal of the kernel's relation `qn`, at the place of `at`.
fn kernel_goal(
    kb: &mut KnowledgeBase,
    qn: &str,
    args: [TermId; 2],
    at: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
) -> std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence> {
    let functor = kb.resolve_symbol(qn);
    let goal = pos_fn(kb, functor, &args);
    crate::kb::node_occurrence::materialize_at(kb, goal, at.span)
}

/// `left & right`.
fn joined_by_and(
    kb: &mut KnowledgeBase,
    left: std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    right: std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    at: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
) -> std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence> {
    let and = kb.resolve_symbol("anthill.kernel.push_and");
    at.rebuilt_expr(crate::kb::node_occurrence::Expr::Apply {
        recv_type: None,
        functor: and,
        pos_args: vec![left, right],
        named_args: Vec::new(),
        type_args: Vec::new(),
    })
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
    copied: &Copied,
    parts: Option<&Parts>,
    sort: Symbol,
    label: &str,
) {
    let arity = kb.rule_arity(rid) as usize;
    // A slot that holds a TYPE PARAMETER's canonical variable keeps it: a clause whose typed
    // column names the parameter (`rule fill(?x: Box[T]) :- …`) holds the parameter at a slot of
    // its frame, and a goal's bracket there names the slot (`SortDomainFill[T = T].fill(?v)`). The
    // typer reads that bracket as the provision's condition by the variable the slot holds
    // (`typing::block_members`), so a fresh one in its place left the copy's `check` goal read by
    // nothing. MEASURED 2026-12-24, before: `provides SortDomain[T = V[E = E]] :- SortDomain[T =
    // E] where rule fill(?x: V[E = E]) :- ?x <=> v(?i), SortDomainFill[T = E].fill(?i) end` was
    // refused at load, at the copy, "a sort's type bracket on `…SortDomain.check` in a rule body
    // is not read", where the same rule with no type on `?x` loaded.
    let held: Vec<VarId> = kb.rule_globals(rid).to_vec();
    let fresh: Vec<VarId> = (0..arity)
        .map(|i| {
            let parameter = held
                .len()
                .checked_sub(1 + i)
                .map(|p| held[p])
                .filter(|v| kb.type_param_of_canonical_var(*v).is_some());
            parameter.unwrap_or_else(|| {
                let name = kb.intern(&format!("c{i}"));
                kb.fresh_var(name)
            })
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
    let mut pos_args: SmallVec<[TermId; 4]> = (0..pos_arity)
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
    let body: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let mut body: Vec<std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>> =
        body.iter().map(|n| crate::kb::node_occurrence::open_debruijn_node(kb, n, &fresh)).collect();
    if let Some((parts, value)) = parts.and_then(|p| Some((p, p.value_of(kb, rid, &fresh)?))) {
        let span = kb.rule_head_span(rid).unwrap_or_else(crate::kb::node_occurrence::empty_span);
        body = parts.given_goals(kb, value, body, span);
    }
    let mut body: Vec<_> = body.iter().map(|n| rename_goals(kb, n, copied)).collect();
    // The two lists (proposal 077.1): the head takes them last, and the body's `check` goals
    // hand them on. One variable where the body has none: `check(red, ?rest, ?rest)`.
    let rest = fresh_global(kb, "rest");
    let open = match body.iter().any(|goal| copied.takes_lists_in(kb, goal)) {
        true => fresh_global(kb, "open"),
        false => rest,
    };
    // The order of the head's variables, which is that of the constructor's fields.
    let mut fields: Vec<VarId> = Vec::new();
    for arg in &pos_args {
        fields.extend(kb.collect_vars(arg));
    }
    body = thread_lists(kb, &body, copied, &fields, rest, open);
    pos_args.extend([rest, open]);
    let new_head = kb.alloc(Term::Fn {
        functor: to,
        pos_args: pos_args.into_iter().collect(),
        named_args: named_args.into_iter().collect(),
    });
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
    let label = kb.derived_label(sort, label);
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
    kb: &mut KnowledgeBase,
    node: &std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence>,
    copied: &Copied,
) -> std::rc::Rc<crate::kb::node_occurrence::NodeOccurrence> {
    use crate::kb::node_occurrence::Expr;
    let Some(expr) = node.as_expr() else {
        return std::rc::Rc::clone(node);
    };
    let mut children = Vec::new();
    crate::kb::node_occurrence::for_each_child(expr, |c| children.push(std::rc::Rc::clone(c)));
    let renamed: Vec<_> = children.iter().map(|c| rename_goals(kb, c, copied)).collect();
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
    let member = copied.member;
    let renamed = copied.renames.get(&kb.canonical_sym(*functor)).copied();
    // A `fill` goal of `SortDomainFill` becomes the `check` goal of `SortDomain`, its type
    // parameter list under the other spec.
    let of_member = match renamed {
        Some(_) => None,
        None => member.target(kb, *functor, recv_type.as_ref()),
    };
    let (recv_type, pos_args, named_args, type_args) =
        (recv_type.clone(), pos_args.clone(), named_args.clone(), type_args.clone());
    let recv_type = match (of_member, recv_type) {
        (Some(_), Some(recv)) => Some(member.check_recv(kb, &recv)),
        (_, recv) => recv,
    };
    if let (true, Some(own)) = (renamed == Some(copied.check), copied.own) {
        return crate::kb::typing::written_check_goal(kb, own, pos_args, &node)
            .expect("a sort has a `check` only where `SortDomain` is declared");
    }
    match renamed.or(of_member) {
        Some(to) => node.rebuilt_expr(Expr::Apply {
            recv_type,
            functor: to,
            pos_args,
            named_args,
            type_args,
        }),
        None => node,
    }
}

/// Proposal 077 S3b — the waiting clause of each domain with a condition, WRITTEN or made by
/// the load (077 S4 step 5), in front of its cases: copied from its `fill`
/// ([`derive_written_check`]), or the block's own `check` ([`wait_in_written_check`]). Emitted
/// once the typer has lowered the cases' goals through the block's dictionary
/// (`typing::block_members`), since it hands the cases that dictionary, one slot per read the
/// lowering gave them. Idempotent: a `check` with a clause is left as it is, so a sealed load's is
/// not emitted again; a domain with no condition has its clause from [`run`].
pub(crate) fn emit_written_check_waits(kb: &mut KnowledgeBase) {
    // Every sort whose domain rules answer.
    let mut todo: Vec<(Symbol, Symbol, crate::kb::CheckRules)> = kb
        .sorts_whose_domain_rules_answer()
        .into_iter()
        .filter_map(|(sort, _)| {
            let rules = kb.domain_rules(sort)?;
            Some((sort, rules.fill, rules.check?))
        })
        .filter(|(_, _, rules)| kb.rules_by_functor(rules.check).is_empty())
        .collect();
    if todo.is_empty() {
        return;
    }
    todo.sort_by_key(|(_, _, rules)| rules.check.to_bits());
    // A domain's `check` was derived, so the drain resolved these (`run`).
    let syms = ClauseSyms::resolve(kb).expect("a derived `check` was built where `apply_domain` is registered");
    let wait = WaitSyms::resolve(kb);
    for (sort, fill, rules) in todo {
        // A provision with a condition: its cases are reached through the provider, which hands
        // each of their reads what the load lays out for it — a read the routing gives a case
        // after this pass among them (a case's call of a typed rule of its sort). And one with no
        // condition whose case calls the sort's `check`, which it reads its dictionary for.
        let through_the_provider =
            domain_layout(kb, sort, DomainMember::Check).is_some_and(|layout| !layout.conditions.is_empty())
                || kb
                    .rules_by_functor(rules.cases)
                    .into_iter()
                    .any(|case| crate::kb::typing::reads_its_own_dictionary(kb, case));
        // At the place of the cases it stands in front of. A case is a copy of a `fill` clause,
        // made before the typer ran, so it stays where the load refused the clause it copies
        // (MEASURED: `wi_v69ps_provision_rule_members_test`'s refused `Pair` block). A written
        // domain has a `fill` clause, or its block is refused (`Loader::block_refusal`), and a
        // made one has a clause for each constructor, so a `check` with no case to wait in front
        // of, where `fill` has clauses, is a fault of the derivation: loud. A `fill` with no
        // clause has no value, and nothing waits in front of no case.
        let Some(first) = kb.rules_by_functor(rules.cases).first().copied() else {
            assert!(
                kb.rules_by_functor(fill).is_empty(),
                "077 S3b: the domain whose `check` is `{}` has no case, and its `fill` has clauses",
                kb.qualified_name_of(rules.check),
            );
            continue;
        };
        let domain = kb.rule_domain(first);
        let span = kb.rule_head_span(first);
        emit_check_wait(kb, &wait, syms.reads.as_ref(), rules, domain, span, through_the_provider);
    }
}

#[cfg(test)]
mod layout_cache_tests {
    use super::{DomainLayout, DomainLayoutCache, DomainMember, NamesRead};
    use crate::intern::Symbol;

    /// THE NAME TABLE'S HALF OF THE CACHE ([`DomainLayoutCache`]): a row is read under the
    /// counts it was kept at and under no others, one count at a time.
    ///
    /// Fails when `DomainLayoutCache::read_under` compares nothing (back-out [S] of
    /// `wi_v69ps_s4_layout_cache_test`): each of the three reads under other counts gets the row.
    /// No program is known to reach this through a load: with the counts not compared, every
    /// other test of the back-outs passes, because a load forgets the rows with the requirement
    /// chains. A read of a layout between a load's first change of the name table and its first
    /// forgetting is not known, and is not ruled out; the counts are for it. So it is driven here.
    #[test]
    fn a_row_is_read_only_under_the_names_it_was_kept_at() {
        let key = (Symbol::from_raw(7), DomainMember::Fill);
        let layout = DomainLayout { params: Vec::new(), conditions: Vec::new(), condition_members: Vec::new(), sub_offset: 3 };
        let at = NamesRead { canonical_moves: 4, registered: 20, published: 19 };
        let moved = [
            NamesRead { canonical_moves: 5, ..at },
            NamesRead { registered: 21, ..at },
            NamesRead { published: 20, ..at },
        ];
        for other in moved {
            let mut cache = DomainLayoutCache::default();
            cache.keep(at, key, layout.clone());
            assert_eq!(cache.kept(at, key), Some(layout.clone()), "THE CONTROL: kept, and read at the same counts");
            assert_eq!(cache.kept(other, key), None, "read under {other:?}, kept at {at:?}");
            assert_eq!(cache.kept(at, key), None, "and forgotten there: not found again at the old counts");
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::eval::Value;
    use crate::kb::resolve::ResolveConfig;
    use crate::kb::{KnowledgeBase, TypedQuery};

    const PROGRAM: &str = "namespace s3b1u\n  import anthill.prelude.{Int64, List}\n  \
                           import anthill.reflect.{SortDomain}\n  \
                           rule chkL(?x) :- SortDomain[T = List[T = Int64]].check(?x, [], ?)\nend\n";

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

    const BOUND: &str = "namespace s3b1v\n  import anthill.prelude.{Bool}\n  import anthill.reflect.{SortDomain, SortDomainFill}\n  sort Pal\n    \
                         entity pr(v: Bool)\n    provides SortDomainFill[Pal] where\n      rule fill(pr(?v: Bool)) :- true\n    end\n  end\n  \
                         rule chkP(?x) :- SortDomain[T = Pal].check(?x, [], ?)\nend\n";

    /// 077 S3b — A COPIED CASE OF A CLAUSE THAT WRITES A BOUND (`copy_clause`) tests the part that
    /// has it: `pr(v: 5)`, a value no typing reached, is refuted. FAILS under [A] of
    /// `docs/measurements/077-s3b/s3b1-backouts.py` (no case: `pr(v: true)` is refuted). Until
    /// WI-20261221-KRBX3 the bound stood on the whole value, `fill(?x: Pal)`, which is refused now.
    #[test]
    fn a_copied_case_keeps_its_clauses_bound() {
        let mut kb = crate::kb::test_support::load_stdlib(Some(BOUND));
        assert_eq!(untyped_counts(&mut kb, "s3b1v.chkP(s3b1v.Pal.pr(v: true))"), (1, 1));
        assert_eq!(untyped_counts(&mut kb, "s3b1v.chkP(s3b1v.Pal.pr(v: 5))"), (0, 0), "`5` is no `Bool`");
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
