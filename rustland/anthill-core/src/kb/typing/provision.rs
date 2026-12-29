//! Reading provisions: carrier parameters and bindings, provisions of a spec, and
//! spec-operation suppliers per carrier.

use super::*;

/// WI-450 — the concrete SORT the spec's carrier param (its first type parameter)
/// is bound to in a provision's `spec_view` (`Combiner[T = Tag]` ⇒ `Tag`), or
/// `None` for a bare / carrier-less provision or a non-sort binding. Used by witness
/// coherence to tell a WITNESS (carrier ≠ provider sort) from a fact / self-provider
/// (carrier IS the provider).
///
/// WI-856 — "sort" here means SORT-LIKE: a SORT, or a FREE-STANDING entity, which is
/// its own type ([`KnowledgeBase::is_free_standing_entity`] — the same pair
/// [`check_bare_ref`] uses to decide that a bare name DENOTES A TYPE). So
/// `sort W provides PartialEq[T = binding]` over a namespace-level `entity binding(…)`
/// is a bona-fide witness. Reading only `SymbolKind::Sort` made this answer `None`,
/// and the caller then read the provision as a SELF-provider keyed on `W` — the
/// witness's `eq` was filed under the witness instead of the carrier and silently
/// never dispatched, with the load clean. Measured: 0 → 1 solution on the witness arm
/// of the WI-856 test pair.
///
/// Using that helper rather than a hand-rolled `kind == Entity && !constructor` also
/// makes this set EQUAL BY CONSTRUCTION to the carrier domain the eq index walks:
/// both bottom out in the entity-field-type registry
/// ([`crate::kb::load::eq_dispatch_carrier_domain`] via `eq_derive::composite_sorts`,
/// which is `entity_field_type_functors`). Accepting a carrier here that the index
/// cannot enumerate would recreate the very asymmetry WI-856 exists to close.
///
/// A sort-NESTED entity stays rejected — a variant is not a carrier in its own right
/// (its type is the parent sort), and admitting one would mint a SECOND carrier bucket
/// keying the very same constructor, where a rival `eq` could hide from the
/// per-carrier ambiguity check instead of colliding with it.
pub(super) fn provision_carrier_sort(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    spec_view: &Value,
) -> Option<Symbol> {
    provision_carrier_binding(kb, spec_sort, spec_view).map(|(_, base)| base)
}

/// WI-1076 — WHICH declared type parameter of `spec_sort` is its CARRIER: the first one
/// in declaration order that some declared operation TAKES AS A PARAMETER
/// (`Iterable.iterator(c: C)` ⇒ `C`). `None` when no operation takes any of them, which
/// is a spec with no carrier parameter at all — `Stream`, whose operations receive on
/// `Stream` itself and whose `T` appears only in return and callback types.
///
/// "TAKES" IS WIDER THAN "RECEIVES ON", AND IT IS THE RULE — decided, not shipped as an
/// approximation of something narrower (WI-1077 option (c), user 2026-08-11). Every
/// reader of this predicate should treat its answer as the language's, and the two
/// shapes where the wider reading shows (below) as intended behaviour rather than as a
/// fix someone owes. `docs/kernel-language.md` §5.1 and proposal 058 §3.6 say the same.
///
/// THE PREDICATE IS "RECEIVES ON A PARAMETER", NOT "RECEIVES ON ITSELF", and the
/// difference is a real program. [`spec_is_self_representing`] asks whether ANY
/// operation self-receives, which is the right question for its own callers and the
/// wrong one here: a spec may do BOTH — declare a carrier parameter its operations
/// receive on AND take itself in some other operation (`peek(c: C)` beside
/// `joinTwo(a: Holder, b: Holder)`). Gating on self-representation discarded such a
/// spec's explicit `C = Box` binding, filed its witness's dictionary under the witness
/// instead of the carrier, and refused a program that had loaded — measured on exactly
/// that fixture, which is why the question is asked of the PARAMETER.
///
/// It DOES weaken the positional assumption it replaced — a spec whose carrier parameter
/// is not written first (`sort S { sort Element = ?; sort C = ?; operation f(c: C) }`)
/// now answers `C`, where the old read answered `Element` — but only while no operation
/// takes the earlier parameter. Add `has(c: C, e: Element)` and it answers `Element`
/// again, MEASURED. That is the same gap as the paragraph below, reached from the
/// carrier-parameterized side.
///
/// WHERE THE WIDER READING SHOWS, and it is the rule rather than a defect (WI-1077).
/// "Takes a parameter of type `P`" does not separate a RECEIVER from an ACCEPTED
/// ARGUMENT, so a spec that receives on itself AND accepts its own element reads that
/// element as the carrier and files its provisions there. `Set.insert(s: Set, x: T)` and
/// `Map.put(m: Map, key: K, value: V)` are that shape. No stdlib provision of either
/// exists — `wi1077_accepts_vs_receives_test` supplies the fixture, against a `Feeder`
/// twin that differs ONLY in returning its element instead of taking one and therefore
/// files at the provider.
///
/// NARROWING IT IS NOT AVAILABLE, which is why the decision went the way it did. Eval
/// separates the two with [`provision_binds_param_to_carrier`], which is
/// provision-relative and cannot be asked here without circularity; asking
/// [`spec_is_self_representing`] instead refuses a program that loads (the paragraph
/// above); and a declaration that SAYS which parameter is the carrier — a marker, or a
/// `spec` keyword — is new surface that is not being added. Where the reuse is
/// ACCIDENTAL the repair is the declaration, as the next paragraph describes.
///
/// ONE INSTANCE OF IT WAS NOT A LIMIT BUT A BUG IN THE DECLARATION, and that is the
/// preferred repair wherever it applies. `LogicalStream.pure` read `pure(x: T) ->
/// LogicalStream`, reusing the SORT's parameter for a value it merely lifts. As
/// `pure[A](x: A) -> LogicalStream[A, {}]` the question stops being asked, and
/// `Relation provides LogicalStream` reads its provider. Prefer fixing such a
/// declaration over widening this predicate: it makes the illegal state unrepresentable
/// instead of inferring around it, and the bare return was independently losing the
/// argument's type.
///
/// IT WAS WRONG FROM THE FIRST DAY, not a victim of its vintage. An earlier draft of
/// this note blamed the age — `pure` was written 2026-02-23 and stdlib's first OPERATION
/// type parameter landed 2026-06-10 (WI-424) — but that is not why. A shared LOGICAL
/// VARIABLE says the same thing and needed nothing new: `pure(x: ?A) -> LogicalStream[?A,
/// {}]` type-checks today, and its neighbour `mplus(a: LogicalStream{T = ?A}, b: …)` was
/// written that way IN THE SAME COMMIT. Types are terms and they unify (§4.4), so
/// operation-level polymorphism was always expressible; `pure` simply did not use it.
///
/// THE FAILURE MODE IS THE SAFE ONE, and that is why this predicate was chosen over the
/// stricter [`spec_is_self_representing`], which closes `LogicalStream` and was
/// MEASURED to refuse a program that loads: a spec declaring BOTH a carrier parameter
/// and a self-receiving operation had its explicit `C = Box` binding discarded and the
/// load failed with a `requires Holder[…]` mismatch. Answering "carrier parameter" when
/// the truth is "self-representing" leaves a provision where it already was; answering
/// "self-representing" when the spec HAS a carrier parameter throws a written binding
/// away. Only one of those can break a working program.
///
/// THAT SAFETY ARGUMENT IS ABOUT THE CONSUMERS IT WAS WRITTEN FOR, and WI-20260829-XZMGC
/// added one it does not cover. `subtype_provider_view` uses this answer to decide which
/// composed binding to take OUT of a provider view and replace with the actual's own type
/// — where a wrong answer is not "a provision left where it was" but a WRONG VALUE
/// substituted for a correct one. MEASURED, found by /code-review: with `operation touch(c:
/// Spec, x: P)` this predicate answers `P`, the ACCEPTED ARGUMENT (which is the rule, not a
/// slip — see the paragraphs above), and a `Carrier[T = Int64]` reaching `Spec` through an
/// intermediate was refused at `Spec[P = Int64]` with its whole type compared against
/// `Int64`. That reader therefore does NOT rely on this answer alone: it also requires the
/// composed value to be the intermediate's own self-naming ([`composed_self_reference`]),
/// which a mis-identified element parameter's value is not. A NEW consumer owes the same
/// second gate — this predicate answers "which parameter an operation takes", and that is
/// not by itself "which parameter names the carrier".
///
/// A SPEC OF ONE TYPE-VAR THAT NO OPERATION TAKES, BUT WHOSE TYPE-VAR A PARAMETER'S TYPE
/// MENTIONS, has that type-var here (WI-20261126-8F38F): inside an application (`xs: List[T =
/// T]`), an arrow (`f: (x: T) -> Int64`), a tuple. Read as "takes" alone, `sort Sp { sort T = ?
/// operation count(xs: List[T = T]) -> Int64 = 0 }` had no parameter, so no provision of it was a
/// witness's ([`witness_dispatch_carrier`]) and each was filed at its provider: `W provides Sp[T =
/// Other]` answered `Sp` at `W`, and `W`'s `count(xs: List[T = Other])` was handed a list of `W`s
/// — `Sp.count([w(n: 1)])` answered 7 where nothing provides `Sp` at `W`, and 7 beside `provides
/// Sp[T = W]`, where `W.count` does not fit and the default's 0 runs (MEASURED). For a spec of
/// one type-var the provision's binding of it is where decision 6 of
/// `docs/design/spec-carrier-set.md` reads whose provision it is ([`provision_is_own`]), so the
/// witness criterion and the derivations agree about such a row where its binding is headed by a
/// sort (a binding to a type parameter, `AnyS provides Sp[T = E]`, is no witness to the first and
/// one to the second, as for every spec). The second rung, and
/// [`spec_taken_type_vars`] — what a written provision must bind (decision 3) — keeps "takes".
///
/// ONLY FOR ONE TYPE-VAR, MEASURED. Over several, the first one mentioned is not where decision 6
/// reads ownership: `Pc2 { sort C; sort Element; both2(xs: List[T = Element]) -> C }` made
/// `Element` the parameter, and `Bag provides Pc2[C = Bag, Element = Int64]`, `Bag`'s own, was
/// filed as a witness at `Int64` (`wi_me8wr_receiver_less_default_test`'s refusal moved). NOT
/// FOR A SELF-REPRESENTING SPEC, whose type-vars are read off its provider (decision 8): read
/// here, the standard library's `Stream`, `FiniteStream`, `LogicalStream` and `Option` were filed
/// at their element, WI-1076's defect. A spec no parameter of which mentions its type-var (`Eq`,
/// `NonEq`, `SortDomain`, `Tag { name() -> Int64 }`) still has none. MEASURED with the rung: no
/// standard-library sort moves, and 30 fixture sorts do.
///
/// Keyed and computed on the CANONICAL sort symbol: `operations_of_sort` re-filters on
/// raw symbol equality and answers empty for a twin copy, where the parameter list
/// beside it (`sort_type_params_as_pairs` → `type_param_syms_of`) canonicalizes — so an
/// uncanonicalized read would give one relation two answers depending on which spelling
/// a provision was written with. Memoized on `kb.spec_carrier_param_cache`, since the
/// walk builds an `OperationInfoFull` per declared operation.
pub(super) fn spec_carrier_param(kb: &KnowledgeBase, spec_sort: Symbol) -> Option<Symbol> {
    let canon = kb.canonical_sort_sym(spec_sort);
    if let Some(cached) = kb.spec_carrier_param_cache.borrow().get(&canon) {
        return *cached;
    }
    let infos: Vec<_> = crate::kb::op_requirements::operations_of_sort(kb, canon)
        .iter()
        .filter_map(|&op| lookup_operation_info_full(kb, op))
        .collect();
    // Every type-param VarId any declared operation receives on, in one pass over the
    // operations — the dual of `self_receiver_param_index`, which matches a parameter
    // typed as the SORT where this matches one typed as a PARAMETER of it. A parameter
    // typed at an application of a higher-kinded type-var (`m: M[A]`) takes `M`
    // ([`declared_type_param_head_vid`], WI-20261122-CXR5B's c1): read bare-only, `Monad`
    // took none, and a witness of it was read as its provider's own.
    let received: std::collections::HashSet<VarId> = infos
        .iter()
        .flat_map(|info| info.params.iter().filter_map(|(_, pty)| declared_type_param_head_vid(kb, pty)))
        .collect();
    let pairs = sort_type_params_as_pairs(kb, canon);
    let taken = pairs
        .iter()
        .map(|(s, _)| *s)
        .find(|&p| type_param_global_var(kb, p).is_some_and(|v| received.contains(&v)));
    // The second rung (the paragraphs above): the one type-var, where a parameter's type
    // mentions it.
    let answer = taken.or_else(|| match pairs.as_slice() {
        [(p, _)] if !spec_is_self_representing(kb, canon) => {
            let v = type_param_global_var(kb, *p)?;
            infos
                .iter()
                .flat_map(|info| info.params.iter())
                .any(|(_, pty)| type_mentions_spec_param(kb, pty, &[*p], &[v]))
                .then_some(*p)
        }
        _ => None,
    });
    kb.spec_carrier_param_cache
        .borrow_mut()
        .insert(canon, answer);
    answer
}

/// WI-20261122-CXR5B (decision 3 of `docs/design/spec-carrier-set.md`) — EVERY type-var of
/// `spec_sort` some declared operation takes a value of, in declaration order, each with the
/// first such operation: a parameter typed at the type-var, or at an application it heads
/// (`m: M[A]`, [`declared_type_param_head_vid`]). "Takes a value of" is the PARAMETERS, on
/// purpose: a type-var only a result mentions may be left out of a provision, and the member
/// check then judges whether the member returns every type there. [`spec_carrier_param`] is the
/// first of them where there is one; [`check_provision_names_carrier`] asks a written provision
/// to bind each. A type-var a parameter only MENTIONS (`xs: List[T = T]`) is not taken, though
/// [`spec_carrier_param`] reads it for a spec of one type-var (WI-20261126-8F38F): left out of
/// such a spec's provision, it reads as the provider.
pub(super) fn spec_taken_type_vars(kb: &KnowledgeBase, spec_sort: Symbol) -> SmallVec<[(Symbol, Symbol); 2]> {
    let canon = kb.canonical_sort_sym(spec_sort);
    let mut takers: Vec<(VarId, Symbol)> = Vec::new();
    for &op in crate::kb::op_requirements::operations_of_sort(kb, canon).iter() {
        let Some(info) = lookup_operation_info_full(kb, op) else {
            continue;
        };
        for (_, pty) in &info.params {
            if let Some(v) = declared_type_param_head_vid(kb, pty) {
                if !takers.iter().any(|(w, _)| *w == v) {
                    takers.push((v, op));
                }
            }
        }
    }
    sort_type_params_as_pairs(kb, canon)
        .iter()
        .filter_map(|(s, _)| {
            let v = type_param_global_var(kb, *s)?;
            takers.iter().find(|(w, _)| *w == v).map(|(_, op)| (*s, *op))
        })
        .collect()
}

/// WI-1102 — WHICH type parameter of `spec` the carrier goes in, on a two-rung ladder.
/// ONE owner, because two readers ask it and a disagreement between them is a wrong
/// sentence rather than a missing one (see [`carrier_has_provision_row`], whose verdict
/// picks which of `UnprovidedProvision`'s two sentences is rendered).
///
/// Rung 1 is [`spec_carrier_param`] — the param some declared OPERATION receives on.
/// Rung 2 is a SOLE type parameter, which is that carrier by construction: there is no
/// other slot for a binding to mean. Rung 2 is gated on the spec not being
/// SELF-REPRESENTING (WI-614's [`spec_is_self_representing`], the established reader for
/// exactly that shape) — the OTHER reason rung 1 answers `None`, and the one where the
/// sole parameter is the ELEMENT and not the carrier: reading it as the carrier is
/// WI-1076's measured defect, seven stdlib provisions filed at the type VARIABLE `T`.
/// The two `None`s must be told apart here because only one of them licenses rung 2.
/// MEASURED over stdlib + host bindings: fourteen sorts reach rung 2, and the
/// sole parameter is the carrier in every one — `Eq`, `NonEq`, `Monad`, `DelayMonad`,
/// `BoundedLattice`, `Modify`, `Effect`, `EffectsRuntime`, `Modifiable`, `Option`,
/// `StoredRef`, `Monad.M`, and the two `realization.runtime` dictionaries. Every
/// self-representing stdlib spec (`Stream`, `FiniteStream`, `LogicalStream`) carries a
/// second parameter and so never reached rung 2 anyway; the gate is what keeps a
/// USER-written single-parameter one — `sort C { sort T = ?; operation head(c: C) -> T }`
/// — from being read as though `T` carried the provision.
///
/// A multi-parameter spec with no receiving operation falls through to `None` and is NOT
/// refused: the diagnostic's whole content is "this sort lacks this provision" and there
/// is no non-arbitrary way to say which sort that is.
pub(crate) fn spec_carrier_param_or_sole(kb: &KnowledgeBase, spec_sort: Symbol) -> Option<Symbol> {
    if let Some(p) = spec_carrier_param(kb, spec_sort) {
        return Some(p);
    }
    // Canonical on both reads, as `spec_carrier_param` is internally: an ALIAS symbol of
    // the spec owns no operations and no type params, so an uncanonical ask would find
    // neither a self-receiver nor a sole parameter and answer rung 2 for every spec.
    let canon = kb.canonical_sort_sym(spec_sort);
    if spec_is_self_representing(kb, canon) {
        return None;
    }
    let tps = sort_type_params_as_pairs(kb, canon);
    (tps.len() == 1).then(|| tps[0].0)
}

/// WI-20261005-KSSA4 — does `spec` have a CARRIER PARAMETER: is what provides it the value
/// of one of its parameters, rather than a value of the spec itself?
///
/// The two kinds of sort a `provides` clause can name. `Tagger { sort C = ?; operation
/// probe(x: C) }` receives on its parameter, so `B provides Tagger[C = B]` says `Tagger`'s
/// operations may be used on a `B` — a `B` is the `C` of a `Tagger`, and no value is a
/// `Tagger`. `Stream { operation splitFirst(s: Self) }` receives on itself, so `List
/// provides Stream[T = T, E = {}]` says a `List` IS a `Stream`. Only the second makes the
/// provider's value admissible where the spec is written as a type
/// ([`sort_provides_admissibly`]); the first is asked for by a type parameter under
/// `requires Tagger[C = P]`, or by `Tagger.C` in a signature.
///
/// READ OFF THE DECLARATION where it says, by the two owners of the two shapes: a sort ONE
/// of whose operations receives on the sort itself is its own carrier
/// ([`spec_is_self_representing`] — `Set.insert(s: Self, x: T)` takes its element as well,
/// and is still a `Set`'s); otherwise a parameter some operation takes a value of is the
/// carrier parameter ([`spec_carrier_param`]).
///
/// NEVER OFF THE PROVISIONS (proposal 074 §2, "Which sorts have a dictionary"). Where no
/// operation receives on a parameter, the sort is still over one if it has a parameter and
/// operations in its chain, none receiving on it ([`SortClass::Dictionary`]):
/// `sort Default { sort T = ?  operation default() -> T }` is over `T` whoever provides it.
/// Read off the provisions, as it was until 074 stage 1, a `Default` provided only by a
/// witness at another sort (`Seven provides Default[T = Int64]`) took a `Seven` where a
/// `Default` was written, and the same program with `Int64 provides Default[T = Int64]`
/// took a dictionary.
pub(super) fn spec_has_carrier_param(kb: &KnowledgeBase, spec: Symbol) -> bool {
    spec_over_parameter(kb, spec).is_some()
}

/// The parameter `spec` is a spec OVER, where it is one — [`spec_has_carrier_param`]'s
/// answer, an abstract sort with a dictionary that has a parameter, with the parameter
/// a diagnostic names: the one an operation receives on, else the sort's first. The sort's
/// dictionary is at all its parameters; the one answered is for a message, and for the rule
/// head's member spelling (`?x: Spec.C`), which names the carrier. `None` for a data sort, an
/// abstract sort with values of its own, and one with no parameter (`Main`; `Ticker`, which has
/// a dictionary and no parameter to be over, [`is_parameterless_dictionary_sort`]).
///
/// ONE LADDER, read by the verdict and by the message alike: they were two
/// (`carrier_param_of` added a sole-parameter rung of its own), and where they disagreed
/// a refusal printed an empty parameter name.
pub(crate) fn spec_over_parameter(kb: &KnowledgeBase, spec: Symbol) -> Option<Symbol> {
    let canon = kb.canonical_sort_sym(spec);
    if sort_class(kb, canon) != SortClass::Dictionary {
        return None;
    }
    spec_carrier_param(kb, canon).or_else(|| {
        sort_type_params_as_pairs(kb, canon)
            .first()
            .map(|(p, _)| *p)
    })
}

/// Proposal 074 stage 3 — is `sort` an abstract sort with a dictionary and no parameter
/// ([`SortClass::Dictionary`], no type parameter): `Ticker`, `anthill.prelude.Time`, a
/// program's `Prog`? A value typed at it is its provider, chosen as any provider at one type is
/// — the one provider with no conditions, the default, or one a bracket names — and a module,
/// which nothing provides, is its own: the dictionary of its own bodies.
pub(crate) fn is_parameterless_dictionary_sort(kb: &KnowledgeBase, sort: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(sort);
    kb.type_params_of_sort(canon).is_empty() && sort_class(kb, canon) == SortClass::Dictionary
}

/// WI-20261122-CXR5B — the type-var of `spec` (a spec over a parameter) a value of `provider`
/// stands at: the one a provision of the spec binds to `provider` — its own (decision 6: the
/// provider heads the binding) or a witness's — the first declared where several do; the spec's
/// [`spec_over_parameter`] where none does. What a refusal of a provider's value at the spec
/// tells the author to write (`Sp.A`, `requires Sp[A = P]`): read at the single carrier
/// parameter, `P provides Sp[A = Self, B = Int64]` with `B` declared first was told `Sp.B`.
pub(crate) fn param_a_provider_stands_at(kb: &KnowledgeBase, spec: Symbol, provider: Symbol) -> Option<Symbol> {
    let canon = kb.canonical_sort_sym(spec);
    let type_vars = sort_carrier(kb, canon).type_vars.clone();
    // The provider's own provisions first, then the witnesses': which was filed first decides
    // nothing (found by /code-review).
    let own: Vec<ProvidesRow> = provides_rows_of_provider(kb, provider)
        .filter(|row| kb.canonical_sort_sym(row.spec_base) == canon)
        .collect();
    let rows: Vec<ProvidesRow> = provides_rows_of_spec(kb, canon).collect();
    for row in own.iter().chain(rows.iter()) {
        let view = row.bindings(kb);
        for &tv in &type_vars {
            if binding_named(kb, &view, tv).is_some_and(|b| composed_self_reference(kb, provider, &b)) {
                return Some(tv);
            }
        }
    }
    spec_over_parameter(kb, spec)
}

/// Proposal 074 §2, "Which sorts have a dictionary" — the classes of sort, read off the
/// declaration alone (never off who provides the sort), its secondary entries included
/// (kernel-language §8.2). An ABSTRACT sort is one with no constructors; it has a dictionary
/// where its chain declares an operation and none receives on the sort, and values of its
/// own otherwise.
///
/// A RULE IS AN OPERATION, one that returns a `Relation` (kernel-language §5.3), so the rules
/// that a sort declares are in its dictionary (decided with the user 2026-12-27): a rule in the
/// chain gives the sort a dictionary as an operation in it does ([`chain_declares_a_rule`]).
/// Until then the class read `operation`s alone, and `SortDomain`, whose members are the rules
/// `fill` and `check`, was a sort with no dictionary: `f(red)` loaded for `f(x: SortDomain[T =
/// Colour])`, and `Dictionary.instance[SortDomain[T = Colour]]()` was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SortClass {
    /// A data sort: constructors — an entity, an enum, with or without operations. Its values
    /// are its own; it has no dictionary of its operations, only the dictionary of its own
    /// `requires` and those of the specs it provides.
    Data,
    /// An abstract sort with values of its own by what its declaration says of them
    /// ([`has_values_by_declaration`]): declared opaque (`sort Handle = ?`), one an operation
    /// returns (`unit(x: Int64) -> Self`), or one an operation receives on — its own, or
    /// through a `provides` that binds a spec's parameter to the sort itself (`Stream`,
    /// `Symbol provides PartialEq[T = Symbol]`).
    OwnValues,
    /// An abstract sort nothing in whose chain declares an operation or a rule (`sort KVStore {
    /// sort K = ?  sort V = ? }`, `Main`): it has values of its own, its providers', and a
    /// requirement of it passes nothing at run time — with no operation, nothing could make it
    /// a dictionary (decided with the user 2026-11-14: the existential returns of WI-391…488
    /// type a provider's value so).
    OperationFree,
    /// An abstract sort with a dictionary: its chain declares operations — its own, those its
    /// `requires` and its conversions reach — none receives on the sort itself and none returns
    /// it (`Additive`, `Default`, `Ord`, `Ticker`), or it declares rules (`SortDomain`, a
    /// program's `sort Pick[T] rule pick(?x) end`, `anthill.logic.Classical`). A value typed at
    /// it is its dictionary, its provider.
    Dictionary,
}

/// The class of `sort` ([`SortClass`]).
///
/// Memoized on `kb.sort_class_cache`, against the count of clauses the KB has stored: a class
/// reads the sort's provisions, its `requires`, its operations and its rules, each a stored fact
/// or clause, so a clause stored since — a provision a later load writes, a secondary entry's
/// operation or rule — starts the memo again, and a class asked early in a load is not kept past
/// the clauses the load stores after it. A layer snapshots the memo with the rules it discards.
/// A rule DECLARED with no clause (`rule pick(?x)`) stores none; it is recorded while its sort's
/// body is loaded, and a class asked before that in the same load reads the sort without it, as
/// one asked before the sort's `SortInfo` is stored reads it without its operations.
pub(crate) fn sort_class(kb: &KnowledgeBase, sort: Symbol) -> SortClass {
    let canon = kb.canonical_sort_sym(sort);
    let stored = kb.rules.len();
    {
        let mut memo = kb.sort_class_cache.borrow_mut();
        if memo.0 != stored {
            memo.1.clear();
            memo.0 = stored;
        }
        if let Some(class) = memo.1.get(&canon) {
            return *class;
        }
    }
    let class = if sort_is_data(kb, canon) {
        SortClass::Data
    } else if has_values_by_declaration(kb, canon) {
        SortClass::OwnValues
    } else if !chain_declares_an_operation(kb, canon)
        && !sort_chain_declares_a_rule(kb, canon)
    {
        SortClass::OperationFree
    } else {
        SortClass::Dictionary
    };
    kb.sort_class_cache.borrow_mut().1.insert(canon, class);
    class
}

/// Is the abstract sort `sort` one with values of its own by what its declaration says of
/// them — declared opaque, returned by its operation, or received on (its own operation, its
/// own rule, or a `provides` at itself) — rather than for declaring no operation? A TYPE PARAMETER (`Monad[M[T]]`'s `M`, whose own
/// parameter would make it a spec over one) declares no operation, and is
/// [`SortClass::OperationFree`]: a value typed at it is a value of the type it stands for.
pub(super) fn has_values_by_declaration(kb: &KnowledgeBase, sort: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(sort);
    kb.opaque_sorts.contains(&canon)
        || spec_is_self_representing(kb, canon)
        || a_rule_receives_on_the_sort(kb, canon)
        || provides_at_itself(kb, canon)
        || an_operation_returns_the_sort(kb, canon)
}

/// A RULE IS AN OPERATION (kernel-language §5.3), and A TYPED VARIABLE OF A RULE HEAD COUNTS AS
/// A PARAMETER OF AN OPERATION (decided with the user 2026-12-28) — has a rule of `sort` a
/// variable of its rule head typed at the sort itself (`rule round(?s: Shape) :- false` in `sort
/// Shape`)? The rule receives on the sort, as `operation area(s: Shape)` does
/// ([`spec_is_self_representing`]), so the sort has values of its own: those of the sorts that
/// provide it. A rule with no variable typed at the sort (`rule big(?n) :- ?n = 100`, `rule
/// big(?n: Int64) :- …`, `rule all(?l: List[Shape]) :- …`) receives none, as `operation big() ->
/// Int64` does not, and its sort is a sort with a dictionary.
///
/// THE TYPE AS WRITTEN: a type that the typing of the rule gave an unwritten column
/// (`typing::install_inferred_column_bounds`) is found while the bodies are typed, which is
/// after the class is first asked, and is not read. Such a type is a data sort's, or one with a
/// check of its own ([`KnowledgeBase::is_check_only_bound`]), which a sort that declares a rule
/// has none of. The rules are the sort's own ([`rules_a_sort_declares`]): a rule written outside
/// the sort does not make it an interface type, as an operation written outside does not.
fn a_rule_receives_on_the_sort(kb: &KnowledgeBase, sort: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(sort);
    rules_a_sort_declares(kb, canon).any(|relation| {
        kb.rules_by_functor_iter(relation).any(|rid| {
            kb.rule_type_bounds(rid).iter().any(|(slot, written)| {
                !kb.is_check_only_bound(rid, *slot)
                    && sort_functor_of_view(kb, written).is_some_and(|head| same_sort_canonical(kb, head, canon))
            })
        })
    })
}

/// Does an operation of `sort` return the sort itself (`operation unit(x: Int64) -> Self`)? It
/// makes values of the sort, as one receiving on it takes them, so the sort has values of its
/// own (decided with the user 2026-11-24, proposal 074 stage 3's census: `Mon` in
/// `wi_ck7pp_interface_call_test`), and is no sort with a dictionary.
fn an_operation_returns_the_sort(kb: &KnowledgeBase, sort: Symbol) -> bool {
    crate::kb::op_requirements::operations_of_sort(kb, sort)
        .into_iter()
        .any(|op| {
            crate::kb::op_info::lookup_operation_info(kb, op).is_some_and(|rec| {
                sort_functor_of_view(kb, &rec.return_type).is_some_and(|head| same_sort_canonical(kb, head, sort))
            })
        })
}

/// Proposal 077 question 9 (user, 2026-12-08: a sort that only provides a spec at itself gets the
/// waiting type check, in one load as in two) — has `sort` values of its own
/// ([`SortClass::OwnValues`]) BY A PROVISION AT ITSELF ALONE? It provides a spec at itself
/// ([`provides_at_itself`]: `Handle provides PartialEq[T = Handle]`), its chain declares no
/// operation and no rule (so no operation or rule of its own returns or receives its value), and
/// it is not opaque. Such a provision says an operation of the SPEC receives the sort's value.
/// It makes none: the sort's values are still those of the sorts that require it.
pub(crate) fn own_values_by_a_provision_alone(kb: &KnowledgeBase, sort: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(sort);
    !kb.opaque_sorts.contains(&canon)
        && !chain_declares_an_operation(kb, canon)
        && !chain_declares_a_rule(kb, canon)
        && provides_at_itself(kb, canon)
}

/// Does `sort` provide a spec with one of the spec's parameters bound to `sort` itself
/// (`Symbol provides PartialEq[T = Symbol]`) — which makes it that spec's carrier, a sort with
/// values of its own? A binding to the sort's own PARAMETER (`Ord provides WeakOrd[T = T]`)
/// is a conversion, and is no such provision. Nor is a provision of a sort whose chain
/// declares no operation and no rule: `Error provides Effect[T = Error[?]]` registers an effect
/// kind and `Cell provides Modifiable[T = Self]` admits a `Modify`, and neither says that an
/// operation receives a value of the sort.
///
/// A RULE COUNTS AS AN OPERATION HERE TOO (decided with the user 2026-12-28): a provision of a
/// spec that declares a rule, at the sort itself (`provides Pick[T = H]` in `sort H`, over `sort
/// Pick[T] rule pick(?x) end`), gives the sort its values, as one of a spec that declares an
/// operation does. MEASURED before the decision, with an operation that neither receives nor
/// returns the sort (`operation code() -> Int64`): the provision gave `H` the values of the sort
/// that provides it.
///
/// `SortDomain` DECLARES RULES, AND A PROVISION OF IT THAT A SORT WRITES COUNTS AS ANY OTHER. The
/// domain that the load makes for a sort stores no provision (`typing::domain_made_at_the_call`),
/// so nothing of the compiler's is read here. A sort with no constructors that writes its own
/// `provides SortDomain[T = Shape] where … end` and declares nothing else moves from
/// [`SortClass::OperationFree`] to [`SortClass::OwnValues`], by a provision alone
/// ([`own_values_by_a_provision_alone`]): it has its providers' values and its domain either way.
/// MEASURED 2026-12-28, with `SortDomain` left out here by name: no test of the core suite
/// answered otherwise, so no exception is written.
fn provides_at_itself(kb: &KnowledgeBase, sort: Symbol) -> bool {
    provides_rows_of_provider(kb, sort).any(|row| row_provides_at_itself(kb, sort, &row))
}

/// Is `row`, a provision `sort` makes, one [`provides_at_itself`] counts?
pub(super) fn row_provides_at_itself(kb: &KnowledgeBase, sort: Symbol, row: &ProvidesRow) -> bool {
    let spec = kb.canonical_sort_sym(row.spec_base);
    !same_sort_canonical(kb, row.spec_base, sort)
        && !is_derived_only_spec(kb, row.spec_base)
        && (chain_declares_an_operation(kb, spec) || chain_declares_a_rule(kb, spec))
        && row
            .bindings(kb)
            .iter()
            .any(|(_, bound)| composed_self_reference(kb, sort, bound))
}

/// Is `spec` one whose every instance the loader derives, and none an author writes —
/// `TypeValue` (proposal 065 §2)? Every type has a `TypeValue`, which says the TYPE may be
/// read as a value, and makes no sort the carrier of values of its own.
fn is_derived_only_spec(kb: &KnowledgeBase, spec: Symbol) -> bool {
    kb.qualified_name_of(kb.canonical_sort_sym(spec)) == "anthill.reflect.TypeValue"
}

/// Does `sort`'s chain declare an operation: its own, or one of a sort its `requires` and
/// its conversions reach, transitively ([`transitive_required_sorts`])? `Ord` declares none
/// and reaches `WeakOrd.compare` through `provides WeakOrd[T = T]`.
pub(super) fn chain_declares_an_operation(kb: &KnowledgeBase, sort: Symbol) -> bool {
    let has_ops = |s: Symbol| !crate::kb::op_requirements::operations_of_sort(kb, s).is_empty();
    has_ops(sort) || transitive_required_sorts(kb, sort).into_iter().any(has_ops)
}

/// 077 S3b.6b++ (decided with the user 2026-12-15, "Yes, count rules") — does `sort`, or a sort
/// it requires, declare a RULE, an operation that returns a `Relation` (§8: "a rule is an
/// operation")? A relation its scope holds, declared (`rule pick(?x)`) or with clauses (`rule
/// pick(?x) :- true`, a `fact`). The scope holds the names of the sort's body and of a block that
/// adds to it (`namespace Base … end`); the kernel's own relations (`<Sort>.__fill`) are held by
/// no scope. A rule of a provision's `where` block (`provides SortDomainFill[T = Shape] where rule
/// fill(circle(r: 1)) :- true end`, held as `fill#SortDomainFill`) is the provision's, not the sort's
/// own ([`KnowledgeBase::is_block_rule`]). MEASURED, with it counted: `Shape`'s written domain
/// was declined, and `wi_v69ps_s3b3_trust_widened_test`'s two rows at it answered `circle(r: 2)`,
/// which the domain leaves out.
///
/// Read where a sort with no constructors is given its domain
/// (`fill_derive::why_no_domain_with_no_constructors`), and by [`sort_class`] through
/// [`sort_chain_declares_a_rule`].
pub(crate) fn chain_declares_a_rule(kb: &KnowledgeBase, sort: Symbol) -> bool {
    sort_declares_a_rule(kb, sort) || transitive_required_sorts(kb, sort).into_iter().any(|s| sort_declares_a_rule(kb, s))
}

/// Does `sort` ITSELF declare a rule ([`rules_a_sort_declares`]), whatever the sorts it requires
/// declare? [`chain_declares_a_rule`]'s question of one sort.
pub(super) fn sort_declares_a_rule(kb: &KnowledgeBase, sort: Symbol) -> bool {
    rules_a_sort_declares(kb, sort).next().is_some()
}

/// The RULES `sort` itself declares ([`chain_declares_a_rule`] says which a rule of a sort is):
/// each relation its scope holds, declared or with clauses, less the rules of a provision's
/// `where` block.
fn rules_a_sort_declares(kb: &KnowledgeBase, sort: Symbol) -> impl Iterator<Item = Symbol> + '_ {
    let canon = kb.canonical_sort_sym(sort);
    kb.symbols
        .scope(kb.symbols.scope_id(canon))
        .into_iter()
        .flat_map(|scope| scope.locals.values().copied())
        .filter(move |&relation| {
            (!kb.predicate_declarations_of(relation).is_empty() || kb.rules_by_functor_iter(relation).next().is_some())
                && !kb.is_block_rule(relation)
        })
}

/// The rules `sort` ITSELF declares WITH NO CLAUSE of its own (`rule pick(?x)`): each a member
/// that a provider's clauses answer (kernel-language §8.7), an operation with no body by "a rule
/// is an operation" (§5.3).
///
/// ITS OWN, as `operations_of_sort` gives a sort its own operations. `load::spec_rule_members`
/// reads those of the specs the sort provides too (`Mid`'s `pick` is `Pick`'s where `Mid provides
/// Pick[T = T]`), which a dispatch through `Mid` needs; the provider of `Pick` answers those, as
/// it answers `Pick`'s operations. MEASURED with that reader in the two places that ask this:
/// over `sort Base[T] rule pick(?x) end`, `sort Mid[T] provides Base[T = T] operation two() ->
/// Int64 = 2 end` and a `Van` that provides `Base`, `Mid[T = Van].two()` and
/// `Dictionary.instance[Mid[T = Van]]()` were refused, "`Van` provides no `Mid`", where the same
/// program with `operation show(x: T) -> Int64` in `Base` gives 2 and `Mid`'s own dictionary.
fn rules_with_no_clause(kb: &KnowledgeBase, sort: Symbol) -> impl Iterator<Item = Symbol> + '_ {
    rules_a_sort_declares(kb, sort).filter(move |&relation| kb.rules_by_functor_iter(relation).next().is_none())
}

/// Does `sort` itself declare a rule with no clause of its own ([`rules_with_no_clause`])?
pub(super) fn sort_declares_a_rule_with_no_clause(kb: &KnowledgeBase, sort: Symbol) -> bool {
    rules_with_no_clause(kb, sort).next().is_some()
}

/// The first, by name, of the rules `sort` itself declares with no clause of its own
/// ([`rules_with_no_clause`]): the one a refusal names.
pub(super) fn first_rule_with_no_clause(kb: &KnowledgeBase, sort: Symbol) -> Option<Symbol> {
    rules_with_no_clause(kb, sort).min_by(|a, b| kb.qualified_name_of(*a).cmp(kb.qualified_name_of(*b)))
}

/// [`chain_declares_a_rule`], as [`sort_class`] asks it: of a SORT alone. The class is asked of a
/// namespace too (the scope a call is written in, `check_apply_call`), and a namespace's rules
/// give it no dictionary, as its operations give it none: [`chain_declares_an_operation`] reads a
/// sort's `SortInfo`, which a namespace has none of, and this reader reads a scope, which a
/// namespace has. MEASURED over the workspace's tests with the kind not asked: 620 names that
/// are no sort, each a namespace that holds a rule or a fact, were classed
/// [`SortClass::Dictionary`], beside the 12 sorts that declare rules and no operation.
fn sort_chain_declares_a_rule(kb: &KnowledgeBase, sort: Symbol) -> bool {
    kb.has_kind(sort, crate::intern::SymbolKind::Sort) && chain_declares_a_rule(kb, sort)
}

/// Has `sort` constructors of its own? Read off the sort → constructors index, which is
/// complete when the typer runs — `KnowledgeBase::sort_has_constructors` answers the same
/// during the load by a scan of the whole symbol table, which no per-call reader can
/// afford. An eponymous constructor is the sort itself and is no child of it.
pub(super) fn sort_is_data(kb: &KnowledgeBase, sort: Symbol) -> bool {
    !kb.sort_children(sort).is_empty() || kb.is_entity_constructor(sort)
}

/// WI-20261005-KSSA4 — does a sort that provides `spec` CONFORM to `spec` in the
/// question being asked?
///
/// As a value's type only where the spec is its own carrier ([`spec_has_carrier_param`]):
/// a `List` is a `Stream`, and a `B` providing `Tagger[C = B]` is not a `Tagger`. Where
/// the spec stands for its providers ([`spec_as_its_providers`]) always. Asked once a
/// provision has been found, which nearly every compare never reaches.
pub(super) fn provider_conforms_to(kb: &KnowledgeBase, spec: Symbol) -> bool {
    kb.spec_as_providers_depth > 0
        || !(spec_has_carrier_param(kb, spec) || is_parameterless_dictionary_sort(kb, spec))
}

/// WI-20261005-KSSA4 — every operation parameter and entity field whose declared type names,
/// at the top or inside, a spec over its parameter: `owner.name: Spec`, sorted.
///
/// Such a position takes no provider's value ([`provider_conforms_to`]) and a value held
/// there is no carrier ([`spec_typed_value_at_carrier_error`]), so a declaration that
/// writes one is asking for `Spec.C`, or for a parameter under `requires Spec[C = P]`. The
/// declaration itself is not refused — the census is what the standard library and the
/// examples are held to, which write none
/// (`wi_kssa4_spec_typed_value_test …the_library_and_the_examples_type_no_position_at_a_spec`).
pub fn positions_typed_at_a_spec_over_a_parameter(kb: &mut KnowledgeBase) -> Vec<String> {
    let mut positions: Vec<(Symbol, Symbol, Value)> = Vec::new();
    for (op, params) in crate::kb::op_info::all_operation_params(kb) {
        positions.extend(params.into_iter().map(|(name, ty)| (op, name, ty)));
    }
    for ctor in kb.entity_field_type_functors().collect::<Vec<_>>() {
        for (field, ty) in kb.entity_field_types(ctor).unwrap_or(&[]) {
            positions.push((ctor, *field, ty.clone()));
        }
    }
    let mut found: Vec<String> = Vec::new();
    for (owner, name, ty) in positions {
        // An alias is the type it stands for, here as wherever a type is compared.
        let ty = dealiased(kb, &ty);
        let mut sorts = Vec::new();
        collect_sorts_written_as_types(kb, &ty, &mut sorts);
        for spec in sorts.into_iter().filter(|s| spec_has_carrier_param(kb, *s)) {
            found.push(format!(
                "{}.{}: {}",
                kb.qualified_name_of(owner),
                short_name_of(kb.local_name_of(name)),
                kb.qualified_name_of(spec),
            ));
        }
    }
    found.sort();
    found.dedup();
    found
}

/// Every sort a type NAMES AS THE TYPE OF A VALUE, at any depth and on any carrier: its
/// head and the heads of its arguments, an arrow's parameters and result, a tuple's
/// components.
///
/// NOT WHAT AN EFFECT ROW NAMES — a row names capabilities, and `f: () -> X @ {Error[T1]}`
/// holds no `Error` — and not the sort a member projection is read off: `Summable.T` names
/// its member. The three readers of "which sorts does this type write" share it: a rule
/// head's bound, a written `domain` goal (`kb::load`) and the census above. Each had a walk
/// of its own, and they disagreed on both points: the rule-side walks entered the row, so
/// `?f: (Int64) -> Int64 @ {Error[String]}` was refused as "a rule variable typed `Error`"
/// (MEASURED), and the census read a type that is no interned term by its head alone.
pub(crate) fn collect_sorts_written_as_types<V: TermView>(
    kb: &KnowledgeBase,
    ty: &V,
    out: &mut Vec<Symbol>,
) {
    if matches!(type_head(kb, ty), TypeHead::EffectsRows) {
        return;
    }
    match ty.head(kb) {
        ViewHead::Functor {
            functor,
            pos_arity,
            named_arity,
        } => {
            if crate::parse::desugar_target::is(
                kb.qualified_name_of(functor),
                crate::parse::desugar_target::FIELD_ACCESS,
            ) {
                return;
            }
            out.push(functor);
            for i in 0..pos_arity {
                if let Some(a) = ty.pos_arg(kb, i) {
                    collect_sorts_written_as_types(kb, &a, out);
                }
            }
            if named_arity > 0 {
                for key in ty.named_keys(kb) {
                    if let Some(a) = ty.named_arg(kb, key) {
                        collect_sorts_written_as_types(kb, &a, out);
                    }
                }
            }
        }
        ViewHead::Ident(s) => out.push(s),
        _ => {}
    }
}

/// WI-20261005-KSSA4 — run `compare` with a spec over a parameter standing for the sorts
/// that provide it ([`KnowledgeBase::spec_as_providers_depth`]).
///
/// TWO ASKERS, each about a provision and not about a value's type: a rule variable's
/// requirement, stored as the spec it requires of the matched value's sort
/// ([`type_bound_verdict_view`]), and a `Permission` label's capability, which the
/// permission for a provider entails ([`label_violates_absence`]). A type written at a
/// value's position is never compared here.
pub(crate) fn spec_as_its_providers<R>(
    kb: &mut KnowledgeBase,
    compare: impl FnOnce(&mut KnowledgeBase) -> R,
) -> R {
    kb.spec_as_providers_depth += 1;
    let answer = compare(kb);
    kb.spec_as_providers_depth -= 1;
    answer
}

/// [`provision_carrier_sort`] before it throws the WRITTEN term away: the value bound to
/// the spec's carrier param AND the sort-like base that value names, as one answer.
///
/// One function so the filter — the base must be a SORT or a free-standing entity — is
/// applied to the view and to the symbol together. The filter does not tell a type
/// parameter from a sort, a parameter being declared `sort E = ?`: `sort AnyS { sort E = ?
/// provides Show[T = E] }` answers `E`, and that provision dispatches at its parameter, not
/// at its provider — `provision_carrier` answers `AnyS | Show | E`, and `self_provides(AnyS,
/// Show)` does not hold (MEASURED). A reader that must not take a parameter for a carrier
/// asks [`genuine_concrete_sort`] as well, as the defaulted call's static pin does.
///
/// WI-860 — the BINDING is read over `TermView` rather than through
/// [`unwrap_spec_view_value`], which drops any binding it cannot read as a `TermId`:
/// right for its own callers, and wrong here for the reason
/// [`witness_dispatch_carrier_value`] records. Only the binding — the view's SortView
/// discriminant and the bound value's base still go through the shared owners
/// ([`view_is_sort_view`], [`spec_view_base`]), which read the same on both carriers.
///
/// WI-1076 — THE CARRIER PARAMETER IS THE ONE THE OPERATIONS RECEIVE ON, asked through
/// [`spec_carrier_param`]; `None` when there is none, which is a SELF-REPRESENTING spec
/// (`Stream.splitFirst(s: Stream)`) whose first parameter is the ELEMENT type. Taking
/// the first parameter unconditionally filed seven stdlib provisions —
/// `List`/`FiniteStream`/`MappedStream`/`FilteredStream`/`LogicalStream` `provides
/// Stream[T]`, `List provides FiniteStream[T]`, `Relation provides LogicalStream[T]` —
/// at the type VARIABLE `T`, classifying each carrier as a WITNESS for it, so
/// `self_provides(List, Stream)` was false and 058 §3.6 inferred no default row from any
/// of them. Loading clean throughout, which is why it needed its own ticket.
///
/// `None` is the right answer rather than "the provider": this function reports the
/// CARRIER-PARAM BINDING, of which a self-representing spec has none. A witness for one
/// is not merely absent from the corpus but UNSAYABLE — dispatch is directed by the
/// receiver value's own sort, there being no parameter position that could name a
/// carrier, so a sort claiming such a spec is claiming to BE one.
///
/// WHAT EACH CALLER MAKES OF `None`, audited rather than assumed: [`witness_dispatch_carrier_value`]
/// declines the witness kind, and the dot-call witness match declines. (058 §3.6's default
/// rows and the reflect relations behind them read no single parameter:
/// [`provision_carrier`] is the spec at all its bindings, or the provider for a
/// self-representing spec, WI-20261122-CXR5B.)
/// [`requires_edge_is_carrier_preserving`] is the one that reads it differently — as
/// "not carrier-preserving" — and that is correct for the same reason: an edge
/// `requires SelfRepSpec[…]` has no carrier parameter to bind the receiver's carrier to,
/// which is exactly the constraint-style case that function rejects. It already applies
/// the same rule from the other side, refusing outright when the RECEIVER is
/// self-representing.
pub(super) fn provision_carrier_binding(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    spec_view: &Value,
) -> Option<(Value, Symbol)> {
    // Bindings live on the `SortView(base, …named)` wrapper alone, asked through the one
    // owner of that discriminant: a bare spec reference (`provides Store`) carries named
    // args nowhere, and reading them off some other functor would invent a carrier.
    // FIRST because it is the cheap gate: this is read per provision on the dot-call
    // receiver probe, and the carrier-param question below walks the spec's operations.
    if !view_is_sort_view(kb, spec_view) {
        return None;
    }
    let carrier_param = spec_carrier_param(kb, spec_sort)?;
    provision_binding_at_param(kb, carrier_param, spec_view)
}

/// [`provision_carrier_binding`] once the carrier PARAMETER is decided — the half that
/// reads a binding off a spec view and filters it to a sort-like base.
///
/// Split out for WI-1102, which needs the same read at a param chosen on a different
/// ladder ([`spec_carrier_param_or_sole`]). The split is deliberately at the param and
/// not at the ladder: pushing the fallback INTO `provision_carrier_binding` would move
/// it under every one of that function's readers — the dot-call receiver probe and the
/// witness readers of dispatch — and WI-1076 measured what happens when those read a
/// first parameter that is not a carrier. 058 §3.6's default rows read every binding
/// ([`provision_carrier`], WI-20261122-CXR5B).
pub(super) fn provision_binding_at_param(
    kb: &KnowledgeBase,
    carrier_param: Symbol,
    spec_view: &Value,
) -> Option<(Value, Symbol)> {
    let val = provision_binding_value_at_param(kb, carrier_param, spec_view)?;
    // A sort, by membership (WI-974) — which a free-standing entity is (§6.3), so the
    // `is_free_standing_entity` disjunct that made up for the keyword written first is
    // gone with it.
    spec_view_base(kb, &val)
        .filter(|&s| kb.has_kind(s, crate::intern::SymbolKind::Sort))
        .map(|s| (val, s))
}

/// The value a spec view binds at `carrier_param`, whatever it is — [`provision_binding_at_param`]
/// before its filter to a sort-like base.
pub(super) fn provision_binding_value_at_param(
    kb: &KnowledgeBase,
    carrier_param: Symbol,
    spec_view: &Value,
) -> Option<Value> {
    let carrier_short = short_name_of(kb.local_name_of(carrier_param));
    // The param's OWN symbol first, short name only as the fallback — `goal_binding_value`'s
    // two-rung ladder, and here it is also what keeps the common case allocation-free:
    // `named_keys` collects a `Vec`, `named_arg` does not.
    let val = match spec_view.named_arg(kb, carrier_param) {
        Some(item) => item.to_value(),
        None => {
            let key = spec_view
                .named_keys(kb)
                .into_iter()
                .find(|k| short_name_of(kb.local_name_of(*k)) == carrier_short)?;
            spec_view.named_arg(kb, key)?.to_value()
        }
    };
    Some(val)
}

/// WI-20260913-KXNEX — A WRITTEN `provides` CLAUSE MUST NAME A CARRIER. For each
/// clause the loader recorded, if the spec it names HAS a carrier parameter
/// ([`spec_carrier_param`]) and the clause binds no value at that parameter, refuse.
///
/// WHAT IT IS FOR: value-directed dispatch reads a provision's carrier off its
/// BINDINGS, so a clause that binds everything EXCEPT the carrier parameter names no
/// carrier at all — and until this check that loaded clean and died at the first call.
/// MEASURED (WI-20260830-7MK73): `sort LiveLlm { operation complete(self: LiveLlm, …);
/// provides Llm[E = {External}] }` loaded, and a `summarize(llm, …)` whose body is
/// `llm.complete(p)` failed `OperationBodyMissing { name: "guardians.Llm.complete" }`
/// against a provider that implements `complete`. Writing `C = LiveLlm` fixed it with
/// no other change, at four sites.
///
/// WHY IT WAS SILENT — TWO READERS, ONE `None`. The typer's provider-keyed reading
/// accepted the clause (`LiveLlm`'s `E = {External}` reached callers' rows throughout);
/// dispatch's carrier-keyed reading needs the carrier parameter bound and found
/// nothing. [`provision_carrier_binding`] answers `None` for both, and its own doc
/// audits the disagreement: the reflect builtin then minted the PROVIDER while the
/// witness reader and the dot-call match DECLINE. This check does not reconcile those
/// readings — it removes the shape that makes them differ for a clause an author wrote.
///
/// IT ASKS [`spec_carrier_param`] AND NOT [`spec_carrier_param_or_sole`], and that is
/// load-bearing rather than incidental. The defect is exactly "dispatch reads `None`
/// where the author meant a carrier", and dispatch reads through the FORMER. Asking the
/// two-rung ladder would refuse clauses over specs whose sole parameter dispatch never
/// treats as the carrier — a diagnostic about a reading nothing performs.
///
/// WHAT STAYS LEGAL, each for its own reason:
///   * a spec with NO carrier parameter (§5.1's `sort List provides Stream[T, {}]`) —
///     `spec_carrier_param` answers `None`, there is no parameter to demand, and the
///     provision records its provider. This covers the self-representing specs
///     (`Stream`, `FiniteStream`, `LogicalStream`) that WI-1076 is about.
///   * a WITNESS (`sort WrapperNonEq { provides NonEq[T = Wrapper] }`) — it binds the
///     carrier parameter explicitly, which is the very thing demanded here.
///   * a provision binding the carrier to one of the PROVIDER'S OWN TYPE PARAMETERS
///     (`sort List[T] { provides Ord[T = List[T = T]] }`). Hence "bound at all" and not
///     [`provision_binding_at_param`]'s sort-like base: that filter answers `None` for a
///     type-param binding too (WI-859 folds the shape into the self-provider kind), and
///     reusing it here would refuse the stdlib.
///   * DERIVED and composed rows — `eq_derive::run`'s, `derive_forwarded_provisions`' —
///     which are not in this registry at all, because it holds what authors wrote.
///
/// Runs over the loader's drained registry rather than the provision relation, and
/// [`crate::kb::WrittenProvidesClause`] says why.
pub(crate) fn check_provision_names_carrier(
    kb: &KnowledgeBase,
    clauses: &[crate::kb::WrittenProvidesClause],
) -> Vec<crate::kb::load::LoadError> {
    let mut errors = Vec::new();
    for clause in clauses {
        // WI-20261122-CXR5B (decision 3) — EVERY type-var an operation takes a value of, not
        // the one `spec_carrier_param` reads: over `Bag2 { put(c: C, x: T) }`, `provides Bag2[C
        // = Self]` was refused as naming no carrier with `T` declared first, and passed this
        // check with `C` first (MEASURED, the design's decision 3).
        //
        // A `?` WRITTEN there binds nothing either (decided with the user 2026-11-22): a
        // left-out parameter IS the `?` written there (§5.2, WI-20261003-GR5EN), and the two
        // spellings have one verdict. Refused for the left-out spelling alone, `Car provides
        // Sp[T = Int64]` over `op(t: T, x: K)` was refused and `Sp[T = Int64, K = ?]` ran. A `?`
        // inside a binding (`K = List[T = ?]`) binds `K`.
        let dispatch = spec_carrier_param(kb, clause.spec);
        for (type_var, taken_by) in spec_taken_type_vars(kb, clause.spec) {
            // A variable that is the provider's own type parameter (`provides Ord[T = E]`, should
            // it be held as the parameter's alias variable) binds; only a variable of the clause's
            // own, the `?` written, binds nothing. Asked of the provider's parameters by their
            // variables: `is_type_param_view` answers yes for every variable, the `?` included.
            // Read only where the binding IS a variable, off the parameters' own variable terms:
            // `type_param_global_var` refuses a dotted declaration's parameter (`Rec.Inner.T`),
            // and a first cut asking it of every provider parameter panicked there.
            let written_bare_variable = view_is_sort_view(kb, &clause.spec_view)
                && provision_binding_value_at_param(kb, type_var, &clause.spec_view)
                    .and_then(|v| kb.value_global_var(&v))
                    .is_some_and(|vid| {
                        !sort_type_params_as_pairs(kb, kb.canonical_sort_sym(clause.provider))
                            .iter()
                            .any(|(_, var)| kb.value_global_var(&Value::term(*var)) == Some(vid))
                    });
            if written_spec_binds_param(kb, clause.spec, &clause.spec_view, type_var) && !written_bare_variable {
                continue;
            }
            errors.push(crate::kb::load::LoadError::ProvisionNamesNoCarrier {
                spec: kb.qualified_name_of(clause.spec).to_string(),
                carrier_param: short_name_of(kb.local_name_of(type_var)).to_string(),
                taken_by: kb.qualified_name_of(taken_by).to_string(),
                dispatch: dispatch == Some(type_var),
                provider: kb.qualified_name_of(clause.provider).to_string(),
                site: crate::kb::load::render_decl_site(kb, clause.span),
            });
        }
    }
    errors
}

/// WI-20261126-DHB0C — every name a written `provides` clause binds is a type parameter of its
/// spec, or an operation the spec or a spec it provides declares (decided with the user,
/// 2026-11-26). A binding of any other name is read by nothing: MEASURED, `provides
/// PartialEq[T = Other, foo = W.oeq]` loaded the binding as written, and the load was then
/// refused downstream "no `eq` answers it: none is written", which named the absence and not the
/// typo. An operation the spec inherits is a name of the spec's: the forwarding carries its
/// binding to the floor that declares it (`derive_forwarded_provisions`).
pub(crate) fn check_provision_binding_names(
    kb: &KnowledgeBase,
    clauses: &[crate::kb::WrittenProvidesClause],
) -> Vec<crate::kb::load::LoadError> {
    let mut errors = Vec::new();
    for clause in clauses {
        let site = crate::kb::load::render_decl_site(kb, clause.span);
        let provider = kb.qualified_name_of(clause.provider);
        let spec = kb.qualified_name_of(clause.spec);
        if view_is_sort_view(kb, &clause.spec_view) {
            for (name, declared) in unread_binding_names(kb, clause.spec, &clause.spec_view) {
                errors.push(crate::kb::load::LoadError::Other {
                    message: format!(
                        "{site}: `provides {spec}[…]` on `{provider}` binds `{name}`, which is no \
                         parameter of `{spec}` and no operation of it or of a spec it provides, \
                         so nothing reads the binding ({declared}; an operation is bound by its \
                         name)",
                    ),
                });
            }
        }
        // A condition's bindings are held to its spec as the provided spec's are: MEASURED
        // before, `provides Bag[T = T] :- Ord[T = T, Foo = O]` loaded with `Foo` read by nothing.
        for condition in &clause.conditions {
            let view = condition.spec();
            if let Some(cspec) = spec_base_functor(kb, view).filter(|_| view_is_sort_view(kb, view)) {
                let cname = kb.qualified_name_of(cspec);
                for (name, declared) in unread_binding_names(kb, cspec, view) {
                    errors.push(crate::kb::load::LoadError::Other {
                        message: format!(
                            "{site}: the condition `{cname}[…]` of `provides {spec}[…]` on \
                             `{provider}` binds `{name}`, which is no parameter of `{cname}` and \
                             no operation of it or of a spec it provides, so nothing reads the \
                             binding ({declared})",
                        ),
                    });
                }
            }
            if let &crate::kb::ProvisionCondition::AtSlot { slot, .. } = condition {
                if let Some(refusal) = slot_condition_refusal(kb, clause.provider, slot) {
                    errors.push(crate::kb::load::LoadError::Other {
                        message: format!(
                            "{site}: the condition `{}: …` of `provides {spec}[…]` on \
                             `{provider}` {refusal}",
                            short_name_of(kb.local_name_of(slot)),
                        ),
                    });
                }
            }
        }
    }
    errors
}

/// The names `view`, a view of `spec`, binds that are no type parameter of `spec` and no
/// operation it or a spec it provides declares — each with what `spec` does declare.
fn unread_binding_names(kb: &KnowledgeBase, spec: Symbol, view: &Value) -> Vec<(String, String)> {
    let params: Vec<String> = kb
        .type_param_syms_of(spec)
        .iter()
        .map(|p| short_name_of(kb.local_name_of(*p)).to_string())
        .collect();
    let mut out = Vec::new();
    for key in view.named_keys(kb) {
        let name = short_name_of(kb.local_name_of(key));
        if params.iter().any(|p| p == name)
            || crate::kb::typing::spec_reaches_operation_named(kb, spec, name)
        {
            continue;
        }
        let declared = if params.is_empty() {
            "it declares no parameter".to_string()
        } else {
            let params: Vec<String> = params.iter().map(|p| format!("`{p}`")).collect();
            format!("its parameters are {}", params.join(", "))
        };
        out.push((name.to_string(), declared));
    }
    out
}

/// WI-20261130-C77F3 — why a slot condition's `slot` is not one of `provider`'s named
/// requirement slots, or `None` where it is. A slot condition asks about the provider a type
/// binds at the slot, and only a named requirement slot (`requires O: WeakOrd[T]`) binds one: a
/// plain type parameter (`sort P = ?`) is a type, and a name that is no parameter of `provider`
/// is no slot of it.
fn slot_condition_refusal(kb: &KnowledgeBase, provider: Symbol, slot: Symbol) -> Option<String> {
    let named: Vec<String> = kb
        .named_requirement_slots(provider)
        .iter()
        .map(|s| short_name_of(kb.local_name_of(s.binder)).to_string())
        .collect();
    let has = if named.is_empty() {
        format!("`{}` names no requirement slot", kb.qualified_name_of(provider))
    } else {
        let named: Vec<String> = named.iter().map(|n| format!("`{n}`")).collect();
        format!("its named requirement slots are {}", named.join(", "))
    };
    let param = Some(slot).filter(|p| {
        kb.type_param_syms_of(provider)
            .iter()
            .any(|q| kb.canonical_sort_sym(*q) == kb.canonical_sort_sym(*p))
    });
    let Some(param) = param else {
        return Some(format!(
            "names no type parameter of `{}`: a slot condition asks about the provider a named \
             requirement slot binds ({has})",
            kb.qualified_name_of(provider),
        ));
    };
    let short = short_name_of(kb.local_name_of(param));
    if named.iter().any(|n| n == short) {
        return None;
    }
    Some(format!(
        "names `{short}`, a type parameter of `{}` and no named requirement slot: a slot condition \
         asks about the provider a slot `requires {short}: …` binds, and a type parameter binds a \
         type ({has}); to ask about the type, drop `{short}:` and write the spec over it",
        kb.qualified_name_of(provider),
    ))
}

/// Proposal 074 stage 8 (§6, H4's rule; kernel-language §5.4) — a `provides` clause binding a
/// HIGHER-KINDED parameter of its spec to a constructor whose open parameters do not line up
/// with the slot's: `provides Monad[M = Pair]` leaves two open for `M[T]`'s one, and `Monad[M =
/// Option[T = Int64]]` none. A constructor's open parameters take the slot's arguments in
/// declaration order ([`apply_constructor`]), so the counts must agree. MEASURED before: both
/// were refused only when a member was compared, "the member returns `Pair[A = ?A, B = ?A]`,
/// which is not a subtype of the spec's `M[T = ?A]`", naming the member and not the clause. A
/// binding that is a type parameter (`provides Monad[M = F]` in `OptionTMonad[F[T]]`) is no
/// constructor here, and not judged.
pub(crate) fn check_provision_constructors(
    kb: &mut KnowledgeBase,
    clauses: &[crate::kb::WrittenProvidesClause],
) -> Vec<crate::kb::load::LoadError> {
    let mut errors = Vec::new();
    for clause in clauses {
        let params: Vec<Symbol> = kb.type_param_syms_of(clause.spec).to_vec();
        for param in params {
            // WI-20261124-H31PJ: the one judgement of a binding's kind ([`judge_at`]), here at
            // a higher-kinded parameter alone — a type's and a row's at a provision are asked
            // by the written-binding census ([`check_written_row_bindings`]), which skips this
            // one for the span and the repair this clause carries.
            let Some(kind @ Kind::Constructor(_)) = param_kind(kb, param) else {
                continue;
            };
            let Some(binding) = provision_binding_value_at_param(kb, param, &clause.spec_view) else {
                continue;
            };
            let Some(misfit) = judge_at(kb, &kind, param, &binding) else {
                continue;
            };
            let param_short = short_name_of(kb.local_name_of(param)).to_string();
            let spec = kb.qualified_name_of(clause.spec).to_string();
            let provider = kb.qualified_name_of(clause.provider).to_string();
            let constructor = type_display_name_value(kb, &binding);
            let site = crate::kb::load::render_decl_site(kb, clause.span);
            match misfit {
                // The provider at its own parameters (`Self`, `Option[T = T]`): the spelling
                // that matched the slot by name. The constructor is the sort with its leading
                // parameters written as themselves and as many left open as the slot takes
                // (`Option`, `Result[E = E]`), which the refusal names (decided with the user
                // 2026-11-24).
                KindMisfit::Names { ctor } => {
                    let slots: Vec<String> = kb
                        .type_param_syms_of(param)
                        .iter()
                        .map(|q| short_name_of(kb.local_name_of(*q)).to_string())
                        .collect();
                    let own = own_application_spelling(kb, clause.provider, &ctor, &slots);
                    let declared: Vec<String> = kb
                        .type_param_syms_of(ctor.base)
                        .iter()
                        .map(|q| short_name_of(kb.local_name_of(*q)).to_string())
                        .collect();
                    let undeclared: Vec<String> =
                        slots.iter().filter(|s| !declared.contains(s)).cloned().collect();
                    errors.push(crate::kb::load::LoadError::ConstructorArity {
                        spec,
                        param: param_short,
                        slots,
                        constructor,
                        open: ctor
                            .open
                            .iter()
                            .map(|q| short_name_of(kb.local_name_of(*q)).to_string())
                            .collect(),
                        undeclared,
                        provider,
                        own,
                        site,
                    });
                }
                // No constructor at all: a type parameter of the provider's (`provides Mon[M =
                // X]` over `sort P[X]`), a row. MEASURED before H31PJ: loaded, `constructor_of`
                // answering nothing and this pass judging nothing.
                other => {
                    let short = short_name_of(&spec).to_string();
                    errors.push(crate::kb::load::LoadError::BindingOfAnotherKind {
                        takes: kind.takes(kb, param),
                        is: other.is(kb),
                        origin: format!("`provides {short}[{param_short} = {constructor}]` in '{provider}'"),
                        spec,
                        param: param_short,
                        value: constructor,
                        span: Some(clause.span.span),
                    }
                    .located_in_kb_source(kb, clause.span.source));
                }
            }
        }
    }
    errors
}

/// Where `ctor` is `provider` at its own parameters, each written as itself (`Self`, `Option[T =
/// T]`, `Result[E = E, T = T]`): the constructor that provider meant at a slot whose parameters
/// are `slots`. A constructor leaves the slot's names open (WI-20261124-H31PJ), so the parameters
/// named as the slot's are the ones meant open, the others written as themselves (`Option`,
/// `Result[E = E]`, and `R3[E = E]` for `R3[T = T, E = E]` at `M[T]`). `None` otherwise, or where
/// the provider does not declare every one of the slot's names — no spelling of it fits.
fn own_application_spelling(
    kb: &KnowledgeBase,
    provider: Symbol,
    ctor: &Constructor,
    slots: &[String],
) -> Option<String> {
    if kb.canonical_sort_sym(ctor.base) != kb.canonical_sort_sym(provider) {
        return None;
    }
    let own: Vec<Symbol> = kb.type_param_syms_of(ctor.base).to_vec();
    let as_itself = ctor.written.iter().all(|(k, v)| {
        let short = short_name_of(kb.local_name_of(*k));
        own.iter().any(|q| {
            short_name_of(kb.local_name_of(*q)) == short
                && (declared_type_param_vid(kb, v).is_some_and(|vid| type_param_global_var(kb, *q) == Some(vid))
                    || extract_sort_ref_sym(kb, v).is_some_and(|r| r == *q))
        })
    });
    if !as_itself {
        return None;
    }
    let name = short_name_of(kb.local_name_of(ctor.base)).to_string();
    let shorts: Vec<String> = own
        .iter()
        .map(|q| short_name_of(kb.local_name_of(*q)).to_string())
        .collect();
    if !slots.iter().all(|s| shorts.contains(s)) {
        return None;
    }
    let fixed: Vec<String> = shorts
        .iter()
        .filter(|s| !slots.contains(s))
        .map(|s| format!("{s} = {s}"))
        .collect();
    Some(if fixed.is_empty() { name } else { format!("{name}[{}]", fixed.join(", ")) })
}

/// WI-20260923-ZBWMC — a narrowed bare-spec member must be the carrier's ONE binding.
///
/// Inside a carrier that provides `Spec[Member = X]`, WI-201's sugar reads `Spec.Member`
/// as `X`. The loader decides that from the provisions written in the operation's own
/// block (`scan_sort_carrier_bindings`), because it lowers the signature before the other
/// files are in. But a sort's provisions are the sort's wherever they stand (059), so the
/// narrowing holds only if EVERY provision of `Spec` by the carrier binds `Member` to that
/// same `X`. Two different bindings make `Spec.Member` name no one carrier there, and
/// design §5.3 says what that is: a loud ambiguity, never a quiet choice. MEASURED before
/// this check: `sort Multi { provides Conv[To = A]; operation mk(x: Conv.To) -> Conv.To }`
/// beside `namespace Multi provides Conv[To = B] end` read `Conv.To` as `A`, so
/// `Multi.mk(b(n: 2))` was refused `expected A, got B` — and swapping where the two
/// provisions were written swapped the carrier.
///
/// A use the block itself already found ambiguous (`narrowed: None`) is refused here too,
/// so both kinds of ambiguity read as one diagnostic listing every binding the carrier has.
///
/// Reads the provision RELATION, not the written registry beside it: the carrier's other
/// provisions may have loaded in an earlier batch, which that registry no longer holds.
pub(crate) fn check_bare_spec_narrowings(
    kb: &KnowledgeBase,
    uses: &[crate::kb::BareSpecNarrowing],
) -> Vec<crate::kb::load::LoadError> {
    let mut errors = Vec::new();
    for use_ in uses {
        let spec = kb.canonical_sort_sym(use_.spec);
        let member = short_name_of(kb.local_name_of(use_.member));
        let mut bound: SmallVec<[Value; 2]> = SmallVec::new();
        for row in provides_rows_of_provider(kb, use_.carrier) {
            if kb.canonical_sort_sym(row.spec_base) != spec {
                continue;
            }
            for (param, value) in row.bindings(kb) {
                if short_name_of(kb.local_name_of(param)) == member
                    && !bound.iter().any(|b| provision_bindings_agree(kb, b, &value))
                {
                    bound.push(value);
                }
            }
        }
        let agrees = use_.narrowed.is_some_and(|t| {
            bound
                .iter()
                .all(|b| provision_bindings_agree(kb, b, &TermIdView(t)))
        });
        if agrees {
            continue;
        }
        errors.push(crate::kb::load::LoadError::AmbiguousSpecMember {
            spec: kb.qualified_name_of(use_.spec).to_string(),
            member: member.to_string(),
            carrier: kb.qualified_name_of(use_.carrier).to_string(),
            bound: bound.iter().map(|b| type_display_name_value(kb, b)).collect(),
            site: crate::kb::load::render_decl_site(kb, use_.span),
        });
    }
    errors
}

/// WI-20261005-KSSA4 — the sort names a rule wrote where it types a value, judged once
/// every file has loaded ([`crate::kb::RuleSortUse`]).
///
/// A RULE VARIABLE'S TYPE IS READ AS A PARAMETER'S IS. `rule keep(?x: Summable, ?y)` types
/// `?x` at a spec that receives on its parameter `T`; no value has that type, since a sort
/// that provides `Summable[T = Int64]` is the `T` of a `Summable` and not a `Summable`
/// ([`spec_has_carrier_param`]). It was read as "the matched value's sort provides
/// `Summable`" — the spec taken for its carrier — and is refused where it is written, as
/// a rule that can match nothing would otherwise say nothing. A sort that is its own
/// carrier is a type of its providers' values and is left alone (`?s: Stream`). A written
/// `domain(?x, Summable)` goal asked the same question until a program stopped writing the
/// kernel's test (077 S3b step 2, `typing::rule_constraints::refuse_written_type_test`).
///
/// THE REQUIREMENT IS WRITTEN `?x: Summable.T`, or by a type variable the head introduces
/// and the body bounds (`keep[A](?x: A, ?y) … :- Summable[A]`). A member named there must
/// be the parameter the spec receives on: nothing else of a spec is what its providers
/// are.
pub(crate) fn check_rule_sort_uses(
    kb: &mut KnowledgeBase,
    uses: &[crate::kb::RuleSortUse],
) -> Vec<crate::kb::load::LoadError> {
    use crate::kb::RuleSortSite;
    let mut errors = Vec::new();
    for written in uses {
        let sort = kb.canonical_sort_sym(written.sort);
        let message = match written.site {
            RuleSortSite::HeadBound => {
                // AN ALIAS IS THE TYPE IT STANDS FOR: `sort Sums = List[T = Summable]`
                // writes the spec as a type as surely as the bracket does. Read as its own
                // name it was no spec at all, and `?xs: Sums` loaded and matched by
                // provision — the reading its spelled-out twin is refused for (MEASURED).
                let written_type = kb.make_sort_ref(sort);
                let Some((spec, param)) =
                    parameter_spec_written_as_type(kb, &TermIdView(written_type))
                else {
                    // Proposal 074 stage 3 — a sort with a dictionary and no parameter: a value
                    // typed at it is its provider, which a fact does not hold.
                    if let Some(spec) = parameterless_spec_written_as_type(kb, &TermIdView(written_type)) {
                        let site = crate::kb::load::render_decl_site(kb, written.span);
                        let sort_name = kb.qualified_name_of(spec).to_owned();
                        errors.push(crate::kb::load::LoadError::Other {
                            message: format!(
                                "{site}: a rule variable is typed `{sort_name}`, a sort with a \
                                 dictionary and no parameter: a value typed at it is its \
                                 provider, and a value whose sort provides it is not one, so \
                                 nothing matches. Bound the variable at the provider's own sort"
                            ),
                        });
                    }
                    continue;
                };
                let site = crate::kb::load::render_decl_site(kb, written.span);
                let sort_name = kb.qualified_name_of(spec).to_owned();
                let param = short_name_of(kb.local_name_of(param)).to_owned();
                format!(
                    "{site}: a rule variable is typed `{sort_name}`, a spec over its \
                     parameter `{param}`: a value whose sort provides it is the `{param}` \
                     of a `{sort_name}`, not a `{sort_name}`, so nothing matches. Write \
                     `{sort_name}.{param}` to require `{sort_name}` of the matched \
                     value's sort, or introduce a type variable and bound it — \
                     `r[A](?x: A, …) :- {sort_name}[A]`"
                )
            }
            RuleSortSite::HeadMember(member) => {
                let member = short_name_of(kb.local_name_of(member)).to_owned();
                // The CARRIER the member must name: the parameter an operation receives on,
                // or a sole parameter. A sort with a dictionary and several parameters none
                // of which an operation receives on says no carrier, its dictionary being at
                // all of them, and any member names a provider's parameter (074 §2; the
                // provision rung that picked one off who provides the sort is gone).
                let over = spec_over_parameter(kb, sort);
                let carrier = over.and_then(|_| {
                    spec_carrier_param(kb, sort).or_else(|| {
                        let params = sort_type_params_as_pairs(kb, sort);
                        (params.len() == 1).then(|| params[0].0)
                    })
                });
                if over.is_some() && carrier.is_none() {
                    continue;
                }
                let carrier = carrier.map(|p| short_name_of(kb.local_name_of(p)).to_owned());
                if carrier.as_deref() == Some(member.as_str()) {
                    continue;
                }
                let site = crate::kb::load::render_decl_site(kb, written.span);
                let sort_name = kb.qualified_name_of(sort).to_owned();
                match carrier {
                    Some(param) => format!(
                        "{site}: `{sort_name}.{member}` in a rule head requires \
                         `{sort_name}` of the matched value's sort, and a sort that \
                         provides `{sort_name}` is its `{param}`, not its `{member}` — \
                         write `{sort_name}.{param}`"
                    ),
                    None => format!(
                        "{site}: `{sort_name}.{member}` in a rule head requires \
                         `{sort_name}` of the matched value's sort, and `{sort_name}` is \
                         not a spec over a parameter: a sort that provides it is a \
                         `{sort_name}`. Type the variable `{sort_name}`"
                    ),
                }
            }
        };
        errors.push(crate::kb::load::LoadError::Other { message });
    }
    errors
}

/// Proposal 074 stage 3 — [`parameter_spec_written_as_type`]'s twin for a sort with a dictionary
/// and no parameter (`?x: Ticker`), which names no member a provider's value could be typed at.
/// Not a WITNESS, which such a sort is where it provides a spec: `?s: SortedSet[T = String, O =
/// ByLength]` names `ByLength` as the provider of the set's slot, no value of it (MEASURED:
/// read as a value's type, six rows of `wi_0rrqp`, `wi_cbrd2` and `wi_s4d63` were refused).
pub(crate) fn parameterless_spec_written_as_type<V: TermView>(
    kb: &mut KnowledgeBase,
    ty: &V,
) -> Option<Symbol> {
    let mut pending = Vec::new();
    collect_sorts_written_as_types(kb, ty, &mut pending);
    let mut visited = std::collections::HashSet::new();
    while let Some(written) = pending.pop() {
        let sort = kb.canonical_sort_sym(written);
        if !visited.insert(sort) {
            continue;
        }
        if let Some(target) = alias_leaf(kb, sort) {
            collect_sorts_written_as_types(kb, &TermIdView(target), &mut pending);
        } else if is_parameterless_dictionary_sort(kb, sort)
            && !provides_rows_of_provider(kb, sort).any(|row| !is_derived_only_spec(kb, row.spec_base))
        {
            return Some(sort);
        }
    }
    None
}

/// 8DXVK: source-written type membership never interprets a parameter-carried
/// spec as its providers. Queries bypass loading, so the resolver needs the
/// same verdict, including aliases and nested type positions.
pub(crate) fn parameter_spec_written_as_type<V: TermView>(
    kb: &mut KnowledgeBase,
    ty: &V,
) -> Option<(Symbol, Symbol)> {
    let mut pending = Vec::new();
    collect_sorts_written_as_types(kb, ty, &mut pending);
    let mut visited = std::collections::HashSet::new();
    while let Some(written) = pending.pop() {
        let sort = kb.canonical_sort_sym(written);
        if !visited.insert(sort) {
            continue;
        }
        if let Some(target) = alias_leaf(kb, sort) {
            collect_sorts_written_as_types(kb, &TermIdView(target), &mut pending);
        } else if let Some(param) = spec_over_parameter(kb, sort) {
            return Some((sort, param));
        }
    }
    None
}

/// WI-20260913-KXNEX — does a spec reference AS WRITTEN bind `param` to ANYTHING?
///
/// "To anything" is the question the carrier check needs, and no established reader
/// answers it: [`provision_binding_at_param`] additionally filters the bound value to a
/// sort-like base, which is right for "which sort is the carrier" and wrong for "did the
/// author say" — a binding naming the provider's own type parameter fails that filter
/// while being perfectly written down.
///
/// BOTH SPELLINGS OF A BINDING, because a clause may use either. Named args are matched
/// on the parameter's own symbol and then on its short name, [`provision_binding_at_param`]'s
/// two-rung ladder, for the same reason: the two sides reach here through different
/// decoders and the short name is what both spell alike. POSITIONAL args are mapped onto
/// the declared parameters not already bound by name — the mapping `check_provider_requires`
/// performs over the same shape, and without it `provides VectorSpace[Vec3, Float]` would
/// read as binding nothing and be refused for writing its carrier first. MEASURED both
/// ways: with `C` declared first `provides Spec[Impl]` loads, and with the spec's OTHER
/// parameter declared first the same clause is refused, naming `C`.
///
/// THE TWO BRANCHES ASK SLIGHTLY DIFFERENT QUESTIONS, which is deliberate and is the
/// direction that cannot break a working program. The positional branch is restricted to
/// DECLARED type parameters by construction (it walks them); the named branch asks only
/// whether a binding carries that KEY, and does not additionally verify through
/// [`is_type_param_binding`] that the key names a type parameter of this spec. Gating it
/// was weighed and rejected: that helper resolves `<spec qn>.<name>`, so a provision
/// naming its spec through an ALIAS could fail the lookup and have a written binding
/// thrown away — a FALSE REFUSAL of a program that loads. What the looser reading can
/// cost is the opposite and smaller: a non-type-param binding whose key happens to share
/// the carrier parameter's short name would be read as the carrier, and the diagnostic
/// would be missed rather than wrongly raised. That shape needs one spec to own two
/// declarations at one qualified name, which the symbol table does not admit (WI-997).
fn written_spec_binds_param(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    spec_view: &Value,
    param: Symbol,
) -> bool {
    let want = short_name_of(kb.local_name_of(param));
    let named: Vec<Symbol> = spec_view.named_keys(kb);
    if named
        .iter()
        .any(|k| *k == param || short_name_of(kb.local_name_of(*k)) == want)
    {
        return true;
    }
    let ViewHead::Functor { pos_arity, .. } = spec_view.head(kb) else {
        return false;
    };
    // A `SortView` wrapper carries the spec base in `pos_args[0]`; a bare parameterized
    // term does not. The same skip `check_provider_requires` makes, on the same
    // discriminant ([`view_is_sort_view`], the one owner of it).
    let skip = usize::from(view_is_sort_view(kb, spec_view));
    let positionals = pos_arity.saturating_sub(skip);
    if positionals == 0 {
        return false;
    }
    // Each positional binds the next parameter no named binding pinned — so a mixed
    // `Spec[V = Vec3, Float]` assigns its positional to the next FREE parameter:
    // `KnowledgeBase::positional_param_slots`, the rule's one owner.
    let params: Vec<String> = sort_type_params_as_pairs(kb, kb.canonical_sort_sym(spec_sort))
        .iter()
        .map(|(p, _)| short_name_of(kb.local_name_of(*p)).to_string())
        .collect();
    KnowledgeBase::positional_param_slots(
        &params,
        |d| named.iter().any(|k| short_name_of(kb.local_name_of(*k)) == d),
        positionals,
    )
    .into_iter()
    .flatten()
    .any(|i| params[i] == want)
}

/// WI-431: the OPERATION symbol an instance fact binds for `op_short` among a
/// provision's `SortView` `bindings` (`pure = optionPure` ⇒ `optionPure`), or
/// `None` if `op_short` is not bound to an operation. The op-valued binding IS
/// the dictionary entry that backs the spec op — read at the fact-coverage check
/// (loader) and at spec-op dispatch (eval) through this one accessor. The bound
/// value's base symbol is read via `provides_spec_base_sym` (the same
/// op-discriminator `load::spec_binding_texts` uses); a type-valued binding
/// (`F = Option`, a `Sort`) yields `None`, so a plain type-only provision
/// (`provides Stream[T = X]`) never matches.
pub(super) fn instance_fact_op_in_bindings(
    kb: &KnowledgeBase,
    bindings: &[(Symbol, Value)],
    op_short: &str,
) -> Option<Symbol> {
    bindings.iter().find_map(|(key, value)| {
        if short_name_of(kb.qualified_name_of(*key)) != op_short {
            return None;
        }
        binding_op_symbol(kb, value)
    })
}

/// WI-431: the OPERATION symbol an instance-fact binding `value` denotes
/// (`pure = optionPure` ⇒ `optionPure`), or `None` when the binding is not
/// op-valued (a type binding `F = Option`, a `Sort`). The single op-discriminator
/// shared by fact-coverage (rule 1), eval dispatch (increment 2), and coherence
/// (rule 2): a binding backs a spec op iff its head symbol, read via
/// `provides_spec_base_sym`, is an `Operation`. Folding all three callers through this
/// one predicate keeps them
/// from disagreeing about what an op-valued binding is.
///
/// THE SLOT DECIDES, NOT THE VALUE (WI-974). A name can be an operation and a type at
/// once (WI-751: `sort Both … end` beside `operation Both(…)`), and its kinds cannot say
/// whether `F = Both` or `combine = Both` was written: the KEY can. So this answers by
/// membership — the operation the value names, if it names one — and every caller that can
/// meet a type binding drops a type-parameter key first ([`is_type_param_binding`]). It
/// asked for the keyword written FIRST, which read the pair by source order.
pub(crate) fn binding_op_symbol<V: TermView>(kb: &KnowledgeBase, value: &V) -> Option<Symbol> {
    crate::kb::load::provides_spec_base_sym_view(kb, value)
        .filter(|&s| kb.has_kind(s, crate::intern::SymbolKind::Operation))
}

/// WI-431 coherence (rule 2): true iff the provision's spec view binds AT LEAST
/// ONE operation — i.e. it is an INSTANCE FACT supplying a dictionary, not a
/// type-only provision (`provides Stream[T = X]`). Only instance facts
/// participate in dictionary coherence: a type-only provision contributes no
/// dispatch target, so it can never be the ambiguous one (and an existing
/// `provides` / type-only `fact` is never over-rejected).
pub(super) fn provision_binds_any_op(kb: &KnowledgeBase, spec_view: &Value) -> bool {
    match unwrap_spec_view_value(kb, spec_view) {
        Some((spec, bindings)) => {
            let spec_qn = kb.qualified_name_of(spec);
            bindings.iter().any(|(key, value)| {
                binding_op_symbol(kb, value).is_some() && !is_type_param_binding(kb, *key, spec_qn)
            })
        }
        None => false,
    }
}

/// WI-431 loader coverage: the bindings of a provision's spec view, decoded once, for
/// [`instance_fact_op_in_bindings`] to ask per spec operation — the instance-fact
/// backing for that op. Empty for a view this cannot unwrap.
pub(super) fn provision_bindings(
    kb: &KnowledgeBase,
    spec_view: &Value,
) -> SmallVec<[(Symbol, Value); 2]> {
    unwrap_spec_view_value(kb, spec_view)
        .map(|(_, bindings)| bindings)
        .unwrap_or_default()
}

/// WI-20261010-ANK4X — the PROVIDER of each provision of `spec_sort` (its `sort_ref`),
/// one per row and in relation order. Not where a row is — its carrier, which
/// [`ProvisionsOfSpec`] files rows by: `eq_derive`'s partial seed asks who wrote a `NonEq`,
/// and `type_value_derive`'s refusal who wrote a `TypeValue`.
pub(crate) fn providers_of_spec(kb: &KnowledgeBase, spec_sort: Symbol) -> Vec<Symbol> {
    provides_rows_of_spec(kb, spec_sort).map(|row| row.provider).collect()
}

/// WI-20261121-TV0PA — does `carrier`'s `PartialEq` hold only under conditions? Its own
/// provision's ([`provision_is_conditional`]) where it writes one, else that of a provision it
/// writes of a spec that provides `PartialEq` (`provides Eq[Self] :- Eq[T]`), which the
/// forwarded row is derived under — asked before that row exists, by `eq_derive`.
pub(crate) fn partial_eq_is_conditional(kb: &KnowledgeBase, carrier: Symbol, partial_eq: Symbol) -> bool {
    let pe = kb.canonical_sort_sym(partial_eq);
    let direct = provides_out_edges(kb, kb.canonical_sort_sym(carrier));
    if direct.contains(&pe) {
        return provision_is_conditional(kb, carrier, partial_eq);
    }
    direct
        .iter()
        .any(|&spec| sort_provides(kb, spec, partial_eq) && provision_is_conditional(kb, carrier, spec))
}

/// The sort ONE provision is about, canonical: the base of what it binds to `carrier_param`
/// (the spec's [`spec_carrier_param_or_sole`]), or its provider where it binds none there.
/// [`spec_op_suppliers_of_provider`]'s reading — a reader of the single carrier parameter,
/// which stage 2 of `docs/design/spec-carrier-set.md` moves (WI-20261122-CXR5B). The
/// derivations read [`ProvisionsOfSpec`] instead (WI-20261121-JE2MT).
fn row_about(kb: &KnowledgeBase, carrier_param: Option<Symbol>, row: &ProvidesRow) -> Symbol {
    kb.canonical_sort_sym(row.provided_at(kb, carrier_param))
}

/// WI-837 — how a spec op's impl reaches a carrier. The three routes are written in
/// three different syntaxes, so a diagnostic that lists candidates must say which is
/// which for the author to know what to delete — and only the witness has a name to
/// quote (an instance fact has none, proposal 058 §4.3, which is why
/// [`crate::kb::load::LoadError::MixedProviderKinds`] is its own variant).
#[derive(Clone, Copy)]
pub(crate) enum SupplyRoute {
    /// The carrier's OWN member (`Set.eq`) — the genuine override, WI-616.
    Own,
    /// A retroactive INSTANCE FACT's op-valued binding (`fact PartialEq[T = C,
    /// eq = cEq]` ⇒ `cEq`), WI-431 / WI-625 gap 2.
    Fact,
    /// A WITNESS SORT's own member (`sort CEq provides PartialEq[T = C]` with
    /// `CEq.eq`), WI-450.
    Witness(Symbol),
}

impl SupplyRoute {
    /// WI-1027 — could `resolve_inner`'s provision arbitration have WEIGHED this supplier
    /// against a rival? The predicate [`arbitrate_unarbitrated_supplier_tie`] turns into a
    /// verdict, kept here and EXHAUSTIVE so a fourth route cannot inherit an answer by
    /// silence — the whole cost of getting it wrong is refusing correct programs at load,
    /// which is what the six-fixture measurement in that function's doc discovered.
    ///
    /// The mechanism, per route, because it is a fact about the DISPATCH PATH and not
    /// about the syntax each route is written in:
    ///
    ///   * [`Self::Witness`] — TRUE. The provision is a candidate, and
    ///     `resolve_at_goal`'s supplier walk projects it to the witness's own member,
    ///     which IS this supplier. Nothing is lost, so tier 1,
    ///     tier 2 and `DispatchOutcome::Ambiguous` all see it.
    ///   * [`Self::Own`] — FALSE. It contributes no provision at all
    ///     (the carrier's scope holds its member whatever the provisions say), so it is
    ///     never a distinguishable candidate. It can still WIN, by being what the walk
    ///     answers when the chosen provision is carrier-keyed —
    ///     winning without ever having been weighed is exactly the defect.
    ///   * [`Self::Fact`] — TRUE since WI-20261025-7K84M. The provision is weighed, and
    ///     the projection now reads what its provider supplies ([`resolve_op_target_at`],
    ///     from `resolve_at_goal`), its binding included, where it took the provider's
    ///     table row and lost the binding to a same-named member of the carrier. A
    ///     binding beside that member is a tie the projection itself refuses
    ///     ([`DispatchOutcome::Unsupplied`]).
    pub(crate) fn weighed_by_provision_arbitration(&self) -> bool {
        match self {
            SupplyRoute::Witness(_) | SupplyRoute::Fact => true,
            SupplyRoute::Own => false,
        }
    }
}

/// WI-837 — ONE supplier of a spec op's impl for a carrier.
#[derive(Clone, Copy)]
pub(crate) struct SpecOpSupplier {
    /// The operation to dispatch to.
    pub(crate) target: Symbol,
    pub(crate) route: SupplyRoute,
}

impl SpecOpSupplier {
    /// WI-861 — the PROVIDER this supplier belongs to, which is what 058 §3.6's default
    /// rows name. The three routes map two ways and the split is the route's own:
    ///
    ///   * [`SupplyRoute::Witness`] carries the witness sort — a different sort from the
    ///     carrier by the definition of a witness ([`witness_dispatch_carrier`]).
    ///   * [`SupplyRoute::Own`] and [`SupplyRoute::Fact`] both belong to the CARRIER: an
    ///     own member is the carrier's own text, and a carrier-keyed instance fact's
    ///     `sort_ref` IS the carrier (`provision_supplier`'s `None` arm keys it there).
    ///
    /// THE TWO COLLAPSING IS LOAD-BEARING, not an approximation. A default names a
    /// provider, and a carrier's own member beside its own instance fact's binding is one
    /// provider saying two things — so both map to one symbol,
    /// [`crate::kb::defaults::default_among`] sees two hits, and the refusal stands. That is
    /// WI-1027's fixture 2 and it must not be broken by a rung that arbitrates between a
    /// provider and itself.
    pub(crate) fn provider(&self, carrier: Symbol) -> Symbol {
        match self.route {
            SupplyRoute::Own | SupplyRoute::Fact => carrier,
            SupplyRoute::Witness(w) => w,
        }
    }

    /// Render this candidate for an ambiguity diagnostic, naming its ROUTE.
    /// `op_short` is the spec op's short name, so the fact leg can echo the binding
    /// the author actually wrote (`eq = cEq`).
    pub(crate) fn render(&self, kb: &KnowledgeBase, op_short: &str) -> String {
        let target = kb.qualified_name_of(self.target);
        match self.route {
            SupplyRoute::Own => format!("the carrier's own member '{}'", target),
            SupplyRoute::Fact => {
                format!("an instance fact binding `{} = {}`", op_short, target)
            }
            // "supplying", not "its own member": a witness may name the impl either
            // as its own member or as an op-valued binding in the provision itself.
            SupplyRoute::Witness(w) => format!(
                "witness sort '{}' (supplying '{}')",
                kb.qualified_name_of(w),
                target
            ),
        }
    }
}

/// WI-837 — bucket EVERY provision of `spec_sort` that supplies spec op `spec_op`
/// (short name `op_short_sym`), of EITHER provider kind, under its CANONICAL DISPATCH
/// CARRIER. Appends into a caller-owned map so a caller sweeping several specs
/// (`PartialEq` then `Eq`) gets ONE dedup-by-target rule across the whole sweep:
/// two provisions naming one operation are one dictionary, not a conflict.
///
/// Keyed by dispatch carrier rather than answering one carrier at a time because a
/// provision's supplier is a function of the PROVISION — the carrier is what the
/// provision NAMES, not an input to reading it. Asking per carrier re-walks every
/// provision per sort, which MEASURED as this ticket's entire first-cut cost.
///
/// The multi-candidate dual of the selecting reader `instance_fact_op_binding` that
/// WI-20261025-7K84M deleted (carrier-keyed, first fact wins). Proposal 058 §4.9's
/// hardening rule is that a read which SELECTS goes loud on the second candidate, and that
/// one could not: it stopped at its first hit and never saw the witness kind. Consumer: the
/// semantic-eq dispatch index ([`crate::kb::load::EqDispatchIndex`]) — the one reader
/// with no later site to complain from, since equality dispatches from unification
/// where no instance can be selected — so it consumes this and refuses at LOAD.
/// WI-842's per-call reader [`spec_op_suppliers_for_carrier`] shares the
/// classification but not the bucketing, and refuses at the READ.
///
/// The witness leg reads the provider's own member through [`carrier_own_op`], NOT
/// the deleted `witness_op_for_carrier`'s bare read of the deleted short-name table: its pass 2
/// recorded the SPEC op itself under the short name for every provision that did not
/// override it, so a witness which merely INHERITS a defaulted `eq` would
/// report `PartialEq.eq` as its impl — and keying the eq index to the `SemEq` builtin
/// is an unbounded regress, not a dispatch. Filtering it agrees with the value-directed
/// route rather than diverging from it: a witness with no own member leaves the index
/// unkeyed, so `eq` answers structurally, exactly as running the inherited default does.
pub(crate) fn collect_spec_op_suppliers_by_carrier(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
    out: &mut std::collections::HashMap<Symbol, SmallVec<[SpecOpSupplier; 2]>>,
) {
    for row in provides_rows_of_spec(kb, spec_sort) {
        let (carrier_canon, suppliers) =
            provision_supplier(kb, spec_sort, spec_op, op_short_sym, &row, &|_| true);
        if suppliers.is_empty() {
            continue;
        }
        let bucket = out.entry(carrier_canon).or_default();
        for supplier in suppliers {
            push_supplier_deduped(kb, bucket, supplier);
        }
    }
}

/// WI-837 — how ONE provision supplies spec op `spec_op`, and to WHICH canonical
/// dispatch carrier: the carrier always, the supplier where the provision supplies one.
///
/// The ONE OWNER of the per-provision classification, read by every multi-candidate
/// walk: [`collect_spec_op_suppliers_by_carrier`] (all carriers at once, for the
/// load-time eq index), [`spec_op_suppliers_for_carrier`] (one carrier, for the
/// per-call value-directed dispatch) and [`spec_op_suppliers_of_provider`] (one
/// provider, for a dictionary). Extracted at WI-842 rather than copied: the walks
/// answering "who supplies this" differently is the shape that produced WI-838's
/// cross-kind blind spot, and the criterion has three delicate legs.
///
/// WI-20261025-ZAWX9 — `runnable` is the READER's test of a supplier, asked of each text
/// the provision writes, so a reader that cannot use one leaves the other standing: the
/// coherence readers pass a test that holds of every supplier. And a WITNESS that writes
/// BOTH — its own member and a binding in this provision — supplies both, which a reader
/// counts as two. It took the member first and the binding only where there was none: a
/// member the interpreter cannot run hid the binding (`sort W provides Desc[T = Leaf,
/// describe = otherDescribe]` beside a clause-defined `W.describe` answered the default's 1
/// by name and through a dictionary), and a member it can run hid it silently where the
/// same program over a receiver-less operation — whose provision is read as the witness's
/// own, its member route 1 — was refused as two (found by /code-review).
///
/// The carrier is returned beside a provision that supplies nothing.
pub(super) fn provision_supplier(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
    row: &ProvidesRow,
    runnable: &dyn Fn(Symbol) -> bool,
) -> (Symbol, SmallVec<[SpecOpSupplier; 2]>) {
    let op_short = kb.local_name_of(op_short_sym);
    let provider = row.provider;
    let bound = || {
        instance_fact_op_in_bindings(kb, &row.bindings(kb), op_short).filter(|&t| runnable(t))
    };
    let mut out: SmallVec<[SpecOpSupplier; 2]> = SmallVec::new();
    // KIND 2 — WITNESS SORT (WI-450): the dispatch carrier is what the provision
    // binds to the spec's carrier param, not the provider. `witness_dispatch_carrier`
    // is the ONE owner of what counts as a witness, shared with the load-time
    // coherence grouping so they cannot disagree; it returns `None` for a provider
    // that IS its own carrier, which is exactly KIND 1's case.
    //
    // KIND 1 — carrier-keyed INSTANCE FACT (WI-431): the dispatch carrier is the
    // provision's own `sort_ref`. The loader DERIVES a namespace-level
    // `fact Spec[T = Carrier, …]`'s `sort_ref` from the carrier binding, so this
    // covers both that shape and a carrier's own `provides Spec[…, eq = op]` block.
    match witness_dispatch_carrier(kb, spec_sort, provider, &row.spec_view) {
        // A WITNESS may name the impl EITHER WAY, so both legs are read: usually
        // as its own MEMBER (`sort W provides Spec[T = C]` with `W.op`), but
        // `sort W provides Spec[T = C, op = f]` also loads today and BINDS it.
        // Reading only the member leg dropped that provision on a silent
        // `continue` — its written `op = f` never keyed the index and equality
        // answered structurally with no diagnostic from anywhere.
        Some(c) => {
            let route = SupplyRoute::Witness(provider);
            // The witness's member as it supplies `c` (WI-20261126-Q1WE9): `Point.eq(a: Point,
            // b: Point)` is no supplier of `Other`'s `eq` for `Point provides PartialEq[T = Other]`.
            let own = witness_own_op(kb, provider, row.rid, spec_op, op_short_sym).filter(|&t| runnable(t));
            for target in own.into_iter().chain(bound()) {
                push_supplier_deduped(kb, &mut out, SpecOpSupplier { target, route });
            }
            (c, out)
        }
        // A carrier-keyed provision supplies only what it BINDS. Its
        // `carrier_own_op` is the CARRIER's own member — route 1's business, and
        // attributing it to the provision here would let a `provides Spec[T = C]`
        // block shadow a sibling `fact Spec[T = C, op = f]`'s binding, hiding the
        // very second candidate this walk exists to surface.
        None => {
            out.extend(bound().map(|target| SpecOpSupplier {
                target,
                route: SupplyRoute::Fact,
            }));
            (kb.canonical_sort_sym(provider), out)
        }
    }
}

/// WI-837 — append `cand` unless the bucket already holds its operation. Dedup is by
/// CANONICAL target: one qualified name can be interned under several Symbols (the
/// reason `canonical_sym` exists, and why the eq index keys entries under both
/// spellings), so a raw compare would let ONE operation reached through two interned
/// copies read as two candidates — refusing a correct program. Two provisions naming
/// one operation are one dictionary, not a conflict.
pub(crate) fn push_supplier_deduped(
    kb: &KnowledgeBase,
    bucket: &mut SmallVec<[SpecOpSupplier; 2]>,
    cand: SpecOpSupplier,
) {
    let target_canon = kb.canonical_sym(cand.target);
    if !bucket
        .iter()
        .any(|e| kb.canonical_sym(e.target) == target_canon)
    {
        bucket.push(cand);
    }
}

/// WI-842 — EVERY supplier of spec op `spec_op` for ONE carrier, from all three
/// routes, deduplicated by target. The per-carrier dual of
/// [`collect_spec_op_suppliers_by_carrier`]: same classification
/// ([`provision_supplier`]), same dedup, asked of one carrier because the caller is
/// the PER-CALL value-directed dispatch and has no whole-KB pass to hang an index on.
///
/// Proposal 058 §4.9's hardening rule — a read that SELECTS a provider's op goes
/// LOUD on the second candidate — is why this returns the whole list. It replaces
/// eval's `own .or_else(instance_fact_op_binding) .or_else(witness_op_for_carrier)`
/// chain, whose three `or_else` legs could not see past their first hit; the two
/// first-match readers that chain called (`witness_op_for_carrier` /
/// `witness_provision`) are DELETED rather than left beside this, so the first-match
/// witness read cannot come back.
///
/// ROUTE ORDER is the chain's own precedence (own member, then provisions in
/// `provides_rids_by_spec` order), so a single-candidate carrier resolves exactly
/// what it resolved before — the change is confined to what happens at a SECOND one.
///
/// It costs the chain's short-circuit: an `own` hit no longer skips the provision
/// walk, because skipping it is precisely how a second candidate stayed invisible.
/// The walk is over ONE spec's `provides_rids_by_spec` bucket, and MEASURED across
/// the suite's heaviest binary (1833 stdlib-loading tests, 592 value-directed
/// dispatches) the difference is inside the noise: 63.2 s → 63.7 s.
pub(crate) fn spec_op_suppliers_for_carrier(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carrier: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
) -> SmallVec<[SpecOpSupplier; 2]> {
    spec_op_suppliers_for_carrier_where(kb, spec_sort, carrier, spec_op, op_short_sym, &|_| true)
}

/// [`spec_op_suppliers_for_carrier`] with the reader's test of a supplier, which
/// [`provision_supplier`] asks of a witness's own member before its binding (WI-20261025-ZAWX9).
pub(crate) fn spec_op_suppliers_for_carrier_where(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    carrier: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
    runnable: &dyn Fn(Symbol) -> bool,
) -> SmallVec<[SpecOpSupplier; 2]> {
    let carrier_canon = kb.canonical_sort_sym(carrier);
    // ROUTE 1 — the carrier's OWN member, the genuine override (WI-616).
    let mut out: SmallVec<[SpecOpSupplier; 2]> =
        own_member_supplier(kb, carrier, spec_op, op_short_sym, runnable).into_iter().collect();
    // ROUTES 2 and 3 — a provision supplies it (instance fact / witness sort).
    for row in provides_rows_of_spec(kb, spec_sort) {
        let (c, suppliers) =
            provision_supplier(kb, spec_sort, spec_op, op_short_sym, &row, runnable);
        if c == carrier_canon {
            for supplier in suppliers {
                push_supplier_deduped(kb, &mut out, supplier);
            }
        }
    }
    out
}

/// Route 1 of both walkers: `carrier`'s own member for `spec_op` ([`carrier_own_op`]), where
/// the reader can use it.
fn own_member_supplier(
    kb: &KnowledgeBase,
    carrier: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
    runnable: &dyn Fn(Symbol) -> bool,
) -> Option<SpecOpSupplier> {
    carrier_own_op(kb, carrier, spec_op, op_short_sym)
        .filter(|&target| runnable(target))
        .map(|target| SpecOpSupplier {
            target,
            route: SupplyRoute::Own,
        })
}

/// WI-20261025-ZAWX9 — what ONE PROVIDER supplies for a spec operation, read by a
/// dictionary, which names its provider and nothing else (`Dictionary(…, impl: P)`).
pub(crate) enum ProviderSupply {
    /// The same suppliers at every application the provider provides the spec at — one
    /// application, in every program the suite holds. `carrier` is the sort it is about:
    /// the provider for a provision about itself, another sort for a witness's.
    Uniform {
        carrier: Symbol,
        suppliers: SmallVec<[SpecOpSupplier; 2]>,
    },
    /// The provider provides the spec at several applications and supplies the operation
    /// differently at them. A dictionary of the provider is one of them, and does not say
    /// which.
    PerApplication(SmallVec<[ProvisionApplication; 2]>),
}

/// One application a provider provides a spec at, with what it supplies there.
pub(crate) struct ProvisionApplication {
    /// The sort the application is about, canonical: its binding at the spec's single carrier
    /// parameter, or the provider ([`row_about`]) — the sort a supplier's route is read against,
    /// a W reader of `docs/design/spec-carrier-set.md` §4 still on that parameter.
    pub(crate) about: Symbol,
    /// The application's identity, its binding of every type-var ([`SpecApplication`]):
    /// `Box[E = Int64]` and `Box[E = String]` are two, and so are `Coll[C = Foo, Elem = Int64]`
    /// and `Coll[C = Foo, Elem = String]`.
    pub(crate) application: SpecApplication,
    pub(crate) suppliers: SmallVec<[SpecOpSupplier; 2]>,
}

/// WI-20261025-ZAWX9 — the suppliers of `spec_op` that `provider` writes, by the sort each
/// of its provisions is about: the PROVIDER dual of [`spec_op_suppliers_for_carrier_where`],
/// for a reader that holds a dictionary. Resolution chose the provider (or refused), so a
/// rival provision of the same carrier is not a candidate here.
///
/// The same legs, through the same owners: each provision `provider` writes of `spec_sort`,
/// read by [`provision_supplier`], and route 1, `provider`'s own member, which supplies at
/// every sort the provider provides the spec at — it is the carrier's own member where the
/// provision is about the provider, and the witness's where it is about another sort, as the
/// witness leg reads it. A provider with no provision of the spec of its own (the spec
/// reached through another it provides, `Int64` for `PartialOrd` through `Ord`) answers for
/// itself, by route 1.
///
/// GROUPED BY THE APPLICATION A PROVISION IS — its binding of every type-var of the spec
/// ([`SpecApplication`]), with its sort ([`row_about`]) — and not by [`provision_supplier`]'s
/// carrier: for a spec no operation of which receives on its parameter — `Desc { operation
/// name() }` — that is the provider for every provision, the carrier-as-artifact limit of
/// WI-450. A witness may provide one spec at several sorts (`sort W provides Holds[T = Int64]`
/// and `Holds[T = Money]`), each provision binding the operation its own way; pooled, a
/// dictionary at `A` ran the binding written for `B` (found by /code-review), and grouped by
/// the base sort alone, one at `Box[E = String]` answered at `Box[E = Int64]` (found by the
/// second). WI-20261122-CXR5B: grouped by the binding of the single carrier parameter, one
/// provider's `Coll[C = Foo, Elem = Int64, first = f1]` beside `Coll[C = Foo, Elem = String,
/// first = f2]` was one application supplying `first` twice, a tie refused at every call; it is
/// two, and the instance a call resolves names which (decision 1 of
/// `docs/design/spec-carrier-set.md`, its d5). A self-representing spec is one application per
/// provider (decision 7).
pub(crate) fn spec_op_suppliers_of_provider(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
    provider: Symbol,
    spec_op: Symbol,
    op_short_sym: Symbol,
    runnable: &dyn Fn(Symbol) -> bool,
) -> ProviderSupply {
    let provider_canon = kb.canonical_sort_sym(provider);
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    let carrier_param = spec_carrier_param_or_sole(kb, spec_sort);
    let self_representing = spec_is_self_representing(kb, spec_canon);
    // `row` is the application's provision, where there is one.
    let seed = |about: Symbol, row: Option<crate::kb::RuleId>| -> SmallVec<[SpecOpSupplier; 2]> {
        // At an application about another sort the member supplies it as the witness's does,
        // only where it fits at that provision (WI-20261126-Q1WE9, WI-20261126-QG6ZR); about the
        // provider, by the provider's own verdict, which its witness provisions do not reach
        // (WI-20261126-DHB0C).
        let witness_row = row.filter(|_| about != provider_canon);
        provision_own_op(kb, provider, witness_row, spec_op, op_short_sym)
            .filter(|&t| runnable(t))
            .map(|target| SpecOpSupplier {
                target,
                route: match witness_row {
                    Some(_) => SupplyRoute::Witness(provider),
                    None => SupplyRoute::Own,
                },
            })
            .into_iter()
            .collect()
    };
    let mut applications: SmallVec<[ProvisionApplication; 2]> = SmallVec::new();
    for row in provides_rows_of_provider(kb, provider) {
        if kb.canonical_sort_sym(row.spec_base) != spec_canon {
            continue;
        }
        // A self-representing spec's provision is about its provider, whatever it binds
        // (decision 8): one application per provider, as [`SpecApplication`] reads it.
        let about = if self_representing { provider_canon } else { row_about(kb, carrier_param, &row) };
        let application = SpecApplication::of_view(kb, spec_sort, &row.spec_view);
        let at = match applications
            .iter()
            .position(|a| a.about == about && a.application.same(kb, &application))
        {
            Some(at) => at,
            None => {
                applications.push(ProvisionApplication {
                    about,
                    application,
                    suppliers: seed(about, Some(row.rid)),
                });
                applications.len() - 1
            }
        };
        let (_, suppliers) =
            provision_supplier(kb, spec_sort, spec_op, op_short_sym, &row, runnable);
        for supplier in suppliers {
            push_supplier_deduped(kb, &mut applications[at].suppliers, supplier);
        }
    }
    if applications.is_empty() {
        applications.push(ProvisionApplication {
            about: provider_canon,
            application: SpecApplication::of_bindings(kb, spec_sort, &[]),
            suppliers: seed(provider_canon, None),
        });
    }
    let same_targets = |a: &[SpecOpSupplier], b: &[SpecOpSupplier]| {
        a.len() == b.len()
            && a.iter()
                .all(|x| b.iter().any(|y| kb.canonical_sym(x.target) == kb.canonical_sym(y.target)))
    };
    if applications
        .iter()
        .all(|a| same_targets(&a.suppliers, &applications[0].suppliers))
    {
        let first = applications.swap_remove(0);
        ProviderSupply::Uniform {
            carrier: first.about,
            suppliers: first.suppliers,
        }
    } else {
        ProviderSupply::PerApplication(applications)
    }
}

/// WI-20261025-7K84M — the bindings of `provider`'s one VIEW of `spec_sort` at the application
/// the provision `row` is (§8.7, *One carrier declaring one spec twice*: provisions that agree
/// are merged into one view): `row`'s own first, then those of every other provision of the
/// spec `provider` writes at the same application, grouped as
/// [`spec_op_suppliers_of_provider`] groups them. The backing check reads it, so a binding
/// written in a `namespace Leaf` entry backs the provision written in `Leaf`'s body, as the
/// dispatch through either reads it. It read `row`'s own bindings, and refused that pair
/// "backs no operation" on every route.
pub(super) fn merged_provision_bindings(
    kb: &KnowledgeBase,
    provider: Symbol,
    spec_sort: Symbol,
    row: crate::kb::RuleId,
    spec_view: &Value,
) -> SmallVec<[(Symbol, Value); 2]> {
    let mut out = provision_bindings(kb, spec_view);
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    let at = SpecApplication::of_view(kb, spec_sort, spec_view);
    for other in provides_rows_of_provider(kb, provider) {
        if other.rid != row
            && kb.canonical_sort_sym(other.spec_base) == spec_canon
            && SpecApplication::of_view(kb, spec_sort, &other.spec_view).same(kb, &at)
        {
            out.extend(provision_bindings(kb, &other.spec_view));
        }
    }
    out
}

/// True iff the operation `op_short` (declared by the provided spec, as
/// `spec_op`) is backed for carrier `X`. See [`check_provider_operations`] for
/// the backing kinds. Conservative: any one source suffices.
///
/// MATCHED BY SHORT NAME, and that is still all this function asks. Whether the
/// member so matched actually FITS the spec operation — arity, parameter types and
/// order, return type — is [`check_member_signature`]'s question (WI-20260822-1MAGR),
/// asked in [`check_override_refinement`] and asked exactly where this function's
/// spec-op candidate contributes nothing, i.e. where the member is the only backing
/// there is. The two are not a drift: this one asks "can the evaluator run something
/// under this name for this carrier", and that one asks "is what it would run the
/// operation the provision claims".
///
/// WI-818 — "backed" means **EXECUTABLE**: a runnable body, or a builtin. A RULE
/// does not count, and that is the whole point of the ticket.
///
/// A spec is ABSTRACT, and so is an operation it only declares. A `rule` on the
/// spec (`rule head(?s) = fst(?p) :- splitFirst(?s) = some(?p)`) is a LAW relating
/// that abstract operation to another — it says what `head` MEANS, not how to
/// compute it for any particular carrier. The implementation is the PROVIDER's
/// job. This check exists to enforce exactly that obligation on a concrete
/// carrier, so admitting a law as if it discharged the obligation made the check
/// certify something it had not verified: the program loaded clean and then died
/// at run time with `UnknownOperation`, because the evaluator can only dispatch to
/// a body or a builtin — it cannot run a rule.
///
/// MEASURED, and the stdlib was the proof: with the rule legs admitted,
/// `List`/`MappedStream`/`FilteredStream` all passed this check for
/// `Stream.head`/`tail`/`headOption` while `head(cons(7, nil))` failed at run time
/// with `UnknownOperation { "head" }` — no user code involved. Dropping the rule
/// legs turns those three carriers × three operations into the load errors they
/// always should have been, which is why this change ships WITH executable
/// backing for them: default BODIES over `splitFirst` on the Stream spec (the
/// WI-362 pattern `isEmpty` already used, `tail`'s row gaining the guarded
/// `Error[EmptyStream]` it always incurred) plus `List`'s own `head`/
/// `headOption` overrides (WI-444).
///
/// This does NOT make the laws pointless: they remain the specification `head`
/// is proved against, and `Stream`'s own default BODIES (`isEmpty`/`takeN`/
/// `collect`, the WI-362 pattern) still back their ops — a spec-level default
/// body is runnable, so a carrier may still inherit it and supply nothing.
pub(super) fn op_backed(
    kb: &mut KnowledgeBase,
    carrier: Symbol,
    carrier_qn: &str,
    spec_op: Symbol,
    application: Option<&SpecApplication>,
    op_short: &str,
    host_realized: bool,
) -> bool {
    // Candidate definition symbols: the spec op itself, what the supplier walk answers at
    // the provision's application (the carrier's own member, a binding, a witness's member,
    // a member the derivation supplies, or the spec's default), and the carrier's own op by
    // QN. A WALK THAT REFUSES backs the provision as far as this check goes: two
    // implementations are a tie, refused where the dictionary is built and by the derivation
    // check, and "backs no operation" would be the wrong refusal. NO namespace-level
    // candidate: that leg existed
    // for the relational-rule shape (head functor `{namespace}.op`), which
    // WI-818 made non-backing — and a namespace-level operation BODY at
    // `{ns}.{op_short}` must not count either, because no dispatch route
    // (the walk, an instance-fact binding, a witness sort) can ever route a
    // spec-op call to it: counting it certified programs that loaded clean and
    // died at run time with `OperationBodyMissing` (measured; the review probe
    // is pinned as `ns_level_body_is_not_backing`).
    let mut cands: SmallVec<[Symbol; 4]> = SmallVec::new();
    cands.push(spec_op);
    if let Some(s) = kb.try_resolve_symbol(&format!("{carrier_qn}.{op_short}")) {
        cands.push(s);
    }
    // WI-818: the EXECUTABLE kinds, and only those. A rule under `c` — whether an
    // equational law (`eq(op(args), rhs)`) or a relational clause
    // (`op(args, r) :- body`) — is not something the evaluator can dispatch to, so
    // it no longer reads as backing. WI-876 added the `operation_map` leg to the
    // shared [`op_is_executable`], so a member realized by the host counts here for
    // the SAME reason a builtin does — for a candidate that IS the carrier's.
    //
    // THE SPEC OP IS A WEAKER CANDIDATE, and deliberately so (WI-931). A default
    // BODY or a resolver BUILTIN on it is code every provider genuinely runs, so
    // either backs the carrier. A HOST MAPPING on it does not:
    // [`KnowledgeBase::is_host_mapped_op`] is a flat set with no carrier dimension,
    // so counting it would certify EVERY carrier of the spec the moment ONE
    // `operation_map` named the spec's own member. That is WI-876's defect A — the
    // half that being genuinely polymorphic does NOT answer, since it is about a
    // load-time claim rather than a wrong answer at run time.
    //
    // MEASURED on the first cut of `rustland/anthill-stl/anthill/persistence.anthill`:
    // with the spec-level `operation_map` counted here, an arbitrary
    // `entity ZzNotAStore(v: Int64)` claiming `fact NonMonotonicStore[ZzNotAStore]`
    // LOADED CLEAN, as did a reinstated `SqlStore` that no host implements.
    //
    // Keyed on the SYMBOL, not on which slot it arrived in: the walk answers the
    // spec's own member for a carrier that overrides nothing, so the spec op reaches
    // the carrier slot too and a
    // position-based test would be bypassed by the very case it exists to catch
    // (measured — the first fix was position-based and changed nothing).
    //
    // A mapping says the OPERATION has an implementation; it never says a given
    // CARRIER is realized. That second question has its own declaration — an
    // `anthill.realization.Implementation` fact, which
    // [`check_provider_operations`] consults before it ever reaches this function.
    let spec_op_canon = kb.canonical_sym(spec_op);
    let backs = |c: Symbol| {
        if kb.canonical_sym(c) == spec_op_canon {
            kb.is_builtin(c) || op_has_runnable_body(kb, c)
        } else {
            op_is_executable(kb, c)
        }
    };
    // The two candidates read off the declarations first: they back nearly every provision
    // of every load, and the walk is the expensive leg (`check_provider_operations` reads every
    // provision at every load).
    if cands.iter().any(|&c| backs(c)) {
        return true;
    }
    match resolve_op_target_at(kb, carrier, spec_op, application) {
        Ok(t) if backs(t) => return true,
        Ok(_) => {}
        Err(_) => return true,
    }
    // WI-880 — the SPEC-LEVEL mapping, admitted for a HOST-REALIZED carrier and for
    // no other. It is the leg the paragraph above refuses in general, and the two
    // rules are not in tension: the objection there is that a flat mapping set has no
    // carrier dimension, so counting it unconditionally certifies every carrier of the
    // spec. `host_realized` IS that carrier dimension — an
    // `anthill.realization.Implementation` fact naming this carrier, the program's own
    // declaration that a host artifact realizes it — and the two claims compose
    // exactly: the artifact realizes the carrier, the mapping says the operation has a
    // host implementation, so this carrier's operation is implemented.
    //
    // THIS IS WHAT THE WHOLESALE SKIP USED TO DO, minus the part that was wrong. It is
    // what keeps `anthill.persistence.filesystem.FileStore` loading: its six storage
    // operations are genuinely polymorphic (one rust function per operation, resolving
    // the store VALUE to its registered mirror), so `persistence.anthill` maps them
    // once on the SPEC and there is no per-backend function to name — measured, the
    // three filesystem backends are the whole population that needs this leg, and
    // without it they lose `retract`/`update`/`retrieve`.
    //
    // `ZzNotAStore` STAYS REFUSED, which is the WI-931 measurement this must not undo:
    // an arbitrary `entity ZzNotAStore(v: Int64)` claiming `fact
    // NonMonotonicStore[ZzNotAStore]` has no `Implementation` fact, so `host_realized`
    // is false and the spec mapping is not offered to it.
    host_realized && kb.is_host_mapped_op(spec_op)
}

/// WI-885 — is `op`, supplied by a provision for a spec operation, defined by `@[simp]`
/// equations and by nothing a dispatch can run? The equation rewrites a call that NAMES
/// the member where the carrier is known (§5.3); a dispatch invokes no equation.
///
/// `simp_subjects` is [`simp_equation_subjects`](crate::kb::simp_rewrite::simp_equation_subjects),
/// built once per check: this runs on the success path of every load, and asking it first
/// keeps every member no `@[simp]` equation rewrites to one hash probe. `host_claimed` is
/// the `@[host_implemented]` set, built on first use as the declaration check builds it.
///
/// Runnable is a body, a resolver builtin, a host mapping or `Error.reify`'s frame — and,
/// for the `eq` a carrier's equality dispatches to, its CLAUSES, which the eval→SLD bridge
/// proves (WI-625). Two members have a refusal of their own, which this does not repeat:
/// one whose body the loader refused (WI-605) and one claimed `@[host_implemented]` whose
/// mapping is missing (`HostImplementedUnsupplied`) — "give it a body" would contradict
/// either. And an `eq` with no clause whose owner cannot be provided (a namespace, a sort
/// with constructors), declared in THIS load, is refused at its declaration, `@[simp]` or
/// not (`check_operations_have_a_definition`); one an earlier load declared is not judged
/// there again — it was not an `eq` dispatch target until a later provision bound it — so
/// it is judged here.
///
/// Anything else is left alone, deliberately: a member merely declared, or defined by
/// clauses, is what WI-876's gate reads as absent — the same-short-name collision (`sub`
/// ↔ `Numeric.sub`) — and a member nothing defines is the declaration check's. That
/// includes the `eq` of a sort that may be provided and provides `PartialEq` itself, left
/// with no body and no clause — unless the host makes the sort's values, which the
/// declaration check refuses (`UnprovidableOwner::HostValued`). Of any other such sort with
/// no provider nothing makes a value for a comparison to reach that `eq` with: no
/// constructor, and a host result at it is refused for want of a provider to pair it with
/// (proposal 073 §2). WI-20261201-TX62Q removed the load-time check that refused such a
/// comparison where it was written: it read a second definition of "defined", and refused
/// an `eq` written by cases.
pub(super) fn defined_by_simp_alone(
    kb: &KnowledgeBase,
    op: Symbol,
    simp_subjects: &std::collections::HashSet<Symbol>,
    host_claimed: &mut Option<std::collections::HashSet<Symbol>>,
) -> bool {
    let canon = kb.canonical_sym(op);
    if !simp_subjects.contains(&canon) {
        return false;
    }
    // Both spellings: the side tables are keyed by the symbol a declaration landed on,
    // and a binding or the supplier walk may hand back another interning of it.
    let backed_or_refused = |s: Symbol| {
        kb.op_body_node(s).is_some()
            || kb.op_bodies_refused.contains(&s)
            || kb.is_builtin(s)
            || kb.is_host_mapped_op(s)
    };
    if backed_or_refused(op) || backed_or_refused(canon) || kb.is_reify_operation(canon) {
        return false;
    }
    let declared_in_this_load =
        kb.op_decl_sites.contains_key(&op) || kb.op_decl_sites.contains_key(&canon);
    // A host carrier's own `eq` is the declaration check's, `@[simp]` or not
    // (WI-20261201-TX62Q): reported there, it is not reported here again.
    if declared_in_this_load && crate::kb::load::host_valued_carrier_of_eq(kb, op).is_some() {
        return false;
    }
    if kb.is_carrier_eq_member(op) {
        let clauses = kb.has_clauses_under(op) || kb.has_clauses_under(canon);
        if clauses || (declared_in_this_load && spec_op_parent_sort(kb, op).is_none()) {
            return false;
        }
    }
    !host_claimed
        .get_or_insert_with(|| crate::kb::op_info::host_implemented_operations(kb))
        .contains(&canon)
}

/// Top functor symbol of a term head — a `Fn` functor, or a bare `Ref`/`Ident`.
pub(crate) fn head_functor_sym(kb: &KnowledgeBase, tid: TermId) -> Option<Symbol> {
    match kb.get_term(tid) {
        Term::Fn { functor, .. } => Some(*functor),
        Term::Ref(s) | Term::Ident(s) => Some(*s),
        _ => None,
    }
}

/// Qualified name an `Implementation.target` field points at — a `String`
/// literal (`emit_implementation_fact`'s shape) or a sort reference.
pub(super) fn impl_target_qn(kb: &KnowledgeBase, target: TermId) -> Option<String> {
    match kb.get_term(target) {
        Term::Const(Literal::String(s)) => Some(s.clone()),
        Term::Ref(s) | Term::Ident(s) => Some(kb.qualified_name_of(*s).to_string()),
        Term::Fn { functor, .. } => Some(kb.qualified_name_of(*functor).to_string()),
        _ => None,
    }
}

/// Build the `requires` sub-goals for the provider-side check (WI-356).
/// Walks `spec`'s **direct** `requires`, instantiating each clause at the
/// provision's σ. WI-857 made this the producer of the dictionary's SPEC HALF too
/// ([`dict_sub_goals`]) — one walk for the check and the dictionary, so a
/// requirement the load verified is the requirement the dictionary carries. Distinct
/// from [`candidate_provider_sub_goals`] (the resolver's
/// impl-side template) in that σ is keyed by short **name**, not symbol: the
/// stdlib shorthand `requires Eq[T]` stores the binding value as the
/// *required* spec's own param (`Eq.T`), tied to the enclosing param only by
/// the shared short name `T`; a symbol-keyed substitution (what the resolver
/// uses, where the requires values reference the impl's *own* params) never
/// reaches it. Matching by name grounds `Eq[T] → Eq[T=Int]` from an
/// `Ord[T=Int]` provision. A requires-param the provision leaves unbound
/// stays as its original type-param ref — the caller (`check_provider_requires`)
/// inspects each goal and only resolves the *fully concrete* ones precisely,
/// falling back to a base-level existence check otherwise (the unbound shape
/// can't be matched against ground facts — see `dispatch_values_match`). The
/// carrier never discriminates here (WI-350): these are by-binding sub-goals,
/// so `carrier` is `None`.
pub(super) fn provider_requires_subgoals(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    sigma: &[(String, Value)],
    // The rigids of the frame the goals are asked in (`SigmaCtx::param_rigids`). A row
    // parameter of `spec` held here is the frame's OWN row — a goal issued inside the
    // spec's own body — not an omission, and is kept (found by /code-review).
    rigid_params: &[(VarId, TermId)],
) -> Vec<SortGoal> {
    let chain = direct_requires_chain(kb, spec);
    let mut goals = requires_chain_goals(kb, &chain, &|kb, v| subst_requires_value(kb, v, sigma));
    // WI-20260925-4ZZKZ — AN EFFECT ROW σ LEFT AT `spec`'S OWN PARAMETER IS OMITTED, and
    // so is non-discriminating, exactly as a goal that never named it (WI-387). The
    // loader normalizes an omitted binding to the spec's own parameter
    // (`provides PersistentCollection[C = …, Element = …]` carries `Effect = Effect`), so
    // `PersistentCollection requires Iterable[…, E = Effect]` reached the resolver SPELLED
    // — `E = PersistentCollection.Effect` — and was compared against a provider's
    // `E = {}` as though it were a row, refusing a carrier that provides exactly that
    // (MEASURED: the wn9p8 / tx0g6 / wi456_no_scope spec halves). Only a ROW: an omitted
    // TYPE parameter discriminates (WI-387), and a spelled one already fails every
    // concrete head.
    //
    // ON THE RESOLVER'S HOT PATH (every `dict_sub_goals`), so the common case allocates
    // nothing: a binding is looked at only when its value names one of `spec`'s own
    // parameters, compared by qualified name (one parameter can be interned twice), and
    // only such a binding pays the row test.
    let own: SmallVec<[Symbol; 4]> = kb.type_param_syms_of(spec).iter().copied().collect();
    if own.is_empty() {
        return goals;
    }
    for goal in &mut goals {
        let required = goal.spec_sort;
        let mut i = 0;
        while i < goal.bindings.len() {
            let (k, v) = &goal.bindings[i];
            let k = *k;
            let spec_own_param = view_ref_symbol(kb, v).is_some_and(|s| {
                own.iter()
                    .any(|p| kb.qualified_name_of(*p) == kb.qualified_name_of(s))
                    && !type_param_global_var(kb, s)
                        .is_some_and(|var| rigid_params.iter().any(|(r, _)| *r == var))
            });
            if spec_own_param {
                let name = kb.local_name_of(k).to_string();
                if sort_param_is_effect_row(kb, required, &name) {
                    goal.bindings.remove(i);
                    continue;
                }
            }
            i += 1;
        }
    }
    goals
}

/// WI-20260923-32XFQ — a `requires` chain as the sub-goals it asks: one [`SortGoal`] per
/// entry, IN CHAIN ORDER, each type-parameter binding's value rewritten by `substitute`
/// (op-bindings — the auto-bound `eq`, `neq`, … — constrain no resolution and are
/// dropped). The one decode under the provider's two sub-goal walks, which differed only
/// in the chain they read and the σ they apply: [`provider_requires_subgoals`] (the spec's
/// direct chain, σ by short NAME) and `instantiate_provider_entries` (the provider's
/// chain, σ by SYMBOL). The carrier never discriminates a by-binding sub-goal (WI-350).
///
/// WI-857: THE WALK IS POSITIONAL, because it produces a dictionary's halves and not only
/// a load check's goals, so an entry is never dropped — dropping one would shift every
/// later slot into it. The chain it walks holds no effect row's `EffectsRuntime` anchor
/// ([`effects_runtime_sym`]).
///
/// An entry whose spec has no readable head KEEPS ITS SLOT too, and the slot is a GUESS: a
/// bindings-free goal is one every provider matches, so it is RESOLVABLE, and resolving is
/// the concern — not indexing. In `check_provider_requires` empty bindings make `concrete`
/// vacuously true, so a previously-skipped entry would be resolved and could raise a load
/// error; in the provider half an unresolvable one fails the whole dispatch. MEASURED
/// UNREACHABLE: a probe on this branch across the `anthill-core` suite hit it ZERO times —
/// a `requires` clause's spec is always a `SortView`, a bare ref or an ident. The assert
/// says so, and fires if that ever stops being true, rather than letting a guessed goal
/// decide a load.
///
/// WI-20261003-QGVB1 — A SLOT THE CLAUSE LEAVES OPEN IS SAID by the provision that answers
/// the requirement ([`complete_open_slots_at_carrier`]). `requires Storage[C = P]` leaves
/// `Key` and `Val` unwritten, which is `Storage[C = P, Key = ?, Val = ?]` (kernel-language
/// §8.1), held as no binding ([`unwritten_requires_slots`]). Asked at the spec's own
/// parameter, the goal at `P = MemStore` held the rigid `Storage.Key` against `MemStore`'s
/// `Key = String` and no provider answered it: the provision of the requiring spec was
/// refused, and a call on its carrier could not build the dictionary (MEASURED, both
/// spellings).
///
/// WI-20261020-DNX0E — and a provision's CONDITION is read so too: `Wrap provides Shows[T =
/// T] :- Pairish[A = T]` leaves `Pairish`'s `B` unwritten, and the goal asked without it
/// matched no provision (MEASURED: `Shows.show(dog)` refused "unresolved: Pairish[A = Dog]"
/// where the same bound written `requires Pairish[A = T]` answered).
pub(super) fn requires_chain_goals(
    kb: &mut KnowledgeBase,
    chain: &[RequiresEntry],
    substitute: &impl Fn(&mut KnowledgeBase, &Value) -> Value,
) -> Vec<SortGoal> {
    chain
        .iter()
        .map(|entry| {
            let mut goal = requirement_goal(kb, entry, substitute);
            let open = goal.left_open.clone();
            if !open.is_empty() {
                complete_open_slots_at_carrier(kb, &mut goal, &open);
            }
            goal
        })
        .collect()
}

/// One entry of [`requires_chain_goals`]: its goal at `substitute`, the slots it leaves open
/// held [`SortGoal::left_open`] and not yet said.
pub(super) fn requirement_goal(
    kb: &mut KnowledgeBase,
    entry: &RequiresEntry,
    substitute: &impl Fn(&mut KnowledgeBase, &Value) -> Value,
) -> SortGoal {
    let required = entry.required_sort;
    // Loud in every build: an entry's sort is read off its spec where the entry is made, so a
    // spec that reads no head beside a sort is two decoders disagreeing, and a goal at the sort
    // with no bindings would be a guess at the dictionary slot. Whoever wrote the row — the
    // loader, or a host through the knowledge base's API — one whose spec reads no base is
    // skipped where its entry is made (`stated_sort_requires`), and every spec that base
    // reader reads, this one reads too. MEASURED 2026-12-21: never met by the suite (a debug
    // assertion until then, on in every test build) nor by a program's own `SortRequiresInfo`
    // row of six spec shapes — refused at load since (§5.1).
    let Some((_, entry_bindings)) = unwrap_spec_view_value(kb, &entry.spec) else {
        panic!(
            "WI-857: `requires {}` has no readable spec head — the dictionary slot \
             for it would be a bindings-free guess",
            kb.qualified_name_of(required),
        );
    };
    let spec_qn = kb.qualified_name_of(required).to_string();
    let mut bindings: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    for (k, v) in &entry_bindings {
        if !is_type_param_binding(kb, *k, &spec_qn) {
            continue;
        }
        let substituted = substitute(kb, v);
        bindings.push((*k, substituted));
    }
    let carrier = match entry.supply {
        SupplySource::SlotWitness { slot } => Some(slot_witness_carrier(kb, slot, substitute)),
        SupplySource::Required
        | SupplySource::SelfSupplied
        | SupplySource::FromParam { .. }
        | SupplySource::Instance { .. } => None,
    };
    SortGoal {
        spec_sort: required,
        bindings,
        carrier,
        left_open: unwritten_requires_slots(kb, required, &entry_bindings),
    }
}

/// WI-20261130-C77F3 — the provider a slot condition (`O: Ord[T]`) is asked at: the
/// provider's named slot `slot`, through `substitute` — the witness the carrier's type binds
/// there (`SortedSet[T = String, O = ByLength]`'s `ByLength`). The goal is then answered by
/// that provider's provisions and no other's (`collect_provides_candidates`' carrier filter).
///
/// A slot the substitution leaves a parameter — the carrier's `O` is a type parameter of an
/// enclosing declaration, or the provision is read at its own parameters — names no provider:
/// the carrier is that parameter, which no provision is by, so the goal is answered by none.
/// Refused, then, not searched: a search answers `Ord[T = String]` by `String`'s own provision
/// whatever `O` is.
fn slot_witness_carrier(
    kb: &mut KnowledgeBase,
    slot: Symbol,
    substitute: &impl Fn(&mut KnowledgeBase, &Value) -> Value,
) -> GoalCarrier {
    let reference = Value::term(kb.make_sort_ref(slot));
    let witness = substitute(kb, &reference);
    let Some(head) = sort_functor_of_view(kb, &witness) else {
        return GoalCarrier {
            at_slot: true,
            ..GoalCarrier::bare(slot)
        };
    };
    let head = kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head));
    GoalCarrier {
        sort: head,
        args: receiver_type_args(kb, &witness),
        at_slot: true,
    }
}

/// WI-20261003-QGVB1 / WI-20261020-DNX0E — the type parameters of `required` a requirement's
/// `bindings` leave open: those no binding names. A slot a clause does not write, or writes
/// `?` ([`is_written_wildcard`]), is held as NO binding — by the loader for a sort's clause
/// and a provision's condition, by `normalize_op_requires_entry` for an operation's — so
/// nothing written reads as one. Held as `required`'s own parameter, it was the term
/// `Mark[T = T]` written inside `Mark` makes, and that clause was read as `Mark` at any `T`
/// (MEASURED: a provision's condition, and a contract substituted to `Named[T = Named.T]`).
///
/// A requirement that writes NO parameter (a bare `requires Desc`) leaves nothing open: it
/// names no instantiation (WI-20260921-3G1YT), and a goal that writes none is answered by no
/// one provision (`left_out_of`), so there is nothing the rest could say.
pub(super) fn unwritten_requires_slots(
    kb: &KnowledgeBase,
    required: Symbol,
    bindings: &[(Symbol, Value)],
) -> SmallVec<[Symbol; 2]> {
    let params = kb.type_param_syms_of(required);
    let written = |p: Symbol| {
        let short = short_name_of(kb.local_name_of(p));
        bindings
            .iter()
            .any(|(k, _)| short_name_of(kb.local_name_of(*k)) == short)
    };
    if !params.iter().any(|p| written(*p)) {
        return SmallVec::new();
    }
    params.iter().copied().filter(|p| !written(*p)).collect()
}

/// WI-20261003-QGVB1 — is the binding `v` of a `requires` clause written `?`: an anonymous
/// variable that no other of its `bindings` names? Such a slot is unwritten (kernel-language
/// §8.1), and is held as the clause's unwritten slots are. `?_` written twice is one variable
/// that ties two slots, and a parameter's own variable — a row tail — is no `?` whatever it is
/// named: both stay as written.
pub(crate) fn is_written_wildcard(
    kb: &KnowledgeBase,
    v: &Value,
    bindings: &[(Symbol, Value)],
) -> bool {
    let ViewHead::Var(Var::Global(x)) = v.head(kb) else {
        return false;
    };
    if kb.is_canonical_type_param_var(x) || !value_is_anonymous_wildcard(kb, v) {
        return false;
    }
    bindings
        .iter()
        .filter(|(_, w)| kb.collect_vars(w).contains(&x))
        .count()
        == 1
}

/// WI-20261003-QGVB1 — the bindings of a requirement that write their slot: each but those
/// written `?` ([`is_written_wildcard`]), which are slots left unwritten. The one reading for
/// every clause kind: a sort's (`resolve_requires_bindings`), an operation's
/// (`normalize_op_requires_entry`) and a provision's condition ([`without_written_wildcards`]).
pub(crate) fn bindings_written(
    kb: &KnowledgeBase,
    bindings: &[(Symbol, Value)],
) -> Vec<(Symbol, Value)> {
    bindings
        .iter()
        .filter(|(_, v)| !is_written_wildcard(kb, v, bindings))
        .cloned()
        .collect()
}

/// WI-20261020-DNX0E — a provision's lowered condition `spec` with each binding written `?`
/// left out ([`bindings_written`]), as `resolve_requires_bindings` leaves one out of a sort's
/// clause: `:- Pairish[A = T, B = ?]` is `:- Pairish[A = T]`. Kept, the variable was asked as
/// a type and matched no provision (MEASURED: "unresolved: Pairish[A = Dog, B = ?]").
pub(crate) fn without_written_wildcards(kb: &mut KnowledgeBase, spec: Value) -> Value {
    let ViewHead::Functor {
        functor, pos_arity, ..
    } = spec.head(kb)
    else {
        return spec;
    };
    if !is_sort_view_functor(kb, functor) {
        return spec;
    }
    let named = view_named_children(kb, &spec);
    let kept = bindings_written(kb, &named);
    if kept.len() == named.len() {
        return spec;
    }
    let pos = view_pos_children(kb, &spec, pos_arity).into_vec();
    kb.fn_value(functor, pos, kept)
}

/// WI-20261003-QGVB1 — the `open` slots of a requirement's goal as the provisions answering the
/// rest say them ([`open_slots_said`]): `Storage[C = MemStore]` is asked as `Storage[C =
/// MemStore, Key = String, Val = Int64]` where `MemStore` provides `Storage` at those, so the
/// goal names the instance the dictionary is built at. A slot the one provision leaves to a
/// parameter of its own the written slots do not fix is read at the goal's carrier, as a call
/// of the spec's own operation on it reads it ([`spec_instance_at_receiver`]): a variable of
/// the call where the carrier leaves the parameter out.
///
/// A slot nothing says stays [`SortGoal::left_open`]: no provision matches the goal then (an
/// omitted type parameter discriminates, WI-387), and it is refused where no provision answers
/// the rest and where two answer it naming different types for the slot; a scope entry that
/// writes it still covers it.
///
/// `open` are the slots to say, of the goal's `left_open`: all of them for a requirement asked
/// whole, the one member a projection reads ([`member_through_lending_requirement`]), which
/// another slot the provisions name apart does not make unread. Said, a slot takes its place in
/// the goal's canonical order (the spec view's, which the clause it was held in by had), so the
/// goal is the same goal however it was written.
pub(super) fn complete_open_slots_at_carrier(
    kb: &mut KnowledgeBase,
    goal: &mut SortGoal,
    open: &[Symbol],
) {
    debug_assert!(
        open.iter().all(|o| goal.left_open.contains(o)),
        "only a slot the goal holds open is said"
    );
    let OpenSlotsSaid::One(said) = open_slots_said(kb, goal, open) else {
        return;
    };
    let at_carrier = if said.iter().any(Option::is_none) {
        instance_at_goal_carrier(kb, goal)
    } else {
        None
    };
    let spec = goal.spec_sort;
    for (k, said) in open.iter().zip(said) {
        let value = match said {
            Some(value) => value,
            None => {
                let Some(said) = at_carrier.as_ref().and_then(|instance| {
                    let pvid = type_param_vid_in_sort(kb, spec, *k)?;
                    let value = instance.resolve_as_value(pvid)?;
                    Some(resolve_type_deep_value(kb, instance, &value))
                }) else {
                    continue;
                };
                said
            }
        };
        goal.left_open.retain(|o| o != k);
        goal.bindings.push((*k, value));
    }
    if let Some(view) = kb.try_resolve_symbol("anthill.reflect.SortView") {
        kb.canonicalize_record_named_args(view, &mut goal.bindings);
    }
}

/// What the provision of `goal`'s spec at the carrier `goal` writes binds the spec's
/// parameters to ([`spec_instance_at_receiver`]); `None` where the goal writes no carrier.
fn instance_at_goal_carrier(kb: &mut KnowledgeBase, goal: &SortGoal) -> Option<Substitution> {
    let spec = goal.spec_sort;
    let carrier_param = clause_carrier_param(kb, spec)?;
    let carrier_short = short_name_of(kb.local_name_of(carrier_param)).to_owned();
    let carrier = goal
        .bindings
        .iter()
        .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == carrier_short)
        .map(|(_, v)| v.clone())?;
    let carrier_pvid = type_param_global_var(kb, carrier_param)?;
    spec_instance_at_receiver(kb, spec, carrier_pvid, &carrier)
}

/// Substitute σ into one `requires`-clause binding value (by short name);
/// leave anything σ doesn't ground unchanged. Recurses through every application
/// (`List[T]`, `Pair[A, B]`), on whichever carrier the value and σ's range ride
/// ([`rewrite_type_leaves`]).
pub(super) fn subst_requires_value(
    kb: &mut KnowledgeBase,
    v: &Value,
    sigma: &[(String, Value)],
) -> Value {
    rewrite_type_leaves(kb, v, &|kb, leaf| {
        let s = view_ref_symbol(kb, leaf)?;
        let short = kb.local_name_of(s);
        sigma
            .iter()
            .find(|(n, _)| n == short)
            .map(|(_, val)| val.clone())
    })
    .unwrap_or_else(|| v.clone())
}

/// WI-20260822-1TKN0 — "does this mention a type parameter", for a reader that holds an
/// effect label rather than a `TermId`. The `TermId` question is `!`[`type_value_is_ground`]
/// (the CONCRETE reading); `contains_type_param` was a second spelling of that walk, arm for
/// arm, until WI-20260923-32XFQ folded it in.
///
/// NOT A CONVENIENCE WRAPPER. The `TermId` question takes a `TermId`, so its
/// callers reached it through `matches!(v, Value::Term { .. })` — a CARRIER test
/// standing in for an ABSTRACTNESS test. The two questions are not the same one:
/// a denoted effect label (`Modify[c]`) rides a `Value::Node` because it carries
/// an occurrence, not because it is parametric, and the override-refinement
/// effects leg read that carrier as "cannot decide" and fail-opened the WHOLE
/// ROW — an `Eff2` the leg refuses on its own went unreported the moment a
/// `Modify[c]` sat beside it in the same row (measured; see
/// `a_modify_target_does_not_mask_a_named_effect_widening`).
///
/// Mirrors [`TermView::bears_opaque`]'s shape for the same reason it exists: a
/// reader that asks the structure cannot drift when a carrier is added.
/// On the `TermId` carrier this decides exactly what `!type_value_is_ground` decides,
/// arm for arm — `Var` ⇒ abstract, `Ref`/`Ident` ⇒ [`is_sort_param_symbol`], a functor
/// head that is itself a param ⇒ abstract (which subsumes the nullary-`Fn` name shape),
/// else recurse.
///
/// An `Opaque` head answers ABSTRACT: it presents no structure, so nothing here
/// can establish it is concrete, and "cannot decide" is the fail-open direction
/// this leg takes everywhere else.
pub(super) fn view_contains_type_param<V: TermView>(kb: &KnowledgeBase, v: &V) -> bool {
    match v.head(kb) {
        ViewHead::Var(_) => true,
        ViewHead::Ident(s) => is_sort_param_symbol(kb, s),
        ViewHead::Functor {
            functor, pos_arity, ..
        } => {
            if is_sort_param_symbol(kb, functor) {
                return true;
            }
            view_any_child(kb, v, pos_arity, |a| view_contains_type_param(kb, a))
        }
        ViewHead::Opaque => true,
        ViewHead::Const(_) | ViewHead::Bottom => false,
    }
}

/// WI-20261005-KSSA4 — [`view_contains_type_param`] less the parameters in `own`: does
/// `v` carry a type parameter OTHER than those?
///
/// An operation's own type parameter is not an unknown the way a spec's is. A spec's
/// parameter is whatever a provision binds it to, so a row naming one says nothing until
/// it is bound; `run[R](…) effects {R}` names the one `R` every call of `run` supplies,
/// and a member backing `run` names the same `R`. `own` lists them in both spellings a
/// signature gives one — the variable, and the operation-scoped name.
pub(super) fn view_contains_type_param_except<V: TermView>(
    kb: &KnowledgeBase,
    v: &V,
    own: &OwnTypeParams,
) -> bool {
    match v.head(kb) {
        ViewHead::Var(var) => !own.vars.contains(&var),
        ViewHead::Ident(s) => is_sort_param_symbol(kb, s) && !own.syms.contains(&s),
        ViewHead::Functor {
            functor, pos_arity, ..
        } => {
            if is_sort_param_symbol(kb, functor) && !own.syms.contains(&functor) {
                return true;
            }
            view_any_child(kb, v, pos_arity, |a| view_contains_type_param_except(kb, a, own))
        }
        ViewHead::Opaque => true,
        ViewHead::Const(_) | ViewHead::Bottom => false,
    }
}

/// An operation's own type parameters, as a row or a clause may spell each
/// ([`view_contains_type_param_except`]).
pub(super) struct OwnTypeParams {
    pub(super) vars: Vec<Var>,
    pub(super) syms: Vec<Symbol>,
}

impl OwnTypeParams {
    pub(super) fn of(kb: &KnowledgeBase, op: Symbol, type_params: &[(Symbol, Var)]) -> Self {
        let scope = kb.symbols.operation_scope(op);
        OwnTypeParams {
            vars: type_params.iter().map(|(_, v)| *v).collect(),
            syms: type_params
                .iter()
                .filter_map(|(n, _)| kb.symbols.type_param_sym(scope, kb.local_name_of(*n)))
                .collect(),
        }
    }
}

/// WI-20260822-1TKN0 — does this effect label carry a DENOTED value-in-type
/// (`Modify[c]`, whose target is a PLACE) anywhere?
///
/// ONE READER, and it asks about ALIGNMENT, not about comparability: a label with
/// a denoted target NAMES a place, so it is the shape `align_effect_label` must
/// rewrite into the spec's parameter vocabulary — which is why
/// `wants_result_alignment` in [`check_override_refinement`] consults it. A
/// `Modify[result]` names the result binder, so an override restating the spec's
/// own row verbatim needs the binder aligned even with no contract clause between
/// the two ops (`MutableStack.new` over `MutableCollection.new`).
///
/// IT NO LONGER MARKS ANYTHING UNDECIDABLE. Until WI-20260823-39AD2 this also
/// gated a fail-open: a denoted target facing a spec `Modify` over a resource TYPE
/// could not be compared, because `types_compatible` relates two denoteds by
/// EQUALITY (`unify_denoted_view`) and a place is not equal to a type. That shape
/// is now unreachable — a `Modify` target is a PLACE on both sides
/// ([`check_modify_targets`] refuses a type target at its declaration), so equality
/// after alignment is the EXACT relation, and the gate was deleted rather than
/// replaced by the type-vs-place implication it seemed to want.
///
/// Deliberately `Denoted` ONLY, not "any value-in-type": an `ExprCarried`
/// projection (`s.E`) is a rigid type-level neutral that
/// [`expr_carried_zeta`] already relates exactly, and the stdlib's
/// `FiniteStream.splitFirst` override is compared through it today.
pub(super) fn view_bears_denoted<V: TermView>(kb: &KnowledgeBase, v: &V) -> bool {
    if matches!(type_head(kb, v), TypeHead::Denoted) {
        return true;
    }
    match v.head(kb) {
        ViewHead::Functor { pos_arity, .. } => {
            view_any_child(kb, v, pos_arity, |a| view_bears_denoted(kb, a))
        }
        _ => false,
    }
}

/// WI-20260822-1TKN0 — is this effect label a `Modify` (the frame-condition
/// marker, kernel-language.md §5.6)? Keyed on the SYMBOL via
/// [`ViewHead::functor_sym`], which reads the head off both the bare `Ref(Modify)`
/// and the applied `Modify[T = …]` spellings, and cannot collide with a
/// same-named user sort the way a qualified-name string match can.
///
/// `modify` is resolved ONCE by the caller and threaded in — this runs per effect,
/// per operation, per provision, and the enclosing check already counts its
/// qualified-name lookups (see `wants_result_alignment`'s cost note). `None` (no
/// `Modify` declared at all — a KB loaded without the prelude) answers `false` for
/// every label, the same verdict a per-call resolve would give.
pub(super) fn effect_is_modify<V: TermView>(
    kb: &KnowledgeBase,
    e: &V,
    modify: Option<Symbol>,
) -> bool {
    modify.is_some() && e.head(kb).functor_sym() == modify
}

/// True iff `short` names a type-parameter (vs an op) of the spec at
/// `spec_qn`. Determined by checking whether `<spec_qn>.<short>`
/// resolves to a SortAlias-bearing symbol — only spec params do.
pub(crate) fn is_type_param_binding(kb: &KnowledgeBase, short: Symbol, spec_qn: &str) -> bool {
    type_param_sym_of_binding(kb, short, spec_qn).is_some()
}

/// WI-431 (B): if `short` (a provision binding key) names a type parameter of the
/// spec `spec_qn`, return the RESOLVED spec-parameter symbol — the one the spec
/// operations' types actually reference (`Combiner.combine`'s `Ref(Combiner.T)`)
/// — so a σ keyed on it actually substitutes. The raw binding key can be a
/// different `Symbol` copy (resolved in the fact's scope), against which
/// [`sigma_subst_type`]'s `Symbol`-equality match is a silent no-op.
pub(super) fn type_param_sym_of_binding(
    kb: &KnowledgeBase,
    short: Symbol,
    spec_qn: &str,
) -> Option<Symbol> {
    // `local_name_of` borrows from `kb`, which is only read here — no `to_string()`
    // needed to build the qualified name (this runs per binding key, per cover
    // walk, on the dispatch path).
    let qn = format!("{spec_qn}.{}", kb.local_name_of(short));
    let s = kb.try_resolve_symbol(&qn)?;
    resolve_sort_alias(kb, s).map(|_| s)
}

/// σ from a spec view's `bindings` to `spec`'s own type parameters: each binding whose key
/// names one, keyed by the RESOLVED parameter symbol ([`type_param_sym_of_binding`]);
/// op-valued and unknown keys are dropped. One builder for the three σ readers —
/// [`check_override_refinement`], [`check_instance_fact_op_signatures`] and
/// [`requires_shadow_is_confusable`] (WI-20260923-32XFQ).
///
/// The resolved symbol and NOT the raw binding key, which is a different `Symbol` copy
/// resolved in the provision's scope: [`sigma_subst_type`] matches by `Symbol`
/// equality, so a σ keyed on the raw copy makes every substitution a SILENT NO-OP —
/// MEASURED on `provides Sp[T = Carrier]`, where the key was `Symbol(2626)` and the spec's
/// return type held `Symbol(2563)`. A σ reader then fails open: an effects leg sees a
/// still-parametric row and skips, and a return-type guard cannot decide a spec returning
/// its own parameter, which is the ordinary case. WI-431 (B) made this correction at two of
/// the three sites; `check_override_refinement` was the outlier until it followed.
///
/// The CALLER picks `bindings`, and the three pick differently on purpose: the override
/// check reads the view's raw named arguments (so a bare `Spec[T = X]` application keeps
/// its bindings), the other two [`unwrap_spec_view`]'s.
///
/// No POSITIONAL binding reaches σ, and none needs to: since WI-20260923-N3W68 #9 the loader
/// stores a positional type-parameter binding as the NAMED binding of the parameter it
/// fills, so a stored view carries none. MEASURED (WI-20260923-32XFQ, where this looked
/// like a fail-open): `provides Sp[Int64]` and `provides Comb[Thing, combine = …]` are
/// refused exactly as their named spellings (`wi_32xfq_found_divergences_test`). The only
/// positional left in a stored view is the WI-407 carrier slot of a parameterless spec,
/// which binds no parameter — [`check_provider_requires`], which reads the raw view and
/// pairs positionals itself, drops it for that reason.
///
/// σ'S RANGE IS A VALUE, as the bindings of every spec view are read: each on the carrier
/// its source holds it on. A `provides` fact stores terms, and a spec view the typer rebuilt
/// around a type that holds a value does not; both are bindings of one kind, and every
/// reader of σ takes them alike — what it compares them with, a member's types and the
/// template they expand to, rides any carrier already.
pub(super) fn spec_param_sigma(
    kb: &KnowledgeBase,
    spec: Symbol,
    bindings: &[(Symbol, Value)],
) -> Vec<(Symbol, Value)> {
    let spec_qn = kb.qualified_name_of(spec);
    bindings
        .iter()
        .filter_map(|(k, v)| type_param_sym_of_binding(kb, *k, spec_qn).map(|p| (p, v.clone())))
        .collect()
}

/// A spec parameter the `provides` clause leaves out is the `?` written there: `provides
/// Sp[T = Int64]` is `provides Sp[T = Int64, K = ?]`, a variable of the provision's own, so a
/// member is held to taking every `K` the provision answers a call at. Left out of σ, a reader
/// compared nothing there, and `op(t: Int64, x: Car)` behind `op(t: T, x: K)` loaded where the
/// written spelling is refused — and a call at `K = String`, which the provision answers, ran
/// the member on a `String` (MEASURED). The spec's carrier parameter is not filled: it names
/// the provider (`provides Llm`), and a clause that leaves it out is refused on its own. It is
/// the parameter an operation receives on ([`spec_carrier_param`]), as that refusal asks — not a
/// sole parameter no operation receives on, which [`spec_carrier_param_or_sole`] would add: left
/// out of `provides Tagged` over `tag(n: Int64) -> T`, such a `T` was compared nowhere, and a
/// member returning `Int64` was run for a caller asking a `String` (MEASURED).
pub(super) fn write_left_out_params(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    sigma: &mut Vec<(Symbol, Value)>,
) {
    let carrier = spec_carrier_param(kb, spec);
    for (q, _) in own_params_of(kb, kb.canonical_sort_sym(spec)) {
        if Some(q) == carrier || sigma.iter().any(|(p, _)| *p == q) {
            continue;
        }
        // Named by its parameter, so a refusal prints `?K` where it compared the slot.
        let name = kb.intern(&kb.local_name_of(q).to_string());
        let vid = kb.fresh_var(name);
        let var = kb.alloc(Term::Var(Var::Global(vid)));
        sigma.push((q, Value::term(var)));
    }
}
