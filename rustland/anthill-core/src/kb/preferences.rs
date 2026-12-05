//! WI-20261204-41GH9 (proposal 078 §3, S1) — THE PREFERENCE RELATION between two providers
//! of a spec.
//!
//! ```text
//! entity PreferredProvider(spec: Symbol, provider: Symbol, over: Symbol)
//! fact PreferredProvider(spec: Set, provider: HashSet, over: SortedSet)
//! ```
//!
//! A fact says, of two providers of one spec, which one an unselected call takes where both
//! are candidates and nothing before it in the ladder chose (078 §3.2: a written bracket, the
//! candidates whose conditions hold, specificity, the default rung). A provider some fact of
//! a spec names — as `provider` or as `over` — is RANKED for that spec, every other UNRANKED;
//! a ranked provider is above every unranked one, and among ranked ones one is above another
//! where a chain of facts leads from it to the other. A fact is about ITS OWN spec: ranked is
//! computed per the goal's spec, so an `Ord` fact orders nothing at a `WeakOrd` goal.
//!
//! THE STEP IS A WINNER TEST ([`SpecPreferences::winner`]): the one candidate above every
//! other and below none. Anything else is the call's error, naming the two it could not
//! order ([`PreferenceGap`]). Not "drop every candidate another is above and take what is
//! left": with `A over B`, `B over A` and `C over D`, at candidates `A`, `B`, `C`, dropping
//! leaves `C`, which no fact puts above either (078 §3, the review of 2026-12-04).
//!
//! Like the default substrate ([`super::defaults`]) the relation is materialized into an
//! index read by a hash lookup, built in the same pass, held inside the
//! [`super::defaults::DefaultProviderIndex`] so it is seeded before the typer and rebuilt
//! where that index is. Two load checks, and only two (078 §3.3 — every other fact is
//! accepted as written and asked at the call, a cycle included):
//!
//! 1. a fact names two DIFFERENT providers of its spec, each with a provision of it — one a
//!    conversion gives counting (`Ord provides WeakOrd[T = T]`);
//! 2. a later load writes no fact for a spec a SEALED load declares: a program's providers of
//!    a sealed spec stay unranked, below every one the sealed load ranks.

use std::collections::{HashMap, HashSet};

use crate::intern::Symbol;
use crate::kb::load::LoadError;
use crate::kb::typing;
use crate::kb::KnowledgeBase;

/// The qualified name of the relation's entity.
const PREFERRED_PROVIDER: &str = "anthill.reflect.typing.PreferredProvider";

/// Every spec's preference facts, by canonical spec.
#[derive(Debug, Clone, Default)]
pub struct PreferenceIndex {
    by_spec: HashMap<Symbol, SpecPreferences>,
}

/// One spec's facts, and the order they give.
#[derive(Debug, Clone, Default)]
pub(crate) struct SpecPreferences {
    /// `(provider, over)`, canonical, in fact order, each once.
    facts: Vec<(Symbol, Symbol)>,
    /// The providers a fact names: the RANKED ones.
    ranked: HashSet<Symbol>,
    /// The transitive closure of the facts: `reach[a]` holds every `b` a chain of facts leads
    /// to from `a` (`a` itself only where a cycle returns to it).
    reach: HashMap<Symbol, HashSet<Symbol>>,
}

/// Why the winner test chose none: two candidates it could not order — the error at the call
/// names them, and the fact that would order them or the facts that order them both ways.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreferenceGap {
    /// The spec whose facts were asked.
    pub spec: Symbol,
    pub a: Symbol,
    pub b: Symbol,
    /// `a` and `b` are both ranked and a chain of facts leads each way between them.
    pub both_ways: bool,
    /// Whether `a` and `b` are ranked (both or neither, or they would be ordered).
    pub ranked: bool,
}

impl SpecPreferences {
    fn of(facts: Vec<(Symbol, Symbol)>) -> Self {
        let mut ranked: HashSet<Symbol> = HashSet::new();
        let mut direct: HashMap<Symbol, Vec<Symbol>> = HashMap::new();
        for &(p, o) in &facts {
            ranked.insert(p);
            ranked.insert(o);
            direct.entry(p).or_default().push(o);
        }
        // A walk from each ranked provider: the facts of one spec are few.
        let mut reach: HashMap<Symbol, HashSet<Symbol>> = HashMap::new();
        for &start in &ranked {
            let mut seen: HashSet<Symbol> = HashSet::new();
            let mut todo: Vec<Symbol> = direct.get(&start).cloned().unwrap_or_default();
            while let Some(next) = todo.pop() {
                if seen.insert(next) {
                    if let Some(more) = direct.get(&next) {
                        todo.extend(more.iter().copied());
                    }
                }
            }
            reach.insert(start, seen);
        }
        SpecPreferences {
            facts,
            ranked,
            reach,
        }
    }

    /// Is `a` above `b` (canonical providers): ranked over unranked, or a chain of facts from
    /// `a` to `b`. Not a strict order where the facts are cyclic — a cycle puts each of its
    /// providers above the others, itself included.
    fn above(&self, a: Symbol, b: Symbol) -> bool {
        match (self.ranked.contains(&a), self.ranked.contains(&b)) {
            (true, false) => true,
            (true, true) => self.reach.get(&a).is_some_and(|r| r.contains(&b)),
            _ => false,
        }
    }

    /// 078 §3's WINNER TEST over `providers` (the tied candidates' providers, canonical, in
    /// candidate order): the index of the one above every other and below none, or the first
    /// two it could not order. Two candidates of ONE provider are never ordered by it — the
    /// relation orders providers, and a provider is not above itself — so their tie stands,
    /// reported with no gap (058 §3.2: "a default names a provider and does not arbitrate
    /// between two of that provider's own texts").
    fn winner(&self, spec: Symbol, providers: &[Symbol]) -> Result<usize, Option<PreferenceGap>> {
        let strictly = |a: Symbol, b: Symbol| self.above(a, b) && !self.above(b, a);
        if let Some(w) = (0..providers.len()).find(|&i| {
            (0..providers.len()).all(|j| i == j || strictly(providers[i], providers[j]))
        }) {
            return Ok(w);
        }
        // No winner: two the order leaves apart. Strictly-above is a strict partial order
        // (transitive, asymmetric), so where no candidate is above every other two of the
        // maximal ones are incomparable — each ordered both ways, or neither.
        let maximal: Vec<usize> = (0..providers.len())
            .filter(|&i| (0..providers.len()).all(|j| !strictly(providers[j], providers[i])))
            .collect();
        for (x, &i) in maximal.iter().enumerate() {
            for &j in &maximal[x + 1..] {
                let (a, b) = (providers[i], providers[j]);
                if a == b {
                    continue;
                }
                return Err(Some(PreferenceGap {
                    spec,
                    a,
                    b,
                    both_ways: self.above(a, b) && self.above(b, a),
                    ranked: self.ranked.contains(&a),
                }));
            }
        }
        Err(None)
    }
}

impl PreferenceIndex {
    /// The facts of `spec` (canonical), if any were written.
    pub(crate) fn of_spec(&self, spec: Symbol) -> Option<&SpecPreferences> {
        self.by_spec.get(&spec)
    }

    /// Every fact as `"spec | provider | over"` by local name, sorted — a probe for tests.
    pub fn rendered_facts(&self, kb: &KnowledgeBase) -> Vec<String> {
        let mut out: Vec<String> = self
            .by_spec
            .iter()
            .flat_map(|(spec, prefs)| {
                prefs.facts.iter().map(move |(p, o)| {
                    format!(
                        "{} | {} | {}",
                        kb.local_name_of(*spec),
                        kb.local_name_of(*p),
                        kb.local_name_of(*o)
                    )
                })
            })
            .collect();
        out.sort();
        out
    }
}

/// 078 §3.2 step 5 — among `providers` (the candidates the steps before left, canonical or
/// not), the one the preference relation of `spec` puts above every other. `Err(None)` where
/// the spec has no fact at all and no candidate is ranked — every one unranked, none above
/// another — or where the candidates are one provider's; `Err(Some(gap))` naming two the
/// facts leave apart.
pub(crate) fn preferred_among(
    kb: &KnowledgeBase,
    spec: Symbol,
    providers: impl Iterator<Item = Symbol>,
) -> Result<usize, Option<PreferenceGap>> {
    let spec = kb.canonical_sort_sym(spec);
    let providers: Vec<Symbol> = providers.map(|p| kb.canonical_sort_sym(p)).collect();
    let empty = SpecPreferences::default();
    let prefs = kb
        .default_provider_index()
        .and_then(|i| i.preferences().of_spec(spec))
        .unwrap_or(&empty);
    prefs.winner(spec, &providers)
}

/// The sentence an ambiguity at a call adds for a [`PreferenceGap`]: which two the facts do
/// not order, and the fact that would order them, or the facts that order them both ways.
/// The one owner of that wording; [`typing::TieRepair::Preference`] carries it rendered.
pub(crate) fn render_preference_gap(kb: &KnowledgeBase, gap: &PreferenceGap) -> String {
    let spec = kb.qualified_name_of(gap.spec);
    let spec_short = typing::short_name_of(spec);
    let a = kb.qualified_name_of(gap.a);
    let b = kb.qualified_name_of(gap.b);
    if gap.both_ways {
        format!(
            "; the `PreferredProvider` facts of `{spec}` order `{a}` and `{b}` both ways — \
             `{a}` over `{b}` and `{b}` over `{a}` — so neither is preferred (proposal 078 §3)"
        )
    } else if gap.ranked {
        format!(
            "; no chain of `PreferredProvider` facts of `{spec}` orders `{a}` and `{b}` — \
             `fact PreferredProvider(spec: {spec_short}, provider: {}, over: {})`, or the \
             reverse, written by the load that declares `{spec}`, would (proposal 078 §3)",
            typing::short_name_of(a),
            typing::short_name_of(b),
        )
    } else {
        format!(
            "; no `PreferredProvider` fact of `{spec}` names `{a}` or `{b}` — `fact \
             PreferredProvider(spec: {spec_short}, provider: {}, over: {})`, or the reverse, \
             written by the load that declares `{spec}`, would order them (proposal 078 §3)",
            typing::short_name_of(a),
            typing::short_name_of(b),
        )
    }
}

/// Read every `PreferredProvider` fact into the index and run 078 §3.3's two load checks.
/// Called by [`super::defaults::build_default_provider_index`], which holds the result.
pub(crate) fn build_preference_index(kb: &KnowledgeBase) -> (PreferenceIndex, Vec<LoadError>) {
    let Some(entity) = kb.try_resolve_symbol(PREFERRED_PROVIDER) else {
        return (PreferenceIndex::default(), Vec::new());
    };
    let mut errors: Vec<LoadError> = Vec::new();
    let mut facts: HashMap<Symbol, Vec<(Symbol, Symbol)>> = HashMap::new();
    let mut rids = kb.rules_by_functor(entity);
    rids.sort_by_key(|rid| rid.index());
    for rid in rids {
        let head = || {
            kb.fact_head_term(rid)
                .map(|t| typing::type_display_name(kb, t))
                .unwrap_or_else(|| "PreferredProvider(…)".to_string())
        };
        // A DERIVED fact is refused, as a derived `DefaultProvider` is: the index reads facts,
        // and an SLD reader would answer from the rule — two readers of one relation apart.
        if !kb.is_fact(rid) {
            errors.push(LoadError::PreferredProviderRefused {
                fact: head(),
                why: "it is written as a RULE: the preference order is read from \
                      `PreferredProvider` FACTS, so a derived one would order nothing. Write \
                      `fact PreferredProvider(spec: …, provider: …, over: …)`"
                    .to_string(),
            });
            continue;
        }
        let Some(named) = kb.fact_head_named_args(rid) else {
            errors.push(LoadError::PreferredProviderRefused {
                fact: head(),
                why: "its `spec`, `provider` and `over` must each name a sort".to_string(),
            });
            continue;
        };
        let field = |name: &str| {
            typing::get_named_arg(kb, &named, name)
                .and_then(|t| super::load::sort_ref_functor(kb, t))
                .map(|s| kb.canonical_sort_sym(s))
        };
        let (Some(spec), Some(provider), Some(over)) = (field("spec"), field("provider"), field("over"))
        else {
            // The entity declares the three fields `Symbol`, so a value that is no name is
            // refused by the field-type check before this pass runs.
            errors.push(LoadError::PreferredProviderRefused {
                fact: head(),
                why: "its `spec`, `provider` and `over` must each name a sort".to_string(),
            });
            continue;
        };
        // CHECK 2 — a later load adds no fact for a spec a sealed load declares (078 §3.3; the
        // seal, kernel-language §8.3). A fact puts both its providers among the ranked ones,
        // and a ranked provider is unordered against every ranked one no chain reaches.
        if !kb.sealed.holds_rule_slot(rid.index()) && kb.sealed.holds_sort(spec) {
            errors.push(LoadError::PreferredProviderRefused {
                fact: head(),
                why: format!(
                    "`{}` is declared by a sealed load, and a later load writes no preference \
                     between its providers: a program's provider of it stays unranked, below \
                     every provider the sealed load ranks, and among the program's own a \
                     call's bracket chooses (`[{} = …]`)",
                    kb.qualified_name_of(spec),
                    typing::short_name_of(kb.qualified_name_of(spec)),
                ),
            });
            continue;
        }
        // CHECK 1 — two different providers of the spec, each with a provision of it (078
        // §3.3). A provider that writes a provision of a spec converting to it is one: the
        // conversion (`Ord provides WeakOrd[T = T]`) gives it a row of the spec (`Full`, writing
        // only `provides Ord[T = Key]`, provides `WeakOrd[T = Key]`). A fact naming a sort that
        // provides nothing of the spec would still rank the other one, changing answers in
        // silence.
        if provider == over {
            errors.push(LoadError::PreferredProviderRefused {
                fact: head(),
                why: format!(
                    "it names `{}` as both `provider` and `over`: a preference is between two \
                     providers",
                    kb.qualified_name_of(provider)
                ),
            });
            continue;
        }
        let providers = typing::impl_sorts_providing_spec(kb, spec);
        let not_a_provider = [provider, over].into_iter().find(|p| !providers.contains(p));
        if let Some(p) = not_a_provider {
            let provides: Vec<String> = providers
                .into_iter()
                .map(|s| format!("`{}`", kb.qualified_name_of(s)))
                .collect();
            errors.push(LoadError::PreferredProviderRefused {
                fact: head(),
                why: format!(
                    "`{}` provides no `{}` — {}",
                    kb.qualified_name_of(p),
                    kb.qualified_name_of(spec),
                    if provides.is_empty() {
                        "nothing provides it".to_string()
                    } else {
                        format!("its providers are {}", provides.join(", "))
                    }
                ),
            });
            continue;
        }
        let of_spec = facts.entry(spec).or_default();
        if !of_spec.contains(&(provider, over)) {
            of_spec.push((provider, over));
        }
    }
    let by_spec = facts
        .into_iter()
        .map(|(spec, facts)| (spec, SpecPreferences::of(facts)))
        .collect();
    (PreferenceIndex { by_spec }, errors)
}

/// The one owner of [`LoadError::PreferredProviderRefused`]'s wording, read by both of its
/// faces.
pub(crate) fn preferred_provider_refused_message(fact: &str, why: &str) -> String {
    format!("`fact {fact}` is refused: {why}")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sym(i: u32) -> Symbol {
        Symbol::from_bits(i)
    }

    /// The winner test, over the relation alone: the review's three-candidate row, a cycle,
    /// ranked over unranked, and one provider twice.
    #[test]
    fn the_winner_is_above_every_other_and_below_none() {
        let (a, b, c, d, e) = (sym(1), sym(2), sym(3), sym(4), sym(5));
        let spec = sym(9);
        let p = SpecPreferences::of(vec![(a, b), (b, a), (c, d)]);
        // A over B, B over A, C over D at A, B, C: no winner (dropping would leave C).
        let gap = p.winner(spec, &[a, b, c]).unwrap_err().expect("a gap");
        assert!(gap.both_ways && gap.a == a && gap.b == b, "{gap:?}");
        // A cycle among two candidates is the error.
        assert!(p.winner(spec, &[a, b]).is_err());
        // C over D answers; a ranked provider is above an unranked one.
        assert_eq!(p.winner(spec, &[d, c]), Ok(1));
        assert_eq!(p.winner(spec, &[e, d]), Ok(1));
        // Two unranked: unordered, reported as such.
        let gap = p.winner(spec, &[e, sym(6)]).unwrap_err().expect("a gap");
        assert!(!gap.ranked && !gap.both_ways, "{gap:?}");
        // Two ranked no chain connects: unordered.
        let gap = p.winner(spec, &[c, a]).unwrap_err().expect("a gap");
        assert!(gap.ranked && !gap.both_ways, "{gap:?}");
        // One provider twice: no gap to name, the tie stands.
        assert_eq!(p.winner(spec, &[e, e]), Err(None));
        // A chain: A over B over C orders A over C.
        let chain = SpecPreferences::of(vec![(a, b), (b, c)]);
        assert_eq!(chain.winner(spec, &[c, a]), Ok(1));
        assert_eq!(chain.winner(spec, &[c, b, a, e]), Ok(2));
    }
}
