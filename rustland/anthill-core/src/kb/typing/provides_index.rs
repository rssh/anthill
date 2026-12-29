//! Indexes over provision, requires and sort-info facts, and forwarded provisions
//! derived from them.

use super::*;

/// WI-661 (bucket-1 consolidation) — a reflect-fact index keyed by a canonical
/// sort/spec `Symbol`: one `HashMap<Symbol, Vec<RuleId>>` bucket map, built once per
/// load from a `rules_by_functor` scan, each bucket an order-preserving subsequence of
/// that scan (so first-match order is kept). This is the shared shape the per-fact
/// indexes previously hand-rolled — [`ProvidesIndex`] (two of these: spec-base and
/// carrier) and the SortInfo index (one, stored directly as
/// `KnowledgeBase::sort_info_index`). Identity is ALWAYS the canonical symbol
/// (`canonical_sort_sym`), never a last segment (WI-672, spec §8.6): two symbols with the
/// same qualified name collide into one bucket. WI-656 `op_records` (a rich per-op
/// record) and WI-659 [`SortAliasIndex`] (maps to `TermId` targets under string /
/// parent-sort keys) deliberately do NOT fold in — neither is a `Symbol → Vec<RuleId>`
/// bucket.
///
/// ONE DOCUMENTED EXCEPTION TO THE CANONICAL RULE, and it is not a relaxation of it:
/// [`crate::kb::KnowledgeBase::op_info_index`] (WI-20260912-1QVWA) keys `OperationInfo`
/// facts on the RAW `name` symbol, because the readers it serves compare
/// `op_info::head_name_ref(head) == Some(op_sym)` with raw `==` and `op_records` is keyed
/// under one spelling too. Canonicalizing THAT key would MERGE two distinct symbols
/// sharing a qualified name and flip a `None` to a `Some` — a behaviour change, where for
/// the sort relations canonicalizing is what makes the bucket exact. So the rule is "key
/// on whatever identity the consumer compares with", and for every sort-keyed index here
/// that is `canonical_sort_sym`. Check the consumer before changing a key; a key that does
/// not match its reader's comparison files facts in a bucket nobody looks in, which reads
/// as the relation being EMPTY for that symbol.
#[derive(Debug, Default, Clone)]
pub(crate) struct SymbolKeyedFactIndex {
    pub(super) buckets: HashMap<Symbol, Vec<crate::kb::RuleId>>,
}

impl SymbolKeyedFactIndex {
    /// The rids filed under `key_canon` (which the caller has already canonicalized),
    /// empty if none. Consumers still re-read each rid's field over the returned rids —
    /// the no-index fallback ([`Self::rids_or_scan`]) returns EVERY fact of the functor,
    /// so a per-fact re-filter is load-bearing there and stays at the call site.
    /// `key_canon` is canonical for every SORT-keyed index here; `op_info_index` passes a
    /// RAW operation symbol, by the exception stated on this type's doc. Whichever it is,
    /// it must be the identity the CALLER's per-fact comparison uses.
    pub(crate) fn get(&self, key_canon: Symbol) -> &[crate::kb::RuleId] {
        self.buckets.get(&key_canon).map_or(&[], |v| v.as_slice())
    }

    /// File `rid` under `key_canon`, appending so `rules_by_functor` order is preserved.
    /// Same keying rule as [`Self::get`], and it has to be the SAME key the lookup will
    /// use — canonical for the sort relations, raw for `op_info_index`.
    pub(crate) fn insert(&mut self, key_canon: Symbol, rid: crate::kb::RuleId) {
        self.buckets.entry(key_canon).or_default().push(rid);
    }

    /// Take `rid` out of whichever bucket holds it, and drop a bucket it leaves empty —
    /// so an index a fact was filed in and then taken out of is the index it was before.
    /// A sweep, not a keyed removal: the key a fact was filed under is a decode of its
    /// head against the name table as it stood THEN, and re-deriving it at the retract
    /// is the assumption `KnowledgeBase::retract` declines to make for its dedup key.
    /// The provision relations are a few hundred rows and a retract of one is a test's.
    pub(crate) fn remove(&mut self, rid: crate::kb::RuleId) {
        self.buckets.retain(|_, rids| {
            rids.retain(|r| *r != rid);
            !rids.is_empty()
        });
    }

    /// The rids for a keyed lookup: the built index's `key_canon` bucket if present, else
    /// a live `rules_by_functor` scan of `functor_qn` (the pre-build / no-index fallback
    /// the load-time consumers hit before their index exists — it returns EVERY fact, so
    /// the caller keeps its own per-fact re-filter). `key_canon` must already be
    /// canonical. Collapses the identical fast-path/fallback selection the keyed consumers
    /// share (`sort_info_rids_by_sort`, `requires_rids_by_sort`; the two provision
    /// relations read their own buckets and have no fallback, WI-20261010-ANK4X).
    ///
    /// WI-1112 — BOTH ARMS DROP RETRACTED RIDS, and the index arm has to say so
    /// explicitly. `rules_by_functor` is documented as "all ACTIVE (non-retracted)" and
    /// filters at query time; a bucket is frozen at build time, and no consumer's own
    /// re-filter covers the difference — `is_fact` reads `body_nodes.is_empty()` and
    /// answers `true` for a retracted slot just as happily as for a live one (the
    /// property `sort_info_index`' doc already warns about from the other side). Without
    /// this filter the two arms answer differently for exactly one input, so the
    /// invariant every one of these indexes rests on — "the index answers what the scan
    /// answers" — would be false, and the failure it produces is a PHANTOM row: for
    /// `requires_index`, a dictionary slot that outlives the declaration it came from.
    /// The cost is one bool per bucket entry, against a bucket of a handful and against the
    /// `to_vec` this replaced; MEASURED, alternating both arms in one process (11 pairs,
    /// release, whole stdlib load), the two distributions overlap completely — 102.8–122.1
    /// ms with the filter against 92.5–111.9 without — i.e. the difference is under this
    /// box's noise floor for one unchanged binary, and an order below what the index itself
    /// saves. `sort_info_index` inherits the fix here for free. (`provides_index` did
    /// too, until WI-20261010-ANK4X: it reads its own buckets now, and a retract takes
    /// its fact out of them.)
    pub(super) fn rids_or_scan(
        kb: &KnowledgeBase,
        index: Option<&SymbolKeyedFactIndex>,
        key_canon: Symbol,
        functor_qn: &str,
    ) -> Vec<crate::kb::RuleId> {
        match index {
            Some(ix) => ix
                .get(key_canon)
                .iter()
                .copied()
                .filter(|rid| kb.is_rule_alive(*rid))
                .collect(),
            None => kb
                .try_resolve_symbol(functor_qn)
                .map(|s| kb.rules_by_functor(s))
                .unwrap_or_default(),
        }
    }
}

/// WI-660/WI-672 — the SortProvidesInfo (provider) index (see [`crate::kb::KnowledgeBase`]'s
/// `provides_index`). The provider relation, bucketed from BOTH endpoints so the
/// dispatch/coherence sites do a bucket lookup instead of scanning every provides
/// fact. BOTH directions now key on the CANONICAL sort symbol (`canonical_sort_sym`):
/// - `by_spec_base` keys on `canonical_sort_sym(spec_base)` — the spec-base sites
///   (`spec_has_any_providers`, `impl_sorts_providing_spec`, `collect_provides_candidates`)
///   compare with `canonical_sort_sym`, so an exact canonical key is faithful (both
///   drop a bare-interned spec base identically).
/// - `by_carrier` keys on `canonical_sort_sym(carrier)`. WI-672 re-keyed this from the
///   carrier's SHORT NAME (last segment) to its canonical symbol, and the carrier sites
///   now compare with `canonical_sort_sym` too (was `same_symbol`). A provider's
///   `sort_ref` carrier is the enclosing sort's resolved functor (`emit_*` /
///   `load_provides_clause` store `domain`), so canonical identity is exact — and it
///   de-conflates a top-level `sort Foo provides Bar` from a qualified `x.y.Foo` that
///   the former short-name bucket + `same_symbol` re-filter merged. Identity is by
///   symbol, never by last segment (spec §8.6). [`provides_filing`] `debug_assert`s
///   that no carrier is an UNRESOLVED bare reference — the one shape canonical keying
///   could not bridge to a qualified form.
///
/// WI-20261010-ANK4X — IT TAKES A ROW WHERE ONE IS ASSERTED. The index is not built: a
/// `SortProvidesInfo` or `ProvidesConditionInfo` fact is filed by the one function that
/// stores a clause (`KnowledgeBase::push_value_head_entry` → [`file_provision_fact`]) and
/// taken out by the one that retracts one ([`unfile_provision_fact`]), so every producer
/// of either relation — the loader, the three derivation passes, a test's own assert —
/// is covered by being a producer, and there is no state in which the relation holds a
/// row the index does not. It was an `Option`, built once per frozen state and dropped
/// around each pass that asserted, and a reader fell back to a scan of the whole
/// relation while it was `None`: that fallback was 39 % of a later load (the ticket has
/// the table), and "a producer that forgot to rebuild" was a state the type allowed
/// (WI-954 names the class for the requires chain).
///
/// WHAT A KEY IS A FUNCTION OF, since a row is now keyed when it is asserted and not when
/// the typer starts — two things, and the index follows both:
///
/// * the fact's HEAD and its FACT-NESS. Nothing rewrites a stored head (a pass that
///   changes one retracts and asserts). Fact-ness changes at one place, a body-less
///   clause given a generated goal, and the clause is unfiled there
///   (`KnowledgeBase::clause_became_bodied`);
/// * `canonical_sort_sym` of two symbols in the head, which is the NAME TABLE
///   (`by_qualified_name`) — and that moves under a row: a name a row spells is declared
///   after the row was asserted, a qualified name is defined a second time under
///   another local name, a layer's discard puts an earlier table back. The symbol table
///   COUNTS those moves (`SymbolTable::canonical_moves`), the index keeps the count its
///   keys were computed at ([`Self::keyed_at`]), and a read that finds the count moved
///   computes every key again ([`keyed`]). (A layer's discard is not counted and needs
///   no re-keying: the index is scoped, and comes back with the table it was keyed for.) The loader's order makes that
///   rare — every name of a load is defined, scan pass 1, before any fact of it is
///   asserted — and rare is why it is a count and not a rule: the build this index used
///   to be re-keyed everything two or three times a load, by the way, and an index that
///   only ever keyed a row once would have kept a moved name's rows where no reader
///   looks (found by /code-review; `a_row_filed_before_its_name_moved_…` drives both
///   moves).
#[derive(Debug, Default, Clone)]
pub(crate) struct ProvidesIndex {
    /// `SymbolTable::canonical_moves` when the keys below were computed. Every key is a
    /// canonical symbol, so the keys are those of the relation exactly while this is the
    /// table's count.
    keyed_at: u64,
    /// Providers keyed by canonical spec base (`canonical_sort_sym(spec_base)`).
    by_spec_base: SymbolKeyedFactIndex,
    /// Providers keyed by canonical carrier (`canonical_sort_sym(carrier)`): the carrier
    /// is a resolved sort functor, so the canonical key IS the carrier identity.
    by_carrier: SymbolKeyedFactIndex,
    /// WI-864 — the same relation DECODED: canonical carrier → the `(rid, canonical spec
    /// base)` edges out of it, which is what [`provides_out_edges`] recomputes per hop of
    /// every transitive `sort_provides` walk. Two other buckets over the same facts would
    /// be redundant; this is not, because the cost it removes is the DECODE
    /// (the [`ProvidesRow`] decode — `fact_head_named_args`, two `get_named_arg`s,
    /// `sort_ref_functor`, the spec view's base — and two `canonical_sym` string hashes per
    /// fact), not the bucket lookup. Filed with the row, by calling the very decode
    /// `provides_out_edges` is defined by ([`ProvidesRow`]), so the memo is that function
    /// computed once rather than a second spelling of it that could drift.
    ///
    /// The `rid` rides along so a retract can take the edge out ([`unfile_provision_fact`]).
    ///
    /// LIFECYCLE BY CONSTRUCTION: it lives INSIDE `ProvidesIndex`, filed and unfiled by
    /// the two functions that file and unfile the row's rid. There is no invalidation
    /// surface of its own to audit — which is the whole reason it is a field here rather
    /// than a cache of its own (cf. WI-1112, where a new index needed its producers
    /// enumerated, and WI-954, where a stale index answered EMPTY).
    pub(super) carrier_edges: HashMap<Symbol, SmallVec<[(crate::kb::RuleId, Symbol); 4]>>,
    /// WI-20260920-E3DC5 — the CONDITION relation (`ProvidesConditionInfo`), keyed by the
    /// canonical symbol of its `sort_ref` field's functor: the exact identity
    /// [`provision_conditions`] re-filters with (`same_sort_canonical`). That predicate
    /// answers about ONE sort and had no bucket to ask, so it walked every condition fact
    /// per call — 877 calls over a stdlib load, and the walk lengthens as the relation
    /// grows, which is the product both factors of `type_check_sorts`' cost were paying.
    ///
    /// MEASURED (release, stdlib + an empty namespace, `ANTHILL_LOAD_TIMING=1`, medians of
    /// 15 interleaved runs, both arms in ONE binary behind a switch so no binary-to-binary
    /// variance rides along). Forcing WI-20260919-HXGXF's `TypeValue` gate open — which
    /// asserts a condition row per parametric sort as well as a provision row per sort —
    /// grew `check_provider_requires`, this bucket's hottest consumer, by **+1.91 ms**
    /// without it and by **+0.65 ms** with it (6.05 → 7.96 ms against 5.66 → 6.31 ms).
    /// Per-call counters attribute that to `provision_conditions` itself: ~877 calls either
    /// way, whose total grew 2.8× for a 1.77× relation before the bucket and 1.4× after.
    ///
    /// A DIFFERENT RELATION IN THE SAME INDEX, and that is the point rather than an
    /// economy: every `ProvidesConditionInfo` fact is written beside the
    /// `SortProvidesInfo` fact it conditions — by the loader (`load_provides_conditions`,
    /// from a `provides … :- …` clause) or by `eq_derive::record_derived_conditions`
    /// (from `eq_derive::run`'s equality rows and its `NonEq` mirror) — and a reader of a
    /// provision reads its conditions in the same breath (`provision_is_conditional`).
    /// WI-20261010-ANK4X: it has no producers to enumerate any more, those two or a third — the
    /// fact is filed where it is stored ([`file_provision_fact`]), whoever asserts it.
    conditions_by_carrier: SymbolKeyedFactIndex,
    /// WI-20260925-YNCY3 — [`carrier_provided_by_witness`]' question per spec, memoized: the
    /// canonical carriers the spec's WITNESS provisions dispatch at (`witness_dispatch_carrier`
    /// over its rows), keyed by the spec symbol exactly as asked. The run-time guard asks it on
    /// its DontFire path — every call whose carrier provides nothing — and it walked and decoded
    /// every row of the spec each time (MEASURED: 15 µs a call, a fifth of such a query).
    ///
    /// FILLED LAZILY, per spec a guard asks about, so the population `witness_dispatch_carrier`
    /// is asked about is exactly the scan's — the WI-954 tripwire
    /// [`witness_provides_admissibly`] records is why that matters.
    ///
    /// THE ONE PART OF THE INDEX THAT IS FORGOTTEN RATHER THAN FILED (WI-20261010-ANK4X),
    /// because it is the one part that is not a function of the rows alone: an entry is
    /// `witness_dispatch_carrier` over a spec's rows, and that reads the spec's CARRIER
    /// PARAMETER (`spec_carrier_param`, itself a memo over the spec's operations). So it
    /// is forgotten whole ([`forget_witness_carriers`]) where an entry can move: a
    /// provision row filed or unfiled; the keys computed again ([`keyed`] — the memo is
    /// of canonical symbols); the carrier-parameter memo cleared
    /// (`load::merge_secondary_entry_operations`, WI-1076); and a load phase starting —
    /// where the `Option` this index used to be dropped it with everything else, and a
    /// load is what declares the operations an entry is read from.
    pub(super) witness_carriers: std::cell::RefCell<HashMap<Symbol, Rc<[Symbol]>>>,
    /// [`provides_reach_walk`] per canonical carrier, memoized: every spec the carrier
    /// provides through one or more of `carrier_edges`, so that [`sort_provides`] is a set
    /// read. It is asked once per provision row a dispatch goal is matched against
    /// (`types_compatible`'s provider leg, where the row's type is no spec the goal's
    /// carrier provides), and the walk re-read the carrier's whole tower each time
    /// (MEASURED: 30 % of a run-time dictionary derivation, `WeakOrd[T = Int64]`, and 7 ms of
    /// a 166 ms stdlib load).
    ///
    /// FILLED LAZILY, per carrier asked. A function of `carrier_edges` alone, so forgotten
    /// where an edge can move — a provision row filed with one, or unfiled; the keys
    /// computed again ([`keyed`]) build a new index, and with it an empty memo.
    pub(super) reach: std::cell::RefCell<HashMap<Symbol, HashSet<Symbol>>>,
}

impl ProvidesIndex {
    /// WI-20261009-D0SD4 — this index for an independent copy of its KB
    /// ([`crate::kb::KnowledgeBase::deep_clone`]): the derived `Clone` shares the
    /// `Rc<[Symbol]>` rows of `witness_carriers`, and that copy may share none.
    pub(crate) fn deep_clone_with(
        &self,
        copier: &mut crate::kb::deep_clone::Copier,
    ) -> ProvidesIndex {
        use crate::kb::deep_clone::plain;
        let ProvidesIndex {
            keyed_at,
            by_spec_base,
            by_carrier,
            carrier_edges,
            conditions_by_carrier,
            witness_carriers,
            reach,
        } = self;
        ProvidesIndex {
            keyed_at: plain(keyed_at),
            by_spec_base: plain(by_spec_base),
            by_carrier: plain(by_carrier),
            carrier_edges: plain(carrier_edges),
            conditions_by_carrier: plain(conditions_by_carrier),
            witness_carriers: std::cell::RefCell::new(
                witness_carriers
                    .borrow()
                    .iter()
                    .map(|(carrier, witnesses)| (plain(carrier), copier.symbols(witnesses)))
                    .collect(),
            ),
            reach: plain(reach),
        }
    }
}

impl ProvidesIndex {
    /// Forget the witness-carrier memo — see the field for the events that owe this.
    fn forget_witness_carriers(&self) {
        self.witness_carriers.borrow_mut().clear();
    }

    /// Forget the reach memo — an edge was filed or unfiled.
    fn forget_reach(&self) {
        let mut reach = self.reach.borrow_mut();
        if !reach.is_empty() {
            reach.clear();
        }
    }

    /// The index a walk of the two relations AS THEY STAND files, keyed by the name
    /// table as it stands: what this one must equal at every read, built by the very
    /// functions that file a row when it is asserted ([`provides_filing`],
    /// [`condition_filing`]). This is the build the index used to BE, once per frozen
    /// state. It is what the index is computed again by when the name table has moved
    /// under its keys ([`keyed`]), and the definition the filed one is held to — by the
    /// load's own check ([`assert_filed_index_is_the_relations`]) and the unit tests.
    pub(crate) fn from_scan(kb: &KnowledgeBase) -> ProvidesIndex {
        let mut index = ProvidesIndex {
            keyed_at: kb.symbols.canonical_moves(),
            ..ProvidesIndex::default()
        };
        for relation in [ProvisionRelation::Provides, ProvisionRelation::Condition] {
            for rid in relation.rids(kb) {
                index.file(rid, Filing::of(kb, relation, rid));
            }
        }
        index
    }

    /// Where the filed index and `scanned` — [`Self::from_scan`] of the same KB — differ,
    /// one line a bucket, saying what each side has that the other has not; empty when
    /// they are one index. The two memos are not compared: each is filled by what was
    /// asked, and a read of it is held to its own definition.
    #[cfg(any(test, debug_assertions))]
    pub(crate) fn differences_from(&self, kb: &KnowledgeBase, scanned: &ProvidesIndex) -> Vec<String> {
        /// One bucket's difference, or `None` for two equal lists.
        fn differ<T: PartialEq + std::fmt::Debug>(filed: &[T], scan: &[T]) -> Option<String> {
            if filed == scan {
                return None;
            }
            let only = |a: &[T], b: &[T]| -> Vec<String> {
                a.iter().filter(|x| !b.contains(x)).map(|x| format!("{x:?}")).collect()
            };
            let (missing, stale) = (only(scan, filed), only(filed, scan));
            Some(if !missing.is_empty() || !stale.is_empty() {
                format!(
                    "not filed [{}], filed and not in the relation [{}]",
                    missing.join(", "),
                    stale.join(", ")
                )
            } else if filed.len() != scan.len() {
                // Neither side has a row the other lacks, and they are not one list:
                // a row is in one of them more than once.
                format!(
                    "the same rows, {} entries filed for the relation's {} — a row filed twice",
                    filed.len(),
                    scan.len()
                )
            } else {
                "the same rows in another order".to_string()
            })
        }
        fn keys<'a, V>(a: &'a HashMap<Symbol, V>, b: &'a HashMap<Symbol, V>) -> Vec<Symbol> {
            let mut keys: Vec<Symbol> = a.keys().chain(b.keys()).copied().collect();
            keys.sort_by_key(|s| s.to_bits());
            keys.dedup();
            keys
        }
        let mut out = Vec::new();
        for (what, filed, scan) in [
            ("providers of spec", &self.by_spec_base, &scanned.by_spec_base),
            ("provisions of carrier", &self.by_carrier, &scanned.by_carrier),
            ("conditions of carrier", &self.conditions_by_carrier, &scanned.conditions_by_carrier),
        ] {
            for key in keys(&filed.buckets, &scan.buckets) {
                if let Some(how) = differ(filed.get(key), scan.get(key)) {
                    out.push(format!("{what} `{}`: {how}", kb.qualified_name_of(key)));
                }
            }
        }
        for carrier in keys(&self.carrier_edges, &scanned.carrier_edges) {
            let edges = |index: &'_ ProvidesIndex| -> Vec<(crate::kb::RuleId, Symbol)> {
                index.carrier_edges.get(&carrier).map(|e| e.to_vec()).unwrap_or_default()
            };
            if let Some(how) = differ(&edges(self), &edges(scanned)) {
                out.push(format!("edges out of carrier `{}`: {how}", kb.qualified_name_of(carrier)));
            }
        }
        out
    }

    /// File one fact under the keys its head decoded to. A fact that decoded to no key
    /// is in no bucket, as it is a row to no reader.
    fn file(&mut self, rid: crate::kb::RuleId, filing: Filing) {
        match filing {
            Filing::Provides(ProvidesFiling { spec_base, carrier, edge }) => {
                if let Some(spec_base) = spec_base {
                    self.by_spec_base.insert(spec_base, rid);
                }
                if let Some(carrier) = carrier {
                    self.by_carrier.insert(carrier, rid);
                    if let Some(edge) = edge {
                        self.carrier_edges.entry(carrier).or_default().push((rid, edge));
                        self.forget_reach();
                    }
                }
            }
            Filing::Condition(carrier) => {
                if let Some(carrier) = carrier {
                    self.conditions_by_carrier.insert(carrier, rid);
                }
            }
        }
        self.forget_witness_carriers();
    }

    /// The rule ids each of the four holds — the spec buckets, the carrier buckets, the
    /// edges, the conditions — sorted: WHICH rows are filed, whatever keys they are
    /// under. What a re-keying must leave as it was ([`keyed`]).
    fn filed_rids(&self) -> [Vec<crate::kb::RuleId>; 4] {
        let of = |buckets: &SymbolKeyedFactIndex| -> Vec<crate::kb::RuleId> {
            let mut rids: Vec<_> = buckets.buckets.values().flatten().copied().collect();
            rids.sort_by_key(|rid| rid.index());
            rids
        };
        let mut edges: Vec<_> =
            self.carrier_edges.values().flatten().map(|(rid, _)| *rid).collect();
        edges.sort_by_key(|rid| rid.index());
        [of(&self.by_spec_base), of(&self.by_carrier), edges, of(&self.conditions_by_carrier)]
    }

    /// Take one fact of `relation` out of every bucket of that relation it is in.
    fn unfile(&mut self, relation: ProvisionRelation, rid: crate::kb::RuleId) {
        match relation {
            ProvisionRelation::Provides => {
                self.by_spec_base.remove(rid);
                self.by_carrier.remove(rid);
                self.carrier_edges.retain(|_, edges| {
                    edges.retain(|(r, _)| *r != rid);
                    !edges.is_empty()
                });
                self.forget_reach();
            }
            ProvisionRelation::Condition => self.conditions_by_carrier.remove(rid),
        }
        self.forget_witness_carriers();
    }
}

/// THE INDEX, KEYED FOR THE NAME TABLE AS IT STANDS — what every read of it takes.
/// When the canonical image of some existing symbol has moved since the keys were
/// computed ([`ProvidesIndex`] says how that happens and how seldom), every key is
/// computed again, by a walk of the two relations, before anything is answered.
///
/// Behind a `RefCell` for that one event: a read holds `&KnowledgeBase`. A reader takes
/// what it wants and lets the borrow go before it calls anything else — the readers
/// below copy a bucket out — so the write here never meets one.
///
/// A RE-KEYING MOVES ROWS BETWEEN BUCKETS AND NEITHER ADDS ONE NOR LOSES ONE — which rows
/// are filed in each of the four is a matter of their heads, not of the name table — and
/// that is checked here, in a build with debug assertions and under [`agreement_on`].
/// Without it the walk that re-keys would also quietly take in a row stored past the
/// assert path's hooks, or drop one removed past them, and both controls of the index
/// read through this function: they would compare a walk with a walk (found by review).
fn keyed(kb: &KnowledgeBase) -> std::cell::Ref<'_, ProvidesIndex> {
    if kb.provides_index.borrow().keyed_at != kb.symbols.canonical_moves() {
        let again = ProvidesIndex::from_scan(kb);
        if cfg!(debug_assertions) || agreement_on() {
            let (was, is) = (kb.provides_index.borrow().filed_rids(), again.filed_rids());
            assert!(
                was == is,
                "WI-20261010-ANK4X: computing the provider index's keys again changed which \
                 rows it holds — a row was stored or removed past the assert path's hooks. \
                 [spec buckets, carrier buckets, edges, conditions] held {was:?}, a walk of \
                 the relation files {is:?}"
            );
        }
        *kb.provides_index.borrow_mut() = again;
    }
    kb.provides_index.borrow()
}

/// Forget the provider index's witness-carrier memo — [`ProvidesIndex`]'s field says
/// which events owe this. For the two in `load`.
pub(crate) fn forget_witness_carriers(kb: &KnowledgeBase) {
    kb.provides_index.borrow().forget_witness_carriers();
}

/// WI-20261010-ANK4X — the two relations [`ProvidesIndex`] holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ProvisionRelation {
    /// `anthill.reflect.SortProvidesInfo`.
    Provides,
    /// `anthill.reflect.ProvidesConditionInfo`.
    Condition,
}

impl ProvisionRelation {
    fn qualified_name(self) -> &'static str {
        match self {
            ProvisionRelation::Provides => "anthill.reflect.SortProvidesInfo",
            ProvisionRelation::Condition => "anthill.reflect.ProvidesConditionInfo",
        }
    }

    /// The relation `functor` heads, when it is THE symbol a reader of the relation
    /// resolves the name to. Asked of every clause stored, so the name is compared first
    /// (a length test for nearly every functor there is) and the table probed only for a
    /// functor that carries one of the two names: an interned twin of the name is not the
    /// relation's symbol, `rules_by_functor` of the relation does not hold its facts, and
    /// the index must not either.
    pub(crate) fn of_functor(kb: &KnowledgeBase, functor: Symbol) -> Option<ProvisionRelation> {
        let relation = match kb.qualified_name_of(functor) {
            "anthill.reflect.SortProvidesInfo" => ProvisionRelation::Provides,
            "anthill.reflect.ProvidesConditionInfo" => ProvisionRelation::Condition,
            _ => return None,
        };
        (kb.try_resolve_symbol(relation.qualified_name()) == Some(functor)).then_some(relation)
    }

    /// The relation's live facts and rules, in relation order; none when it is not declared.
    fn rids(self, kb: &KnowledgeBase) -> Vec<crate::kb::RuleId> {
        kb.try_resolve_symbol(self.qualified_name())
            .map(|sym| kb.rules_by_functor(sym))
            .unwrap_or_default()
    }
}

/// `SortProvidesInfo`'s head and fields, the fields registered: what a writer of a provision
/// asserts it with — the loader (`Loader::load_provides_clause`), a pass deriving a row
/// (`eq_derive::assert_provides`), and the forwarding of one ([`assert_forwarded_provides`]).
pub(crate) struct ProvidesFactWriter {
    pub(crate) functor: Symbol,
    sort_ref: Symbol,
    spec: Symbol,
}

impl ProvidesFactWriter {
    pub(crate) fn resolve(kb: &mut KnowledgeBase) -> Self {
        let functor = kb.resolve_symbol(ProvisionRelation::Provides.qualified_name());
        let sort_ref = kb.intern("sort_ref");
        let spec = kb.intern("spec");
        kb.register_entity_fields(functor, vec![sort_ref, spec]);
        ProvidesFactWriter {
            functor,
            sort_ref,
            spec,
        }
    }

    /// The fields of `provider`'s provision of `spec_view`.
    pub(crate) fn args(
        &self,
        kb: &mut KnowledgeBase,
        provider: Symbol,
        spec_view: Value,
    ) -> Vec<(Symbol, Value)> {
        let sort_ref = kb.make_name_term_from_sym(provider);
        vec![
            (self.sort_ref, Value::term(sort_ref)),
            (self.spec, spec_view),
        ]
    }

    /// Assert `provider`'s provision of `spec_view` as a row a pass derives: a requirement
    /// clause of the provider, about it.
    pub(crate) fn assert_derived(
        &self,
        kb: &mut KnowledgeBase,
        provider: Symbol,
        spec_view: Value,
    ) -> RuleId {
        let args = self.args(kb, provider, spec_view);
        kb.assert_fact_carrier(
            self.functor,
            Vec::new(),
            args,
            crate::kb::ClauseKind::Requirement,
            provider,
            None,
            crate::kb::ClauseLabel::Content(provider),
        )
    }
}

/// `ProvidesConditionInfo`'s head and fields, the fields registered: what a writer of a
/// provision's `:- goals` tail asserts each condition with — the loader
/// (`Loader::load_provides_conditions`), a pass deriving a row
/// (`eq_derive::record_derived_conditions`), and the forwarding of one
/// ([`assert_forwarded_conditions`], [`assert_provision_condition`]).
pub(crate) struct ConditionFactWriter {
    pub(crate) functor: Symbol,
    sort_ref: Symbol,
    provided: Symbol,
    condition: Symbol,
    clause: Symbol,
    slot: Symbol,
}

impl ConditionFactWriter {
    pub(crate) fn resolve(kb: &mut KnowledgeBase) -> Self {
        let functor = kb.resolve_symbol(ProvisionRelation::Condition.qualified_name());
        let sort_ref = kb.intern("sort_ref");
        let provided = kb.intern("provided");
        let condition = kb.intern("condition");
        let clause = kb.intern("clause");
        let slot = kb.intern("slot");
        kb.register_entity_fields(functor, vec![sort_ref, provided, condition, clause, slot]);
        ConditionFactWriter {
            functor,
            sort_ref,
            provided,
            condition,
            clause,
            slot,
        }
    }

    /// The fields of `condition`, on clause `clause` of `carrier`'s provision `provided`, its
    /// slot as [`crate::kb::load::condition_slot_term`] writes it.
    pub(crate) fn args(
        &self,
        kb: &mut KnowledgeBase,
        carrier: Symbol,
        provided: Value,
        condition: &ProvisionCondition,
        clause: i64,
    ) -> Vec<(Symbol, Value)> {
        let carrier_term = kb.make_name_term_from_sym(carrier);
        let clause_term = kb.alloc(Term::Const(Literal::Int(clause)));
        let slot_term = crate::kb::load::condition_slot_term(kb, condition);
        vec![
            (self.sort_ref, Value::term(carrier_term)),
            (self.provided, provided),
            (self.condition, condition.spec().clone()),
            (self.clause, Value::term(clause_term)),
            (self.slot, Value::term(slot_term)),
        ]
    }

    /// Assert `condition` as a row a pass derives: a requirement clause of `carrier`, about it.
    pub(crate) fn assert_derived(
        &self,
        kb: &mut KnowledgeBase,
        carrier: Symbol,
        provided: Value,
        condition: &ProvisionCondition,
        clause: i64,
    ) -> RuleId {
        let args = self.args(kb, carrier, provided, condition, clause);
        kb.assert_fact_carrier(
            self.functor,
            Vec::new(),
            args,
            crate::kb::ClauseKind::Requirement,
            carrier,
            None,
            crate::kb::ClauseLabel::Content(carrier),
        )
    }
}

/// WI-20261010-ANK4X — THE ASSERT PATH'S HOOK: a fact of one of the two relations has
/// been stored as `rid`, and is filed. Called by `KnowledgeBase::push_value_head_entry`,
/// the one place a clause is stored, and by nothing else.
pub(crate) fn file_provision_fact(
    kb: &mut KnowledgeBase,
    relation: ProvisionRelation,
    rid: crate::kb::RuleId,
) {
    // Filed under the keys its head has NOW, whether or not the name table has moved
    // under the rows filed before it: if it has, the next read computes every key again
    // ([`keyed`]), this row's among them, and until a read nothing looks.
    let filing = Filing::of(kb, relation, rid);
    kb.provides_index.get_mut().file(rid, filing);
    kb.invalidate_empty_scope_resolve_cache();
}

/// The other half: the fact `rid` of `relation` is no longer a row. Called where a
/// clause stops being one — `KnowledgeBase::retract`, `clause_became_bodied` (a fact
/// given a generated goal) and `unindex_functor` (a clause taken out of the relation's
/// enumeration) — and by nothing else. By rule id, whatever keys the fact was filed
/// under, so it does not ask whether the name table has moved.
pub(crate) fn unfile_provision_fact(
    kb: &mut KnowledgeBase,
    relation: ProvisionRelation,
    rid: crate::kb::RuleId,
) {
    kb.provides_index.get_mut().unfile(relation, rid);
    kb.invalidate_empty_scope_resolve_cache();
}

/// THE LOAD'S OWN CHECK of the filed index, in a build with debug assertions: it is the
/// index a walk of the two relations builds, bucket for bucket — where the index was
/// last BUILT from the relation, before it took rows as they were asserted. A row
/// stored or removed past the assert path's hooks differs here, at `at` — or, if the
/// name table has moved since the index was keyed, at the re-keying [`keyed`] makes
/// first, which holds the index to the same rows.
#[cfg(debug_assertions)]
pub(crate) fn assert_filed_index_is_the_relations(kb: &KnowledgeBase, at: &str) {
    let scanned = ProvidesIndex::from_scan(kb);
    let differences = keyed(kb).differences_from(kb, &scanned);
    assert!(
        differences.is_empty(),
        "WI-20261010-ANK4X: at {at}, the provider index, filed row by row, is not the \
         index a walk of the provision relation builds:\n  {}",
        differences.join("\n  ")
    );
}

/// Where one fact of either relation is filed: the keys its head decodes to, by the ONE
/// function per relation that the assert path and a walk of the relation both call.
enum Filing {
    Provides(ProvidesFiling),
    /// The `conditions_by_carrier` key ([`condition_filing`]).
    Condition(Option<Symbol>),
}

impl Filing {
    fn of(kb: &KnowledgeBase, relation: ProvisionRelation, rid: crate::kb::RuleId) -> Filing {
        match relation {
            ProvisionRelation::Provides => Filing::Provides(provides_filing(kb, rid)),
            ProvisionRelation::Condition => Filing::Condition(condition_filing(kb, rid)),
        }
    }
}

/// Where one `SortProvidesInfo` fact is filed: each key `None` when the head has no
/// readable field for it. The fields are read INDEPENDENTLY — a fact with a readable
/// `spec` and no readable `sort_ref` is still in the spec bucket — which is why this is
/// not a [`ProvidesRow`]; `edge` is one, the decode [`provides_out_edges`] is defined by.
/// ONE FUNCTION A KEY, each called by the filing and by [`agreement_on`]'s walk, which
/// asks a fact for the one key its read is about.
struct ProvidesFiling {
    /// [`provides_spec_key`]: the `by_spec_base` key.
    spec_base: Option<Symbol>,
    /// [`provides_carrier_key`]: the `by_carrier` key.
    carrier: Option<Symbol>,
    /// [`provides_edge`], for a fact that has a carrier key: the `carrier_edges` entry.
    edge: Option<Symbol>,
}

/// [`ProvidesFiling`] of one clause of the relation: no key at all for a rule.
fn provides_filing(kb: &KnowledgeBase, rid: crate::kb::RuleId) -> ProvidesFiling {
    let carrier = provides_carrier_key(kb, rid);
    ProvidesFiling {
        spec_base: provides_spec_key(kb, rid),
        carrier,
        edge: carrier.and_then(|_| provides_edge(kb, rid)),
    }
}

/// The `by_spec_base` key of one clause of the provision relation: `canonical_sort_sym`
/// of its spec's base, or `None` for a rule and for a head whose `spec` does not read.
///
/// Through the view, as the row decoder reads it: a provision whose binding was written
/// through a type alias holds its spec on another carrier than a term, and a fact in no
/// bucket is a provider nothing finds.
fn provides_spec_key(kb: &KnowledgeBase, rid: crate::kb::RuleId) -> Option<Symbol> {
    if !kb.is_fact(rid) {
        return None;
    }
    let spec = crate::kb::op_info::head_field_value(kb, kb.rule_head_value(rid), "spec")?;
    let base = crate::kb::load::provides_spec_base_sym_view(kb, &spec)?;
    Some(kb.canonical_sort_sym(base))
}

/// The `by_carrier` key of one clause of the provision relation: `canonical_sort_sym` of
/// its `sort_ref`'s functor, or `None` for a rule and for a head with no readable one.
fn provides_carrier_key(kb: &KnowledgeBase, rid: crate::kb::RuleId) -> Option<Symbol> {
    if !kb.is_fact(rid) {
        return None;
    }
    let sort_ref = crate::kb::op_info::head_field_term(kb, kb.rule_head_value(rid), "sort_ref")?;
    let carrier = crate::kb::load::sort_ref_functor(kb, sort_ref)?;
    // WI-672: the carrier keys by canonical symbol. Two RESOLVED sort symbols
    // canonicalize equal iff they share a qualified name, so canonical keying
    // is exact for any resolved carrier — a top-level bare `sort Foo` keys
    // under itself and is queried under itself; a qualified carrier likewise.
    // The one shape canonical keying could NOT bridge is an UNRESOLVED bare
    // reference (`qualified_name_of` = its dotless raw name, no `by_qualified_name`
    // entry): the former `same_symbol` last-segment match papered over that,
    // canonical would misbucket it. A full-suite probe found ZERO bare-QN
    // carriers (resolved or not — every `provides` carrier is a qualified
    // enclosing sort, cf. WI-449), so this cannot arise today; assert it so a
    // future producer that regresses is LOUD, not a silent drop (repo rule).
    debug_assert!(
        !matches!(
            kb.symbols.get(carrier),
            crate::intern::SymbolDef::Unresolved { .. }
        ),
        "WI-672: SortProvidesInfo carrier `{}` is unresolved — canonical re-key \
         would misbucket it; resolve the `provides` carrier at its producer",
        kb.qualified_name_of(carrier),
    );
    Some(kb.canonical_sort_sym(carrier))
}

/// The `carrier_edges` entry of one fact of the provision relation: the canonical spec
/// base of the fact read as a ROW.
///
/// WI-864: the out-edge, decoded once — and through the ROW decoder
/// `provides_out_edges` is defined by ([`ProvidesRow`]), because a memo built from the
/// consumer's own decode is that function computed once, not a lookalike of it that
/// could drift. (Until WI-20260923-32XFQ the two read the spec base through two decoders
/// that disagreed about a user sort named `SortView`; there is one now, and this reads
/// it.)
fn provides_edge(kb: &KnowledgeBase, rid: crate::kb::RuleId) -> Option<Symbol> {
    decode_provides_row(kb, rid, |_| true).map(|row| kb.canonical_sort_sym(row.spec_base))
}

/// Where one `ProvidesConditionInfo` fact is filed — the canonical symbol of its
/// `sort_ref`'s functor — or `None` for a clause that is no condition row.
///
/// `sort_ref_functor` and a CANONICAL key, matching the consumer arm for arm — the rule
/// [`SymbolKeyedFactIndex`] states: key on whatever identity the consumer compares
/// with, which here is `same_sort_canonical` over a `sort_ref_functor` read.
/// (`build_requires_index` matches `Term::Fn` because ITS consumer does; follow the
/// consumer, not the sibling builder.)
///
/// NEITHER CHOICE IS DISTINGUISHED BY THE CORPUS TODAY, and that is recorded rather
/// than left for someone to assume otherwise: both mutations were MEASURED — bucketing
/// through a bare `Term::Fn` match, and keying on the raw symbol instead of the
/// canonical one — and the whole condition-index suite passes with either. Every
/// condition fact in a stdlib load has a `Term::Fn` `sort_ref` whose functor is already
/// canonical, because conditions are written on SORTS (a `Ref` comes from the WI-511
/// canon on a CONSTRUCTOR owner, and no `provides … :- …` has one). So these are
/// faithfulness choices, not defended positions: a future producer that writes a
/// constructor-owned or non-canonically-interned carrier would be served correctly by
/// this spelling and silently dropped by either other one — and a dropped fact here is
/// a provision read as UNCONDITIONAL, the `ProvisionConditionsTooWeak` over-claim minted
/// by an index. What IS pinned by a test is the carrier-agnostic head read:
///
/// THE CONSUMER'S OWN DECODE ([`decoded_condition_row`]), so the bucket holds exactly
/// the rids the readers can use — see that function for why all three readers share it.
/// A row it rejects is in no bucket AND invisible to the readers. The carrier-agnostic
/// head read is load-bearing and is NOT justified by the shipped derived rows — that
/// claim was MEASURED AND IS FALSE, recorded here so nobody re-derives it. A term-only
/// `fact_head_named_args` builder was tried and the whole condition-index suite still
/// passed: `eq_derive::record_derived_conditions` lowers every field through
/// `Value::term`, so its rows ARE term-carried. What fails is a head carrying a
/// denoted-bearing condition (a `Value::Node` inside the view, WI-662's shape on the
/// requires side) — `fact_head_named_args` is `None` for the whole head, the fact lands
/// in no bucket, and the provision silently reads UNCONDITIONAL. Driven by
/// `a_denoted_condition_fact_is_bucketed_not_dropped`, which builds exactly that head
/// because the loader cannot yet emit one.
fn condition_filing(kb: &KnowledgeBase, rid: crate::kb::RuleId) -> Option<Symbol> {
    let (owner, _, _) = decoded_condition_row(kb, rid)?;
    Some(kb.canonical_sort_sym(owner))
}

/// `ANTHILL_PROVIDES_INDEX_AGREEMENT=1` — WI-20261010-ANK4X's control. Every read of
/// the index is made BOTH WAYS: out of the bucket a row was filed in when it was
/// asserted, and by a walk of the relation as it stands, keeping what the same filing
/// function sends to that bucket NOW. A difference panics, naming the bucket's key and
/// both answers. A TEST INSTRUMENT, read once per process: the trap of an index that
/// takes rows as they come is a read that misses one — asserted earlier in the same
/// pass, by a door that does not file, or under a key that has since moved — and a
/// composite then silently not derived for, or derived twice, with the suite green.
/// `rustland/CLAUDE.md` has the run; it is the cost of the scans this ticket removed,
/// at every read of the load instead of the derivation's.
pub(crate) fn agreement_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("ANTHILL_PROVIDES_INDEX_AGREEMENT").is_ok_and(|v| v == "1"))
}

/// One of the index's four keyed reads, for [`agreement_on`]'s second way.
#[derive(Clone, Copy, Debug)]
pub(super) enum Bucket {
    SpecBase,
    Carrier,
    CarrierEdges,
    Conditions,
}

/// What a walk of the relation files in `bucket` under `key`, each entry with the edge
/// it carries (`None` outside [`Bucket::CarrierEdges`]). Each fact is asked for the ONE
/// key the bucket is keyed by, through the function the filing computes that key with —
/// not for all three: a load makes tens of thousands of reads, and a walk that decoded
/// every key of every fact for each made the control fourteen times the run (measured
/// on the library's unit tests, 349 s for 674).
fn scanned_bucket(
    kb: &KnowledgeBase,
    bucket: Bucket,
    key: Symbol,
) -> Vec<(crate::kb::RuleId, Option<Symbol>)> {
    let relation = match bucket {
        Bucket::Conditions => ProvisionRelation::Condition,
        Bucket::SpecBase | Bucket::Carrier | Bucket::CarrierEdges => ProvisionRelation::Provides,
    };
    relation
        .rids(kb)
        .into_iter()
        .filter_map(|rid| match bucket {
            Bucket::Conditions => (condition_filing(kb, rid) == Some(key)).then_some((rid, None)),
            Bucket::SpecBase => (provides_spec_key(kb, rid) == Some(key)).then_some((rid, None)),
            Bucket::Carrier => (provides_carrier_key(kb, rid) == Some(key)).then_some((rid, None)),
            Bucket::CarrierEdges => {
                if provides_carrier_key(kb, rid) != Some(key) {
                    return None;
                }
                provides_edge(kb, rid).map(|edge| (rid, Some(edge)))
            }
        })
        .collect()
}

thread_local! {
    /// How many reads of the index [`assert_bucket_agrees`] has checked on this thread.
    static AGREEMENT_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many reads of the provider index the agreement control has made BOTH WAYS on the
/// calling thread — none unless `ANTHILL_PROVIDES_INDEX_AGREEMENT=1`. THE INSTRUMENT'S
/// OWN CONTROL: a run reported clean under the switch is evidence only if the switch
/// took, and a test reads this before and after a load to say that it did
/// (`wi_ank4x_provider_index_takes_rows_test`, which writes what it observed into the
/// run's log). A libtest thread runs one test.
pub fn provider_index_agreement_reads_by_this_thread() -> usize {
    AGREEMENT_READS.with(|n| n.get())
}

/// What `bucket` holds under `key` as the index is FILED, in the shape
/// [`assert_bucket_agrees`] takes — for the tests of that check.
#[cfg(test)]
pub(super) fn filed_bucket(
    kb: &KnowledgeBase,
    bucket: Bucket,
    key: Symbol,
) -> Vec<(crate::kb::RuleId, Option<Symbol>)> {
    let index = keyed(kb);
    let rids = |buckets: &SymbolKeyedFactIndex| -> Vec<(crate::kb::RuleId, Option<Symbol>)> {
        buckets.get(key).iter().map(|rid| (*rid, None)).collect()
    };
    match bucket {
        Bucket::SpecBase => rids(&index.by_spec_base),
        Bucket::Carrier => rids(&index.by_carrier),
        Bucket::Conditions => rids(&index.conditions_by_carrier),
        Bucket::CarrierEdges => index
            .carrier_edges
            .get(&key)
            .into_iter()
            .flatten()
            .map(|(rid, edge)| (*rid, Some(*edge)))
            .collect(),
    }
}

/// [`agreement_on`]'s check of one read: `filed` is what the bucket answered.
pub(super) fn assert_bucket_agrees(
    kb: &KnowledgeBase,
    bucket: Bucket,
    key: Symbol,
    filed: &[(crate::kb::RuleId, Option<Symbol>)],
) {
    AGREEMENT_READS.with(|n| n.set(n.get() + 1));
    let scanned = scanned_bucket(kb, bucket, key);
    if filed == scanned.as_slice() {
        return;
    }
    let render = |entries: &[(crate::kb::RuleId, Option<Symbol>)]| -> String {
        let rows: Vec<String> = entries
            .iter()
            .map(|(rid, _)| {
                let head = kb.rule_head_value(*rid);
                let sort_ref = crate::kb::op_info::head_field_term(kb, head, "sort_ref")
                    .and_then(|t| crate::kb::load::sort_ref_functor(kb, t))
                    .map_or("?", |s| kb.qualified_name_of(s));
                let about = ["spec", "provided"]
                    .into_iter()
                    .find_map(|field| crate::kb::op_info::head_field_value(kb, head, field))
                    .and_then(|v| crate::kb::load::provides_spec_base_sym_view(kb, &v))
                    .map_or("?", |s| kb.qualified_name_of(s));
                format!("{rid:?} {sort_ref} provides {about}")
            })
            .collect();
        format!("[{}]", rows.join(", "))
    };
    panic!(
        "ANTHILL_PROVIDES_INDEX_AGREEMENT: the provider index and the relation disagree \
         about {bucket:?} of `{}` — the index was filed {}, a walk of the relation gives {}",
        kb.qualified_name_of(key),
        render(filed),
        render(&scanned),
    );
}

/// The rids filed under `key_canon` in one of the index's three rid buckets, copied
/// out, with [`agreement_on`]'s check of the read.
fn bucket_rids(
    kb: &KnowledgeBase,
    bucket: Bucket,
    key_canon: Symbol,
) -> Vec<crate::kb::RuleId> {
    let rids = {
        let index = keyed(kb);
        let buckets = match bucket {
            Bucket::SpecBase => &index.by_spec_base,
            Bucket::Carrier => &index.by_carrier,
            Bucket::Conditions => &index.conditions_by_carrier,
            Bucket::CarrierEdges => unreachable!("the edges are read by `carrier_edge_targets`"),
        };
        buckets.get(key_canon).to_vec()
    };
    if agreement_on() {
        let filed: Vec<_> = rids.iter().map(|rid| (*rid, None)).collect();
        assert_bucket_agrees(kb, bucket, key_canon, &filed);
    }
    rids
}

/// WI-660 — the provides-fact rids for a SPEC-BASE-keyed lookup: the `by_spec_base`
/// bucket. It keys on `canonical_sort_sym(base)`, so the caller passes a canonical spec
/// symbol. EXACT since WI-20261010-ANK4X — every fact in it has that spec base, and
/// every live fact with that spec base is in it — where the answer was every provision
/// fact there is while the index was dropped; a consumer's own per-fact filter is then
/// a second read of the same key, kept where it also decodes the row.
pub(super) fn provides_rids_by_spec(
    kb: &KnowledgeBase,
    spec_canon: Symbol,
) -> Vec<crate::kb::RuleId> {
    bucket_rids(kb, Bucket::SpecBase, spec_canon)
}

/// WI-660/WI-672 — the provides-fact rids for a CARRIER-keyed lookup: the canonical-carrier
/// bucket. It keys on `canonical_sort_sym(carrier)`, so the caller passes the CANONICAL
/// carrier — the transitive `provides` walk (WI-864) canonicalizes once per walk and then
/// carries canonical symbols, and relying on `canonical_sym`'s idempotence per hop would
/// make the extra call harmless, not free. Exact, as [`provides_rids_by_spec`] is.
pub(super) fn provides_rids_by_carrier_canon(
    kb: &KnowledgeBase,
    carrier_canon: Symbol,
) -> Vec<crate::kb::RuleId> {
    bucket_rids(kb, Bucket::Carrier, carrier_canon)
}

/// WI-864 — the decoded edges out of a canonical carrier: the canonical spec bases it
/// directly provides, in relation order. [`provides_out_edges`]' read.
pub(super) fn carrier_edge_targets(kb: &KnowledgeBase, carrier_canon: Symbol) -> SmallVec<[Symbol; 4]> {
    let edges: SmallVec<[(crate::kb::RuleId, Symbol); 4]> =
        keyed(kb).carrier_edges.get(&carrier_canon).cloned().unwrap_or_default();
    if agreement_on() {
        let filed: Vec<_> = edges.iter().map(|(rid, edge)| (*rid, Some(*edge))).collect();
        assert_bucket_agrees(kb, Bucket::CarrierEdges, carrier_canon, &filed);
    }
    edges.into_iter().map(|(_, edge)| edge).collect()
}

/// The witness carriers remembered for `spec_sort`, if a guard has asked before
/// ([`ProvidesIndex`]'s `witness_carriers`).
pub(super) fn remembered_witness_carriers(
    kb: &KnowledgeBase,
    spec_sort: Symbol,
) -> Option<Rc<[Symbol]>> {
    keyed(kb).witness_carriers.borrow().get(&spec_sort).cloned()
}

/// Remember `carriers` as `spec_sort`'s witness carriers.
pub(super) fn remember_witness_carriers(kb: &KnowledgeBase, spec_sort: Symbol, carriers: Rc<[Symbol]>) {
    keyed(kb).witness_carriers.borrow_mut().insert(spec_sort, carriers);
}

/// Does `carrier_canon` provide `spec_canon` through one or more provides edges — both
/// canonical ([`sort_provides`] converts them). Read from [`ProvidesIndex`]'s `reach`,
/// walked ([`provides_reach_walk`]) the first time a carrier is asked.
pub(super) fn provides_reaches(kb: &KnowledgeBase, carrier_canon: Symbol, spec_canon: Symbol) -> bool {
    let remembered = keyed(kb).reach.borrow().get(&carrier_canon).map(|r| r.contains(&spec_canon));
    if let Some(hit) = remembered {
        // The memo held to its definition, under the index's control.
        if agreement_on() {
            let walked = provides_reach_walk(kb, carrier_canon).contains(&spec_canon);
            assert!(
                hit == walked,
                "ANTHILL_PROVIDES_INDEX_AGREEMENT: the reach remembered for `{}` says it {} \
                 `{}`, and its provides edges say it {}",
                kb.qualified_name_of(carrier_canon),
                if hit { "provides" } else { "does not provide" },
                kb.qualified_name_of(spec_canon),
                if walked { "does" } else { "does not" },
            );
        }
        return hit;
    }
    let reached = provides_reach_walk(kb, carrier_canon);
    let hit = reached.contains(&spec_canon);
    keyed(kb).reach.borrow_mut().insert(carrier_canon, reached);
    hit
}

/// WI-20260923-32XFQ — ONE `anthill.reflect.SortProvidesInfo` fact, decoded: THE row reader
/// of the provision relation. Sixteen readers across the typer spelled this decode each for
/// itself — iterate the rids, skip a non-fact, read `sort_ref` → provider and `spec` → view
/// and base, `continue` on any missing field — and read it through [`provides_rows`],
/// [`provides_rows_of_provider`] and [`provides_rows_of_spec`] now. The two keyed forms
/// carry a per-fact canonical filter on the bucket's own key. It decided the answer while
/// the bucket could be a scan of EVERY provision fact (the index dropped, until
/// WI-20261010-ANK4X) — `self_supplied_entries` records a reader that once forgot it
/// (WI-660/672) and read another carrier's conversion as its own — and is now the row
/// decode saying again what the bucket said.
///
/// NOT read through here, deliberately: [`provides_filing`], which keys a rid under
/// each field INDEPENDENTLY (a fact with a readable `spec` and no readable `sort_ref` is still
/// in the spec bucket), and [`spec_has_any_providers`], which asks that bucket. Both are
/// keyed on one field; a row is all of them.
///
/// A row exists only when every field decodes, on whichever carrier the fact holds it: a
/// provision whose binding was written through a type alias holds its spec as a value, and
/// is a row like any other. Every reader takes the spec and its bindings through the view.
///
/// ONE DECODE PER FIELD. Until WI-20260923-32XFQ two fields had a second one kept apart,
/// and both second spellings were wrong answers, found by program: the SPEC BASE (the
/// loader's `provides_spec_base_sym` took a user sort named `SortView` for the reflect
/// wrapper by its last segment, where [`unwrap_spec_view`] took `anything.SortView` by its
/// suffix — both now ask [`is_sort_view_functor`], by identity), and the PROVIDER
/// (`crate::kb::load::sort_ref_functor` preferred a `name:` child, so an applied carrier
/// whose parameter is called `name` read as that parameter's value, where two dispatch
/// readers took the bare head — it reads the head now).
#[derive(Clone, Debug)]
pub(crate) struct ProvidesRow {
    pub(crate) rid: crate::kb::RuleId,
    /// The `sort_ref`, RAW: the providing sort for a `provides` clause, the DERIVED carrier
    /// for a namespace-level instance fact. The PROVIDER, not the dispatch carrier — a
    /// witness names its carrier in the spec's bindings ([`witness_dispatch_carrier`]),
    /// though the index calls this key `carrier` ([`provides_rids_by_carrier_canon`]).
    pub(crate) provider: Symbol,
    /// The `spec` field as the fact holds it: the full `SortView`, or a bare spec
    /// reference — a term, or a value where a binding rides an occurrence.
    pub(crate) spec_view: Value,
    /// The spec's base sort, RAW.
    pub(crate) spec_base: Symbol,
}

impl ProvidesRow {
    /// The sort the row provides AT, read at its spec's carrier parameter `carrier_param`:
    /// the sort its view binds there, or the provider where it binds none — no parameter to
    /// read, or a bare spec, whose view binds nothing ([`Self::bindings`]). The one reading of
    /// `row_about` (provision.rs) and `row_dispatches_at` (dict.rs). The second read a binding off a view that was
    /// no `SortView`, which the first did not: a row written by hand, `fact
    /// SortProvidesInfo(sort_ref: W, spec: Shows[T = Foo])`, was one at `W` to the first and at
    /// `Foo` to the second (MEASURED 2026-12-21). Only the loader writes a row now, each spec
    /// with bindings a `SortView` (`LoadError::ClauseOfLoaderRecord`, kernel-language §5.1).
    pub(crate) fn provided_at(&self, kb: &KnowledgeBase, carrier_param: Option<Symbol>) -> Symbol {
        carrier_param
            .filter(|_| view_is_sort_view(kb, &self.spec_view))
            .and_then(|param| provision_binding_at_param(kb, param, &self.spec_view))
            .map_or(self.provider, |(_, base)| base)
    }

    /// The view's NAMED bindings, as [`unwrap_spec_view_value`] reads them — so a bare
    /// application (`Spec[T = X]` with no `SortView` wrapper) contributes none, and the
    /// view's POSITIONAL bindings are not here either. A reader that needs either reads
    /// [`Self::spec_view`] itself. Values, as every reader of a provision's bindings takes
    /// them: each on the carrier the stored view holds it on.
    ///
    /// DECODED WHEN ASKED, not with the row. A stdlib load decodes 155 000 rows (MEASURED,
    /// WI-20260829-2NMXA) and most are read for their provider and base alone — the
    /// provision walks filter on those — so a row that carried its bindings paid for a list
    /// nearly every reader dropped: 4–5 % of the load once a binding was a value.
    pub(super) fn bindings(&self, kb: &KnowledgeBase) -> SmallVec<[(Symbol, Value); 2]> {
        spec_view_bindings_value(kb, &self.spec_view)
    }
}

/// WI-20260923-32XFQ — the fields every sort-clause reflect fact shares. `SortProvidesInfo`,
/// `SortRequiresInfo` and `ProvidesConditionInfo` are each a fact with a `sort_ref` (the
/// sort the clause is written on) and one more named field: `(owner through
/// `sort_ref_functor`, the field)`, or `None` for a rule or a missing field.
///
/// Read through the view: the field comes back on the carrier the fact holds it on — a
/// spec with a binding written through a type alias, or one that holds a value, is an
/// occurrence.
pub(super) fn sort_clause_fields(
    kb: &KnowledgeBase,
    rid: crate::kb::RuleId,
    field: &str,
) -> Option<(Symbol, Value)> {
    if !kb.is_fact(rid) {
        return None;
    }
    let head = kb.rule_head_value(rid);
    let sort_ref = crate::kb::op_info::head_field_term(kb, head, "sort_ref")?;
    let owner = crate::kb::load::sort_ref_functor(kb, sort_ref)?;
    let value = crate::kb::op_info::head_field_value(kb, head, field)?;
    Some((owner, value))
}

/// The `spec` of one fact of the provision relation, on the carrier the fact holds it on.
/// `None` for a head with no such field; the caller has asked `is_fact`. For a reader that
/// walks a bucket's facts itself and must tell "not readable" from "not a row" — every
/// other reader takes a [`ProvidesRow`].
pub(super) fn provision_fact_spec(kb: &KnowledgeBase, rid: crate::kb::RuleId) -> Option<Value> {
    crate::kb::op_info::head_field_value(kb, kb.rule_head_value(rid), "spec")
}

/// [`ProvidesRow`]'s decoder: `None` for anything that is not a row, and for a row whose
/// provider `keep` refuses. For this module's iterators, so that a reader cannot pair it
/// with a bucket and forget the bucket's re-filter — and for ONE reader outside it,
/// `sealed::provisions_that_change_a_sealed_dispatch`, which picks rows by their slot
/// and wants no bucket at all (WI-20261010-9BKZ4).
///
/// `keep` is asked BEFORE the spec is unwrapped: a row it refuses costs one field read.
pub(super) fn decode_provides_row(
    kb: &KnowledgeBase,
    rid: crate::kb::RuleId,
    keep: impl Fn(Symbol) -> bool,
) -> Option<ProvidesRow> {
    if !kb.is_fact(rid) {
        return None;
    }
    let head = kb.rule_head_value(rid);
    let sort_ref = crate::kb::op_info::head_field_term(kb, head, "sort_ref")?;
    let provider = crate::kb::load::sort_ref_functor(kb, sort_ref)?;
    if !keep(provider) {
        return None;
    }
    let spec_view = crate::kb::op_info::head_field_value(kb, head, "spec")?;
    let spec_base = crate::kb::load::provides_spec_base_sym_view(kb, &spec_view)?;
    Some(ProvidesRow {
        rid,
        provider,
        spec_view,
        spec_base,
    })
}

/// Every provision row, in relation order — a scan of the whole relation, and empty when
/// `SortProvidesInfo` is not declared at all.
pub(super) fn provides_rows(kb: &KnowledgeBase) -> impl Iterator<Item = ProvidesRow> + '_ {
    provides_rows_from(kb, 0)
}

/// [`provides_rows`] from rule slot `first_slot` on — the rows asserted since the KB held
/// that many clauses, none below it decoded.
pub(super) fn provides_rows_from(
    kb: &KnowledgeBase,
    first_slot: usize,
) -> impl Iterator<Item = ProvidesRow> + '_ {
    kb.try_resolve_symbol("anthill.reflect.SortProvidesInfo")
        .map(|sym| kb.rules_by_functor(sym))
        .unwrap_or_default()
        .into_iter()
        .filter(move |rid| rid.index() >= first_slot)
        .filter_map(move |rid| decode_provides_row(kb, rid, |_| true))
}

/// The rows whose PROVIDER is `provider` — the carrier-keyed bucket
/// ([`provides_rids_by_carrier_canon`]) with its re-filter built in: canonical sort identity,
/// [`same_sort_canonical`]'s.
pub(super) fn provides_rows_of_provider(
    kb: &KnowledgeBase,
    provider: Symbol,
) -> impl Iterator<Item = ProvidesRow> + '_ {
    provides_rows_of_provider_canon(kb, kb.canonical_sort_sym(provider))
}

/// [`provides_rows_of_provider`] for a caller that already holds the CANONICAL provider —
/// the transitive `provides` walk ([`provides_out_edges`]), which canonicalizes once per walk
/// rather than once per hop.
pub(super) fn provides_rows_of_provider_canon(
    kb: &KnowledgeBase,
    provider_canon: Symbol,
) -> impl Iterator<Item = ProvidesRow> + '_ {
    provides_rids_by_carrier_canon(kb, provider_canon)
        .into_iter()
        .filter_map(move |rid| {
            decode_provides_row(kb, rid, |p| {
                p == provider_canon || kb.canonical_sort_sym(p) == provider_canon
            })
        })
}

/// The rows providing `spec` — the spec-base bucket ([`provides_rids_by_spec`]), each fact
/// of it decoded as a ROW: a fact in the bucket whose `sort_ref` does not read is filed
/// under its spec and is a row to nobody.
pub(super) fn provides_rows_of_spec(
    kb: &KnowledgeBase,
    spec: Symbol,
) -> impl Iterator<Item = ProvidesRow> + '_ {
    let spec_canon = kb.canonical_sort_sym(spec);
    provides_rows_of_spec_in(kb, spec_canon, provides_rids_by_spec(kb, spec_canon))
}

/// WI-20260829-K0E8T — [`provides_rows_of_spec`] over rids the caller has already fetched
/// with [`provides_rids_by_spec`], for the one caller that must SEE the bucket before it
/// decides to walk it: [`witness_provides_admissibly`]'s gate, entered on the failure path
/// of every bare↔bare compatibility check, whose bucket is empty at 1263 of 1267
/// stdlib-load entries. Going through [`provides_rows_of_spec`] would canonicalize the spec
/// a second time (an FQN string hash) before it knows there is anything to compare.
///
/// The re-filter is CANONICAL, as the bucket is (WI-20260923-N3W68 #10): a provision whose
/// `SortView` base was resolved in another import scope is in the canonical bucket, and a
/// RAW compare then drops it — the silent no-op [`provider_spec_view_bindings`] warns of.
/// `collect_provides_candidates` compared raw until N3W68; a probe on "canonical-equal,
/// raw-different" fired zero times across the workspace suite, so that change served no
/// program newly.
pub(super) fn provides_rows_of_spec_in(
    kb: &KnowledgeBase,
    spec_canon: Symbol,
    rids: Vec<crate::kb::RuleId>,
) -> impl Iterator<Item = ProvidesRow> + '_ {
    rids.into_iter()
        .filter_map(move |rid| decode_provides_row(kb, rid, |_| true))
        .filter(move |row| kb.canonical_sort_sym(row.spec_base) == spec_canon)
}

/// WI-20260920-E3DC5 — ONE decoder for a `ProvidesConditionInfo` fact, shared by its three
/// readers: [`provision_conditions`], [`conditioned_provision_pairs`], and the
/// `conditions_by_carrier` bucket that [`condition_filing`] keys.
///
/// EXTRACTED BECAUSE THE THIRD READER ARRIVED. Two of these existed as one function's body;
/// adding a bucket and a sweep would have made three copies of one criterion kept in step
/// by hand — the shape `carrier_edges`' doc refuses in so many words ("using the consumer's
/// own decode makes the memo the function, not a lookalike"), and the shape WI-838's
/// cross-kind blind spot came from. A bucket that decodes `sort_ref` even slightly
/// differently from the predicate reading out of it files facts where nobody looks, and
/// reads as the relation being EMPTY for that sort — which for this relation means a
/// conditional provision read as UNCONDITIONAL.
///
/// Carrier-agnostic throughout (`rule_head_value` + `head_field_term` / `head_field_value`),
/// and `sort_ref` through `sort_ref_functor` rather than a `Term::Fn` shape test:
/// `make_name_term_from_sym` applies the WI-511 canon and yields a `Ref` for a constructor
/// owner. The sibling reader `check_provider_requires` decodes the same field the same way.
///
/// `None` for a non-fact or a row missing any of the three fields — the rid is then in no
/// bucket AND invisible to both readers, which is the agreement that matters. The `clause`
/// index is NOT read here: only `provision_conditions` needs it, and it is the one field
/// whose absence is tolerated (it defaults) rather than disqualifying.
///
/// WI-20261130-C77F3 — `slot` decides which [`ProvisionCondition`] the row is: `none()` a plain
/// one, `some(O)` one on the named slot `O`. A row whose `slot` is missing or reads as neither
/// — a fact WRITTEN of the relation, whose omitted field the loader fills with a variable — is
/// no condition, as a row missing any other field is.
pub(super) fn decoded_condition_row(
    kb: &KnowledgeBase,
    rid: crate::kb::RuleId,
) -> Option<(Symbol, Symbol, ProvisionCondition)> {
    if !kb.is_fact(rid) {
        return None;
    }
    let head = kb.rule_head_value(rid);
    let sort_ref = crate::kb::op_info::head_field_term(kb, head, "sort_ref")?;
    let owner = crate::kb::load::sort_ref_functor(kb, sort_ref)?;
    let provided = crate::kb::op_info::head_field_value(kb, head, "provided")?;
    let condition = crate::kb::op_info::head_field_value(kb, head, "condition")?;
    let provided_base = spec_base_functor(kb, &provided)?;
    let slot = crate::kb::op_info::head_field_term(kb, head, "slot")?;
    let condition = match condition_slot(kb, slot)? {
        None => ProvisionCondition::Spec(condition),
        Some(slot) => ProvisionCondition::AtSlot {
            slot,
            spec: condition,
        },
    };
    Some((owner, provided_base, condition))
}

/// A `ProvidesConditionInfo` row's `slot`: `Some(None)` for `none()`, `Some(Some(O))` for
/// `some(O)` — `O` the slot's parameter — `None` for anything else.
fn condition_slot(kb: &KnowledgeBase, slot: TermId) -> Option<Option<Symbol>> {
    match kb.get_term(slot) {
        Term::Ref(f) if kb.qualified_name_of(*f) == "anthill.prelude.Option.none" => Some(None),
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } if kb.qualified_name_of(*functor) == "anthill.prelude.Option.some" => {
            let value = match (pos_args.as_slice(), named_args.as_slice()) {
                ([v], []) | ([], [(_, v)]) => *v,
                _ => return None,
            };
            Some(Some(view_ref_symbol(kb, &TermIdView(value))?))
        }
        _ => None,
    }
}

/// WI-20260920-E3DC5 — the `ProvidesConditionInfo`-fact rids for a CARRIER-keyed lookup:
/// the canonical-`sort_ref` bucket of [`ProvidesIndex`]. It keys on
/// `canonical_sort_sym(sort_ref-functor)`, so the caller passes any sort symbol. Exact,
/// as [`provides_rids_by_spec`] is: until WI-20261010-ANK4X this was every condition fact
/// there is while the index was dropped — the state the whole derive block ran in.
pub(super) fn condition_rids_by_carrier(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
) -> Vec<crate::kb::RuleId> {
    bucket_rids(kb, Bucket::Conditions, kb.canonical_sort_sym(sort_sym))
}

/// WI-1112 — the SortRequiresInfo-fact rids for a SORT-keyed lookup: the
/// canonical-`sort_ref` bucket when the index (a [`SymbolKeyedFactIndex`] stored directly
/// as `KnowledgeBase::requires_index`) is built, else a live scan of every
/// SortRequiresInfo fact (the pre-build / no-index fallback — and the state the index is
/// deliberately left in across every load-time mutation window). The bucket keys on
/// `canonical_sort_sym(sort_ref-functor)`, so the caller passes any sort symbol and the
/// lookup canonicalizes it; the one consumer keeps its own per-fact `same_sort_canonical`
/// re-filter, which is load-bearing on the scan fallback (it returns EVERY requires fact).
pub(super) fn requires_rids_by_sort(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
) -> Vec<crate::kb::RuleId> {
    SymbolKeyedFactIndex::rids_or_scan(
        kb,
        kb.requires_index.as_ref(),
        kb.canonical_sort_sym(sort_sym),
        "anthill.reflect.SortRequiresInfo",
    )
}

/// WI-1112 — build the SortRequiresInfo index (a [`SymbolKeyedFactIndex`]) in ONE pass
/// over the requires facts, bucketing each by the CANONICAL symbol of its `sort_ref`
/// field's functor — the exact key [`collect_sort_requires`] compares with
/// `same_sort_canonical`.
///
/// READ CARRIER-AGNOSTICALLY (`rule_head_value` + `op_info::head_field_term`), matching
/// the consumer arm for arm. This is not stylistic: a value-fact SortRequiresInfo — a
/// denoted-bearing spec, WI-662 — has NO `fact_head_named_args`, so building this the way
/// `build_sort_info_index` builds its own (term-only named args) would leave exactly those
/// facts in no bucket, and a bucket miss is a MISSING REQUIREMENT, not a slow answer.
/// Driven by `wi1112_requires_index_tests::a_denoted_requires_fact_is_bucketed_not_dropped`
/// — and NOT by `wi662_carrier_agnostic_requires_test`, which is where one would look
/// first: MEASURED, all three of its tests pass with the term-only builder in place,
/// because they read the chain immediately after `invalidate_requires_chain_cache` and so
/// measure the SCAN. The distinguishing assertion is that the index is `Some` at the read.
///
/// A `sort_ref` that is not a `Term::Fn` is left unbucketed, because the consumer matches
/// no other shape — the same faithfulness rule `build_sort_info_index` states for its
/// `name` field. Non-facts are skipped for the same reason (`anthill-cli`'s `run`
/// fixtures do write a bodied `rule SortRequiresInfo(…) :- …`, which the consumer's own
/// `is_fact` guard already excludes).
///
/// WHERE IT IS BUILT, AND WHY NOWHERE ELSE. `type_check_sorts` start, beside
/// `build_sort_info_index`, and once more at the end of
/// `load_phase_inner` (after the last `invalidate_requires_chain_cache`) so the RUNTIME
/// readers inherit a live index. Both producers are done before the first of those:
/// `Loader::load_requires_decl` during the per-file load, and
/// `load::resolve_requires_bindings` — which RETRACTS and re-asserts, so a stale bucket
/// would serve a retracted rid — inside `resolve_instantiations`. A
/// `LoadOptions { run_typer: false }` load runs both of those and NO type-check, so it
/// deliberately gets no build at all: `load_phase_inner` resets the index at its start and
/// the partial path returns above both build points, leaving it `None`, i.e. scanning.
/// (That partial shape was a separate `load::load` entry point until WI-20260901-Q68AK;
/// the rule is unchanged, the door is now an option on the one pipeline.)
///
/// A future producer that runs after a build must call
/// `KnowledgeBase::invalidate_requires_chain_cache`, which drops this index — the one
/// invalidation point, shared with the chain caches computed from the same relation.
pub(crate) fn build_requires_index(kb: &mut KnowledgeBase) {
    let Some(requires_sym) = kb.try_resolve_symbol("anthill.reflect.SortRequiresInfo") else {
        return;
    };
    let mut index = SymbolKeyedFactIndex::default();
    for rid in kb.rules_by_functor(requires_sym) {
        if !kb.is_fact(rid) {
            continue;
        }
        let head = kb.rule_head_value(rid);
        let Some(sort_ref_tid) = crate::kb::op_info::head_field_term(kb, head, "sort_ref") else {
            continue;
        };
        // `sort_ref_functor`, the provides side's decoder — see `collect_sort_requires`,
        // the scan this bucket must agree with, for why not a `Term::Fn` shape test.
        let Some(sr_functor) = crate::kb::load::sort_ref_functor(kb, sort_ref_tid) else {
            continue;
        };
        index.insert(kb.canonical_sort_sym(sr_functor), rid);
    }
    kb.requires_index = Some(index);
}

/// WI-671/WI-672 — the SortInfo-fact rids for a sort-keyed lookup: the canonical-sort
/// bucket when the index (a [`SymbolKeyedFactIndex`] stored directly as
/// `KnowledgeBase::sort_info_index`) is built, else a live scan of every SortInfo fact
/// (the pre-build / no-index fallback the load-time consumers hit). Collapses the
/// identical fast-path/fallback selection the four keyed consumers share; each keeps its
/// own per-fact `name` read over the returned rids.
pub(crate) fn sort_info_rids_by_sort(
    kb: &KnowledgeBase,
    sort_sym: Symbol,
) -> Vec<crate::kb::RuleId> {
    SymbolKeyedFactIndex::rids_or_scan(
        kb,
        kb.sort_info_index.as_ref(),
        kb.canonical_sort_sym(sort_sym),
        "anthill.reflect.SortInfo",
    )
}

/// WI-671/WI-672 — build the SortInfo index (a [`SymbolKeyedFactIndex`]) in ONE pass over
/// the SortInfo facts, bucketing each by the CANONICAL sort symbol (`canonical_sort_sym`)
/// of its `name` field. `SortInfo.name` is always a resolved sort functor (`emit_sort_info`
/// emits `Term::Ref(sort_functor)`), so its canonical symbol IS the sort identity — an
/// exact key that de-conflates two DISTINCT sorts merely sharing a last segment (spec §8.6;
/// see `KnowledgeBase::sort_info_index`). Called at `type_check_sorts` start, when every
/// SortInfo fact is asserted and the relation is frozen for the rest of the load. Value-fact heads (no named args) are skipped, as every keyed
/// consumer skips them.
///
/// WI-1008 — `emit_sort_info` is no longer the SOLE producer: `merge_secondary_entry_operations`
/// re-asserts a sort's record to add the operations its SECONDARY ENTRIES declare (059 R2).
/// Build-once stays sound because that pass runs in `resolve_instantiations`, strictly
/// before this call, and it drops `sort_info_index` when it rewrites — so nothing this
/// builds from can be a retracted slot. A future writer that runs AFTER this point must
/// drop the index too; a retracted RuleId left in a bucket is served, not detected
/// (`is_fact` reads a retracted slot happily).
pub(crate) fn build_sort_info_index(kb: &mut KnowledgeBase) {
    let Some(sort_info_sym) = kb.try_resolve_symbol("anthill.reflect.SortInfo") else {
        return;
    };
    let mut index = SymbolKeyedFactIndex::default();
    for rid in kb.rules_by_functor(sort_info_sym) {
        if !kb.is_fact(rid) {
            continue;
        }
        let Some(named) = kb.fact_head_named_args(rid) else {
            continue;
        };
        let Some(name_tid) = get_named_arg(kb, &named, "name") else {
            continue;
        };
        // The `name` field's Symbol, across the shapes the consumer reads: a bare `Ref`
        // (what `emit_sort_info` always emits) or a `Fn` head's functor (the consumers'
        // defensive read). Any other shape is matched by no consumer, so leaving it
        // unbucketed is faithful.
        let name_sym = match kb.get_term(name_tid) {
            Term::Ref(s) => *s,
            Term::Fn { functor, .. } => *functor,
            _ => continue,
        };
        index.insert(kb.canonical_sort_sym(name_sym), rid);
    }
    kb.sort_info_index = Some(index);
}

/// WI-325 — true iff at least one `SortProvidesInfo` fact exists whose
/// spec base matches `spec_sort`, regardless of whether the bindings
/// match any particular per-call goal. Used as one leg of
/// `spec_warrants_abstract_check`.
///
/// WI-617 — both sides are compared under `canonical_sort_sym`, matching the
/// sibling `impl_sorts_providing_spec`. A sort interns under multiple `Symbol`
/// ids (bare vs qualified); a provider fact's spec base may intern under a
/// non-canonical symbol relative to the queried `spec_sort`. A raw `==` would
/// then read false, `carrier_is_abstract_spec` would return false, and the
/// abstract-spec-carrier dispatch gates (WI-598/601/608/609/614) would spuriously
/// skip — regressing a legitimately-abstract spec value to a loud dispatch error.
pub(crate) fn spec_has_any_providers(kb: &KnowledgeBase, spec_sort: Symbol) -> bool {
    // 077 S3b, the step after 6b++ — every declared sort provides `TypeValue`, made from its
    // type where a call needs it (`synth::sort_type_value_instance`) and stored as no row, so
    // the bucket is empty and the answer is yes. Read off the bucket, `tv[B](x: B) =
    // TypeValue.type_value[T = B]()` lost the refusal a spec with providers gets at an
    // uncovered parameter ("covering abstract type parameter") and loaded (MEASURED:
    // `wi_9wvt7_type_value_bracket_test::a_type_argument_nothing_supplies_is_refused_at_load`).
    if super::synth::provided_by_every_sort(kb, spec_sort) {
        return true;
    }
    // 077 S3b, the `SortDomain` step — a sort's `SortDomain` is made at the call from its domain
    // where it writes none (`domain_made_at_the_call`), and stored as no row. So where any sort
    // has a domain, the spec has providers, as the rows stored for every such sort said before.
    // Its `SortDomainFill` is too (proposal 077.1).
    if super::rules::is_domain_spec(kb, spec_sort) && kb.some_sort_has_a_domain() {
        return true;
    }
    // WI-660: "any provider of this spec?" is a non-empty spec-base bucket of the provider
    // index — keyed on the `canonical_sort_sym(base)` this asks with, and holding live
    // facts only (WI-20261010-ANK4X: a retract takes its fact out). Asked of the bucket
    // where it lies: this is a yes or no, at seven call sites of the typer.
    let spec_canon = kb.canonical_sort_sym(spec_sort);
    if agreement_on() {
        return !provides_rids_by_spec(kb, spec_canon).is_empty();
    }
    !keyed(kb).by_spec_base.get(spec_canon).is_empty()
}

/// WI-598 — true iff `carrier_sym` is itself an ABSTRACT spec sort: it has no
/// entity constructors of its own (no concrete representation) AND other sorts
/// `provides` it (it is an interface, not just an empty concrete sort). A value
/// whose static type is such a sort — e.g. `FiniteStream`, the declared return of
/// the finite `map`/`filter` — is an instance of that sort, so a body-less
/// carrier-param spec op on it runs the instance's member (proposal 073 §2) rather
/// than resolve the spec sort's OWN `requires` chain (which `FiniteStream provides
/// Stream → Stream requires EffectsRuntime[E]` leaves unsatisfiable at an abstract
/// access row). The constructor check keeps a CONCRETE carrier that happens to
/// provide a spec (a `List`, whose nil/cons make it concrete) on the concrete
/// dispatch path; the provider check keeps a constructor-less but non-spec sort
/// (none today) from silently deferring.
///
/// `sort_has_constructors` is the canonical data-sort-vs-spec predicate (qualified-
/// name based, so canonical-insensitive); `carrier_sym` is canonicalized before the
/// provider check so a non-canonical interning of the same logical sort still
/// matches its `SortProvidesInfo` facts.
///
/// WI-20260831-PYNS2 — ONE CALLER DELIBERATELY ASKS ITS QUESTION ABOVE THIS PREDICATE.
/// [`carrier_param_receiver`]'s WI-609 REFLEXIVE arm (carrier == the spec declaring the
/// called operation) keeps the constructor leg and drops the PROVIDER one, because
/// spec-hood is settled there by construction and the "non-spec sort" the provider leg
/// guards against cannot be the answer. Under the whole predicate, a spec no carrier
/// provides YET could not read its own row parameter off a receiver's written type
/// argument. Every other caller wants both legs.
pub(super) fn carrier_is_abstract_spec(kb: &KnowledgeBase, carrier_sym: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(carrier_sym);
    !kb.sort_has_constructors(canon) && spec_has_any_providers(kb, canon)
}

/// WI-1109 — a kb-free comparable key for ONE provision/requires binding, so the sites
/// that must ask "the same bindings?" cannot drift into asking it three ways. The key is
/// the parameter's LOCAL name (spec parameters are named per spec, and the identity
/// forwarding relates them by name) paired with the value's canonical sort symbol when
/// the value heads a sort, else its identity (a term's hash-consed id). Deliberately not
/// the identity alone: two structurally-equal bindings written in two places need not share
/// one id, and a hand-written row must be recognised as covering a derived one.
pub(super) fn binding_key<V: TermView>(
    kb: &KnowledgeBase,
    name: Symbol,
    value: &V,
) -> (String, String) {
    binding_key_named(kb, kb.local_name_of(name), value)
}

/// [`binding_key`] for a binding already held by its parameter's LOCAL NAME — the shape
/// WI-1111's translated derivation rows carry, since a mapped target parameter has no
/// symbol on the source row to borrow.
fn binding_key_named<V: TermView>(kb: &KnowledgeBase, name: &str, value: &V) -> (String, String) {
    (name.to_string(), binding_value_key(kb, value))
}

/// The VALUE half of [`binding_key_named`], and it must descend (WI-1111 review).
///
/// A first form matched `Term::Fn { functor, .. }` and kept only the base, so
/// `Box[E = Int64]` and `Box[E = Bool]` keyed ALIKE. [`bindings_cover_named`] then read a
/// hand-written row at one argument as COVERING the derived row needed at another,
/// [`forwarded_rows_to_derive`] skipped it, and — because
/// [`collect_provides_candidates`] has already excluded the conversion — the answer was
/// DELETED rather than relocated. That is the one invariant this whole exclusion rests
/// on. MEASURED: with a written `C provides Low[T = Box[E = Bool]]` beside
/// `C provides Top[T = Box[E = Int64]]`, the load FAILED with "'C' provides 'Top', which
/// requires 'Low', but 'C' does not provide 'Low'". Driven by
/// `a_sibling_row_at_other_arguments_does_not_suppress_the_derived_one`.
///
/// A NULLARY `Fn` KEYS AS ITS `Ref` DOES, deliberately: the loader writes a bare name
/// both ways (WI-224/WI-359's `substitute_impl_params_alloc` note), so collapsing them is
/// what keeps the two encodings of one sort comparing equal. Read through the view, where
/// the two are one head on any carrier.
///
/// A LEAF THAT HEADS NO SORT keys by what it is, the same on every carrier: a variable by
/// the variable, a literal by its value. A functor-less aggregate keys by its children. Only
/// a value the view has no structure for keys by its identity, which two reads of one value
/// share and two builds of one type need not.
fn binding_value_key<V: TermView>(kb: &KnowledgeBase, value: &V) -> String {
    let sort_name =
        |functor: Symbol| kb.qualified_name_of(kb.canonical_sort_sym(functor)).to_string();
    let (base, pos_arity) = match value.head(kb) {
        ViewHead::Ident(functor) => (sort_name(functor), 0),
        ViewHead::Functor {
            functor, pos_arity, ..
        } => (sort_name(functor), pos_arity),
        ViewHead::Var(var) => return format!("?{var:?}"),
        ViewHead::Const(literal) => return format!("={literal:?}"),
        ViewHead::Bottom => return "⊥".to_string(),
        ViewHead::Opaque => {
            return match value.as_bind_value() {
                BindValue::Term(t) => format!("#{t:?}"),
                BindValue::Value(v) => format!("#{:?}", value_identity_key(&v)),
                BindValue::Path(path) => format!("#{path:?}"),
            }
        }
    };
    let named = value.named_keys(kb);
    if pos_arity == 0 && named.is_empty() {
        return base;
    }
    let mut out = base;
    out.push('[');
    for i in 0..pos_arity {
        if i > 0 {
            out.push(',');
        }
        let arg = value.pos_arg(kb, i).expect("pos_arg within arity");
        out.push_str(&binding_value_key(kb, &arg));
    }
    for n in named {
        if !out.ends_with('[') {
            out.push(',');
        }
        out.push_str(kb.local_name_of(n));
        out.push('=');
        let v = value.named_arg(kb, n).expect("named key present");
        out.push_str(&binding_value_key(kb, &v));
    }
    out.push(']');
    out
}

/// True iff `covering` binds everything `asked` binds, to the same values.
///
/// COVERAGE AND NOT EQUALITY, which a first draft got wrong and the suite caught: a
/// `requires` entry's spec view carries the spec's OPERATION bindings beside its type
/// parameters — MEASURED, `Ord requires PartialOrd[T]` decodes as
/// `[T, gt, gte, lt, lte]` — while a goal carries only what it asks about (`[T]`). An
/// equal-length test therefore refused every real entry while claiming to be precise.
/// Coverage keeps the property that matters: a binding the asker names must be present
/// AND agree, so an entry bound to a DIFFERENT parameter cannot answer.
/// The ASKED side is keyed by LOCAL NAME because a derived row's bindings are
/// TRANSLATED through the forwarding's parameter map (WI-1111) and a mapped target
/// parameter has no symbol on the source row to borrow; the COVERING side is a decoded
/// row and keys by `Symbol`. Both go through [`binding_key_named`], so the comparison is
/// the one it always was.
fn bindings_cover_named(
    kb: &KnowledgeBase,
    covering: &[(Symbol, Value)],
    asked: &[(String, Value)],
) -> bool {
    bindings_cover(covering, asked, kb, |(n, v)| binding_key(kb, *n, v))
}

/// [`bindings_cover_named`] with BOTH sides keyed by local name — comparing two pending
/// derivation rows.
fn bindings_cover_named_pairs(
    kb: &KnowledgeBase,
    covering: &[(String, Value)],
    asked: &[(String, Value)],
) -> bool {
    bindings_cover(covering, asked, kb, |(n, v)| binding_key_named(kb, n, v))
}

/// The coverage test both of those ask — every `asked` binding's key is among the
/// `covering` side's — with the covering side's key read by `key`, the only thing the
/// two differed in.
fn bindings_cover<C>(
    covering: &[C],
    asked: &[(String, Value)],
    kb: &KnowledgeBase,
    key: impl Fn(&C) -> (String, String),
) -> bool {
    asked.iter().all(|(an, av)| {
        let ak = binding_key_named(kb, an.as_str(), av);
        covering.iter().any(|c| key(c) == ak)
    })
}

/// WI-1109 — the local name of a value that IS an abstract type parameter, or `None`
/// when it is anything else. The name half of [`is_type_param_value`], which answers
/// only the shape; both forms this reads (`Ref`/`Ident`, and the WI-359 nullary `Fn`)
/// are the ones that predicate accepts.
pub(super) fn type_param_local_name<'k, V: TermView>(
    kb: &'k KnowledgeBase,
    value: &V,
) -> Option<&'k str> {
    // The `is_sort_param_symbol` guard is NOT optional and its omission was a real hole
    // (review of WI-1109): reading the local name alone accepts a binding to a CONCRETE
    // sort whenever that sort's name happens to equal the spec parameter's, so
    // `provides Sp[T = T]` with a real nullary sort `T` in scope would read as an
    // identity forwarding and derive rows at the wrong bindings. Same arms, same
    // predicate as [`is_type_param_value`] — this only adds the NAME to the answer.
    let sym = view_ref_symbol(kb, value)?;
    is_sort_param_symbol(kb, sym).then(|| kb.local_name_of(sym))
}

/// WI-1109/WI-1111 — is this provision a PARAMETER FORWARDING, and if so WHICH of the
/// subject's type parameters does each of the target's stand for? A row
/// `F provides S[p = q, …]` whose every binding sends one of `S`'s parameters to an
/// abstract type parameter of `F`. `Ord provides WeakOrd[T = T]` is the shipped one;
/// `F provides Sp[X = A]` (a renaming) and `F provides Sp[X = B, Y = A]` (a permutation)
/// are the same relation written with different letters.
///
/// THE MAP IS THE SOUNDNESS ARGUMENT, not a convenience. Because every target parameter
/// stands for exactly one subject parameter, a goal at `S` holds at the bindings the same
/// goal at `F` does READ THROUGH THE MAP, so [`derive_forwarded_provisions`] may translate
/// a carrier's bindings. A row binding a target parameter to a CONCRETE sort is
/// deliberately not a forwarding: `Int64 provides Ord[T = Int64]` is a claim about the
/// world, and translating nothing is exactly what makes it one.
///
/// WI-1109 SHIPPED THIS AS AN IDENTITY TEST — name-for-name — because copying bindings
/// needs no map. WI-1111 measured what the identity cost: with `F provides Sp[X = A]`
/// nothing was derived for a carrier of `F`, nothing classified the row a conversion, so
/// `F` itself was offered as the impl sort for EVERY `Sp` goal (its own parameters being
/// wildcards, the permuting form answered the mirrored goal too), the program loaded
/// clean and died at eval with `OperationBodyMissing`. Translating is the whole
/// difference, and it is the same three lines the identity form used to skip.
///
/// The keys are LOCAL NAMES on both sides for the reason `direct_requires`' dedup gives:
/// the same parameter reaches this function under different symbols depending on which
/// loader path wrote the row.
pub(super) fn forwarding_param_map<V: TermView>(
    kb: &KnowledgeBase,
    carrier: Symbol,
    base: Symbol,
    bindings: &[(Symbol, V)],
) -> Option<Vec<(String, String)>> {
    if !is_param_forwarding(kb, carrier, base, bindings) {
        return None;
    }
    Some(
        bindings
            .iter()
            .map(|(name, value)| {
                (
                    kb.local_name_of(*name).to_string(),
                    type_param_local_name(kb, value)
                        .expect("is_param_forwarding checked every binding")
                        .to_string(),
                )
            })
            .collect(),
    )
}

/// [`forwarding_param_map`] asked as a yes/no — the shape half, for readers that need
/// only to know the row forwards rather than where each parameter goes.
///
/// SEPARATE FROM THE MAP RATHER THAN `map(..).is_some()`, and deliberately: this is the
/// first conjunct of [`provision_is_conversion`], which runs for every provision row of
/// every sort whose chain is built, and building the map allocates a `String` pair per
/// binding. The measurements already recorded in this pass — a scanning
/// `self_supplied_entries` costing 80 % of a stdlib load, an un-hoisted decode costing 61×
/// — are what makes an allocation on that path worth avoiding.
pub(super) fn is_param_forwarding<V: TermView>(
    kb: &KnowledgeBase,
    carrier: Symbol,
    base: Symbol,
    bindings: &[(Symbol, V)],
) -> bool {
    !bindings.is_empty()
        && !same_sort_canonical(kb, carrier, base)
        && bindings
            .iter()
            .all(|(_, value)| type_param_local_name(kb, value).is_some())
}

/// Kernel-language §8.7 — is a written provision of `spec` by `provider`, whose spec view is
/// `spec_view`, a FORWARDING of the provider's own type parameters (`Mid provides Pick[T = T]`):
/// a sub-interface whose values are its providers', which leaves the spec's members to them? Read
/// by `load::file_line_members`, which holds every other provision to the rule members of its
/// spec.
pub(crate) fn written_provision_forwards(
    kb: &KnowledgeBase,
    provider: Symbol,
    spec: Symbol,
    spec_view: &Value,
) -> bool {
    is_param_forwarding(kb, provider, spec, &spec_view_bindings_value(kb, spec_view))
}

/// One decoded `SortProvidesInfo` row, for WI-1109's derivation pass. Apart from
/// [`ProvidesRow`] (which carries the provider and the spec VIEW) — this one is the raw
/// (carrier, spec base, bindings) triple the pass indexes on, its bindings decoded once.
struct DecodedProvision {
    pub(super) rid: crate::kb::RuleId,
    pub(super) carrier: Symbol,
    pub(super) base: Symbol,
    pub(super) bindings: SmallVec<[(Symbol, Value); 2]>,
    /// The row's spec view, which its `ProvidesConditionInfo` facts are joined to.
    pub(super) spec_view: Value,
}

/// WI-1109 — every provision row, decoded ONCE.
///
/// The pass ran with `kb.provides_index` dropped (it asserts into the relation it
/// reads, and the index took no row until WI-20261010-ANK4X), so each per-row helper it
/// used to call degraded to a full scan of every provision fact — and it called three of
/// them per row per round: O(rounds × rows × relation). Decoding once and indexing makes
/// it O(rounds × relation), and a round reads the WHOLE relation, which no bucket is.
///
/// MEASURED, not reasoned (`ANTHILL_LOAD_TIMING=1` over the stdlib): the per-row shape
/// cost **266.8 ms** and this one costs **4.4 ms** — 61×, against a whole-load budget of
/// roughly 135 ms, so the un-hoisted pass very nearly tripled the time to load the
/// standard library. The control was the same loop with the indexes rebuilt inside it;
/// if anything it UNDERSTATES the original, which also re-scanned for the
/// already-provided check.
fn decoded_provision_rows(kb: &KnowledgeBase) -> Vec<DecodedProvision> {
    provides_rows(kb)
        .map(|row| DecodedProvision {
            rid: row.rid,
            carrier: kb.canonical_sort_sym(row.provider),
            base: kb.canonical_sort_sym(row.spec_base),
            bindings: row.bindings(kb),
            spec_view: row.spec_view,
        })
        .collect()
}

/// WI-20261121-TV0PA — the clauses of ONE provision row: the conditions of each
/// `provides` clause written (or derived) at the row's own view, by clause index and in
/// fact order. Empty for a row with no conditioned clause at its view, which holds
/// outright. Read off the row's view and not off its (provider, spec) pair, so a provider
/// that writes one spec at two applications, one of them conditioned, gives each its own.
fn clauses_at_row(kb: &KnowledgeBase, row: &DecodedProvision) -> Vec<Vec<ProvisionCondition>> {
    clause_groups_at_row(kb, row)
        .into_iter()
        .map(|(_, conditions)| conditions)
        .collect()
}

/// A view `carrier`'s conditions of `spec` are filed at that none of `rows`' rows of the pair
/// carries — the broken invariant [`forwarded_rows_to_derive`] refuses — or `None`.
fn condition_at_no_row(
    kb: &KnowledgeBase,
    rows: &[DecodedProvision],
    carrier: Symbol,
    spec: Symbol,
) -> Option<Value> {
    condition_rids_by_carrier(kb, carrier)
        .into_iter()
        .find_map(|rid| {
            let (owner, base, _) = decoded_condition_row(kb, rid)?;
            if kb.canonical_sort_sym(owner) != carrier || kb.canonical_sort_sym(base) != spec {
                return None;
            }
            let provided =
                crate::kb::op_info::head_field_value(kb, kb.rule_head_value(rid), "provided")?;
            let at_a_row = rows.iter().any(|r| {
                r.carrier == carrier
                    && r.base == spec
                    && crate::kb::term_view::views_structurally_equal(kb, &provided, &r.spec_view)
            });
            (!at_a_row).then_some(provided)
        })
}

/// The (carrier, provided-spec) pairs whose provision carries a `:- goals` tail, from ONE
/// sweep of the condition facts. A conditional forwarder forwards nothing, and a conditional
/// carrier row forwards under its own clauses — see [`derive_forwarded_provisions`].
///
/// ONE SWEEP IS WHAT THIS SAYS AND, SINCE WI-20260920-E3DC5, WHAT IT DOES. The body used
/// to call [`provision_conditions`] once PER CARRIER, and that predicate walks the WHOLE
/// `ProvidesConditionInfo` relation to answer about one sort — so the "one sweep" the
/// comment promised was in fact `carriers × conditions`, a product of two quantities that
/// BOTH grow with the program.
///
/// MEASURED AT FOUR SIZES, not inferred from the shape. A generated fixture of `n` carriers,
/// each writing one unconditional provision of a forwarder and one conditional provision
/// (so carriers AND conditions grow together, as they do when a derivation pass adds rows),
/// timed at the `derive_forwarded_provisions` mark. Two release binaries — this commit's
/// parent and this commit — run interleaved, medians of 5:
///
/// ```text
///   n       50     100     200     400       ×8 input   last doubling   exponent
///   before  3.26    7.83   23.96   82.06 ms    ×25.2        ×3.43          1.78
///   after   0.59    0.80    1.42    2.77 ms     ×4.7        ×1.95          0.96
/// ```
///
/// Before, each doubling multiplies the time by 2.41 → 3.06 → 3.43, climbing toward the ×4
/// of a pure quadratic as the fixed stdlib base cost washes out. After: 1.35 → 1.78 → 1.95,
/// climbing toward the ×2 of a linear pass. At `n = 400` this pass is 30× faster.
///
/// ON THE REAL STDLIB (release, + an empty namespace, medians of 15 interleaved runs):
/// forcing WI-20260919-HXGXF's `TypeValue` gate open takes the relation 219 → 387 rows and
/// the carrier list 101 → 180 (1.78×) while ALSO asserting a condition row per parametric
/// sort — and the pass went 0.51 → 2.04 ms, i.e. it grew by **4×** for a 1.78× input,
/// because the cost is the PRODUCT and not either factor. With this rewrite the same
/// comparison is 0.25 → 0.36 ms: the growth is 93 % gone, and per-step marks put the step
/// this function owns at 51 % of the pass before and under 10 % after.
///
/// THE CARRIER FILTER IS GONE WITH THE LOOP, and dropping it changes no answer: the only
/// reader asks `contains((r.carrier, r.base))` for rows `r` of the very relation the
/// carrier list was distilled from, so every pair it can ask about is one this collects.
/// Collecting the rest costs a `HashSet` entry per conditioned provision and saves
/// building the carrier list at all.
///
/// The emptiness test the per-carrier form applied (`!pc.conditions.is_empty()`) is not
/// lost either — it was already vacuous. [`provision_conditions`] creates a group only
/// when it has decoded a `condition` field to seed it with, so every group it returns has
/// at least one. Here the fact IS the condition, which is why the decode below reads the
/// field and then only checks that it is present.
pub(super) fn conditioned_provision_pairs(
    kb: &KnowledgeBase,
) -> std::collections::HashSet<(Symbol, Symbol)> {
    let mut out = std::collections::HashSet::new();
    let Some(cond_sym) = kb.try_resolve_symbol("anthill.reflect.ProvidesConditionInfo") else {
        return out;
    };
    for rid in kb.rules_by_functor(cond_sym) {
        // [`decoded_condition_row`] and not a second spelling of it: this set is consulted
        // INSTEAD of asking [`provision_conditions`], so a row that predicate would have
        // decoded and this one skipped is a conditional provision read as unconditional.
        let Some((owner, provided_base, _)) = decoded_condition_row(kb, rid) else {
            continue;
        };
        // Both endpoints canonical, because the asker's are: `decoded_provision_rows`
        // canonicalizes carrier and base, and the per-carrier form this replaces compared
        // owners with `same_sort_canonical`. Two symbols agree under that predicate
        // exactly when `canonical_sort_sym` sends them to one symbol, so a set keyed on
        // the canonical pair answers the same question with one lookup.
        out.insert((
            kb.canonical_sort_sym(owner),
            kb.canonical_sort_sym(provided_base),
        ));
    }
    out
}

/// WI-1109 (058 §3.8) — MATERIALIZE THE FORWARDED PROVISION ROWS.
///
/// A spec may forward to a lower floor of its own tower (`Ord provides WeakOrd[T = T]`).
/// 058 §3.8 states the consequence as one clause over the relation —
/// `provides(?W, PartialOrd[T = ?X]) :- provides(?W, Ord[T = ?X])` — and names "the
/// provision ROW a `requires PartialOrd[X]` goal finds" as the only missing piece. This
/// pass supplies exactly that row: for every carrier providing a forwarder, the
/// forwarded floor is asserted at the SAME bindings.
///
/// DERIVING THE ROW RATHER THAN TEACHING EACH READER IS THE POINT, and it was learned
/// the expensive way. The provides relation has many readers — the provider-requirements
/// load check, witness selection, the resolver's pin filter, dispatch, codegen — and a
/// forwarding invisible to any ONE of them is a silent wrong answer there. Measured
/// while building this: patching two readers surfaced a third. A materialized row is
/// read by all of them unchanged, which is why `eq_derive` asserts rows for composite
/// `Eq`/`NonEq` instead of teaching `sort_provides` about composites.
///
/// FILL SILENCE, NEVER OVERWRITE SPEECH ([`provides_spec_directly`]): a carrier already
/// providing the lower floor keeps its own row and gets no derived twin. That is what
/// keeps `Float` — which writes `provides PartialOrd` and no `compare` — untouched, and
/// what stops a derived row becoming a rival at a coherent spec.
///
/// A CONDITIONAL PROVISION FORWARDS UNDER ITS OWN CONDITIONS (WI-20261121-TV0PA):
/// `Box provides Eq[Self] :- Eq[T]` gives `Box provides PartialEq[Self] :- Eq[T]`, one
/// derived clause per clause of the source, each with the source's goals. That is sound
/// for the reason the forwarding is: where the conditions hold the source does, and the
/// source converts to the floor. Copying the head alone would claim the floor
/// UNCONDITIONALLY, at bindings where the source does not hold — the over-claim WI-1033's
/// `ProvisionConditionsTooWeak` refuses — and deriving nothing left the carrier with no
/// floor at all: `eq(box(v: 1), box(v: 2))` over that `Box`, with its own `eq`, was
/// refused "`Box` provides `Eq`, which requires `PartialEq`" (MEASURED, c3371cd0). A
/// carrier that writes the floor with a tail of its own keeps it (fill silence): `Pair`
/// writes both floors, weak iff both components weak and strong iff both strong, which one
/// copied tail could not say. A CONDITIONAL FORWARDER still forwards nothing
/// ([`forwarded_rows_to_derive`]): a conversion holding only under goals is not one this
/// pass can relocate a carrier's bindings through.
pub(crate) fn derive_forwarded_provisions(
    kb: &mut KnowledgeBase,
) -> Result<(), crate::kb::load::LoadError> {
    // TO THE FIXPOINT, its rounds bounded by the input and not by eight (WI-20261221-0H36M,
    // below). It ends because the
    // rows it can derive are finite: a derived row binds only values some row already
    // binds — `forwarded_rows_to_derive` translates a source row's bindings to the target's
    // parameter names and copies its operation bindings, and builds no value — at a
    // carrier and a spec the relation already names; and a round derives only rows the
    // relation does not cover yet, each asked for once (below). Derived rows compose within
    // a round (a spec-to-spec forwarding is itself a row the next carrier reads), so a
    // chain's reach about doubles each round — MEASURED 2026-12-21, chains of 3, 9, 12 and 20 specs settle and run
    // (`C provides S1`, `S_i provides S_{i+1}[T = T]`, `S_n.op(c())`). A long chain is slow
    // to LOAD — its derived rows grow as the square of its length, 15 s at 10 specs and 71 s
    // at 20 in an unoptimized build — but not here: MEASURED with `ANTHILL_LOAD_TIMING=1` at
    // 20 specs, this pass 0.1 s, `type_check_sorts` 19 s, `check_provider_requires` 11 s,
    // over those rows. The eight rounds this was bounded by were reached at about
    // 256 specs, and a debug assertion then panicked where a release build went on with
    // the rows a further round would derive missing — every reader answering as though
    // those provisions did not exist.
    //
    // A row is asked for ONCE: each round's are keyed by their content, the carrier, the
    // floor and the binding keys `forwarded_rows_to_derive`'s own coverage test compares,
    // and a key asked for again means that test did not see the row derived for it — the
    // derivation would never end, so it is a load error. Keyed by content, not by
    // the `RuleId` the row was stored as: a head with no dedup key is stored as a new rule
    // each time it is asserted (review). MEASURED 2026-12-22: the forwarding suites
    // (`wi1109`, `wi1111`, `wi_tv0pa`, `wi_dhb0c`'s operation bindings, …) pass under
    // `ANTHILL_TEST_NODE_CARRIER=1`, where every sort a binding names rides an occurrence,
    // so the writer and this reader agree on both carriers. And the check asks nothing the
    // eight-round bound's assertion did not: a row asked for again is pending in every
    // round after, so it filled all eight and tripped that debug assertion, which no test
    // of the suite — run with debug assertions on — ever did, a binding keyed by a variable
    // (`binding_value_key`'s `?{var}`) included (review).
    let mut asked: std::collections::HashSet<(Symbol, Symbol, Vec<(String, String)>)> =
        std::collections::HashSet::new();
    // And a bound, so keys that never repeat cannot run it for ever: one round more than the
    // provision rows it starts from. A chain needs no more rounds than the longest path its
    // written rows make (the derived rows only shorten it), so a derivation that settles
    // never meets the bound. Either failure is the loader's, reported as such and not a
    // panic (review): the pass stops and the load is refused.
    let relation = kb.try_resolve_symbol("anthill.reflect.SortProvidesInfo");
    let bound = relation.map_or(0, |f| kb.rules_by_functor(f).len()) + 1;
    let invariant = |what: String| crate::kb::load::LoadError::Other {
        message: format!(
            "{what}. This is a loader invariant failing (WI-1109, the forwarded-provision \
             derivation) rather than a fault in the program; please report it."
        ),
    };
    for _round in 0..=bound {
        let ForwardedRows { pending, routes } = forwarded_rows_to_derive(kb);
        // A row derived in an earlier round, reached through another spec now.
        for (rid, origin) in routes {
            kb.add_derived_provision_route(rid, origin);
        }
        if pending.is_empty() {
            return Ok(());
        }
        FORWARDING_ROUNDS.with(|n| n.set(n.get() + 1));
        for row in pending {
            let mut key: Vec<(String, String)> = row
                .bindings
                .iter()
                .chain(&row.operations)
                .map(|(name, value)| binding_key_named(kb, name, value))
                .collect();
            key.sort();
            if !asked.insert((row.carrier, row.target, key.clone())) {
                return Err(invariant(format!(
                    "the provision `{}` provides `{}` at {key:?} was asked for again after a row \
                     was derived for it, which the coverage test does not see",
                    kb.qualified_name_of(row.carrier),
                    kb.qualified_name_of(row.target),
                )));
            }
            let (rid, view) =
                assert_forwarded_provides(kb, row.carrier, row.target, &row.bindings, &row.operations);
            // Provenance, so a later refusal against this row can say where it came
            // from instead of naming a `provides` clause the author never wrote.
            kb.mark_derived_provision(rid, row.source_spec);
            for &origin in &row.also_through {
                kb.add_derived_provision_route(rid, origin);
            }
            if !row.clauses.is_empty() {
                assert_forwarded_conditions(kb, &row, view);
            }
        }
    }
    Err(invariant(format!(
        "the derivation did not settle in {bound} rounds, one more than the provision rows it \
         started from"
    )))
}

thread_local! {
    /// Rounds of [`derive_forwarded_provisions`] that derived a row, on this thread.
    static FORWARDING_ROUNDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many rounds of the forwarded-provision derivation have derived a row ON THIS
/// THREAD, ever. With the rounds bounded by the input, how many a load took is no longer a
/// verdict, so
/// a test of a derivation that should take one round reads this before and after its load
/// (`nine_bindings_of_one_forwarder_all_derive`). A libtest thread runs one test.
pub fn forwarding_rounds_by_this_thread() -> usize {
    FORWARDING_ROUNDS.with(|n| n.get())
}

/// WI-20261217-R4G9V — `S provides X` gives `X` at the types where `S` holds, and only there
/// (kernel-language.md §5.1, decided with the user 2026-12-17). For a carrier, and for a sort
/// whose every operation has a body, that is every type the provision names, and nothing is
/// added here. For a spec with an operation that has no body — one a carrier writes — it is
/// where a carrier provides the spec: `Cmp provides Rel[T = T, rel = Cmp.above]`, with
/// `Cmp.cmp` body-less and `Cmp.above` calling it, holds at `Pt` because `Pt` provides `Cmp`,
/// and not at `Float`.
///
/// A provision that sends the target's parameters to its own and binds nothing else
/// (`Ord provides WeakOrd[T = T]`, `Mid provides Base[T = T]`) already holds so: each carrier
/// of the spec gets a derived row ([`derive_forwarded_provisions`]). One that also BINDS an
/// operation is no such forwarding, gets no derived rows, and answers goals itself, as a
/// dictionary of the target; this pass writes the condition that keeps it to where it holds:
/// every clause of it gains `:- Cmp[T]`, the spec at its own parameters, as if it were
/// written — a condition fact and the clause record, as the loader files a written one. Its
/// dictionary at `Pt` then carries `Pt`'s own `Cmp` dictionary, and the spec's operations it
/// binds run with that one (`DictLayout::provider_instance_slot`). MEASURED: conditioning a
/// forwarding as well stopped its derivation (a conditioned forwarder forwards nothing), and
/// `Top.far` on a `Cell` providing `Top provides Mid provides Base` lost `Base`
/// (`wi_x9rrn_…::the_provision_chain_is_transitive_and_the_nearest_level_wins`).
///
/// A provision that supplies an operation by a member of the same name, with a body, is no
/// forwarding either, and is conditioned too ([`writes_a_target_operation`]).
///
/// ONLY WHERE THE TARGET'S CARRIER PARAMETER IS ONE OF THE PROVIDER'S OWN TYPE PARAMETERS.
/// `Set provides PartialEq[T = Self, eq = sameElements]` is about `Set`'s values, a carrier
/// of its own, and is left as it is written.
///
/// Before, such a spec was read as a dictionary of the target at every type (the "parametric
/// witness" reading, which fits `AnyM`, whose every operation has a body): `Rel.rel(2.5, 1.5)`
/// loaded and died when it ran, and `Rel.rel(pt(2), pt(1))` ran `Cmp.above` with `Rel`'s
/// dictionary in place of `Pt`'s `Cmp` — a frame-push arity error where the two chains differ
/// in length, a right answer by accident where they do not.
pub(crate) fn condition_spec_provisions_on_their_provider(kb: &mut KnowledgeBase) {
    let rows: Vec<DecodedProvision> = decoded_provision_rows(kb)
        .into_iter()
        .filter(|row| holds_only_where_its_provider_does(kb, row))
        .collect();
    if rows.is_empty() {
        return;
    }
    // The condition facts are per ROW (each is joined to its row's view), the clause record per
    // (provider, spec): two clauses or two rows of one provision share one record entry per
    // conditions, so the record is widened once for the pair, after its rows.
    let mut pairs: Vec<(Symbol, Symbol, ProvisionCondition)> = Vec::new();
    for row in rows {
        let condition = ProvisionCondition::Spec(provider_at_own_params(kb, &row));
        let groups = clause_groups_at_row(kb, &row);
        for (clause, conditions) in &groups {
            if !conditions.iter().any(|c| is_condition_on(kb, c, row.carrier)) {
                assert_provision_condition(kb, &row, *clause, &condition);
            }
        }
        // The clause that holds outright, where there is one: the one an unconditioned search
        // reads the provision through. Its condition is filed under a clause of its own.
        if groups.is_empty() || kb.provides_unconditioned_clause(row.carrier, row.base) {
            let clause = kb.next_provides_clause_index(kb.symbols.scope_id(row.carrier)) as i64;
            assert_provision_condition(kb, &row, clause, &condition);
        }
        if !pairs.iter().any(|(c, b, _)| *c == row.carrier && *b == row.base) {
            pairs.push((row.carrier, row.base, condition));
        }
    }
    for (carrier, base, condition) in pairs {
        kb.condition_provides_clauses(carrier, base, condition);
    }
    kb.invalidate_requires_chain_cache();
}

/// Kernel-language §8.7, "A sort-level `requires SortDomain[T = T]` serves as that condition" —
/// THE SORT'S OWN `SortDomain` PROVISION IS CONDITIONED ON IT. Where a sort writes `requires
/// SortDomain[T = P]`, `P` a type parameter of its own, and a `SortDomain` provision with no
/// condition at `P`, the condition is filed on the provision — a condition fact and the clause
/// record, as the loader files a written one, and as [`condition_spec_provisions_on_their_provider`]
/// files its own. The provision is then the one that writes `:- SortDomain[T = P]`: its provider
/// holds `P`'s `SortDomain` in a condition's slot, where every builder of a provider and every
/// reader of one has it.
///
/// MEASURED before (2026-12-26): `sort LBox[E] requires SortDomain[E] … provides
/// SortDomain[LBox[E]] where rule fill(lbox(?v)) :- anyE(?v) end` loaded, a typed column at
/// `LBox[Colour]` gave one answer with no value, and a bound value was refused there. A provider
/// built from a type holds PADDING in the sort-level slots (`sort_domain_route`,
/// `domain_dictionary_over`, `KnowledgeBase::domain_evidence_of_type`), and the block's read of
/// `E`'s `SortDomain` was handed that slot (`block_members`'s `sort_domain_conditions`, which
/// lists it no more).
///
/// A requirement with a binder is left: its slot holds the provider that the binder names
/// ([`sort_domain_binder_slots`]). So is one at any other type (`requires SortDomain[T =
/// Option[T = P]]`): a `SortDomain` provision's condition is at a parameter
/// (`load::sort_domain_block_conditions`). A provision the load makes stands on no row, and is
/// conditioned on every parameter by itself ([`made_domain_conditions`]).
///
/// Proposal 077.1 — OF EITHER SPEC OF A DOMAIN, ON EACH OF THE SORT'S TWO PROVISIONS: a
/// sort-level `requires SortDomainFill[T = P]` or `requires SortDomain[T = P]` is a condition of
/// the `SortDomainFill` provision the sort writes and of the `SortDomain` one, at the spec the
/// requirement names. A `SortDomain` provision that the load makes from the sort's `fill` rules
/// takes its conditions from the `SortDomainFill` clause (`load::written_domain_conditions`).
///
/// AND A `SortDomainFill` PROVISION IS CONDITIONED ON EACH OF ITS SORT'S TYPE PARAMETERS
/// (proposal 077.1 §4, §7): a rule of a block is a rule, and for each type parameter of a rule
/// the requirement `SortDomainFill` is added and not written. So `provides
/// SortDomainFill[Two[E]] where …` is the provision that writes `:- SortDomainFill[E]`. The
/// provision a sort's constructors give is conditioned so by itself. Not a parameter that the
/// provision's type leaves out (`provides SortDomainFill[Two]`: the bare name does not name `E`,
/// kernel-language §5.3), nor one the sort requires a provider under a name at. A block of
/// `SortDomain` writes its conditions: it tests a value, which not every type can.
pub(crate) fn condition_domain_provisions_on_sort_level_requirements(kb: &mut KnowledgeBase) {
    for member in crate::kb::fill_derive::DomainMember::BOTH {
        if let Some(spec) = member.spec(kb).map(|s| kb.canonical_sort_sym(s)) {
            condition_provisions_of_a_domain_spec(kb, spec);
        }
    }
}

/// The parameters of `sort`, as indices into `params`, at which it writes a sort-level `requires`
/// of a spec of a domain, each with which spec: `requires SortDomain[E]`. Not one with a binder.
pub(crate) fn domain_requirements_at_params(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    params: &[crate::kb::fill_derive::DomainParam],
) -> Vec<(usize, crate::kb::fill_derive::DomainMember)> {
    let entries: Vec<RequiresEntry> = provider_dict_entries(kb, sort, None).entries().to_vec();
    entries
        .into_iter()
        .filter(|entry| entry.binder.is_none())
        .filter_map(|entry| {
            crate::kb::load::sort_domain_condition_param(kb, &ProvisionCondition::Spec(entry.spec), params)
        })
        .collect()
}

/// [`condition_domain_provisions_on_sort_level_requirements`] for the written provisions of the
/// one spec `sort_domain`, `SortDomainFill` or `SortDomain`, canonical.
fn condition_provisions_of_a_domain_spec(kb: &mut KnowledgeBase, sort_domain: Symbol) {
    // The rows of `SortDomain` alone, by the spec's bucket: a walk of the relation at every load
    // is what the keyed readers are for.
    let rows: Vec<DecodedProvision> = provides_rows_of_spec(kb, sort_domain)
        .map(|row| DecodedProvision {
            rid: row.rid,
            carrier: kb.canonical_sort_sym(row.provider),
            base: sort_domain,
            bindings: row.bindings(kb),
            spec_view: row.spec_view,
        })
        .collect();
    let mut filed = false;
    for row in rows {
        let params = crate::kb::fill_derive::declared_params(kb, row.carrier);
        // A sort with no type parameter writes no requirement at one.
        if params.is_empty() {
            continue;
        }
        let at_param = |kb: &KnowledgeBase, condition: &ProvisionCondition| {
            crate::kb::load::sort_domain_condition_param(kb, condition, &params)
        };
        // Each sort-level requirement of a spec of a domain at a parameter, with which spec.
        let mut required = domain_requirements_at_params(kb, row.carrier, &params);
        // And each parameter of a `SortDomainFill` provision, after them: one at which either spec
        // is asked already holds the `SortDomainFill`.
        let of_fill = crate::kb::fill_derive::DomainMember::of_spec(kb, sort_domain)
            == Some(crate::kb::fill_derive::DomainMember::Fill);
        let implied_from = required.len();
        if of_fill {
            let named = super::sort_carrier::parameters_named_by_domain(kb, row.carrier, &row.spec_view);
            let binders: Vec<Symbol> = sort_domain_binder_slots(kb, row.carrier, crate::kb::fill_derive::DomainMember::Fill)
                .into_iter()
                .map(|(key, _, _)| key)
                .collect();
            required.extend(
                (0..params.len())
                    .filter(|&j| named.contains(&kb.canonical_sym(params[j].decl)) && !binders.contains(&params[j].key))
                    .map(|j| (j, crate::kb::fill_derive::DomainMember::Fill)),
            );
        }
        for (i, (j, asked)) in required.into_iter().enumerate() {
            let implied = i >= implied_from;
            let asked_spec = asked.spec(kb).expect("read off a requirement of it");
            // Read again for each parameter: the one before may have filed the clause.
            let groups = clause_groups_at_row(kb, &row);
            let outright = groups.is_empty() || kb.provides_unconditioned_clause(row.carrier, row.base);
            let lacking: Vec<i64> = groups
                .iter()
                .filter(|(_, conditions)| {
                    !conditions
                        .iter()
                        .any(|c| at_param(kb, c).is_some_and(|(k, of)| k == j && (implied || of == asked)))
                })
                .map(|(clause, _)| *clause)
                .collect();
            if lacking.is_empty() && !outright {
                continue;
            }
            // As a provision's row spells it ([`made_domain_conditions`]).
            let param = kb.make_sort_ref(params[j].decl);
            let condition = ProvisionCondition::Spec(Value::term(crate::kb::eq_derive::spec_view(kb, asked_spec, param)));
            for clause in lacking {
                assert_provision_condition(kb, &row, clause, &condition);
            }
            // The clause that holds outright: its condition is filed under a clause of its own.
            if outright {
                let clause = kb.next_provides_clause_index(kb.symbols.scope_id(row.carrier)) as i64;
                assert_provision_condition(kb, &row, clause, &condition);
            }
            kb.condition_provides_clauses(row.carrier, row.base, condition);
            filed = true;
        }
    }
    if filed {
        kb.invalidate_requires_chain_cache();
    }
}

/// Does `row` hold only where its provider does, by a condition
/// [`condition_spec_provisions_on_their_provider`] writes? See there.
fn holds_only_where_its_provider_does(kb: &KnowledgeBase, row: &DecodedProvision) -> bool {
    let provider = row.carrier;
    if same_sort_canonical(kb, provider, row.base)
        || !kb.has_kind(provider, crate::intern::SymbolKind::Sort)
    {
        return false;
    }
    let ops = crate::kb::op_requirements::operations_of_sort(kb, provider);
    if !ops.iter().any(|&op| !op_has_runnable_body(kb, op)) {
        return false;
    }
    let Some(carrier_param) = spec_carrier_param_or_sole(kb, row.base) else {
        return false;
    };
    let own_params = kb.type_param_syms_of(provider);
    let at_own_param = row.bindings.iter().any(|(key, value)| {
        kb.local_name_of(*key) == kb.local_name_of(carrier_param)
            && view_ref_symbol(kb, value)
                .is_some_and(|p| own_params.iter().any(|q| kb.canonical_sym(*q) == kb.canonical_sym(p)))
    });
    at_own_param
        && (row.bindings.iter().any(|(_, value)| binding_op_symbol(kb, value).is_some())
            || writes_a_target_operation(kb, provider, row.base))
}

/// Does `provider` write one of `target`'s operations under its name, with a body — supply it
/// as a member, where a binding would name it (`sort Cmp { provides Rel[T = T] … operation
/// rel(a: T, b: T) -> Bool = … }`)? A member with NO body is a redeclaration, a shadow of the
/// operation it names (kernel-language §8.7), and supplies nothing: `Mid provides Base[T = T]`
/// beside `operation zug(x: T) -> T` stays a forwarding, its carriers' derived rows answering
/// (`wi_x9rrn_…::the_provision_chain_is_transitive_and_the_nearest_level_wins`).
fn writes_a_target_operation(kb: &KnowledgeBase, provider: Symbol, target: Symbol) -> bool {
    let target_ops: Vec<&str> = crate::kb::op_requirements::operations_of_sort(kb, target)
        .iter()
        .map(|&op| short_op_name(kb, op))
        .collect();
    crate::kb::op_requirements::operations_of_sort(kb, provider)
        .iter()
        .any(|&op| op_has_runnable_body(kb, op) && target_ops.contains(&short_op_name(kb, op)))
}

/// The provider of `row` at its own type parameters, `Cmp[T = T]`, each parameter written as
/// the provision's head writes it where the head does.
fn provider_at_own_params(kb: &mut KnowledgeBase, row: &DecodedProvision) -> Value {
    let params: Vec<Symbol> = kb.type_param_syms_of(row.carrier).to_vec();
    let bindings: Vec<(Symbol, Value)> = params
        .into_iter()
        .map(|p| {
            let written = row.bindings.iter().find_map(|(_, value)| {
                view_ref_symbol(kb, value)
                    .filter(|q| kb.canonical_sym(*q) == kb.canonical_sym(p))
                    .map(|_| value.clone())
            });
            let value = written.unwrap_or_else(|| Value::term(kb.alloc(Term::Ref(p))));
            (p, value)
        })
        .collect();
    sort_view_value(kb, row.carrier, bindings)
        .expect("`anthill.reflect.SortView` resolves wherever a provision was loaded")
}

/// Is `condition` one on `sort` itself?
fn is_condition_on(kb: &KnowledgeBase, condition: &ProvisionCondition, sort: Symbol) -> bool {
    spec_base_functor(kb, condition.spec()).is_some_and(|b| same_sort_canonical(kb, b, sort))
}

/// WI-20261216-P0R3N — the specs `spec` provides where it holds (kernel-language §5.1): by a
/// provision conditioned on `spec` itself, written or by [`condition_spec_provisions_on_their_provider`]
/// (`WeakOrd provides PartialOrd[…]`, `Cmp provides Rel[T = T, rel = Cmp.above]`). A dictionary of
/// `spec` at a type is the instance a dictionary of each of them carries there, in its provider's
/// instance slot (`DictLayout::provider_instance_slot`), so it holds their operations too
/// ([`instance_specs`]).
pub(crate) fn specs_provided_where_it_holds(kb: &KnowledgeBase, spec: Symbol) -> Vec<Symbol> {
    let provider = kb.canonical_sort_sym(spec);
    provision_conditions(kb, provider)
        .iter()
        .filter(|g| {
            !same_sort_canonical(kb, g.provided, provider) && g.conditions.iter().any(|c| is_condition_on(kb, c, provider))
        })
        .map(|g| kb.canonical_sort_sym(g.provided))
        .collect()
}

/// The conditioned clauses of `row`, each with its clause index: [`clauses_at_row`], keeping
/// the index a new condition of the clause is filed under.
fn clause_groups_at_row(kb: &KnowledgeBase, row: &DecodedProvision) -> Vec<(i64, Vec<ProvisionCondition>)> {
    let mut out: Vec<(i64, Vec<ProvisionCondition>)> = Vec::new();
    for rid in condition_rids_by_carrier(kb, row.carrier) {
        let Some((owner, base, condition)) = decoded_condition_row(kb, rid) else {
            continue;
        };
        if kb.canonical_sort_sym(owner) != row.carrier || kb.canonical_sort_sym(base) != row.base {
            continue;
        }
        let head = kb.rule_head_value(rid);
        let at_row = crate::kb::op_info::head_field_value(kb, head, "provided").is_some_and(|provided| {
            crate::kb::term_view::views_structurally_equal(kb, &provided, &row.spec_view)
        });
        if !at_row {
            continue;
        }
        let clause = crate::kb::op_info::head_field_term(kb, head, "clause")
            .and_then(|t| match kb.get_term(t) {
                Term::Const(Literal::Int(n)) => Some(*n),
                _ => None,
            })
            .unwrap_or(-1);
        match out.iter_mut().find(|(c, _)| *c == clause) {
            Some((_, conditions)) => conditions.push(condition),
            None => out.push((clause, vec![condition])),
        }
    }
    out
}

/// File `condition` on clause `clause` of `row`'s provision, as the loader files a written one.
fn assert_provision_condition(
    kb: &mut KnowledgeBase,
    row: &DecodedProvision,
    clause: i64,
    condition: &ProvisionCondition,
) {
    ConditionFactWriter::resolve(kb).assert_derived(
        kb,
        row.carrier,
        row.spec_view.clone(),
        condition,
        clause,
    );
}

/// WI-20261126-DHB0C — does `spec`, or a spec it provides (its floors, at any depth), declare an
/// operation named `name`? What an operation binding of a provision may name, and the floor a
/// forwarded row carries one to. Read off the declarations and the provision relation, not the
/// member table: the forwarding of the written rows runs before the table is built.
pub(crate) fn spec_reaches_operation_named(kb: &KnowledgeBase, spec: Symbol, name: &str) -> bool {
    let mut seen: std::collections::HashSet<Symbol> = std::collections::HashSet::new();
    let mut stack = vec![kb.canonical_sort_sym(spec)];
    while let Some(s) = stack.pop() {
        if !seen.insert(s) {
            continue;
        }
        let declared = kb
            .try_resolve_symbol(&format!("{}.{name}", kb.qualified_name_of(s)))
            .is_some_and(|op| crate::kb::op_info::operation_is_declared(kb, op));
        if declared {
            return true;
        }
        stack.extend(provides_rows_of_provider(kb, s).map(|row| kb.canonical_sort_sym(row.spec_base)));
    }
    false
}

/// One row [`forwarded_rows_to_derive`] finds missing.
pub(super) struct ForwardedRow {
    pub(super) carrier: Symbol,
    /// The floor the row provides.
    pub(super) target: Symbol,
    /// The spec whose provision it is forwarded from.
    pub(super) source_spec: Symbol,
    /// The other specs the same round reaches the same row through, each once: `V provides
    /// Mid1[T = Int64]` and `V provides Mid2[T = Int64]`, both forwarding to `Sp2`, give one
    /// row of `Sp2[T = Int64]`, from `Mid1` and also through `Mid2`.
    pub(super) also_through: Vec<Symbol>,
    /// Keyed by the TARGET's parameter LOCAL NAMES, already translated through
    /// [`forwarding_param_map`].
    pub(super) bindings: Vec<(String, Value)>,
    /// WI-20261126-DHB0C — the source row's OPERATION bindings that the target, or a floor below
    /// it, declares, keyed by the operation's name: carried to the floor (§5.1). Apart from
    /// `bindings`, so the derived view takes the target's parameters off its own parameter list
    /// and these, each checked where it was carried, and nothing else.
    pub(super) operations: Vec<(String, Value)>,
    /// The source row's conditioned clauses, each a conjunction of goals, copied as they are
    /// ([`clauses_at_row`]). Empty for a source that holds outright.
    pub(super) clauses: Vec<Vec<ProvisionCondition>>,
    /// Whether the source provision also has a clause with no condition, which the derived
    /// one is then given too: a provision reads as holding outright where one does.
    pub(super) unconditioned_too: bool,
}

/// What one round of the derivation finds.
pub(super) struct ForwardedRows {
    /// The rows not already present.
    pub(super) pending: Vec<ForwardedRow>,
    /// A row derived in an earlier round that this one reaches through another spec, with
    /// that spec ([`KnowledgeBase::add_derived_provision_route`]).
    pub(super) routes: Vec<(crate::kb::RuleId, Symbol)>,
}

/// One round: every (carrier, forwarded floor) row not already present, with the source
/// spec that produced it and the source's conditions, and every other spec a row is reached
/// through. Reads only — the caller asserts.
///
/// EVERY ROUTE IS KEPT, not the first one met. `V provides Mid1[T = Int64]` beside
/// `V provides Mid2[T = Int64]`, each forwarding to `Sp2` and writing its own `name`, give
/// one row of `Sp2[T = Int64]`; read with one origin, `Sp2.name(3)` ran `Mid1.name` (60),
/// and with the two `provides` written the other way round `Mid2.name` (510), silently
/// (MEASURED 2026-12-18). A row the carrier wrote itself has no route: its own text answers.
pub(super) fn forwarded_rows_to_derive(kb: &KnowledgeBase) -> ForwardedRows {
    let rows = decoded_provision_rows(kb);

    let conditioned = conditioned_provision_pairs(kb);

    // forwarder -> the floors it forwards to, each with the parameter MAP that translates
    // the forwarder's bindings into the floor's ([`forwarding_param_map`]). A CONDITIONAL
    // forwarding forwards nothing, for the reason `derive_forwarded_provisions` gives
    // about the carrier edge: the `:- goals` tail rides in separate facts, so reading the
    // row as unconditional would give every carrier an unconditional lower floor.
    let mut forwards: std::collections::HashMap<Symbol, Vec<(Symbol, Vec<(String, String)>)>> =
        std::collections::HashMap::new();
    for r in &rows {
        if conditioned.contains(&(r.carrier, r.base)) {
            continue;
        }
        let Some(map) = forwarding_param_map(kb, r.carrier, r.base, &r.bindings) else {
            continue;
        };
        let e = forwards.entry(r.carrier).or_default();
        // KEYED ON THE (floor, MAP) PAIR, not the floor alone: one forwarder may convert
        // to the same floor at two DIFFERENT parameters (`F provides Sp[X = A]` beside
        // `F provides Sp[X = B]`), which are two relocations and not one. Under the
        // identity test neither was a forwarding at all, so keeping only the first map
        // would under-derive newly-reachable territory rather than regress old.
        if !e.iter().any(|(base, m)| *base == r.base && *m == map) {
            e.push((r.base, map));
        }
    }
    if forwards.is_empty() {
        return ForwardedRows {
            pending: Vec::new(),
            routes: Vec::new(),
        };
    }

    // (carrier, spec) -> the bindings it is ALREADY provided at, each with its row. Fill
    // silence, never overwrite speech — and binding-precisely, so a row at OTHER bindings
    // cannot suppress the one actually needed.
    let mut existing: std::collections::HashMap<
        (Symbol, Symbol),
        Vec<(&[(Symbol, Value)], crate::kb::RuleId)>,
    > = std::collections::HashMap::new();
    for r in &rows {
        existing
            .entry((r.carrier, r.base))
            .or_default()
            .push((&r.bindings, r.rid));
    }

    let mut pending: Vec<ForwardedRow> = Vec::new();
    let mut routes: Vec<(crate::kb::RuleId, Symbol)> = Vec::new();
    for r in &rows {
        // The forwarding row itself is what is being read THROUGH, never a carrier of it.
        if same_sort_canonical(kb, r.carrier, r.base) {
            continue;
        }
        let Some(targets) = forwards.get(&r.base) else {
            continue;
        };
        // A conditioned row forwards under its own clauses (WI-20261121-TV0PA). One that is
        // itself a forwarding is a conditional CONVERSION, which forwards nothing above, and
        // copied onto a carrier it would be one again.
        let clauses = if conditioned.contains(&(r.carrier, r.base)) {
            if is_param_forwarding(kb, r.carrier, r.base, &r.bindings) {
                continue;
            }
            let clauses = clauses_at_row(kb, r);
            // A row with no clause at its view holds outright, though another row of the
            // provider's provision of the spec is conditioned: an application it wrote
            // unconditioned, or one derived from such a row (`W provides Hash[T = C]` beside `W
            // provides Eq[T = Box[T = A]] :- …` gives `W` an `Eq[T = C]` no clause conditions,
            // and that forwards to `PartialEq[T = C]`). Every writer files a row's conditions at
            // the view the row carries — the loader both from one value, a forwarded row's at the
            // view its assert returned ([`assert_forwarded_conditions`]) — so a condition at a
            // view no row has is a broken invariant, which would make some row's conditions read
            // as none ([`condition_at_no_row`]). Asked only where a row has no clause at its view,
            // a pair with a written unconditioned clause included, which the old stop (below)
            // never asked: MEASURED 2026-12-24, asked at EVERY conditioned pair at each round of the
            // derivation over anthill-core's suite (12 722 tests, opt-level 2), no load broke it.
            //
            // WI-20261221-0H36M: this read "conditioned" off the (provider, spec) PAIR, and took a
            // row of a conditioned pair with no clause at its view, and no written unconditioned
            // clause beside it — a forwarded row records none — for one whose conditions were
            // filed elsewhere: a debug build's stop on a program that loads, and a release build
            // did not forward the row. MEASURED 2026-12-24 on the `Hash` program above: the stop;
            // with it off, as in a release build, `W` still had `PartialEq[T = C]`, which `Hash`'s
            // own forwarding to `PartialEq` gives it, and lost the route through `Eq` the row is
            // reached by, which the member a derived row supplies is read through
            // (`call_class.rs`, `derived_provision_routes_of`). A forwarder has a composed row of
            // its own, so a target a forwarded row reaches is reached through the forwarder as
            // well.
            if clauses.is_empty() {
                if let Some(view) = condition_at_no_row(kb, &rows, r.carrier, r.base) {
                    panic!(
                        "`{}`'s provision of `{}` has a condition filed at `{}`, a view none of its \
                         rows carries: every writer files a row's conditions at the row's own view \
                         (WI-20261121-TV0PA, WI-20261221-0H36M)",
                        kb.qualified_name_of(r.carrier),
                        kb.qualified_name_of(r.base),
                        type_display_name_value(kb, &view),
                    );
                }
            }
            clauses
        } else {
            Vec::new()
        };
        let unconditioned_too =
            !clauses.is_empty() && kb.provides_unconditioned_clause(r.carrier, r.base);
        for (target, map) in targets {
            // TRANSLATE, don't copy (WI-1111). Each target parameter takes the value this
            // row binds the SUBJECT parameter the forwarding sends it to. A target
            // parameter whose subject parameter this row leaves unbound is simply absent,
            // which is what "not bound" already means everywhere else. And a parameter the
            // target does NOT declare (`provides Low[U = T]`, `Low` having no `U`) is not
            // asked for: `assert_forwarded_provides` keeps only the target's own, so asked it
            // would never be covered and the derivation would ask again each round — the
            // binding-name check refuses the written `U` (found by /code-review,
            // WI-20261221-0H36M: past the eight-round bound it was the derivation's own refusal).
            let target_params = kb.type_params_of_sort(*target);
            let mapped: Vec<(String, Value)> = map
                .iter()
                .filter(|(target_param, _)| target_params.iter().any(|p| p == target_param))
                .filter_map(|(target_param, subject_param)| {
                    r.bindings
                        .iter()
                        .find(|(n, _)| kb.local_name_of(*n) == subject_param.as_str())
                        .map(|(_, v)| (target_param.clone(), v.clone()))
                })
                .collect();
            // WI-20261126-DHB0C — AND EACH OPERATION BINDING GOES WITH IT, to the floor that
            // declares the operation (decided with the user, 2026-11-26): `W provides Eq[T =
            // Other, eq = W.oeq]` is `W provides PartialEq[T = Other, eq = W.oeq]`, `eq` being
            // `PartialEq`'s. Copied as the type parameters are not translated: an operation is
            // named the same at every floor that has it. Dropped, the forwarded row had no `eq`,
            // and the load was refused "no `eq` answers it: none is written" (MEASURED).
            // Kept apart from the parameters: each is checked here to name an operation the
            // target or a floor below it declares, and only those reach the derived view.
            let operations: Vec<(String, Value)> = r
                .bindings
                .iter()
                .map(|(name, value)| (kb.local_name_of(*name), value))
                .filter(|(name, _)| {
                    !map.iter().any(|(_, subject)| subject == name)
                        && !mapped.iter().any(|(m, _)| m == name)
                        && spec_reaches_operation_named(kb, *target, name)
                })
                .map(|(name, value)| (name.to_string(), value.clone()))
                .collect();
            // The row asked for is the parameters and the operations both: one at the same
            // parameters that binds an operation differently, or not at all, is not it.
            let asked: Vec<(String, Value)> = mapped.iter().chain(&operations).cloned().collect();
            // NO GUARD ON AN EMPTY `mapped`, deliberately (WI-1111 review). A source row
            // binding none of the parameters the forwarding names translates to a row
            // with NO bindings — which is exactly what `assert_forwarded_provides` already
            // says a target parameter the source left unbound means ("simply absent, which
            // is what 'not bound' already means everywhere else"). Skipping instead was a
            // silent drop on the very path that backs the candidate exclusion: the
            // conversion is excluded whether or not this fires, so a skip here DELETES the
            // answer rather than relocating it.
            let covering = existing.get(&(r.carrier, *target)).and_then(|rows| {
                rows.iter()
                    .find(|(b, _)| bindings_cover_named(kb, b, &asked))
                    .map(|(_, rid)| *rid)
            });
            // A derived row reached again, through another spec, keeps that route too.
            if let Some(rid) = covering {
                let known = kb.derived_provision_routes_of(rid);
                if !known.is_empty()
                    && !known.contains(&r.base)
                    && !routes.contains(&(rid, r.base))
                {
                    routes.push((rid, r.base));
                }
            }
            let already = covering.is_some();
            // AND THE PENDING TEST IS BINDING-AWARE, which WI-1111 measured the cost of:
            // keyed on the (carrier, target) PAIR alone it derived at most ONE binding per
            // round, so a carrier providing the forwarder at N distinct bindings needed N
            // rounds, and nine of them exhausted the eight it was bounded by then — tripping
            // the settle assertion in a debug build and silently dropping rows in a release
            // one. Driven by
            // `nine_bindings_of_one_forwarder_all_derive`.
            if already {
                continue;
            }
            if let Some(p) = pending.iter_mut().find(|p| {
                p.carrier == r.carrier
                    && p.target == *target
                    && bindings_cover_named_pairs(
                        kb,
                        &p.bindings.iter().chain(&p.operations).cloned().collect::<Vec<_>>(),
                        &asked,
                    )
            }) {
                if p.source_spec != r.base && !p.also_through.contains(&r.base) {
                    p.also_through.push(r.base);
                }
                continue;
            }
            pending.push(ForwardedRow {
                carrier: r.carrier,
                target: *target,
                source_spec: r.base,
                also_through: Vec::new(),
                bindings: mapped,
                operations,
                clauses: clauses.clone(),
                unconditioned_too,
            });
        }
    }
    ForwardedRows { pending, routes }
}

/// The `:- goals` tail of a forwarded row, filed as the loader files a written one
/// (`load_provides_conditions`): one `ProvidesConditionInfo` per goal, joined to the row by
/// its view, each clause under a fresh clause index and recorded for
/// `provides_clause_count` — so dispatch reads the derived provision's clauses as it reads
/// the source's ([`provision_conditions`], `alternative_condition_goals`).
fn assert_forwarded_conditions(kb: &mut KnowledgeBase, row: &ForwardedRow, view: Value) {
    let writer = ConditionFactWriter::resolve(kb);
    let scope = kb.symbols.scope_id(row.carrier);
    for conditions in &row.clauses {
        let clause = kb.next_provides_clause_index(scope);
        for condition in conditions {
            // WI-20261130-C77F3 — a slot condition keeps its slot: the forwarded row is the
            // same carrier's, so its named slot is the one the source's condition reads.
            writer.assert_derived(kb, row.carrier, view.clone(), condition, clause as i64);
        }
        kb.record_provides_clause(row.carrier, row.target, view.clone(), conditions.clone(), None);
    }
    if row.unconditioned_too {
        kb.record_provides_clause(row.carrier, row.target, view, Vec::new(), None);
    }
}

/// Assert `SortProvidesInfo(sort_ref = carrier, spec = SortView(target, <bindings>))`.
/// The `eq_derive::assert_provides` shape, with the source row's bindings TRANSLATED
/// through the forwarding's parameter map rather than a single carrier binding
/// synthesized — [`forwarding_param_map`] is what makes the translation right, and
/// `bindings` arrives here already keyed by the target's own parameter local names.
fn assert_forwarded_provides(
    kb: &mut KnowledgeBase,
    carrier: Symbol,
    target: Symbol,
    bindings: &[(String, Value)],
    operations: &[(String, Value)],
) -> (RuleId, Value) {
    let writer = ProvidesFactWriter::resolve(kb);
    let sort_view_sym = kb.resolve_symbol("anthill.reflect.SortView");
    let spec_name = kb.make_name_term_from_sym(target);
    // TAKE THE KEYS FROM THE TARGET, NOT FROM THE SOURCE — the `eq_derive::assert_provides`
    // discipline, which reads `type_params_of_sort(spec)`. Two things go wrong otherwise,
    // and the first draft of this function did both (review of WI-1109).
    //
    // (1) The source row's keys are the FORWARDER's parameter symbols (`Ord`'s `T`), and
    // a reader comparing binding names by symbol identity would not see them as the
    // target's — the row would exist and answer no goal.
    //
    // (2) A forwarder parameter the forwarding provision does NOT map would be copied
    // anyway: `Fwd { sort T = ?  sort U = ?  provides Low[T = T] }` given a row
    // `C provides Fwd[T = Int64, U = Bool]` would emit `Low[T = Int64, U = Bool]` — a
    // binding for a parameter `Low` does not declare. Selecting BY THE TARGET'S OWN
    // PARAMETER LIST drops it, which is right: the forwarding said nothing about `U`.
    // A target parameter the source left unbound is simply absent, which is what "not
    // bound" already means everywhere else.
    let target_params: Vec<String> = kb.type_params_of_sort(target);
    let mut named_args: Vec<(Symbol, Value)> = target_params
        .iter()
        .filter_map(|param| {
            bindings
                .iter()
                .find(|(name, _)| name.as_str() == param.as_str())
                .map(|(_, value)| (kb.intern(param), value.clone()))
        })
        .collect();
    // WI-20261126-DHB0C — the operation bindings [`forwarded_rows_to_derive`] carried, after
    // the parameters: each names an operation the target, or a floor below it, declares.
    for (name, value) in operations {
        named_args.push((kb.intern(name), value.clone()));
    }
    // The view over the source row's bindings as they are: the term a stored view is
    // while each binding is one.
    let spec_view = kb.fn_value(sort_view_sym, vec![Value::term(spec_name)], named_args);
    let rid = writer.assert_derived(kb, carrier, spec_view.clone());
    (rid, spec_view)
}
