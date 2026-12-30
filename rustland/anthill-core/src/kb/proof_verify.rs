//! WI-558: proof-verification pass — the "prove-pass gate" deferred by
//! WI-538.
//!
//! The loader records every top-level `proof <rule> by <strategy>` as a
//! `ProofRecord` fact with `result: Pending` and a placeholder
//! `TrustedAxiom("pending — not yet discharged")` witness ([`super::load`]).
//! WI-538 wired *in-body* `by derivation` proofs to discharge inline in the
//! typer (`prove_from_gamma`), but **top-level** proofs were never checked as
//! part of the load/type pipeline — only by an explicit `anthill prove`, which
//! moreover writes its verdict to a sidecar, never back into the KB.
//!
//! This module supplies the missing piece for the in-process tier:
//!
//! * [`discharge_by_derivation`] — the canonical `by derivation` SLD discharge
//!   (resolve the target rule's body under the resolver's floundering guard),
//!   shared with the cli `dispatch_derivation` so the two never drift on what
//!   "a derivation" means.
//! * [`set_proof_result`] — flip a `ProofRecord`'s `result`
//!   (`Pending → Discharged | Failed`) and, on discharge, its `witness`, by
//!   retract + re-assert. Shared by the core pass and the cli prove write-back.
//! * [`verify_proofs`] — walk the Pending `ProofRecord` facts and discharge the
//!   `by derivation` ones, recording a real `SldDerivation` witness on success
//!   and `Failed(Unknown(..))` on a non-derivation (loud + conservative — never
//!   silently `Discharged`). Tier-B (`by z3` / external) and open obligations
//!   are left **Pending** (reported [`ProofVerdict::Deferred`]); the cli gate
//!   over `anthill-smt-gen` owns those, since z3 lives downstream of core.
//!
//! Tier-B verification, the `Γ`-snapshot for in-body proofs, and auto-chaining
//! into `anthill check` are deferred (see `docs/design/local-proof.md` OQ-A/B).
//! This pass is also the discharge entry point WI-539 Part 2 (`<op>.<clause>`
//! contract proofs) hands a constructed goal + context to.

use std::collections::HashMap;

use smallvec::SmallVec;

use crate::eval::value::Value;
use crate::intern::{Symbol, SymbolKind};
use crate::kb::resolve::ResolveConfig;
use crate::kb::subst::Substitution;
use crate::kb::term::{Literal, Term, TermId};
use crate::kb::typing::{
    clause_conjuncts, get_named_arg, is_value_precondition_clause, prove_from_gamma_verdict,
    substitute_ref_terms_term, FlowEnv, GammaVerdict,
};
use crate::kb::{KnowledgeBase, RuleId};

/// Default SLD search bound for an un-parameterised `by derivation` proof.
/// Mirrors the cli `dispatch_derivation` default.
pub const DEFAULT_DERIVATION_DEPTH: usize = 200;

// ── by-derivation discharge ──────────────────────────────────────────

/// Outcome of a `by derivation` SLD discharge attempt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DerivationOutcome {
    /// A definite derivation was found; `tree_hash` references it (the
    /// phase-α.3 placeholder convention — a full derivation-tree capture is
    /// the deferred α.5 upgrade).
    Proved { tree_hash: String },
    /// No definite derivation within the search bound. SLD is semi-decidable,
    /// so this is "not proved", *not* "disproved".
    NoDerivation,
    /// The proof names a rule QN with no symbol in the KB.
    RuleNotFound,
    /// The QN resolves but indexes no rules/facts.
    NoRules,
}

/// The phase-α.3 placeholder tree hash for an SLD derivation of `rule_qn`.
/// Shared by the core pass and the cli derivation dispatch so a derivation
/// witness reads identically regardless of which path produced it.
pub fn derivation_tree_hash(rule_qn: &str) -> String {
    format!("sld-derivation:{rule_qn}")
}

/// Discharge a `proof <rule_qn> by derivation` obligation by bounded SLD
/// resolution over the live KB (the proof's context: every scope / inherited /
/// definition rule indexed under `rule_qn`). A fact head is trivially proved;
/// otherwise the rule's body is resolved under `Residuals::Drop` so a floundered
/// residual is **not** mistaken for a derivation (WI-519). Mirrors the cli
/// `dispatch_derivation` inner loop, which now delegates here.
pub fn discharge_by_derivation(
    kb: &mut KnowledgeBase,
    rule_qn: &str,
    max_depth: usize,
    max_solutions: usize,
) -> DerivationOutcome {
    let rule_sym = match kb.try_resolve_symbol(rule_qn) {
        Some(s) => s,
        None => return DerivationOutcome::RuleNotFound,
    };
    let rules = kb.rules_by_functor(rule_sym);
    if rules.is_empty() {
        return DerivationOutcome::NoRules;
    }
    let config = ResolveConfig {
        max_depth,
        max_solutions: max_solutions.max(1),
        simplify: true,
        // WI-519: a proof must be DEFINITE — a floundered residual is not a
        // derivation, so it must not yield a solution here.
        residuals: crate::kb::resolve::Residuals::Drop,
        // `gamma` (the WI-537 overlay) is None for a top-level proof — its
        // context is the static KB, not a flow snapshot.
        ..Default::default()
    };
    for rule_id in rules {
        if kb.is_fact(rule_id) {
            return DerivationOutcome::Proved {
                tree_hash: derivation_tree_hash(rule_qn),
            };
        }
        // Resolve the rule's body as a goal list. The occurrence body
        // (`Value::Node` goals) is used directly — the resolver is
        // Value-internal, so no term lowering is needed (WI-246).
        let empty = Substitution::new();
        let (fresh_nodes, _links) = kb.with_fresh_vars(rule_id, &empty);
        let goals: Vec<Value> = fresh_nodes.into_iter().map(Value::Node).collect();
        // The rule's body as its clause was typed, opened (077 S3.5c).
        let body = crate::kb::TypedQuery::from_typing(goals);
        if !kb.resolve_typed(&body, &config).is_empty() {
            return DerivationOutcome::Proved {
                tree_hash: derivation_tree_hash(rule_qn),
            };
        }
    }
    DerivationOutcome::NoDerivation
}

// ── verdict write-back ────────────────────────────────────────────────

/// What verdict to record onto a `ProofRecord`, for [`set_proof_result`].
#[derive(Debug, Clone)]
pub enum VerdictWrite {
    /// `result = Discharged(Proved(witness, solver, duration: 0ms))` and
    /// `ProofRecord.witness = witness`. `witness` is a `ProofWitness` term the
    /// caller built (e.g. [`make_sld_witness`] for derivation).
    Discharged { witness: TermId, solver: String },
    /// `result = Failed(Unknown(reason))`. The `witness` field is left
    /// untouched (no failure witness shape exists; `result` is authoritative).
    FailedUnknown { reason: String },
    /// `result = Failed(Disproved(counterexample, solver))`, the
    /// counterexample rendered as a string-bearing reflect term.
    FailedDisproved {
        counterexample: String,
        solver: String,
    },
}

/// Build the `ProofWitness.SldDerivation(tree_hash)` term.
pub fn make_sld_witness(kb: &mut KnowledgeBase, tree_hash: &str) -> TermId {
    let sym = kb.resolve_symbol("anthill.realization.witness.ProofWitness.SldDerivation");
    let th = kb.alloc(Term::Const(Literal::String(tree_hash.to_string())));
    let k = kb.intern("tree_hash");
    kb.make_entity_term(sym, SmallVec::new(), SmallVec::from_slice(&[(k, th)]))
}

/// Flip the `result` (and, for [`VerdictWrite::Discharged`], the `witness`)
/// field of the `ProofRecord` fact `rid`: rebuild the head with those fields
/// replaced, retract the old fact, assert the new one. Keyed by the exact
/// `RuleId` (NOT the rule QN) so two `proof <same-rule>` declarations — which
/// the loader records as two distinct `ProofRecord` facts with identical `rule`
/// fields — each receive their own verdict, with no first-match clobbering.
/// Returns `true` when `result` was rewritten, which every record it is given is; a
/// malformed record (non-`Fn` head, or one missing a `result` field) is a
/// kernel-invariant violation, a panic in every build (WI-20261221-0H36M) rather than a fact
/// asserted again unchanged while the caller reports a flip.
pub fn set_proof_result(kb: &mut KnowledgeBase, rid: RuleId, verdict: VerdictWrite) -> bool {
    let head = kb.rule_head(rid);
    let (functor, mut named) = match kb.get_term(head) {
        Term::Fn {
            functor,
            named_args,
            ..
        } => (*functor, named_args.clone()),
        _ => {
            panic!("set_proof_result: ProofRecord {rid:?} has a non-Fn head"
            );
        }
    };
    let (result_term, witness_term) = build_verdict_terms(kb, verdict);

    // Replace `result` (always) and `witness` (only when the verdict carries
    // one) in place, matching fields by resolved short name (`get_named_arg`
    // semantics). Declared field order is preserved; `make_entity_term`
    // re-canonicalises it regardless (WI-299).
    let mut wrote_result = false;
    for entry in named.iter_mut() {
        match kb.local_name_of(entry.0) {
            "result" => {
                entry.1 = result_term;
                wrote_result = true;
            }
            "witness" => {
                if let Some(w) = witness_term {
                    entry.1 = w;
                }
            }
            _ => {}
        }
    }
    // Every `ProofRecord` carries a `result` field (realization.anthill); a
    // missing one would mean asserting an unchanged fact while the caller
    // reports a flip — a panic in every build rather than a quiet divergence.
    assert!(
        wrote_result,
        "set_proof_result: ProofRecord {rid:?} has no `result` field"
    );

    let sort = kb.rule_clause_kind(rid);
    let domain = kb.rule_domain(rid);
    // Build the new head BEFORE retracting so its shared subterms (rule,
    // strategy, body, …) are incref'd and survive the old fact's release.
    let new_head = kb.make_entity_term(functor, SmallVec::new(), named);
    // The record with its verdict written, labeled as the one it replaces was
    // (WI-20261121-G8E02).
    let label = kb.label_of_replacement(rid);
    kb.retract(rid);
    kb.assert_fact(new_head, sort, domain, None, label);
    wrote_result
}

/// Construct the `ObligationStatus` (result) term and the optional replacement
/// `witness` term for a [`VerdictWrite`].
fn build_verdict_terms(kb: &mut KnowledgeBase, verdict: VerdictWrite) -> (TermId, Option<TermId>) {
    match verdict {
        VerdictWrite::Discharged { witness, solver } => {
            let proved = make_proof_result_proved(kb, witness, &solver);
            let result = make_obligation_status(kb, "Discharged", proved);
            (result, Some(witness))
        }
        VerdictWrite::FailedUnknown { reason } => {
            let unknown = make_proof_result_unknown(kb, &reason);
            let result = make_obligation_status(kb, "Failed", unknown);
            (result, None)
        }
        VerdictWrite::FailedDisproved {
            counterexample,
            solver,
        } => {
            let disproved = make_proof_result_disproved(kb, &counterexample, &solver);
            let result = make_obligation_status(kb, "Failed", disproved);
            (result, None)
        }
    }
}

/// `ObligationStatus.<variant>(result: <proof_result>)`.
fn make_obligation_status(kb: &mut KnowledgeBase, variant: &str, proof_result: TermId) -> TermId {
    let sym = kb.resolve_symbol(&format!("anthill.realization.ObligationStatus.{variant}"));
    let k = kb.intern("result");
    kb.make_entity_term(
        sym,
        SmallVec::new(),
        SmallVec::from_slice(&[(k, proof_result)]),
    )
}

/// `ProofResult.Proved(witness, solver, duration: 0ms)`. The duration is a
/// fixed `0ms` placeholder — the pass does not (and, for deterministic facts,
/// must not) record wall-clock time.
fn make_proof_result_proved(kb: &mut KnowledgeBase, witness: TermId, solver: &str) -> TermId {
    let sym = kb.resolve_symbol("anthill.prelude.Meta.ProofResult.Proved");
    let solver_t = kb.alloc(Term::Const(Literal::String(solver.to_string())));
    let dur = make_zero_duration(kb);
    let k_w = kb.intern("witness");
    let k_s = kb.intern("solver");
    let k_d = kb.intern("duration");
    kb.make_entity_term(
        sym,
        SmallVec::new(),
        SmallVec::from_slice(&[(k_w, witness), (k_s, solver_t), (k_d, dur)]),
    )
}

/// `ProofResult.Unknown(reason)`.
fn make_proof_result_unknown(kb: &mut KnowledgeBase, reason: &str) -> TermId {
    let sym = kb.resolve_symbol("anthill.prelude.Meta.ProofResult.Unknown");
    let reason_t = kb.alloc(Term::Const(Literal::String(reason.to_string())));
    let k = kb.intern("reason");
    kb.make_entity_term(sym, SmallVec::new(), SmallVec::from_slice(&[(k, reason_t)]))
}

/// `ProofResult.Disproved(counterexample, solver)`. The counterexample rides
/// as a string-bearing reflect term (the cli has no structured model term).
fn make_proof_result_disproved(
    kb: &mut KnowledgeBase,
    counterexample: &str,
    solver: &str,
) -> TermId {
    let sym = kb.resolve_symbol("anthill.prelude.Meta.ProofResult.Disproved");
    let ce = kb.alloc(Term::Const(Literal::String(counterexample.to_string())));
    let solver_t = kb.alloc(Term::Const(Literal::String(solver.to_string())));
    let k_c = kb.intern("counterexample");
    let k_s = kb.intern("solver");
    kb.make_entity_term(
        sym,
        SmallVec::new(),
        SmallVec::from_slice(&[(k_c, ce), (k_s, solver_t)]),
    )
}

/// `Duration(amount: 0, unit: "ms")`.
fn make_zero_duration(kb: &mut KnowledgeBase) -> TermId {
    // WI-926 (§6.3): `sort Duration { entity Duration(…) }` is ONE name, so the
    // constructor is `anthill.prelude.Duration` — there is no nested
    // `…Duration.Duration`. This also makes the term built here the same one a
    // source-written `Duration(amount: …, unit: …)` builds; before the reform the
    // two used different functors and never hash-cons-matched.
    let sym = kb.resolve_symbol("anthill.prelude.Duration");
    let amount = kb.alloc(Term::Const(Literal::Int(0)));
    let unit = kb.alloc(Term::Const(Literal::String("ms".to_string())));
    let k_a = kb.intern("amount");
    let k_u = kb.intern("unit");
    kb.make_entity_term(
        sym,
        SmallVec::new(),
        SmallVec::from_slice(&[(k_a, amount), (k_u, unit)]),
    )
}

// ── the pass ──────────────────────────────────────────────────────────

/// Per-record outcome of [`verify_proofs`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofVerdict {
    /// A `by derivation` proof was discharged; the record is now
    /// `Discharged` with an `SldDerivation` witness.
    Discharged,
    /// A `by derivation` proof did not derive; the record is now
    /// `Failed(Unknown(..))`. Loud and conservative — never silently
    /// discharged. `reason` explains why.
    Failed { reason: String },
    /// Not a tier this in-process pass discharges (Tier-B `by z3` / external,
    /// or an open obligation). Left **Pending** for the cli gate.
    Deferred { reason: String },
}

/// One entry of the [`verify_proofs`] report.
#[derive(Debug, Clone)]
pub struct ProofReport {
    pub rule_qn: String,
    pub verdict: ProofVerdict,
}

/// Verify every Pending `ProofRecord` in the KB. `by derivation` records are
/// discharged via [`discharge_by_derivation`] and their `result` flipped to
/// `Discharged` (real `SldDerivation` witness) or `Failed(Unknown(..))`
/// (loud + conservative). Tier-B / open records are left Pending and reported
/// as [`ProofVerdict::Deferred`]. Returns a per-record report in the order the
/// records were visited.
pub fn verify_proofs(kb: &mut KnowledgeBase) -> Vec<ProofReport> {
    let record_sym = match kb.try_resolve_symbol("anthill.realization.ProofRecord") {
        Some(s) => s,
        None => return Vec::new(),
    };

    // Snapshot the work-list first (RuleId + rule QN + tier), so the
    // retract/assert in `set_proof_result` can't invalidate an in-flight index
    // walk, and so each record's verdict is written back to its OWN `RuleId`
    // (two `proof <same-rule>` decls → two records, no first-match clobber).
    let mut work: Vec<(RuleId, String, Tier)> = Vec::new();
    for rid in kb.rules_by_functor(record_sym) {
        if !kb.is_fact(rid) {
            continue;
        }
        let Some(head) = kb.fact_head_term(rid) else {
            continue;
        };
        let named = match kb.get_term(head) {
            Term::Fn { named_args, .. } => named_args.clone(),
            _ => continue,
        };
        // Kernel-auto-registered records (ScopeAxiom / Specialization) are
        // discharged by construction — never user-dispatched.
        if is_auto_registered(kb, &named) {
            continue;
        }
        // Only ground user proofs (a String `rule` QN) are dischargeable. The
        // KB also holds symbolic ProofRecords whose fields are bare `Ref`s (e.g.
        // template / partially-applied records); these are NOT user obligations,
        // and `get_named_string_arg` returns `None` for them — the same skip the
        // cli `read_proof_record` makes via `lookup_string`. A genuinely
        // malformed record is caught loudly downstream at the write
        // (`set_proof_result`), where a missing `result` field is a real bug.
        let rule_qn = match super::typing::get_named_string_arg(kb, &named, "rule") {
            Some(s) => s,
            None => continue,
        };
        // Already-resolved (Discharged / Failed) records are intentionally
        // skipped — only Pending obligations are candidates.
        if !result_is_pending(kb, &named) {
            continue;
        }
        work.push((rid, rule_qn, classify_tier(kb, &named)));
    }

    let mut report = Vec::with_capacity(work.len());
    for (rid, rule_qn, tier) in work {
        let verdict = match tier {
            Tier::Derivation => {
                // WI-539 Part 2: a `proof <op>.<clause> by derivation` is a CONTRACT
                // proof, not a rule derivation — its QN names an operation + clause,
                // not a rule. Discharge it against the op's body; any other
                // derivation target is a plain rule SLD derivation (the QN indexes a
                // rule). Bind the classification once (no double `contract_target`).
                if let Some((op_sym, clause)) = contract_target(kb, &rule_qn) {
                    discharge_contract_proof(kb, rid, &rule_qn, op_sym, clause)
                } else {
                    // Map the outcome to either the proved tree hash or a failure
                    // reason, then build + write the verdict in ONE place.
                    let proved =
                        match discharge_by_derivation(kb, &rule_qn, DEFAULT_DERIVATION_DEPTH, 1) {
                            DerivationOutcome::Proved { tree_hash } => Ok(tree_hash),
                            DerivationOutcome::NoDerivation => Err(format!(
                                "no derivation found within depth {DEFAULT_DERIVATION_DEPTH}"
                            )),
                            DerivationOutcome::RuleNotFound => {
                                Err("target rule not in KB".to_string())
                            }
                            DerivationOutcome::NoRules => {
                                Err("target QN indexes no rules".to_string())
                            }
                        };
                    let (write, verdict) = match proved {
                        Ok(tree_hash) => {
                            let witness = make_sld_witness(kb, &tree_hash);
                            (
                                VerdictWrite::Discharged {
                                    witness,
                                    solver: "derivation".to_string(),
                                },
                                ProofVerdict::Discharged,
                            )
                        }
                        Err(reason) => (
                            VerdictWrite::FailedUnknown {
                                reason: reason.clone(),
                            },
                            ProofVerdict::Failed { reason },
                        ),
                    };
                    let wrote = set_proof_result(kb, rid, write);
                    debug_assert!(
                        wrote,
                        "verify_proofs: write-back failed for `{rule_qn}` ({rid:?})"
                    );
                    verdict
                }
            }
            Tier::External(tool) => ProofVerdict::Deferred {
                reason: format!(
                    "external `by {tool}` — run `anthill prove` (z3 lives downstream of core)"
                ),
            },
            Tier::Open => ProofVerdict::Deferred {
                reason: "open obligation (no `by` clause)".to_string(),
            },
        };
        report.push(ProofReport { rule_qn, verdict });
    }
    report
}

// ── WI-539 Part 2: operation-contract proofs ──────────────────────────
//
// A `proof <op>.ensures by derivation` (proposal 025 §"Proof for operation
// contracts") proves that an operation's BODY satisfies its predicate
// postcondition. The proof side owns the *predicate* `ensures` (a proposition
// over `result`, e.g. `eq(top(result), x)`); a *type* `ensures` (a Sort-headed
// return refinement) is a typing concern, not proved here. Only a CONCRETE
// INLINE body is discharged — an abstract op's `ensures` is a spec axiom that
// callers USE (WI-539 Part 1), and an external-binding body is a deferred
// follow-on; both are left Pending/Deferred, never silently Discharged.

/// The contract clause keywords a `<op>.<clause>` proof target may name — the
/// SINGLE source of truth shared by the loader (which BUILDS the `<op>.<clause>`
/// QN, [`super::load`]`::contract_proof_target_qn`) and this pass (which SPLITS
/// it back, [`contract_target`]), so the two cannot drift on which suffixes mark
/// a contract proof. Each maps to a [`ContractClause`] via [`ContractClause::from_keyword`].
pub(crate) const CONTRACT_CLAUSE_KEYWORDS: [&str; 2] = ["requires", "ensures"];

/// The contract clause a `<op>.<clause>` proof target names.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ContractClause {
    Ensures,
    Requires,
}

impl ContractClause {
    /// The clause for one of [`CONTRACT_CLAUSE_KEYWORDS`]; `None` otherwise.
    fn from_keyword(kw: &str) -> Option<ContractClause> {
        match kw {
            "ensures" => Some(ContractClause::Ensures),
            "requires" => Some(ContractClause::Requires),
            _ => None,
        }
    }
}

/// The placeholder tree hash for a discharged operation-contract proof — the
/// contract twin of [`derivation_tree_hash`], distinct so a witness reads as a
/// contract derivation rather than a plain rule SLD.
pub fn contract_tree_hash(rule_qn: &str) -> String {
    format!("contract-derivation:{rule_qn}")
}

/// If `rule_qn` is a contract-proof target `<op-qn>.ensures` / `<op-qn>.requires`
/// whose `<op-qn>` resolves to an `Operation`, the `(op symbol, clause)`. The
/// loader interns such a QN for the `ProofRecord.rule` field
/// ([`super::load`]`::contract_proof_target_qn`); this is the read-back split.
/// `None` for a plain rule proof (which the rule-derivation path handles).
fn contract_target(kb: &KnowledgeBase, rule_qn: &str) -> Option<(Symbol, ContractClause)> {
    for kw in CONTRACT_CLAUSE_KEYWORDS {
        let Some(op_qn) = rule_qn.strip_suffix(&format!(".{kw}")) else {
            continue;
        };
        // The suffix names a clause; the target is a contract proof iff the prefix
        // resolves to an Operation (else it is a plain rule whose name happens to
        // end in the keyword — leave it to the rule-derivation path).
        let op_sym = kb.try_resolve_symbol(op_qn)?;
        let clause = ContractClause::from_keyword(kw)?;
        return kb.has_kind(op_sym, SymbolKind::Operation).then_some((op_sym, clause));
    }
    None
}

/// Does `op`, or the sort it is written in, require `Eq` at `ty` — directly or through what it
/// requires in turn (`requires Ord[T = T]` reaches `Eq[T = T]`)? Then a value of `ty`, an
/// abstract parameter included, is equal to itself by the law.
fn eq_required_at(kb: &mut KnowledgeBase, op: Symbol, ty: &Value) -> bool {
    let (Some(eq), Some(eq_t)) = (
        kb.try_resolve_symbol("anthill.prelude.Eq"),
        kb.try_resolve_symbol("anthill.prelude.Eq.T"),
    ) else {
        return false;
    };
    crate::kb::typing::requires_reach_at(kb, op, eq, eq_t, ty)
}

/// Discharge an operation-contract proof and write the verdict back onto its
/// `ProofRecord` (`rid`). Strategy (the body symbolic execution): map each
/// parameter to a fresh GROUND skolem constant and `result` to the operation
/// applied to those skolems, substitute that σ into every predicate `ensures`
/// conjunct, materialize each as an occurrence goal (so its op-calls FOLD via the
/// resolver's `reduce_op_value` body reduction — a flex var would instead delay),
/// seed Γ with the op's predicate `requires` (the preconditions assumed on body
/// entry), and prove each goal from Γ ∪ KB. A universal contract proved for fresh
/// opaque skolems holds for all inputs (the eigenvariable reading). ALL conjuncts
/// must prove for the contract to discharge.
fn discharge_contract_proof(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    rule_qn: &str,
    op_sym: Symbol,
    clause: ContractClause,
) -> ProofVerdict {
    // A `requires`-contract proof has nothing to derive: a precondition is
    // ASSUMED at the call site (WI-539 Part 1, the "use" side), not proved at the
    // definition. Leave it Pending rather than claim a verdict.
    if clause == ContractClause::Requires {
        return ProofVerdict::Deferred {
            reason: "requires-contract proof: a precondition is assumed at the call site \
                     (WI-539 Part 1), not proved at the definition"
                .to_string(),
        };
    }
    let rec = match super::op_info::lookup_operation_info(kb, op_sym) {
        Some(r) => r,
        None => {
            return ProofVerdict::Deferred {
                reason: "no OperationInfo for the contract target".to_string(),
            }
        }
    };
    // Prove only in CONCRETE INLINE form (proposal 025). No body ⇒ abstract op
    // (its `ensures` is a spec axiom callers use) or an external-binding body (a
    // deferred follow-on) — discharged by a concrete provider, never here.
    if rec.body_node.is_none() {
        return ProofVerdict::Deferred {
            reason: "no concrete inline body to prove against (abstract op or external \
                     binding — discharged by a concrete provider)"
                .to_string(),
        };
    }
    // The PREDICATE `ensures` clauses (functor-headed, non-`Sort`) — the proof
    // side. A type `ensures` (Sort-headed return member) is a typing concern.
    let pred_ensures: Vec<Value> = rec
        .ensures
        .iter()
        .filter(|c| is_value_precondition_clause(kb, c))
        .cloned()
        .collect();
    if pred_ensures.is_empty() {
        return ProofVerdict::Deferred {
            reason: "no predicate `ensures` clause to prove (a type `ensures` is checked \
                     by typing, not by a proof)"
                .to_string(),
        };
    }

    // σ: each parameter ↦ a fresh ground skolem `Ref` (so the body grounds to
    // opaque constants the resolver compares definitely, instead of flex vars it
    // would delay on — the eigenvariable reading of a ∀-quantified contract).
    let mut sigma: HashMap<Symbol, TermId> = HashMap::new();
    let mut skolems: Vec<(Symbol, bool)> = Vec::new();
    let eq_providers = super::load::EqProviders::of(kb);
    for (param_sym, ty) in &rec.params {
        let sk_sym = kb.intern_unique("contract_skolem");
        // COLLECTED, then handed to the proof's `FlowEnv` below. The resolver has to be
        // told what these constants ARE: each is ground, so the structural compare
        // decides goals about it happily, and every such verdict that reflexivity did
        // not force is a closed-world reading of an EIGENVARIABLE — exactly what this
        // proof's "holds for all inputs" claim forbids. Untold, `ensures eq(x, 1)`
        // comes back REFUTED ("not derivable from the body") when nothing decided it.
        // And at the parameter's type: reflexivity is `Eq`'s law, so it forces nothing
        // about a `Float` parameter, which may be `nan`.
        let self_equal = eq_providers.type_is_self_equal_by_law(kb, ty) || eq_required_at(kb, op_sym, ty);
        skolems.push((sk_sym, self_equal));
        let sk = kb.alloc(Term::Ref(sk_sym));
        sigma.insert(*param_sym, sk);
    }
    // `result` ↦ the body with its parameters skolemized — the symbolic execution
    // step: `result` IS what the body computes. A pure-value body (`cons(head: x,
    // tail: s)`) grounds `result` outright; an op-call body leaves only the inner
    // call to fold while proving (one fewer fold level than `result ↦ op(args)`).
    let body_occ = rec
        .body_node
        .as_ref()
        .expect("body_node present (checked above)");
    // The symbolic execution reads the body as a TERM, so a body with no term form — an
    // `if`, a `match`, a `let`, a lambda — cannot be run here, and saying so is the
    // verdict. MEASURED before this: `occurrence_to_term` asserted (a debug-build panic)
    // and in release read `result` as `⊥`, for `= if eq(x, 1) then 0 else 0` and
    // `= lambda () -> "x"` alike.
    let Some(body_term) = super::typing::code_goal_term(kb, body_occ) else {
        return ProofVerdict::Deferred {
            reason: "the body has no term form (an `if`, a `match`, a `let` or a lambda), \
                     and this proof reads `result` as the body's term"
                .to_string(),
        };
    };
    let body_sub = substitute_ref_terms_term(kb, body_term, &sigma);
    if let Some(result_sym) = super::region::resolve_op_result_sym(kb, op_sym) {
        sigma.insert(result_sym, body_sub);
    }
    let sigma = super::typing::CallSigma::of_terms(sigma);

    // Seed Γ with the predicate preconditions (assumed on body entry): an
    // `ensures` that follows from a `requires` reads its premise straight from Γ.
    //
    // WI-K88TN BUILT THE SAME SEED ON THE TYPER SIDE (`typing.rs`'s `op_requires_gamma`,
    // which the operation-body check hands to the body's Γ₀) and the two should not
    // drift: same source, same `is_value_precondition_clause` filter, same per-conjunct
    // split. The substitution differs because the direction does — σ_value skolemization
    // here, proving the contract from OUTSIDE, against `op.rigidify` there, assuming it
    // from INSIDE. A new rule about WHICH clauses are assumable belongs to both.
    let mut flow = FlowEnv::empty();
    // The eigenvariables travel WITH Γ, on the same env and for the same span: both are
    // this proof's, both are gone when it returns.
    for &(sk, self_equal_by_law) in &skolems {
        flow = flow.with_skolem(sk, self_equal_by_law);
    }
    for c in &rec.requires {
        if !is_value_precondition_clause(kb, c) {
            continue;
        }
        for conj in clause_conjuncts(kb, c) {
            // A conjunct that reads a term which is not its value is not assumed.
            if let Some(conj) = contract_goal(kb, op_sym, &conj, &sigma) {
                flow = flow.assume(kb, conj);
            }
        }
    }

    // Discharge every predicate `ensures` conjunct from Γ ∪ KB. The goal is
    // materialized as an occurrence so its op-calls fold to ground values.
    for c in &pred_ensures {
        let conjuncts = clause_conjuncts(kb, c);
        // A predicate `ensures` that passed the filter (functor-headed, non-Sort)
        // but splits into NO goal is not vacuously true. Fail closed (loud over
        // silent): never fall through to a Discharged verdict for a clause we could
        // not even read as a goal.
        if conjuncts.is_empty() {
            return write_contract_failed(
                kb,
                rid,
                rule_qn,
                "an `ensures` clause could not be read as a goal",
            );
        }
        for conj in conjuncts {
            let Some(goal) = contract_goal(kb, op_sym, &conj, &sigma) else {
                return write_contract_failed(
                    kb,
                    rid,
                    rule_qn,
                    "an `ensures` conjunct compares a term that is not its value — an \
                     operation written with no argument, a `const` — which no proof decides",
                );
            };
            // THREE FAILURES, THREE MESSAGES. This was one bool and one sentence —
            // "not derivable from the body" — for all three, which told an author
            // whose body is FINE that it is not: an `ensures` over a parameter maps to
            // an opaque skolem, and a closed-world verdict about an eigenvariable is
            // not a refutation. The cold path is the right place to pay for the
            // distinction; a diagnostic is being written anyway.
            match prove_from_gamma_verdict(kb, &flow, &goal) {
                GammaVerdict::Proved => {}
                GammaVerdict::Refuted => {
                    return write_contract_failed(
                        kb,
                        rid,
                        rule_qn,
                        "an `ensures` conjunct is not derivable from the body",
                    );
                }
                GammaVerdict::Undecided { universal: true } => {
                    // SAYS WHAT IS KNOWN, AND NO MORE. An earlier draft added "the
                    // body is not necessarily wrong", which this verdict does not
                    // license: a body that genuinely fails its contract over that
                    // parameter lands here too, because both readings produce the same
                    // undecided goal. Both are named; neither is asserted.
                    return write_contract_failed(
                        kb,
                        rid,
                        rule_qn,
                        "an `ensures` conjunct could not be DECIDED from the body: it \
                         rests on a parameter, which this proof holds opaque so that \
                         discharging it proves the contract for EVERY input. Nothing \
                         derived the conjunct and nothing refuted it — for such a \
                         parameter the absence of a fact is not its negation. Either \
                         the body does not establish the conjunct, or it does so under \
                         assumptions this proof cannot see: add a `requires` clause or \
                         a guard that puts the needed fact in scope, or weaken the \
                         `ensures` to what the parameter's assumptions entail",
                    );
                }
                GammaVerdict::Faulted { message } => {
                    // THE RESOLVER'S OWN WORDS. A fault names the operand pair and the
                    // reason, which is strictly more useful than any shape-level
                    // sentence this site could write — an `ensures gt(x, 0)` over a
                    // parameter reports "`gt` has no order for this operand pair",
                    // where the generic wording said "bind what it waits on", advice no
                    // binding can satisfy because nothing was waiting.
                    return write_contract_failed(
                        kb,
                        rid,
                        rule_qn,
                        &format!(
                            "an `ensures` conjunct could not be EVALUATED: {message}. \
                             The conjunct was neither derived nor refuted, because part \
                             of it was never computed"
                        ),
                    );
                }
                GammaVerdict::Undecided { universal: false } => {
                    // Undischarged for an ORDINARY reason — a flounder on an unbound
                    // variable, or a search stopped at the depth cap. Not a refutation
                    // either, so it must not borrow the "not derivable" wording: this
                    // one really may become decidable with more budget or more
                    // bindings, which is the repair to name.
                    return write_contract_failed(
                        kb,
                        rid,
                        rule_qn,
                        "an `ensures` conjunct was left UNDISCHARGED: the search \
                         neither derived nor refuted it, having delayed on a variable \
                         nothing bound or stopped at the depth limit. Bind what it \
                         waits on, or simplify the conjunct",
                    );
                }
            }
        }
    }

    // All conjuncts proved — discharge with a contract-derivation witness.
    let witness = make_sld_witness(kb, &contract_tree_hash(rule_qn));
    let wrote = set_proof_result(
        kb,
        rid,
        VerdictWrite::Discharged {
            witness,
            solver: "contract-derivation".to_string(),
        },
    );
    debug_assert!(
        wrote,
        "discharge_contract_proof: write-back failed for `{rule_qn}` ({rid:?})"
    );
    ProofVerdict::Discharged
}

/// A conjunct of a contract clause as the goal the proof runs: σ (each parameter ↦ its
/// skolem, `result` ↦ the body) substituted on the carrier the conjunct rides
/// (`substitute_ref_terms`, the typer's own `requires` seed walk), then the occurrence
/// the resolver folds its op-calls on ([`value_as_occurrence`]). A term conjunct takes
/// the term path of both, so its goal is the occurrence `materialize_from_handle` makes
/// of the substituted term, as before.
///
/// NOTHING IS LOWERED TO A TERM (WI-20261030-BXMPK). A conjunct went through
/// `value_to_term` when it rode an entity, and one with no term form emptied its whole
/// clause: a `requires` was not assumed, in silence, and an `ensures` was `Failed`.
/// MEASURED, no program reaches that: the loader carries every contract conjunct as a
/// term (14 over a `requires` and an `ensures` holding a lambda, with no effect, with
/// `Error` and with `Modify[c]`, whose `OperationInfo` is a value fact), so a lambda
/// there was its reflect term already, and each of those contracts discharged before
/// as now.
///
/// `None` for a conjunct that reads a term which is not its value (WI-20261109-5VM2G,
/// [`super::typing::clause_goal`]).
///
/// [`value_as_occurrence`]: super::node_occurrence::value_as_occurrence
fn contract_goal(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
    conj: &Value,
    sigma: &super::typing::CallSigma,
) -> Option<Value> {
    super::typing::clause_goal(
        kb,
        op_sym,
        conj,
        sigma,
        super::typing::ClauseReading::Proved,
    )
}

/// Write a `Failed(Unknown(reason))` verdict onto a contract `ProofRecord` and
/// return the matching [`ProofVerdict`] — conservative (a non-derivable contract
/// is Failed, never silently Discharged), in ONE place.
fn write_contract_failed(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    rule_qn: &str,
    reason: &str,
) -> ProofVerdict {
    let wrote = set_proof_result(
        kb,
        rid,
        VerdictWrite::FailedUnknown {
            reason: reason.to_string(),
        },
    );
    debug_assert!(
        wrote,
        "write_contract_failed: write-back failed for `{rule_qn}` ({rid:?})"
    );
    ProofVerdict::Failed {
        reason: reason.to_string(),
    }
}

// ── record readers ───────────────────────────────────────────────────

/// The discharge tier of a `ProofRecord`, read from its `strategy` field.
enum Tier {
    /// `by derivation` — discharged in-process by SLD.
    Derivation,
    /// `by <tool>` (z3, …) — Tier-B, deferred to the cli gate. Carries the
    /// tool name for the report.
    External(String),
    /// No `by` clause — `ProofStrategyOpen`.
    Open,
}

fn classify_tier(kb: &KnowledgeBase, named: &SmallVec<[(Symbol, TermId); 2]>) -> Tier {
    let strategy = match get_named_arg(kb, named, "strategy") {
        Some(t) => t,
        None => return Tier::Open,
    };
    match strategy_tool_name(kb, strategy) {
        Some(name) if name == "derivation" => Tier::Derivation,
        Some(name) => Tier::External(name),
        None => Tier::Open,
    }
}

/// The tool name of a strategy term: `ProofStrategyKind(name: <s>, ..)` → `s`;
/// `ProofStrategyOpen` (a nullary constructor, stored as `Term::Ref` — WI-511)
/// or any other shape → `None`.
fn strategy_tool_name(kb: &KnowledgeBase, strategy: TermId) -> Option<String> {
    let functor = term_functor_sym(kb, strategy)?;
    if kb.qualified_name_of(functor) == "anthill.realization.ProofStrategyOpen" {
        return None;
    }
    match kb.get_term(strategy) {
        Term::Fn { named_args, .. } => super::typing::get_named_string_arg(kb, named_args, "name"),
        _ => None,
    }
}

/// True if the record's `result` field is `ObligationStatus.Pending` (a nullary
/// constructor, stored as `Term::Ref` — WI-511).
fn result_is_pending(kb: &KnowledgeBase, named: &SmallVec<[(Symbol, TermId); 2]>) -> bool {
    match get_named_arg(kb, named, "result") {
        Some(t) => term_functor_sym(kb, t).is_some_and(|f| {
            kb.qualified_name_of(f) == "anthill.realization.ObligationStatus.Pending"
        }),
        None => false,
    }
}

/// True if the record's `witness` is a kernel-auto-registered shape
/// (ScopeAxiom / Specialization), which is discharged by construction.
fn is_auto_registered(kb: &KnowledgeBase, named: &SmallVec<[(Symbol, TermId); 2]>) -> bool {
    let witness = match get_named_arg(kb, named, "witness") {
        Some(t) => t,
        None => return false,
    };
    let functor = match term_functor_sym(kb, witness) {
        Some(f) => f,
        None => return false,
    };
    let short = kb
        .qualified_name_of(functor)
        .rsplit('.')
        .next()
        .unwrap_or("");
    short == "ScopeAxiom" || short == "Specialization"
}

/// The functor symbol of a term, reading both the `Fn` form and the bare `Ref`
/// form a nullary constructor canonicalises to (WI-511), plus an unresolved
/// `Ident`. The single funnel every functor read in this module routes through,
/// so a nullary constructor (`Pending`, `ProofStrategyOpen`) is never silently
/// skipped by a `Term::Fn`-only match.
fn term_functor_sym(kb: &KnowledgeBase, tid: TermId) -> Option<Symbol> {
    match kb.get_term(tid) {
        Term::Fn { functor, .. } | Term::Ref(functor) | Term::Ident(functor) => Some(*functor),
        _ => None,
    }
}
