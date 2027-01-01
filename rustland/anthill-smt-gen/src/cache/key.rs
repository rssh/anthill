//! Cache-key construction for proof caching. WI-096.
//!
//! See `docs/proposals/025.1-z3-tactic-dsl.md` §"Cache key" for the
//! key composition rationale and the two-layer transitive-dep
//! guarantee. Property pinned by `tests/cache_key_test.rs`: a body or
//! fact change at any depth in the transitively-consulted set MUST
//! invalidate the cache key — no silent stale hits.

use std::collections::BTreeSet;
use std::rc::Rc;

use anthill_core::intern::Symbol;
use anthill_core::kb::node_occurrence::{
    child_labels, for_each_child, for_each_pattern_child, Expr, NodeOccurrence, Pattern,
};
use anthill_core::kb::op_info::lookup_operation_info;
use anthill_core::kb::term::Var;
use anthill_core::kb::{KnowledgeBase, RuleId};
use anthill_core::persistence::print::TermPrinter;
use sha2::{Digest, Sha256};

// v2 (WI-246): rule bodies are hashed from their occurrence form
// (`rule_body_nodes`) rather than the term body — a different byte stream, so
// pre-WI-246 cached keys must not false-hit.
// v3: `walk_visited` changed its byte stream (a name's clauses label-first plus
// head-functor, loaded rules only, a visited operation's body).
// v4: what each referenced name declares is hashed (an entity's fields, an operation's
// parameters), and a node's labels, its number of children and its patterns.
pub const CACHE_FORMAT_VERSION: u32 = 4;

// ASCII control codes used as framing separators in the hash input
// stream. Naming makes the structure of `build_key` explicit.
const FIELD_SEP: u8 = 0x1e; // record separator (between top-level fields)
const ITEM_SEP: u8 = 0x1f; // unit separator (between items within a list)
const GROUP_SEP: u8 = 0x1d; // group separator (between dep-set entries)

/// WI-20261012-ZZ7PH — A DEPENDENCY THAT IS NO RULE. A proof under a `requires` is handed
/// the laws of the specs the requirement reaches, and it is handed them BECAUSE its scope
/// has the clause; neither is a rule the proof visits, so neither was in the set its
/// state is hashed over — a law weakened, or the clause removed, left the proof's record
/// reading as current and the lemma citable. Each is an entry of the visited set that no
/// qualified name can be (a name has no blank): [`visited_laws_of`] a spec,
/// [`visited_requires_of`] a scope. [`walk_visited`] hashes the first as the spec's laws
/// and the second as the scope's clauses, so the hash moves when either does.
///
/// Entries that existed hash as they did, so [`STATE_HASH_FORMAT_VERSION`] is not moved:
/// no record made before this holds one of these.
const LAWS_OF: &str = "laws of ";
const REQUIRES_OF: &str = "requires of ";

/// THE WHOLE PROGRAM, as a dependency: what a proof by DERIVATION visited. It runs operations
/// and resolves goals, and what those reach is not one rule's slice: a provider chosen by the
/// types, a spec's default, a refining spec, a const, a rule asked by its bare name, the order of
/// an operation's parameters. A z3 proof has a slice, what its document was written from; a
/// derivation has no document to say what it was read from.
///
/// [`walk_visited`] hashes it as the TEXT of every source loaded, the library's too, so no edit is
/// missed, and one that changes nothing (a comment) asks for the proof again, which costs a
/// resolution.
///
/// MEASURED 2026-12-29, when the entry was the rule's own name: `helper`'s body edited so that
/// `shines(?b: anthill.prelude.Int64) :- Light(level: ?b), ?b <=> helper(2)` is false, the record read as current and
/// `check --require-proofs` passed. With `=` in place of `<=>` it was caught, by accident: `=`
/// brought in, as facts, the equation the loader stored of every operation in the KB, until it
/// stopped storing them (`anthill-core`'s `operation_equation_test`). A walk of what the rule
/// reaches, to any depth, was written and reviewed first, and missed six more routes.
const PROGRAM: &str = "the loaded program";

/// The visited-set entry for the whole loaded program ([`PROGRAM`]).
pub fn visited_program() -> String {
    PROGRAM.to_string()
}

/// The visited-set entry for the laws of the spec named `spec_qn`.
pub fn visited_laws_of(spec_qn: &str) -> String {
    format!("{LAWS_OF}{spec_qn}")
}

/// The visited-set entry for the `requires` clauses of the scope named `scope_qn`.
pub fn visited_requires_of(scope_qn: &str) -> String {
    format!("{REQUIRES_OF}{scope_qn}")
}

/// Inputs to the cache key. Order of fields matches order of
/// concatenation; do not reorder without bumping `CACHE_FORMAT_VERSION`.
pub struct KeyInputs<'a> {
    pub emitted_smt_lib: &'a str,
    pub tactic_canon: &'a str,
    pub hint_qns: &'a [String],
    pub visited_rules: &'a BTreeSet<String>,
    pub stdlib_version: &'a str,
    pub z3_version: &'a str,
}

/// Build the cache key as a 64-char lowercase-hex sha256 digest.
pub fn build_key(kb: &KnowledgeBase, inputs: &KeyInputs<'_>) -> String {
    let mut h = Sha256::new();

    field(&mut h, b"smt:", inputs.emitted_smt_lib.as_bytes());
    field(&mut h, b"tactic:", inputs.tactic_canon.as_bytes());

    h.update(b"hints:");
    for qn in inputs.hint_qns {
        h.update(qn.as_bytes());
        h.update([ITEM_SEP]);
    }
    h.update([FIELD_SEP]);

    let (rule_dep, referenced_functors) = walk_visited(kb, inputs.visited_rules);
    field(&mut h, b"rule_deps:", rule_dep.as_bytes());

    let fact_dep = fact_dep_hash_from(kb, &referenced_functors);
    field(&mut h, b"fact_deps:", fact_dep.as_bytes());

    field(&mut h, b"stdlib:", inputs.stdlib_version.as_bytes());
    field(&mut h, b"z3:", inputs.z3_version.as_bytes());

    h.update(b"cfv:");
    h.update(CACHE_FORMAT_VERSION.to_le_bytes());

    hex::encode(h.finalize())
}

/// Format version for `state_hash`. Bumping this invalidates every
/// recorded `ProofRecord.state_hash` — do so on changes to the input
/// envelope (label strings, framing bytes, included fields).
///
/// v3: a visited name's clauses are its labeled rules and those it heads, only rules the load
/// produced are hashed, and a visited operation's body is (see `walk_visited`).
///
/// v4: so is what each referenced name declares (see `fact_dep_hash_from`), and a node's labels,
/// its number of children and its patterns. And a record of a derivation made before names the rule it proved where it now
/// names the program ([`PROGRAM`]): the move is what makes it stale.
pub const STATE_HASH_FORMAT_VERSION: u32 = 4;

/// Per-`ProofRecord` state hash (proposal 030 phase α.4): canonical
/// hash of the kb-state slice a discharge depended on. Composed of
/// the same `walk_visited` + `fact_dep_hash_from` content as
/// `build_key`, but **without** the SMT-document, tactic, hint,
/// stdlib, or solver-version envelope. Two proofs that consult the
/// same rules + facts produce the same state hash regardless of
/// which tactic discharged them.
///
/// Returned as a 64-char lowercase-hex sha256 digest.
pub fn state_hash(kb: &KnowledgeBase, visited: &BTreeSet<String>) -> String {
    let mut h = Sha256::new();
    let (rule_dep, referenced_functors) = walk_visited(kb, visited);
    field(&mut h, b"rule_deps:", rule_dep.as_bytes());
    let fact_dep = fact_dep_hash_from(kb, &referenced_functors);
    field(&mut h, b"fact_deps:", fact_dep.as_bytes());
    h.update(b"shfv:");
    h.update(STATE_HASH_FORMAT_VERSION.to_le_bytes());
    hex::encode(h.finalize())
}

fn field(h: &mut Sha256, label: &[u8], value: &[u8]) {
    h.update(label);
    h.update(value);
    h.update([FIELD_SEP]);
}

/// Walk every transitively-visited rule. Per visited QN: append the
/// rule's head term + body-atom occurrences to the rule-content hasher AND
/// collect every functor referenced by any body atom. Returns the rolled-up
/// rule hash and the referenced-functor set (consumed by `fact_dep_hash_from`).
///
/// A visited name's clauses are BOTH the rules labeled with it and the clauses
/// headed by it ([`visited_clauses`]). By functor alone, a LABELED rule —
/// `rule lemma: gte(?x, 3.0) :- …`, whose clause sits under `gte` — contributed
/// nothing, so editing a cited lemma left the hash of every proof that visited
/// it unchanged; by label alone (`clause_ids_of`), a name that is both a label
/// and a head functor would lose its unlabeled clauses, which the emitter
/// consumes by functor.
///
/// Only rules the load produced count ([`KnowledgeBase::is_loaded_rule`]).
/// What is asserted afterwards depends on what the process ran before this
/// walk — a defining rule the emitter synthesized for an operation a PREVIOUS
/// proof called (WI-669/687) sits under that operation's functor — so hashing
/// it made the result depend on dispatch order, and `anthill check`, which
/// hashes the KB as loaded, could never reproduce it. Such a rule is derived
/// from an operation's body, so a visited operation's BODY is hashed instead:
/// it is the source the rule was derived from, and it is there whether or
/// not anything has been synthesized from it yet.
///
/// One pass over `visited` does both the rule_dep_hash content walk and
/// the fact_dep_hash functor collection. Functor set is keyed by
/// `Symbol::to_bits()` (Symbol itself isn't Ord) — canonical sorted order
/// for hash stability. The BITS, not `Symbol::index()`: a constructor's type
/// face shares its slot but heads its own facts (WI-20260902-JB6RS), and
/// `fact_dep_hash_from` tags a face's group so the two never hash alike.
fn walk_visited(kb: &KnowledgeBase, visited: &BTreeSet<String>) -> (String, BTreeSet<u32>) {
    let mut h = Sha256::new();
    let mut referenced: BTreeSet<u32> = BTreeSet::new();
    let printer = TermPrinter::new(kb);

    for qn in visited {
        h.update(qn.as_bytes());
        h.update([ITEM_SEP]);
        // WI-20261012-ZZ7PH — what a proof under a requirement was handed and no rule
        // of its own names: the laws of a spec, and the `requires` clauses of a scope.
        if let Some(spec) = qn.strip_prefix(LAWS_OF) {
            if let Some(sym) = kb.try_resolve_symbol(spec) {
                for law in kb.spec_laws(sym) {
                    match &law.clause.head {
                        anthill_core::eval::Value::Term { id, .. } => {
                            h.update(printer.print_term(*id).as_bytes())
                        }
                        other => h.update(format!("{other:?}").as_bytes()),
                    }
                    h.update([ITEM_SEP]);
                    for atom in &law.clause.body_nodes {
                        hash_occurrence(kb, atom, &mut h, &mut referenced);
                        h.update([ITEM_SEP]);
                    }
                    h.update([FIELD_SEP]);
                }
            }
            h.update([GROUP_SEP]);
            continue;
        }
        if qn == PROGRAM {
            // By content, not by path or by the order the files were handed over.
            let texts: BTreeSet<String> = kb
                .source_texts()
                .map(|text| hex::encode(Sha256::digest(text.as_bytes())))
                .collect();
            for text in texts {
                h.update(text.as_bytes());
                h.update([ITEM_SEP]);
            }
            h.update([GROUP_SEP]);
            continue;
        }
        if let Some(scope) = qn.strip_prefix(REQUIRES_OF) {
            // A relation that cannot be read is hashed as that: it is not the relation
            // the proof was discharged against.
            match anthill_core::kb::load::requires_clauses_of(kb, &[scope]) {
                Ok(clauses) => {
                    for clause in clauses {
                        h.update(clause.spec_text.as_bytes());
                        h.update([ITEM_SEP]);
                    }
                }
                Err(unread) => h.update(unread.as_bytes()),
            }
            h.update([GROUP_SEP]);
            continue;
        }
        let Some(sym) = kb.try_resolve_symbol(qn) else {
            h.update([GROUP_SEP]);
            continue;
        };
        if let Some(body) = kb.op_body_node(sym) {
            referenced.insert(sym.to_bits());
            h.update(b"op-body:");
            hash_occurrence(kb, body, &mut h, &mut referenced);
            h.update([FIELD_SEP]);
        }
        for rid in visited_clauses(kb, sym) {
            // Head stays a hash-consed term (searched in the discrim tree).
            let head = kb.rule_head(rid);
            h.update(printer.print_term(head).as_bytes());
            h.update([ITEM_SEP]);
            // Body atoms are occurrences (WI-246). Hash their structure and
            // collect referenced functors in one walk.
            for atom in kb.rule_body_nodes(rid) {
                hash_occurrence(kb, atom, &mut h, &mut referenced);
                h.update([ITEM_SEP]);
            }
            h.update([FIELD_SEP]);
        }
        h.update([GROUP_SEP]);
    }
    (hex::encode(h.finalize()), referenced)
}

/// The loaded clauses a visited name stands for: its labeled rules (first, as
/// `using` fans out over them), then those headed by it that are not already
/// listed. Retracted rules are in neither index.
fn visited_clauses(kb: &KnowledgeBase, sym: Symbol) -> Vec<RuleId> {
    let mut ids = kb.clause_ids_of(sym);
    for rid in kb.rules_by_functor_iter(sym) {
        if !ids.contains(&rid) {
            ids.push(rid);
        }
    }
    ids.retain(|&r| kb.is_loaded_rule(r));
    ids
}

/// The loaded facts of each referenced functor, and what it declares: an entity's fields, an
/// operation's parameters, with their types, in the order written, by which a positional
/// construction, pattern or call gives them.
fn fact_dep_hash_from(kb: &KnowledgeBase, referenced: &BTreeSet<u32>) -> String {
    let mut h = Sha256::new();
    let printer = TermPrinter::new(kb);
    for &raw in referenced {
        // The whole symbol, face included (WI-20260902-JB6RS): a type face heads its
        // own facts, and a masked slot would read the constructor's instead.
        let functor = Symbol::from_bits(raw);
        h.update(kb.qualified_name_of(functor).as_bytes());
        if functor.is_type_face() {
            h.update(b"[]");
        }
        h.update([ITEM_SEP]);
        let params = lookup_operation_info(kb, functor).map(|op| op.params);
        let declared = kb.entity_field_types(functor).or(params.as_deref());
        for (name, ty) in declared.unwrap_or_default() {
            leaf_sym(kb, b"decl", *name, &mut h);
            h.update(printer.print_value(ty).as_bytes());
            h.update([ITEM_SEP]);
        }
        for rid in kb.rules_by_functor_iter(functor) {
            if !kb.is_fact(rid) || !kb.is_loaded_rule(rid) {
                continue;
            }
            let head = kb.rule_head(rid);
            h.update(printer.print_term(head).as_bytes());
            h.update([ITEM_SEP]);
        }
        h.update([GROUP_SEP]);
    }
    hex::encode(h.finalize())
}

/// Feed a rule-body-atom occurrence's structure into the rule-content hasher
/// and collect every functor it references — the occurrence twin of the former
/// term-based `collect_functors` (WI-246). Total over `Expr` (a conditional
/// rule's body element may be an `If` / `Let` / `Match` / requirement form, not
/// just an `Apply`): every node contributes a discriminant tag plus its
/// identifying content, and Fn-shaped nodes also contribute their functor to
/// the referenced set (which drives `fact_dep_hash_from`). A node's children are framed by
/// their number and each by its label ([`child_labels`]): `f(a: 1, b: 2)` is not
/// `f(b: 1, a: 2)`. The byte stream is for cache invalidation only — stable + sensitive, not a
/// human rendering.
fn hash_occurrence(
    kb: &KnowledgeBase,
    occ: &NodeOccurrence,
    h: &mut Sha256,
    out: &mut BTreeSet<u32>,
) {
    if let Some(pattern) = occ.as_pattern() {
        hash_pattern(kb, pattern, h, out);
        for_each_pattern_child(occ, |child| hash_occurrence(kb, child, h, out));
        return;
    }
    let Some(expr) = occ.as_expr() else {
        // A written type: what it decides of a call is in the elaborated call.
        h.update(b"#");
        return;
    };
    match expr {
        // Fn-shaped: tag + functor QN, and contribute the functor.
        Expr::Apply { functor, .. } => fn_node(kb, b"A", *functor, h, out),
        Expr::ApplyWithin { functor, .. } => fn_node(kb, b"AW", *functor, h, out),
        Expr::Constructor { name, .. } => fn_node(kb, b"C", *name, h, out),
        Expr::ConstructorWithin { name, .. } => fn_node(kb, b"CW", *name, h, out),
        Expr::Instantiation { name, .. } => fn_node(kb, b"I", *name, h, out),
        Expr::Dictionary { impl_sort, .. } => fn_node(kb, b"CR", *impl_sort, h, out),
        // Proposal 055 — a nominal type value. CONTRIBUTES its head, like the other
        // Fn-shaped nodes: the applied form used to arrive here as an `Expr::Apply`
        // whose functor was the sort, so it already fed `out`, and a sort CAN head
        // facts (an instance claim is one). Keeping the contribution keeps cache
        // invalidation at least as eager as it was — the safe direction, since the
        // other one is a stale key. Its own tag, so a type value and a call to a
        // same-named operation cannot hash alike.
        Expr::TypeValue { head, .. } => fn_node(kb, b"TV", *head, h, out),
        // Member/leaf symbols (not functors — don't feed `out`).
        Expr::DotApply { name, .. } => leaf_sym(kb, b"D", *name, h),
        Expr::VarRef { name } => leaf_sym(kb, b"VR", *name, h),
        Expr::Ref(s) => leaf_sym(kb, b"r", *s, h),
        Expr::Ident(s) => leaf_sym(kb, b"i", *s, h),
        Expr::Var(Var::DeBruijn(idx)) => {
            h.update(b"v");
            h.update(idx.to_le_bytes());
        }
        Expr::Var(other) => {
            h.update(b"v?");
            h.update(format!("{other:?}").as_bytes());
        }
        Expr::Const(lit) => {
            h.update(b"k");
            h.update(format!("{lit:?}").as_bytes());
        }
        // WI-714: a macro-spliced pre-built value — hash its debug form (leaf).
        Expr::Spliced(v) => {
            h.update(b"sp");
            h.update(format!("{v:?}").as_bytes());
        }
        Expr::RequirementAtSort { slot, .. } => {
            h.update(b"R");
            h.update(slot.to_le_bytes());
        }
        // Child-bearing control-flow / collection forms: a discriminant tag is
        // enough — the children are hashed by the recursion below.
        Expr::HoApply { .. } => h.update(b"H"),
        Expr::HoApplyWithin { .. } => h.update(b"HW"),
        Expr::Match { .. } => h.update(b"M"),
        Expr::If { .. } => h.update(b"F"),
        Expr::Let { .. } => h.update(b"L"),
        Expr::Lambda { .. } | Expr::LambdaWithin { .. } => h.update(b"Lam"),
        // WI-538: in-body proof — tag only; the `conclude` goal + body
        // children are hashed by the `for_each_child` recursion below.
        Expr::Proof { .. } => h.update(b"Pf"),
        Expr::ListLit(_) => h.update(b"["),
        Expr::SetLit(_) => h.update(b"{"),
        Expr::TupleLit { .. } => h.update(b"("),
        Expr::Bottom => h.update(b"_"),
    }
    h.update([ITEM_SEP]);
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
    for_each_child(expr, |child| children.push(Rc::clone(child)));
    h.update((children.len() as u64).to_le_bytes());
    for (label, child) in child_labels(kb, expr, children.len()).iter().zip(&children) {
        h.update(label.as_bytes());
        h.update([ITEM_SEP]);
        hash_occurrence(kb, child, h, out);
    }
}

/// What a pattern matches and binds, its sub-patterns apart ([`for_each_pattern_child`]).
fn hash_pattern(kb: &KnowledgeBase, pattern: &Pattern, h: &mut Sha256, out: &mut BTreeSet<u32>) {
    let labels: Vec<Symbol> = match pattern {
        Pattern::Var { name } => {
            leaf_sym(kb, b"pV", *name, h);
            Vec::new()
        }
        Pattern::Wildcard => {
            h.update(b"p_");
            Vec::new()
        }
        Pattern::Literal { value } => {
            h.update(b"pk");
            h.update(format!("{value:?}").as_bytes());
            Vec::new()
        }
        Pattern::Constructor {
            name,
            pos_args,
            named_args,
        } => {
            fn_node(kb, b"pC", *name, h, out);
            h.update((pos_args.len() as u64).to_le_bytes());
            named_args.iter().map(|(label, _)| *label).collect()
        }
        Pattern::Tuple { positional, labels } => {
            h.update(b"pT");
            h.update((positional.len() as u64).to_le_bytes());
            labels.clone()
        }
    };
    for label in labels {
        leaf_sym(kb, b":", label, h);
    }
    h.update([ITEM_SEP]);
}

fn fn_node(
    kb: &KnowledgeBase,
    tag: &[u8],
    functor: Symbol,
    h: &mut Sha256,
    out: &mut BTreeSet<u32>,
) {
    h.update(tag);
    h.update(kb.qualified_name_of(functor).as_bytes());
    out.insert(functor.to_bits());
}

fn leaf_sym(kb: &KnowledgeBase, tag: &[u8], sym: Symbol, h: &mut Sha256) {
    h.update(tag);
    h.update(kb.local_name_of(sym).as_bytes());
}
