//! Effect rows: WI-307 row unification and subtyping, and WI-067 guarded-effect
//! discharge at a call site (preconditions, guarded atoms).

use super::*;

// ── WI-307 v1a row unification ──────────────────────────────────────────

/// WI-493: THE single bare-vs-wrapped effect-row tolerance. An `effects_rows(<EE>)`
/// wrapper unwraps to its bare inner `EffectExpression` `<EE>`; anything else is
/// `None`. A row tail / row value can be bound to EITHER a bare EffectExpression
/// (the canonical [`bind_row_tail`] shape, and a `provides … E = {}` fact's bare
/// binding) OR a WRAPPED `effects_rows(…)` (a written `E = {…}` row, or a provided
/// `E` row bound whole onto the tail var across unify / subtype / provider
/// admissibility). The two row-binding sources disagree on shape, so every
/// row-tail walker routes its unwrap through THIS one helper — so a new row
/// consumer cannot drift into mis-decomposing a wrapped tail (WI-493 consolidates
/// what WI-278 first patched inline in `decompose_effect_row`). Matched on the
/// qualified `EffectsRows` functor symbol, never the short name.
pub(super) fn effects_rows_inner<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Value> {
    let er = kb.try_resolve_symbol("anthill.prelude.TypeExtractor.EffectsRows")?;
    match v.head(kb) {
        ViewHead::Functor {
            functor: f, ..
        } if f == er => view_child_value(kb, v, "effects_expr"),
        _ => None,
    }
}

/// The atoms of the row `v` — `effects_rows(…)` as written, under no substitution: its
/// present labels, its absent ones, and whether it is open at a tail anywhere. `None` for a
/// value that is no row or holds an atom of another kind. Read without minting a symbol,
/// for a reader that has the KB shared ([`decompose_effect_row_raw`] is the one for a row
/// read under a substitution).
pub(super) fn row_atoms<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<RowAtoms> {
    fn walk(kb: &KnowledgeBase, expr: &Value, atoms: &mut RowAtoms) -> Option<()> {
        match kb.effect_ctor_of(expr)? {
            EffectCtor::EmptyRow => {}
            EffectCtor::Open => atoms.open = true,
            EffectCtor::Present | EffectCtor::Guarded => {
                atoms.present.push(view_child_value(kb, expr, "label")?)
            }
            EffectCtor::Absent => atoms.absent.push(view_child_value(kb, expr, "label")?),
            EffectCtor::Merge => {
                walk(kb, &view_child_value(kb, expr, "left")?, atoms)?;
                walk(kb, &view_child_value(kb, expr, "right")?, atoms)?;
            }
        }
        Some(())
    }
    let mut atoms = RowAtoms::default();
    walk(kb, &effects_rows_inner(kb, v)?, &mut atoms)?;
    Some(atoms)
}

/// A row's atoms as [`row_atoms`] reads them.
#[derive(Default)]
pub(super) struct RowAtoms {
    pub(super) present: Vec<Value>,
    pub(super) absent: Vec<Value>,
    /// Open at a tail anywhere.
    pub(super) open: bool,
}

/// Decompose an arrow.effects field (`effects_rows(EffectExpression)` Type)
/// into (present_labels, open_tail, absent_labels) by structurally walking
/// the EffectExpression algebra through the current substitution.
///
/// Walks substitution at every node — if a row-tail `open(?ρ)` has been
/// bound to a concrete EffectExpression (merge chain etc.) by a prior row
/// unification, the walk recurses into the bound value. So a row that was
/// just `open(?ρ)` becomes its full decomposed shape once ?ρ is resolved.
///
/// `absent_labels` (the `-e` lacks-constraint slot) is consumed by
/// [`unify_effect_rows`] / [`subtype_effect_rows`] (WI-328): each side's
/// absents are registered as `lacks` constraints on that side's tail var
/// (`Substitution::add_lacks`) before the tail-binding step. A within-row
/// `present`/`absent` clash on the same label is rejected here (see the
/// end of the function).
///
/// **WI-339 F13** — returns `None` on **malformed input**:
/// - a second row-tail `Var` encountered after one was already recorded
///   (e.g. `merge(open(?ρ_1), open(?ρ_2))` — semantically nonsensical;
///   pre-WI-339 we kept the first and dropped subsequent ones silently);
/// - an unexpected functor inside the EffectExpression algebra (not
///   `empty_row` / `present` / `absent` / `open` / `merge`);
/// - an unexpected term shape (not `Term::Var` or `Term::Fn`).
///
/// Per `CLAUDE.md` *avoid fallbacks, know about errors early* — callers
/// translate `None` into a sub/unify rejection rather than proceeding
/// on incomplete decomposition. The well-formed inputs the typer
/// produces today never trip this; the hard-reject closes the door on
/// external producers (loader bugs, hand-built test terms) leaking
/// silent miscompares.
///
/// The raw effect-row decomposition: present labels, row tails, absent labels —
/// WITHOUT the self-contradiction (`{e, -e}`) filter. Returns `None` only for a
/// genuinely malformed row (unknown functor). WI-705:
/// [`check_signature_self_contradiction`] needs the raw present/absent so it can
/// REJECT a signature row a row-param instantiation makes uninhabitable
/// (violates its own `-X` lacks-constraint — `{Outside, -Outside}`) with a targeted
/// diagnostic, instead of the silent `None` the filter turns it into. (WI-700 first
/// introduced this split for `validate_callback_effect_row`; WI-705 hoisted the
/// reject to signature altitude and that caller reverted to the filtered wrapper.)
/// The filtering [`decompose_effect_row`] wrapper preserves prior behavior for its
/// ~10 subtype/unify/merge callers.
/// Proposal 077 S3b.6b++ — an effect row as its `SortDomain` provider reads it
/// ([`effect_row_of`]).
pub(crate) enum EffectRow {
    /// A CLOSED row's labels, each a type, in the row's canonical order. Its provider holds one
    /// provider per label under the row's head ([`effects_rows_sym`]) — `{}`'s none — as its
    /// `TypeValue` holds one per label (`synth`'s `row_type_value_instance`).
    Closed(Vec<Value>),
    /// A row that is ONE ROW VARIABLE and nothing else — `@ E` over a sort's effect-row
    /// parameter `E` (`Delay`'s `thunk: () -> T @ E`): it is that variable, whose provider is
    /// the parameter's, as any parameter's is.
    Tail(TermId),
    /// Any other row with a tail or a lacks label (`{Error | E}`): it names no one type, and has
    /// no provider.
    Open,
}

/// [`EffectRow`] for the type `ty`; `None` where it is no effect row.
pub(crate) fn effect_row_of(kb: &mut KnowledgeBase, ty: &impl TermView) -> Option<EffectRow> {
    if !matches!(type_head(kb, ty), TypeHead::EffectsRows) {
        return None;
    }
    Some(match decompose_effect_row_raw(kb, &Substitution::new(), ty) {
        Some((present, tails, absent)) if tails.is_empty() && absent.is_empty() => EffectRow::Closed(present),
        Some((present, tails, absent)) if present.is_empty() && absent.is_empty() && tails.len() == 1 => {
            EffectRow::Tail(tails[0])
        }
        _ => EffectRow::Open,
    })
}

/// Proposal 077 S3b.6b++ — does the effect `label`, written in a closed row, leave a parameter of
/// its own unwritten — `Error` in `{Error}`, its payload open? Such a row has no `SortDomain`
/// provider, as it had no `TypeValue`, and a column there keeps its guard alone (decided with the
/// user 2026-12-13, "Yes, derive them": "A row whose effect leaves its payload open (`{Error}`)
/// has none"). Every builder of a row's provider asks it (`sort_domain_route`,
/// `domain_dictionary_over`, `bound_is_fillable`, `fill_derive::field_fillable`), as the provider
/// search does by finding none at the bare `Error`.
pub(crate) fn effect_leaves_a_parameter_open(kb: &mut KnowledgeBase, label: &Value) -> bool {
    let head = match label.head(kb) {
        ViewHead::Functor { functor, .. } => functor,
        ViewHead::Ident(s) => s,
        _ => return false,
    };
    if kb.domain_answer(head) != Some(crate::kb::DomainAnswer::Search(crate::kb::SearchAnswer::Effect)) {
        return false;
    }
    // An effect's provider is the search's own, laid out with the same conditions under both
    // specs of a domain (`fill_derive::compute_domain_layout`).
    let Some(layout) = crate::kb::fill_derive::domain_layout(kb, head, crate::kb::fill_derive::DomainMember::Check) else {
        return false;
    };
    layout
        .conditions
        .iter()
        .any(|&j| crate::kb::fill_derive::condition_arg(kb, label, &layout.params[j]).is_none())
}

/// The head an effect row's `SortDomain` provider names, `TypeExtractor.EffectsRows`, the
/// structural form's own: a row is no sort, and has no domain of its own
/// (`KnowledgeBase::domain_answer`). `None` in a KB that never loaded the prelude.
pub(crate) fn effects_rows_sym(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol("anthill.prelude.TypeExtractor.EffectsRows")
}

pub(super) fn decompose_effect_row_raw(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    effects: &impl TermView,
) -> Option<(Vec<Value>, Vec<TermId>, Vec<Value>)> {
    // WI-342 P4-B (B2): carrier-agnostic walk over the `EffectExpression`
    // algebra via [`TermView`], so a `Value`-carried (denoted-bearing) row
    // decomposes by the same code as a hash-consed `TermId` row. Field-name
    // symbols are interned up front (idempotent; the view's `effect_expr_named`
    // resolves the same names via `lookup_symbol`) so the rest of the walk is
    // read-only. Labels surface as owned `Value`s; the tail materializes to a
    // hash-consed `TermId` Var (row tails are always plain logic vars).
    let label_key = kb.intern("label");
    let tail_key = kb.intern("tail");
    let left_key = kb.intern("left");
    let right_key = kb.intern("right");

    let walked = walk_view(kb, subst, effects);
    // WI-493: unwrap the `effects_rows(…)` wrapper via the single shared tolerance
    // (matched by qualified symbol, so a same-short-named functor elsewhere is not
    // mistaken for the prelude `Type.effects_rows`).
    let expr: Value = if let Some(e) = effects_rows_inner(kb, &walked) {
        e
    } else if value_is_bare_effect_expr(kb, &walked) {
        // WI-441: a BARE EffectExpression node (`open(?ρ)` — a row var's
        // BINDING shape from `bind_row_tail`; a `merge(…)` a bound row var
        // walked to) is the row's inner expression itself.
        walked.clone()
    } else {
        // Not an effects_rows wrapper — a bare row Var is itself an open-tail
        // row (mostly partial arrows in tests).
        if let Some(t) = row_tail_termid(kb, &walked) {
            return Some((Vec::new(), vec![t], Vec::new()));
        }
        return type_read_as_a_row(kb, &walked);
    };

    let mut present: Vec<Value> = Vec::new();
    let mut absent: Vec<Value> = Vec::new();
    let mut tails: Vec<TermId> = Vec::new();
    let mut stack: Vec<Value> = vec![expr];
    while let Some(node_raw) = stack.pop() {
        let node = walk_value_to_resolved(kb, subst, node_raw);

        // Unbound Var directly inside the algebra — a row-tail (any flavor;
        // a `TermId`-carried Rigid/DeBruijn is preserved as before).
        if let Some(node_tail) = row_tail_termid(kb, &node) {
            // WI-441 (supersedes the WI-339 F13 two-tail reject): MULTIPLE
            // distinct row tails are a legitimate row UNION — the merge of
            // two row variables (`{E, EffP}`, the lazy combinators' result
            // row). Collected deduped; the unify/subtype arms decide what
            // they can soundly do with a multi-tail row.
            if !tails.contains(&node_tail) {
                tails.push(node_tail);
            }
            continue;
        }

        // WI-278/WI-493: a row-tail (or merge child) may have been bound to a
        // WRAPPED row — `effects_rows(…)` — rather than a bare EffectExpression
        // (the two row-binding sources disagree on shape: a `provides … E = {}`
        // fact binds bare, while a written / provided `E` row binds the wrapper
        // whole onto the tail var across unify / subtype / provider admissibility).
        // Unwrap it mid-walk via the SINGLE shared tolerance so a wrapped tail
        // decomposes identically to a bare one. A MALFORMED wrapper (no
        // `effects_expr` child, never produced by `make_effects_rows_*`) returns
        // `None` here, falls through, and the `_` arm below hard-rejects it as an
        // unknown functor (WI-339 F13) — loud, not a silent drop.
        if let Some(inner) = effects_rows_inner(kb, &node) {
            stack.push(inner);
            continue;
        }

        // WI-339 F13: anything that is no constructor of the algebra — hard reject.
        let Some(ctor) = kb.effect_ctor_of(&node) else {
            return None;
        };
        match ctor {
            EffectCtor::EmptyRow => {}
            EffectCtor::Present => {
                if let Some(l) = named_child_value(kb, &node, label_key) {
                    // An instance member's row whose carrier σ fixes is the row the
                    // provisions say ([`read_instance_member`]) — read here, or by a walk
                    // before, which leaves the row where the label stood — and its labels
                    // are this row's.
                    let l = read_instance_member(kb, subst, &l).unwrap_or(l);
                    if effects_rows_inner(kb, &l).is_some() || value_is_bare_effect_expr(kb, &l) {
                        stack.push(l);
                    } else {
                        present.push(l);
                    }
                }
            }
            // WI-478 (proposal 048): a `guarded(label, guard)` atom is
            // CONSERVATIVELY PRESENT here — discharge (refuting the guard to drop
            // the label) is WI-067, out of phase 1's scope. So it contributes its
            // label exactly like `present`, ignoring the `guard` child. This keeps
            // the row a sound over-approximation until discharge lands.
            EffectCtor::Guarded => {
                if let Some(l) = named_child_value(kb, &node, label_key) {
                    present.push(l);
                }
            }
            EffectCtor::Absent => {
                if let Some(l) = named_child_value(kb, &node, label_key) {
                    absent.push(l);
                }
            }
            EffectCtor::Open => {
                if let Some(t) = named_child_value(kb, &node, tail_key) {
                    // Re-walk through the open-tail: a bound row variable
                    // resolves to a concrete EffectExpression here.
                    stack.push(t);
                }
            }
            EffectCtor::Merge => {
                if let Some(r) = named_child_value(kb, &node, right_key) {
                    stack.push(r);
                }
                if let Some(l) = named_child_value(kb, &node, left_key) {
                    stack.push(l);
                }
            }
        }
    }

    Some((present, tails, absent))
}

/// WI-700 / WI-328 (piece d / proposal §7.2): the first PRESENT label of a row that
/// is ALSO ABSENT (`{e, -e}`) — the self-contradictory, uninhabitable shape. Two
/// callers share this so the detection cannot drift: the filtering
/// [`decompose_effect_row`] tests `.is_some()` (drops the malformed row to `None`);
/// [`validate_callback_effect_row`] binds the returned label for its lacks-violation
/// diagnostic (an explicit instantiation that violates its own `-X` lacks-constraint).
///
/// The per-pair verdict is [`label_violates_absence`], which is DIRECTIONAL and wider
/// than equality — see there.
///
/// The absences are read through [`lacked_parts`] (WI-20260929-0RP29): one over a ROW VARIABLE
/// bound since denies the labels of the row it was bound to, so `{Error[Foo], -R}` at `R =
/// {Error[Foo]}` is `{e, -e}` too. Read as written, a `-R` equalled no label, and a row whose
/// `R` a LATER argument bound to a label it presents passed every check — the verdict turned
/// on the order of the arguments (MEASURED).
pub(super) fn row_self_contradiction<'a>(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    present: &'a [Value],
    absent: &[Value],
) -> Option<&'a Value> {
    if absent.is_empty() {
        return None;
    }
    let (lacked, _) = lacked_parts(kb, subst, absent);
    present.iter().find(|p| {
        lacked
            .iter()
            .any(|a| label_violates_absence(kb, subst, p, a))
    })
}

/// WI-20260825-CBRSW — render ONE effect-row atom the way it is WRITTEN.
///
/// THE RULE IS UNCHANGED AND THE OWNER MOVED. An absence is the term `absent(label: K)`
/// and a diagnostic must show the `-K` the author wrote, not internal row syntax;
/// presence renders bare, its default written form; a guarded atom shows its label,
/// since its guard is a rule body this has no reader for. That was implemented HERE
/// because [`type_display_name_value`] printed `absent[label = K]`. WI-20260904-B1KFS
/// merged the display onto one `TermView` walk and put these three renderings on the
/// ATOM (`effect_expression_display`), where every carrier and every position reads them
/// — so this function is now the display, and repeating the arms would print `--K`.
///
/// `label_key` is the caller's already-interned `"label"` — the same shape
/// [`peel_effect_atom`] takes, and for the same reason: interning needs `&mut`, and every
/// caller here holds a row it is about to walk element by element. Unused since the arms
/// moved; kept so the callers' shape does not churn.
pub(super) fn effect_atom_display(kb: &KnowledgeBase, v: &Value, _label_key: Symbol) -> String {
    // WI-20260904-B1KFS — THE WHOLE OF THIS IS NOW THE DISPLAY. The two arms it used to
    // carry — unwrap a `present` to its label, and prefix an `absent`'s label with `-` —
    // were a caller-side repair for a renderer that printed `present[label = External]`.
    // `effect_expression_display` renders both, so keeping them here would print `--X`
    // for an absence. The parameter stays for the callers that intern the key.
    type_display_name_value(kb, v)
}

/// WI-20260825-CBRSW (proposal 064) — does a PRESENT label violate an ABSENT one?
///
/// EQUALITY, PLUS ONE LABEL'S ENTAILMENT. Every caller had equality before this ticket
/// and every label but `Permission` still has exactly that; the extra arm is
/// [`permission_entails`], and it is deliberately not a general rule about lacks
/// constraints. Widening it to one was tried and is WRONG — see that function's
/// "WHY NOT GENERAL", which records the two programs that measured it.
///
/// Directional: `violates(present, absent)` is not `violates(absent, present)`.
pub(super) fn label_violates_absence(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    present: &Value,
    absent: &Value,
) -> bool {
    // Resolve ONCE and share. This is [`resolved_labels_equal`]'s body with the walk
    // hoisted, not a second opinion about what equality is — the verdict is still
    // `views_structurally_equal` — and the hoist is what keeps the NON-equal path (the
    // common one once a row carries a `-X` at all) from walking both sides twice.
    let p = walk_value_to_resolved(kb, subst, present.clone());
    let a = walk_value_to_resolved(kb, subst, absent.clone());
    // Carrier-aware equality first (WI-486): the common case, and — outside
    // `Permission` — the whole of the verdict, exactly as before this ticket.
    if views_structurally_equal(kb, &p, &a) {
        return true;
    }
    // A denied `Error` label denies what a boundary at its payload catches, as a declared one
    // admits it.
    if error_label_admits(kb, subst, &a, &p) {
        return true;
    }
    permission_entails(kb, subst, &p, &a)
}

/// WI-20260825-CBRSW — does performing `present` ENTAIL performing `absent`, for the one
/// label whose entailment proposal 064 defines?
///
/// `-Permission[Y]` forbids `Permission[X]` for every `X <: Y`, because an `X`
/// capability IS a `Y` capability. So the verdict compares the CAPABILITY ARGUMENTS,
/// `X <: Y`, and both labels must head at `anthill.prelude.Permission` for it to run at
/// all.
///
/// WHAT IT BUYS, and it is not hypothetical — MEASURED loading clean before this
/// function existed: a row carrying `-Permission[Model]` while acquiring
/// `Permission[GptModel]` (with `GptModel <: Model`). That is the privilege escalation
/// 064 names, and closing it is the whole reason `-Permission[Model]` is worth writing.
/// `permission_denial_is_not_evaded_by_a_sub_capability` is that program.
///
/// WHY NOT GENERAL, which is the part worth reading. The first cut asked
/// `types_compatible(absent, present)` for EVERY label — "the denied effect is subsumed
/// by the one actually present" — on the reasoning that 064's negative form should fall
/// out of the ordinary effect order. It does not, and TWO measured programs say so:
///
///   * `-Color` beside a supplied `Red` (with `Red provides Color`) LOADED CLEAN under
///     it. Performing `Red` plainly entails performing a `Color`, so the general rule
///     was not even catching the general case — its direction is the one `Permission`
///     needs, and `Permission` alone.
///   * `-Red` beside a supplied `Color` was newly REFUSED. That program loaded clean
///     before and should: performing some `Color` does not entail performing `Red`.
///
/// The reason is that ENTAILMENT and SUBSUMPTION run OPPOSITE ways for `Permission` and
/// the same way for an ordinary nominal label. `Permission` is declared CONTRAVARIANT
/// (a permission is a demand, and demands weaken as their subject widens), so
/// `Permission[Model] <: Permission[GptModel]` — while entailment runs COVARIANTLY in
/// the capability, since acquiring the sub-capability acquires the super. No single
/// reading of the subsumption order gives both families, which is why this compares the
/// ARGUMENTS directly rather than the labels. What a lacks constraint should mean for an
/// ordinary label under subtyping is a real question and is LEFT OPEN: it predates this
/// ticket (the `-Color`/`Red` program loads clean before and after), it is about every
/// label rather than this one, and no population in the tree exercises it.
///
/// THE ABSENT SIDE'S ARGUMENT DECIDES THE DEGENERATE CASES, and they are not symmetric:
///
///   * ABSENT with no argument — a bare `-Permission` — is the GENERAL DENIAL, *acquires
///     no authority whatsoever*, and forbids every capability at once. This is 064's
///     open question 1, and the answer is that the general denial needs no variable in a
///     lacks-constraint: it assumes neither a capability order nor a root.
///   * PRESENT with no argument names no capability, so nothing is decided and nothing
///     is refused — the conservative direction, and the one that cannot turn a loading
///     program into a refusal.
///   * Either side PARAMETRIC (`-Permission[?]`, a row parameter, an opened `Rho`) is
///     undecided for the same reason the override leg's effects-⊆ gate withholds there:
///     `types_compatible` would BIND the variable and report a contradiction the row
///     does not have. This is what leaves `-Permission[?]` inert — a trap, pinned and
///     documented as one by `a_variable_argument_in_a_lacks_constraint_constrains_
///     nothing`, with bare `-Permission` as the working spelling.
///
/// The probe substitution is a CLONE and is discarded: this is a test, not a commitment,
/// and both callers go on to make independent decisions.
fn permission_entails(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    present: &Value,
    absent: &Value,
) -> bool {
    // Head both labels FIRST — the cheap reject, and the common one, since most rows
    // carrying a `-X` at all carry no `Permission`.
    let head = |kb: &KnowledgeBase, v: &Value| match type_head(kb, v) {
        TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => {
            Some(kb.canonical_sort_sym(s))
        }
        _ => None,
    };
    let (Some(p_base), Some(a_base)) = (head(kb, present), head(kb, absent)) else {
        return false;
    };
    if p_base != a_base {
        return false;
    }
    let Some(perm) = kb.try_resolve_symbol("anthill.prelude.Permission") else {
        // No prelude `Permission` — nothing in this KB can name the label.
        return false;
    };
    if p_base != kb.canonical_sort_sym(perm) {
        return false;
    }
    // The capability slot, read from `Permission`'s DECLARATION rather than spelled `"T"`
    // here, so renaming it in permission.anthill moves both ends together — the same
    // discipline `check_effect_registration` keeps for `Effect`'s.
    let Some(param) = kb.type_params_of_sort(perm).first().cloned() else {
        return false;
    };
    let arg = |kb: &KnowledgeBase, v: &Value| extract_type_param(kb, v, &param);
    // A bare `-Permission` denies every capability; see the doc comment.
    let Some(a_arg) = arg(kb, absent) else {
        return true;
    };
    // A bare present `Permission` names none, so nothing is decided.
    let Some(p_arg) = arg(kb, present) else {
        return false;
    };
    if view_contains_type_param(kb, &p_arg) || view_contains_type_param(kb, &a_arg) {
        return false;
    }
    let mut probe = subst.clone();
    // The capability a spec names is every provider's: `-Permission[Llm]` forbids
    // `Permission[LiveLlm]` where `LiveLlm provides Llm`. A provision relates two
    // capabilities though it does not make a `LiveLlm` an `Llm`.
    spec_as_its_providers(kb, |kb| types_compatible(kb, &mut probe, &p_arg, &a_arg))
}

/// WI-20261124-H31PJ — a type that is no row, read where a row is compared
/// ([`decompose_effect_row_raw`]): one registered effect is its one-label row (`Error[T =
/// String]` is `{Error[T = String]}`, kernel-language §5.5), and a declared sort that is no
/// effect, an arrow and a tuple are no row at all (`None`, which the comparison refuses).
///
/// They were read as the EMPTY row, so a type compared with a row matched every row the empty
/// one is under: `g(5, bx)` over `g[X](a: X, b: Box[V = X])` with `bx: Box[V = {}]` — or `{Error[T
/// = String]}` — loaded, `5` accepted at `X = {}`, and so did `f(some(5))` at `f(o: Option[T =
/// {}])`. A row standing at a type parameter is lawful (§5.2), so the hole was reachable from
/// any program. What this cannot tell — a type parameter's name, an alias, the bottom type, a
/// projection, a value in a type — keeps that reading.
fn type_read_as_a_row(kb: &mut KnowledgeBase, ty: &Value) -> Option<(Vec<Value>, Vec<TermId>, Vec<Value>)> {
    let empty = Some((Vec::new(), Vec::new(), Vec::new()));
    match type_head(kb, ty) {
        TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => {
            if is_registered_effect_kind(kb, s) {
                Some((vec![ty.clone()], Vec::new(), Vec::new()))
            } else if is_sort_param_symbol(kb, s) || resolve_sort_alias(kb, s).is_some() || kb.sort_kind(s).is_none() {
                empty
            } else {
                None
            }
        }
        TypeHead::Arrow | TypeHead::NamedTuple => None,
        _ => empty,
    }
}

/// The self-contradiction-filtering decomposition used by the row subtype / unify
/// / merge callers: a row presenting AND absenting the same label (`{e, -e}`, the
/// WI-328 piece-d malformed shape) yields `None` — as does a genuinely malformed
/// row.
pub(super) fn decompose_effect_row(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    effects: &impl TermView,
) -> Option<(Vec<Value>, Vec<TermId>, Vec<Value>)> {
    let (present, tails, absent) = decompose_effect_row_raw(kb, subst, effects)?;
    if row_self_contradiction(kb, subst, &present, &absent).is_some()
        || row_holds_a_variable_it_lacks(kb, subst, &tails, &absent).is_some()
    {
        return None;
    }
    Some((present, tails, absent))
}

/// Do the rows `x` and `y` correspond piece by piece — as many present labels, absences and
/// tails on each side, and each of `x`'s meeting one of `y`'s (`meets`)? Order-insensitive, and
/// it binds nothing: both rows are read under an empty σ, where [`pair_present_labels`] pairs by
/// unifying. `false` when either is no row. One direction: a caller wanting `y`'s to meet `x`'s
/// too asks again with the two swapped.
pub(super) fn rows_correspond(
    kb: &mut KnowledgeBase,
    x: &Value,
    y: &Value,
    meets: &mut dyn FnMut(&mut KnowledgeBase, &Value, &Value) -> bool,
) -> bool {
    let none = Substitution::new();
    let (Some((xp, xt, xa)), Some((yp, yt, ya))) = (
        decompose_effect_row(kb, &none, x),
        decompose_effect_row(kb, &none, y),
    ) else {
        return false;
    };
    let mut paired = |kb: &mut KnowledgeBase, xs: &[Value], ys: &[Value]| {
        xs.len() == ys.len() && xs.iter().all(|l| ys.iter().any(|m| meets(kb, l, m)))
    };
    let tails = |ts: Vec<TermId>| -> Vec<Value> { ts.into_iter().map(Value::term).collect() };
    paired(kb, &xp, &yp) && paired(kb, &xa, &ya) && paired(kb, &tails(xt), &tails(yt))
}

/// WI-20260929-0RP29 (user decision, 2026-10-01) — `{R, -R}`: the row variable a row holds and
/// also lacks whole, the row-variable twin of [`row_self_contradiction`]'s `{e, -e}`.
pub(super) fn row_holds_a_variable_it_lacks(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    tails: &[TermId],
    absent: &[Value],
) -> Option<TermId> {
    if absent.is_empty() || tails.is_empty() {
        return None;
    }
    let (_, lacked_vars) = lacked_parts(kb, subst, absent);
    tails
        .iter()
        .map(|t| walk_type(kb, subst, *t))
        .find(|t| lacked_vars.contains(t))
}

/// WI-20260929-0RP29 (user decision, 2026-10-01) — absences split into what they deny: LABELS,
/// and ROW VARIABLES denied whole (`-R`, written, or an absence spliced over a row whose tail is a
/// variable: `-s.E` over `{Error[Foo], R}` is `-Error[Foo], -R`). A variable bound since denies
/// the row it was bound to — its labels and its own tails. Read as labels, a denied variable
/// constrained nothing: against a rigid it unified with no label, so `-R` admitted a callback
/// raising `R` itself (MEASURED), and against a flexible one it would have unified with every
/// label.
pub(super) fn lacked_parts(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    lacked: &[Value],
) -> (Vec<Value>, Vec<TermId>) {
    let mut labels: Vec<Value> = Vec::new();
    let mut vars: Vec<TermId> = Vec::new();
    for l in lacked {
        let mut w = walk_value_to_resolved(kb, subst, l.clone());
        // A WRITTEN `-R` names the parameter (`Ref(R)`), where a row tail carries its variable.
        if let Some(vid) =
            declared_type_param_vid(kb, &w).filter(|_| row_tail_termid(kb, &w).is_none())
        {
            let var = Value::term(kb.alloc(Term::Var(Var::Global(vid))));
            w = walk_value_to_resolved(kb, subst, var);
        }
        if let Some(t) = row_tail_termid(kb, &w) {
            let t = walk_type(kb, subst, t);
            if !vars.contains(&t) {
                vars.push(t);
            }
            continue;
        }
        if effects_rows_inner(kb, &w).is_some() || value_is_bare_effect_expr(kb, &w) {
            if let Some((present, tails, _)) = decompose_effect_row_raw(kb, subst, &w) {
                labels.extend(present);
                for t in tails {
                    let t = walk_type(kb, subst, t);
                    if !vars.contains(&t) {
                        vars.push(t);
                    }
                }
                continue;
            }
        }
        labels.push(l.clone());
    }
    (labels, vars)
}

/// WI-20260929-0RP29 — what a row lacks WHOLE, beyond labels: [`lacked_parts`]' row variables,
/// and the NEUTRAL row projections its absences name — `-s.E` where `s` leaves its row unwritten
/// (`s: Strm[T = Int64]`), which inside the enclosing operation is the projection `s.E` itself.
/// That is the enclosing operation's own row, unknown where the check runs, exactly as a rigid
/// `R` is; the decision's reason for the rigid variable is its reason too. Read as a label it
/// matched only itself, so `Strm.each(s, g)` passed a callback raising `Error[Foo]` under `-s.E`
/// and a caller then handed it a stream raising that very label (MEASURED) — where the same
/// operation with its row NAMED (`E = {R}`) was refused. A neutral stays among
/// [`lacked_parts`]' labels as well: a row presenting the same projection meets it there by
/// equality.
pub(super) struct LackedRows {
    pub(super) vars: Vec<TermId>,
    pub(super) neutrals: Vec<Value>,
}

/// The [`LackedRows`] of the absences `lacked`.
pub(super) fn lacked_rows(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    lacked: &[Value],
) -> LackedRows {
    let (_, vars) = lacked_parts(kb, subst, lacked);
    let neutrals = lacked
        .iter()
        .filter_map(|l| {
            let w = walk_value_to_resolved(kb, subst, l.clone());
            matches!(
                type_head(kb, &w),
                TypeHead::ExprCarried | TypeHead::RigidProjection
            )
            .then_some(w)
        })
        .collect();
    LackedRows { vars, neutrals }
}

/// WI-20260929-0RP29 (user decision, 2026-10-01) — does a row presenting `labels` and holding
/// `tails` violate the absences `lacked` ([`lacked_parts`]) where it flows into a tail that lacks
/// them? When it presents a lacked label (WI-328), or holds a lacked row variable itself (`{R}`
/// into `-R`). What cannot be SHOWN outside a lacked rigid row is the relation's question, which
/// sees the flowing row's own absences ([`row_unshown_outside_lacked`]).
pub(super) fn row_violates_lacks(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    labels: &[Value],
    tails: &[TermId],
    lacked: &[Value],
) -> bool {
    if lacked.is_empty() {
        return false;
    }
    let (lacked_labels, lacked_vars) = lacked_parts(kb, subst, lacked);
    labels
        .iter()
        .any(|l| label_violates_lacks(kb, subst, l, &lacked_labels))
        || row_holds_lacked_variable(kb, subst, tails, &lacked_vars)
}

/// `{R}` against `-R`: one of `tails` IS a lacked row variable.
fn row_holds_lacked_variable(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    tails: &[TermId],
    lacked_vars: &[TermId],
) -> bool {
    !lacked_vars.is_empty()
        && tails
            .iter()
            .any(|t| lacked_vars.contains(&walk_type(kb, subst, *t)))
}

/// The RIGID tails of a row, as σ leaves them: the enclosing operation's own rows, each unknown
/// where the check runs. Nothing can be shown to lie inside such a row but the row itself, so in
/// an EXPECTED row a rigid tail admits itself and nothing else — no label, no other row — where
/// a flexible one ([`row_is_open`]) takes whatever flows into it.
pub(super) fn rigid_row_tails(
    kb: &KnowledgeBase,
    subst: &Substitution,
    tails: &[TermId],
) -> SmallVec<[TermId; 2]> {
    let mut rigid: SmallVec<[TermId; 2]> = SmallVec::new();
    for t in tails {
        let t = walk_type(kb, subst, *t);
        if matches!(kb.get_term(t), Term::Var(Var::Rigid(_))) && !rigid.contains(&t) {
            rigid.push(t);
        }
    }
    rigid
}

/// Is the row OPEN — one of its tails still a flexible variable, which the call's own inference
/// may yet extend? A row whose tails are all rigid is not: see [`rigid_row_tails`].
pub(super) fn row_is_open(kb: &KnowledgeBase, subst: &Substitution, tails: &[TermId]) -> bool {
    tails
        .iter()
        .any(|t| matches!(kb.get_term(walk_type(kb, subst, *t)), Term::Var(Var::Global(_))))
}

/// WI-20260929-0RP29 (user decisions, 2026-10-01) — the lacked row UNKNOWN where the check runs —
/// a RIGID row variable (the enclosing operation's own row) or a neutral row projection (its
/// parameter's unwritten row, [`LackedRows`]) — beside which a row (`labels`, `tails`) cannot be
/// shown to stay outside: a label, or another rigid row variable (`{Q}` against `-R`). `None`
/// when the row itself lacks it — `own`, its own absences: a callback typed `@ {Q, -R}` states
/// it, and that type holds its callers to it. A FLEXIBLE row variable is no such question here:
/// whatever a later argument binds it to, the row is tested against its own absences once the
/// call is solved ([`row_self_contradiction`], which reads a bound `-R` as the labels it
/// denies), so the verdict does not turn on which argument came first. A label that IS the
/// lacked projection is the row holding it, the label check's to refuse.
pub(super) fn row_unshown_outside_lacked(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    labels: &[Value],
    tails: &[TermId],
    lacked: &LackedRows,
    own: &LackedRows,
) -> Option<Value> {
    if lacked.vars.is_empty() && lacked.neutrals.is_empty() {
        return None;
    }
    let rigid = |kb: &KnowledgeBase, t: TermId| matches!(kb.get_term(t), Term::Var(Var::Rigid(_)));
    let rigid_tails = rigid_row_tails(kb, subst, tails);
    if let Some(r) = lacked
        .vars
        .iter()
        .copied()
        .filter(|r| rigid(kb, *r) && !own.vars.contains(r))
        .find(|r| !labels.is_empty() || rigid_tails.iter().any(|t| t != r))
    {
        return Some(Value::term(r));
    }
    lacked
        .neutrals
        .iter()
        .filter(|n| {
            !own.neutrals
                .iter()
                .any(|o| views_structurally_equal(kb, o, *n))
        })
        .find(|n| {
            !rigid_tails.is_empty()
                || labels
                    .iter()
                    .any(|l| !resolved_labels_equal(kb, subst, l, n))
        })
        .cloned()
}

// ── WI-067: guarded-effect discharge at a call site ────────────────
//
// The companion to `decompose_effect_row`: it collapses a `guarded` atom to a
// conservative `present` label (dropping the guard); discharge needs the guard
// back. Rather than widen `decompose_effect_row`'s return (and every one of its
// ~10 subtype/unify/merge callers, none of which discharge), the discharge path
// reads the guarded atoms separately here, refutes each, and removes the proven-
// dropped labels from the call's effect contribution. proposal 048 §"Typer
// delta"; 050 consumer 2 (effect discharge, Tier 1).

/// Collect the `(label, guard)` of every `guarded` atom in an effect row,
/// carrier-agnostically — the same `EffectExpression` algebra walk as
/// [`decompose_effect_row`], but gathering exactly the atoms that decompose
/// flattens to `present`. `guard` is the `List[reflect.Term]` value (read back
/// off the cons spine by [`guarded_atom_refuted`]).
pub(super) fn collect_guarded_atoms(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    effects: &impl TermView,
) -> Vec<(Value, Value)> {
    let label_key = kb.intern("label");
    let guard_key = kb.intern("guard");
    let tail_key = kb.intern("tail");
    let left_key = kb.intern("left");
    let right_key = kb.intern("right");

    let walked = walk_view(kb, subst, effects);
    let expr: Value = if let Some(e) = effects_rows_inner(kb, &walked) {
        e
    } else if value_is_bare_effect_expr(kb, &walked) {
        walked.clone()
    } else {
        return Vec::new();
    };

    let mut out: Vec<(Value, Value)> = Vec::new();
    let mut stack: Vec<Value> = vec![expr];
    while let Some(node_raw) = stack.pop() {
        let node = walk_value_to_resolved(kb, subst, node_raw);
        // Row tails / non-algebra leaves carry no guarded atom.
        if row_tail_termid(kb, &node).is_some() {
            continue;
        }
        if let Some(inner) = effects_rows_inner(kb, &node) {
            stack.push(inner);
            continue;
        }
        // Anything that is no constructor of the algebra holds no guarded atom (rejecting
        // it is `decompose_effect_row`'s concern).
        let Some(ctor) = kb.effect_ctor_of(&node) else {
            continue;
        };
        match ctor {
            EffectCtor::Guarded => {
                let label = named_child_value(kb, &node, label_key);
                let guard = named_child_value(kb, &node, guard_key);
                if let (Some(l), Some(g)) = (label, guard) {
                    out.push((l, g));
                }
            }
            EffectCtor::Open => {
                if let Some(t) = named_child_value(kb, &node, tail_key) {
                    stack.push(t);
                }
            }
            EffectCtor::Merge => {
                if let Some(r) = named_child_value(kb, &node, right_key) {
                    stack.push(r);
                }
                if let Some(l) = named_child_value(kb, &node, left_key) {
                    stack.push(l);
                }
            }
            EffectCtor::Present | EffectCtor::Absent | EffectCtor::EmptyRow => {}
        }
    }
    out
}

/// The call substitution σ applied to a value precondition / guard / postcondition
/// GOAL, CARRIER-NEUTRALLY (WI-621): replace each callee parameter reference
/// `var_ref(s)` / bare `Ref(s)` / `Ident(s)` with the actual argument term `map[s]`
/// — a literal `5`, a threaded `Ref(b)` — so `div(a, 5)`'s guard `eq(b, 0)` becomes
/// the ground `eq(5, 0)` the resolver can refute by evaluation. Unlike
/// [`substitute_ref_syms`] (a param→param *rename* of effect labels), σ maps a param
/// to an arbitrary argument *term*, and the WHOLE `var_ref` node is replaced (WI-552
/// variable substitution), never recursed into.
///
/// A hash-consed `Value::Term` goal — the common case — substitutes in the term
/// world (hash-consed result, [`substitute_ref_terms_term`]): byte-identical to the
/// pre-WI-621 term path. A DENOTED `Value::Node` / value-carried `Value::Entity`
/// goal is walked through the View layer (the same traversal the discrimination tree
/// and [`views_structurally_equal`] run on) and rebuilt as a `Value::Entity`, with
/// the σ argument spliced as the `Value::term(map[s])` σ already holds. So a denoted
/// goal never reifies to a `TermId` (WI-348) and no term↔occurrence conversion is
/// introduced — a transient goal is legitimately a non-hash-consed carrier (the
/// Representation note: it indexes / matches identically). The resolver end
/// ([`prove_from_gamma`] / [`refute_guard`] / [`FlowEnv::assume`]) already takes
/// `&Value`, so the result feeds it directly.
pub(crate) fn substitute_ref_terms(
    kb: &mut KnowledgeBase,
    goal: &Value,
    map: &HashMap<Symbol, TermId>,
) -> Value {
    if map.is_empty() {
        return goal.clone();
    }
    let var_ref_sym = kb.resolve_symbol("anthill.reflect.Expr.var_ref");
    substitute_ref_terms_value_rec(kb, goal, map, var_ref_sym)
}

/// σ over a hash-consed goal TERM — the term-world core of [`substitute_ref_terms`],
/// kept as a direct `TermId → TermId` entry for the term-based contract proof pass
/// ([`crate::kb::proof_verify`], which skolemizes and symbolically executes a body in
/// term-land) and reused by the `Value::Term` fast path of the carrier-neutral entry.
pub(crate) fn substitute_ref_terms_term(
    kb: &mut KnowledgeBase,
    term: TermId,
    map: &HashMap<Symbol, TermId>,
) -> TermId {
    let var_ref_sym = kb.resolve_symbol("anthill.reflect.Expr.var_ref");
    substitute_ref_terms_rec(kb, term, map, var_ref_sym)
}

/// The carrier-neutral σ walk backing [`substitute_ref_terms`]. A `Value::Term`
/// subtree grounds in the term world (hash-consed); a `Value::Node` / `Value::Entity`
/// node is read through the View layer and rebuilt as a `Value::Entity` with each
/// child substituted — no reification of the goal, no term↔occurrence conversion.
fn substitute_ref_terms_value_rec(
    kb: &mut KnowledgeBase,
    v: &Value,
    map: &HashMap<Symbol, TermId>,
    var_ref_sym: Symbol,
) -> Value {
    // A hash-consed term subtree grounds in term-land (hash-consed result),
    // byte-identical to the pre-WI-621 term path — the common goal carrier.
    if let Value::Term { id, .. } = v {
        return Value::term(substitute_ref_terms_rec(kb, *id, map, var_ref_sym));
    }
    match v.head(kb) {
        // A binder / parameter `var_ref(name: Ref(s))`: replace the WHOLE node when
        // `s ∈ σ` (WI-552 variable substitution — never recurse into the `name`
        // child, which would corrupt the wrapper). An unmapped `var_ref` stays
        // intact: the open-world parameter the resolver flounders on.
        ViewHead::Functor {
            functor: f, ..
        } if f == var_ref_sym => {
            match view_var_ref_name(kb, v) {
                Some(s) => map
                    .get(&s)
                    .map(|&t| Value::term(t))
                    .unwrap_or_else(|| v.clone()),
                // A `var_ref` whose `name` child is no symbol — the loader writes
                // `Ref(sym)`, but `entity var_ref(name: Symbol)` is reflect data a
                // program can build with a variable there (`var_ref(name: ?s)`) — names
                // nothing σ maps, so it is kept: the exact substitution, not a
                // fallback (WI-20261221-0H36M; it was a debug assertion).
                None => v.clone(),
            }
        }
        // A bare global / parameter reference: substitute if mapped, else keep.
        //
        // WI-20260902-CZJ2N — THE ARITY PIN IS THE OLD `ViewHead::Ref`, and it must
        // stay AHEAD of the general `Functor` arm below: without it a bare `Ref(p)`
        // would fall through to the rebuild arm, which recurses over zero children and
        // hands back an un-substituted name.
        ViewHead::Ident(s) => map
            .get(&s)
            .map(|&t| Value::term(t))
            .unwrap_or_else(|| v.clone()),
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => map
            .get(&s)
            .map(|&t| Value::term(t))
            .unwrap_or_else(|| v.clone()),
        // A functor application on a non-Term carrier (a denoted `Value::Node` goal,
        // or a value-carried `Value::Entity`): rebuild carrier-neutrally as a
        // `Value::Entity`, substituting each child read through the View layer, so a
        // Node or Entity goal decomposes identically to its term twin. Named args are
        // re-canonicalized (`canonicalize_record_named_args`) — the invariant the order-
        // sensitive discrimination tree matches against, which a non-entity-functor
        // Node goal's source-order named children would otherwise violate.
        ViewHead::Functor {
            functor: f,
            pos_arity,
            ..
        } => {
            let pos = subst_view_pos(kb, v, pos_arity, map, var_ref_sym);
            let mut named = subst_view_named(kb, v, map, var_ref_sym);
            kb.canonicalize_record_named_args(f, &mut named);
            Value::Entity {
                functor: f,
                pos: std::rc::Rc::from(pos),
                named: std::rc::Rc::from(named),
            }
        }
        // A literal, var, bottom, or opaque head carries no σ-substitutable reference —
        // keep it verbatim. (A tuple value reads as its `TupleLiteral` twin and is rebuilt
        // by the application arm above.)
        _ => v.clone(),
    }
}

/// Substitute σ into each POSITIONAL child of a View, in one pass: `.to_value()`
/// materializes each child owned, ending the immutable View borrow of `v` / `kb`
/// before the `&mut kb` recursion (the borrow shape [`child_types_pos`] uses).
fn subst_view_pos(
    kb: &mut KnowledgeBase,
    v: &Value,
    pos_arity: usize,
    map: &HashMap<Symbol, TermId>,
    var_ref_sym: Symbol,
) -> Vec<Value> {
    let mut pos = Vec::with_capacity(pos_arity);
    for i in 0..pos_arity {
        let child = v.pos_arg(kb, i).expect("pos_arg within arity").to_value();
        pos.push(substitute_ref_terms_value_rec(kb, &child, map, var_ref_sym));
    }
    pos
}

/// Substitute σ into each NAMED child of a View, in one pass (keys in the View's
/// `named_keys` order; the `Value::Entity` caller re-canonicalizes before storing,
/// the `Value::Tuple` caller keeps positional-as-named order).
fn subst_view_named(
    kb: &mut KnowledgeBase,
    v: &Value,
    map: &HashMap<Symbol, TermId>,
    var_ref_sym: Symbol,
) -> Vec<(Symbol, Value)> {
    let keys = v.named_keys(kb);
    let mut named = Vec::with_capacity(keys.len());
    for k in keys {
        let child = v.named_arg(kb, k).expect("named key present").to_value();
        named.push((
            k,
            substitute_ref_terms_value_rec(kb, &child, map, var_ref_sym),
        ));
    }
    named
}

/// Read the binder symbol `s` from a `var_ref(name: Ref(s))` occurrence / term
/// through the View layer — the carrier-neutral peer of [`var_ref_name_symbol`]: the
/// `name` child heads as `Ref(s)`, whose [`ViewHead::functor_sym`] is `s`.
fn view_var_ref_name(kb: &KnowledgeBase, v: &Value) -> Option<Symbol> {
    let name_key = kb.lookup_symbol("name")?;
    v.named_arg(kb, name_key)?.head(kb).functor_sym()
}

/// WI-552: σ as a proper VARIABLE substitution. A binder/parameter occurrence is
/// `var_ref(name: Ref(s))`; when `s` is in the σ domain, the WHOLE `var_ref` node
/// is replaced by the bound argument term — never recursed into (recursing would
/// rewrite the `name` child and corrupt the wrapper, e.g. `var_ref(name: 0)`). A
/// `var_ref` over a symbol absent from σ is left intact — the surviving open-world
/// parameter the resolver flounders on. A bare `Ref` / `Ident` (a global) still
/// substitutes directly if mapped (e.g. a spec type-param binding), else stays.
fn substitute_ref_terms_rec(
    kb: &mut KnowledgeBase,
    term: TermId,
    map: &HashMap<Symbol, TermId>,
    var_ref_sym: Symbol,
) -> TermId {
    rewrite_term_leaves(kb, term, &|kb, t| match kb.get_term(t) {
        Term::Ref(s) | Term::Ident(s) => Some(map.get(s).copied().unwrap_or(t)),
        Term::Fn {
            functor,
            named_args,
            ..
        } if *functor == var_ref_sym => Some(match var_ref_name_symbol(kb, named_args) {
            Some(s) => map.get(&s).copied().unwrap_or(t),
            // A `var_ref` whose `name` child is no symbol (the loader writes `Ref(sym)`,
            // [`KnowledgeBase::make_var_ref_term`]; a program's reflect data need not)
            // names nothing σ maps, so it is kept: the exact substitution, as in the
            // value walk above (WI-20261221-0H36M; it was a debug assertion).
            None => t,
        }),
        _ => None,
    })
}

/// Read the binder symbol `s` from a `var_ref(name: Ref(s))` term's `name` child.
/// Returns `None` for a malformed / absent `name` (the caller then leaves the
/// `var_ref` intact rather than substituting).
pub(super) fn var_ref_name_symbol(kb: &KnowledgeBase, named_args: &[(Symbol, TermId)]) -> Option<Symbol> {
    let name_key = kb.lookup_symbol("name")?;
    let child = named_args
        .iter()
        .find(|(k, _)| *k == name_key)
        .map(|(_, v)| *v)?;
    match kb.get_term(child) {
        Term::Ref(s) | Term::Ident(s) => Some(*s),
        _ => None,
    }
}

/// Is a SINGLE conjunct (a guard / precondition goal) constructively REFUTED under
/// σ + Γ? The per-conjunct core shared by the guarded-effect drop
/// ([`guarded_atom_refuted`], where a refutation DROPS the effect) and the
/// value-precondition violation check ([`precondition_refuted`], where it RAISES) —
/// one computation, opposite actions — so the two can never diverge on σ-grounding
/// or on who decides equality.
///
/// σ grounds the goal over the actual arguments: a parameter `var_ref(b)` whose
/// argument is a concrete literal becomes that literal (refutes by evaluation); one
/// with no clean arg twin becomes an unknown, a `var_ref` too ([`CallSigma::bind`]) — which the
/// resolver flounders on, so nothing is refuted. The goal already carries `var_ref`
/// for its binders from load (WI-552); σ substitutes the whole variable. Returns
/// `true` only on a DECIDED refutation — a symbolic float, or an `eq`/`neq` the
/// resolver leaves undecided, yields `false`.
///
/// WI-755/WI-1125 — THE OVERRIDE FLOOR IS THE RESOLVER'S, NOT A PRE-GATE HERE. WI-573 sat
/// a gate in front of [`refute_guard`] that suspended every `eq`/`neq` conjunct
/// whose operands could reach a carrier with its own equality, because `eq` was
/// then a purely STRUCTURAL builtin whose refutation would have ignored the
/// override. WI-616 retired that premise: `eq` is `BuiltinTag::SemEq`, `neq` its negation,
/// and decide SEMANTICALLY (`resolve.rs` `sem_eq_values`) — a head-carrier override
/// over deep-ground operands DISPATCHES `<carrier>.eq(a,b)` by bounded
/// sub-resolution, a BURIED override or a non-ground operand DELAYS, and only a
/// wholly structural operand takes the structural verdict. The gate therefore
/// shadowed the very dispatch it was written to wait for: it short-circuited before
/// `refute_guard` → [`prove_from_gamma`] → resolver, so a guard could never reach
/// `SemEq`. The floor survives the removal because [`prove_from_gamma`] runs
/// `Residuals::Drop`, under which a builtin `Delay` yields NO solution (`resolve.rs`
/// `step_init` / the `Delay` arm) — so every case the gate suspended still returns
/// `false` here, now decided by the resolver rather than assumed by the typer.
///
/// WI-755 left ONE case behind — a carrier supplying a `neq` and no `eq`, which the
/// dispatch index does not key — as a narrowed residual gate here
/// (`guard_conjunct_reaches_undispatchable_neq`, with its own value scan and depth
/// cap). **WI-1125 deleted all of it**, by removing the shape rather than the gate:
/// a carrier supplying its own `neq` is now a load error
/// ([`crate::kb::load::LoadError::CarrierSuppliesNeq`]), so no program reaching this
/// function can hold an equality override the resolver cannot see. The gate had
/// covered the refutation route ALONE; the three other [`prove_from_gamma`] consumers
/// and the interpreter never had one and answered such a carrier structurally, which
/// is what made a floor here the wrong shape of fix — it was one consumer's guard
/// against a program the loader should never have accepted.
///
/// WATCH — WI-648 (scoped / non-canonical instances). A refutation now depends on
/// WHICH `eq` is the carrier's, which today is a global fact: instance coherence
/// gives exactly one provider per (spec, carrier), so the equality index has one
/// answer and a guarded effect's presence is a property of the program. Under
/// non-canonical instances it would become a property of the SCOPE the call sits
/// in, and an effect row inferred here is read by callers in other scopes — so
/// WI-648 must say which instance a discharge is entitled to consult before this
/// site can keep deciding.
///
/// `op` is the operation whose clause `conj` is: the goal is read as typed in its signature
/// ([`clause_goal`]), and a comparison's refutation proves the swapped comparison typed there
/// too ([`negated_comparison_term`]), so each `eq` and `neq` is decided at its member.
///
/// A conjunct [`clause_goal`] has no goal for — one that reads a term which is not its
/// value — is undecided, and the effect kept.
fn conjunct_refuted(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    op: Symbol,
    sigma: &CallSigma,
    conj: &Value,
) -> bool {
    if let Some(negated) = negated_comparison_term(kb, conj) {
        return sigma.proves_conjunct(kb, flow, op, &Value::term(negated), ClauseReading::Refuted);
    }
    // As [`CallSigma::proves_conjunct`] asks it, of `¬conj`.
    let known = |kb: &mut KnowledgeBase, goal: &Value| {
        negate_goal(kb, goal).is_some_and(|negated| flow.holds_as_written(kb, &negated))
    };
    let Some(written) = sigma.goal_as_written(kb, op, conj, ClauseReading::Refuted) else {
        return false;
    };
    if known(kb, &written)
        || sigma
            .clause_as_built(kb, conj)
            .is_some_and(|built| known(kb, &built))
    {
        return true;
    }
    let Some(typed) = sigma.goal_typed_at_the_call(kb, op, conj, written, ClauseReading::Refuted)
    else {
        return false;
    };
    if known(kb, &typed) {
        return true;
    }
    let goal = sigma.instances_paired_at_the_call(kb, typed);
    refute_guard(kb, flow, &goal)
}

/// Is a guarded atom's guard `G` REFUTED (so the effect drops)? `G` is a
/// conjunction `g1 ∧ … ∧ gn` (its `List[reflect.Term]` Horn body), and
/// `¬(g1 ∧ … ∧ gn)` follows from refuting ANY single conjunct — so the effect
/// drops as soon as one `gᵢ`, after σ-substitution, is constructively refuted
/// from Γ ([`conjunct_refuted`] → [`refute_guard`], never NAF). The empty guard
/// (`:- true`) has no conjunct to refute and is irrefutable — kept present (sound).
fn guarded_atom_refuted(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    op: Symbol,
    sigma: &CallSigma,
    guard_value: &Value,
) -> bool {
    // An unexpected carrier keeps the effect (sound).
    let Some(goals) = guard_conjuncts(kb, guard_value) else {
        return false;
    };
    // `¬(g1 ∧ … ∧ gn)` follows from refuting ANY single conjunct, so the effect
    // drops as soon as one gᵢ is constructively refuted from Γ (`conjunct_refuted`,
    // never NAF). The empty guard (`:- true`) has no conjunct — irrefutable, kept.
    // Each list element is a single conjunct goal `Value`; ground + refute it via
    // the shared per-conjunct core carrier-neutrally (WI-621 — no reification).
    goals.iter().any(|g| conjunct_refuted(kb, flow, op, sigma, g))
}

/// The conjunct goals of a guarded atom's `guard` — its `List[reflect.Term]` Horn body —
/// read CARRIER-AGNOSTICALLY: a GROUND-label atom (`Error[D] :- eq(b,0)`) hash-conses its
/// guard as a `Value::Term` cons list; a DENOTED-label (Node-carried) atom (`Modify[c] :-
/// eq(b,0)`) stores it via `build_value_list` as a `Value::Entity` value-cons spine — but
/// its goal heads are still `Value::Term`. `None` for any other carrier, and for an
/// occurrence with no term form: a guard this cannot read is never shown to hold, where
/// the `⊥` it reified to read as the empty guard, `:- true`, which always does
/// (WI-20261221-0H36M).
pub(super) fn guard_conjuncts(kb: &mut KnowledgeBase, guard_value: &Value) -> Option<Vec<Value>> {
    Some(match guard_value {
        Value::Term { id: t, .. } => list_to_vec(kb, *t).into_iter().map(Value::term).collect(),
        Value::Node(occ) => {
            let t = crate::kb::node_occurrence::try_occurrence_to_term(kb, occ)?;
            list_to_vec(kb, t).into_iter().map(Value::term).collect()
        }
        Value::Entity { .. } => crate::kb::op_info::value_list_to_vec(kb, guard_value),
        _ => return None,
    })
}

/// The `(eq, neq)` spec-op functor symbols (`anthill.prelude.PartialEq.{eq,neq}` —
/// WI-644 moved them off `Eq` onto its base); `neq` is `None` in a prelude-less KB.
/// The single source for the eq/neq family pair. WI-1125 left [`negate_goal`]'s
/// `eq ⇄ neq` swap as the only reader — the second one, WI-755's undispatchable-`neq`
/// floor, went with the shape it guarded (a carrier-supplied `neq` is now refused at
/// load, [`crate::kb::load::LoadError::CarrierSuppliesNeq`]).
pub(super) fn eq_neq_functors(kb: &mut KnowledgeBase) -> (Symbol, Option<Symbol>) {
    (
        kb.eq_functor(),
        kb.try_resolve_symbol("anthill.prelude.PartialEq.neq"),
    )
}

/// The term a call's argument stands for in a guard or a contract clause — its goal-term
/// twin (`try_occurrence_to_term`) — or `None` when there is none to substitute: a
/// computed, opaque expression, or a term holding a rule variable. A rule variable (`?b`
/// in `?s <=> stampIf(?b)`) lowers to its raw De Bruijn index, which the resolver
/// compares as a constant distinct from every literal, so `neq(?#0, true)` was proved and
/// the guard `eq(b, true)` refuted at an argument whose value is not known until the rule
/// runs. So for an argument whose term is not its value ([`term_is_the_value`]): the term of
/// `listOf(4).head` is the reflect datum `dot_apply(…)`, and of `four()` the bare name `four`,
/// and `eq(n, 4)` was refuted over both. Such an argument is unknown to the proof
/// ([`CallSigma::bind`]), and the guard is undecided, as it is at an operation's own parameter.
pub(super) fn guard_arg_term(kb: &mut KnowledgeBase, arg: &Rc<NodeOccurrence>) -> Option<TermId> {
    if !term_is_the_value(kb, arg) {
        return None;
    }
    code_goal_term(kb, arg).filter(|t| !kb.mentions_debruijn(t))
}

/// Which way a proof reads a contract or guard conjunct ([`clause_goal`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ClauseReading {
    /// To refute it: a guard at a call, which drops its effect; a precondition at a rule-body
    /// call, which is then violated. Every goal must be one the resolver answers, over
    /// arguments that read as their values: a datum unequal to every value, or a goal no
    /// clause answers, refutes what the value would not.
    Refuted,
    /// To prove or assume it: a precondition at a call, a contract. A comparison's operand must
    /// read as its value, since `neq(to_bigint(0), zero)` holds of the datum `zero`; a
    /// predicate's argument is matched as written, against a clause written the same way
    /// (`holds(Box[V = Untrusted])` by that fact, a lambda by the same lambda).
    Proved,
}

/// Does the resolver read the contract or guard conjunct `goal` as it was written, for
/// `reading` (WI-20261109-5VM2G)? Refuted: a goal it answers — a comparison, a predicate a rule
/// or a fact declares, a variable, a constant — each argument of which reads as its value
/// ([`term_is_the_value`]); not a goal calling a function parameter (`g(b)`), which no clause
/// answers, nor an operation written with no argument (`enabled()`), whose term is its bare
/// name, nor a dotted call or a function value's application, whose terms are reflect data.
/// Proved: each operand of a comparison (`eq`, `neq`) reads as its value. The operands of a
/// connective (`|`, `&`, `not`) are goals, read the same way. The term of `zero()` is the bare
/// name `zero`, which the resolver compared as a datum unequal to every number, so
/// `effects { Boom :- PartialEq.eq(b, zero()) }` was refuted at `risky(to_bigint(0))` and
/// `requires PartialEq.neq(b, zero())` proved at `f(to_bigint(0))`.
fn goal_reads_as_written(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    reading: ClauseReading,
) -> bool {
    let not_sym = kb.try_resolve_symbol("anthill.kernel.not").map(|s| kb.canonical_sym(s));
    let (eq, neq) = eq_neq_functors(kb);
    let (eq_sym, neq_sym) = (kb.canonical_sym(eq), neq.map(|s| kb.canonical_sym(s)));
    let kb: &KnowledgeBase = kb;
    let mut goals = vec![Rc::clone(goal)];
    while let Some(goal) = goals.pop() {
        let reads = match goal.as_expr() {
            Some(Expr::Apply {
                functor,
                pos_args,
                named_args,
                ..
            }) => {
                let head = kb.canonical_sym(*functor);
                let negation = pos_args.len() == 1 && Some(head) == not_sym;
                let mut args = pos_args.iter().chain(named_args.iter().map(|(_, a)| a));
                if named_args.is_empty()
                    && (negation || kb.is_goal_connective(*functor, pos_args.len()))
                {
                    goals.extend(pos_args.iter().cloned());
                    true
                } else if head == eq_sym || Some(head) == neq_sym {
                    args.all(|a| term_is_the_value(kb, a))
                } else {
                    match reading {
                        ClauseReading::Refuted => {
                            !kb.has_kind(*functor, crate::intern::SymbolKind::Param)
                                && args.all(|a| term_is_the_value(kb, a))
                        }
                        ClauseReading::Proved => true,
                    }
                }
            }
            Some(Expr::Ref(name) | Expr::Ident(name)) => {
                reading == ClauseReading::Proved
                    || !crate::kb::op_info::operation_is_declared(kb, *name)
            }
            Some(Expr::VarRef { .. } | Expr::Var(_) | Expr::Const(_)) => true,
            _ => reading == ClauseReading::Proved,
        };
        if !reads {
            return false;
        }
    }
    true
}

/// Is every node of `occ` a form whose goal term the resolver reads as its value: a literal,
/// a name, a variable, a type, a constructor, a list, set or tuple literal, or a call of an
/// operation with an argument? Not a call written with none, whose term is its bare name
/// (`four()` is `four`), nor that bare name (the same term, read back from a clause stored as
/// one); nor a `const`, which a clause keeps as its name (§5.9) and the resolver compares as a
/// datum; nor a call of a function parameter (`g(4)`), which no clause answers; nor a dotted
/// call, a function value's application, a lambda or a compound form, whose terms are reflect
/// data.
fn term_is_the_value(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![Rc::clone(occ)];
    while let Some(node) = stack.pop() {
        // A type written where a value goes is its type term.
        let Some(expr) = node.as_expr() else {
            continue;
        };
        let reads = match expr {
            Expr::Apply {
                functor,
                pos_args,
                named_args,
                type_args,
                ..
            } => {
                kb.is_constructor_symbol(*functor)
                    || (!(pos_args.is_empty() && named_args.is_empty() && type_args.is_empty())
                        && crate::kb::op_info::operation_is_declared(kb, *functor))
            }
            Expr::Constructor { .. }
            | Expr::Instantiation { .. }
            | Expr::ListLit(..)
            | Expr::SetLit(..)
            | Expr::TupleLit { .. }
            | Expr::TypeValue { .. }
            | Expr::VarRef { .. }
            | Expr::Var(_)
            | Expr::Const(_) => true,
            Expr::Ref(name) | Expr::Ident(name) => {
                kb.is_constructor_symbol(*name)
                    || !(crate::kb::op_info::operation_is_declared(kb, *name)
                        || kb.has_kind(*name, crate::intern::SymbolKind::Const))
            }
            _ => false,
        };
        if !reads {
            return false;
        }
        crate::kb::node_occurrence::for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    true
}

/// A call's substitution σ for its callee's contract and guards: each parameter ↦ the term
/// its argument stands for ([`guard_arg_term`]), beside the argument as the typer typed it. A
/// goal a proof builds from the terms takes, at each call inside an argument, what the typer
/// decided there — its member and the dictionaries the call passes ([`clause_goal`]): the term
/// keeps neither, and the resolver read `made[A = Int64, WeakOrd = Descending](1, 5)` as
/// `made(1, 5)`, deriving `WeakOrd`'s provider from the values.
///
/// An argument that holds a set literal has two terms, the caller's words and what the typer
/// built of them, and the place that reads the argument says which it is given
/// ([`Self::clause_at_the_call`]).
#[derive(Default)]
pub(crate) struct CallSigma {
    /// The caller's words.
    terms: HashMap<Symbol, TermId>,
    /// What the typer built ([`arg_as_proved`]), for an argument that holds a set literal; an
    /// unknown where that has no term, an element rewritten to `one()`.
    built: HashMap<Symbol, TermId>,
    args: HashMap<Symbol, Rc<NodeOccurrence>>,
}

impl CallSigma {
    /// σ of a contract proof, which stands at no call: each parameter ↦ its term.
    pub(crate) fn of_terms(terms: HashMap<Symbol, TermId>) -> Self {
        CallSigma {
            terms,
            ..CallSigma::default()
        }
    }

    /// `param` ↦ the argument `written`, `typed` what typing it gave: its term
    /// ([`guard_arg_term`]), or, where it has none, a name of its own that nothing is known of.
    ///
    /// The parameter itself is no such name. It is the callee's, and in a recursive call the
    /// caller's too, of which the caller's own contract speaks: left in the goal,
    /// `g(n: Int64) requires neq(n, 0) = g(zero())` was proved by it, and the effect of
    /// `g(n) effects {E :- eq(n, 0)}` was dropped under `if neq(n, 0)`.
    pub(super) fn bind(
        &mut self,
        kb: &mut KnowledgeBase,
        param: Symbol,
        written: &Rc<NodeOccurrence>,
        typed: Option<&TypeResult>,
    ) {
        let unknown = |kb: &mut KnowledgeBase| {
            let shown = short_name_of(kb.local_name_of(param)).to_owned();
            let name = kb.intern_unique(&shown);
            kb.make_var_ref_term(name)
        };
        let proved = arg_as_proved(kb, written, typed);
        let Some(words) = guard_arg_term(kb, written) else {
            let unknown = unknown(kb);
            self.terms.insert(param, unknown);
            return;
        };
        if !Rc::ptr_eq(proved, written) {
            let built = guard_arg_term(kb, proved).unwrap_or_else(|| unknown(kb));
            self.built.insert(param, built);
        }
        self.terms.insert(param, words);
        self.args.insert(param, Rc::clone(proved));
    }

    /// `name` ↦ `term`, a value that is no argument of the call: its `result`.
    fn bind_term(&mut self, name: Symbol, term: TermId) {
        self.terms.insert(name, term);
    }

    /// `to` reads what `from` is bound to.
    pub(super) fn alias(&mut self, to: Symbol, from: Symbol) {
        if let Some(&t) = self.terms.get(&from) {
            self.terms.insert(to, t);
        }
        if let Some(&t) = self.built.get(&from) {
            self.built.insert(to, t);
        }
        if let Some(arg) = self.args.get(&from).cloned() {
            self.args.insert(to, arg);
        }
    }

    /// The parameters σ binds.
    pub(super) fn params(&self) -> impl Iterator<Item = Symbol> + '_ {
        self.terms.keys().copied()
    }

    /// `clause` over the callee's parameters with the call's arguments in it, in the caller's
    /// words, which is the text a refusal shows.
    pub(super) fn clause_as_written(&self, kb: &mut KnowledgeBase, clause: &Value) -> Value {
        substitute_ref_terms(kb, clause, &self.terms)
    }

    /// `clause` with the call's arguments in it, each as the typer built it, wherever it stands —
    /// the form a called operation's `ensures` is assumed in, whose arguments are the typed
    /// call's ([`assume_call_ensures`]). `None` where no argument holds a set literal.
    fn clause_as_built(&self, kb: &mut KnowledgeBase, clause: &Value) -> Option<Value> {
        if self.built.is_empty() {
            return None;
        }
        let mut terms = self.terms.clone();
        terms.extend(self.built.iter().map(|(p, t)| (*p, *t)));
        Some(substitute_ref_terms(kb, clause, &terms))
    }

    /// `clause` with the call's arguments in it, as a proof evaluates it: a set literal the call
    /// hands over is the set the typer built where an operation's call reads it, and the caller's
    /// words where none does — a relation's column and an entity's field are compared with a clause
    /// or a fact, which holds a literal as written, and a quote holds what is written.
    ///
    /// Given the set at every place, `requires tagged(s)` over `rule tagged(?s) :- ?s <=> {1, 2}`
    /// was refused of `{1, 2}`, `not(tagged(s))` was proved of it, and the effect under the guard
    /// `tagged(s)` was dropped. Given the words at every place, `requires firstIs(s, 1)` was proved
    /// of a set whose first element is 3 ([`arg_as_proved`]).
    fn clause_at_the_call(&self, kb: &mut KnowledgeBase, clause: &Value) -> Value {
        let written = self.clause_as_written(kb, clause);
        match self.clause_as_built(kb, clause) {
            Some(built) => sets_where_a_call_reads_them(kb, &written, &built, false),
            None => written,
        }
    }

    /// `clause`, one that holds at this call, as the facts Γ takes it for: in its own words, and,
    /// where it writes a set literal a call reads, with the sets built. `env` types the names of
    /// the clause ([`Self::clause_env`]).
    pub(super) fn clause_as_facts(
        &self,
        kb: &mut KnowledgeBase,
        env: &TypingEnv,
        clause: &Value,
    ) -> Vec<Value> {
        let mut facts = vec![self.clause_at_the_call(kb, clause)];
        if let Some((built, _)) = clause_with_its_sets(kb, env, clause) {
            facts.push(self.clause_at_the_call(kb, &built));
        }
        facts
    }

    /// The environment a clause over the callee's parameters `params` is typed in at this call
    /// ([`signature_env`]). A name σ binds that is none of them — a parameter of the override whose
    /// row the call is charged, a binder of a function value's type — is at its argument's type.
    pub(super) fn clause_env(&self, kb: &KnowledgeBase, params: &[(Symbol, Value)]) -> TypingEnv {
        let mut env = signature_env(kb, params, &self.args);
        for (name, arg) in &self.args {
            if let Some(ty) = arg.inferred_type() {
                if params.iter().all(|(param, _)| param != name) {
                    env.bind_var(*name, ty);
                }
            }
        }
        env
    }
}

/// `written` and `built`, one clause with a call's arguments in it in the caller's words and as
/// the typer built them, as one: `built` at a place an operation's call reads — every place, where
/// `handed` says they are at one — and `written` elsewhere ([`CallSigma::clause_at_the_call`]).
fn sets_where_a_call_reads_them(
    kb: &mut KnowledgeBase,
    written: &Value,
    built: &Value,
    handed: bool,
) -> Value {
    if matches!((written, built), (Value::Term { id: w, .. }, Value::Term { id: b, .. }) if w == b)
    {
        return written.clone();
    }
    let application = |v: &Value| match v.head(kb) {
        ViewHead::Functor {
            functor, pos_arity, ..
        } => Some((functor, pos_arity, v.named_keys(kb))),
        _ => None,
    };
    let Some((functor, pos_arity, labels)) =
        application(written).filter(|head| Some(head) == application(built).as_ref())
    else {
        return if handed { built } else { written }.clone();
    };
    if kb.is_quote_functor(functor) {
        return written.clone();
    }
    let mut pos = Vec::with_capacity(pos_arity);
    for i in 0..pos_arity {
        let (w, b) = (written.pos_arg(kb, i), built.pos_arg(kb, i));
        let (w, b) = (
            w.expect("within arity").to_value(),
            b.expect("within arity").to_value(),
        );
        let handed = hands_on(kb, functor, pos_arity, Some(i), handed);
        pos.push(sets_where_a_call_reads_them(kb, &w, &b, handed));
    }
    let handed = hands_on(kb, functor, pos_arity, None, handed);
    let mut named = Vec::with_capacity(labels.len());
    for label in labels {
        let (w, b) = (written.named_arg(kb, label), built.named_arg(kb, label));
        let (w, b) = (
            w.expect("a label read").to_value(),
            b.expect("a label read").to_value(),
        );
        named.push((label, sets_where_a_call_reads_them(kb, &w, &b, handed)));
    }
    kb.fn_value(functor, pos, named)
}

/// The argument `written` as an operation's call in a proof reads it: as written — Γ holds the
/// caller's own words — but one that holds a set literal as the typer left it ([`typed_arg`]), the
/// literal the construction it built ([`desugar_set_literal`]).
///
/// The words `{1, 3}` are no set until a type picks the provider that builds one: at `s:
/// SortedSet[T = Int64, O = Descending]` they are 3 and then 1, and read again at a contract's
/// own `Set[T = Int64]` they were 1 and then 3, so `requires firstIs(s, 1)` was proved of a set
/// whose first element is 3.
fn arg_as_proved<'a>(
    kb: &KnowledgeBase,
    written: &'a Rc<NodeOccurrence>,
    typed: Option<&'a TypeResult>,
) -> &'a Rc<NodeOccurrence> {
    if holds_a_set_literal(kb, written) {
        typed_arg(written, typed)
    } else {
        written
    }
}

/// What typing the argument at `i` gave, where it typed.
pub(super) fn result_at(
    results: &[Result<TypeResult, TypeError>],
    i: usize,
) -> Option<&TypeResult> {
    results.get(i).and_then(|r| r.as_ref().ok())
}

/// Build the call substitution σ: callee parameter ↦ the actual argument
/// ([`CallSigma::bind`]). Used by guard discharge to ground a guard over the
/// actual arguments before refuting it. An argument with no term is an unknown, so its guard
/// flounders and the effect is conservatively kept.
///
/// `pos_results` and `named_results` are what typing the arguments gave ([`CallSigma::bind`]), and
/// are empty where the arguments given are already the typed ones.
pub(super) fn build_call_guard_sigma(
    kb: &mut KnowledgeBase,
    params: &[(Symbol, Value)],
    pos_params: &[Option<usize>],
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> CallSigma {
    let mut sigma = CallSigma::default();
    // WI-20260929-0RP29: the parameter each positional argument FILLS (`pos_params`, the call's
    // [`positional_param_indices`]) — in a mixed call not the one at its index — so a guard
    // reads the operand the call binds.
    for (j, arg_occ) in pos_args.iter().enumerate() {
        if let Some((param_sym, _)) = pos_params[j].and_then(|p| params.get(p)) {
            sigma.bind(kb, *param_sym, arg_occ, result_at(pos_results, j));
        }
    }
    for (k, (arg_name, arg_occ)) in named_args.iter().enumerate() {
        if let Some((param_sym, _)) = match_named_arg_param(kb, params, *arg_name) {
            let param_sym = *param_sym;
            sigma.bind(kb, param_sym, arg_occ, result_at(named_results, k));
        }
    }
    sigma
}

/// Is a STANDALONE guarded atom's guard refuted under σ + Γ? Reads the atom's
/// `guard` child and refutes its conjunction via [`guarded_atom_refuted`]. `op` declares it.
pub(super) fn guarded_atom_value_refuted(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    subst: &Substitution,
    op: Symbol,
    sigma: &CallSigma,
    atom: &Value,
) -> bool {
    let guard_key = kb.intern("guard");
    let walked = walk_value_to_resolved(kb, subst, atom.clone());
    match named_child_value(kb, &walked, guard_key) {
        Some(guard) => guarded_atom_refuted(kb, flow, op, sigma, &guard),
        None => false,
    }
}

/// Drop, from a row's already-flattened `present` labels, the label of every
/// guarded atom inside that row whose σ(guard) is refuted from Γ. The flatten
/// ([`effect_row_present_values`]) left a guarded atom's label conservatively
/// present (WI-478); discharge removes only the proven-dropped ones, matching by
/// the carrier-aware [`resolved_labels_equal`]. `op` declares the row.
pub(super) fn drop_refuted_guarded_labels(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    subst: &Substitution,
    op: Symbol,
    sigma: &CallSigma,
    row: &Value,
    present: &mut Vec<Value>,
) {
    let guarded = collect_guarded_atoms(kb, subst, row);
    let mut dropped: Vec<Value> = Vec::new();
    for (label, guard) in guarded {
        if guarded_atom_refuted(kb, flow, op, sigma, &guard) {
            dropped.push(label);
        }
    }
    // Remove ONE present entry per refuted guarded atom — NOT every entry with
    // that label. A row may carry the same label both unconditionally and
    // guarded (`{ Boom, Boom :- eq(b, 0) }`, or two guards on one label — the
    // unreduced disjunction the 048 merge keeps); the flatten collapsed each to a
    // `present(Boom)`, so a blanket `retain` would drop the UNCONDITIONAL twin too
    // and unsoundly lose a real effect. Removing one occurrence per proven-dropped
    // guard leaves exactly the still-present labels.
    for d in &dropped {
        if let Some(pos) = present
            .iter()
            .position(|e| resolved_labels_equal(kb, subst, e, d))
        {
            present.remove(pos);
        }
    }
}

/// WI-539: is a `requires` clause a VALUE precondition (a goal over the op's
/// parameters, e.g. `not(empty(s))` / `neq(b, 0)`) rather than a spec / typeclass
/// requirement (`Spec[C=T]`, the auto-inferred `EffectsRuntime[…]`)? Only value
/// preconditions are proved against Γ at a call site; a spec requirement's head
/// resolves to a `Sort` and is satisfied by dispatch / coverage (WI-343 / WI-325),
/// never by `prove_from_gamma`. A clause with no functor head is conservatively
/// NOT treated as a value precondition (left to the other checks).
///
/// The head is APPLIED, so it is read as an application is (kernel-language §4.4): a spec
/// requirement only when the name can be nothing but a type
/// ([`KnowledgeBase::is_type_value_head`]) — a sort that is also an operation is applied as
/// the operation (WI-974). It asked for the keyword written FIRST, so `requires both(x)`
/// beside `sort both` was a precondition in one order and an unchecked spec in the other.
/// The BRACKET of such a pair, `requires both[T = A]`, is headed by the sort's type face
/// and so is the spec requirement written (WI-20261022-7EXEY).
pub(crate) fn is_value_precondition_clause(kb: &KnowledgeBase, clause: &Value) -> bool {
    match clause.head(kb) {
        ViewHead::Functor {
            functor: f, ..
        } => !kb.is_type_value_head(f),
        _ => false,
    }
}

/// WI-539: split a `requires`/`ensures` clause term into its conjuncts. The loader
/// lowers several comma-separated goals on ONE clause as a single
/// `conjunction(g1, …, gn)` term (`convert_written_clauses`); a single goal is itself.
/// Mirrors [`push_op_requires_clause`] (which flattens the same shape) and
/// [`guarded_atom_refuted`]'s per-conjunct walk — without the split a multi-goal
/// clause would be proved / assumed as one opaque `conjunction(...)` goal that no
/// SLD rule resolves (a spurious failure for a `requires`, an inert fact for an
/// `ensures`).
pub(crate) fn clause_conjuncts(kb: &KnowledgeBase, clause: &Value) -> Vec<Value> {
    // Carrier-neutral (WI-621): read the head through the View layer, so a `Term`,
    // `Node`, or `Entity` `conjunction(g1, …, gn)` decomposes identically into its
    // goal `Value`s (each carrier-faithful — a `Node` conjunct stays an occurrence).
    if let ViewHead::Functor {
        functor: f,
        pos_arity,
        ..
    } = clause.head(kb)
    {
        if kb.local_name_of(f) == "conjunction" {
            // Every slot `i < pos_arity` is present by the View's own arity report;
            // `.expect` (never `filter_map`) so a hole surfaces loudly rather than
            // silently dropping a conjunct — a dropped `requires`/guard conjunct would
            // weaken the obligation with no diagnostic (repo: loud over silent).
            return (0..pos_arity)
                .map(|i| {
                    clause
                        .pos_arg(kb, i)
                        .expect("pos_arg within arity")
                        .to_value()
                })
                .collect();
        }
    }
    vec![clause.clone()]
}

/// WI-539: does a goal `view` reference any of `syms` (the callee's parameter
/// symbols)? Used to keep an assumed `ensures` fact CALLER-CLOSED: after σ a conjunct
/// still naming a callee parameter (one the call gives no argument, or, in a recursive call, the
/// caller's own of that name) is DROPPED, not assumed. The parameter symbol
/// `<callee>.p` is SHARED across every call to that callee, so a fact over it would
/// let a SECOND same-callee call's guard / `requires` query — which builds the
/// identical `<callee>.p` reference — spuriously match (an unsound proof / effect
/// drop). Dropping it is a conservative miss, never a false proof.
///
/// Carrier-neutral (WI-621): reads through the View layer, so it finds a parameter
/// spelled as a bare `Ref` / `Ident`, or nested inside its `var_ref(name: Ref(p))`
/// wrapper (the named `name` child heads as `Ref(p)`), across a `Term`, `Node`, or
/// `Entity` conjunct alike. A functor SYMBOL is not a reference (a param can't be a
/// functor), matching the term-world predicate it replaces.
fn view_references_any<V: TermView>(kb: &KnowledgeBase, view: &V, syms: &[Symbol]) -> bool {
    match view.head(kb) {
        ViewHead::Ident(s) => syms.contains(&s),
        // WI-20260902-CZJ2N — the NULLARY arm is the retired `ViewHead::Ref`, and it
        // must precede the recursing arm below: a bare `Ref(p)` has no children, so
        // falling through would answer `false` for the very shape this looks for.
        // The doc's "a functor SYMBOL is not a reference" still holds — at arity > 0.
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => syms.contains(&s),
        ViewHead::Functor { pos_arity, .. } => {
            view_any_child(kb, view, pos_arity, |c| view_references_any(kb, c, syms))
        }
        _ => false,
    }
}

/// WI-9PGCM / WI-K88TN: is this `requires` goal UNDETERMINED after the call's type
/// substitution — i.e. does it still carry a logical variable NOBODY has decided and
/// nobody yet can? The obligation's third state: not proved, not refuted, nothing yet
/// to be right or wrong about (WI-067 / WI-292). Handing such a goal to
/// [`prove_from_gamma`] is what made the obligation vacuous: the resolver witnesses
/// a free variable EXISTENTIALLY and reports the clause proved off a fact about some
/// OTHER label.
///
/// A SKOLEM IS DECIDED, AND EVERY OTHER VAR KIND IS NOT (WI-K88TN, reversing what
/// WI-9PGCM first shipped here). The question this asks is WI-1059's DETERMINED
/// reading, not its CONCRETE one — "is anything left for a later pass to decide?",
/// not "does this mention a type parameter" — and the two answer oppositely on a
/// `Var::Rigid` (see [`type_value_is_ground_g`], where the same split is a
/// parameter). A rigid is the enclosing signature's own parameter, universally
/// quantified in this body by `rigidify_op_type_params` / `rigidify_unwritten_sort_
/// params`, whose doc states the rule this arm implements: "an unwritten parameter is
/// a NEW variable per instantiation, so the operation is universally quantified over
/// it and its body may only do what holds for EVERY value of it. Inside the body it
/// is therefore rigid; at a CALL it is flexible again and binds from the argument."
/// So `flows_to(?m, Public)` inside `relay(t: Text[L = ?m])` is `∀m. flows_to(m,
/// Public)` — a DECIDED proposition, and a false one — not an undetermined obligation
/// awaiting a caller.
///
/// THE VACUITY THIS GATE EXISTS TO STOP IS A FLEX HAZARD SPECIFICALLY, which is why
/// letting a rigid through to [`prove_from_gamma`] is sound rather than a reopening.
/// The resolver witnesses a FREE variable existentially — `flows_to(?l, Public)`
/// proves itself off `flows_to(Public, Public)` — but a skolem never binds
/// (`unify_concrete`: "a skolem must never bind ... unifies only with another Rigid
/// carrying the same id"), so `flows_to(Rigid(m), Public)` finds no such witness and
/// is unproved, exactly as `∀m` requires. What it CAN still prove is a genuinely
/// universal clause — a rule head's own flex var binds the skolem, which is ordinary
/// universal instantiation — so a wrapper whose obligation holds for every label needs
/// no `requires` line. That is why this falls through to the prover rather than to a
/// Γ-membership test, which would refuse such a wrapper for no reason (WI-K88TN
/// measured this departure from the ticket's prescribed "Γ ALONE, structural match").
///
/// REGIME (a), DECLARE-OR-REFUSE, is what that makes the pass do, and the alternative
/// was weighed and rejected on the corpus rather than on taste: inferring the floated
/// clause onto the enclosing signature (regime (b)) leaves the contract invisible at
/// the declaration §5.4 objects to, needs a call-graph fixpoint to stay modular, and
/// STILL needs this refusal for the residue — `f() = send(pick())` over a polymorphic
/// `pick() -> Text[L = ?k]` floats a clause naming a variable no signature binds, so
/// there is nowhere to infer it TO. The decisive precedent is that the other half of
/// the same clause list already runs (a): a body incurring an effect its signature
/// does not declare is refused `undeclared effect: …`, against `declared_canon` walked
/// through the same `op.rigidify`. `requires` and `effects` now agree.
///
/// EACH PART ON THE CARRIER IT RIDES. A goal is a term until σ_type binds one of its
/// variables to a type that is none — one that holds a value, or was written through an
/// alias — and the walk then rebuilds the goal as an entity around that occurrence. Its
/// arguments are read one by one: a term through the view, an entity through its
/// children, a type occurrence by whether it is determined ([`type_is_determined`], the
/// same DETERMINED reading as above, asked of what the type IS).
///
/// NOT [`resolved_type_is_determined`], which also withholds a callable whose effect
/// names a place — a question about comparing two such types, and none about a variable.
/// Asked that way, `allowed((x: Int64) -> Unit @ Modify[c])` floated for the place `c`,
/// and the obligation was skipped (MEASURED: the call loaded with no such fact).
///
/// It answered `true` for everything that is no term, on the reasoning that such a clause
/// was an occurrence the view cannot read in full. An entity is not that, and floating it
/// SKIPPED THE OBLIGATION: `send(fetch())` over `send(body: Text[L = ?l]) requires
/// flows_to(?l, Public)` loaded with no `flows_to` fact for the label, once the label
/// rode an occurrence (MEASURED).
///
/// AN EXPRESSION OCCURRENCE STILL WITHHOLDS. The View surfaces an occurrence's children
/// only for the `Expr` shapes `occ_pos_child` / `occ_named_child` enumerate, so "no
/// children found" is not evidence of "no variable" there. The two errors are not
/// symmetric: a wrong TRUE floats an obligation (conservative), a wrong FALSE hands a
/// free-variable goal to the resolver and re-admits the exact vacuity this gate exists
/// to stop.
///
/// NOT [`view_references_any`]'s twin despite the shape: that one only DROPS an
/// assumed fact, so its under-collection is safe in the direction this one's is not.
pub(super) fn value_carries_undecided_var(kb: &KnowledgeBase, clause: &Value) -> bool {
    match clause {
        Value::Entity { pos, named, .. } | Value::Tuple { pos, named } => {
            pos.iter().any(|c| value_carries_undecided_var(kb, c))
                || named.iter().any(|(_, c)| value_carries_undecided_var(kb, c))
        }
        Value::Node(occ) if occ.as_type().is_some() || occ.as_effect_expr().is_some() => {
            !type_is_determined(kb, clause)
        }
        Value::Node(_) => true,
        // A term, or a leaf: a variable by its kind, a scalar or a name no variable.
        other => view_carries_undecided_var(kb, other),
    }
}

/// The structural scan behind [`value_carries_undecided_var`], on the one carrier whose
/// children the View reports in full. A functor SYMBOL is not a variable; only the
/// argument positions are walked.
///
/// A `Var::Rigid` is NOT undecided, and that one arm is WI-K88TN's whole regime choice —
/// see [`value_carries_undecided_var`]'s doc for why the skolem falls on this side. Every
/// other var kind is: a flex `Global` is an inference variable a later pass may still
/// solve, and a `DeBruijn` is a bound variable awaiting opening. Both keep the float.
fn view_carries_undecided_var<V: TermView>(kb: &KnowledgeBase, view: &V) -> bool {
    match view.head(kb) {
        ViewHead::Var(v) => !v.is_rigid(),
        ViewHead::Functor { pos_arity, .. } => {
            view_any_child(kb, view, pos_arity, |c| view_carries_undecided_var(kb, c))
        }
        _ => false,
    }
}

/// WI-K88TN — WHICH RIGIDS a judged clause carries, read as the repair the author is
/// owed. The complement of [`value_carries_undecided_var`] over the SAME structure, and
/// deliberately not its negation: a clause with no variables at all is `None` here and
/// `false` there, which is the ordinary ground call-site failure.
///
/// The three answers are [`PreconditionFailure`]'s three cases, and the split that
/// matters is inside the rigids: one that a signature in scope BINDS is declarable, one
/// that nothing binds is an existential witness and is not. See
/// [`PreconditionFailure::UndischargeableWitness`] for why a `Var::Rigid` alone cannot
/// answer this — two producers, opposite quantifiers.
///
/// A clause carrying BOTH kinds answers `Undischargeable`: a declaration could name the
/// parameter half and still could not name the witness, so the declarable answer would
/// prescribe a line that does not fix it.
///
/// Read on whichever carrier each part of the clause rides. Asked of a term alone, a
/// clause one of whose arguments is a type that holds a value answered `None`, and a
/// wrapper that owes the declaration was told the fact was missing at the call (MEASURED:
/// `pair_ok(?m, Tag[N = 3])` in `relay(t: Text[L = ?m])`). An expression occurrence does
/// not reach this: the gate above floats it.
pub(super) fn clause_rigid_kind(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    clause: &Value,
) -> Option<ClauseRigids> {
    let mut found = None;
    view_scan_rigids(kb, env, clause, &mut found);
    found
}

/// What [`clause_rigid_kind`] found, worst case winning.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ClauseRigids {
    /// Every rigid is a parameter of a signature in scope — declarable.
    AllParams,
    /// At least one rigid is bound by nothing in scope.
    HasWitness,
}

/// The structural scan behind [`clause_rigid_kind`]; see [`view_carries_undecided_var`],
/// whose walk this mirrors at the rigid test. `HasWitness` is absorbing, so the scan
/// still visits every position rather than stopping at the first rigid.
fn view_scan_rigids<V: TermView>(
    kb: &KnowledgeBase,
    env: &TypingEnv,
    view: &V,
    found: &mut Option<ClauseRigids>,
) {
    match view.head(kb) {
        ViewHead::Var(v) => {
            let Some(vid) = v.as_rigid() else { return };
            let kind = if env.param_rigids().iter().any(|(g, rigid)| {
                *g == vid || matches!(kb.get_term(*rigid), Term::Var(Var::Rigid(rv)) if *rv == vid)
            }) {
                ClauseRigids::AllParams
            } else {
                ClauseRigids::HasWitness
            };
            if kind == ClauseRigids::HasWitness || found.is_none() {
                *found = Some(kind);
            }
        }
        ViewHead::Functor { pos_arity, .. } => {
            for i in 0..pos_arity {
                if let Some(c) = view.pos_arg(kb, i) {
                    view_scan_rigids(kb, env, &c, found);
                }
            }
            for &k in view.named_keys(kb).iter() {
                if let Some(c) = view.named_arg(kb, k) {
                    view_scan_rigids(kb, env, &c, found);
                }
            }
        }
        _ => {}
    }
}

/// WI-539: does a callee's value precondition `clause` PROVE from Γ at the call,
/// after σ (callee params ↦ actual args)? The dual of [`guarded_atom_refuted`]:
/// where a guard DROPS on a refutation of `¬G`, a precondition must be positively
/// PROVED — so this calls [`prove_from_gamma`] (not [`refute_guard`]) on σ(clause),
/// canonicalizing a binder/parameter reference to its `var_ref` twin first (so the
/// goal unifies with the flow-narrowed Γ fact AND is the open-world parameter the
/// resolver flounders on — `Residuals::Drop` keeps an unestablished precondition
/// UNPROVED, the obligation default, never NAF-"true"). A literal argument grounds
/// the goal and proves by evaluation; a symbolic one flounders ⇒ unproved ⇒ error.
/// A multi-goal clause (`conjunction(…)`) holds iff EVERY conjunct proves.
pub(super) fn precondition_proved(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    sigma: &CallSigma,
    // The operation the clause is a precondition of, whose typed contract holds the
    // members of its comparisons.
    op_sym: Symbol,
    clause: &Value,
) -> bool {
    // A multi-goal clause is `conjunction(g1, …)`; ALL conjuncts must prove
    // (split carrier-neutrally, WI-621). The clause carries `var_ref` for its
    // parameters from load (WI-552); σ substitutes a parameter variable whose actual
    // argument is concrete, and one with no clean arg twin becomes an unknown `var_ref` —
    // floundering under `Residuals::Drop`, so the precondition is unproved (the
    // obligation default). `is_value_precondition_clause` already gated `clause` to a
    // functor-headed goal, so an unreadable carrier simply fails to prove (the same
    // conservative UNPROVED default as the dual `guarded_atom_refuted`'s `false`).
    for conj in clause_conjuncts(kb, clause) {
        if !sigma.proves_conjunct(kb, flow, op_sym, &conj, ClauseReading::Proved) {
            return false;
        }
    }
    true
}

impl CallSigma {
    /// Is `op`'s conjunct `conj` true at this call? One with no goal reads a term that is not its
    /// value: unproved.
    ///
    /// What the caller's own contract or branch says in the same words is known, and needs no
    /// evaluation: Γ holds it as written, and the goal asked of the resolver has its values paired
    /// with their dictionaries, which the fact has not.
    fn proves_conjunct(
        &self,
        kb: &mut KnowledgeBase,
        flow: &FlowEnv,
        op: Symbol,
        conj: &Value,
        reading: ClauseReading,
    ) -> bool {
        let Some(written) = self.goal_as_written(kb, op, conj, reading) else {
            return false;
        };
        if flow.holds_as_written(kb, &written)
            || self
                .clause_as_built(kb, conj)
                .is_some_and(|built| flow.holds_as_written(kb, &built))
        {
            return true;
        }
        let Some(typed) = self.goal_typed_at_the_call(kb, op, conj, written, reading) else {
            return false;
        };
        if flow.holds_as_written(kb, &typed) {
            return true;
        }
        let goal = self.instances_paired_at_the_call(kb, typed);
        prove_from_gamma(kb, flow, &goal)
    }

    /// `op`'s conjunct `conj` with the call's arguments in it ([`clause_goal`]), its own text as
    /// the clause writes it: the form a fact Γ holds is in.
    fn goal_as_written(
        &self,
        kb: &mut KnowledgeBase,
        op: Symbol,
        conj: &Value,
        reading: ClauseReading,
    ) -> Option<Value> {
        clause_goal(kb, op, conj, self, reading)
    }

    /// `goal`, [`Self::goal_as_written`] of `op`'s `conj`, typed at the call: each comparison its
    /// signature leaves with no member ([`comparisons_typed_at_the_call`]). The resolver evaluates
    /// it with each argument at a parameter typed by a sort with abstract values paired with its
    /// sort's dictionary ([`Self::instances_paired_at_the_call`]).
    ///
    /// Where the clause itself writes a set literal, the clause is typed FIRST, over the
    /// parameters it names ([`signature_env`]), and the arguments put in it after: an argument
    /// alone may not say its type — `[]`, or a name the caller binds — and typed with it the goal
    /// `both([], {1, 2})` was refused. `None` where the clause does not type. One the CALL hands
    /// over is given to each place in the form it reads ([`Self::clause_at_the_call`]).
    fn goal_typed_at_the_call(
        &self,
        kb: &mut KnowledgeBase,
        op: Symbol,
        conj: &Value,
        goal: Value,
        reading: ClauseReading,
    ) -> Option<Value> {
        // The clause as stored, which the substitution left as it was, is no copy to type.
        if matches!((conj, &goal), (Value::Node(a), Value::Node(b)) if Rc::ptr_eq(a, b)) {
            return Some(goal);
        }
        let goal = if hands_a_call_a_set_literal(kb, conj) {
            let params = crate::kb::op_info::lookup_operation_info(kb, op)?.params;
            let env = self.clause_env(kb, &params);
            let (built, typed) = clause_with_its_sets(kb, &env, conj)?;
            let clause = Some(Rc::clone(&typed));
            let at_call = self.clause_at_the_call(kb, &built);
            let goal = goal_of_typed_clause(kb, &built, clause, at_call, &self.args, reading)?;
            // Each call runs as it was typed in the clause: a set is built with its element's order.
            if let Value::Node(goal) = &goal {
                carry_call_stamps(kb, &typed, goal);
            }
            goal
        } else {
            goal
        };
        Some(comparisons_typed_at_the_call(kb, goal))
    }

    /// Proposal 073 §2 — `goal`, a clause's conjunct at this call, with each argument of an
    /// operation's call at a parameter typed by a sort with abstract values paired with its
    /// sort's dictionary, as a rule body's is at load ([`pack_calls_under`]): the guard
    /// `Error[EmptyStream] :- isEmpty(s)` of `head(cons(7, nil))` asks `isEmpty(Instance(<List's
    /// Stream>, cons(7, nil)))`, and the bridge that evaluates it reads `List`'s dictionary from
    /// it, nothing from the list. An argument the call substituted is at the type the call gave
    /// it — `[]` handed to `xs: List[T = Int64]` is a `List[T = Int64]`, which the empty list
    /// alone does not say — and one whose type the call does not know is left as it is.
    ///
    /// An argument naming what the caller binds is not paired: `List.head(xs)` under `if
    /// isEmpty(xs)` asks `isEmpty(xs)` of the facts the branch knows about `xs` itself (WI-567),
    /// which `isEmpty(Instance(d, xs))` no longer matches, and a goal over a name that is no
    /// value is never evaluated, so no bridge reads its sort. Nor is a term the call hands two
    /// parameters (`f([], [])`): which of their types it is read at is not the term's to say.
    /// A NAME the caller binds is held out by its term (077 S3.5e): its place carries the type
    /// the call gave it ([`carry_argument_stamps`]), for a law a proof uses, and is not paired by
    /// it.
    fn instances_paired_at_the_call(&self, kb: &mut KnowledgeBase, goal: Value) -> Value {
        let Some(instance) = kb.try_resolve_symbol("anthill.realization.runtime.Instance") else {
            return goal;
        };
        let occ = crate::kb::node_occurrence::value_as_occurrence(kb, &goal);
        let mut typed: Vec<(TermId, Value)> = self
            .args
            .iter()
            .filter(|(_, arg)| !names_a_binding(kb, arg))
            .filter_map(|(param, arg)| {
                // The term an operation's call is given.
                let given = self.built.get(param).or_else(|| self.terms.get(param))?;
                Some((*given, arg.inferred_type()?))
            })
            .collect();
        let terms: Vec<TermId> = typed.iter().map(|(t, _)| *t).collect();
        typed.retain(|(t, _)| terms.iter().filter(|u| *u == t).count() == 1);
        let unpaired: Vec<TermId> = self
            .args
            .iter()
            .filter(|(_, arg)| is_a_name_the_caller_binds(kb, arg))
            .filter_map(|(param, _)| self.terms.get(param).copied())
            .collect();
        let packed = pack_calls_under(kb, &occ, instance, &typed, &unpaired);
        if Rc::ptr_eq(&packed, &occ) {
            goal
        } else {
            Value::Node(packed)
        }
    }
}

/// Is `occ` itself a name the caller binds — a variable, or a name that is no constructor (a
/// parameter, a `let`) — the place [`names_a_binding`] finds first?
fn is_a_name_the_caller_binds(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>) -> bool {
    match occ.as_expr() {
        Some(Expr::VarRef { .. } | Expr::Var(_)) => true,
        Some(Expr::Ref(name) | Expr::Ident(name)) => !kb.is_constructor_symbol(*name),
        _ => false,
    }
}

/// Does `occ` name, anywhere, something the caller binds — a variable, or a name that is no
/// constructor (a parameter, a `let`, a field) — rather than being a value throughout?
fn names_a_binding(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![Rc::clone(occ)];
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        match expr {
            Expr::VarRef { .. } | Expr::Var(_) => return true,
            Expr::Ref(name) | Expr::Ident(name) if !kb.is_constructor_symbol(*name) => return true,
            _ => {}
        }
        crate::kb::node_occurrence::for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    false
}

/// Is the comparison `call` typed at a sort with abstract values, whose providers supply the
/// member (`Set.sameElements`), so that a value says which it is? A `neq` enters the spec's own
/// body, and names the sort as the provider it enters it through.
fn compares_at_an_abstract_sort(kb: &KnowledgeBase, call: &Rc<NodeOccurrence>) -> bool {
    let Some(class) = call.call_class() else {
        return false;
    };
    let at = class.spec_body_provider().or_else(|| {
        call.classified_target()
            .filter(|member| !op_has_runnable_body(kb, *member))
            .and_then(|member| impl_parent_sort_of_op(kb, member))
    });
    matches!(class, CallClass::OnInstance { .. })
        || at.is_some_and(|sort| is_abstract_carrier_sort(kb, sort))
}

/// `goal`, a clause's conjunct at a call, with each comparison that holds no member, or one
/// deferred to the callee's requirement, typed at the call's arguments, as the same comparison
/// written in an operation body is: one at the callee's type parameter (`eq(c, d)` over `c: T`,
/// at a call at `Color`; `neq(a, b)` under `requires PartialEq[T = T]`) has its member at the
/// call's type, which the signature does not fix. One whose operands do not type there — a
/// parameter of the caller the call hands over — keeps none, and does not decide until they
/// are values.
///
/// So is a goal of a body-less spec member the clause writes ([`is_contract_member_goal`])
/// with no pin (WI-20261105-CBRD2): `requires Pred.ok(x)` over `x: T` is typed at its callee's
/// `T` and pinned to no member there, and at `gen(leaf(v: 3))` it is `Leaf.ok`'s goal; left
/// unpinned, the proof's dispatch found `Leaf.ok` from the value.
fn comparisons_typed_at_the_call(kb: &mut KnowledgeBase, goal: Value) -> Value {
    let occ = crate::kb::node_occurrence::value_as_occurrence(kb, &goal);
    let mut stack = vec![Rc::clone(&occ)];
    let mut typed = false;
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        if let Some((functor, pos, named)) = expr_call_parts(expr) {
            let arity = pos.len() + named.len();
            // A comparison deferred to the callee's requirement is typed here too: at the call
            // the requirement is at the call's types, and its member is theirs. So is one at a
            // sort with abstract values, `eq(s, {1, 2})` over `s: Set[T = Int64]`: its member
            // there is declared for each provider to supply, and the values handed over are a
            // provider's.
            let is_comparison = is_equality_comparison(kb, functor);
            if (is_comparison
                || is_contract_member_goal(kb, functor, arity)
                || is_contract_default_goal(kb, functor, arity))
                && !node.call_class().is_some_and(|class| {
                    goal_reads_member(kb, functor, arity, &class)
                        && !class.at_a_requirement()
                        && !(is_comparison && compares_at_an_abstract_sort(kb, &node))
                })
            {
                let class = typable_comparison(kb, &node, node.span).ok().and_then(|copy| {
                    type_check_node(kb, &TypingEnv::empty(), &copy, None).ok()?;
                    copy.call_class().filter(|class| goal_reads_member(kb, functor, arity, class))
                });
                if let Some(class) = class {
                    node.set_classification(class);
                    typed = true;
                }
            }
        }
        crate::kb::node_occurrence::for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    if typed {
        Value::Node(occ)
    } else {
        goal
    }
}

/// A contract clause's conjunct `conj` with `sigma` substituted, as the goal a proof asks: an
/// occurrence whose comparisons and goals of a spec's member carry the members the typer gave
/// the clause's own (`type_contract_comparisons`), and whose calls inside an argument carry
/// what the typer decided at them in `args`, the call's arguments by parameter — the
/// substitution leaving the clause's shape and replacing only what its parameters and `result`
/// stood for.
///
/// `None` where the conjunct is not read as written for `reading` ([`goal_reads_as_written`]):
/// no proof decides it.
pub(crate) fn clause_goal(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
    conj: &Value,
    sigma: &CallSigma,
    reading: ClauseReading,
) -> Option<Value> {
    let typed = typed_twin(kb, op_sym, conj);
    let substituted = sigma.clause_at_the_call(kb, conj);
    goal_of_typed_clause(kb, conj, typed, substituted, &sigma.args, reading)
}

/// The copy of `op`'s conjunct `conj` that its signature typed, where it typed one.
fn typed_twin(kb: &KnowledgeBase, op: Symbol, conj: &Value) -> Option<Rc<NodeOccurrence>> {
    match conj {
        Value::Term { id, .. } => kb.typed_contract_conjunct(op, *id),
        _ => None,
    }
}

/// [`clause_goal`] of the conjunct `conj` whose typed twin is `typed`, `substituted` it with the
/// call's arguments in it.
fn goal_of_typed_clause(
    kb: &mut KnowledgeBase,
    conj: &Value,
    typed: Option<Rc<NodeOccurrence>>,
    substituted: Value,
    args: &HashMap<Symbol, Rc<NodeOccurrence>>,
    reading: ClauseReading,
) -> Option<Value> {
    let written = crate::kb::node_occurrence::value_as_occurrence(kb, conj);
    if !goal_reads_as_written(kb, &written, reading) {
        return None;
    }
    if typed.is_none() && args.is_empty() {
        return Some(substituted);
    }
    let goal = crate::kb::node_occurrence::value_as_occurrence(kb, &substituted);
    let mut carried = false;
    if let Some(typed) = &typed {
        carry_comparison_members(kb, typed, &goal);
        carry_determined_types(kb, typed, &goal);
        carried = true;
    }
    if !args.is_empty() {
        let written = match &typed {
            Some(typed) => Rc::clone(typed),
            None => written,
        };
        carried |= carry_argument_stamps(kb, &written, &goal, args);
    }
    Some(if carried {
        Value::Node(goal)
    } else {
        substituted
    })
}

/// The environment a clause over the parameters `params` is typed in at a call that hands them
/// `args`: each at its declared type, or, where that holds a type parameter, at its argument's.
fn signature_env(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    args: &HashMap<Symbol, Rc<NodeOccurrence>>,
) -> TypingEnv {
    let mut env = TypingEnv::empty();
    for (param, declared) in params {
        let handed = args.get(param).filter(|_| !type_is_fixed(kb, declared));
        let ty = handed
            .and_then(|arg| arg.inferred_type())
            .unwrap_or_else(|| declared.clone());
        env.bind_var(*param, ty);
    }
    env
}

/// `conj`, a conjunct of a contract or a guard that writes a set literal, with each the
/// construction of the set it is where the clause stands ([`goal_with_its_sets_built`]), over the
/// names `env` holds: the clause a fact or a goal is made of, and its typed twin. `None` where it
/// writes none, or does not type.
fn clause_with_its_sets(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    conj: &Value,
) -> Option<(Value, Rc<NodeOccurrence>)> {
    if !hands_a_call_a_set_literal(kb, conj) {
        return None;
    }
    let Value::Node(typed) = goal_with_its_sets_built(kb, env, conj)? else {
        unreachable!("goal_with_its_sets_built: a typed goal is an occurrence");
    };
    Some((Value::term(code_goal_term(kb, &typed)?), typed))
}

/// Where `written`, a clause's conjunct, names a parameter `args` binds, the calls of the goal
/// `to` built from it take the typer's stamps of the argument's ([`carry_call_stamps`]), and the
/// argument's place takes the type the typer gave the argument at the call (077 S3.5e): a law a
/// proof uses is instantiated at it (`law_type_instantiation`). At `risky(x, y)` over `risky(a:
/// Int64, b: Int64)`, `y`'s place is at `Int64`; read off its value, the name `y` was an `Expr`,
/// and `mul_div`'s `A` with it. Whether anything was carried.
fn carry_argument_stamps(
    kb: &KnowledgeBase,
    written: &Rc<NodeOccurrence>,
    to: &Rc<NodeOccurrence>,
    args: &HashMap<Symbol, Rc<NodeOccurrence>>,
) -> bool {
    let mut carried = false;
    walk_call_pairs(kb, written, to, &mut |w, t, call| {
        if call.is_some() {
            return;
        }
        if let Some(Expr::VarRef { name: p } | Expr::Ref(p) | Expr::Ident(p)) = w.as_expr() {
            if let Some(arg) = args.get(p) {
                carried |= carry_call_stamps(kb, arg, t);
                // The goal is a copy the substitution built; the clause as stored is never stamped.
                if let Some(ty) = arg.inferred_type().filter(|_| !Rc::ptr_eq(w, t)) {
                    t.set_inferred_type(ty);
                    carried = true;
                }
            }
        }
    });
    carried
}

/// 077 S3.5e — each place of `to` takes the type the typer gave its twin in `from`, where that type
/// is fixed — a literal's, a call's at closed types — and `to`'s place has none: the conjunct the
/// signature typed, from the copy it typed (`type_conjunct_comparisons`), and the goal built from
/// it, from the conjunct. A type that names the operation's own type parameters says nothing of the
/// call, and an argument's place takes the argument's type instead ([`carry_argument_stamps`]).
pub(super) fn carry_determined_types(kb: &KnowledgeBase, from: &Rc<NodeOccurrence>, to: &Rc<NodeOccurrence>) {
    walk_call_pairs(kb, from, to, &mut |f, t, _| {
        if Rc::ptr_eq(f, t) || t.inferred_type().is_some() {
            return;
        }
        if let Some(ty) = f.inferred_type().filter(|ty| type_is_fixed(kb, ty)) {
            t.set_inferred_type(ty);
        }
    });
}

/// Each call of `to`, the goal-term twin of `from` materialized, takes the typer's stamps of its
/// twin in `from` where that call holds a class or the dictionaries it passes (a list literal,
/// written as the list it builds, parts the two). Whether a call took any.
fn carry_call_stamps(kb: &KnowledgeBase, from: &Rc<NodeOccurrence>, to: &Rc<NodeOccurrence>) -> bool {
    let mut carried = false;
    walk_call_pairs(kb, from, to, &mut |f, t, call| {
        if call.is_some() && (f.call_class().is_some() || f.op_dicts().iter().any(Option::is_some)) {
            t.carry_typer_stamps_from(f);
            carried = true;
        }
    });
    carried
}

/// Each `eq` and `neq` of `to`, and each goal of a body-less spec member, takes the member the
/// typer decided at its twin in `from`, where a goal reads it ([`goal_reads_member`]) — the same
/// tree with some leaves replaced or lowered.
pub(super) fn carry_comparison_members(kb: &KnowledgeBase, from: &Rc<NodeOccurrence>, to: &Rc<NodeOccurrence>) {
    walk_call_pairs(kb, from, to, &mut |f, t, call| {
        if let Some((functor, arity)) = call {
            if let Some(class) = f.call_class().filter(|class| goal_reads_member(kb, functor, arity, class)) {
                t.set_classification(class);
            }
        }
    });
}

/// `a` and `b` walked pairwise from the root while they agree on a call's functor and arity:
/// `visit` sees each pair reached, with `a`'s functor and arity where the two are such calls,
/// and the walk goes on into their arguments, matched by position and by label.
///
/// `b` is a goal, and holds the data `a` writes in the form a goal's term has it: a list literal
/// as the cells of the list, a construction's fields by their names, a tuple's components by their
/// labels. Not read so, `[{1, 3}]`, `some({1, 3})` and `(a: {1, 3}, b: 2)` handed the goal a set
/// with no type and none of its calls' dictionaries.
fn walk_call_pairs(
    kb: &KnowledgeBase,
    a: &Rc<NodeOccurrence>,
    b: &Rc<NodeOccurrence>,
    visit: &mut impl FnMut(&Rc<NodeOccurrence>, &Rc<NodeOccurrence>, Option<(Symbol, usize)>),
) {
    if let Some(cells) =
        list_literal_elements(kb, a).and_then(|elements| list_cells(kb, elements, b))
    {
        visit(a, b, None);
        for (x, y) in &cells {
            walk_call_pairs(kb, x, y, visit);
        }
        return;
    }
    if let (Some(from), Some(to)) = (tuple_components(kb, a), tuple_components(kb, b)) {
        visit(a, b, None);
        for (label, x) in &from {
            if let Some((_, y)) = to.iter().find(|(l, _)| l == label) {
                walk_call_pairs(kb, x, y, visit);
            }
        }
        return;
    }
    let (Some((f1, p1, n1)), Some((f2, p2, n2))) =
        (a.as_expr().and_then(expr_call_parts), b.as_expr().and_then(expr_call_parts))
    else {
        visit(a, b, None);
        return;
    };
    let positional = if kb.canonical_sym(f1) != kb.canonical_sym(f2) {
        None
    } else if p1.len() == p2.len() {
        Some(p1.iter().zip(p2.iter()).collect::<Vec<_>>())
    } else {
        fields_by_name(kb, f1, p1, n1, n2)
    };
    let Some(positional) = positional else {
        visit(a, b, None);
        return;
    };
    visit(a, b, Some((f1, p1.len() + n1.len())));
    for (x, y) in positional {
        walk_call_pairs(kb, x, y, visit);
    }
    for (k, x) in n1.iter() {
        if let Some((_, y)) = n2.iter().find(|(k2, _)| k2 == k) {
            walk_call_pairs(kb, x, y, visit);
        }
    }
}

/// The components of the tuple `occ` writes, each by its label, a positional one's its `_N`.
fn tuple_components(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
) -> Option<Vec<(Symbol, Rc<NodeOccurrence>)>> {
    let ViewHead::Functor { functor, .. } = occ.head(kb) else {
        return None;
    };
    if Some(functor) != crate::kb::term_view::tuple_literal_functor(kb) {
        return None;
    }
    occ.named_keys(kb)
        .into_iter()
        .map(|label| match occ.named_arg(kb, label)? {
            ViewItem::Node(component) => Some((label, component)),
            _ => None,
        })
        .collect()
}

/// The elements of the list literal `occ` is.
fn list_literal_elements<'a>(
    kb: &KnowledgeBase,
    occ: &'a Rc<NodeOccurrence>,
) -> Option<&'a [Rc<NodeOccurrence>]> {
    match occ.as_expr()? {
        Expr::ListLit(elements) => Some(elements),
        Expr::Constructor { name, pos_args, .. }
            if SeqLiteral::of_constructor(kb, *name) == Some(SeqLiteral::List) =>
        {
            Some(pos_args)
        }
        _ => None,
    }
}

/// Each of `elements` beside the one the list `cells` holds in its place, or `None` where `cells`
/// is no list written out, cell by cell.
fn list_cells(
    kb: &KnowledgeBase,
    elements: &[Rc<NodeOccurrence>],
    cells: &Rc<NodeOccurrence>,
) -> Option<Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)>> {
    let mut rest = Rc::clone(cells);
    let mut pairs = Vec::with_capacity(elements.len());
    for element in elements {
        let (functor, _, named) = expr_call_parts(rest.as_expr()?)?;
        if kb.qualified_name_of(functor) != "anthill.prelude.List.cons" {
            return None;
        }
        let field = |name: &str| {
            let (_, field) = named
                .iter()
                .find(|(label, _)| kb.local_name_of(*label) == name)?;
            Some(Rc::clone(field))
        };
        let (head, tail) = (field("head")?, field("tail")?);
        pairs.push((Rc::clone(element), head));
        rest = tail;
    }
    Some(pairs)
}

/// Each argument `positional` of the construction by `ctor`, which writes the fields `by_name`
/// beside them, with the field of `fields` it fills: the i-th of those not written by name
/// ([`KnowledgeBase::rank_positional_among_unnamed`]). `None` where one fills none.
fn fields_by_name<'a>(
    kb: &KnowledgeBase,
    ctor: Symbol,
    positional: &'a [Rc<NodeOccurrence>],
    by_name: &[(Symbol, Rc<NodeOccurrence>)],
    fields: &'a [(Symbol, Rc<NodeOccurrence>)],
) -> Option<Vec<(&'a Rc<NodeOccurrence>, &'a Rc<NodeOccurrence>)>> {
    fn labelled<'f>(
        kb: &KnowledgeBase,
        fields: &'f [(Symbol, Rc<NodeOccurrence>)],
        name: Symbol,
    ) -> Option<&'f Rc<NodeOccurrence>> {
        fields
            .iter()
            .find(|(label, _)| kb.local_name_of(*label) == kb.local_name_of(name))
            .map(|(_, field)| field)
    }
    let crate::kb::resolve::PositionalPlan::Assign(filled) =
        KnowledgeBase::rank_positional_among_unnamed(
            kb.entity_field_names(ctor)?,
            |field| labelled(kb, by_name, field).is_some(),
            positional.len(),
        )
    else {
        return None;
    };
    positional
        .iter()
        .zip(filled)
        .map(|(argument, name)| Some((argument, labelled(kb, fields, name)?)))
        .collect()
}

/// WI-K88TN — Γ₀ for an operation body: the operation's OWN value preconditions,
/// assumed.
///
/// Proposal 050 reads a `requires` as a Hoare precondition, and a precondition is an
/// ASSUMPTION inside the body it guards — the caller was made to prove it, so the body
/// may use it. Before this the body's Γ₀ was [`FlowEnv::empty`] and an operation could
/// not use what its own signature demanded; with the WI-K88TN gate split that stopped
/// being merely incomplete and became load-bearing, since a rigid obligation now has to
/// be DISCHARGED and the declaration is the only place the discharge can come from.
///
/// WALKED THROUGH `rigidify`, WHICH IS THE WHOLE REASON THIS IS NOT A ONE-LINER. The
/// body's obligation reaches the gate having been σ_type-walked into the body's
/// vocabulary, where the enclosing signature's parameters are skolems; the stored
/// `op.requires` still carries them as the flex vars the loader parsed. Assuming the
/// clause un-walked would file `flows_to(?m_flex, Public)` against a query
/// `flows_to(Rigid(m), Public)` — the Γ overlay is consulted STRUCTURALLY and keys a
/// rigid as `DiscrimKey::RigidVar` (see [`prove_from_gamma`]: "A Γ fact `neq(b, 0)`
/// over a rigid parameter `b` proves the query `neq(b, 0)` over the same `b`"), so the
/// two would not meet and the declared wrapper would be refused for writing exactly the
/// line the error told it to write. The declared-effects check walks both sides through
/// this same substitution for the same reason.
///
/// VALUE PRECONDITIONS ONLY, split per CONJUNCT by [`clause_conjuncts`] before
/// classifying (WI-862): a spec requirement (`requires Ord[T]`) is dispatched, never
/// proved from Γ, and assuming one would put a type precondition in the value prover's
/// reach — the precise confusion §5.4 calls "what a type precondition must never be".
///
/// A SECOND IMPLEMENTATION OF THIS IDEA EXISTS and the two should not drift:
/// `proof_verify.rs`'s contract-proof seeding builds the same Γ from the same operation's
/// value preconditions behind the same `is_value_precondition_clause` filter. It differs
/// only in the substitution it walks through — σ_value skolemization there, `rigidify`
/// here — because it is proving the contract from OUTSIDE while this assumes it from
/// INSIDE. If either grows a rule about WHICH clauses are assumable, the other wants it.
///
/// `env` is the body's, holding the operation's parameters: a clause that writes a set literal is
/// assumed beside its own words as the set it says there ([`clause_with_its_sets`]), which is what
/// a call in the body hands over: `requires ok({k})`, and `g({k})` under `g`'s `requires ok(s)`.
pub(super) fn op_requires_gamma(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    requires: &[Value],
    rigidify: &Substitution,
) -> FlowEnv {
    let conjuncts: Vec<Value> = requires
        .iter()
        .flat_map(|c| clause_conjuncts(kb, c))
        .collect();
    let values: Vec<Value> = conjuncts
        .into_iter()
        .filter(|c| is_value_precondition_clause(kb, c))
        .collect();
    let mut flow = FlowEnv::empty();
    for c in values {
        let c = walk_type_deep_value(kb, rigidify, &c);
        let with_sets = clause_with_its_sets(kb, env, &c);
        flow = flow.assume(kb, c);
        if let Some((built, _)) = with_sets {
            flow = flow.assume(kb, built);
        }
    }
    flow
}

/// WI-602 — is this value precondition DEFINITELY VIOLATED (ground-refuted) under
/// σ + Γ? The refutation dual of [`precondition_proved`]: a precondition
/// `g1 ∧ … ∧ gn` is VIOLATED iff `¬(g1 ∧ … ∧ gn)`, which follows from
/// constructively refuting ANY single conjunct ([`conjunct_refuted`] — the same
/// core the guarded-effect drop uses). This is the polarity opposite of
/// `precondition_proved` on TWO counts: it refutes rather than proves, and it holds
/// on ANY refuted conjunct (`.any`) rather than requiring EVERY conjunct proved.
///
/// An all-FLOATING precondition (every conjunct symbolic — the legitimate rule-body
/// case, `rule_body_value_precondition_dot_dispatches`) returns `false`
/// (UNDETERMINED, not violated), so the WI-557 rule-body skip stays intact for it;
/// a literal `guarded(_, 0)` (`neq(0,0)` ground-false) returns `true`. Only a
/// DECIDED violation raises — never an undetermined one (the WI-067/WI-292
/// polarity). A clause unreadable as a goal returns `false` (undetermined; matches
/// `precondition_proved`'s conservative unreadable default).
pub(super) fn precondition_refuted(
    kb: &mut KnowledgeBase,
    flow: &FlowEnv,
    op: Symbol,
    sigma: &CallSigma,
    clause: &Value,
) -> bool {
    clause_conjuncts(kb, clause)
        .iter()
        .any(|conj| conjunct_refuted(kb, flow, op, sigma, conj))
}

/// WI-539 (proposal 050 "operation call" modification rule, `ensures` half): if
/// `value_node` is a direct call `callee(args)` bound to `binder` (a `let`), assume
/// the callee's postconditions into Γ for the code after the binding — with σ
/// mapping the callee's parameters ↦ the actual argument terms AND `result` ↦
/// `var_ref(binder)`. So `let y = op(); …` where `op ensures neq(result, 0)`
/// contributes `neq(y, 0)`, the fact a later `div(_, y)` guard discharge (or a
/// `requires`-check) reads straight from Γ — contract knowledge flowing through Γ,
/// the main populator beyond branch conditions and bindings.
///
/// Independent of the binding-fact purity gate (a postcondition holds after the
/// call regardless of its effects). Each clause is split into conjuncts; its
/// parameter / `result` occurrences carry `var_ref` from load (WI-552), and σ
/// substitutes them as variables (`result` ↦ `var_ref(binder)`), so producer and
/// consumer speak one form. A conjunct that, after σ, still references a callee
/// PARAMETER ([`view_references_any`]) is DROPPED rather than
/// assumed: the `<callee>.param` symbol is shared across calls, so assuming a fact
/// over it would let a second same-callee call's query spuriously match it.
/// Returns Γ unchanged for a non-call value or a callee with no `ensures`.
pub(super) fn assume_call_ensures(
    kb: &mut KnowledgeBase,
    flow: FlowEnv,
    value_node: &Rc<NodeOccurrence>,
    binder: Symbol,
) -> FlowEnv {
    let (functor, pos_args, named_args) = match &value_node.kind {
        NodeKind::Expr {
            expr:
                Expr::Apply {
                    functor,
                    pos_args,
                    named_args,
                    ..
                },
            ..
        } => (*functor, pos_args.clone(), named_args.clone()),
        _ => return flow,
    };
    let Some(rec) = crate::kb::op_info::lookup_operation_info(kb, functor) else {
        return flow;
    };
    if rec.ensures.is_empty() {
        return flow;
    }
    // σ: callee params ↦ actual arg terms, plus `result` ↦ var_ref(binder). The
    // reserved `result` is the op scope's (proposal 041).
    let pos_params = positional_param_indices(kb, &rec.params, pos_args.len(), &named_args);
    let mut sigma = build_call_guard_sigma(
        kb,
        &rec.params,
        &pos_params,
        &pos_args,
        &named_args,
        &[],
        &[],
    );
    // The clause's own set literals are typed over the callee's parameters and its result.
    let mut env = sigma.clause_env(kb, &rec.params);
    if let Some(result_sym) = crate::kb::region::resolve_op_result_sym(kb, functor) {
        let binder_term = kb.make_var_ref_term(binder);
        sigma.bind_term(result_sym, binder_term);
        env.bind_var(
            result_sym,
            value_node
                .inferred_type()
                .unwrap_or_else(|| rec.return_type.clone()),
        );
    }
    // The callee parameter symbols — a conjunct still naming one after σ is not
    // caller-closed and is dropped (sound: never assume over a shared `<op>.param`).
    let param_syms: Vec<Symbol> = rec.params.iter().map(|(s, _)| *s).collect();
    let ensures = rec.ensures.clone();
    let mut flow = flow;
    for clause in &ensures {
        for conj in clause_conjuncts(kb, clause) {
            // A memory clause is read into the memory record at the binding
            // (`value_regions`), not assumed as a fact: Γ answers the memory relations from
            // that record alone.
            if is_memory_clause(kb, &conj) {
                continue;
            }
            for conj in sigma.clause_as_facts(kb, &env, &conj) {
                if view_references_any(kb, &conj, &param_syms) {
                    continue;
                }
                flow = flow.assume(kb, conj);
            }
        }
    }
    flow
}

/// WI-441: the multi-tail arm shared by [`unify_effect_rows`] and
/// [`subtype_effect_rows`] — at least one side decomposed to ≥ 2 row tails
/// (a row UNION like `{E, EffP}`). Two sound moves, else reject:
///
/// 1. **Equal tail sets** (walked): the rows agree on the open part; the
///    relation holds iff the label extras allow it (`only_a` empty; for the
///    symmetric unify also `only_b`).
/// 2. **Bare-flexible absorb**: a side that is a SINGLE flexible tail with
///    no labels/absents binds WHOLESALE to the other row's inner expression
///    (the receiver-binding shape: `collect`'s `Eff` := `{E, EffP}`).
///    Guarded by occurs (the other side's tails must not contain the var)
///    and the var's `lacks` (each absorbed present label is checked; lacks
///    are propagated onto the absorbed row's flexible tails).
fn multi_tail_rows_compat(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_inner: Option<Value>,
    b_inner: Option<Value>,
    a_parts: (&[Value], &[TermId], &[Value]),
    b_parts: (&[Value], &[TermId], &[Value]),
    only_a: &[Value],
    only_b: &[Value],
    directional: bool,
) -> bool {
    let (a_present, a_tails, a_absent) = a_parts;
    let (b_present, b_tails, b_absent) = b_parts;
    let mut a_set: Vec<TermId> = a_tails.iter().map(|t| walk_type(kb, subst, *t)).collect();
    let mut b_set: Vec<TermId> = b_tails.iter().map(|t| walk_type(kb, subst, *t)).collect();
    a_set.sort_unstable_by_key(|t| t.raw());
    a_set.dedup();
    b_set.sort_unstable_by_key(|t| t.raw());
    b_set.dedup();
    if a_set == b_set {
        return if directional {
            only_a.is_empty()
        } else {
            only_a.is_empty() && only_b.is_empty()
        };
    }
    let absorb = |kb: &mut KnowledgeBase,
                  subst: &mut Substitution,
                  bare_tail: TermId,
                  other_inner: &Option<Value>,
                  other_present: &[Value],
                  other_tails: &[TermId]|
     -> bool {
        let Term::Var(Var::Global(vid)) = kb.get_term(bare_tail) else {
            return false;
        };
        let vid = *vid;
        if other_tails
            .iter()
            .any(|t| walk_type(kb, subst, *t) == bare_tail)
        {
            return false; // occurs guard
        }
        let Some(inner) = other_inner else {
            return false;
        };
        let lacks = subst.lacks_of(vid);
        if !lacks.is_empty() {
            if row_violates_lacks(kb, subst, other_present, other_tails, &lacks) {
                return false;
            }
            for t in other_tails {
                if let Term::Var(Var::Global(tvid)) = kb.get_term(*t) {
                    let tvid = *tvid;
                    subst.add_lacks(tvid, lacks.iter().cloned());
                }
                // A rigid tail can't carry the lacks — enforced at its own
                // instantiation site (same conservatism as the rigid-alias
                // arm in the single-tail case).
            }
        }
        subst.bind_value(kb, vid, inner.clone());
        !subst.is_contradiction()
    };
    if a_present.is_empty() && a_absent.is_empty() && a_set.len() == 1 {
        return absorb(kb, subst, a_set[0], &b_inner, b_present, b_tails);
    }
    if b_present.is_empty() && b_absent.is_empty() && b_set.len() == 1 {
        return absorb(kb, subst, b_set[0], &a_inner, a_present, a_tails);
    }
    false
}

/// WI-441: is this value a BARE `EffectExpression` node (`merge` / `present` /
/// `absent` / `open` / `empty_row`, matched by QUALIFIED functor)? A row var's
/// binding (`open(?ρ)` from `bind_row_tail`) and a walked bound row are bare
/// expressions, not `effects_rows` wrappers.
pub(super) fn value_is_bare_effect_expr(kb: &KnowledgeBase, v: &impl TermView) -> bool {
    // WI-436: `empty_row` is a 0-ary constructor → bare `Ref` head, which
    // `effect_ctor_of` reads as it reads an application. WI-478: a bare `guarded(…)` atom
    // is a complete EffectExpression node too, so a top-level bare guarded atom is
    // row-shaped and decomposes via the row algebra rather than falling through as an
    // opaque value. EVERY constructor is one (WI-20260930-K5KQ9).
    kb.effect_ctor_of(v).is_some()
}

/// WI-329 — the strictly NARROWER sibling of [`value_is_bare_effect_expr`]: the bare
/// `EffectExpression` shapes a BOUND ROW TAIL can walk to, and only those. `bind_row_tail`
/// builds `merge` / `present` / `open` / `empty_row` chains and nothing else, so those four
/// are what a row variable resolves into at a call site.
///
/// `guarded` and `absent` are EXCLUDED, and that exclusion is the point. They are ELEMENT
/// forms a written row contributes, each already owned by its own arm of the call-site
/// effect loop, and flattening either one LOSES information rather than exposing it:
/// a standalone `guarded(label, guard)` — how a partial primitive declares its single
/// effect (`div … effects { Error[…] :- eq(b, 0) }`) — flattens to its LABEL with the
/// GUARD DROPPED, so the enclosing operation's row could no longer carry the condition for
/// a later call site to discharge (WI-067/WI-478); and a bare `absent` flattens to NOTHING
/// at all, silently deleting the element. Reusing the WI-478 predicate here captured 12 of
/// the 15 standalone `guarded` elements in the `wi067` + `wi478` fixtures, and no test
/// could see it because both routes keep the label.
pub(super) fn value_is_bare_row_expr(kb: &KnowledgeBase, v: &impl TermView) -> bool {
    match kb.effect_ctor_of(v) {
        Some(EffectCtor::Merge | EffectCtor::Present | EffectCtor::Open | EffectCtor::EmptyRow) => {
            true
        }
        Some(EffectCtor::Guarded | EffectCtor::Absent) | None => false,
    }
}

/// WI-441: row-shaped = an `effects_rows` wrapper OR a bare `EffectExpression`
/// node. A pair with a row-shaped side must compare via the FULL row algebra
/// (`unify_effect_rows` / `subtype_effect_rows`) — the structural fallback is
/// order-sensitive over `merge` and cannot equate `?ρ` with `open(?ρ)`.
pub(super) fn value_is_row_shaped(kb: &KnowledgeBase, v: &impl TermView) -> bool {
    if value_is_bare_effect_expr(kb, v) {
        return true;
    }
    matches!(
        v.head(kb),
        // Not the type face of the entity `EffectsRows`, a nominal type of its name.
        ViewHead::Functor { functor: sym, .. }
            if !sym.is_type_face()
                && kb.qualified_name_of(sym) == "anthill.prelude.TypeExtractor.EffectsRows"
    )
}

/// WI-441: a row value's INNER `EffectExpression` (the `effects_expr` child of
/// the `effects_rows` wrapper; a bare row Var / bare expression is itself the
/// inner). Used by the multi-tail wholesale absorb to bind a bare row var to
/// the OTHER row as-is — reassembling from decomposed parts cannot represent
/// two tails canonically.
fn row_inner_value(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    row: &impl TermView,
) -> Option<Value> {
    let walked = walk_view(kb, subst, row);
    // WI-493: unwrap via the single shared tolerance; a bare row Var / expression
    // (not a wrapper) is its own inner.
    Some(effects_rows_inner(kb, &walked).unwrap_or(walked))
}

/// A row-tail [`TermId`] if `node` resolves to a logic var, else `None`. A
/// `TermId`-carried var (any flavor — Global/Rigid/DeBruijn) returns its own
/// hash-consed id (preserving the pre-P4 tail classification); a `Value::Var`
/// or an occurrence-carried `TypeNode::Var` materializes to a hash-consed
/// `Term::Var` (row tails are plain vars).
///
/// WI-20260923-N3W68 (#5) — THE OCCURRENCE ARM, the third spelling of a variable
/// WI-20260904-02ERR gave [`resolved_var`] and [`walk_value_to_resolved`] and not this
/// reader. Without it an unbound `TypeNode::Var` at the TOP of a row decomposed as the
/// EMPTY row — a closed `{}` where an open tail stood, silently. (Inside the algebra the
/// same variable is read through `named_child_value`, which hands it back as a plain
/// variable, so only the top-level read was affected.) A producer exists
/// (`value_to_type_child` mints this carrier for a `Value::Var` in a type slot, e.g. the
/// arrow rebuild in `rigidify_unwritten_sort_params`), but MEASURED, nothing brings one
/// here: a temporary probe fired zero times across the stdlib, both example corpora and
/// the 7410-test workspace suite. The arm is the twin's, not a response to a failing
/// program.
fn row_tail_termid(kb: &mut KnowledgeBase, node: &Value) -> Option<TermId> {
    match node {
        Value::Term { id: t, .. } => match kb.get_term(*t) {
            Term::Var(_) => Some(*t),
            _ => None,
        },
        Value::Var(v) => Some(kb.alloc(Term::Var(*v))),
        Value::Node(occ) => match occ.as_type() {
            Some(TypeNode::Var(v)) => Some(kb.alloc(Term::Var(*v))),
            _ => None,
        },
        _ => None,
    }
}

/// A view's named child as an owned [`Value`] (frees the `kb` borrow). `key`
/// must already be interned (the caller interns the well-known field names).
///
/// `pub(crate)` since WI-SPGBP: `eval::builtins`' strict `List[String]` read walks a
/// cons spine carrier-agnostically and needs exactly this projection. Duplicating the
/// `ViewItem` → `Value` conversion there would have made a second place that decides
/// what a named child IS.
pub(crate) fn named_child_value(
    kb: &KnowledgeBase,
    v: &impl TermView,
    key: Symbol,
) -> Option<Value> {
    v.named_arg(kb, key).map(|it| view_item_value(&it))
}

/// WI-20260929-0RP29 — `row` with each PRESENT label `f` rewrites, rebuilt; `None` when none
/// was. `row` is what a row SLOT is bound to: an `effects_rows(…)` wrapper, a bare effect
/// expression, or a bare label (`E = Error` is the row holding it). An absence, a guarded atom
/// and a tail are kept as written. A rebuilt node rides the value carrier
/// ([`Value::Entity`]), which every row reader takes.
pub(super) fn map_row_present_labels(
    kb: &mut KnowledgeBase,
    row: &Value,
    f: &mut dyn FnMut(&mut KnowledgeBase, &Value) -> Option<Value>,
) -> Option<Value> {
    if let Some(inner) = effects_rows_inner(kb, row) {
        let mapped = map_row_present_labels(kb, &inner, f)?;
        let key = kb.intern("effects_expr");
        return Some(with_named_child(kb, row, key, mapped));
    }
    if !value_is_bare_effect_expr(kb, row) {
        return match type_head(kb, row) {
            TypeHead::SortRef(_) | TypeHead::Parameterized { .. } => f(kb, row),
            _ => None,
        };
    }
    match kb.effect_ctor_of(row) {
        Some(EffectCtor::Present) => {
            let key = kb.intern("label");
            let label = named_child_value(kb, row, key)?;
            let mapped = f(kb, &label)?;
            Some(with_named_child(kb, row, key, mapped))
        }
        Some(EffectCtor::Merge) => {
            let (left_key, right_key) = (kb.intern("left"), kb.intern("right"));
            let left = named_child_value(kb, row, left_key)
                .and_then(|l| map_row_present_labels(kb, &l, f));
            let right = named_child_value(kb, row, right_key)
                .and_then(|r| map_row_present_labels(kb, &r, f));
            if left.is_none() && right.is_none() {
                return None;
            }
            let mut out = row.clone();
            if let Some(l) = left {
                out = with_named_child(kb, &out, left_key, l);
            }
            if let Some(r) = right {
                out = with_named_child(kb, &out, right_key, r);
            }
            Some(out)
        }
        _ => None,
    }
}

/// The functor application `v` with its named child `key` replaced by `child`, on the value
/// carrier.
fn with_named_child(kb: &mut KnowledgeBase, v: &Value, key: Symbol, child: Value) -> Value {
    let ViewHead::Functor {
        functor: f,
        pos_arity,
        ..
    } = v.head(kb)
    else {
        unreachable!("an effect-row node is a functor application")
    };
    let pos: Vec<Value> = (0..pos_arity)
        .map(|i| v.pos_arg(kb, i).expect("pos_arg within arity").to_value())
        .collect();
    let mut named: Vec<(Symbol, Value)> = v
        .named_keys(kb)
        .into_iter()
        .map(|k| {
            let c = if k == key {
                child.clone()
            } else {
                v.named_arg(kb, k).expect("named key present").to_value()
            };
            (k, c)
        })
        .collect();
    kb.canonicalize_record_named_args(f, &mut named);
    Value::Entity {
        functor: f,
        pos: std::rc::Rc::from(pos),
        named: std::rc::Rc::from(named),
    }
}

/// Resolve two effect-row labels through `subst` and compare structurally via
/// the carrier-aware [`views_structurally_equal`] (WI-486) — a ground
/// `Value::Term` label and a structurally-equal `Value::Node` occurrence label
/// compare equal ACROSS carriers (the prior hand-rolled match returned `false`
/// for any cross-carrier pair). Used for the present/absent same-label
/// malformed-row check (NOT a unification — it must not bind variables).
pub(super) fn resolved_labels_equal(
    kb: &KnowledgeBase,
    subst: &Substitution,
    a: &Value,
    b: &Value,
) -> bool {
    let ra = walk_value_to_resolved(kb, subst, a.clone());
    let rb = walk_value_to_resolved(kb, subst, b.clone());
    // WI-486: one carrier-aware compare for all carriers — Term-vs-Term,
    // Node-vs-Node, AND the cross-carrier Term-vs-Node case the old hand-rolled
    // match silently returned `false` for.
    views_structurally_equal(kb, &ra, &rb)
}

/// A LABEL'S ARGUMENT IS A TYPE, AND TYPES SUBSUME — for the label sorts that say so.
///
/// AN `Error` LABEL IS A BOUNDARY'S QUESTION (071 §1.5): where the declared payload is
/// determined it is read as a type pattern, and an actual payload it admits — the test the
/// run's `admits` asks, which is bounded and walks the two types alone ([`pattern_discharges`])
/// — matches; a bare actual `Error`, raised at a type not known, only the pattern `?`. What
/// it does not admit falls to the leg below, so this leg only adds matches.
///
/// `Error[T]`'s argument is a payload TYPE, so a boundary declared to handle `Wide`
/// admits a body raising `Narrow` when `Narrow <: Wide`: the Java/Scala catch rule, and
/// what makes a hierarchy of error types worth declaring. `Modify[p]`'s argument is a
/// PLACE — `effects.anthill`'s header is emphatic that it is never a type — so
/// subsumption is meaningless there and identity is the whole rule.
///
/// ONE CHECK, THREE KINDS OF ARGUMENT, and the existing variance facts tell them apart
/// (proposal 035: variance is a FACT, not a keyword). This leg runs only where a
/// `Covariant`/`Contravariant` fact is declared; no fact means invariant, which is
/// `Modify`'s rule and is already decided by the legs around this one. So `Modify` is
/// protected by the DEFAULT rather than by anyone remembering to protect it.
///
/// THE COVARIANT ARM IS THE ONE THAT ADMITS, though what it expresses is the
/// contravariant relation, and the flip is already applied by WHAT THIS COMPARES. "A
/// handler for `Wide` handles `Narrow`" is contravariance of the handler; but `a` here
/// is the body's ACTUAL label and `e` the callback parameter's DECLARED one, and being
/// a parameter is what turned the relation round before this function is reached. So
/// the direction wanted is `actual refines declared`, which is `Variance::Covariant`.
/// MEASURED: declaring `Contravariant(Error, T)` applies the flip twice and refuses
/// exactly the programs this admits.
///
/// NOMINAL AND SHALLOW, DELIBERATELY — via [`sort_refines`], not `types_compatible`,
/// and this is the whole reason the leg is written by hand rather than delegating to
/// `check_binding_by_variance` like `parameterized_compatible_view` does. That
/// delegation was the first shipped shape and it KILLED THE `wi_tests` BINARY: an
/// overflowed thread stack past its guard page, reported as
/// `malloc: Heap corruption detected / *** Incorrect guard value`, taking 4400 tests
/// down as collateral. Not a cycle — the same run passed 4417/0 under
/// `RUST_MIN_STACK=32M` — but DEPTH, because this site is already far down the typer's
/// expression walk and structural equality used to bottom out here. Attaching a full
/// compatibility descent at a former leaf is what cost the remaining budget.
/// `sort_refines` walks the flat `requires` chain instead: no descent into arrows or
/// nested parameterizations, no substitution to clone, and an immutable KB.
///
/// THE LIMIT THAT BUYS: only a PLAIN SORT REFERENCE on both sides subsumes.
/// `Error[List[T = X]]` against `Error[List[T = Y]]` falls back to the exact-match leg
/// above, even where `X` refines `Y`. A payload type is a sort in every case this rule
/// is for, so the restriction costs nothing today — and the day it does, the fix is to
/// bound the typer's compatibility walk (which carries no depth cap and no visited set,
/// unlike eval's `step_cap` / `depth_cap` and the bridge's `BRIDGE_REENTRY_CAP`), not
/// to widen this leg back onto an unbounded one.
pub(super) fn labels_match_by_subsumption(kb: &KnowledgeBase, a: &Value, e: &Value) -> bool {
    // An `Error` label is the boundary's question (071 §1.5): the declared payload, read as
    // a type pattern, admits the actual one — the predicate the run asks, which is bounded
    // and walks the two types alone ([`pattern_discharges`]).
    if let Some(error) = kb.error_sort_sym {
        let (ga, ge) = (guarded_effect_label(kb, a), guarded_effect_label(kb, e));
        let (a, e) = (ga.as_ref().unwrap_or(a), ge.as_ref().unwrap_or(e));
        if effect_label_names_sort(kb, a, error) && effect_label_names_sort(kb, e, error) {
            let declared = extract_type_param(kb, e, "T");
            // A declared bare `Error` is the pattern `?`, which admits a label at any payload.
            if declared.is_none() {
                return true;
            }
            if let Some(ev) = declared.filter(|ev| type_is_determined(kb, ev)) {
                let admitted = match extract_type_param(kb, a, "T") {
                    Some(av) => pattern_discharges(kb, &ev, &av),
                    // A bare `Error`, raised at a type not known: the pattern `?` alone.
                    None => is_pattern_slot(kb, &ev),
                };
                if admitted {
                    return true;
                }
            }
        }
    }
    let base = |v: &Value| match type_head(kb, v) {
        TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => {
            Some(kb.canonical_sort_sym(s))
        }
        _ => None,
    };
    let (Some(a_base), Some(e_base)) = (base(a), base(e)) else {
        return false;
    };
    if a_base != e_base {
        return false;
    }
    // A plain sort REFERENCE only — see "the limit that buys" above.
    let arg_sort = |v: &Value, name: &str| match extract_type_param(kb, v, name) {
        Some(av) => match type_head(kb, &av) {
            TypeHead::SortRef(s) => Some(kb.canonical_sort_sym(s)),
            _ => None,
        },
        None => None,
    };
    let params: Vec<Symbol> = kb.type_param_syms_of(e_base).to_vec();
    if params.is_empty() {
        return false;
    }
    let mut any_declared = false;
    for p in params {
        let variance = declared_variance(kb, e_base, p);
        let name = kb.local_name_of(p);
        // A label whose argument is UNWRITTEN on either side decides nothing here. An `Error`
        // label is answered above, by the boundary's test; for any other sort, letting an
        // undecided argument match through this leg would decide whether it satisfies a
        // decided demand in passing, and in the loose direction.
        let (Some(av), Some(ev)) = (arg_sort(a, name), arg_sort(e, name)) else {
            return false;
        };
        let ok = match variance {
            Variance::Covariant => {
                any_declared = true;
                av == ev || sort_refines(kb, av, ev)
            }
            Variance::Contravariant => {
                any_declared = true;
                av == ev || sort_refines(kb, ev, av)
            }
            // No fact: identity, which the exact-match leg above already decided. This
            // arm exists so a MIXED sort (one declared parameter, one not) still holds
            // its undeclared parameters to equality rather than ignoring them.
            Variance::Invariant => av == ev,
            Variance::Bivariant => {
                any_declared = true;
                av == ev || sort_refines(kb, av, ev) || sort_refines(kb, ev, av)
            }
        };
        if !ok {
            return false;
        }
    }
    // Every parameter agreed, but if NONE of them declared a variance this is just the
    // equality the leg above already tried — say so rather than answering twice.
    any_declared
}

/// Pair present-labels from two rows by greedy structural unification.
///
/// Returns `(only_a, only_b)` — labels left over once every successful
/// pairing has been unified through `subst`. The canonical form
/// (`build_canonical_effects_rows`) sorts labels by `type_display_name`, so
/// parallel rows present labels in the same order and the greedy walk
/// produces the natural pairing for the common case (`{Modify[c], Error}`
/// vs `{Modify[c], Error}`).
///
/// **Limitation (v1a)** — no rollback. If a greedy pair unifies but a
/// downstream tail-binding step fails, the substitution is contaminated. In
/// practice the typer wraps unification calls in higher-level error
/// reporting, so the failed unification produces a top-level type error
/// rather than silent corruption. Backtracking is a v1b nicety.
pub(super) fn pair_present_labels(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_present: &[Value],
    b_present: &[Value],
) -> (Vec<Value>, Vec<Value>) {
    match_present_labels(kb, subst, a_present, b_present, true, false)
}

/// [`pair_present_labels`] where `a_present` is the ACTUAL row's and `b_present` the declared
/// one's: an actual label written bare pairs with no written label of its sort
/// ([`bare_against_written`]).
pub(super) fn pair_actual_present_labels(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_present: &[Value],
    b_present: &[Value],
) -> (Vec<Value>, Vec<Value>) {
    match_present_labels(kb, subst, a_present, b_present, true, true)
}

/// WI-326 subtype variant of [`pair_present_labels`] — existential
/// covering instead of 1-to-1 pairing. A single expected label can cover
/// multiple actuals (set-with-subtyping semantics), so a covered `b` label is
/// recorded for the `only_b` computation but NEVER excludes a later
/// pairing attempt.
///
/// Rationale (code-review F1): the pre-WI-326 `arrow_compatible` did
/// `for ae in actual { expected.any(|ee| types_compatible(ae, ee)) }` —
/// exists-quantified. Replacing that with the unify-shaped 1-to-1
/// `pair_present_labels` introduced a regression: `{red, blue} <:
/// {Color}` (two actual entities of a single expected sort) was rejected
/// because `Color` got marked matched after pairing with `red`, leaving
/// `blue` un-paired. Set semantics with element subtyping needs
/// existential pairing; unify needs strict 1-to-1.
///
/// **Returns** `(only_a, only_b)` where:
/// - `only_a` are actual labels that no expected covered (genuine extras
///   on the actual side; under subtype these must be empty or absorbed
///   by expected's open tail).
/// - `only_b` are expected labels that NO actual matched (allowed under
///   subset semantics; they're effects expected may have that actual
///   doesn't use). The tail-binding step still wants these when
///   expected is open and the algorithm needs to bind actual's tail to
///   reach them — same shape as the unify case.
pub(super) fn cover_present_labels(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_present: &[Value],
    b_present: &[Value],
) -> (Vec<Value>, Vec<Value>) {
    match_present_labels(kb, subst, a_present, b_present, false, false)
}

/// The one greedy walk behind [`pair_present_labels`] and [`cover_present_labels`].
/// `one_to_one` decides exactly one thing: whether a `b` label that has already been
/// matched may be tried again — never, for unification's 1-to-1 pairing; always, for
/// WI-326's existential covering. `a_is_actual` says the caller knows `a` is the actual row,
/// which a bare label of it may then not pair through a written one of `b`
/// ([`bare_against_written`]); a unification's two rows have no such side.
fn match_present_labels(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_present: &[Value],
    b_present: &[Value],
    one_to_one: bool,
    a_is_actual: bool,
) -> (Vec<Value>, Vec<Value>) {
    // WI-338 F11: each unify_types attempt may bind variables in `subst`
    // *before* it determines it can't complete the unification (partial
    // structural success that fails on a downstream sub-term). Snapshot
    // the substitution before each attempt and roll back on failure so
    // failed pairings don't leak bindings into the substitution. Required
    // for callers that share `subst` with downstream reasoning
    // (`unify_effect_rows` from inside `unify_arrow` does — its subst
    // propagates into the typer's main state).
    //
    // WI-338 F8: the pre-WI-338 implementation rejected pairings whose
    // functors differed (sort_ref vs parameterized) before calling
    // `unify_types`. That rejected legitimate cross-functor compatible
    // labels (a bare sort vs its instantiation). The pre-filter
    // existed to limit subst pollution from doomed attempts — now
    // unnecessary with the per-attempt snapshot/restore — and is
    // removed. `unify_types`' return value is authoritative.
    //
    // A ROW IS A SET: a label its row presents twice is one element. The copies come from
    // producers that append (a row variable bound beside a declared label of the same name,
    // `effects {Error[Foo], R}` with `R` holding `Error[Foo]`), and from bindings: two labels
    // of one row that the pairing itself makes equal, `{Error[Q], Error[Foo]}` once `Q := Foo`.
    // Paired as a multiset, the second copy found every label of the other row taken and went
    // into that row's tail, so `Error.reify` charged its caller the effect it had caught
    // (WI-20260908-9WVT7). Asked only of a label that pairs with nothing, and under the
    // bindings made so far: a row whose labels all pair pays nothing.
    let mut b_matched = vec![false; b_present.len()];
    let mut a_paired: SmallVec<[usize; 4]> = SmallVec::new();
    let mut only_a: Vec<Value> = Vec::new();
    for (ai, al) in a_present.iter().enumerate() {
        let mut paired = false;
        for (i, bl) in b_present.iter().enumerate() {
            // An actual `Error` label against a declared one whose payload is determined is the
            // boundary's question, asked by the one predicate the run asks
            // ([`error_labels_discharged`]) — and a pattern admits every label it admits, a
            // matched one included: one to one, the second `Boom` over `Boom[Reason = ?]`
            // went to the caller's row. The subtype path's covering ([`cover_present_labels`])
            // takes the pairs it admits and leaves the rest to unification: its two rows are
            // not always the actual and the declared one — an invariant parameter's row is
            // compared both ways.
            if a_is_actual || !one_to_one {
                match error_labels_discharged(kb, subst, al, bl) {
                    Some(true) => {
                        b_matched[i] = true;
                        paired = true;
                        break;
                    }
                    Some(false) if a_is_actual => continue,
                    _ => {}
                }
            }
            if one_to_one && b_matched[i] {
                continue;
            }
            if a_is_actual && bare_against_written(kb, al, bl) {
                continue;
            }
            let snapshot = subst.clone();
            if unify_types(kb, subst, al, bl) {
                b_matched[i] = true;
                paired = true;
                break;
            }
            // Restore — discard partial bindings from the failed attempt.
            *subst = snapshot;
        }
        if !paired {
            paired = a_paired
                .iter()
                .any(|&p| labels_equal_under(kb, subst, &a_present[p], al));
        }
        if paired {
            a_paired.push(ai);
        } else {
            only_a.push(al.clone());
        }
    }
    let mut only_b: Vec<Value> = Vec::new();
    for (i, bl) in b_present.iter().enumerate() {
        if b_matched[i] {
            continue;
        }
        let copy = (0..b_present.len())
            .any(|j| b_matched[j] && labels_equal_under(kb, subst, &b_present[j], bl));
        if !copy {
            only_b.push(bl.clone());
        }
    }
    (only_a, only_b)
}

/// Proposal 071 §1.5 — does the declared `Error` label `declared` discharge the actual
/// `actual`? `None` where this is not the question: either is no `Error` label, or the declared
/// payload, or the actual one, is not determined — it holds a variable the call still binds,
/// or a parameter (`Error.T`, a row slot's label written bare), which unification pairs as
/// before — or the declared label is the bare `Error`, which takes a label at any payload.
/// Otherwise the boundary's answer ([`pattern_discharges`]), which is the run's: an actual
/// payload is discharged where the declared one, read as a type pattern, admits it, and a bare
/// actual `Error`, raised at a type not known, only by the pattern `?`.
pub(super) fn error_labels_discharged(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    actual: &Value,
    declared: &Value,
) -> Option<bool> {
    let error = kb.error_sort_sym?;
    let pattern = error_payload(kb, error, declared)??;
    let raised = error_payload(kb, error, actual)?;
    let pattern = walk_type_deep_value(kb, subst, &pattern);
    if !type_is_determined(kb, &pattern) {
        return None;
    }
    Some(match raised {
        None => is_pattern_slot(kb, &pattern),
        Some(raised) => {
            // A payload holding a variable the pairing binds (an eta'd `zq[Q]`'s `Error[Q]`)
            // is unified as before.
            let raised = walk_type_deep_value(kb, subst, &raised);
            if !type_is_determined(kb, &raised) {
                return None;
            }
            pattern_discharges(kb, &pattern, &raised)
        }
    })
}

/// The payload of an `Error` label, a guarded one read as its label: `None` where `label` is
/// no `Error` label, `Some(None)` for the bare `Error`.
fn error_payload(kb: &KnowledgeBase, error: Symbol, label: &Value) -> Option<Option<Value>> {
    let guarded = guarded_effect_label(kb, label);
    let label = guarded.as_ref().unwrap_or(label);
    effect_label_names_sort(kb, label, error).then(|| extract_type_param(kb, label, "T"))
}

/// Does a row that declares `declared` admit the label `incurred`? For an `Error` label it
/// does where a boundary at the declared payload catches the incurred one (071 §1.5): the
/// declared payload read as a type pattern, the bare `Error` being the pattern `?`, which
/// admits a label at any payload. `false` for every other label.
pub(super) fn error_label_admits(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    declared: &Value,
    incurred: &Value,
) -> bool {
    let Some(error) = kb.error_sort_sym else {
        return false;
    };
    match (error_payload(kb, error, declared), error_payload(kb, error, incurred)) {
        (Some(None), Some(_)) => true,
        (Some(Some(_)), Some(_)) => {
            error_labels_discharged(kb, subst, incurred, declared) == Some(true)
        }
        _ => false,
    }
}

/// Is the ACTUAL label `a` its sort written bare and the expected `b` the same sort applied
/// (`Error` against `Error[Boom]`)? A label is compared as written (§8.1): the bare one raises at
/// a type not known, which a boundary at `Boom` does not catch, so it pairs with no specific
/// label and stays for the row's tail. The other way about it pairs: an expected `Error` takes
/// a label at any payload (`E = Error` takes `{Error[Bool]}`).
fn bare_against_written(kb: &KnowledgeBase, a: &Value, b: &Value) -> bool {
    let TypeHead::SortRef(s) = type_head(kb, a) else {
        return false;
    };
    if kb.type_param_syms_of(s).is_empty() {
        return false;
    }
    matches!(type_head(kb, b), TypeHead::Parameterized { base } if same_sort_canonical(kb, base, s))
}

/// Are two labels of one row equal under `subst`, walked deep — a binding made inside an
/// argument (`Error[T = ?Q]`, `?Q := Foo`) included, which [`resolved_labels_equal`]'s
/// top-level walk does not see.
fn labels_equal_under(kb: &mut KnowledgeBase, subst: &Substitution, x: &Value, y: &Value) -> bool {
    let x = walk_type_deep_value(kb, subst, x);
    let y = walk_type_deep_value(kb, subst, y);
    views_structurally_equal(kb, &x, &y)
}

/// Bind a row-tail variable to a synthesized EffectExpression representing
/// `extra_labels ++ (open(t1) ++ … ++ open(tn) | empty_row)`.
///
/// `tail` is the open()'s tail field (a `Term::Var(Var::Global(vid))` in
/// practice). The binding `vid := merge(present(l1), …, merge(present(ln),
/// <open(t1) … open(tn) or empty_row>))` plays the role of the row-rewrite
/// equation: subsequent `decompose_effect_row` calls that walk through the
/// substitution recover the labels and the new tail positions.
///
/// When `final_tails` is empty, the tail closes (`empty_row`); with one
/// `fresh`, it stays open and `fresh` becomes the shared extension
/// point between two open rows. With several, the row is their union: the caller's own
/// rows a callback raises ([`infer_discharged_row_tails`]).
///
/// **WI-336 — Var-variant gating**. Only `Var::Global` row tails are
/// bindable:
///
/// - `Var::Rigid` represents a forall-Skolem — the universally-quantified
///   row whose contents are unknown to this scope. We can't bind it (it's
///   a constant to the unifier) and we can't safely claim it equals
///   `empty_row` or any specific shape on the basis of a "no-op" binding;
///   either side could instantiate `Rigid` to a row that contradicts the
///   caller's claim. Reject.
/// - `Var::DeBruijn` shouldn't appear in a resolved (post-`with_fresh_vars`)
///   context; the typer opens binders before this is reached. Treat as a
///   schema error and reject.
/// - A non-`Var` tail is defensive only — `decompose_effect_row` returns
///   `Some(tail)` only for `Term::Var` nodes. If a malformed input
///   somehow reaches here, accept only the literal no-op (no extras, no
///   final tail) so the algorithm degrades gracefully.
///
/// Currently latent for v1a (the typer never produces Rigid/DeBruijn
/// effect-row tails), but the v1b lacks-constraint + polymorphic-row work
/// will introduce universally-quantified row variables in arrow.effects
/// positions — at which point the pre-WI-336 fallback would silently
/// accept unsoundly.
pub(super) fn bind_row_tail(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    tail: TermId,
    extra_labels: &[Value],
    final_tails: &[TermId],
) -> bool {
    let vid = match kb.get_term(tail) {
        Term::Var(Var::Global(vid)) => *vid,
        // WI-336: forall-quantified (Rigid) or unopened DeBruijn tail —
        // not bindable, and the "would-be-no-op" assumption isn't safe.
        Term::Var(Var::Rigid(_)) | Term::Var(Var::DeBruijn(_)) => return false,
        // Non-Var tail: decompose_effect_row only returns Var for the
        // tail slot, so this is defensive against a malformed input.
        // Accept only a literal no-op.
        _ => return extra_labels.is_empty() && final_tails.is_empty(),
    };

    // WI-328: lacks-constraint check. Any present label flowing INTO this
    // tail (via `extra_labels`) must not be one the tail is constrained to
    // lack (`ρ lacks e`). If `vid lacks e` and the binding would present
    // `e`, the row would carry a forbidden effect — reject the binding
    // (this is the "{Error | ρ} with ρ-lacks-Error fails" impossibility).
    // WI-20260929-0RP29: and a lacked row variable the continuation IS (a flexible tail
    // aliasing the rigid `R` it lacks). What cannot be SHOWN outside a lacked rigid row — a
    // label beside it — is not decided here: the relation and the callback validator decide
    // it, which see the flowing row's own absences ([`row_unshown_outside_lacked`]).
    let vid_lacks = subst.lacks_of(vid);
    if row_violates_lacks(kb, subst, extra_labels, final_tails, &vid_lacks) {
        return false;
    }

    // A label on the term carrier joins a term row. One that rides another carrier —
    // written through an alias, rebuilt around one, or holding a value (`Modify[r]`) — makes
    // the row an occurrence, built as [`make_arrow_value`] builds an inferred row and bound
    // by `bind_value`: refused, the callee's row variable stayed unbound — "expected a type
    // for 'Rho', got unconstrained" — on a callback whose row names `Error[Oth]` over
    // `sort Oth = Other` (MEASURED).
    //
    // A LABEL THAT HOLDS A VALUE IS BOUND AS ANY OTHER, WHATEVER IT RIDES (WI-20261013-1TJQH).
    // It was refused here on every carrier but the term one, so which callback's row a callee's
    // row parameter was inferred from turned on how the callback was written: `run(q, lambda
    // (k) -> put(r, 5))` was refused where the same lambda under a written arrow type ran, and
    // that one was refused again once an alias stood in the annotation (MEASURED). What the
    // refusal held up was something else — a label over a parameter of the CALLBACK ITSELF,
    // which a row variable standing outside the callback's arrow cannot take — and is said by
    // what the label names: a callback parameter's place just below, which is such a binder
    // wherever it is read, and every other binder out of scope where a call knows what is in
    // scope ([`callback_at_slot`], which makes the slot's row variable lack it, so the lacks
    // check above reads it).
    if extra_labels.iter().any(|l| label_over_callback_binder(kb, l)) {
        return false;
    }
    // WI-337: bootstrap-safety — `decompose_effect_row`'s bare-Var
    // path (line ~5535) returns a `Var::Global` tail without ever
    // resolving any `EffectExpression` symbol, so we can reach here
    // on a KB whose prelude isn't registered. The builders below all
    // call panic-on-miss `resolve_symbol`. Probe the symbols first;
    // if any are missing, reject the binding (sound — we can't
    // synthesize the inner term, so we can't claim the bind holds).
    if [EffectCtor::EmptyRow, EffectCtor::Open, EffectCtor::Present, EffectCtor::Merge]
        .into_iter()
        .any(|c| kb.try_effect_ctor_sym(c).is_none())
    {
        return false;
    }

    // `extra_labels` folded over the continuation, on the term carrier where every label
    // rides one ([`row_expr_from_parts`]).
    let row = row_expr_from_parts(kb, extra_labels, &[], final_tails);
    match &row {
        Value::Term { id, .. } => {
            if occurs_in(kb, vid, *id) {
                return false;
            }
            subst.bind(kb, vid, *id);
        }
        _ => {
            if occurs_in_view(kb, vid, &row) {
                return false;
            }
            subst.bind_value(kb, vid, row);
        }
    }
    if subst.is_contradiction() {
        return false;
    }

    // WI-328: propagate this tail's lacks set onto the fresh continuation.
    // `ρ = extra_labels ∪ open(fresh)` and `ρ lacks L` (the extras were
    // already checked clean above) implies `fresh lacks L` — otherwise a
    // later binding of `fresh` could smuggle a forbidden effect back into
    // the row through the shared tail. Closed continuations (no final
    // tail) have no tail to carry the constraint, and that's sound: the
    // row is now fully determined and the extras passed the lacks check.
    if !vid_lacks.is_empty() {
        for &ft in final_tails {
            if let Term::Var(Var::Global(fresh_vid)) = kb.get_term(ft) {
                let fresh_vid = *fresh_vid;
                subst.add_lacks(fresh_vid, vid_lacks.iter().cloned());
            }
        }
    }
    true
}

/// Does `label` hold a value rooted at a CALLBACK PARAMETER's place (`Modify[f.x]`, `Modify[f.x
/// .contents]`)? Such a place names something in the row of its own arrow only
/// ([`unify_denoted_view`]'s invariant), so no row variable declared outside that arrow can
/// stand for a row holding it: [`bind_row_tail`] binds none to one. Read off the label, on any
/// carrier — two declared signatures meet with no call between them, where a member is fitted
/// to its spec: `each[EffP](…, f: (k: …) -> … @ {EffP})` is no member of a spec whose slot
/// reads `@ {Modify[k]}`.
fn label_over_callback_binder(kb: &KnowledgeBase, label: &Value) -> bool {
    // Most labels hold no value (`Error[String]`): asked first, on the view, so that an
    // ordinary row pays no classification here.
    view_bears_denoted(kb, label)
        && type_any_part(kb, label, &|te| match te {
            TypeExtractor::Denoted(inner) => {
                Some(place_head_sym(kb, inner).is_some_and(|place| {
                    kb.kinds(place).is_place(crate::intern::SymbolKind::CallbackParam)
                }))
            }
            _ => None,
        })
}

/// WI-328 — does presenting `label` violate any `lacks` constraint in
/// `lacked`? A present label conflicts with a lacked label when the two
/// effect types unify (`Error` vs `Error`; `Modify[c]` vs `Modify[c]`; a
/// parameterized `Modify[?x]` lacked vs a concrete `Modify[c]` presented).
/// The probe unifies on a CLONE of `subst` so a match leaves no bindings
/// behind — the caller is deciding whether to reject the row, not
/// committing the label pairing.
///
/// **WI-341 coupling**: for a value-carrying label like `Modify[c]`, this
/// comparison (and v1a's `pair_present_labels`/`cover_present_labels`) works
/// only because the value occurrence `c` is currently flattened to a
/// hash-consed `denoted(value: Ref(c))`, so two `Modify[c]` share a TermId
/// and `unify_types` matches them. When `denoted` migrates to carry a real
/// `Rc<NodeOccurrence>` (per its `sort.anthill` schema), this must become
/// occurrence-aware — same change for the v1a label sites. See WI-341.
fn label_violates_lacks(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    label: &Value,
    lacked: &[Value],
) -> bool {
    for l in lacked {
        let mut probe = subst.clone();
        if unify_types(kb, &mut probe, label, l) {
            return true;
        }
    }
    false
}

/// WI-328 — register a row side's `absent` labels as `lacks` constraints on
/// that side's tail variable. Absents on a *closed* row (no tail) are
/// dropped: there is no tail to carry the constraint, and any cross-row
/// attempt to present a label the closed row forbids is already rejected by
/// the presence-pairing step (a forbidden label appears as an unabsorbable
/// extra). Only `Var::Global` tails carry lacks (Rigid/DeBruijn are
/// non-bindable per WI-336, so a lacks on them is unobservable).
fn register_row_lacks(
    kb: &KnowledgeBase,
    subst: &mut Substitution,
    tail: Option<TermId>,
    absent: &[Value],
) {
    if absent.is_empty() {
        return;
    }
    if let Some(t) = tail {
        if let Term::Var(Var::Global(vid)) = kb.get_term(t) {
            subst.add_lacks(*vid, absent.iter().cloned());
        }
    }
}

/// Allocate a fresh row-tail variable for the both-open arm of
/// [`unify_effect_rows`] / [`subtype_effect_rows`].
///
/// **WI-338 F9 known cost**: each call permanently increments
/// `kb.next_var` and inserts a new `Term::Var` into the hash-cons store.
/// The fresh var is bound in a local substitution that is typically
/// discarded after `arrow_compatible` returns — so the var ends up
/// orphaned but never observable. For long-running typer sessions
/// (language server, repeated batch checks) the VarId space grows
/// monotonically. Acceptable in practice today; if it ever becomes a
/// measured concern, possible mitigations:
///
/// - **memoize** `subtype_effect_rows` / `unify_effect_rows` results on
///   `(actual_effects, expected_effects)` so repeat queries don't
///   re-allocate;
/// - maintain a **free-list** of fresh row-tail vars on `KnowledgeBase`,
///   returning to the pool when a local substitution is dropped.
///
/// Both are out of scope for v1a hardening. This helper consolidates
/// the four pre-WI-338 inline allocation sites into one place so the
/// future fix has a single point of change.
/// A row as a type, `effects_rows(…)`, presenting `present`, absenting `absent` and open
/// at `tails` (closed where there is none), on the carrier [`row_expr_from_parts`] builds it on.
pub(super) fn row_type_from_parts(
    kb: &mut KnowledgeBase,
    present: &[Value],
    absent: &[Value],
    tails: &[TermId],
) -> Value {
    match row_expr_from_parts(kb, present, absent, tails) {
        Value::Term { id, .. } => Value::term(kb.make_effects_rows_type(id)),
        other => {
            let span = crate::kb::node_occurrence::empty_span();
            let child = value_to_type_child_at(kb, &other, span, None);
            Value::Node(kb.make_effects_rows_occ(child, span, None))
        }
    }
}

/// A row's inner expression: the `present` and `absent` atoms folded right over the
/// continuation — `open(tail)` for each tail, `empty_row` where there is none. On the term
/// carrier where every label rides one, on an occurrence otherwise (a label written through
/// an alias, rebuilt around one, or holding a value, `Modify[r]`). The one fold, read by
/// [`bind_row_tail`] for a row variable's binding and by [`row_type_from_parts`] for a row.
fn row_expr_from_parts(
    kb: &mut KnowledgeBase,
    present: &[Value],
    absent: &[Value],
    tails: &[TermId],
) -> Value {
    let on_terms = present
        .iter()
        .chain(absent)
        .all(|l| matches!(l, Value::Term { .. }));
    if on_terms {
        let mut row = kb.make_effect_expression_empty_row();
        for (i, &tail) in tails.iter().rev().enumerate() {
            let open = kb.make_effect_expression_open(tail);
            row = if i == 0 { open } else { kb.make_effect_expression_merge(open, row) };
        }
        for label in absent.iter().rev() {
            let atom = kb.make_effect_expression_absent(label.expect_term());
            row = kb.make_effect_expression_merge(atom, row);
        }
        for label in present.iter().rev() {
            let atom = kb.make_effect_expression_present(label.expect_term());
            row = kb.make_effect_expression_merge(atom, row);
        }
        return Value::term(row);
    }
    let span = crate::kb::node_occurrence::empty_span();
    let mut row = kb.make_empty_row_occ(span, None);
    for (i, &tail) in tails.iter().rev().enumerate() {
        let open = kb.make_open_occ(TypeChild::Interned(tail), span, None);
        row = if i == 0 {
            open
        } else {
            kb.make_merge_occ(TypeChild::Node(open), TypeChild::Node(row), span, None)
        };
    }
    for label in absent.iter().rev() {
        let child = value_to_type_child_at(kb, label, span, None);
        let atom = kb.make_absent_occ(child, span, None);
        row = kb.make_merge_occ(TypeChild::Node(atom), TypeChild::Node(row), span, None);
    }
    for label in present.iter().rev() {
        let child = value_to_type_child_at(kb, label, span, None);
        let atom = kb.make_present_occ(child, span, None);
        row = kb.make_merge_occ(TypeChild::Node(atom), TypeChild::Node(row), span, None);
    }
    Value::Node(row)
}

fn fresh_row_tail_var(kb: &mut KnowledgeBase) -> TermId {
    let fresh_sym = kb.intern("?rho");
    let fresh_vid = kb.fresh_var(fresh_sym);
    kb.alloc(Term::Var(Var::Global(fresh_vid)))
}

/// WI-307 v1a row unification — the Rémy/Lindley-Cheney algorithm on
/// `effects_rows(EffectExpression)` payloads.
///
/// 1. Decompose each row into (present, tail, absent) through the current
///    substitution.
/// 2. Pair common labels by greedy unification (canonical sort makes the
///    parallel order natural).
/// 3. Resolve tails:
///    - both closed, no extras → trivially unify;
///    - both closed but extras present → reject (sets differ);
///    - one open, the other closed → other-side extras absorbed by the
///      open tail, closing it;
///    - both open → fresh shared tail `?ρ'`; each side's tail binds to its
///      own extras + `open(?ρ')`.
///
/// **Lacks-constraints (WI-328 / v1b)** — `absent` labels (`-e`) are
/// registered as `lacks` constraints on each side's tail
/// (`register_row_lacks`) before step 3; `bind_row_tail` then rejects any
/// present label flowing into a tail that lacks it, and propagates the
/// lacks set onto fresh shared tails so the constraint survives further
/// unification.
pub(super) fn unify_effect_rows<EA: TermView, EB: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_effects: &EA,
    b_effects: &EB,
) -> bool {
    relate_effect_rows(kb, subst, a_effects, b_effects, false)
}

/// WI-326 v1a row subtyping — the covariant directional analog of
/// [`unify_effect_rows`], mirroring its decompose/pair/tail-bind pipeline
/// ([`decompose_effect_row`], [`pair_present_labels`], [`bind_row_tail`])
/// but asymmetric: `actual <: expected` iff actual's effect *set* is a
/// subset of expected's. The body is [`relate_effect_rows`] with `a` the actual row and
/// `b` the expected one, so `only_a` / `only_b` below are its names. Specifically:
///
/// - `only_a` (labels actual has but expected doesn't) must be absorbed
///   by expected's open tail; with expected closed, that's a hard reject.
/// - `only_b` (labels expected has but actual doesn't) are always fine
///   under subset — expected can advertise effects the actual doesn't use.
///   If actual is open, expected's extras are absorbed by actual's tail
///   (the row-rewrite equation that makes actual reach expected's labels).
/// - Actual open + expected closed: actual's tail must close to
///   `empty_row` (actual can't carry unknown extras beyond expected's
///   finite set).
/// - Both open: the unify case applies as-is — a fresh shared tail
///   accommodates either side's extras; once both rows extend through it,
///   the sub relation holds.
/// - A RIGID tail is no open tail: it is bound by nothing and takes nothing. An actual
///   the expected labels cover, whose every tail is a rigid tail of the expected row,
///   is a subset as it stands (`{} <: {R}`, `{R} <: {Error[Foo], R, Q}`) and is answered
///   before the arms above, which would ask a rigid tail to take the difference.
///
/// The `subst` argument is the caller's THREADED substitution, not a scratch: since
/// WI-335 [`arrow_compatible_view`] and [`types_compatible`] pass their own, so a row
/// variable bound here is visible to the sibling param / result / effects checks of the
/// same comparison (a local scratch let each reason in isolation and accept arrows whose
/// shared row variable had no consistent binding). A caller whose question must not
/// commit bindings passes a σ of its own — the lattice checks allocate a fresh one per
/// direction. This doc said "a local scratch, allocated by `arrow_compatible_view`" until
/// WI-20260923-N3W68.
pub(super) fn subtype_effect_rows<EA: TermView, EB: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    actual_effects: &EA,
    expected_effects: &EB,
) -> bool {
    relate_effect_rows(kb, subst, actual_effects, expected_effects, true)
}

/// WI-20260923-32XFQ — the one body of [`unify_effect_rows`] (`directional = false`, `b` is
/// the other row) and [`subtype_effect_rows`] (`true`, `a` the actual and `b` the expected
/// row), which spelled it twice. The fast path, the decompose, the lacks registration, the
/// multi-tail arm and the both-open arm ([`bind_both_open_tails`]) are one code; the flag
/// decides EXACTLY five things, each marked `DIRECTIONAL` below — the label pairing, the
/// multi-tail flag (the one [`multi_tail_rows_compat`] already took), and three tail arms.
/// WI-20261103-JGW88 — each of `tails` that is the instance member a `requires` clause leaves
/// unwritten, taken out with the one of `labels` that is its projection
/// ([`atom_is_projected_instance_member`]); see [`relate_effect_rows`].
fn cancel_instance_member_tails(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    tails: &mut Vec<TermId>,
    labels: &mut Vec<Value>,
) {
    if labels.is_empty() {
        return;
    }
    tails.retain(|&t| {
        let tail = Value::term(walk_type(kb, subst, t));
        match labels
            .iter()
            .position(|l| atom_is_projected_instance_member(kb, l, &tail))
        {
            Some(i) => {
                labels.remove(i);
                false
            }
            None => true,
        }
    });
}

fn relate_effect_rows<EA: TermView, EB: TermView>(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_effects: &EA,
    b_effects: &EB,
    directional: bool,
) -> bool {
    // Fast path: identical hash-consed `TermId` carriers — covers the canonical
    // case where both arrows shared an effects field. (`Value::Node` carriers
    // have no O(1) identity → fall through to the structural decompose.)
    if let (BindValue::Term(x), BindValue::Term(y)) =
        (a_effects.as_bind_value(), b_effects.as_bind_value())
    {
        if x == y {
            return true;
        }
    }

    // WI-339 F13: decompose returns None on malformed input — propagate
    // as a rejection so the typer surfaces the row-shape error
    // instead of proceeding on incomplete decomposition.
    let (mut a_present, mut a_tails, a_absent) = match decompose_effect_row(kb, subst, a_effects) {
        Some(p) => p,
        None => return false,
    };
    let (mut b_present, mut b_tails, b_absent) = match decompose_effect_row(kb, subst, b_effects) {
        Some(p) => p,
        None => return false,
    };
    // WI-20261103-JGW88 — a row a `requires` clause leaves unwritten is the projection `P.E` the
    // signature writes for it: such a rigid tail of one row and that label of the other are one
    // row, which neither has left over for what follows to relate. Without it a body's `let f:
    // () -> Int64 @ {P.E} = lambda () -> Strm.step(x)` was refused "expected () -> Int64 @ {P.E},
    // got () -> Int64 @ {Strm[C = P].E}" where the body's own row check admitted the call
    // (MEASURED, /code-review).
    cancel_instance_member_tails(kb, subst, &mut a_tails, &mut b_present);
    cancel_instance_member_tails(kb, subst, &mut b_tails, &mut a_present);

    // WI-20260929-0RP29 (user decisions, 2026-10-01) — an absence over a ROW VARIABLE in the
    // expected row (`{EffP, -R}`): the actual holds neither the variable itself nor, beside a
    // rigid one, a label or another rigid row variable — unless it lacks that variable itself
    // ([`row_unshown_outside_lacked`]). Unification reads both rows so. The tails' `lacks` below
    // carry the definite half into a binding; this reads it where no tail is bound — a variable
    // already bound, a label the expected row presents itself — and the half only the two rows
    // together decide.
    if !a_absent.is_empty() || !b_absent.is_empty() {
        let b_lacked = lacked_rows(kb, subst, &b_absent);
        let a_lacked = lacked_rows(kb, subst, &a_absent);
        if row_holds_lacked_variable(kb, subst, &a_tails, &b_lacked.vars)
            || row_unshown_outside_lacked(kb, subst, &a_present, &a_tails, &b_lacked, &a_lacked)
                .is_some()
        {
            return false;
        }
        if !directional
            && (row_holds_lacked_variable(kb, subst, &b_tails, &a_lacked.vars)
                || row_unshown_outside_lacked(
                    kb, subst, &b_present, &b_tails, &a_lacked, &b_lacked,
                )
                .is_some())
        {
            return false;
        }
    }

    // WI-328: register each side's `- e` absents as `lacks` constraints on
    // that side's tail(s) BEFORE the tail-binding step, so `bind_row_tail`
    // sees them when it checks the labels flowing into each tail.
    //
    // Directional subtyping reuses the symmetric `bind_row_tail` lacks check: a label
    // absorbed into a tail that lacks it is rejected on either side. This is **sound
    // but conservative** on the open/open arm: when expected presents `e` and actual's
    // tail lacks `e` (`{-e | ρa} <: {e | ρe}`), the shared-tail step would bind `ρa` to
    // absorb `e`, which the lacks check rejects — so the pair is reported incompatible.
    // Rejecting is the safe direction (binding a lacked label into the tail would be
    // unsound); the rare genuinely-compatible directional case (route `e` only into the
    // expected side) is left for a later refinement.
    for &t in &a_tails {
        register_row_lacks(kb, subst, Some(t), &a_absent);
    }
    for &t in &b_tails {
        register_row_lacks(kb, subst, Some(t), &b_absent);
    }

    // DIRECTIONAL (1) — the pairing. Unification pairs 1-to-1. Subtyping COVERS
    // (WI-326 F1, code-review): set semantics with element subtyping lets one expected
    // label cover multiple actuals — `{red, blue} <: {Color}` where both `red`, `blue`
    // are entities of `Color` — and the 1-to-1 pairing would mark `Color` matched after
    // the first hit and reject the second.
    let (only_a, only_b) = if directional {
        cover_present_labels(kb, subst, &a_present, &b_present)
    } else {
        pair_present_labels(kb, subst, &a_present, &b_present)
    };

    // DIRECTIONAL — AN ACTUAL THE EXPECTED LABELS COVER, WHOSE EVERY TAIL IS A RIGID TAIL OF THE
    // EXPECTED ROW, IS A SUBSET OF IT, whatever those tails stand for (`{} <: {R}`, `{R} <:
    // {Error[Foo], R, Q}`): nothing flows into a tail, so nothing is bound. The arms below
    // answer by BINDING an expected tail, which a RIGID one — the enclosing operation's own row
    // — refuses: a PURE callback into a slot whose row is the caller's own (`Strm.each(s,
    // pure1)` over `f: … @ {s.E}` inside `use[R](s: Strm[E = {R}])`, a `Function[A, B, E]` slot
    // at a rigid `E`) was refused, printing two identical arrows (MEASURED; the first ran
    // before WI-20260929-0RP29 read `s.E`) — and so was a callback raising `R` itself where the
    // slot's row holds `R` beside a label or a second row (WI-20261013-450KA, MEASURED: the
    // shared tail was asked to take the expected row's extra labels, and two tails against one
    // were no equal sets). Said here wherever a tail is rigid. FLEXIBLE tails keep their arms:
    // a lone one is closed by its own, and a union of them is the multi-tail arm's to refuse
    // (`subtype_rejects_malformed_multi_tail_row`).
    if directional && only_a.is_empty() {
        let b_rigid = rigid_row_tails(kb, subst, &b_tails);
        if !b_rigid.is_empty()
            && a_tails
                .iter()
                .all(|&t| b_rigid.contains(&walk_type(kb, subst, t)))
        {
            return true;
        }
    }

    // WI-441: a row UNION (≥ 2 tails, `{E, EffP}`) takes the dedicated
    // multi-tail arm — equal tail sets or the bare-flexible wholesale absorb.
    // DIRECTIONAL (2) — its own flag.
    if a_tails.len() > 1 || b_tails.len() > 1 {
        let a_inner = row_inner_value(kb, subst, a_effects);
        let b_inner = row_inner_value(kb, subst, b_effects);
        return multi_tail_rows_compat(
            kb,
            subst,
            a_inner,
            b_inner,
            (&a_present, &a_tails, &a_absent),
            (&b_present, &b_tails, &b_absent),
            &only_a,
            &only_b,
            directional,
        );
    }
    let a_tail = a_tails.first().copied();
    let b_tail = b_tails.first().copied();

    match (a_tail, b_tail) {
        // DIRECTIONAL (3) — both closed. Unification needs the two label sets equal;
        // subtyping needs only actual's extras empty (actual ⊆ expected labels), since
        // expected's extras are fine under subset semantics.
        (None, None) => only_a.is_empty() && (directional || only_b.is_empty()),
        // DIRECTIONAL (4) — `a` closed, `b` open. `b`'s tail absorbs `a`'s extras, closing
        // it. Under unification `a` has no tail to absorb `b`'s extras, so those must be
        // empty; under subtyping they are already in expected's known set and constrain
        // nothing.
        (None, Some(b_t)) => {
            // (Unification's reading — the only one with a failing path in this arm.)
            // WI-329 CONSIDERED BINDING HERE AND MEASURED THAT IT IS WRONG. A handler's
            // discharge wants `ρ := only_a` on exactly this arm's FAILING path (the body
            // does not perform the handled label), and binding before the `return` looks
            // free because it is the same `bind_row_tail` the success path performs. It
            // is not free: this relation runs once PER ARGUMENT with its boolean
            // DISCARDED, so a tail shared by two parameters gets closed by whichever
            // argument reaches it first. MEASURED — `two[Rho](a: () -> Int64 @
            // {Error[Int64], Rho}, b: () -> Int64 @ {Rho})` applied to a pure `a` and a
            // `{Clock}` `b` stops loading, because `a` closes `Rho` to `{}` before `b`
            // can contribute `Clock`. The discharge inference therefore belongs where
            // every argument's contribution is known: [`infer_discharged_row_tails`],
            // run once after the arg-unify loops. Leave this relation an EQUALITY that
            // does not leak bindings on refusal (the discipline `pair_present_labels`
            // states for the same reason).
            //
            // THE SUCCESS PATH BELOW CLOSES THE TAIL (`bind_row_tail(…, &[])`) at the least
            // row this one pair needs, which is the equality's answer and the wrong one for
            // a tail two callback slots share: the first argument decided it, and the same
            // `two[Rho]` at an ERRORING `a`, or with no handled label at all, was refused
            // (WI-20260820-RDNS4). So a call's argument loops do not bring a callback's row
            // here where the discharge inference solves the slot's tail
            // ([`slot_at_argument_row`]).
            if !directional && !only_b.is_empty() {
                return false;
            }
            bind_row_tail(kb, subst, b_t, &only_a, &[])
        }
        // DIRECTIONAL (5) — `a` open, `b` closed. `b` can absorb nothing through a tail,
        // so `a`'s extras must be empty either way. `a`'s tail then closes to `b`'s extras
        // under unification, and to the EMPTY row under subtyping: actual can't carry
        // unknown extras beyond expected's finite set.
        (Some(a_t), None) => {
            if !only_a.is_empty() {
                return false;
            }
            let closing: &[Value] = if directional { &[] } else { &only_b };
            bind_row_tail(kb, subst, a_t, closing, &[])
        }
        (Some(a_t), Some(b_t)) => bind_both_open_tails(kb, subst, a_t, b_t, &only_a, &only_b),
    }
}

/// The both-open arm of [`relate_effect_rows`], the same in both relations: once both tails
/// link through one shared continuation, the two rows agree on one set, which is what
/// unification asks and all that subtyping asks.
fn bind_both_open_tails(
    kb: &mut KnowledgeBase,
    subst: &mut Substitution,
    a_t: TermId,
    b_t: TermId,
    only_a: &[Value],
    only_b: &[Value],
) -> bool {
    let a_walked = walk_type(kb, subst, a_t);
    let b_walked = walk_type(kb, subst, b_t);
    // WI-334: a shared row var (a_walked == b_walked). Two distinct `bind_row_tail` calls
    // would each try to bind the same VarId to two structurally different terms
    // (`only_b ++ open(fresh)` vs `only_a ++ open(fresh)`) — contradicting subst.bind,
    // returning false even for valid pairs. Bind once with the union of both extras
    // instead: A's set = a_present ∪ K, B's set = b_present ∪ K, where K is the shared
    // tail. Binding K to {only_a ∪ only_b | fresh} makes both rows agree on the same set
    // (the labels already matched — paired under unification, covered under subtyping).
    if a_walked == b_walked {
        if only_a.is_empty() && only_b.is_empty() {
            return true;
        }
        let fresh_var = fresh_row_tail_var(kb);
        let mut all_extras: Vec<Value> = Vec::with_capacity(only_a.len() + only_b.len());
        all_extras.extend(only_a.iter().cloned());
        all_extras.extend(only_b.iter().cloned());
        return bind_row_tail(kb, subst, a_walked, &all_extras, &[fresh_var]);
    }
    // WI-441: tail-to-tail aliasing when ONE side's tail is a RIGID
    // (forall-Skolem) row var — the FORWARDING shape (`find(rest,
    // pred)` / `Stream.find(iterator(c), pred)` passes the enclosing
    // op's callback straight through, its row tail rigidified by the
    // body check). The rigid is un-bindable (WI-336), so the
    // symmetric fresh-tail step below would fail and leave the
    // callee's row param unconstrained. With no extras to push INTO
    // the rigid side, the flexible tail simply ALIASES the rigid
    // (a flexible var solves TO a rigid, the ordinary direction).
    // Under subtyping (actual ⊆ expected) that reads: a rigid ACTUAL tail can't absorb
    // expected's extras (require none) and the flexible expected tail aliases it;
    // symmetric for a rigid EXPECTED tail.
    // Note: the flexible side's lacks are not propagated onto the
    // rigid continuation (`bind_row_tail` propagates onto `Global`
    // continuations only) — the rigid's constraints are enforced at
    // its own instantiation site.
    let a_rigid = matches!(kb.get_term(a_walked), Term::Var(Var::Rigid(_)));
    let b_rigid = matches!(kb.get_term(b_walked), Term::Var(Var::Rigid(_)));
    match (a_rigid, b_rigid) {
        (true, false) if only_b.is_empty() => {
            return bind_row_tail(kb, subst, b_walked, only_a, &[a_walked]);
        }
        (false, true) if only_a.is_empty() => {
            return bind_row_tail(kb, subst, a_walked, only_b, &[b_walked]);
        }
        // Two DISTINCT rigids (the a_walked == b_walked case returned
        // above) never alias; a rigid that must absorb extras fails.
        (true, _) | (_, true) => return false,
        (false, false) => {}
    }
    // Distinct tails: fresh shared tail var ρ'. Both sides extend
    // their respective labels and end in `open(ρ')` — afterward a
    // future decompose_effect_row reveals (only_a + only_b) as
    // present labels with shared tail ρ'. The symmetric Rémy fresh-tail step.
    let fresh_var = fresh_row_tail_var(kb);
    bind_row_tail(kb, subst, a_t, only_b, &[fresh_var])
        && bind_row_tail(kb, subst, b_t, only_a, &[fresh_var])
}
