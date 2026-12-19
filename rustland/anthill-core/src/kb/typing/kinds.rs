//! WI-20261124-H31PJ — THE KIND OF A TYPE PARAMETER, AND WHETHER A WRITTEN SUBSTITUTION FOR IT
//! IS OF THAT KIND (kernel-language §5.2, *A substitution is of its parameter's kind*; decided with
//! the user 2026-12-19).
//!
//! A kind is a CONSTRAINT on a type parameter, which is a logical variable like any other. A row
//! is a `Type` (`TypeExtractor.EffectsRows` is one of its forms), so a type parameter (`sort T =
//! ?`) writes no constraint and takes any type, a row included (`Option[T = E]` over a row `E`).
//! An effect-row parameter (`effects E = ?`) is `sort E = ?` with `requires EffectsRuntime[Effects
//! = E]`: its value is an effect or a row, and that requirement is checked where every
//! requirement is. A higher-kinded parameter (`F[T]`) takes a constructor leaving open the
//! parameters it declares, BY NAME; whether each is a row is not judged against the slot's
//! (proposal 074 stage 8's G1, which did, is withdrawn). [`param_kind`] reads a parameter's
//! kind, and [`judge_at`] reads a value AT a kind and says how it does not fit.
//!
//! A VALUE IS READ AT THE KIND, not classified on its own, and that is the one thing a reader of
//! this module must not undo: a sort written with parameters left out (`List`, `Pair[Int64]`) is,
//! at a type parameter, that sort with them open (`Option[List]` is `Option[T = List[T = ?]]`,
//! §8.1), and at a higher-kinded parameter the constructor over them.
//!
//! [`judge_at`]'s callers are every place a substitution is WRITTEN — the written-binding census
//! ([`check_written_row_bindings`]: a type in any position, an alias, a `provides` / `requires`
//! clause and condition, an operation's own `requires`), a `provides` clause's constructor
//! ([`check_provision_constructors`]) and a call's bracket (`slots.rs`). An effect-row
//! parameter's constraint is checked apart, where requirements are, at what a call, a
//! construction or a function value binds it to ([`check_call_effect_rows`]), written there
//! or inferred.
//!
//! An operation's own type parameter that declares no parameters of its own (`[R]`) declares no
//! kind either: it is a row where its signature writes it at an effect position — its effects,
//! after an arrow's `@`, inside a row — or at a row slot of its `requires`
//! ([`op_param_used_at_row`]), read off the stored signature once every sort is loaded, and a
//! type otherwise. Written as another sort's row parameter (`-> Eff[E = R]`) it is no row: that
//! sort's requirement is checked where the sort is applied.

use super::*;

/// The kind of a type parameter (kernel-language §5.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// A type: `sort T = ?`, and an operation's `[T]` written at no row. Any type, a row
    /// included.
    Type,
    /// An effect row: `effects E = ?`, an operation's `[E]` written at a row, and a parameter of
    /// a higher-kinded one that a row is written at (G1). Its value is an effect or a row.
    Row,
    /// A higher-kinded parameter (`M` of `sort Mon[M[T]]`): a constructor leaving open exactly
    /// the parameters it declares, BY NAME (`T`), each of the kind here, in its declaration
    /// order — an application of the parameter binds them by name, as any application does
    /// (WI-20261124-H31PJ, superseding proposal 074's H4, which lined them up by order).
    Constructor(Vec<Kind>),
}

impl Kind {
    /// The kind as the object of "which takes …": `a type`, `an effect row`, `a constructor
    /// leaving `T` open (`M[T]`)`. `param` names a constructor's slot and its parameters.
    pub(crate) fn takes(&self, kb: &KnowledgeBase, param: Symbol) -> String {
        match self {
            Kind::Type => "a type".to_string(),
            Kind::Row => "an effect or an effect row".to_string(),
            Kind::Constructor(_) => {
                let name = short_name_of(kb.local_name_of(param));
                let slots: Vec<&str> = kb
                    .type_param_syms_of(param)
                    .iter()
                    .map(|q| short_name_of(kb.local_name_of(*q)))
                    .collect();
                let open: Vec<String> = slots.iter().map(|q| format!("`{q}`")).collect();
                format!(
                    "a constructor leaving {} open (`{name}[{}]`), whose parameters an application \
                     binds by name",
                    open.join(", "),
                    slots.join(", "),
                )
            }
        }
    }
}

/// The kind of the type parameter `param`, read off its declaration: a constructor where it
/// declares parameters of its own ([`is_higher_kinded_param`]), each member of the kind it has
/// (a row by use, [`hk_row_members`]); a row where its owner's `EffectsRuntime` anchor names it
/// (`effects E = ?`, [`sort_param_sym_is_effect_row`]), and the anchor's own `Effects`; a type
/// otherwise.
///
/// An OPERATION's own parameter that declares none of its own is a row where its signature writes
/// it at one ([`op_param_used_at_row`]). `None` where `param` has no declaring scope, or is an operation's
/// parameter its record does not hold.
pub(crate) fn param_kind(kb: &mut KnowledgeBase, param: Symbol) -> Option<Kind> {
    if is_higher_kinded_param(kb, param) {
        let rows = hk_row_members(kb, param);
        let members: Vec<Symbol> = kb.type_param_syms_of(param).to_vec();
        let kinds = members
            .iter()
            .map(|m| {
                if is_higher_kinded_param(kb, *m) {
                    param_kind(kb, *m).unwrap_or(Kind::Type)
                } else if rows.contains(m) {
                    Kind::Row
                } else {
                    Kind::Type
                }
            })
            .collect();
        return Some(Kind::Constructor(kinds));
    }
    let scope = kb.symbols.declaring_scope(param)?;
    // An operation's own parameter declares no kind: it is a row where its signature writes it
    // at one ([`op_param_used_at_row`]), a type otherwise.
    if scope.is_operation() {
        let at_row = op_param_used_at_row(kb, scope.owner(), param)?;
        return Some(if at_row { Kind::Row } else { Kind::Type });
    }
    // THE ANCHOR'S OWN PARAMETER IS A ROW: `effects E = ?` is `sort E = ?` with `requires
    // EffectsRuntime[Effects = E]`, so a binding of `Effects` is what DECLARES a row, and is
    // one. Read as its declaration alone (`sort Effects = ?`), a type, every row parameter of
    // the standard library was refused at its own anchor.
    if is_effects_runtime(kb, scope.owner()) || sort_param_sym_is_effect_row(kb, scope.owner(), param) {
        Some(Kind::Row)
    } else {
        Some(Kind::Type)
    }
}

/// The type parameter a written value IS, where it is one: its canonical variable (a sort's
/// parameter in its own scope, `Term::Var`), the skolem a body reads it at, or its own name (an
/// operation's bracket parameter in a contract clause, which the goal converter leaves a
/// `SortRef`).
fn param_of_value(kb: &mut KnowledgeBase, v: &Value) -> Option<Symbol> {
    // A rigid on either carrier: a term's variable, or the value's own.
    if let TypeHead::Skolem(rv) = type_head(kb, v) {
        return kb.rigid_carrier(rv);
    }
    if let Some(vid) = kb.value_global_var(v) {
        return kb.type_param_of_canonical_var(vid);
    }
    match extract_type(kb, v) {
        TypeExtractor::SortRef(s) if is_sort_param_symbol(kb, s) => Some(s),
        _ => None,
    }
}

/// Is `v` an effect row as written — `{…}`, or a bare row expression?
fn is_written_row(kb: &mut KnowledgeBase, v: &Value) -> bool {
    value_is_bare_effect_expr(kb, v) || matches!(extract_type(kb, v), TypeExtractor::EffectsRows(_))
}

/// How a substitution is not of its parameter's kind ([`judge_at`]).
#[derive(Clone, Debug)]
pub(crate) enum KindMisfit {
    /// At a higher-kinded parameter, what is no constructor: a row, an arrow, a tuple, a type
    /// parameter (`requires Mon[M = X]`, `X` a type) or a variable of no parameter.
    NotAConstructor { is: &'static str },
    /// At a higher-kinded parameter, a constructor that does not leave open exactly the slot's
    /// parameters by name: `Int64`, `Option[Int64]` and `Self` leave none for `M[T]`, `Pair`
    /// leaves `A` and `B`, `Box` (`sort V = ?`) leaves `V`.
    Names { ctor: Constructor },
}

impl KindMisfit {
    /// The binding's side of the sentence: what the value is, after "to `v`, ".
    pub(crate) fn is(&self, kb: &KnowledgeBase) -> String {
        match self {
            KindMisfit::NotAConstructor { is } => format!("{is}, which is no constructor"),
            KindMisfit::Names { ctor } => {
                if ctor.open.is_empty() {
                    return "which leaves none of its parameters open".to_string();
                }
                let left: Vec<String> = ctor
                    .open
                    .iter()
                    .map(|o| format!("`{}`", short_name_of(kb.local_name_of(*o))))
                    .collect();
                format!("which leaves {} open", left.join(", "))
            }
        }
    }
}

/// Is `value`, read at the kind `at` of the parameter `param`, of that kind? `None` where it is,
/// and where this cannot tell (a variable of no parameter at a type or a row, a projection, a
/// value standing in a type); the way it is not otherwise.
pub(crate) fn judge_at(kb: &mut KnowledgeBase, at: &Kind, param: Symbol, value: &Value) -> Option<KindMisfit> {
    let value_param = param_of_value(kb, value);
    let value_kind = value_param.and_then(|p| param_kind(kb, p));
    match at {
        // A type parameter writes no constraint: any type, a row included. An effect-row
        // parameter's constraint is its `requires EffectsRuntime[Effects = E]`, checked where every
        // requirement is, not here; a label written in a row is the label rules' (§5.5).
        Kind::Type | Kind::Row => None,
        Kind::Constructor(_) => {
            if let Some(p) = value_param {
                if !is_higher_kinded_param(kb, p) {
                    return Some(KindMisfit::NotAConstructor {
                        is: match value_kind {
                            Some(Kind::Row) => "a row parameter",
                            _ => "a type parameter",
                        },
                    });
                }
            }
            if is_written_row(kb, value) {
                return Some(KindMisfit::NotAConstructor { is: "an effect row" });
            }
            let Some(ctor) = constructor_of(kb, value) else {
                return match extract_type(kb, value) {
                    TypeExtractor::Arrow { .. } => Some(KindMisfit::NotAConstructor { is: "an arrow" }),
                    TypeExtractor::NamedTuple(_) => Some(KindMisfit::NotAConstructor { is: "a tuple" }),
                    _ => None,
                };
            };
            // A constructor's open parameters are not held to the kinds of the slot's members:
            // a type parameter takes a row, and a row parameter's requirement is checked where
            // the constructor is applied, as every requirement is (decided with the user
            // 2026-12-19, withdrawing proposal 074 G1's refusal at the provision: `Delay` over
            // `sort E = ?` providing `DelayMonad` loads, and `RowBox` over `effects T` at `Mon`'s
            // `M[T]` is refused where its provider builds `RowBox[T = A]`).
            if !constructor_fits_slot_names(kb, &ctor, param) {
                return Some(KindMisfit::Names { ctor });
            }
            None
        }
    }
}

/// The kind a signature position takes, as [`op_param_used_at_row`] walks it.
#[derive(Clone, Copy)]
enum At {
    Type,
    Row,
    /// A constructor's slot, or one whose kind is not known.
    Neither,
}

/// WI-20261124-H31PJ — does the operation `op`'s signature write its own type parameter `param`
/// at an effect position — in its declared effects, after an arrow's `@`, anywhere inside a row
/// (`{R, Error}`) — or at a row slot of one of its `requires` clauses (`requires Src[E = R]`, whose
/// spec's own `EffectsRuntime` is passed to the body, as a spec's requirements are)? Those give
/// it the anchor (decided with the user 2026-12-19). The value of another sort's row parameter
/// in a type (`-> Eff[E = R]`) does not: `Eff`'s requirement is checked where `Eff` is applied.
/// Read from the stored record once every sort is loaded. MEASURED without the clauses: a parameter written only there (`go[R2]() requires
/// Src[E = R2]`) read as a type, and was refused at its own row slot. `None` where `op` has no
/// record or `param` is none of its own.
pub(crate) fn op_param_used_at_row(kb: &mut KnowledgeBase, op: Symbol, param: Symbol) -> Option<bool> {
    let rec = lookup_operation_info_full(kb, op)?;
    let short = short_name_of(kb.local_name_of(param)).to_string();
    let var = rec
        .type_params
        .iter()
        .find(|(s, _)| short_name_of(kb.local_name_of(*s)) == short)
        .map(|(_, v)| *v)?;
    let Var::Global(vid) = var else {
        return None;
    };
    let mut at_row = false;
    for (_, t) in &rec.params {
        walk_uses(kb, t, (vid, param), At::Type, &mut at_row, 0);
    }
    walk_uses(kb, &rec.return_type, (vid, param), At::Type, &mut at_row, 0);
    for e in &rec.effects {
        walk_uses(kb, e, (vid, param), At::Row, &mut at_row, 0);
    }
    // A clause is a spec applied, not a type standing anywhere: only its slots are uses — each
    // goal of it (`requires A, B` is one stored conjunction), a positional binding at the
    // parameter it fills (`Src[R2]`). MEASURED with the clause walked whole: `R2` of `requires
    // Src[E = R2], Other[T = Int64]` and of `requires Src[R2]` read as a type, and a body's
    // `callee[E2 = R2]()` was refused.
    for entry in op_requires_entries_of(kb, op, &rec.requires) {
        if is_value_precondition_clause(kb, &entry.spec) {
            continue;
        }
        let Some((named, positional)) = op_requires_application_bindings(kb, &entry) else {
            continue;
        };
        let spec_qn = kb.qualified_name_of(entry.required_sort).to_string();
        let mut slots: Vec<(Symbol, Value)> = named.into_iter().collect();
        for (name, value) in positional {
            let key = kb.intern(&name);
            slots.push((key, value));
        }
        for (key, value) in slots {
            let at = type_param_sym_of_binding(kb, key, &spec_qn)
                .and_then(|slot| param_kind(kb, slot))
                .map(|kind| match kind {
                    Kind::Type => At::Type,
                    Kind::Row => At::Row,
                    Kind::Constructor(_) => At::Neither,
                })
                .unwrap_or(At::Neither);
            walk_uses(kb, &value, (vid, param), at, &mut at_row, 1);
        }
    }
    Some(at_row)
}

/// The walk behind [`op_param_used_at_row`]: `v` stands at a position of kind `at`. `own` is the
/// parameter twice over: its variable, as a type holds it, and its symbol, as a `requires`
/// clause the goal converter wrote holds it (a `SortRef`).
fn walk_uses(kb: &mut KnowledgeBase, v: &Value, own: (VarId, Symbol), at: At, at_row: &mut bool, depth: u32) {
    let (vid, param) = own;
    if depth > 32 {
        return;
    }
    let is_own = kb.value_global_var(v) == Some(vid)
        || matches!(extract_type(kb, v), TypeExtractor::SortRef(s) if s == param);
    if is_own {
        *at_row |= matches!(at, At::Row);
        return;
    }
    if value_is_bare_effect_expr(kb, v) {
        walk_row_uses(kb, v, own, at_row, depth);
        return;
    }
    match extract_type(kb, v) {
        TypeExtractor::EffectsRows(expr) => walk_row_uses(kb, &expr, own, at_row, depth),
        TypeExtractor::Parameterized { base, bindings } => {
            let qn = kb.qualified_name_of(base).to_string();
            // An arrow spelled as `Function` (`Function[A = …, B = …, E = R]`) is the arrow, and
            // its `E` an effect position as `@ R` is. Another sort's row parameter is not: what
            // its slot holds is held to that sort's `EffectsRuntime` where the sort is applied,
            // as every requirement is (`Eff[E = X]` gives `X` no requirement, as `Holder[T = Y]`
            // gives `Y` no `Ordy`; decided with the user 2026-12-19).
            let is_function = kb
                .try_resolve_symbol("anthill.prelude.Function")
                .is_some_and(|f| same_sort_canonical(kb, f, base));
            for (k, b) in bindings {
                let slot_at = type_param_sym_of_binding(kb, k, &qn)
                    .and_then(|slot| param_kind(kb, slot))
                    .map(|kind| match kind {
                        Kind::Type => At::Type,
                        Kind::Row if is_function => At::Row,
                        Kind::Row | Kind::Constructor(_) => At::Neither,
                    })
                    .unwrap_or(At::Neither);
                walk_uses(kb, &b, own, slot_at, at_row, depth + 1);
            }
        }
        TypeExtractor::Arrow { param, result, effects, .. } => {
            walk_uses(kb, &param, own, At::Type, at_row, depth + 1);
            walk_uses(kb, &result, own, At::Type, at_row, depth + 1);
            walk_uses(kb, &effects, own, At::Row, at_row, depth + 1);
        }
        TypeExtractor::NamedTuple(fields) => {
            for (_, f) in fields {
                walk_uses(kb, &f, own, At::Type, at_row, depth + 1);
            }
        }
        _ => {}
    }
}

/// A row's elements, each at a row: its labels (`Error[P = X]` read through [`walk_uses`]) and
/// its tails (a row variable standing for the rest).
fn walk_row_uses(kb: &mut KnowledgeBase, row: &Value, own: (VarId, Symbol), at_row: &mut bool, depth: u32) {
    let (vid, _) = own;
    let Some((present, tails, absent)) = decompose_effect_row_raw(kb, &Substitution::new(), row) else {
        return;
    };
    if tails.iter().any(|t| matches!(kb.get_term(*t), Term::Var(Var::Global(v)) if *v == vid)) {
        *at_row = true;
    }
    for label in present.iter().chain(&absent) {
        walk_uses(kb, label, own, At::Row, at_row, depth + 1);
    }
}

/// A substitution's value as a refusal shows it: a type parameter by its name (`R2`, `E`),
/// which a variable's rendering (`?_`, `?R2`) does not say; anything else as written.
pub(crate) fn shown_value(kb: &mut KnowledgeBase, v: &Value) -> String {
    match param_of_value(kb, v) {
        Some(p) => short_name_of(kb.local_name_of(p)).to_string(),
        None => type_display_name_value(kb, v),
    }
}

/// WI-20261124-H31PJ — what a call binds the callee's effect-row parameters to, held to their
/// `requires EffectsRuntime[Effects = E]` (kernel-language §5.2; decided with the user
/// 2026-12-19: the anchor is checked as every requirement is, at the call, once the call's type
/// arguments are inferred). The row parameters are the operation's own written at a row
/// (`own_params`, [`op_param_used_at_row`] — the ones the loader writes the anchor for, 045
/// §2.1; none for a construction) and those its sort declares `effects E = ?`, as a call's
/// requirements are the operation's and its sort's. Called where those are: a call
/// (`apply.rs`), an operation used as a function value (`eta.rs`) and a construction
/// ([`construction_meets_sort_requires`]).
///
/// THE ANCHOR HOLDS NO DICTIONARY SLOT (proposal 073 §6.3; the user, 2026-12-19: "We can check
/// without slot … maybe we will revert this in future"), so it is not among the requirements a
/// call's dictionaries are built for, and is checked here beside them. It differs from them in
/// layout and in nothing else: its refusal is theirs ([`RequirementRefusal`]).
///
/// What the anchor accepts: a row (`{}`, `{Error[T = String], Modify[c]}`), one effect
/// (`Error[T = String]`, which stands for its one-label row, §5.5), a type parameter of the
/// caller that is itself an effect row (in a body, the rigid `param_rigids` reads it at), and what is not yet known (a variable, a projection
/// `s.E`). What it refuses is every other type: `Int64`, `Box[V = Int64]`, an arrow, a tuple,
/// and a type parameter that is no effect row. MEASURED before: over `g[X](a: X) -> Eff[E = X]`
/// the call `g(5)` loaded, `Eff[E = Int64]` its type.
pub(super) fn check_call_effect_rows(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    param_rigids: &[(VarId, TermId)],
    own_params: &[(Symbol, Var)],
    fn_sym: Symbol,
    callee_parent_sort: Option<Symbol>,
    usage: RequirementUse,
    span: Option<Span>,
) -> Result<(), TypeError> {
    let mut rows: Vec<(Symbol, VarId)> = Vec::new();
    for (_, var) in own_params {
        let Var::Global(vid) = var else {
            continue;
        };
        // The record lists a parameter by its bare name; its symbol is its variable's.
        let Some(param) = kb.type_param_of_canonical_var(*vid) else {
            continue;
        };
        if param_kind(kb, param) == Some(Kind::Row) {
            rows.push((param, *vid));
        }
    }
    if let Some(sort) = callee_parent_sort {
        for param in kb.type_param_syms_of(sort).to_vec() {
            if !sort_param_sym_is_effect_row(kb, sort, param) {
                continue;
            }
            if let Some(vid) = type_param_global_var(kb, param) {
                if !rows.iter().any(|(_, v)| *v == vid) {
                    rows.push((param, vid));
                }
            }
        }
    }
    for (param, vid) in rows {
        let bound = resolve_type_deep_value(kb, subst, &Value::Var(Var::Global(vid)));
        if kb.value_global_var(&bound) == Some(vid) || !is_no_effect_row(kb, param_rigids, &bound) {
            continue;
        }
        let name = short_name_of(kb.local_name_of(param)).to_string();
        let callee = kb.qualified_name_of(fn_sym).to_string();
        let (shown, account) = match caller_param(kb, param_rigids, &bound) {
            Some(p) => {
                let shown = short_name_of(kb.local_name_of(p)).to_string();
                let account = format!(
                    "`{shown}` is a type parameter that is no effect row, and `{name}` is an \
                     effect-row parameter of `{callee}` — declare `{shown}` one: `effects {shown} \
                     = ?` where a sort declares it, or written at an effect row where an operation \
                     does"
                );
                (shown, account)
            }
            None => {
                let shown = shown_value(kb, &bound);
                let account = format!(
                    "`{shown}` is no effect and no effect row, and `{name}` is an effect-row \
                     parameter of `{callee}`: what a call binds it to is an effect (`Error[T = \
                     String]`) or a row (`{{}}`, `{{Error[T = String], Modify[c]}}`)"
                );
                (shown, account)
            }
        };
        let refusal = RequirementRefusal {
            account_names_every_repair: true,
            no_scope_route: false,
            construction_carries_repair: false,
            dep_text: format!("anthill.prelude.EffectsRuntime[Effects = {shown}]"),
            unconstrained: Vec::new(),
            refused_covers: Vec::new(),
            construction: account,
            pinned: None,
            unprovided: None,
            untied: None,
        };
        return Err(TypeError::UnsatisfiableRequirement {
            span,
            op: fn_sym,
            callee_sort: callee_parent_sort.unwrap_or(fn_sym),
            usage,
            refusal: Box::new(refusal),
        });
    }
    Ok(())
}

/// The type parameter `v` is, where it is one: in a body, the parameter whose rigid `v` is
/// (`param_rigids`); else [`param_of_value`]'s reading.
fn caller_param(kb: &mut KnowledgeBase, param_rigids: &[(VarId, TermId)], v: &Value) -> Option<Symbol> {
    if let TypeHead::Skolem(rv) = type_head(kb, v) {
        let caller = param_rigids
            .iter()
            .find(|(_, rigid)| matches!(kb.get_term(*rigid), Term::Var(Var::Rigid(r)) if *r == rv))
            .and_then(|(canonical, _)| kb.type_param_of_canonical_var(*canonical));
        if caller.is_some() {
            return caller;
        }
    }
    param_of_value(kb, v)
}

/// Is `v`, what a call binds an effect-row parameter to, a type the anchor refuses
/// ([`check_call_effect_rows`])? `false` for a row, one registered effect, a type parameter
/// that is an effect row, and what is not known yet.
fn is_no_effect_row(kb: &mut KnowledgeBase, param_rigids: &[(VarId, TermId)], v: &Value) -> bool {
    // A type parameter first: its variable is no unknown, but the caller's parameter, which
    // holds what its own declaration says. A parameter whose kind is not read (no record of its
    // operation) is not judged: refusing it would name a kind nothing decided (/code-review).
    if let Some(p) = caller_param(kb, param_rigids, v) {
        return param_kind(kb, p).is_some_and(|k| k != Kind::Row);
    }
    if value_is_bare_effect_expr(kb, v) || type_is_undetermined(kb, v) {
        return false;
    }
    match type_head(kb, v) {
        TypeHead::SortRef(s) | TypeHead::Parameterized { base: s } => !is_registered_effect_kind(kb, s),
        TypeHead::Arrow | TypeHead::NamedTuple => true,
        // A row; a projection (`s.E`, `P.E`) or a value in a type, which stand for what they
        // resolve to; the bottom type; a variable of the engine's; what no form classifies.
        _ => false,
    }
}
