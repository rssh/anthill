//! Pattern matching against runtime values.
//!
//! Per proposal 026 §Pattern-match uniformity: a constructor pattern
//! matches both `Value::Entity { functor: F, .. }` and `Value::Term(tid)`
//! where `kb.get_term(tid) = Term::Fn { functor: F, .. }`. Consumers don't
//! care which lineage produced the scrutinee.
//!
//! WI-511: the pattern side reads the [`Pattern`] enum (a `NodeKind::Pattern`
//! occurrence) DIRECTLY — it is never serialized to a reflect `Term::Fn`
//! first — so the matcher is independent of the `Ref(c)` vs `Fn{c}` storage
//! form for nullary constructors (notably `wildcard`). The scrutinee side
//! still bridges `Value::Entity` and `Value::Term` (see `constructor_sub_values`).

use std::rc::Rc;

use smallvec::SmallVec;

use crate::intern::Symbol;
use crate::kb::node_occurrence::{NodeOccurrence, Pattern};
use crate::kb::resolve::PositionalPlan;
use crate::kb::term::Literal;

use super::value::{TupleComponents, Value};
use super::Interpreter;

pub type Bindings = SmallVec<[(Symbol, Value); 4]>;

/// Try to match `scrutinee` against the pattern occurrence. Returns the
/// bindings produced by the pattern's variables (empty for wildcard /
/// literal). Returns `None` if the pattern doesn't match.
pub fn match_pattern(
    interp: &Interpreter,
    pattern: &Rc<NodeOccurrence>,
    scrutinee: &Value,
) -> Option<Bindings> {
    // WI-511: reflection meta-var params (`lambda(param: ?x, …)` built as
    // reflective data) surface as Expr-kind occurrences, not Pattern. They
    // never name a bindable runtime pattern, so they don't match — mirroring
    // the old term path, where an `Expr::Var` serialized to a `Term::Var`
    // that the `Term::Fn` matcher rejected.
    let pat = pattern.as_pattern()?;
    // 068 §2: a position that TESTS its value cannot test one of the caller's unknowns.
    // Recorded, and the match fails, so the caller can wait rather than try the next arm.
    if !matches!(pat, Pattern::Var { .. } | Pattern::Wildcard) && interp.is_unknown(scrutinee) {
        interp.pattern_read_unknown.set(true);
        return None;
    }
    match pat {
        Pattern::Var { name, .. } => {
            let mut b = SmallVec::new();
            b.push((*name, scrutinee.clone()));
            Some(b)
        }
        Pattern::Wildcard => Some(SmallVec::new()),
        Pattern::Literal { value } => {
            if literal_matches(&interp.kb, value, scrutinee) {
                Some(SmallVec::new())
            } else {
                None
            }
        }
        Pattern::Constructor {
            name,
            pos_args,
            named_args,
        } => match_constructor_pattern(interp, *name, pos_args, named_args, scrutinee),
        Pattern::Tuple { positional, labels } => {
            match_tuple_pattern(interp, positional, labels, scrutinee)
        }
    }
}

/// Peek at a constructor pattern's name without a full match attempt. Returns
/// `None` if the occurrence isn't a constructor pattern.
pub fn constructor_pattern_name(pattern: &Rc<NodeOccurrence>) -> Option<Symbol> {
    match pattern.as_pattern()? {
        Pattern::Constructor { name, .. } => Some(*name),
        _ => None,
    }
}

// ── internals ───────────────────────────────────────────────────

fn match_constructor_pattern(
    interp: &Interpreter,
    ctor_sym: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    scrutinee: &Value,
) -> Option<Bindings> {
    let kb = &interp.kb;
    // Pattern-match uniformity: present positional-then-named for both
    // lineage forms so the positional sub-pattern loop is agnostic. The
    // scrutinee's sub-values are in declaration order (positional fields then
    // `canonicalize_record_named_args`-ordered named fields), so a named sub-pattern
    // maps to its field's declaration index.
    // Arity-strict: the total of positional + named sub-patterns must equal
    // the value's field count, with no field covered twice — previously `<`
    // would happily bind the first N of an N+1 value and discard the rest.
    let sub_values = constructor_sub_values(kb, ctor_sym, scrutinee)?;
    let n = sub_values.len();
    if pos_args.len() + named_args.len() != n {
        return None;
    }

    let field_order = kb.entity_field_names(ctor_sym);
    // WI-20260827-1F0QP: a MIXED pattern (`case two(y, a: 1)`) means what the MIXED
    // APPLICATION `two(2, a: 1)` means — the positional sub-patterns rank among the
    // fields NOT already given by name, through the SHARED owner
    // ([`KnowledgeBase::positional_to_named_plan`]) rather than an open-coded
    // leading-index copy. Open-coded, `y` was given field `a`, the named `a: 1` then
    // found index 0 already covered, and the arm SILENTLY did not match — so a later
    // arm answered instead (`gpat`/`gpat0` in `wi_t2470_positional_ctor_in_op_body_test`,
    // and this ticket's own `wi_1f0qp_mixed_ctor_pattern_test`).
    let named_syms: SmallVec<[Symbol; 2]> = named_args.iter().map(|(s, _)| *s).collect();
    let pos_fields = match kb.positional_to_named_plan(ctor_sym, &named_syms, pos_args.len()) {
        PositionalPlan::Assign(fields) => Some(fields),
        // No declared schema, or a reflect-form meta-ctor whose positional shape IS
        // its encoding: there is no field list to rank among, so the sub-values are
        // read by SLOT. `sub_values` is that same positional shape, so slot `i` is
        // exact here rather than a fallback.
        PositionalPlan::Skip => None,
        // Unreachable behind the arity-strict test above (`pos + named == n` and a
        // double-named cover is caught by `covered`), and if it were reached the
        // pattern names more fields than the entity has — no match.
        PositionalPlan::OverArity { .. } => return None,
    };
    let mut covered = vec![false; n];
    let mut bindings = SmallVec::new();
    for (i, sub_pat) in pos_args.iter().enumerate() {
        let idx = match &pos_fields {
            Some(fields) => field_index(field_order, fields[i])?,
            None => i,
        };
        if idx >= n || covered[idx] {
            return None;
        }
        covered[idx] = true;
        let mut sub_b = match_pattern(interp, sub_pat, &sub_values[idx])?;
        bindings.append(&mut sub_b);
    }
    // WI-445: named sub-patterns (`Box(v: some(x))`) resolve to their field's
    // declaration index. A field the constructor doesn't declare, an
    // out-of-range index, or a double cover is no match (mirrors the
    // arity-strict positional behaviour).
    for (field_sym, sub_pat) in named_args {
        let idx = field_index(field_order, *field_sym)?;
        if idx >= n || covered[idx] {
            return None;
        }
        covered[idx] = true;
        let mut sub_b = match_pattern(interp, sub_pat, &sub_values[idx])?;
        bindings.append(&mut sub_b);
    }
    Some(bindings)
}

/// A declared field's index in `field_order` — the index its sub-value occupies,
/// since `constructor_sub_values` hands the fields back in DECLARATION order.
/// `None` when the constructor declares no fields, or none by that name.
fn field_index(field_order: Option<&[Symbol]>, field: Symbol) -> Option<usize> {
    field_order.and_then(|order| order.iter().position(|f| *f == field))
}

/// Match a tuple pattern, binding each binder to the component the typer
/// assigned it: BY LABEL when the typer resolved one (WI-803), else by position.
///
/// ## The by-label arm
///
/// `labels[i]` is the component name binder `i` selects, resolved by the typer
/// from the pattern's expected named-tuple type — never from what the binder is
/// called. A binder name remains a fresh binder, so `lambda (p, q)` over an
/// `(a: …, b: …)` slot still binds `p` and `q`; what the labels add is WHICH
/// component each one receives.
///
/// This is what makes `TupleAlign::DATA` safe to be fully name-keyed. Reading by
/// slot, a permuted value handed binder `i` the value's `i`-th component while the
/// typer had typed it from the DECLARED `i`-th field, so an operation declared
/// `-> Int64` returned a `String` on a clean load (WI-788). Fetching `labels[i]`
/// by name hands back the component the typer typed it from, whatever slot it
/// sits in.
///
/// It also drops the COUNT test, and must: width subtyping lets an
/// `(a: A, b: B, c: C)` value reach a binder list typed `(a: A, b: B)`, and a
/// by-label fetch does not care how many components it did not ask for. The count
/// test survives on the positional path, where it is the only RUN-TIME arity guard.
/// No typed program reaches it with another width now: a lambda's binder list is
/// refused at load (WI-801, `wi785…::arity_mismatch_is_refused`), and so is a tuple
/// nested in one or taken apart from an un-annotated binder (WI-20260904-34J8Z,
/// `wi_34j8z…::a_nested_binder_list_is_held_to_its_use`); wi784's note at
/// `nullary_thunk_called_with_an_argument_is_refused_at_load` says what would.
///
/// A label with no matching component is NO MATCH, which raises through
/// `raise_match_failed` — loud, not a skipped binder.
///
/// ## The positional arm
///
/// Reached on ANY of three conditions, and the second is the one most executions
/// take. The `by_label` gate below spells all three:
///
///  * the typer resolved no labels (an unannotated `let`, a reflectively-built
///    pattern, a rule-body occurrence), so there is no DECLARED order for the
///    value's own order to disagree with;
///  * the VALUE is a positional carrier with no names to match the labels
///    against. Here the labels are real and so is the declared order — what is
///    missing is the value's half of the correspondence. This is the shape a
///    SPREAD call arrives in (`f(3, 10)` gathers to `Tuple { pos, named: [] }`),
///    which covers `foldLeft` and every other two-binder callback. See
///    [`TupleComponents::is_name_keyed`] on why reading it by slot is exact
///    rather than a degradation; or
///  * the LABELS are the synthetic `_1.._n` convention, i.e. the expected type is
///    a POSITIONAL tuple, where `_i` means slot `i` and a by-label read adds
///    nothing — see [`TupleComponents::labels_are_positional`], which also
///    explains why it does not merely add nothing but actively FAILS when the
///    value is name-keyed.
///
/// In each case the components are read in source order, which is then the only
/// available reading and the correct one. Below on why it cannot be by-name.
///
/// Reading only `Value::Tuple.pos` (as this did) meant a NAME-keyed tuple showed
/// up as zero components, so a destructuring binder never matched one:
/// `lambda (acc, x) -> …` applied to `(acc: 3, x: 10)` failed the arity test and
/// raised, while the same lambda over the positional `(3, 10)` bound fine and an
/// operation taking one `(acc: Int64, x: Int64)` parameter worked too. Only the
/// destructuring-lambda-over-named-tuple corner was broken.
///
/// Deriving the label from the BINDER NAME is what is forced out, on both arms: a
/// tuple pattern has no way to spell a label (the grammar's tuple-pattern element
/// is a pattern or a WI-517 `name: Type` TYPED BINDER, never a
/// `named_pattern_field` — that production is constructor-only), so a binder name
/// is a fresh binder, not a selector, and matching binder names against labels
/// would break `lambda (a, b)` over `(acc: …, x: …)` outright. WI-803 changes
/// where the label comes FROM (the expected type), not that one is written.
///
/// The components come from [`Value::tuple_components`], which owns the
/// `pos ++ named` = source-order invariant and explains why (WI-787). That
/// invariant is load-bearing for the POSITIONAL arm and it is young: before WI-786 the
/// `classify_ctor_arg` unwrap was a bare `_`-prefix test, which also caught user
/// labels like `_b` and silently scrambled the order — `lambda (p, q) -> p - q`
/// over `(a: 3, _b: 10)` yielded 7 instead of -7, and an operation declared
/// `-> Int64` returned a `String`. If that unwrap is ever widened again, this
/// walk is what breaks.
fn match_tuple_pattern(
    interp: &Interpreter,
    positional: &[Rc<NodeOccurrence>],
    labels: &[Symbol],
    scrutinee: &Value,
) -> Option<Bindings> {
    let components = scrutinee.tuple_components(interp.kb())?;
    let mut bindings = SmallVec::new();

    // The by-label arm needs the correspondence to be REAL on all three counts:
    // labels from the typer, names on the value to match them against, and labels
    // that actually name something a slot does not.
    //
    //  * a POSITIONAL carrier has no names — see `TupleComponents::is_name_keyed`
    //    on why reading it by slot is exact rather than a degradation, and why a
    //    spread call (`f(3, 10)`) arrives this way even at a fully named type;
    //  * SYNTHETIC `_1.._n` labels say "positional tuple", where `_i` MEANS slot
    //    `i` — see `TupleComponents::labels_are_positional`. Routing those through
    //    the by-label arm does not just waste a lookup, it FAILS on a name-keyed
    //    value (no component is called `_1`, and the `_N` fallback indexes an empty
    //    `pos`), which is reachable via an all-named relation row.
    let by_label = !labels.is_empty()
        && components.is_name_keyed()
        && !TupleComponents::labels_are_positional(interp.kb(), labels);
    if !by_label {
        // Source order, per the invariant above — read through the owning accessor
        // (WI-787), not off either half.
        if positional.len() != components.len() {
            return None;
        }
        for (sub_pat, sub_val) in positional.iter().zip(components.iter()) {
            let mut sub_b = match_pattern(interp, sub_pat, sub_val)?;
            bindings.append(&mut sub_b);
        }
        return Some(bindings);
    }

    // WI-803: one label per binder, or none at all — `bind_and_label_pattern`
    // only records the list when it has a component for every binder. A SHORTER
    // list would zip-truncate and leave the trailing binders silently unbound,
    // which is a match reported as succeeding on binders that were never given a
    // value.
    debug_assert_eq!(
        labels.len(),
        positional.len(),
        "WI-803: a labelled tuple pattern carries one label per binder",
    );
    if labels.len() != positional.len() {
        return None;
    }
    // WI-803: which components have been claimed, so two binders cannot be served
    // the SAME one. `match_constructor_pattern` above has kept this invariant since
    // WI-445 (its `covered` vec); the by-label tuple arm needs it for the same
    // reason and did not have it at first.
    //
    // Two labels collide either by being EQUAL — a tuple type carrying a repeated
    // component name — or by being distinct QUALIFIED names sharing a last segment,
    // since the lookup compares short names. Either way the second binder would be
    // handed a component the typer typed the FIRST from, while the component it was
    // actually typed from goes unread: a wrong-TYPED value on a clean load, which is
    // the whole WI-788 family. Refusing is loud (the caller raises
    // `Error[MatchFailed]`) and costs nothing on well-formed types, whose component
    // names are distinct.
    //
    // WI-805 closed the EQUAL mode at every producer that keys a tuple on labels the
    // author wrote: the literal and the tuple type, refused at parse
    // (`check_label_unique`, parse/convert.rs), and a `...rest: R` capture's
    // leftover named arguments, refused in `normalize_variadic_capture`
    // (kb/typing.rs). The capture is the one that mattered HERE — until WI-805 it was
    // this guard's only end-to-end witness in the corpus, and it was live:
    // `let (p, q) = cap(1, a: 2, a: 3)` loaded clean and raised `MatchFailed` from the
    // `covered` check below.
    //
    // So this now has NO live driver, and is kept deliberately rather than by
    // oversight. The QUALIFIED mode is untouched by any of those guards: they compare
    // labels as WRITTEN, while this compares SHORT names of symbols that may arrive
    // qualified off a TYPE's field list, so two distinct qualified labels sharing a
    // last segment still collide here and nowhere else. Pinned at the reader in
    // `eval::value::tests::wi803_by_label_reader`; the end-to-end history is recorded
    // in `wi805_duplicate_tuple_label_test` beside the capture guard that closed it.
    let mut covered: SmallVec<[usize; 8]> = SmallVec::new();
    for (sub_pat, label) in positional.iter().zip(labels.iter()) {
        // Resolved through the ONE by-name tuple reader, shared with
        // `field_access` — see `TupleComponents::by_label_index` on why the two must
        // not each carry their own rule, and why this resolves an INDEX. A component
        // the value does not have is NO MATCH; it is not a binder quietly skipped.
        let idx = components.by_label_index(interp.kb(), interp.kb().local_name_of(*label))?;
        if covered.contains(&idx) {
            return None;
        }
        covered.push(idx);
        let sub_val = components.component_at(idx)?;
        let mut sub_b = match_pattern(interp, sub_pat, sub_val)?;
        bindings.append(&mut sub_b);
    }
    Some(bindings)
}

/// Extract `(positional ++ named)` sub-values when the scrutinee carries the
/// expected constructor functor, in DECLARATION order — which is the order
/// [`match_constructor_pattern`] indexes into for a named sub-pattern
/// (`Box(v: some(x))` resolves `v` to its index in `entity_field_names`).
///
/// WI-20260827-3ZNBC — ONE READ FOR EVERY CARRIER. This used to be four arms
/// (`Entity`, `Term`, `SymbolRef`, `Node`) and the `Node` one destructured only a
/// NULLARY occurrence: an APPLIED one returned `None`, with a comment saying that was
/// deliberate and "costs nothing today". It cost nothing while the SLD→eval bridge
/// normalized every operand into a `Value::Entity` first. With that gone, a bridged
/// body's `match c case Vec3(x, y, z) ->` receives the occurrence the rule body wrote
/// and would have declined every arm — a `MatchFailed` raise, i.e. a
/// residualized goal, for a scrutinee that plainly is that constructor.
///
/// THE REFUSAL'S STATED REASON DID NOT SURVIVE THE OTHER TWO CARRIERS, which is why
/// removing it is a repair and not a loosening. It read: "its children are
/// sub-occurrences, and binding them would make a `case` arm destructure reflect
/// SYNTAX rather than data". But a `Value::Term` over `Vec3(add(1, 2), 0.0, 0.0)`
/// has ALWAYS destructured here and bound `x` to the un-reduced `add(1, 2)` — the old
/// `Term::Fn` arm handed each child back as `Value::term(child)` with no reduction —
/// and the bridge's own normalizer agreed, since `handle_to_native` returns a
/// non-constructor application UNCHANGED (`sort_of_constructor(add)` is `None`). So
/// the rule was never "an un-reduced child does not bind"; it was "the occurrence
/// carrier does not destructure", which is precisely the cross-carrier disagreement
/// WI-1025's own comment three lines up calls a hazard: `value_functor` accepts a
/// Node, so `MatchDispatch`'s pre-filter PROMISES the arm and the destructure then
/// declined it. Reducing a child is not this function's job on any carrier; agreeing
/// about which values destructure is.
///
/// Reading through [`TermView`] removes the four arms rather than adding a fifth:
/// `Value::Entity`, `Value::Term`, `Value::SymbolRef` and `Value::Node` all present
/// `ViewHead::Functor`/`Ref`, and their children read back as [`ViewItem`]s — the
/// same collapse `reflect_field_access` made for the same reason.
///
/// NAMED ARGS ARE CANONICALIZED HERE, and that is the one thing the view does not
/// give for free: the record builders run `canonicalize_record_named_args` on an
/// entity and a `Term::Fn`, but an OCCURRENCE holds a fixed SOURCE-order slice
/// (term_view.rs says so at the structural-key walk). Without this, `Vec3(y: 2, x: 1)`
/// written in a rule body would hand `x`'s sub-pattern the `y` component — a
/// wrong-typed binding on a clean load, the WI-788 family. Idempotent on the carriers
/// that were already canonical, and correctly EXEMPT for an ordered product (a named
/// tuple's source order is its identity).
fn constructor_sub_values(
    kb: &crate::kb::KnowledgeBase,
    expected: Symbol,
    scrutinee: &Value,
) -> Option<Vec<Value>> {
    use crate::kb::term_view::{TermView, ViewHead};
    // The same carrier-algebra cancellation `value_functor` applies, at the same
    // place: the `MatchDispatch` pre-filter reads that function, so a wrapper it
    // sees through and this one does not is an arm promised and then declined
    // (WI-1025).
    let scrutinee = scrutinee.carried();
    let (functor, pos_arity) = match scrutinee.head(kb) {
        ViewHead::Functor {
            functor: f,
            pos_arity,
            ..
        } => (f, pos_arity),
        // A 0-arg constructor reloaded as `Term::Ident` — the printer renders a 0-arg
        // shape as a bare identifier and the loader leaves an UNRESOLVED one `Ident`.
        // Accepting it is part of what lets a `case nil()` arm match both
        // `cons("x", nil)` and the bare `nil`; the RESOLVED spellings (`Term::Ref`,
        // `Value::SymbolRef`, a `Ref`-headed occurrence) all head as a nullary
        // `Functor` through the arm above since WI-20260902-CZJ2N.
        ViewHead::Ident(sym) => (sym, 0),
        _ => return None,
    };
    if !functor_matches(kb, expected, functor) {
        return None;
    }
    let mut all: Vec<Value> = Vec::with_capacity(pos_arity);
    for i in 0..pos_arity {
        // A positional slot BELOW the arity the head announced that does not read
        // back is a broken view, not an absent field — a panic in every build (WI-20261221-0H36M),
        // never a silently SHORT sub-value list (which would slide every later argument
        // down one slot). Same stance as `materialize_entity`'s walk.
        let Some(arg) = scrutinee.pos_arg(kb, i) else {
            panic!(
                "constructor_sub_values: head announced {pos_arity} positional args \
                 but slot {i} does not read back",
            );
        };
        all.push(arg.to_value());
    }
    let mut named: Vec<(Symbol, Value)> = Vec::new();
    for k in scrutinee.named_keys(kb) {
        // The named twin of the positional loop above: a key the view lists and does not
        // read back is a broken view, a panic in every build (WI-20261221-0H36M), where `?` made
        // the arm silently not match.
        let Some(arg) = scrutinee.named_arg(kb, k) else {
            panic!(
                "constructor_sub_values: named_keys lists `{}` but named_arg does not read it back",
                kb.local_name_of(k)
            );
        };
        named.push((k, arg.to_value()));
    }
    // WI-20260827-1F0QP: MAKE the "in declaration order" claim above true, instead of
    // ASSUMING it. Concatenating `positional ++ canonicalized-named` puts the fields in
    // declaration order only when the positional args occupy the LEADING declared
    // fields — true for an all-positional and an all-named carrier, and FALSE for a
    // MIXED one, where `two(2, a: 1)` denotes `two(a: 1, b: 2)` and the concatenation
    // yields `[2, 1]`. Both this function's callers index the result by DECLARATION
    // index (the named sub-pattern loop always did; the positional loop does since this
    // ticket), so a mixed carrier handed every sub-pattern the wrong field.
    //
    // Gated on BOTH being present, so the two shapes every in-tree producer actually
    // emits take the identical path they took before — this is the carrier no producer
    // is supposed to build, closed at the reader rather than trusted not to arrive.
    if !all.is_empty() && !named.is_empty() {
        let named_syms: SmallVec<[Symbol; 2]> = named.iter().map(|(s, _)| *s).collect();
        if let PositionalPlan::Assign(fields) =
            kb.positional_to_named_plan(functor, &named_syms, all.len())
        {
            let mut merged: Vec<(Symbol, Value)> =
                fields.iter().copied().zip(all.drain(..)).collect();
            merged.append(&mut named);
            kb.canonicalize_record_named_args(functor, &mut merged);
            return Some(merged.into_iter().map(|(_, v)| v).collect());
        }
    }
    kb.canonicalize_record_named_args(functor, &mut named);
    all.extend(named.into_iter().map(|(_, v)| v));
    Some(all)
}

/// Is the scrutinee built by the pattern's constructor? ONE SYMBOL, never two constructors
/// that end in the same segment: a case is named among the scrutinee's own constructors by
/// the typer (`typing::position_constructor`), which stores the constructor it found, so
/// the pattern that reaches here says which one it is.
///
/// A comparison of last segments stood here for every pair, and it matched another sort's
/// constructor: over `sort A { entity leaf(v: Int64) }` and `sort B { entity leaf(s:
/// String) }`, `case B.leaf(s) -> String.length(s)` took an `A.leaf(v: 7)` and bound `s`
/// to the `Int64` (MEASURED).
///
/// WHAT IS STILL READ BY ITS NAME is a value whose functor the LOADER LEFT UNRESOLVED — an
/// atom of the data, which is no constructor of anything: `fact item(c: red, n: 1)` written
/// where `red` is not imported holds the name `red`, and `case red()` over that field
/// answered through this comparison (MEASURED: 7, and `match_failed` without it). It is the
/// name as written, whole — a dotted one names nothing here. Holding a fact's field to the
/// field's type where it is loaded is what would retire this.
///
/// Shared with the eval-side MatchDispatch pre-filter.
pub(crate) fn functor_matches(
    kb: &crate::kb::KnowledgeBase,
    pattern_sym: Symbol,
    scrutinee_sym: Symbol,
) -> bool {
    pattern_sym == scrutinee_sym
        || (!kb.symbols.is_resolved(scrutinee_sym)
            && crate::kb::typing::short_name_of(kb.qualified_name_of(pattern_sym))
                == kb.qualified_name_of(scrutinee_sym))
}

/// Does the scrutinee DENOTE the pattern's literal?
///
/// WI-20260827-3ZNBC — read through [`TermView::as_literal`], so `case "alice" ->`
/// decides the same whether the value arrived native, hash-consed, or as an
/// occurrence. The pairwise `(Literal, Value)` match this replaces saw the native
/// variants ONLY, so a literal arm over a relation column or a bridged operand fell
/// through to the next arm — a WRONG BRANCH TAKEN SILENTLY, not an error, which is
/// the worst shape a missing carrier arm has.
///
/// FLOAT STAYS ON IEEE EQUALITY (`into_inner()` on both sides), deliberately: the
/// pairwise version compared `a.into_inner() == *b`, so `case nan ->` never matched,
/// and `OrderedFloat`'s own `==` — which `Literal: PartialEq` would give — is TOTAL
/// (`nan == nan`). Reading through the view must not quietly flip that; the structural
/// identity test `anthill.kernel.struct_eq` is where total float equality lives.
fn literal_matches(kb: &crate::kb::KnowledgeBase, lit: &Literal, scrutinee: &Value) -> bool {
    use crate::kb::term_view::TermView;
    let Some(got) = scrutinee.as_literal(kb) else {
        return false;
    };
    match (lit, &got) {
        (Literal::Int(a), Literal::Int(b)) => a == b,
        (Literal::BigInt(a), Literal::BigInt(b)) => a == b,
        (Literal::Bool(a), Literal::Bool(b)) => a == b,
        (Literal::String(a), Literal::String(b)) => a == b,
        (Literal::Float(a), Literal::Float(b)) => a.into_inner() == b.into_inner(),
        _ => false,
    }
}
