//! Signature elaboration before bodies are checked: rigidifying unwritten sort
//! parameters, self ties, and unwritten fills.

use super::*;

/// WI-392: build a substitution that Skolemizes an operation's own declared type
/// parameters — each `Var::Global(vid)` ↦ a fresh `Var::Rigid`. Applied (via
/// `walk_type_deep_value`) to the op's param types / return / effects before its
/// body is checked, so the body sees its type parameters as rigid
/// (fixed-but-abstract) constants: usable but not solvable. Mirrors the
/// resolver's `forall_impl` skolemisation (`resolve.rs` `step_forall_impl`), the
/// only other site that mints `Var::Rigid`.
/// WI-849: takes each parameter's `Var` directly. The op side (`OpInfoRecord::
/// type_params`) is already `Var`-typed; the SORT side ([`sort_type_params_as_pairs`],
/// still TermId-typed because its consumers unify against the param as a term under
/// `&KnowledgeBase`) is converted by the caller, where its own `Var::Global` filter
/// makes the conversion total.
///
/// The `Var::Global` test below is therefore DEFENSIVE, not a live filter, and the
/// difference is worth stating because the obvious justification for it is FALSE
/// (review): "a sort param may alias a CONCRETE sort (`sort T = Int64`), which is not
/// skolemizable" describes a case that never arrives — `sort_type_params_as_pairs`
/// admits an entry only when it already IS a `Term::Var(Var::Global(_))`, so a concrete
/// alias is dropped BEFORE the concat, and the caller's own conversion `unreachable!`s
/// on anything that is not a `Term::Var`. Both input tables are all-`Global`; nothing
/// reaching here can fail this test today. It is kept as a total match rather than an
/// assertion because a `Rigid`/`DeBruijn` entry would be a caller bug, not user input,
/// and skolemizing one would be worse than leaving it alone.
/// WI-1059/WI-1061 — materialize a declared PARAMETER type's UNWRITTEN sort parameters as
/// `Var::Rigid` skolems, for the duration of the operation's body check. WI-1059 covered a
/// parameter's TOP LEVEL; WI-1061 covers the slots below it — nested inside a binding, inside
/// a callback's RESULT, inside a TUPLE COMPONENT — which is why the walk recurses and why the
/// filler is a parameter ([`UnwrittenFill`]) rather than a constant. The RETURN position is
/// deliberately not here — see the block comment at the caller, and **WI-1063**.
///
/// THREE CHILDREN ARE EXCLUDED, each with its reason at its own site rather than here: an
/// effect-ROW binding and an arrow's effects (a row, not a type), and a callback's own
/// PARAMETER (the quantification faces the other way). Nothing else is: a carrier this walk
/// does not descend into is a slot left silently flexible, which is the defect the whole
/// function exists to prevent, so the `_` arm is the one to distrust when a leak turns up.
///
/// THE THIRD FAMILY. [`rigidify_op_type_params`] skolemizes two: the operation's own `[T]`
/// (WI-392) and its enclosing sort's (WI-942). A parameter of ANOTHER sort left unwritten
/// in a parameter's type — `Stream`'s `E` in `s: Stream[T = Int64]` — is in neither, and
/// there is no variable to skolemize because the slot was never materialized at all: a
/// partial application carries only the bindings it wrote, and a bare `Ref(S)` carries
/// none. So this MINTS the slot and its skolem together.
///
/// The rule it enforces is `docs/kernel-language.md` §"Expansion during unification": an
/// unwritten parameter is a NEW variable per instantiation, so the operation is universally
/// quantified over it and its body may only do what holds for EVERY value of it. Inside the
/// body it is therefore rigid; at a CALL it is flexible again and binds from the argument.
/// Same variable, two positions — and this rewrite is confined to the body, so the call side
/// is untouched (it rebuilds `OpInfo.params` only; the KB's `OperationInfo` fact, which
/// every call site reads, keeps its flexible slots).
///
/// WHICH skolem each position takes is [`UnwrittenFill`]'s, and the two arms are documented
/// there. Either way the fill is rigid by a mechanism already in place, which is why this
/// needs no new rule in the subtype relation: `Stream[T = Int64, E = s.E]` against
/// `Stream[T = Int64, E = {}]` is refused by the WI-400 ζ arm, and a fresh `Var::Rigid` by
/// plain unification. [`refine_self_receiver_body_type`] builds the identical projection for
/// the identical reason (a bare self-receiver return pinned to `l.T`).
///
/// ALL FOUR SPELLINGS OF ONE TYPE ARRIVE HERE ALIKE, which is what makes them agree (the
/// WI-1056 measurement, whose four rows this ticket keeps in lockstep at the new verdict):
/// the explicit `[E]` needs nothing from this function (WI-392 already rigidified it, and
/// the check reaches it once a skolem counts as ground — see [`type_value_is_ground`]);
/// `E = ?` arrives as a written binding whose value is a still-FLEX var and is replaced by
/// the projection; `Stream[T = Int64]` and the bare `Stream` arrive missing the slot, and it
/// is minted. A slot written CONCRETE, or written as the op's own rigid, is left alone.
///
/// A REFERENCE TO THE ENCLOSING SORT IS FILLED AS ANY OTHER (WI-20261001-80ZV8, proposal 070
/// stage (e)). It used to take THIS instance's parameter — the enclosing sort's rigid — for a
/// slot it left out: `docs/design/type-parameter-scoping.md` §3's implicit tie, under which
/// `append(xs: List, ys: List)` declared inside `sort List` took one list three times. The
/// author writes that instance now (`Self`), and `o: Box` inside `sort Box` is any box: its
/// slot is the parameter's own unknown (`o.T`), as `s: Stream`'s is anywhere.
///
/// `None` when nothing was filled — the type is returned unrebuilt, which is what lets the
/// recursion stay exact about whether a nested binding changed rather than re-minting an
/// equal-but-distinct carrier for every signature in the corpus.
///
/// THE DECLARED EFFECTS ARE NOT A FURTHER POSITION, and this is measured rather than deferred
/// on a hunch. Over the whole corpus the declared effect atoms are row variables (`E`,
/// `EffP`), projections (`s.E`), `Modify[v]` value-in-type denotations and concrete labels —
/// no parametric sort application with an unwritten slot. And when one is written on purpose,
/// the effects check is already STRICT in the SAFE direction: `operation weak() -> Int64
/// effects Box = raise_int()` where `raise_int` incurs `Box[T = Int64]` is refused today at
/// `expected declared: [Box], got undeclared effect: Box[T = Int64]` —
/// `views_structurally_equal` does not read a bare atom and a parameterized one as one
/// effect, so the laundering this function exists to stop cannot be built there. That
/// strictness is also why the recursion must not DESCEND into an effect-row binding; the gate
/// for it is at the recursion site.
pub(super) fn rigidify_unwritten_sort_params(
    kb: &mut KnowledgeBase,
    fill: UnwrittenFill<'_>,
    ty: &Value,
    position: SlotPosition<'_>,
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Option<Value> {
    let (base, written) = match extract_type(kb, ty) {
        TypeExtractor::SortRef(s) => (s, Vec::new()),
        TypeExtractor::Parameterized { base, bindings } => (base, bindings),
        // WI-1061 (review) — A SORT APPLICATION IS NOT THE ONLY THING A PARAMETER TYPE CAN
        // BE, and the first cut of this walk descended only through `Parameterized`
        // bindings, so `f: (x: Int64) -> Stream[T = Int64]` and `p: (s: Stream[T = Int64],
        // n: Int64)` kept their unwritten rows FLEXIBLE. Both are the WI-1059 hole verbatim,
        // one carrier further in, and both were driven: `feed(f: (x: Int64) -> Stream[T =
        // Int64]) = takes_pure(f(1))` with a `{Error}`-returning callback loaded clean, as
        // did the tuple form. They are inside a PARAMETER — the position WI-1063's two
        // readings agree about — so they belong here and not there.
        //
        // The `_` arm below is what let them through, which is why these two are written out
        // rather than folded into it: a carrier this walk does not know is a slot it silently
        // leaves flexible, and the whole function exists to stop silent leaks.
        TypeExtractor::Arrow {
            param,
            result,
            effects,
            binders,
        } => {
            // THE RESULT ONLY. The two other children are each left alone for their own
            // reason, and neither is a hedge:
            //
            // The EFFECTS child, for the reason the written-binding gate below states — a
            // row's labels are compared by structural identity against what a body incurs,
            // and materializing a label's own parameters makes two spellings of one effect
            // unequal.
            //
            // The PARAMETER child because the VARIANCE flips there, and the first cut of this
            // arm got it wrong. An unwritten slot in a callback's own parameter says the
            // callback accepts EVERY instantiation — it is the caller of `f` that chooses, so
            // the body may pass whatever it has. Rigidifying it says the opposite: that `f`
            // accepts one fixed unknown, which the body must then match. DRIVEN — walking it
            // failed 9 tests at `each(l: List[T = Cell], f: (a: Cell) -> Unit)` and
            // `foldCell(xs: List[T = Cell], z: Cell, f: (a: Cell, t: Cell) -> Cell)`, all
            // `expected Cell[V = ?V], got Cell[V = z.V]` or two skolems rendering alike:
            // `f(h)` was refused for handing a perfectly good cell to a callback that had
            // declared it takes any. A RESULT is the position that faces the body the same
            // way a parameter of the operation does — the body CONSUMES what `f` returns —
            // which is why it belongs here and the parameter does not.
            //
            // A NAME IS NOT THAT POSITION ([`SlotPosition::Named`]): what `let mk = lambda (n)
            // -> Bag.empty()` names is the function, and each call of it makes a value of its
            // own.
            if matches!(position, SlotPosition::Named { .. }) {
                return None;
            }
            let nr = rigidify_unwritten_sort_params(
                kb,
                UnwrittenFill::Anonymous,
                &result,
                position,
                span,
                owner,
            )?;
            let p = value_to_type_child(kb, &param);
            let r = value_to_type_child(kb, &nr);
            let e = value_to_type_child(kb, &effects);
            // The arrow's own binders ride across a rebuild. Rebuilt as a `Value::Node`
            // unconditionally, which is the primary arrow form (see [`make_arrow_value`]: the
            // representation note disclaims hash-consing for binders), so a ground arrow stays a
            // Node spine over interned leaves.
            return Some(Value::Node(kb.make_arrow_occ(p, r, e, binders, span, owner)));
        }
        TypeExtractor::NamedTuple(fields) => {
            let mut out: Vec<(Symbol, Value)> = Vec::with_capacity(fields.len());
            let mut any = false;
            for (label, v) in &fields {
                match rigidify_unwritten_sort_params(
                    kb,
                    UnwrittenFill::Anonymous,
                    v,
                    position,
                    span,
                    owner,
                ) {
                    Some(rewritten) => {
                        out.push((*label, rewritten));
                        any = true;
                    }
                    None => out.push((*label, v.clone())),
                }
            }
            if !any {
                return None;
            }
            // Labels and their ORDER are transplanted: a named tuple is an ORDERED PRODUCT
            // whose source order is its identity (WI-788), so the rebuild must not re-slot.
            return Some(named_tuple_value(kb, &out, span, owner));
        }
        _ => return None,
    };
    // Exactly "the parameters an unwritten slot would expand to a fresh var for" — the
    // same table the WI-1056 acceptance arm consults, so the two cannot disagree about
    // which slots a partial application is missing.
    let declared = sort_type_params_as_pairs(kb, base);
    if declared.is_empty() {
        return None;
    }
    let key_match = BindingKeyMatch::for_bases(kb, base, base);
    let mut bindings: Vec<(Symbol, Value)> = Vec::with_capacity(declared.len().max(written.len()));
    let mut consumed = vec![false; written.len()];
    let mut changed = false;
    for (param, _) in declared.iter() {
        let slot = binding_index_for_param(kb, &written, *param, key_match);
        if let Some(i) = slot {
            consumed[i] = true;
            let (k, v) = &written[i];
            // A slot written `?` is an unwritten one spelled out (kernel-language
            // §"Expansion during unification" — the four ways mean the same thing), and
            // it arrives here as a still-FLEX var. Anything else the author wrote —
            // a concrete type, the op's own `[E]` (already a rigid), the enclosing sort's
            // param — is what they meant, and stands.
            //
            // WI-1063: WHICH written carriers count is the position's, not a constant — at a
            // call the broad flex-var test reads the opposite fact. See
            // [`SlotPosition::written_slot_is_unwritten`], which the corpus decided.
            if !position.written_slot_is_unwritten(kb, v) {
                // WI-1061 — but what the author wrote may itself leave slots unwritten one
                // level DOWN (`l: List[T = Stream]` writes `T` and leaves `Stream`'s own
                // `T`/`E` open), and those are unwritten in exactly the §"Expansion during
                // unification" sense. Recurse. Nothing NAMES a nested slot, so the fill
                // there is [`UnwrittenFill::Anonymous`] whatever this level's was.
                //
                // NOT INTO AN EFFECT-ROW SLOT. `E = Error` in `Stream[T = Solution, E =
                // Error]` looks structurally identical to a nested data type — a `SortRef`
                // whose sort happens to declare a parameter — but it is a ROW, and its
                // labels are compared by structural identity against the effects a body
                // INCURS. Materializing `Error`'s own `T` there makes the two spellings of
                // one label unequal, and the op is refused against its own declaration.
                // DRIVEN, and it is what the recursion cost before this gate: the
                // `anthill-todo` program's `collect_id_set` and `walk_solutions` failed at
                // `expected declared: [Error], got undeclared effect: Error[T = ?T]`,
                // taking 193 tests with them. `sort_param_is_effect_row` keys on the
                // DECLARING sort's kind-anchor (WI-594/WI-320), which is the only thing
                // that separates the two — the values are the same shape.
                //
                // NOR INTO A NAMED REQUIREMENT SLOT (WI-20261001-80ZV8). `O = ByFst` in
                // `SortedSet[T = Pair[Int64, Int64], O = ByFst]` names a PROVIDER, and the
                // provider's own parameters are not left to anything: the requirement the
                // slot answers (`O: Ord[T]`) fixes them, through `ByFst provides Ord[Pair[A,
                // B]]`. Minting them made two mentions of one ordering two types — `union(a,
                // b)` over two parameters so typed was refused at `expected SortedSet[…, O =
                // ByFst[A = ?A, …]], got SortedSet[…, O = ByFst[A = ?A, …]] (these render
                // alike …)` (MEASURED: `wi858_pair_orderings_test`'s
                // `union_of_two_parameters_at_one_ordering_merges`; through two `let`s, its
                // `union_within_one_ordering_merges`).
                //
                // NOR INTO A HIGHER-KINDED SLOT (proposal 074 stage 8, H4's rule). `F = List` in
                // `OptionT[F = List, T = Int64]` is a CONSTRUCTOR: `List`'s `T` is open, for
                // `F`'s applications to take by order, and no slot the signature leaves out.
                // Found by part 6's /code-review: `case optT(run)` over such a parameter bound
                // `run: F[Option[Int64]]`, `F` filled with `List[T = ?T]`, which is no
                // constructor, and was refused against `List[Option[Int64]]`.
                let short = short_name_of(kb.local_name_of(*param)).to_owned();
                if sort_param_is_effect_row(kb, base, &short)
                    || kb
                        .named_requirement_slots(kb.canonical_sort_sym(base))
                        .iter()
                        .any(|s| kb.local_name_of(s.binder) == short)
                    || !kb.type_param_syms_of(*param).is_empty()
                {
                    bindings.push((*k, v.clone()));
                    continue;
                }
                let inner = rigidify_unwritten_sort_params(
                    kb,
                    UnwrittenFill::Anonymous,
                    v,
                    position.under(kb, base, *param),
                    span,
                    owner,
                );
                match inner {
                    Some(rewritten) => {
                        bindings.push((*k, rewritten));
                        changed = true;
                    }
                    None => bindings.push((*k, v.clone())),
                }
                continue;
            }
        }
        // WI-1078 — a slot the author wrote as an UNBOUND NAMED variable takes the one rigid
        // this call opened that VARIABLE to, so every slot the author tied together stays
        // tied. Read before the mint.
        //
        // ONE FILL FOR EVERY SORT (WI-20261001-80ZV8, proposal 070 stage (e)). A reference to
        // the enclosing sort — or to the callee's own — used to take another answer here: its
        // slot left out was THIS instance's parameter (§3's parametricity tie; WI-424 in a
        // body, WI-1082 in a declaration, left for the canonical channel at a call). `Self`
        // writes that instance now, and a slot left out is open on that sort as on any other.
        let opened_named = slot.and_then(|i| position.opened_named_var(kb, &written[i].1));
        let filled = if let Some(rho) = opened_named {
            rho
        } else if slot.is_none_or(|i| is_empty_literal_element(kb, &written[i].1))
            && position.is_said_to_be_nothing(kb, base, *param)
        {
            Value::term(kb.make_nothing_type())
        } else if matches!(
            (fill, position),
            (
                UnwrittenFill::Anonymous,
                SlotPosition::Body | SlotPosition::Named { declared: true, .. }
            )
        ) {
            unwritten_signature_slot(kb, *param)
        } else {
            fill.mint(kb, *param, span)
        };
        // Keyed as a written slot is (the bare label), so a slot filled here and the same
        // slot written by hand are one term to a structural reader.
        let key = kb.intern(&short_name_of(kb.local_name_of(*param)).to_owned());
        bindings.push((key, filled));
        changed = true;
    }
    if !changed {
        return None;
    }
    // A written binding matching no declared parameter is CARRIED, not dropped — it is a
    // malformed or cross-keyed type, and losing it here would silently change what the
    // body is checked against. Whoever owns that diagnosis still sees it.
    for (i, kv) in written.iter().enumerate() {
        if !consumed[i] {
            bindings.push(kv.clone());
        }
    }
    let base_ref = kb.make_sort_ref(base);
    Some(parameterized_value(kb, base_ref, &bindings, span, owner))
}

/// WI-20260911-VNQTR — [`UnwrittenFill::Anonymous`]'s rigid for a slot the operation's own
/// signature leaves unwritten INSIDE a parameter's type (`xs: List[T = Box]`'s `Box.V`),
/// under a name that says so ([`KnowledgeBase::unwritten_slot_name`]): no clause can name
/// the slot, and a forward of it is refused advising a variable for it. Printed as before,
/// `?V`; a rigid's identity is its `VarId`.
fn unwritten_signature_slot(kb: &mut KnowledgeBase, param: Symbol) -> Value {
    let name = kb.unwritten_slot_name(param);
    let fresh = kb.fresh_var(name);
    Value::term(kb.alloc(Term::Var(Var::Rigid(fresh))))
}

/// WI-1063 — OPEN one call's existential return: mint a FRESH anonymous rigid for every
/// unwritten sort parameter in the callee's declared return type. The caller's rationale is
/// at the call site in [`check_apply_iter`]; what belongs here is the SCOPE.
///
/// EVERY SORT'S SLOTS, the callee's own included: `-> Box` declared inside `sort Box` is a
/// box the operation picks, as `-> List` is a list it picks (proposal 070 §1.3). The instance
/// the call fixes is written `Self`, whose slots are the sort's parameters and so are bound
/// by this call's arguments like any other type parameter.
///
/// FOUR SITES TURN A DECLARED RETURN INTO A RESULT TYPE, and all four must call this. The
/// first cut wired only the first, and each omission was a live hole rather than a tidiness
/// point — the ticket's own exploit ran through both of the ones review found:
///
/// * [`check_apply_iter`]'s Path 1, which every *applied* form reaches — a dotted call
///   (`s.map(f)`), a qualified static (`Stream.splitFirst(s)`) and a bare application all
///   desugar to one `Apply` (WI-752's unified ladder);
/// * [`check_apply_iter`]'s Path 3, the fallback for a functor that has a recorded return but
///   no full `OperationInfo`;
/// * [`check_bare_ref`]'s ZERO-ARG-CALL reading, where a nullary operation named WITHOUT
///   parentheses denotes its return. DRIVEN: `takes_pure(mk())` was refused while
///   `takes_pure(mk)` loaded clean — the exploit surviving a one-character edit — and it is
///   not the eta reading, since `mk() -> Stream[T = String]` is refused at the same site;
/// * [`operation_as_function_value`]'s ETA lift, whose arrow RESULT is that same declared
///   return. DRIVEN: `apply_it(widen, s)` laundered `{Error}` into a slot declaring `E = {}`.
///   That site opens ONCE PER LIFT rather than per application, which is a real limit stated
///   there — an arrow type has nowhere to write `∃`.
///
/// `callee_op` is the operation whose return this IS — not always the one the CALL named: the
/// WI-606 fallback threads a concrete override's declaration — and it is what WI-1078 reads
/// the rest of the signature through; see [`unbound_return_var_openings`].
///
/// `None` when nothing was opened, which is the overwhelmingly common case: a fully-written
/// return or a non-parametric one. The caller keeps its original value rather than a
/// re-minted equal-but-distinct carrier.
///
/// `held`: when `ret` is what a type constructor in the declared return reduced to, the
/// variables the arguments put into it, which stay ([`SlotPosition::CallResult`]'s field of
/// that name); empty otherwise.
///
/// `brought` (WI-20261001-80ZV8): the NAMED variables such a reduction brought in from a
/// declaration it read — a field declared `a: Box[T = ?x]`, read as `t.a` — neither the
/// arguments' nor the callee's. They are the holder's existentials exactly as an anonymous
/// `?` there is, and each is opened to one rigid for this use; left flexible, `takes_int(t.a)`
/// loaded over a `two` holding boxes of `String` (MEASURED, beside the pattern binder that
/// [`FieldOpening`] opens). Empty where nothing was reduced.
///
/// `path`: the stable value path the result is READ off, where the call is a field read
/// (`h.s`), and `record` where the read is kept — see [`open_existentials`]. `None` for every
/// other call.
#[allow(clippy::too_many_arguments)]
pub(super) fn open_existential_return(
    kb: &mut KnowledgeBase,
    callee_op: Symbol,
    ret: &Value,
    held: &HashSet<u32>,
    brought: &[VarId],
    path: Option<ValuePath<'_>>,
    record: Option<Recorded<'_>>,
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Option<Value> {
    let opened = unbound_return_var_openings(kb, callee_op, ret);
    open_existentials(kb, opened, ret, held, brought, path, record, span, owner)
}

/// The opening behind [`open_existential_return`], given the variables already `opened`: every
/// `brought` variable not among them opened too, then each slot left open filled.
///
/// WI-20261003-P1PVT — A FIELD READ OFF A STABLE VALUE PATH NAMES ITS EXISTENTIALS BY THE PATH.
/// `h.s` over `s: Strm[T = Int64, E = ?]` is a `Strm[T = Int64, E = h.s.E]`, not a fresh rigid
/// per read: a path read twice denotes one value, so its existential is one, and the path's own
/// projection names it — a hand-written `h.s.E` is that neutral (WI-400's path identity). Opened
/// fresh, the read and the written spelling were two types: `Strm.each(h.s, g)` refused a `g`
/// declaring `-h.s.E` against the read's `s.E` (MEASURED), and two reads of `h.s` did not
/// agree. A read off what no path names — a call's result, `mk().s` — keeps the fresh rigid;
/// the expression read and a written projection's receiver ([`resolve_receiver_path_type`])
/// both come here, so they cannot disagree about which slots a path names.
///
/// THE TOP LEVEL ONLY: a slot nested inside a written binding (`s: Strm[T = List[T = ?]]`) has
/// no projection to name it ([`UnwrittenFill::Anonymous`]) and opens to a rigid. A NAMED variable
/// the field writes as a top-level slot (`a: Pair[A = ?x, B = ?x]`) takes the projection of the
/// first slot it fills, so the tie holds and the path names it (`h.a.B` is `h.a.A`).
///
/// `record`: where this reading is kept ([`PathOpenings`]) — a path's field read once, so every
/// later reading of it takes the rigids this one opened; `None` opens afresh.
#[allow(clippy::too_many_arguments)]
pub(super) fn open_existentials(
    kb: &mut KnowledgeBase,
    mut opened: HashMap<u32, Value>,
    ret: &Value,
    held: &HashSet<u32>,
    brought: &[VarId],
    path: Option<ValuePath<'_>>,
    record: Option<Recorded<'_>>,
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Option<Value> {
    let record = record.and_then(|r| r.openings.slot(kb, r));
    if let Some(slot) = &record {
        if let Some(read) = slot.field(kb, ret) {
            return Some(read);
        }
        slot.seed(brought, &mut opened);
    }
    if let Some(path) = path {
        if let TypeExtractor::Parameterized { bindings, .. } = extract_type(kb, ret) {
            for (param, v) in &bindings {
                let Some(vid) = value_flex_var_id(kb, v) else {
                    continue;
                };
                if opened.contains_key(&vid.raw()) || !brought.iter().any(|b| b.raw() == vid.raw())
                {
                    continue;
                }
                let named = UnwrittenFill::Projection(path).mint(kb, *param, span);
                opened.insert(vid.raw(), named);
            }
        }
    }
    for vid in brought {
        if !opened.contains_key(&vid.raw()) {
            let fresh = kb.fresh_var(vid.name());
            let rigid = kb.alloc(Term::Var(Var::Rigid(fresh)));
            opened.insert(vid.raw(), Value::term(rigid));
        }
    }
    let read = rigidify_unwritten_sort_params(
        kb,
        match path {
            Some(path) => UnwrittenFill::Projection(path),
            None => UnwrittenFill::Anonymous,
        },
        ret,
        SlotPosition::CallResult {
            opened: &opened,
            held,
        },
        span,
        owner,
    );
    if let Some(slot) = record {
        slot.keep(brought, &opened, ret, read.as_ref().unwrap_or(ret));
    }
    read
}

/// ONE OPENING OF A STABLE PATH. What a holder at a stable value path leaves open is opened once
/// for the holder: each field's slots where the field is first read, and each NAMED variable of
/// its constructor where a field that writes it is first read. Every later reading of the path
/// takes that opening — the expression read `h.s`, a written projection `h.s.T`, a pattern binder
/// over `h` — so they agree. A top-level slot is named by the path whoever reads it
/// ([`open_existentials`]); what the record decides is a slot NESTED in a written binding (`s:
/// Strm[T = List[T = ?]]`), which only a rigid stands for, and a named variable two fields share
/// (`two(a: Box[T = ?x], b: Box[T = ?x])`), which is one unknown for `t.a` and `t.b`.
///
/// Three lifetimes, one shape: a body's, held by its [`TypingEnv`] and shared by every clone of
/// it, keyed by the path as the body spells it — a binder symbol is fresh per binding site, so a
/// path names one value for the whole body; a call's, carried by its frames, keyed by the CALLEE's
/// path for an argument that is no path, so the hint, the parameter, the return and the effects
/// of one call read one unknown where each used to open its own; and a member rule comparison's
/// ([`ComparedOpenings`]).
///
/// AT THE TYPES ITS NAMES ARE BOUND AT, in a body's and a call's: a path names one value for its
/// body and an argument one for its call, so a holder is read at its own type, and at the type a
/// name of the path is bound at — a `let` that writes its variable's type (`let t: Hold3 = k`
/// over `k: hold3`, WI-20261221-0H36M) — and nowhere else. One read at any other type is a re-key
/// that gave the path another value, and a panic in every build ([`Self::slot`]; a debug
/// assertion until WI-20261221-0H36M, a release build opening the path afresh). It found one: an
/// argument the call wraps in `some(…)` re-keyed the option parameter as the argument, so `f(o:
/// Option[T = Hold3], x: o.value.s.T)` called as `f(k, …)` read the holder `k` at `Option[T =
/// Hold3]` ([`wrapped_arg_params`] reaches the argument through the payload now). A comparison's
/// record reads a holder at either declaration's type, by design. The rigids are the body check's: the
/// record lives no longer than the env, the call or the comparison that holds it, so none
/// outlives the check ([`value_contains_rigid`]).
#[derive(Clone, Default)]
pub(super) struct PathOpenings {
    /// Each holder path's openings, one per type it is read at ([`HolderOpenings`]).
    held: Rc<std::cell::RefCell<HashMap<Vec<Symbol>, HolderOpenings>>>,
    /// The types a path is named at, per path: the value's own, and the one a name of it is
    /// bound at — a `let` that writes its variable's type (`let t: Hold3 = k` over `k: hold3`
    /// names `k` at both), a pattern binder over the path ([`Self::aliased_at`]).
    aliases: Rc<std::cell::RefCell<HashMap<Vec<Symbol>, Vec<Value>>>>,
    /// A comparison's record ([`ComparedOpenings`]), which no other can be.
    one_argument: bool,
}

/// The record of the member rule's comparison of a spec operation with its member, where the two
/// declarations type one argument at a position, each at its own type (`h: cat` and `h:
/// Animal`): a path over it is one value's, read at either type, so the second reading takes the
/// first's opening. A member narrower there, or unrelated, is refused at the parameter itself,
/// which the rule compares before any projection reads it. Only this type is read so
/// ([`Receivers::Compared`]), and a body's or a call's record cannot be one.
pub(super) struct ComparedOpenings(PathOpenings);

impl ComparedOpenings {
    pub(super) fn new() -> Self {
        ComparedOpenings(PathOpenings {
            one_argument: true,
            ..PathOpenings::default()
        })
    }

    pub(super) fn record(&self) -> &PathOpenings {
        &self.0
    }
}

/// What a [`PathOpenings`] holds for one holder path: the value's named variables, and its
/// fields opened at each type the holder is read at.
#[derive(Default)]
struct HolderOpenings {
    /// The holder's named variables, opened — the VALUE's, so one for every type it is read at
    /// (`two(a: Box[T = ?x], b: Box[T = ?x])` read as `k.a` and as `t.b` through `let t: Two =
    /// k` is one `?x`).
    named: HashMap<u32, Value>,
    /// One per type the holder is read at, the first first.
    at: Vec<HolderOpening>,
}

/// One type's opening of a holder.
struct HolderOpening {
    /// The holder's type the opening was made at.
    ty: Value,
    /// Each field read off the holder, opened.
    fields: HashMap<Symbol, Value>,
    /// Each field's type at `ty`, before it was opened: what a reading of the field at another
    /// type of the holder is compared by ([`RecordSlot::field`]).
    declared: HashMap<Symbol, Value>,
}

impl HolderOpening {
    fn at(ty: &Value) -> Self {
        HolderOpening {
            ty: ty.clone(),
            fields: HashMap::new(),
            declared: HashMap::new(),
        }
    }
}

/// One reading [`open_existentials`] keeps in `openings`: the field at `path`, read off a holder
/// of type `holder`.
#[derive(Clone, Copy)]
pub(super) struct Recorded<'a> {
    pub(super) openings: &'a PathOpenings,
    pub(super) path: ValuePath<'a>,
    pub(super) holder: &'a Value,
}

/// A [`Recorded`] reading whose holder the record may speak for.
struct RecordSlot<'a> {
    openings: &'a PathOpenings,
    holder: Vec<Symbol>,
    field: Symbol,
    /// Which of the holder's openings — the one at this reading's type.
    at: usize,
}

impl PathOpenings {
    /// The path `path` is named at `ty`. Every name is, at the type it is bound at
    /// ([`TypingEnv::bind_var`]); a field's path at the type its reading opened it to
    /// ([`RecordSlot::keep`]); and the path a binder over a path names, at the binder's type —
    /// which a `let` that writes its variable's type makes another than the path's own (`let t:
    /// Hold3 = k` over `k: hold3` names `k` at `Hold3` as well as `hold3`). [`Self::slot`] admits
    /// a holder read at two types only where both are among these. A quantified type recorded so
    /// matches no reading, each of which instantiates it; no reading is through one: a path's
    /// value's variables are a binder's in scope, which a `let` does not quantify.
    pub(super) fn aliased_at(&self, path: Vec<Symbol>, ty: &Value) {
        self.aliases
            .borrow_mut()
            .entry(path)
            .or_default()
            .push(ty.clone());
    }

    /// `r`'s place in the record: `None` for a path with no holder (a bare variable).
    ///
    /// ONE VALUE, READ AT TWO TYPES (WI-20261221-0H36M, user 2026-12-24): a name of a path is
    /// read at the type it is bound at, which a `let` that writes its variable's type makes
    /// another than the path's own (§8.1: `let t: Hold3 = k` over `k: hold3` makes `t.s.T`
    /// `k.s.T`). So a holder has an opening per type it is read at, and a field read at the
    /// second takes the first's where the two types give the field one type
    /// ([`RecordSlot::field`]). Two types that are not BOTH ones the path is named at
    /// ([`Self::aliased_at`]) are the path given another value — a re-key, the defect this check
    /// was written for (an argument wrapped in `some(…)` keyed the option parameter `o:
    /// Option[T = Hold3]` as the argument `k: Hold3`; [`wrapped_arg_params`]): a broken
    /// invariant, so a panic in every build. It was a debug assertion, and a release build
    /// opened the path afresh; a `let` writing another type reached it (MEASURED 2026-12-24, the
    /// debug CLI). A comparison's record reads a holder at either declaration's type, by design,
    /// and keeps one opening.
    fn slot<'a>(&'a self, kb: &KnowledgeBase, r: Recorded<'_>) -> Option<RecordSlot<'a>> {
        let (&field, init) = r.path.fields.split_last()?;
        let holder: Vec<Symbol> = std::iter::once(r.path.head).chain(init.iter().copied()).collect();
        let mut map = self.held.borrow_mut();
        let openings = &mut map.entry(holder.clone()).or_default().at;
        let at = match openings.iter().position(|e| views_structurally_equal(kb, &e.ty, r.holder)) {
            Some(at) => at,
            None if !openings.is_empty() && self.one_argument => 0,
            None => {
                if let Some(first) = openings.first() {
                    let aliases = self.aliases.borrow();
                    let named_at = |ty: &Value| {
                        aliases.get(&holder).is_some_and(|tys| {
                            tys.iter().any(|t| views_structurally_equal(kb, t, ty))
                        })
                    };
                    if !(named_at(r.holder) && named_at(&first.ty)) {
                        panic!(
                            "the holder `{}` was opened at `{}` and is read at `{}`, which are not \
                             both types the path is named at: a re-key gave a path another value \
                             (WI-20261221-0H36M)",
                            holder
                                .iter()
                                .map(|s| kb.local_name_of(*s))
                                .collect::<Vec<_>>()
                                .join("."),
                            type_display_name_value(kb, &first.ty),
                            type_display_name_value(kb, r.holder),
                        );
                    }
                }
                openings.push(HolderOpening::at(r.holder));
                openings.len() - 1
            }
        };
        Some(RecordSlot {
            openings: self,
            holder,
            field,
            at,
        })
    }
}

impl RecordSlot<'_> {
    fn with<R>(&self, f: impl FnOnce(&mut HolderOpenings) -> R) -> R {
        let mut map = self.openings.held.borrow_mut();
        f(map.get_mut(&self.holder).expect("a slot's holder is recorded"))
    }

    /// The field as an earlier reading opened it: at this reading's type of the holder, or —
    /// the holder's first reading at this type — at another type of it whose field is the one
    /// `declared` is (an entity and its sort, `hold3` and `Hold3`), which this type then keeps.
    /// A field the two types give apart (`Box[T = Animal]` over a `Box[T = cat]`) is read at each
    /// type on its own, so neither reading's type depends on which came first.
    fn field(&self, kb: &KnowledgeBase, declared: &Value) -> Option<Value> {
        let shared = self.with(|h| {
            if let Some(read) = h.at[self.at].fields.get(&self.field) {
                return Err(read.clone());
            }
            let read = h.at.iter().enumerate().find_map(|(i, e)| {
                let same = i != self.at
                    && e.declared
                        .get(&self.field)
                        .is_some_and(|d| views_structurally_equal(kb, d, declared));
                same.then(|| e.fields.get(&self.field).cloned()).flatten()
            });
            if let Some(read) = &read {
                let mine = &mut h.at[self.at];
                mine.fields.insert(self.field, read.clone());
                mine.declared.insert(self.field, declared.clone());
            }
            Ok(read)
        });
        match shared {
            // Kept at this type already, and named there when it was.
            Err(kept) => Some(kept),
            Ok(Some(read)) => {
                self.name_the_field_at(&read);
                Some(read)
            }
            Ok(None) => None,
        }
    }

    /// The field's path is named at the type its reading opened it to: what a reading of the
    /// path itself (`k.s.t` over `k.s`) is at, beside a name of it (`let s: … = k.s`).
    fn name_the_field_at(&self, read: &Value) {
        let mut path = self.holder.clone();
        path.push(self.field);
        self.openings.aliased_at(path, read);
    }

    /// The holder's named variables an earlier reading opened, for this one.
    fn seed(&self, brought: &[VarId], opened: &mut HashMap<u32, Value>) {
        self.with(|h| {
            for vid in brought {
                if let Some(v) = h.named.get(&vid.raw()) {
                    opened.entry(vid.raw()).or_insert_with(|| v.clone());
                }
            }
        })
    }

    /// Keep this reading: the field as `read`, its type `declared` before it was opened, and
    /// the named variables it opened.
    fn keep(
        &self,
        brought: &[VarId],
        opened: &HashMap<u32, Value>,
        declared: &Value,
        read: &Value,
    ) {
        self.with(|h| {
            for vid in brought {
                if let Some(v) = opened.get(&vid.raw()) {
                    h.named.entry(vid.raw()).or_insert_with(|| v.clone());
                }
            }
            let mine = &mut h.at[self.at];
            mine.fields.insert(self.field, read.clone());
            mine.declared.insert(self.field, declared.clone());
        });
        self.name_the_field_at(read);
    }
}

/// WI-20261001-80ZV8 — ONE CONSTRUCTOR PATTERN'S OPENING OF THE FIELDS IT DESTRUCTURES.
///
/// A field declared with a slot left open — `next: Box[T = ?]`, a bare `item: Box` of
/// another sort, a named `a: Box[T = ?x]` — holds ANY instance: the value was built with
/// whatever its author passed, and nothing in the holder's type says which. So taking it out
/// is a USE of an existential, exactly as a call's result is ([`open_existential_return`]),
/// and it opens the same way: a fresh rigid per slot, and ONE per named variable for the whole
/// pattern — `two(a: Box[T = ?x], b: Box[T = ?x])` says the two agree, and `case two(p, q)`
/// keeps that. A field READ (`h.item`) already opened, through the call it is; a pattern
/// binder did not, and `case node(n) -> takes_int(n)` loaded over a `node` holding a `Box` of
/// `String` (MEASURED: the binder kept the declaration's own variable, which any use binds).
///
/// WHICH VARIABLES ARE THE DECLARATION'S is read off the fields AS DECLARED, before the
/// scrutinee's type arguments are substituted into them: what arrives with the scrutinee is
/// the scrutinee's (`held`), and the sort's own parameters are what it instantiates. Read
/// after, a scrutinee whose element nothing has fixed yet would have that variable opened out
/// from under its own inference.
pub(super) struct FieldOpening {
    /// This pattern's rigid for each NAMED variable the fields declare.
    opened: HashMap<u32, Value>,
    /// The scrutinee's own variables, which stay.
    held: HashSet<u32>,
}

impl FieldOpening {
    /// The opening for one pattern of a constructor of `sort` whose fields are `declared`,
    /// over a scrutinee of type `scrutinee`.
    pub(super) fn of(
        kb: &mut KnowledgeBase,
        sort: Option<Symbol>,
        declared: &[(Symbol, Value)],
        scrutinee: Option<&Value>,
    ) -> Self {
        let own: SmallVec<[u32; 4]> = sort
            .map(|s| {
                sort_type_params_as_pairs(kb, s)
                    .iter()
                    .filter_map(|(_, canonical)| match kb.get_term(*canonical) {
                        Term::Var(Var::Global(vid)) => Some(vid.raw()),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();
        let mut written: Vec<VarId> = Vec::new();
        let mut seen = HashSet::new();
        for (_, ty) in declared {
            crate::kb::node_occurrence::collect_value_type(kb, ty, &mut written, &mut seen);
        }
        let mut opened = HashMap::new();
        for vid in written {
            // An anonymous `?` keeps its per-slot mint, as at a call
            // ([`unbound_return_vars`]).
            if own.contains(&vid.raw()) || anonymous_var_name(kb, vid.name()) {
                continue;
            }
            let fresh = kb.fresh_var(vid.name());
            let rigid = kb.alloc(Term::Var(Var::Rigid(fresh)));
            opened.insert(vid.raw(), Value::term(rigid));
        }
        let mut held = HashSet::new();
        if let Some(scrutinee) = scrutinee {
            let mut vars: Vec<VarId> = Vec::new();
            let mut seen = HashSet::new();
            crate::kb::node_occurrence::collect_value_type(kb, scrutinee, &mut vars, &mut seen);
            held.extend(vars.iter().map(|v| v.raw()));
        }
        FieldOpening { opened, held }
    }

    /// `field_type` — a field's declared type at the scrutinee — with what it leaves open
    /// opened; itself where it leaves nothing. `binder` is the sub-pattern's variable, where
    /// it is one.
    ///
    /// A BINDER'S OPEN SLOT IS NAMED BY THE BINDER (`n.T`), as a parameter's is by the
    /// parameter ([`UnwrittenFill::Projection`]), and for the same reason: the unknown has a
    /// name the rest of the body can state. An anonymous rigid in an EFFECT-ROW slot did not:
    /// `case holder(b) -> Ctr.pick(o, c: b)` over a bare `b: Bag` incurs `b.EB`, which the
    /// operation's declared `o.EB` does not cover — and with the row a nameless rigid the
    /// effect was not reported at all (MEASURED: `wi_0rp29_call_binding
    /// a_mixed_calls_receiver_row_is_the_bound_arguments` loaded clean under the first cut of
    /// this opening). A sub-pattern that is not a variable has no name to give, and takes
    /// the anonymous rigid a call's result takes.
    pub(super) fn open(
        &self,
        kb: &mut KnowledgeBase,
        field_type: Value,
        binder: Option<Symbol>,
        span: crate::span::SourceSpan,
        owner: Option<Symbol>,
    ) -> Value {
        rigidify_unwritten_sort_params(
            kb,
            match binder {
                Some(name) => UnwrittenFill::Projection(ValuePath::var(name)),
                None => UnwrittenFill::Anonymous,
            },
            &field_type,
            SlotPosition::CallResult {
                opened: &self.opened,
                held: &self.held,
            },
            span,
            owner,
        )
        .unwrap_or(field_type)
    }
}

/// The variables of a call's argument types as its σ reads them: what the ARGUMENTS can put into
/// a return a type constructor reduced, which [`SlotPosition::CallResult`] keeps. Read off the
/// arguments, not as what σ added to the declared return: a projection the elimination discharged
/// against an argument carries that argument's variables into the declared return itself
/// (`project(r, …) -> Relation[T = Project[T = r.T, …]]`), and read as the return's own they were
/// opened — `getl(q)` over `-> FieldOf[T = Pair[A = p.A, B = p.B], Name = "l"]` read a list of a
/// fresh rigid (MEASURED: review 9's /simplify).
/// WI-20261001-80ZV8 (user, 2026-10-04: "and now do 4") — A NAME NEVER HAS AN OPEN SLOT IN
/// ITS TYPE. `ty`, the type of a value about to be bound to `binder` (a `let`, a pattern
/// variable) or destructured (`binder` `None`: a scrutinee), with every slot it leaves OPEN
/// closed: in a COVARIANT position to the bottom type, `Nothing` ([`SlotPosition::Named`]);
/// anywhere else to an unknown of its own — the binder's projection (`x.T`), as a declared
/// parameter's unwritten slot is and a pattern binder's field is ([`FieldOpening`]); an
/// anonymous rigid where there is no name.
///
/// WHERE AN OPEN SLOT COMES FROM: a call that fixes a parameter of its callee's sort by
/// none of bracket, arguments and expected type leaves that slot open in its result
/// (`leave_unfixed_slots_open`), and a nullary constructor's type is its sort with nothing
/// written. INSIDE ONE EXPRESSION that is what lets the enclosing call say the rest — `put(
/// empty(), "a", 1)`, `mplus(empty(), pure(1))` — or the other arm of a branch join
/// ([`open_slots_said_by`]), and it stays so. BOUND TO A NAME it was read by each use as
/// that use liked: `let x = MutableStack.new()` took an `Int64` and then a `String`, one
/// value at two instances (MEASURED: `wi_80zv8_named_open_slot_test`), which is wrong for
/// anything that can be written through (a stack, a cell, a logic variable) and was right
/// only by luck for an empty list. Closed, the name is ONE instance, unknown: a use that
/// needs a particular one is refused naming `x.T`, and the author says which at the binding
/// (`let x: Box[T = Int64] = …`) or at the call.
///
/// THE INTERIM FOR INFERENCE, not instead of it: the precise reading makes the slot a
/// variable of the body that later uses solve, Hindley–Milner style, and closes only what
/// nothing solved (WI-20261004-KEGNC, which says where that needs a substitution to
/// outlive a call). Every program this admits, that one admits.
///
/// A flexible variable with a NAME is not an open slot here ([`slot_is_open`]) — an
/// un-annotated binder's own type — and is left as it was. It is still read at two
/// instances (`lambda (b) -> add(b, 1) + add(b, "s")`), which is the same ticket's.
pub(super) fn closed_where_named(
    kb: &mut KnowledgeBase,
    ty: Value,
    binder: Option<Symbol>,
    bound: BinderOf,
    span: crate::span::SourceSpan,
    owner: Option<Symbol>,
) -> Value {
    rigidify_unwritten_sort_params(
        kb,
        match binder {
            Some(name) => UnwrittenFill::Projection(ValuePath::var(name)),
            None => UnwrittenFill::Anonymous,
        },
        &ty,
        // A DECLARED type's open slot is never the bottom type ([`BinderOf`]): the walk
        // starts as it goes on under an invariant slot.
        SlotPosition::Named {
            covariant: bound == BinderOf::Value,
            declared: bound == BinderOf::Declaration,
        },
        span,
        owner,
    )
    .unwrap_or(ty)
}

/// The NAMED variables a type-constructor reduction brought into a call's result
/// ([`open_existential_return`]'s `brought`): those `after` holds that `before` — the declared
/// return as the call's σ read it — did not, the arguments' own (`held`) set aside. An
/// anonymous one is opened per slot already and is not listed.
pub(super) fn vars_a_reduction_brought(
    kb: &KnowledgeBase,
    before: &Value,
    after: &Value,
    held: &HashSet<u32>,
) -> Vec<VarId> {
    let vars_of = |v: &Value| {
        let mut vars: Vec<VarId> = Vec::new();
        let mut seen = HashSet::new();
        crate::kb::node_occurrence::collect_value_type(kb, v, &mut vars, &mut seen);
        vars
    };
    let before = vars_of(before);
    vars_of(after)
        .into_iter()
        .filter(|v| {
            !held.contains(&v.raw())
                && !before.iter().any(|b| b.raw() == v.raw())
                && !anonymous_var_name(kb, v.name())
        })
        .collect()
}

pub(super) fn vars_the_arguments_put<'v>(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    arg_types: impl Iterator<Item = &'v Value>,
) -> HashSet<u32> {
    let mut seen = HashSet::new();
    let mut vars = Vec::new();
    for ty in arg_types {
        let ty = walk_type_deep_value(kb, subst, ty);
        crate::kb::node_occurrence::collect_value_type(kb, &ty, &mut vars, &mut seen);
    }
    vars.iter().map(|v| v.raw()).collect()
}

/// WI-1078 — THIS CALL'S OPENING OF THE CALLEE'S UNBOUND RETURN VARIABLES: one fresh
/// `Var::Rigid` per unbound variable, keyed by the variable it stands for. Empty (the
/// overwhelmingly common case) when the declared return has no variable the signature leaves
/// unbound, and then nothing below it behaves differently from WI-1063.
///
/// WHAT WI-1063 LEFT OPEN. Its call-side narrowing reads only an ANONYMOUS slot as unwritten
/// ([`value_is_anonymous_wildcard`]), so its own headline exploit survived writing `E = ?E`
/// where the refused program omitted the slot — `-> Stream[T = Int64, E = ?E]` put `{Error}`
/// into a parameter declaring `E = {}`. `docs/kernel-language.md` §"Sort composition" is
/// explicit that BOTH spellings express existential quantification and that a name buys only
/// binding "across the term", so the exemption had no rule behind it.
///
/// BOUND IS A PROPERTY OF THE SIGNATURE, NOT OF THE SPELLING. A variable the declaration also
/// uses somewhere the CALLER supplies or instantiates is an ordinary universally-quantified
/// parameter and must be left flexible — this call's arguments are what pin it. Three such
/// places, each a real population and each with its own back-out measurement:
///
/// * a PARAMETER type — `interleave(a: LogicalStream[T = ?A, E = ?E], …) -> LogicalStream[T =
///   ?A, E = ?E]`. This is the case the rule exists to separate out; dropping it also costs
///   `wi186_free_standing_parametric_test::make_pair_free_standing_parametric_returns_pair`;
/// * the operation's OWN `[A]` binders — `mk3[A]() -> List[T = A]`, whose §5.6 reading is that
///   the CALLER instantiates `A`. `seed_op_type_args` binds these from an explicit `mk3[A =
///   …]`, and opening one would skolemize a parameter out from under its own inference (the
///   `FilteredStream.splitFirst` failure WI-1063 measured for the broad flex test). Dropping
///   it costs 16 tests across WI-204/236/270/427/734 — much the widest of the three;
/// * a `requires` clause. `-> C requires Monoid[C]` is a universal WITH A BOUND, which is
///   precisely the shape WI-1079 records as `PolyType`'s binder-plus-bound; reading its
///   variable as existential would refuse the dispatch that clause exists to drive.
///
/// The DECLARED EFFECTS are deliberately not a fourth. A row the operation INCURS is on the
/// same side of the arrow as the return — `-> Stream[E = ?E] effects ?E` says "the row I hand
/// back is the row I incur", which relates two positive positions to each other and binds
/// neither. Measured: no corpus declaration ties a return variable to its effect row, so this
/// is a reading rather than a cost.
///
/// ONE RIGID PER VARIABLE, NOT PER SLOT, and that is the half of the rule the NAME earns.
/// `?` is fresh at each occurrence and keeps [`UnwrittenFill::Anonymous`]'s per-slot mint;
/// `mkpair() -> Pair[A = ?t, B = ?t]` states that its two components AGREE, so the opening
/// must preserve that agreement — `Pair[A = ρ, B = ρ]`, one ρ. Keying the map on the
/// VARIABLE, not on the slot, is what makes the tie survive the opening; it is also why the
/// consumer's `wantsame(p: Pair[A = Int64, B = Int64])` is now refused, which is the
/// existential reading applied to a tie rather than a new judgement about ties.
///
/// THE CANDIDATES COME FROM THE DECLARATION, NEVER FROM `ret`, and this is the difference
/// between the rule and a regression. By the time Path 1 calls this, `ret` has been through
/// `eliminate_type_projections` and the WI-459 re-key: `takeN(s: Stream, n: Int64) -> List[T =
/// s.T]` arrives as `List[T = ?x]`, where `?x` is the RECEIVER's variable substituted in. That
/// variable is in no parameter type of `takeN`, so reading candidates off `ret` classifies it
/// unbound and skolemizes the caller's own row — DRIVEN, it is
/// `wi714_relation_reference_test::wi714_cross_sort_rule_body_subgoal`, which fails at
/// `expected List[T = Int64], got List[T = ?x]`. Only a variable the AUTHOR WROTE in the
/// declared return can be the existential this ticket is about; `ret` is consulted solely as
/// the cheap gate that keeps a variable-free result off the signature read.
///
/// The map is keyed on `VarId::raw()` — a `VarId` is not `Hash` — and its values are the
/// minted rigids as [`Value`]s, ready to drop into a binding.
fn unbound_return_var_openings(
    kb: &mut KnowledgeBase,
    callee_op: Symbol,
    ret: &Value,
) -> HashMap<u32, Value> {
    let mut opened = HashMap::new();
    for vid in unbound_return_vars(kb, callee_op, ret) {
        let fresh = kb.fresh_var(vid.name());
        let rigid = kb.alloc(Term::Var(Var::Rigid(fresh)));
        opened.insert(vid.raw(), Value::term(rigid));
    }
    opened
}

/// WI-1078's classification WITHOUT the mint — the variables of `callee_op`'s declared return
/// that its signature leaves UNBOUND, each of which [`unbound_return_var_openings`] opens to a
/// fresh ρ: an unbound variable in a return is existential, on the callee's own sort as on
/// any other. `-> MyStream[T = Int64]` and `-> MyStream[T = Int64, E = ?E]` are one type
/// (`docs/kernel-language.md` §"Sort composition"), and WI-1078 exists because they had
/// drifted apart at the call.
fn unbound_return_vars(kb: &KnowledgeBase, callee_op: Symbol, ret: &Value) -> Vec<VarId> {
    // No variable survives into this call's result, so no slot below can match one. Nearly
    // every call in the corpus stops here, which is what keeps the signature read off the hot
    // path.
    let mut in_result: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    crate::kb::node_occurrence::collect_value_type(kb, ret, &mut in_result, &mut seen);
    if in_result.is_empty() {
        return Vec::new();
    }
    let Some(op) = lookup_operation_info_full(kb, callee_op) else {
        // No readable signature, so no variable can be SHOWN unbound. WI-1063's reading
        // stands for this call; it is the answer that changes nothing, which is the right one
        // when the evidence the rule runs on is absent.
        return Vec::new();
    };
    // ONE WALK ANSWERS BOTH SIDES, and it is the walk the `close`/`open`/σ rewriters already
    // use ([`collect_value_type`], WI-378). The first cut hand-rolled a second one over the
    // `TypeNode` arms and lost two carriers it does not look like it would: a `NamedTuple`'s
    // `fields` ride a `Value::Entity` cons-list, and a `Denoted` payload is an Expr spine. A
    // variable missed in the RETURN merely leaves that slot alone, but one missed in a
    // PARAMETER reads a BOUND variable as existential and skolemizes it — so the two must not
    // be able to disagree, and now they cannot.
    let mut candidates: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    crate::kb::node_occurrence::collect_value_type(kb, &op.return_type, &mut candidates, &mut seen);
    let bound = signature_bound_vars(kb, callee_op, &op.params, &op.requires, &op.type_params);
    let mut unbound = Vec::new();
    for vid in candidates {
        if bound.iter().any(|b| b.raw() == vid.raw()) {
            continue;
        }
        // Only a variable that actually SURVIVES into this call's result can reach a slot, so
        // one that the elimination already substituted away costs no mint. A rigid is interned
        // for the KB's lifetime, and this runs per call.
        if !in_result.iter().any(|r| r.raw() == vid.raw()) {
            continue;
        }
        // An ANONYMOUS carrier keeps its per-SLOT mint below — `?` names nothing and ties
        // nothing, so giving it a per-VARIABLE entry here would be the one case where the
        // sharing this map exists for is wrong. (It would also be invisible on the parser's
        // carrier, where every bare `?` is already its own `VarId`; it is `?_`, a scope-SHARED
        // var the parser and [`value_is_anonymous_wildcard`] both read as anonymous, that the
        // distinction is actually about.) Shared predicate, for the reason stated there.
        if anonymous_var_name(kb, vid.name()) {
            continue;
        }
        unbound.push(vid);
    }
    unbound
}

/// WI-1078's BOUND SET, given its own name by WI-1083 because a second consumer arrived
/// and the two must not be able to disagree: the variables `callee_op`'s SIGNATURE binds
/// — the ones the CALLER supplies or instantiates, as opposed to the existentials
/// [`unbound_return_vars`] opens.
///
/// THE THIRD CONSUMER IS THE BODY (WI-1FKR2), and it is what makes "caller supplies or
/// instantiates" bite on the implementation side: a variable this set names is universally
/// quantified, so [`check_operation_bodies`] SKOLEMIZES it exactly as WI-392 skolemizes an
/// `[A]` binder — the body must hold for every instantiation. Takes the signature as SLICES
/// rather than an [`OperationInfoFull`] only because that consumer holds an
/// `OpInfoRecord`; the fields are the same three.
///
/// THE TWO QUESTIONS ARE ONE QUESTION, AND THAT IS THE POINT. Read negatively it says
/// which return variables are existential (WI-1078). Read positively it says which
/// variables a ∀ over this signature quantifies — the binder list of the [`TypeExtractor
/// ::PolyType`] the eta lift mints. WI-1079's hand-over to WI-1083 asked exactly this
/// ("WHO GENERALIZES, AND WHEN"), and warned that a binder list read as *only* an
/// operation's own `[A]` would classify `mplus(a: LogicalStream[?A], b: LogicalStream[?A])
/// -> LogicalStream[?A]` — whose `type_params` is EMPTY — as unbound and refuse a program
/// that loads today. It does not, because the ∀'s binders ARE this set: generalization
/// happens HERE, at the eta lift that consumes it, and nowhere else.
///
/// FOUR SOURCES: a PARAMETER type, a `requires` clause, the operation's own `[A]` binders
/// (each measured on WI-1078, [`unbound_return_var_openings`]'s header), and the DECLARING
/// SORT's parameters, which are the operation's too. The declared EFFECTS are deliberately
/// not a fifth: a row the operation incurs sits on the same side of the arrow as the
/// return and binds nothing.
///
/// A VARIABLE SHARED ACROSS TWO DECLARATIONS costs this function nothing, which is the
/// other half of WI-1079's question. The set is per-operation and its consumers only ever
/// build a substituted COPY (`instantiate_poly_type` maps each binder to a fresh var
/// rather than binding it), so a `VarId` another declaration also mentions is never
/// written through. Measured anyway: the loader mints a distinct `VarId` per declaration
/// even for one spelling — `idp[A]` and `pair2[A, B]` get different ids for the same
/// `Symbol`.
pub(super) fn signature_bound_vars(
    kb: &KnowledgeBase,
    callee_op: Symbol,
    params: &[(Symbol, Value)],
    requires: &[Value],
    type_params: &[(Symbol, Var)],
) -> Vec<VarId> {
    let mut bound: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for (_, ty) in params {
        crate::kb::node_occurrence::collect_value_type(kb, ty, &mut bound, &mut seen);
    }
    for r in requires {
        crate::kb::node_occurrence::collect_value_type(kb, r, &mut bound, &mut seen);
    }
    // DEDUPED THROUGH THE SAME `seen` the walks above use, which the WI-1078 reading did not
    // need and this one does: `idp[A](x: A) -> A` reaches both sources with ONE variable, and
    // a MEMBERSHIP test cannot tell a doubled entry from a single one while a BINDER LIST can
    // — `∀A, A. …` is not a type. Driven by
    // `wi1083_poly_type_tests::a_type_parameterized_operation_lifts_to_a_forall…`, which
    // asserts the binder count.
    for (_, v) in type_params {
        if let Var::Global(vid) = v {
            if seen.insert(vid.raw()) {
                bound.push(*vid);
            }
        }
    }
    // THE DECLARING SORT'S OWN PARAMETERS ARE A FOURTH ENTRY: a sort's parameters are type
    // parameters of each of its operations (proposal 070 §1.1), fixed by the call as its own
    // `[A]` are — so the ∀ an eta lift mints quantifies them ([`TypeExtractor::PolyType`]),
    // and a return naming one is no existential. They are named in a signature by a `Ref` to
    // the parameter's symbol, which resolves to this variable. (WI-1082 added the entry for
    // another reason, gone with it at proposal 070's stage (e): its elaboration wrote an
    // elided self slot as this very variable.)
    if let Some(parent) = impl_parent_sort_of_op(kb, callee_op) {
        for (_, canonical) in sort_type_params_as_pairs(kb, parent).iter() {
            if let Term::Var(Var::Global(vid)) = kb.get_term(*canonical) {
                if seen.insert(vid.raw()) {
                    bound.push(*vid);
                }
            }
        }
    }
    bound
}

/// WI-1063 — WHICH POSITION [`rigidify_unwritten_sort_params`] is walking. The walk itself is
/// one rule read at two polarities (a parameter's unwritten slot is universal and rigid in the
/// BODY; a return's is existential and rigid at the CALL), and everything the positions
/// disagree about is here.
///
/// | position | an open slot becomes |
/// |---|---|
/// | [`Body`](Self::Body) | [`UnwrittenFill`]'s mint: the parameter's projection at the top, a fresh ρ below |
/// | [`CallResult`](Self::CallResult) | a fresh ρ, the existential opening (WI-1063); one ρ per NAMED unbound variable (WI-1078) |
/// | [`Named`](Self::Named) | `Nothing` in a covariant position; else the name's projection, a fresh ρ where there is no name (WI-20261001-80ZV8) |
///
/// EVERY SORT IS READ ALIKE. Until proposal 070's stage (e) the table had a second column — a
/// reference to the ENCLOSING sort (the callee's own, at a call) took its slot left out as
/// THIS instance's parameter, §3's parametricity tie — and a fourth row, the declaration that
/// tie was written into at load (WI-1082). `Self` writes this instance now, so a slot left
/// out is open whichever sort leaves it.
///
/// WHICH SLOTS COUNT AS OPEN is [`Self::written_slot_is_unwritten`], and it does differ: by
/// the time each position's walk runs, different carriers can still be an author's `?`.
#[derive(Clone, Copy)]
pub(super) enum SlotPosition<'a> {
    /// The operation's own BODY (WI-1059/WI-1061): a declared parameter's type, as the body
    /// reads it.
    Body,
    /// One CALL's result (WI-1063). `opened` is WI-1078's per-call opening of the declared
    /// return's UNBOUND named variables, built once by [`unbound_return_var_openings`] and
    /// empty whenever the signature binds them all.
    CallResult {
        opened: &'a HashMap<u32, Value>,
        /// The variables the ARGUMENTS put into a result a type CONSTRUCTOR reduced (`FieldOf`,
        /// `Concat`, `Without`) — the caller's, never an existential, so a slot holding one
        /// stays. Empty when nothing was reduced. A slot left out, a `?` the declared return
        /// wrote and a `?` the reduction itself brought in (a field declared `E = ?`) are opened.
        held: &'a HashSet<u32>,
    },
    /// WI-20261001-80ZV8 — a VALUE BOUND TO A NAME in a body: a `let`, a pattern variable, a
    /// destructured scrutinee ([`closed_where_named`]). What counts as unwritten is what a
    /// call's result leaves OPEN: a slot left out, an anonymous `?`, the wildcard an empty
    /// literal carries ([`slot_is_open`]).
    ///
    /// `covariant`: the bound type is a VALUE's ([`BinderOf`]) and every slot from its top
    /// down to the one being walked is declared `Covariant` ([`Self::under`]). AN OPEN SLOT
    /// IN SUCH A POSITION IS
    /// `Nothing` (the user's decision of 2026-10-04, the fifth variant): `let xs = nil` is a
    /// `List[T = Nothing]`, which covariance makes a list of every element type —
    /// `cons(head: 1, tail: xs)` and `takes_strings(xs)` both load. It is the type the
    /// author can already write by hand, and it says what is true: a call that fixed no
    /// parameter had no value of that parameter to put in its result. Anywhere else — a
    /// parameter with no `Covariant` fact (`Bag`, `MutableStack`), a slot under one — the
    /// bottom type would be admitted nowhere a value is wanted, and the slot is the name's
    /// own unknown instead, whose refusal names the binding to annotate.
    ///
    /// ONLY A SLOT NO VALUE STANDS IN: one left out, or an empty literal's wildcard. An
    /// anonymous wildcard WRITTEN in the slot is not that — it is how a type not determined
    /// yet is carried (`pair(fst: x, snd: 1)` over an un-annotated lambda binder `x` is a
    /// `Pair[A = ?_, B = Int64]`), and a value does stand there. Given the bottom type,
    /// `let g = lambda (x) -> let p = pair(fst: x, snd: 1)  p` made `g(5)` a `Pair[A =
    /// nothing, B = Int64]`, and `String.length` of its first component loaded (MEASURED,
    /// found reviewing the first cut). Such a slot keeps the name's unknown.
    ///
    /// AN EFFECT ROW IS NOT GIVEN IT, whatever its variance: the bottom of rows is the empty
    /// row, not a type, and such a slot keeps the fill it had.
    ///
    /// IT DOES NOT CLOSE A FUNCTION'S RESULT, which is where it parts from a call's result:
    /// a named function is not the values its calls make, so `let mk = lambda (n: Int64) ->
    /// Bag.empty()` stays a function to an open bag and each `mk(i)` is said by what it
    /// meets. Closed, every call returned ONE unknown and `Bag.add(mk(1), 5)` was refused
    /// (MEASURED: `wi_80zv8_named_open_slot_test`, the first cut of the naming rule, which
    /// borrowed [`Self::CallResult`]).
    ///
    /// `declared`: the type is a DECLARATION's, a lambda parameter's annotation, and a slot it
    /// leaves out is named as an operation's parameter's is ([`unwritten_signature_slot`]).
    Named { covariant: bool, declared: bool },
}

impl SlotPosition<'_> {
    /// This position, one level down: inside the binding of `sort`'s parameter `param`.
    /// Only [`Self::Named`] changes — it stays covariant only under a `Covariant`
    /// parameter.
    fn under(self, kb: &KnowledgeBase, sort: Symbol, param: Symbol) -> Self {
        match self {
            SlotPosition::Named { covariant, declared } => SlotPosition::Named {
                covariant: covariant && param_is_covariant(kb, sort, param),
                declared,
            },
            other => other,
        }
    }

    /// Is an open slot of `sort`'s parameter `param` here the bottom type? See
    /// [`Self::Named`].
    fn is_said_to_be_nothing(self, kb: &mut KnowledgeBase, sort: Symbol, param: Symbol) -> bool {
        if !matches!(self, SlotPosition::Named { covariant: true, .. })
            || !param_is_covariant(kb, sort, param)
        {
            return false;
        }
        let short = short_name_of(kb.local_name_of(param)).to_owned();
        !sort_param_is_effect_row(kb, sort, &short)
    }

    /// Does a slot the author DID write nevertheless count as unwritten here? Every position
    /// answers yes for the same reason — kernel-language §"Expansion during unification" says
    /// spelling a slot `?` means exactly what omitting it means — and they disagree only about
    /// which carriers can still be an author's `?` by the time the walk sees them.
    ///
    /// IN THE BODY, ANY STILL-FLEXIBLE VARIABLE IS ONE. That is WI-1056's four-spellings
    /// agreement: by then the op's own `[E]` and its enclosing sort's parameters are already
    /// `Var::Rigid` (WI-392/WI-942), so nothing else is left flexible.
    ///
    /// AT A CALL, THE BROAD TEST WOULD READ THE OPPOSITE FACT, so this asks a narrower
    /// question in two parts. The signature a call site sees is the KB's `OperationInfo`,
    /// where NOTHING has been rigidified: the op's `[Elem]`, the enclosing sort's parameters,
    /// and a `s.T` projection already eliminated against the receiver are all still flexible
    /// Globals, and they are precisely the slots this call is about to BIND. MEASURED, and it
    /// is why this is a policy and not a shared constant: with the body's answer here the
    /// stdlib reports `FilteredStream.splitFirst`'s `Pair[A = Elem]` re-minted as an unrelated
    /// `Pair[A = ?A]` — the op's own type parameter skolemized out from under its own
    /// inference.
    ///
    /// The two parts are an ANONYMOUS carrier — `Stream[T = Int64, E = ?]`, which pins nothing
    /// anywhere — and WI-1078's UNBOUND NAMED one: a variable this signature uses ONLY in its
    /// return, which is the existential the polarity rule describes and which WI-1063's
    /// anonymous-only reading let through. A named variable can be TIED across slots
    /// (`Pair[A = ?t, B = ?t]` says "these two agree, whatever they are"), and the tie
    /// survives — [`unbound_return_var_openings`] keys its mint on the VARIABLE, so both slots
    /// take one ρ. What does NOT reach this arm is a variable the signature binds elsewhere
    /// (a parameter, an `[A]` binder, a `requires` bound); that map is empty of it, and
    /// [`merge_annotation_bindings`] replaces only the anonymous spelling for the same reason.
    fn written_slot_is_unwritten(self, kb: &KnowledgeBase, v: &Value) -> bool {
        match self {
            SlotPosition::Body => value_is_flex_var(kb, v),
            // A variable the ARGUMENTS put into a reduced result is the caller's and stays:
            // `Pair.mk(1).l` reads the receiver's `List[T = ?_]`, and opened, no annotation
            // could say what it was. A `?` the reduction brought in is still opened: a field
            // read `h.s` of `s: Stream[T = Int64, E = ?]` is the holder's existential, and left
            // flexible it was admitted as a pure stream (MEASURED: review 9's fix pass).
            SlotPosition::CallResult { opened, held } => {
                let vid = value_flex_var_id(kb, v).map(|vid| vid.raw());
                !vid.is_some_and(|raw| held.contains(&raw))
                    && (value_is_anonymous_wildcard(kb, v)
                        || vid.is_some_and(|raw| opened.contains_key(&raw)))
            }
            // What a value leaves open, and nothing else: a flexible variable with a name
            // is an un-annotated binder's own type, which the body shares.
            SlotPosition::Named { .. } => slot_is_open(kb, v),
        }
    }

    /// WI-1078 — the rigid THIS call opened `v`'s variable to, when `v` is one of the callee's
    /// unbound named return variables. `None` everywhere else, and the fill falls back to
    /// [`UnwrittenFill`]'s per-slot mint — which is what an anonymous `?` and an omitted slot
    /// both want, since neither names anything to share with.
    fn opened_named_var(self, kb: &KnowledgeBase, v: &Value) -> Option<Value> {
        let SlotPosition::CallResult { opened, .. } = self else {
            return None;
        };
        opened.get(&value_flex_var_id(kb, v)?.raw()).cloned()
    }
}

/// WI-1061 — WHERE in a signature an unwritten slot sits, which is the whole of what decides
/// how it is FILLED. One enum rather than a `bool`, because the two arms are not more/less of
/// one thing: one names the slot, the other cannot.
#[derive(Clone, Copy)]
pub(super) enum UnwrittenFill<'a> {
    /// The TOP LEVEL of the type of a value a PATH names, carrying the path. The slot takes
    /// the projection off the value that carries it — `s: Stream[T = Int64]` is checked as
    /// `s: Stream[T = Int64, E = s.E]`. A parameter or a binder is a path of one segment; a
    /// field read off one is a longer path (`h.s` is a `Stream[T = Int64, E = h.s.E]`,
    /// WI-20261003-P1PVT, [`open_existentials`]).
    ///
    /// THE PROJECTION, NOT A FRESH VAR, and this is the WI-1059 design. A fresh rigid per
    /// slot is sound but ANONYMOUS: nothing else can name it. The stdlib names these
    /// parameters constantly — `operation collect(s: Stream) -> List[T = s.T]` — and `s.T`
    /// is already a RIGID neutral (WI-400 ζ: "its own rigid type, equal only to an identical
    /// neutral, never to a concrete type"). Minting a fresh var instead desynchronizes the
    /// two: the body's `s` would carry `T = ?T₁` while the declared return still said `s.T`,
    /// and the pair no longer matches. MEASURED — the fresh-var cut cost 27 stdlib load
    /// errors, almost all of the shape `expected List[T = s.T], got List[T = ?T]`, and not
    /// one of them was a wrong program.
    Projection(ValuePath<'a>),
    /// A slot NESTED inside a written binding. A fresh anonymous `Var::Rigid`, one per slot.
    ///
    /// NOT A CHOICE — nothing can name a nested slot. `l: List[T = Stream]` writes `List`'s
    /// `T` and leaves `Stream`'s own parameters open, and the language does not spell the
    /// inner row: there is no `l.T.E`. So [`Projection`](Self::Projection) is simply
    /// unavailable, and the anonymity that made it the wrong filler at top level is not a
    /// cost that can be avoided here.
    ///
    /// THE DESYNC IT WAS FEARED TO CAUSE CANNOT ARISE, which is what makes this arm safe
    /// where the same anonymity was wrong at top level. At top level the anonymity broke a
    /// signature that had ALREADY NAMED the slot (`-> List[T = s.T]` reading the parameter's
    /// own `T`), so two spellings of one thing stopped matching. A nested slot is named by
    /// nothing anywhere in the signature — there is no second reading to desynchronize FROM —
    /// and a SELF reference, the one nested thing that IS named elsewhere, never reaches this
    /// arm.
    ///
    /// THE COST MEASUREMENT WI-1061 WAS OPENED FOR, and it has two halves that must be read
    /// together. Over stdlib, host bindings (`anthill-stl`), `rustland/anthill-todo/anthill`,
    /// `rustland/anthill-cpp-gen/anthill`, `examples/`, `anthill-todo/` and
    /// `anthill-testcases/`, this arm costs ZERO — every tier loads with the same error count
    /// and the same fact/rule totals as before the change, and the whole workspace suite is
    /// green. But it is also reached ZERO times: counted at the mint, the corpus's only
    /// nested unwritten slot is `MappedStream.splitFirst`'s, a SELF reference that takes the
    /// sort's own rigid instead. So "the corpus loads clean" is evidence that this arm breaks
    /// nothing, and NOT evidence that its filler is cheap — the corpus does not contain the
    /// shape. What drives it is `wi1061_unwritten_slot_positions_test`; that file is the only
    /// coverage this arm has.
    ///
    /// The enum keeps two arms although one call site supplies each, because the RETURN
    /// position (WI-1063) is a third caller of this same walk under this same arm, and it was
    /// built and measured before being held back — see the caller's block comment.
    Anonymous,
}

impl UnwrittenFill<'_> {
    /// Mint this position's filler for one unwritten parameter `param`.
    fn mint(self, kb: &mut KnowledgeBase, param: Symbol, span: crate::span::SourceSpan) -> Value {
        // Both arms name the result after the parameter's SHORT name (`E`, not
        // `Stream.E`) — the projection because that is the member spelling a hand-written
        // `s.E` produces, the rigid because a skolem's identity is its fresh `VarId` and the
        // name is only what the diagnostic prints (`?E` beats `?_`).
        let short = short_name_of(kb.local_name_of(param)).to_owned();
        let member = kb.intern(&short);
        match self {
            // Built byte-identically to the loader's `s.E` — `make_expr_carried(Ref(recv),
            // intern(short))`, and for a longer path its `h.s.E` — so it is the same neutral
            // a hand-written projection produces and compares to one by path identity.
            //
            // BARE, INCLUDING FOR AN EFFECT-ROW PARAMETER — the single-label row `{s.E}` an
            // effect slot ultimately wants is wrapped where the receiver is CONSUMED
            // ([`bare_spec_arg_self_projection`]), not here. Wrapping it at the fill was
            // tried and reverted: the row makes the slot's value strictly LARGER than the
            // projection it contains, so the author-projection fixpoint in
            // `check_operation_bodies` re-wraps every round (`{s.E}`, `{{s.E}}`, …) and
            // never converges — measured as a stack overflow on a program as small as
            // `operation ok(s: Stream[T = Int64]) -> Int64 = 1`. Keeping the fill bare is
            // also what lets [`is_self_projection_of`] recognize a materialized receiver by
            // shape; a wrapped fill would silently stop matching there and disable the
            // WI-594 effect threading.
            UnwrittenFill::Projection(path) => build_projection_off(kb, path, member, span),
            // The same mint as [`rigidify_op_type_params`], which is the point: a slot the
            // author left unwritten and a slot they declared as the op's own `[E]` are the
            // same universally-quantified variable, so the body must see the same KIND of
            // skolem for both. `wi1059_unwritten_param_rigid_test` pins that agreement from
            // the other side (its `feed[E]` row and its `Stream[T = Int64]` row refuse
            // alike, differing only in what the message prints).
            UnwrittenFill::Anonymous => {
                let fresh = kb.fresh_var(member);
                Value::term(kb.alloc(Term::Var(Var::Rigid(fresh))))
            }
        }
    }
}

/// Is this type value a still-FLEX logical variable — the carrier an explicit `?` in a type
/// binding takes? A `Var::Rigid` answers `false`: it is a skolem the op's own `[E]` or its
/// enclosing sort's parameter already pinned, and re-spelling it as a projection would
/// rename a variable the rest of the signature refers to.
fn value_is_flex_var(kb: &KnowledgeBase, v: &Value) -> bool {
    value_flex_var_id(kb, v).is_some()
}

/// The same question as [`value_is_flex_var`] with the variable's IDENTITY kept, which is what
/// WI-1078 keys its per-call opening on. A name would not do: two distinct `?A`s in two
/// declarations share a name and nothing else, and a rigid's own doc says its identity is its
/// fresh `VarId`.
///
/// Deliberately NOT reading a `TypeExtractor::TypeVar` carrier, which
/// [`value_is_anonymous_wildcard`] does read: that spelling carries a NAME AND NOTHING ELSE,
/// so there is no `VarId` to answer with. A reflect-minted type var therefore keeps WI-1063's
/// behaviour — the anonymous test still sees it, and a named one is left alone.
///
/// ASKED THROUGH [`extract_type`], NOT BY MATCHING CARRIERS (WI-1079). The first cut wrote the
/// two carriers out by hand — `Value::Term{Term::Var(Global)}` and `Value::Var(Global)` — as
/// the sibling [`value_contains_rigid`] used to for the rigid half, and for the same reason:
/// the boundary could not answer. It can now, and the hand-rolled version was not merely a
/// duplicate but NARROWER — it had no `Value::Node` arm, while an occurrence carrying
/// `Expr::Var(Global)` heads as `ViewHead::Var` and so IS a flexible variable. That gap was
/// one-directional and silent: a slot on the Node carrier answered "not a variable", so
/// [`value_is_anonymous_wildcard`] declined it and the WI-1063/WI-1078 opening did not fire
/// for that spelling.
fn value_flex_var_id(kb: &KnowledgeBase, v: &Value) -> Option<VarId> {
    match extract_type(kb, v) {
        TypeExtractor::FlexVar { name, id } => Some(VarId::new(id, name)),
        _ => None,
    }
}

/// WI-1063 — is `v` spelled with the ANONYMOUS variable name (`Stream[T = ?]`), the written
/// slot that pins nothing? The narrow half of [`value_is_flex_var`]: a NAMED variable
/// (`Pair[A = ?t, B = ?t]`, `LogicalStream[?A]`) is excluded, because a name can TIE two slots
/// and replacing it would lose a relation the author wrote.
///
/// TWO CARRIERS SPELL THE SAME `?` AND BOTH ARE READ HERE, which is the whole reason this is
/// a named predicate rather than an inline match. The PARSER mints one as a fresh
/// `Var::Global` whose name symbol is `_` (`convert_variable_node`'s bare-`?` branch); the
/// REFLECT/`type_var` carrier spells it as a [`TypeExtractor::TypeVar`] named `?` or `?_`. A
/// check that read one and not the other would close a hole in one spelling of one type and
/// leave it open in the other, silently — the failure mode WI-1016 names.
///
/// WHAT IT TESTS IS THE NAME, NOT PROVABLE ANONYMITY, and the difference is real enough to
/// write down (WI-1063 owns it; there is no corpus population to measure it against — the
/// seven tiers contain ZERO anonymous wildcard type bindings). The symbol `_` has three
/// producers, and the parser gives two of them the SAME symbol, so no test on this value can
/// separate them:
///
/// * bare `?` — fresh per occurrence, ties nothing. The case this predicate is for.
/// * `?_` — `convert_variable_node` takes its NAMED branch (`text.len() > 1`) and interns the
///   text after the `?`, which is `_`: a scope-SHARED var, so `Pair[A = ?_, B = ?_]` is a tie
///   and opening it would break exactly what the paragraph above says must not break. It is
///   indistinguishable here, and it was already read as anonymous by the annotation-merge
///   site below before this ticket.
/// * `fresh_anon_type_var`, which interns `_` for the DEFINITION of `sort T = ?`. That
///   definition reaches a type slot as the sort's canonical `SortAlias` target, not as this
///   carrier — a written sort parameter arrives resolved, and its tie survives.
pub(crate) fn value_is_anonymous_wildcard(kb: &KnowledgeBase, v: &Value) -> bool {
    // BOTH SPELLINGS THROUGH ONE BOUNDARY (WI-1079). The `_` arm used to write the parser's
    // two carriers out by hand and so missed the third — a `Value::Node` occurrence carrying
    // `Expr::Var(Global)`, which heads as `ViewHead::Var` and is a flexible variable like any
    // other. `extract_type` reads all three, which is the point of it.
    let name = match extract_type(kb, v) {
        TypeExtractor::TypeVar(n) => n,
        TypeExtractor::FlexVar { name, .. } => name,
        _ => return false,
    };
    anonymous_var_name(kb, name)
}

/// WI-20261001-80ZV8 — does this slot's value leave the slot OPEN: said by nothing, so that
/// what the value meets says it — a branch join's other arm ([`open_slots_said_by`]), the
/// name it is bound to ([`closed_where_named`])?
///
/// An anonymous `?` ([`value_is_anonymous_wildcard`]), and the inert WILDCARD an empty
/// literal carries for its element ([`is_empty_literal_element`] — WI-20260904-50B2K left
/// it a reflect `type_var` on purpose, as the closest thing to a ∀ the typer has). That
/// wildcard is admitted at every instance, and read as a said slot it laundered exactly as
/// an open one did: `takes_strings(if c then [] else [1])` loaded where the other order was
/// refused, and `let xs = []` stayed a list of anything while `let xs = nil` was closed
/// (MEASURED).
///
/// NOT a flexible variable with a name: that can be an un-annotated lambda binder's, which
/// the whole body shares, and saying it here would claim what nothing bound. NOR any other
/// named wildcard (`?pat`, `?result`, `?logical_var`): each is left as it was.
pub(super) fn slot_is_open(kb: &KnowledgeBase, v: &Value) -> bool {
    value_is_anonymous_wildcard(kb, v) || is_empty_literal_element(kb, v)
}

/// Is this the wildcard an empty literal carries for its element
/// ([`EMPTY_LITERAL_ELEMENT`])?
fn is_empty_literal_element(kb: &KnowledgeBase, v: &Value) -> bool {
    matches!(
        extract_type(kb, v),
        TypeExtractor::TypeVar(name) if kb.local_name_of(name) == EMPTY_LITERAL_ELEMENT
    )
}

/// Is `sort`'s parameter `param` declared `Covariant` (a bivariant one conforms either way)?
fn param_is_covariant(kb: &KnowledgeBase, sort: Symbol, param: Symbol) -> bool {
    matches!(
        declared_variance(kb, sort, param),
        Variance::Covariant | Variance::Bivariant
    )
}

/// The NAME half of [`value_is_anonymous_wildcard`], for the one reader that already holds a
/// variable rather than a carrier ([`unbound_return_var_openings`]).
///
/// ONE PREDICATE BECAUSE A DIVERGENCE HERE IS SILENT AND ONE-DIRECTIONAL. WI-1078 keys a
/// per-VARIABLE opening on this test and the slot walk keys a per-SLOT one on the function
/// above; a spelling added to only one of them would give a variable BOTH answers, and the
/// per-variable entry wins ([`SlotPosition::opened_named_var`] is consulted before
/// [`UnwrittenFill::mint`]). Two independent `?`s in one return would then share one ρ — the
/// exact tie the map's own doc says must never be invented.
pub(super) fn anonymous_var_name(kb: &KnowledgeBase, name: Symbol) -> bool {
    crate::kb::term::is_anonymous_var_spelling(kb.local_name_of(name))
}

/// WI-1FKR2 — the canonical type-param vars of EVERY sort lexically enclosing `op_sym`, not
/// only its immediate parent. Feeds [`alias_opened_type_params`]' exclusion set, which
/// must never mistake an OUTER instance's parameter for one of this operation's own: the two
/// halves of [`TypingEnv::param_rigids`] mean different things, and an outer parameter placed
/// in the op half would drop out of [`TypingEnv::enclosing_instance_param_rigids`].
///
/// NOT DRIVEN, and the honest reason: the shape needs an outer sort's canonical var to reach
/// a nested member's signature as a `Var::Global`, and nothing produces one. A human writes
/// such a parameter as a `Ref` to its symbol ([`signature_bound_vars`]' own header states
/// this), and nothing fills a slot a declaration leaves out — `grab(o: Outer)` inside `sort
/// Outer.Inner` arrives variable-free (as it did when this was measured: WI-1082's
/// elaboration, deleted at proposal 070's stage (e), filled only a SELF slot).
/// MEASURED by instrumenting the caller: over that fixture the only variable
/// reaching it is the author's own `?` in `grab2(o: Outer[A = ?])`, which the anonymous filter
/// removes for its own reason.
///
/// It is here because the alternative was relying on that: `/code-review` observed that an
/// outer param would ALSO be filtered as anonymous — `sort A = ?` aliases to a `?`-named var —
/// which is a coincidence of an unrelated mint's naming, not a rule. This makes the exclusion
/// structural. The walk is the qualified-name prefix chain, the same decomposition
/// [`impl_parent_of_op`] does one step of.
fn enclosing_sort_param_vars(kb: &KnowledgeBase, op_sym: Symbol) -> Vec<u32> {
    let qn = kb.qualified_name_of(op_sym).to_owned();
    let mut out = Vec::new();
    let mut scope = qn.as_str();
    while let Some((parent, _)) = scope.rsplit_once('.') {
        scope = parent;
        let Some(sym) = kb.try_resolve_symbol(parent) else {
            continue;
        };
        if !kb.has_kind(sym, crate::intern::SymbolKind::Sort) {
            continue;
        }
        for (_, t) in sort_type_params_as_pairs(kb, sym).iter() {
            if let Term::Var(Var::Global(vid)) = kb.get_term(*t) {
                out.push(vid.raw());
            }
        }
    }
    out
}

/// WI-1FKR2 — the named variables an operation body is checked under that its record does
/// not list: a slot an ALIAS's definition leaves open (`sort LT = List[T = ?a]`), which
/// reaches a parameter type without being written in the declaration and is opened anew at
/// each use. §5.4 quantifies it as it does the record's own type parameters — "an operation
/// that writes no brackets at all still generalizes", and [`signature_bound_vars`] is that
/// set — and the record lists every variable the declaration writes (`load`'s
/// `mint_inline_type_params`, WI-20260911-VNQTR), so this is the part left over, in the
/// `(name, var)` shape [`rigidify_op_type_params`] takes.
///
/// WITHOUT IT AN ALIAS'S TIE WOULD BE LOST in the body. Left a FLEXIBLE `Var::Global`, the
/// variable made [`SlotPosition::written_slot_is_unwritten`]'s body answer —
/// [`value_is_flex_var`], whose whole justification is that by then "nothing else is left
/// flexible" — read it as an UNWRITTEN slot and fill each occurrence with a projection of
/// its own, so two places the alias ties stopped naming one variable.
///
/// ANONYMOUS VARIABLES ARE EXCLUDED, and that is the same call [`unbound_return_vars`] makes
/// for the same reason: `?` names nothing and ties nothing, so it IS the unwritten slot
/// kernel-language §"Expansion during unification" describes, and it must keep taking the
/// projection fill. Only a NAME can be the tie this function exists to preserve.
///
/// THE `requires` SOURCE IS DELIBERATELY NOT READ, and that is the one place this question
/// and [`signature_bound_vars`]' differ — passed as an EMPTY slice rather than forked into a
/// second walk, so the three sources they DO share cannot drift. §5.4 states why the source
/// is not one thing: an operation's `requires` list holds **two kinds of item**, a TYPE
/// precondition (`requires Ord[T]`, whose variable is a type parameter) and a VALUE
/// precondition (`requires p(x, ?v)`, whose variable is a precondition existential and names
/// no type at all), and `OpInfoRecord::requires` carries both — mixed within one clause, since
/// §5.4's split is per CONJUNCT. Reading the field whole would mint a KB-lifetime `Var::Rigid`
/// for a value-precondition variable and push it into [`TypingEnv::param_rigids`], which
/// [`constrained_param_receiver_type`] reads as its PRECISION gate ("the rigid list holds
/// exactly the parameters in scope") — a wrong answer to a third reader's question, bought for
/// nothing. Found by `/code-review`, which built the case: `f(x: Int64) -> Int64 requires
/// p(x, ?v) = x`.
///
/// A RETURN-ONLY variable is not here either — [`signature_bound_vars`] never walks the
/// return — which is the WI-1063 polarity split kept intact: that one is the existential
/// [`open_existential_return`] opens per call, and skolemizing it in the body is the wrong
/// quantifier the note on `OpInfo.return_type` records as measured and rejected.
pub(super) fn alias_opened_type_params(
    kb: &KnowledgeBase,
    op_sym: Symbol,
    params: &[(Symbol, Value)],
    type_params: &[(Symbol, Var)],
    parent_sort_params: &[(Symbol, TermId)],
) -> Vec<(Symbol, Var)> {
    let mut already: Vec<u32> = type_params
        .iter()
        .filter_map(|(_, v)| match v {
            Var::Global(vid) => Some(vid.raw()),
            _ => None,
        })
        .chain(
            parent_sort_params
                .iter()
                .filter_map(|(_, t)| match kb.get_term(*t) {
                    Term::Var(Var::Global(vid)) => Some(vid.raw()),
                    _ => None,
                }),
        )
        .collect();
    already.extend(enclosing_sort_param_vars(kb, op_sym));
    // `&[]` for `requires` — see the header. Not an oversight and not a fork: the shared
    // walk still answers for the parameters, the `[A]` binders and the enclosing sort.
    signature_bound_vars(kb, op_sym, params, &[], type_params)
        .into_iter()
        .filter(|vid| !already.contains(&vid.raw()))
        .filter(|vid| !anonymous_var_name(kb, vid.name()))
        // The rigid is named after the variable itself (`?t`), which is the only name it has —
        // `rigidify_op_type_params` reads `local_name_of` off this symbol purely to render.
        .map(|vid| (vid.name(), Var::Global(vid)))
        .collect()
}

/// WI-20260911-VNQTR — the path a variable an alias opens is read by in the body: the
/// projection off the first parameter at the top of whose type it stands (`y.T` for `y: LT`
/// over `sort LT = List[T = ?a]`), built as [`UnwrittenFill::Projection`] builds a slot the
/// signature leaves out. `None` where it stands only inside an argument, which no path names.
pub(super) fn top_level_slot_path(
    kb: &mut KnowledgeBase,
    params: &[(Symbol, Value)],
    var: VarId,
    span: crate::span::SourceSpan,
) -> Option<Value> {
    params.iter().find_map(|(param, ty)| {
        let TypeExtractor::Parameterized { bindings, .. } = extract_type(kb, ty) else {
            return None;
        };
        let (slot, _) = bindings
            .iter()
            .find(|(_, v)| resolved_var(kb, v) == Some(var))?;
        let short = short_name_of(kb.local_name_of(*slot)).to_owned();
        let member = kb.intern(&short);
        Some(build_projection_off(kb, ValuePath::var(*param), member, span))
    })
}

pub(super) fn rigidify_op_type_params(
    kb: &mut KnowledgeBase,
    type_params: &[(Symbol, Var)],
) -> Substitution {
    let mut rigidify = Substitution::new();
    for (param_sym, var) in type_params {
        if let Var::Global(vid) = var {
            let vid = *vid;
            let rigid_term = fresh_rigid_named(kb, *param_sym);
            // Proposal 074 stage 8: a higher-kinded parameter's skolem is read back as that
            // parameter wherever a constructor is asked of it ([`constructor_of`]).
            if let (Some(param), Term::Var(Var::Rigid(rv))) =
                (kb.type_param_of_canonical_var(vid), kb.get_term(rigid_term).clone())
            {
                if is_higher_kinded_param(kb, param) {
                    kb.record_rigid_carrier(rv, param);
                }
            }
            rigidify.bind_term(kb, vid, rigid_term);
        }
    }
    rigidify
}

/// A fresh rigid named after `param`'s SHORT name, not the alias var's name. `sort A = ?`
/// aliases to an ANONYMOUS `?` var, so inheriting `vid.name()` renders every skolemized
/// param as `?_` — a clash then reads the unhelpful `expected F[T = ?_], got F[T = ?_]`
/// (both rigids print identically). The short name makes it `?A` vs `?B`. Purely cosmetic:
/// a rigid's identity is its fresh `VarId`, never its name (unification compares VarIds;
/// `SubjectKey` keys on `v.raw()`), so the rename cannot affect any judgement.
///
/// WI-20261006-XQGEW — A MINTED NAME IS KEPT AS IT IS, not re-interned by its text: it is a
/// symbol of its own that says what the parameter is ([`KnowledgeBase::minted_param`]), and
/// its rigid is that parameter in the body. The rigid is what a body's diagnostics show:
/// under the interned `E` a member's was `?E` — `effects {Tagger.E}` reported as `[?E]` —
/// and a variable the signature writes inline (WI-20260911-VNQTR) was a bracket's `t`, so a
/// clause printed from it named nothing.
pub(super) fn fresh_rigid_named(kb: &mut KnowledgeBase, param: Symbol) -> TermId {
    let name_sym = if kb.minted_param(param).is_some() {
        param
    } else {
        let name = short_name_of(kb.local_name_of(param)).to_owned();
        kb.intern(&name)
    };
    let fresh = kb.fresh_var(name_sym);
    kb.alloc(Term::Var(Var::Rigid(fresh)))
}

/// The `(canonical var, rigid)` bridge ([`SigmaCtx::param_rigids`]) for `params`, read
/// back from the `rigidify` substitution [`rigidify_op_type_params`] minted for them.
/// Reading back from the list the rigidifier was actually handed is what keeps the two
/// from coming apart (WI-942: a param once had no Global→Rigid entry at all). ONE entry
/// per param, because a param has ONE canonical var.
///
/// Shared by an operation body's bridge (`op_bodies`) and a provision check's
/// (WI-20260925-P5G39, `coherence`), so "this scope's params, skolemized" has one
/// spelling.
pub(super) fn rigid_bridge(
    rigidify: &Substitution,
    params: &[(Symbol, Var)],
) -> Vec<(VarId, TermId)> {
    params
        .iter()
        .filter_map(|(_, var)| {
            let Var::Global(vid) = var else { return None };
            // `rigidify` binds each param to its fresh `Rigid` term — always a
            // `Value::Term`; a non-`Term` binding would not be a rigid.
            match rigidify.resolve_as_value(*vid) {
                Some(Value::Term { id: rigid, .. }) => Some((*vid, *rigid)),
                _ => None,
            }
        })
        .collect()
}

/// WI-461: a bare self-receiver IDENTITY body — `operation iterator(l: List) -> … = l` —
/// infers the BARE carrier sort `List` as its body type, leaving the carrier's type params
/// unbound. But the returned VALUE is the receiver `l`, whose members ARE its projections
/// (`l.T`, the WI-374 member tie). Refine the bare body type to `List[T = l.T, …]` — pin
/// each of the carrier's type params to its projection off the receiver — so a declared
/// PROVIDED return that threads the projection (`Stream[T = l.T, E = {}]`) conforms via the
/// `parameterized` cross-sort-provider path (the same machinery the explicit
/// `iterator[Elem](l: List[Elem]) -> Stream[Elem, {}]` form already rides), while a
/// DIFFERENT receiver's projection (`Stream[T = xs.T]`) still fails (`l.T` ≠ `xs.T`, two
/// distinct neutrals) — sound. The caller applies this ONLY as a fallback after the
/// unrefined check fails, so it can never reject a body that conforms today.
///
/// `None` (no refinement) unless ALL hold: the body is a stable single-segment value
/// reference (`l` — not a call/literal/constructor/field path); its inferred type is a BARE
/// `sort_ref` (no bindings); the carrier declares ≥1 type param; and each param resolves to
/// a `<carrier>.<P>` symbol. The projection value is built byte-identical to the loader's
/// `l.T` (`make_expr_carried(Ref(recv), intern(short))`, the SHORT member name), and the
/// binding KEY is the carrier's own `<carrier>.<P>` param symbol so the cross-sort-provider
/// instantiation resolves its canonical var.
pub(super) fn refine_self_receiver_body_type(
    kb: &mut KnowledgeBase,
    body: &Rc<NodeOccurrence>,
    body_ty: &Value,
) -> Option<Value> {
    let segs = stable_receiver_path(kb, body)?;
    let [recv] = segs.as_slice() else { return None };
    let recv = *recv;
    let TypeExtractor::SortRef(carrier) = extract_type(kb, body_ty) else {
        return None;
    };
    let param_names = kb.type_params_of_sort(carrier);
    if param_names.is_empty() {
        return None;
    }
    let carrier_qn = kb.qualified_name_of(carrier).to_owned();
    let recv_term = kb.alloc(Term::Ref(recv));
    let mut bindings: Vec<(Symbol, TermId)> = Vec::with_capacity(param_names.len());
    for short in &param_names {
        let param_sym = kb.try_resolve_symbol(&format!("{carrier_qn}.{short}"))?;
        let member_sym = kb.intern(short);
        let proj = kb.make_expr_carried(recv_term, member_sym);
        bindings.push((param_sym, proj));
    }
    let base = kb.make_sort_ref(carrier);
    Some(Value::term(kb.make_parameterized_type(base, &bindings)))
}

/// WI-20260828-N2FHM — the BACKSTOP on the typer's own output: the first
/// `Expr::DotApply` still standing anywhere in a typed operation body, with the dot's
/// member and span.
///
/// A `DotApply` is a PRE-DISPATCH form. Every one of them is supposed to leave the
/// `TypeBuildFrame::DotApply` arm rewritten — to a method `Apply`, a `field_access`, a
/// relation projection, or a `@[simp]` dot-rule RHS — and that arm ends in
/// `DotDispatchNoMatch` when none of those apply, so one surviving in a STORED body
/// means its refusal was produced and then lost somewhere between the dot and the top.
/// Eval has no arm for it: it raises `Internal("unhandled Expr variant in eval")`, which
/// is not a `Raised` payload, so no handler sees it and the caller cannot catch it. That
/// is a silent load and an un-repairable run-time death for a program the typer had
/// already decided was wrong.
///
/// A BACKSTOP AND NOT THE REPAIR, deliberately — and the repair has since landed. The
/// known producer was `MatchAfterScrutinee`, which dropped the scrutinee's `Err` and put
/// the un-rewritten node back (measured: `match find(rs, lambda r -> r.nosuchfield) …`
/// loaded clean and died at eval). WI-20260829-1SSXM propagates that error, which cost
/// 13 corpus programs their clean load across three unrelated root causes — two genuine
/// under-specifications, repaired, and one untypable fixture body whose signature was the
/// thing under test.
///
/// SO THIS NOW FIRES ON NOTHING, and it stays for exactly that reason. Measured on this
/// tree: with the error push below neutralized, `wi_tests` is 3773/3773 — no program in
/// the corpus reaches it any more, because the frame that produced the refusal now
/// reports it. It is the BOUNDARY and not the repair ("an unresolved dot must not reach
/// the evaluator, by whichever route says so"), it is the only thing standing between a
/// producer we have not found yet and an `Internal` eval death no handler can catch, and
/// a backstop that never fires is what an invariant looks like once it holds. Anything
/// that makes it fire again is a NEW swallow, not a regression of this one.
///
/// ITS COVERAGE IS A UNIT TEST, in `typing/tests.rs`, for exactly that reason: no PROGRAM reaches
/// this any more, so `wi_1ssxm_surviving_dot_backstop_tests` drives the walk over
/// synthetic occurrences instead — the depth find, the receiver it hands back, the
/// SOURCE-ORDER guarantee below, and the dot-free control. Without it this whole
/// function would be live, load-bearing and unexercised (found by /code-review).
///
/// Returns the dot's RECEIVER too, so the refusal can name the sort the member was looked
/// for on. Without it the error carries `receiver_sort: None`, which renders as "the
/// receiver's type is unresolved" — and in this ticket's own witness that is FALSE: the
/// receiver types as `Row`, and what is wrong is that `Row` has no such field. Pointing
/// the author of `find(rs, lambda r -> r.typo)` at an inference problem they do not have,
/// instead of at their typo, is not the loud error the repo asks for (found by
/// /code-review). The receiver's type is on the occurrence because the `DotApply` frame
/// stamped it there (WI-732) before any of this went wrong.
///
/// SOURCE ORDER, so the FIRST unresolved dot is the one reported: children are pushed in
/// reverse and popped, which is pre-order DFS left to right. Pushing them forward reports
/// the LAST one — `and(r.typo1, r.typo2)` would name `typo2`, and the author would fix it,
/// reload, and only then be told about `typo1`.
///
/// An EXPLICIT STACK, not host recursion, for the reason the typer's own tree walk is a
/// worklist: a body's nesting depth is the author's, not this pass's, and a deep one must
/// not decide whether the loader stands up. `as_expr()` is `None` for a Pattern-kind
/// occurrence, which ends that branch — correctly, since a `DotApply` in a pattern slot is
/// not something eval reduces.
pub(super) fn surviving_dot_apply(
    occ: &Rc<NodeOccurrence>,
) -> Option<(Symbol, Option<Span>, Rc<NodeOccurrence>)> {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        if let Expr::DotApply { name, receiver, .. } = expr {
            return Some((*name, Some(node.span.span), Rc::clone(receiver)));
        }
        // Proposal 074 §2 — a `Dictionary.instance[…]()` call is its dictionary where it runs;
        // its bracket (`x.T` in `[Additive[T = x.T]]`) is types, and nothing runs them.
        if node.built_dictionary().is_some() {
            continue;
        }
        let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
        crate::kb::node_occurrence::for_each_child(expr, |child| children.push(Rc::clone(child)));
        stack.extend(children.into_iter().rev());
    }
    None
}

/// The operations [`simp_calls_left`] asks of a call left in what eval runs, by canonical
/// symbol. Empty for almost every load, and the walk is then not taken.
pub(super) struct CallWatch {
    /// Those whose `@[simp]` equations alone define them
    /// ([`crate::kb::load::OperationRoute::SimpEquations`], the declaration check's legs):
    /// a call none of them rewrote has no body to run.
    without_body: HashSet<Symbol>,
}

impl CallWatch {
    pub(super) fn of(kb: &mut KnowledgeBase) -> Self {
        let without_body = crate::kb::simp_rewrite::simp_equation_subjects(kb)
            .into_iter()
            .filter(|&op| {
                crate::kb::op_info::with_op_signature(kb, op, |_| ()).is_some()
                    && crate::kb::load::operation_route(kb, op, || {
                        crate::kb::op_info::declares_host_implemented(kb, op)
                    }) == crate::kb::load::OperationRoute::SimpEquations
            })
            .collect();
        CallWatch { without_body }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.without_body.is_empty()
    }
}

/// A CALL EVAL CANNOT RUN AS THE TYPER LEFT IT, each in source order (kernel-language
/// §5.3): one of an operation with no body that no equation rewrote
/// (`TypeError::CallOfOperationWithoutBody`). An equation rewrites a call at load, where it
/// is proved to apply, and nothing rewrites a call when it runs. An equation not proved to
/// apply to it — refuted, or not decided where the call is written (`neg(y)` under
/// `neg(?x) <=> 0 :- lt(?x, 0)`) — is not applied, and the call is held to what holds a
/// call of an operation with no body. Such a call loaded clean and died
/// `OperationBodyMissing` (MEASURED at 688b13c0d for `keep(true, false)`, `keep(x, x)` at a
/// type parameter, `double(5)` and `neg(y)`).
///
/// A chain of rewrites that does not end is refused where the typer fires
/// (`TypeError::SimpRewriteLimit`), not here.
///
/// ON THE STORED TREE, for the reason [`surviving_dot_apply`] is: it is what eval runs. What
/// eval does not run is not judged. A contract's comparisons are typed apart from the body,
/// and an in-body proof's `conclude` is a proposition, skipped here. A parameter's default
/// is judged where a call takes it, spliced ([`is_spliced_default`]): `f(-1)` rewrites
/// `neg(-1)` where the declaration's `y: Int64 = neg(x)` rewrites nothing. A rule body is a
/// goal, which the resolver rewrites, and is not walked. Asked while each call was typed
/// instead, the contract's and the declaration's calls were refused (MEASURED:
/// `ensures eq(sign(result), -1)`, `requires eq(sign(x), -1)`, `y: Int64 = neg(x)` with
/// `f(-1)` running 0).
///
/// What runs a call is the operation's question, not its spelling's, so a call is asked of
/// its functor's canonical symbol, and the refusal names that operation. Every call is
/// reported, not the first: two calls are two repairs. An EXPLICIT STACK, children pushed
/// in reverse, as the dot walk's.
pub(super) fn simp_calls_left(
    kb: &mut KnowledgeBase,
    body: &Rc<NodeOccurrence>,
    watch: &CallWatch,
) -> Vec<TypeError> {
    let mut refusals = Vec::new();
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(body)];
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        // A built dictionary's bracket is types (proposal 074 §2), as for the dot walk.
        if node.built_dictionary().is_some() {
            continue;
        }
        if let Expr::Apply { functor, .. } = expr {
            let op = kb.canonical_sym(*functor);
            // An equation whose replacement the loader refused: that refusal is the report,
            // as where the typer fires.
            if watch.without_body.contains(&op)
                && !crate::kb::simp_rewrite::replacement_refused_at(kb, &node)
            {
                refusals.push(TypeError::CallOfOperationWithoutBody {
                    span: Some(node.written_site().span),
                    op,
                    text: call_text(kb, &node),
                });
            }
        }
        let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
        match expr {
            // Eval runs the continuation alone (`Expr::Proof`'s arm in eval).
            Expr::Proof { body, .. } => children.push(Rc::clone(body)),
            _ => crate::kb::node_occurrence::for_each_child(expr, |child| {
                children.push(Rc::clone(child))
            }),
        }
        stack.extend(children.into_iter().rev());
    }
    refusals
}

/// Whose text the call `node` is ([`CallText`]). Located at the call the author wrote
/// ([`NodeOccurrence::written_site`]): a rewrite's right-hand side keeps the span it has in
/// its rule, which may be another file's, and a default spliced at a call carries the
/// call's.
fn call_text(kb: &KnowledgeBase, node: &NodeOccurrence) -> CallText {
    match node.rewritten_by() {
        Some(rule) => CallText::Rewrite(rule),
        None if is_spliced_default(kb, node) => CallText::Default,
        None => CallText::Written,
    }
}

/// The first call of a typed body read through a frame slot another parameter's slot
/// contests ([`SupplySource::FromParam`]'s `contested`), in source order: the call and the
/// slot it was read through. The user's decision of 2026-09-22 refuses two parameters of
/// one carrier; a call that needs the second parameter's own slot is refused where it is
/// typed, and this is the read that names no parameter, which the first one answered.
pub(super) fn contested_slot_read(
    occ: &Rc<NodeOccurrence>,
) -> Option<(Rc<NodeOccurrence>, RequiresEntry)> {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(node) = stack.pop() {
        let NodeKind::Expr {
            expr,
            classification,
            ..
        } = &node.kind
        else {
            continue;
        };
        if let Some(CallClass::DeferToRequirement { resolved_spec, .. }) =
            classification.borrow().as_deref()
        {
            if matches!(
                resolved_spec.supply,
                SupplySource::FromParam {
                    contested: Some(_),
                    ..
                }
            ) {
                return Some((Rc::clone(&node), resolved_spec.clone()));
            }
        }
        let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
        crate::kb::node_occurrence::for_each_child(expr, |child| children.push(Rc::clone(child)));
        stack.extend(children.into_iter().rev());
    }
    None
}

/// WI-20261020-VQPRP (kernel-language.md §4.8) — the first variable of a typed body that is
/// read as a VALUE and that nothing binds, in source order, and its span. `in_scope` is what
/// the body's frame binds — the operation's parameters, those before it for a parameter's
/// default, none for a const.
///
/// THE TYPER'S BINDERS, AND ONLY THOSE: a parameter, and a `Pattern::Var` of a `let`, a
/// `lambda` or a `match` arm ([`for_each_pattern_binder`]), over the continuation, the
/// lambda's body, the arm's guard and body — what the body's env binds, `bind_var`'s two
/// callers. A `?x` names the binder of its name ([`TypingEnv::lookup_var`], the exact
/// symbol); one that names none is typed as a fresh type variable and accepted, and the
/// evaluator read it as a call of its name — `unknown operation: _`, `unknown operation:
/// y`, on a program that loaded clean (MEASURED).
///
/// ON THE STORED TREE, after `@[simp]` rewriting and the type-value frame, so what is
/// judged is what runs: an argument a rewrite discards (`firstOf(4, ?)` over `firstOf(?a,
/// ?_) <=> ?a`) is gone, and a type value's `?` argument is an open slot the typer left out
/// of the bracket (`Boom[Reason = ?]`). WHAT THE WALK DOES NOT REACH is no value: a type
/// position — a call's or a dot's bracket, an annotation, a pattern — is not an `Expr`
/// child, an in-body proof's `conclude` is a proposition, skipped here, and an
/// `Expr::Spliced` carries a value, which is not read by a name. Nor is a default a call
/// takes judged where the call is: its text is the declaration's, judged there
/// ([`is_spliced_default`]).
///
/// A parameter the signature writes inline (`m(y: ?t)`) is read as `?t`, and that read is
/// [`rigid_value_reads`]' to judge ([`inline_param_read`]). A `Rigid` or `DeBruijn`
/// variable is no binder's — the frame opens neither — so it is unbound too.
pub(super) fn unbound_value_variable(
    kb: &KnowledgeBase,
    body: &Rc<NodeOccurrence>,
    in_scope: &[Symbol],
    param_rigids: &[(VarId, TermId)],
) -> Option<(Var, Span)> {
    type Scope = imbl::HashSet<Symbol>;
    let binding = |scope: &Scope, pattern: &Rc<NodeOccurrence>| -> Scope {
        let mut inner = scope.clone();
        for_each_pattern_binder(pattern, |name| {
            inner.insert(name);
        });
        inner
    };
    let mut stack: Vec<(Rc<NodeOccurrence>, Scope)> =
        vec![(Rc::clone(body), in_scope.iter().copied().collect())];
    while let Some((node, scope)) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        let mut children: Vec<(Rc<NodeOccurrence>, Scope)> = Vec::new();
        match expr {
            Expr::Var(var) => {
                let bound = matches!(var, Var::Global(vid) if scope.contains(&vid.name()));
                if bound
                    || inline_param_read(kb, var, param_rigids).is_some()
                    || is_spliced_default(kb, &node)
                {
                    continue;
                }
                return Some((*var, node.span.span));
            }
            Expr::Let {
                pattern,
                value,
                body,
            } => {
                children.push((Rc::clone(value), scope.clone()));
                children.push((Rc::clone(body), binding(&scope, pattern)));
            }
            Expr::Match {
                scrutinee,
                branches,
            } => {
                children.push((Rc::clone(scrutinee), scope.clone()));
                for branch in branches {
                    let arm = binding(&scope, &branch.pattern);
                    if let Some(guard) = &branch.guard {
                        children.push((Rc::clone(guard), arm.clone()));
                    }
                    children.push((Rc::clone(&branch.body), arm));
                }
            }
            Expr::Lambda { param, body } => {
                children.push((Rc::clone(body), binding(&scope, param)));
            }
            Expr::LambdaWithin {
                param,
                body,
                requirements,
            } => {
                children.push((Rc::clone(body), binding(&scope, param)));
                for r in requirements {
                    children.push((Rc::clone(r), scope.clone()));
                }
            }
            Expr::Proof { body, .. } => children.push((Rc::clone(body), scope)),
            _ => crate::kb::node_occurrence::for_each_child(expr, |child| {
                children.push((Rc::clone(child), scope.clone()))
            }),
        }
        stack.extend(children.into_iter().rev());
    }
    None
}

/// WI-20260919-N31XX (proposal 065, "The rule") — the type parameters this body is
/// ALLOWED to read as values: those `B` for which `TypeValue[T = B]` stands among the
/// requirements in scope.
///
/// THE SAME LIST THE LOWERING INDEXES, read through the same decoder
/// ([`type_value_clause_param_at`]). That is not tidiness: [`lower_rigid_read_to_slot`]
/// lowers a read it finds a slot for, and this pass refuses a read that SURVIVED
/// un-lowered — so if the two lists disagreed, a read the chain backs but this misses
/// would be refused although it is well-formed, and a read this admits but the chain
/// lacks would be neither lowered nor refused, silently falling back to the frame
/// channel with no slot behind it. One list, one decoder, no third state.
///
/// BOTH LEVELS COME FOR FREE, because [`op_dict_entries`] IS the sort half followed by
/// the op half — a clause written on the enclosing sort and one written on the operation
/// are found by one walk, at the index each will actually occupy at run time. It also
/// normalizes, which is what makes an op-level clause decodable at all (see
/// [`type_value_clause_param_at`]).
///
/// SO THIS ADMITS MORE THAN THE LOWERING TAKES, on purpose: a SORT-half clause backs a
/// read that `lower_rigid_read_to_slot` declines to lower, and that read is correct —
/// it is served by the frame type-argument channel until WI-20260919-H20YY. What must
/// never happen is the reverse.
/// WI-20260919-N31XX — `anthill.reflect.TypeValue`, or `None` in a KB loaded without
/// the reflect stdlib. One resolution point, so the rule's readers cannot disagree about
/// which sort they are talking about.
// WI-20260919-N31XX's `callee_chain_reads_type_value` STOOD HERE, and
// WI-20260921-159S9 removed it rather than leaving it unread. It gated a narrow
// widening of the chain `build_concrete_dispatch_dict` is given — the whole frame, but
// only for a callee whose chain names `TypeValue`, only out of a free operation, only
// where the sort half was empty. That widening is now unconditional at the same call
// site (a slot declared on the OPERATION is as good as one declared on its SORT), so
// the predicate selected nothing: every call it admitted, and every call it declined,
// takes the whole frame. `wi_r541x_body_read_of_type_param_test`'s five rows are its
// drivers and they pass on the general rule.

pub(crate) fn type_value_spec_sym(kb: &KnowledgeBase) -> Option<Symbol> {
    kb.try_resolve_symbol("anthill.reflect.TypeValue")
}

/// WI-20260919-N31XX (proposal 065) — the type PARAMETER a `TypeValue` requirement
/// clause names, or `None` when the entry is not a `TypeValue` clause over a parameter.
///
/// THE ONE READER for "which rigid does this clause make readable", shared by the
/// lowering (which turns it into a slot index) and by the rule (which refuses a read no
/// clause backs). Written once because the two must never disagree: see
/// [`type_value_backed_params`] for what the third state would be.
///
/// BY THE PARAMETER'S CANONICAL LOGICAL VARIABLE, not by symbol.
/// [`clause_named_type_param`] collapses the two spellings a clause can use — a `Ref` /
/// `Ident` on the op-scoped symbol, and a bare `Var::Global` — onto the one variable, and
/// [`type_param_global_var`] resolves the READ side to that same variable, so the two
/// sides agree by construction. A symbol comparison would admit the first spelling and
/// silently miss the second.
///
/// A CLAUSE OVER A CONCRETE TYPE (`requires TypeValue[T = Int64]`) answers `None`, and
/// needs to: it backs no rigid read, because a concrete sort in value position is not a
/// rigid read at all (065's "What the rule does NOT touch").
///
/// READ OFF THE NORMALIZED CHAIN. Both callers hand entries from [`op_dict_entries`],
/// which runs `normalize_op_requires_entry`, so a clause arrives in `SortView` shape with
/// its positionals already filled into named slots — the one shape
/// `unwrap_spec_view_value` decodes into bindings. A BARE application decodes as "no
/// bindings", which cost this ticket its first cut: an op-level clause was read as
/// binding nothing and `operation ty[T]() -> Type requires TypeValue[T = T]` was refused
/// with its own clause written two columns away.
///
/// `find_map` over the bindings rather than a lookup of the `T` key, because `TypeValue`
/// has exactly ONE type parameter, so there is only ever one binding to test.
/// `tv_canon` IS THE SPEC'S CANONICAL SYMBOL, PASSED IN, because both callers are LOOPS
/// over a whole `DictChain`. Resolving `anthill.reflect.TypeValue` by NAME inside would
/// be a string lookup per ENTRY per read, on a path [`lower_rigid_read_to_slot`] takes
/// for every bare type-value node in every body. Found by `/code-review`.
fn type_value_clause_param_at(
    kb: &KnowledgeBase,
    tv_canon: Symbol,
    entry: &RequiresEntry,
) -> Option<VarId> {
    if kb.canonical_sort_sym(entry.required_sort) != tv_canon {
        return None;
    }
    let (_, bindings) = unwrap_spec_view_value(kb, &entry.spec)?;
    bindings
        .iter()
        .find_map(|(_, v)| clause_named_type_param(kb, v))
}

/// WI-20260919-N31XX (proposal 065 §1) — the FRAME SLOT that backs a value read of the
/// rigid `param`, as an index into the enclosing operation's composed dictionary chain.
///
/// WHY A DIRECT CHAIN LOOKUP RATHER THAN THE DISPATCH MACHINERY. The read is the call
/// `TypeValue.type_value[T = B]()` written short, and it names its parameter, so the slot
/// is a lookup: `twoReq[P, Q] requires TypeValue[T = P], TypeValue[T = Q]` offers two
/// slots, and the read of `Q` takes the second, as the written call's bracket would.
/// Driven by `a_lowered_read_answers_through_its_slot`'s two-parameter row, which a
/// lookup that ignored the parameter would answer `Pair2(A: Int64, B: Int64)`.
///
/// THE SAME LIST THE RUNTIME READS. `start_apply_deferred` resolves a slot through
/// `op_dict_entries(kb, enclosing_op).names(kb)`, which is this chain; indexing anything
/// else would name a different dictionary at run time than the one chosen here.
fn type_value_slot(chain: &DictChain, kb: &KnowledgeBase, param: VarId) -> Option<usize> {
    let canon = kb.canonical_sort_sym(type_value_spec_sym(kb)?);
    chain
        .entries()
        .iter()
        .position(|e| type_value_clause_param_at(kb, canon, e) == Some(param))
}

/// WI-P962X: a value read of `Spec.Member` in an operation reads its
/// synthesized member parameter. The signature's requirement carries that
/// identity; the spec's declaration variable belongs to a different binder.
/// Both lowering and the surviving-read check must use the same identity.
fn value_read_param(kb: &KnowledgeBase, head: Symbol, chain: &DictChain) -> Option<VarId> {
    let original = type_param_global_var(kb, head)?;
    let qn = kb.qualified_name_of(head);
    if let Some((parent, member)) = qn.rsplit_once('.') {
        if let Some(&spec) = kb.symbols.by_qualified_name.get(parent) {
            for entry in chain.entries() {
                let Some(goal) = goal_from_requires_entry(kb, entry) else {
                    continue;
                };
                if kb.canonical_sort_sym(goal.spec_sort) != kb.canonical_sort_sym(spec) {
                    continue;
                }
                for (key, value) in &goal.bindings {
                    if kb.local_name_of(*key) != member {
                        continue;
                    }
                    // The unfixed signature instance binds only synthesized
                    // member parameters. A clause fixing another member belongs
                    // to an alias instance, even when its written head is dotted.
                    // Read identity from the clause, never from display metadata.
                    let unfixed = goal.bindings.iter().all(|(_, v)| {
                        clause_named_type_param(kb, v)
                            .is_some_and(|var| kb.member_param_head(var.name()).is_some())
                    });
                    if unfixed {
                        if let Some(var) = clause_named_type_param(kb, value) {
                            return Some(var);
                        }
                    }
                }
            }
        }
    }
    Some(original)
}

/// WI-20260919-N31XX (proposal 065 §1) — LOWER a bare value-position read of a rigid to
/// `TypeValue[T = B].type_value()`, dispatched through the frame slot that backs it.
///
/// `None` when the read cannot be lowered, and every `None` is a case the caller leaves
/// as the `Expr::TypeValue` it was: `head` is not a type parameter (a genuine nominal
/// sort — `Cell[V = Int64]` reads no rigid), there is no enclosing operation, no slot
/// backs this parameter, or the slot is in the sort half (below). A read left un-lowered
/// and unbacked is refused after typing by the surviving-read pass, so a `None` is never
/// silent.
///
/// THE ANSWER IS A DICTIONARY WALK, which is why no per-carrier member is needed.
/// `TypeValue.type_value` is body-less and backed by a BUILTIN on the spec op
/// (`BuiltinTag::TypeValueOf`, WI-20260919-HXGXF), and `Dictionary(sub… , impl: S)` names
/// the head in `impl` — so the evidence that selected the call IS the type, GHC's
/// `Typeable`. `start_apply_deferred` reads the slot, `expand_dispatching_dict` builds
/// `__req_self`, `dispatch_resolved_operation` parks it in `builtin_dispatch_dict`, and
/// `type_value_of_self` turns it into the `Type` term. Every one of those already exists;
/// this is the one missing leaf.
///
/// `enclosing_op` IS `Some`, ALWAYS, and it must be: `start_apply_deferred` picks the
/// chain to index by that field — `op_dict_entries(op)` when it is `Some`, the sort-only
/// `provider_dict_entries` otherwise — and the slot is an index into the COMPOSED chain.
///
/// SYNTHESIZED, NOT REWRITTEN IN PLACE, so the original read keeps its span: the node is
/// built `from` the read's occurrence, which puts a later diagnostic on the `B` the
/// author wrote rather than on the operation.
pub(super) fn lower_rigid_read_to_slot(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    head: Symbol,
) -> Option<Rc<NodeOccurrence>> {
    let param = value_read_param(kb, head, env.enclosing_frame_chain())?;
    lower_param_read_to_slot(kb, env, occ, param)
}

/// [`lower_rigid_read_to_slot`] for a read of the parameter whose variable is `param`: the
/// variable a written `B` resolves to, or the one a body's `?t` is, where the signature
/// writes `?t` inline (WI-20260911-VNQTR, [`inline_param_read`]).
pub(super) fn lower_param_read_to_slot(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    param: VarId,
) -> Option<Rc<NodeOccurrence>> {
    let enclosing_op = env.enclosing_op()?;
    let chain = env.enclosing_frame_chain();
    let slot = type_value_slot(chain, kb, param)?;
    // BOTH HALVES OF THE CHAIN ARE LOWERED, and what made the sort half reachable was
    // one line elsewhere rather than anything here.
    //
    // An OP-HALF slot is an INPUT the caller supplies at every call. A SORT-HALF slot
    // rides the INSTANCE, and the frame carries it only when the operation was entered
    // with its dictionary built — which, for a cross-sort call, is
    // `build_concrete_dispatch_dict`'s job. That builder was being handed the caller's
    // SORT-only chain, so a FREE operation's own `requires TypeValue[T = P]` was
    // invisible to it and the projection failed; `require_complete` then dropped the
    // whole dictionary and the callee ran with an empty frame. See the `serves` note at
    // that call site for the measurement.
    //
    // WHAT IT CLOSED: R541X's two (C) rows — a PROVIDER's and a WITNESS's own parameter
    // on a member entered through a requirement slot — now ANSWER `Box(V: Boom)` and
    // `Crate(W: Boom)` where they were a located fault. That is 065 §4 /
    // WI-20260919-891QP, which the proposal said would flip when the read became a slot
    // dispatch. A `Dictionary` still carries no type BINDINGS; what changed is that the
    // answer no longer needs one, because the evidence that selected the provision IS the
    // type.
    let resolved_spec = chain.entries()[slot].clone();
    let spec_op_sym = kb.try_resolve_symbol("anthill.reflect.TypeValue.type_value")?;
    // Derived, not re-spelled: `kb.intern(short_name_of(&op_qn))` is what every other
    // producer of this field does, and a literal would be a second place the member's
    // name is written.
    let op_qn = kb.qualified_name_of(spec_op_sym).to_owned();
    let op_short_sym = kb.intern(short_name_of(&op_qn));
    // THE CALL AN AUTHOR WRITES, bracket and all: `TypeValue.type_value[T = B]()`, its
    // bracket the binding of the clause that licenses the read. A call of `type_value`
    // names its instance in its bracket, and a body typed a second time — a later load
    // types every body when nothing is sealed, a `@[simp]` rewrite types what it rewrote —
    // types this node as written. Bracket-less, it was refused there, "names no instance"
    // (MEASURED, before 077 S3b removed it: `TypeValuePattern.admits`'s `type_admits(T, t)`,
    // typed again by an unsealed later load).
    //
    // KEYED AS A WRITTEN BRACKET IS: by the parameter's bare name, and the clause's type
    // parameters alone. The clause holds its key as its spelling left it — bare where it
    // was written `T = B`, `TypeValue.T` where it was written positionally, and beside an
    // operation's binding where the sort's chain completed it (MEASURED: either typed
    // again, "unknown type-param 'T'").
    // `type_value_slot` found this entry by decoding its spec, so the decode answers.
    let goal = goal_from_requires_entry(kb, &resolved_spec)?;
    let type_args: Vec<(Option<Symbol>, Value)> = goal
        .bindings
        .into_iter()
        .map(|(key, value)| {
            let name = kb.local_name_of(key).to_owned();
            (Some(kb.intern(&name)), value)
        })
        .collect();
    // A PASS OF ITS OWN, so the node says what it stands for: a read that a rewrite then moves
    // into a type position denotes the parameter it reads there
    // ([`crate::kb::node_occurrence::TYPE_VALUE_READ_PASS`]).
    let pass = kb.register_pass(crate::kb::node_occurrence::TYPE_VALUE_READ_PASS);
    let node = NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: None,
            functor: spec_op_sym,
            pos_args: Vec::new(),
            named_args: Vec::new(),
            type_args,
        },
        Rc::clone(occ),
        pass,
        occ.owner,
    );
    let type_ty = kb.make_sort_ref_by_name("anthill.prelude.Type");
    node.set_inferred_type(Value::term(type_ty));
    classify(
        kb,
        &node,
        CallClass::DeferToRequirement {
            spec_op_sym,
            op_short_sym,
            resolved_spec,
            slot,
            // NO PROJECTION. `proj_path` descends INTO a slot's requirement tree for a
            // requirement reached through another; the slot found here IS the
            // `TypeValue` clause, at the top of its own entry.
            proj_path: SmallVec::new(),
            enclosing_sort: env.enclosing_sort(),
            enclosing_op: Some(enclosing_op),
        },
    );
    Some(node)
}

/// WI-20260911-VNQTR — is the body variable `var` a VALUE read of a parameter the enclosing
/// operation's signature writes inline: `?t` in `m(y: ?t) -> Type = Cell[V = ?t]`? §5.4
/// makes `?t` a type parameter of `m` as `[U]` would be, so its read is `U`'s — a dispatch
/// through the `requires TypeValue[T = ?t]` slot, and refused where none backs it. Its
/// variable is the one the signature's is, and the body's rigid bridge holds it.
pub(super) fn inline_param_read(kb: &KnowledgeBase, var: &Var, param_rigids: &[(VarId, TermId)]) -> Option<VarId> {
    let Var::Global(vid) = var else { return None };
    (kb.minted_param(vid.name()) == Some(MintedParam::Inline)
        && param_rigids.iter().any(|(g, _)| g == vid))
    .then_some(*vid)
}

/// The type parameter a value read denotes: `B` as written, or the slot dispatch
/// [`lower_rigid_read_to_slot`] replaced it with. `None` for every other expression.
///
/// A reader that wants the TYPE a written type expression stands for meets its type
/// parameters in both forms — typing lowers the reads a `requires TypeValue[…]` clause
/// backs and leaves the others — and the lowered call names the clause's binding in its
/// bracket, not the parameter the author wrote. The node it was built from is the read
/// the author wrote, so that is what is asked.
pub(super) fn value_read_type_param(
    kb: &KnowledgeBase,
    chain: &DictChain,
    node: &Rc<NodeOccurrence>,
) -> Option<VarId> {
    let read = match node.as_expr()? {
        Expr::TypeValue { .. } => node,
        Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        } if pos_args.is_empty()
            && named_args.is_empty()
            && kb.try_resolve_symbol("anthill.reflect.TypeValue.type_value") == Some(*functor) =>
        {
            node.synthesized_from()?
        }
        _ => return None,
    };
    match read.as_expr()? {
        Expr::TypeValue {
            head,
            pos_args,
            named_args,
        } if pos_args.is_empty() && named_args.is_empty() => value_read_param(kb, *head, chain),
        _ => None,
    }
}

pub(super) fn type_value_backed_params(kb: &mut KnowledgeBase, op_sym: Symbol) -> HashSet<VarId> {
    let Some(canon) = type_value_spec_sym(kb).map(|tv| kb.canonical_sort_sym(tv)) else {
        return HashSet::new();
    };
    op_dict_entries(kb, op_sym)
        .entries()
        .iter()
        .filter_map(|e| type_value_clause_param_at(kb, canon, e))
        .collect()
}

/// Proposal 074 stage 6 (WI-20261113-FCMJA; kernel-language §8.2) — the first value read of a
/// type member left OPEN that no clause the signature WRITES backs. A value read is a call
/// `TypeValue.type_value[T = x.T]()`, spelled or the one `x.T` in value position is
/// ([`type_member_as_value`]); it is reported with the receiver's path, the member's short
/// name (`["x"]`, `"T"`), where the path starts ([`MemberReadPlace`]) and its span.
///
/// THE CLAUSE IS WRITTEN, NOT INFERRED, as 065 holds a type parameter, so a signature says
/// whether its operation inspects the type (proposal 074 §3). So a parameter whose spec states
/// `requires TypeValue[T = T]` (`x: Num`) needs the clause too, though `x`'s dictionary
/// supplies it (`op_requires_chain_rc`): without it `Num`'s requirement answered the call, and
/// the read loaded. What backs a read off a parameter: `requires TypeValue[T = x.T]` at the
/// same path and member; and where `x`'s type writes the member as a type parameter (`x:
/// Num[T = X]`, `x.T` is `X`), `requires TypeValue[T = X]`, 065's own. A member the type fixes
/// (`x: Num[T = Int64]`) is no read of an open type.
///
/// OFF ANYTHING BUT A PARAMETER NO CLAUSE CAN BE WRITTEN — a lambda's binder, a `let`, a
/// `match` binder — and a member left open there is refused (decided with the user
/// 2026-11-24): `lambda (y: Num) -> y.T` was answered by `y`'s dictionary, the one read no
/// signature declares. Its type is read off the binder: a lambda's from its arrow, a `let`'s
/// from what it writes, else its value; a binder whose type is not read here (a `match` arm's, a tuple pattern's)
/// is taken as leaving the member open, and the refusal names it. A member such a type writes
/// as a type parameter the operation's clause backs is read as that parameter, as above.
pub(super) fn unwritten_member_value_read(
    kb: &mut KnowledgeBase,
    op_sym: Symbol,
    occ: &Rc<NodeOccurrence>,
) -> Option<(Vec<Symbol>, String, MemberReadPlace, Option<Span>)> {
    let tv_op = kb.try_resolve_symbol("anthill.reflect.TypeValue.type_value")?;
    let tv_canon = kb.canonical_sort_sym(type_value_spec_sym(kb)?);
    let params = crate::kb::op_info::lookup_operation_info(kb, op_sym)?.params.clone();
    // A body's own binders over its parameters, each with the type it is read at, `None`
    // where it is not read here; a binder shadows a parameter of its name.
    type Scope = imbl::HashMap<Symbol, Option<Value>>;
    let bind = |scope: &Scope, pattern: &Rc<NodeOccurrence>, ty: Option<Value>| {
        let mut inner = scope.clone();
        let single = match pattern.as_pattern() {
            Some(Pattern::Var { name }) => Some(*name),
            _ => None,
        };
        for_each_pattern_binder(pattern, |name| {
            inner.insert(name, if single == Some(name) { ty.clone() } else { None });
        });
        inner
    };
    // The walk first, in source order: almost no body makes such a call.
    struct Read {
        segs: Vec<Symbol>,
        member: String,
        root: Option<Option<Value>>,
        span: Option<Span>,
    }
    let mut reads: Vec<Read> = Vec::new();
    let mut stack: Vec<(Rc<NodeOccurrence>, Scope)> = vec![(Rc::clone(occ), Scope::new())];
    while let Some((node, scope)) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        let mut children: Vec<(Rc<NodeOccurrence>, Scope)> = Vec::new();
        match expr {
            Expr::Let {
                pattern,
                value,
                body,
            } => {
                children.push((Rc::clone(value), scope.clone()));
                // The type the `let` writes, where it writes one, else its value's.
                let ty = pattern
                    .pattern_type_ann()
                    .map(|ann| Value::Node(Rc::clone(ann)))
                    .or_else(|| value.inferred_type());
                let inner = bind(&scope, pattern, ty);
                children.push((Rc::clone(body), inner));
            }
            Expr::Lambda { param, body } | Expr::LambdaWithin { param, body, .. } => {
                let ty = node
                    .inferred_type()
                    .and_then(|t| arrow_parts(kb, &t))
                    .and_then(|(p, _, _)| p);
                let inner = bind(&scope, param, ty);
                children.push((Rc::clone(body), inner));
                if let Expr::LambdaWithin { requirements, .. } = expr {
                    for r in requirements {
                        children.push((Rc::clone(r), scope.clone()));
                    }
                }
            }
            Expr::Match {
                scrutinee,
                branches,
            } => {
                children.push((Rc::clone(scrutinee), scope.clone()));
                for branch in branches {
                    let arm = bind(&scope, &branch.pattern, None);
                    if let Some(guard) = &branch.guard {
                        children.push((Rc::clone(guard), arm.clone()));
                    }
                    children.push((Rc::clone(&branch.body), arm));
                }
            }
            _ => {
                if let Expr::Apply {
                    functor, type_args, ..
                } = expr
                {
                    if *functor == tv_op {
                        let at = type_args
                            .iter()
                            .find(|(k, _)| k.is_none_or(|k| short_name_of(kb.local_name_of(k)) == "T"))
                            .map(|(_, v)| v.clone());
                        if let Some((segs, member)) = at.and_then(|v| member_projection(kb, &v)) {
                            let root = scope.get(&segs[0]).cloned();
                            reads.push(Read {
                                segs,
                                member,
                                root,
                                span: Some(node.span.span),
                            });
                        }
                    }
                }
                crate::kb::node_occurrence::for_each_child(expr, |child| {
                    children.push((Rc::clone(child), scope.clone()))
                });
            }
        }
        stack.extend(children.into_iter().rev());
    }
    if reads.is_empty() {
        return None;
    }
    let clauses: Vec<RequiresEntry> = op_requires_entries(kb, op_sym)
        .into_iter()
        .filter(|e| kb.canonical_sort_sym(e.required_sort) == tv_canon)
        .collect();
    let written: Vec<(Vec<Symbol>, String)> = clauses
        .iter()
        .map(|e| normalize_op_requires_entry(kb, e))
        .collect::<Vec<_>>()
        .iter()
        .filter_map(|e| {
            let (_, bindings) = unwrap_spec_view_value(kb, &e.spec)?;
            bindings.iter().find_map(|(_, v)| member_projection(kb, v))
        })
        .collect();
    let backed = type_value_backed_params(kb, op_sym);
    let ctx = TypeErrorContext::OperationTypeParams { op_name: op_sym };
    for Read {
        segs,
        member,
        root,
        span,
    } in reads
    {
        // The type the path starts at: a binder's, or else a parameter's.
        let (place, root_ty) = match root {
            Some(ty) => (MemberReadPlace::Local, ty),
            None => match params.iter().find(|(p, _)| *p == segs[0]) {
                Some((_, pty)) => (MemberReadPlace::Parameter, Some(pty.clone())),
                // Neither: a name the walk does not see bound, whose type is not read here.
                None => (MemberReadPlace::Local, None),
            },
        };
        let place = if place == MemberReadPlace::Parameter && segs.len() > 1 {
            MemberReadPlace::FieldPath
        } else {
            place
        };
        if place == MemberReadPlace::Parameter
            && written.iter().any(|(s, m)| *s == segs && *m == member)
        {
            continue;
        }
        if let Some(mut recv_ty) = root_ty {
            // The member's type under the path's: through the fields the path reads.
            let mut typed = true;
            for &field in &segs[1..] {
                match resolve_field_type(kb, &recv_ty, field, &ctx, span) {
                    Ok((ty, _)) => recv_ty = ty,
                    Err(_) => {
                        typed = false;
                        break;
                    }
                }
            }
            if typed {
                if let Ok(ProjResult::Grounded(ty)) = project_type_member(
                    kb,
                    &recv_ty,
                    &member,
                    None,
                    None,
                    &[],
                    RowReading::Ground,
                    &ctx,
                    span,
                ) {
                    if kb.collect_vars(&ty).is_empty()
                        && !value_contains_projection(kb, &ty)
                        && !value_contains_rigid(kb, &ty)
                    {
                        continue;
                    }
                    // Read as the clause's binding is: both are the signature's.
                    if clause_named_type_param(kb, &ty).is_some_and(|v| backed.contains(&v)) {
                        continue;
                    }
                }
            }
        }
        return Some((segs, member, place, span));
    }
    None
}

/// Where the path a type member read as a value is projected off starts, which says whether
/// a clause can back it ([`unwritten_member_value_read`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemberReadPlace {
    /// A parameter of the operation: `requires TypeValue[T = x.T]` backs it.
    Parameter,
    /// A field path off a parameter, `k.s.T`: a contract clause carries a single reference.
    FieldPath,
    /// A lambda's binder, a `let`, a `match` binder: no clause can name it.
    Local,
}

/// A type that is a member projected off a value path, as the path and the member's short
/// name: `x.T` is `(["x"], "T")`, `h.s.T` `(["h", "s"], "T")`.
fn member_projection(kb: &KnowledgeBase, ty: &Value) -> Option<(Vec<Symbol>, String)> {
    let TypeExtractor::ExprCarried { value, member } = extract_type(kb, ty) else {
        return None;
    };
    let segs = receiver_path_segs(kb, &value)?;
    Some((segs, short_name_of(kb.local_name_of(member)).to_string()))
}

/// WI-20260919-N31XX — every VALUE-position read of a rigid type in this body, as
/// (the parameter's canonical variable, the symbol as written, span), in SOURCE ORDER.
///
/// THE WALK AND THE ADMISSION TEST ARE SEPARATE, and that split is what keeps the rule
/// off the hot path: almost every operation body in a program reads no rigid at all, and
/// this walk answers empty for it without asking what the operation requires.
/// [`type_value_backed_params`] costs a `lookup_operation_info` and a `direct_requires`
/// chain per call — a per-operation read measured at ~23 ms over a stdlib load, when a gate
/// read it for every operation (WI-20260919-HXGXF) — so it runs only once this has found
/// something to admit.
///
/// THE SHAPE IT LOOKS FOR is proposal 055 §2's classified form: the loader mints a
/// nominal type in value position as an `Expr::TypeValue`, and a BARE one (no type
/// arguments) whose head is a type parameter is exactly "read the rigid `B` as a value".
/// A read nested inside a type expression — `Cell[V = B]` — is the same node one level
/// down, and [`for_each_child`](crate::kb::node_occurrence::for_each_child) yields those
/// arguments, so the plain walk reaches it with no special case. An applied
/// `Expr::TypeValue` is never itself a rigid read: a type parameter takes no arguments.
///
/// WHAT THE WALK DOES NOT REACH, and each is correct rather than tolerated. A CALLEE
/// BRACKET (`tyOf[T = B]()`) is a type position, and `for_each_child`'s `Apply` arm does
/// not yield `type_args` — so it is excluded by construction, not by a test here. A
/// TYPE ANNOTATION is a `NodeKind::Type` occurrence, for which `as_expr()` is `None`.
/// A RULE BODY is not an operation body and this pass never sees one.
///
/// A RAW `Expr::Ref` / `Expr::Ident` NAMING A TYPE PARAMETER IS NOT COUNTED, and that is
/// MEASURED rather than assumed: WI-20260919-BQHGD's census ran this question over the
/// full workspace — stdlib, `anthill-stl`, the examples and every fixture — and found all
/// 157 hits over 19 sites arrived as `Expr::TypeValue`, none as a raw `Ref`. Eval's
/// WI-206 bare-sort arm in `reduce_var` is therefore not reached by a type-parameter read
/// from checked source. Counting the raw form here would mean judging occurrences the
/// loader has not classified as value reads at all.
///
/// SOURCE ORDER, so the FIRST unbacked read is reported: children are pushed in reverse
/// and popped, which is pre-order DFS left to right — the same reason and the same
/// spelling as [`surviving_dot_apply`] above. An author fixing the last read first would
/// reload only to be told about the first.
///
/// AN EXPLICIT STACK, not host recursion, for the reason [`surviving_dot_apply`] gives:
/// a body's nesting depth is the author's, and it must not decide whether the loader
/// stands up.
///
/// THE SAME WALK FINDS THE FIRST OPEN STRUCTURAL ENTRY ([`OpenStructuralEntry`]): it is a
/// question about the same nodes, and a second traversal of every body would ask it.
pub(super) fn rigid_value_reads(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    chain: &DictChain,
    param_rigids: &[(VarId, TermId)],
) -> (Vec<(VarId, Symbol, Option<Span>)>, Option<OpenStructuralEntry>) {
    let mut out = Vec::new();
    let mut open_entry: Option<OpenStructuralEntry> = None;
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(occ)];
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        // A `Dictionary.instance[…]()` call reads no value: its bracket is the types the
        // dictionary is at (proposal 074 §2).
        if node.built_dictionary().is_some() {
            continue;
        }
        // A parameter the signature writes inline is read as a variable, `?t`, where a
        // bracket's is read by its name (WI-20260911-VNQTR, [`inline_param_read`]).
        if let Expr::Var(var) = expr {
            if let Some(vid) = inline_param_read(kb, var, param_rigids) {
                out.push((vid, vid.name(), Some(node.span.span)));
            }
        }
        if let Expr::TypeValue {
            head,
            pos_args,
            named_args,
        } = expr
        {
            if open_entry.is_none() {
                open_entry = pos_args
                    .iter()
                    .chain(named_args.iter().map(|(_, a)| a))
                    .find_map(|entry| open_structural_entry(kb, entry));
            }
            if pos_args.is_empty() && named_args.is_empty() {
                // A TYPE PARAMETER and not a sort: `type_param_global_var` answers
                // `Some` only for a symbol `add_type_param` registered, which is the
                // same membership test every other clause reader in the typer uses, and
                // it yields the parameter's CANONICAL variable — the identity
                // `type_value_backed_params` keys its answer on, for the reason stated
                // there. A genuine nominal sort head falls straight through:
                // `Cell[V = Int64]` reads no rigid, which is 065's "concrete sorts"
                // exclusion.
                if let Some(vid) = value_read_param(kb, *head, chain) {
                    out.push((vid, *head, Some(node.span.span)));
                }
            }
        }
        let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
        crate::kb::node_occurrence::for_each_child(expr, |child| children.push(Rc::clone(child)));
        stack.extend(children.into_iter().rev());
    }
    (out, open_entry)
}

/// A structural type written as a bracket's entry in an operation body that is not one
/// type when the body is loaded: `(T) -> Int64` in `Box[V = (T) -> Int64]`, with the name
/// that keeps it open.
///
/// A nominal entry reads a type parameter through the `requires TypeValue[…]` slot
/// ([`lower_rigid_read_to_slot`]): the bracket is assembled from its entries where the
/// body runs. A tuple type, an arrow type and an effect row are carried as the one type
/// they were lowered to (`Expr::Spliced`), with nothing assembled, so a type parameter, a
/// variable or a projection off a value inside one has nothing to be read through and
/// the value would hold it open. Refused, whether or not a `TypeValue` clause stands in
/// scope.
///
/// Read on the typed body, as the rigid reads are: a receiver written with such an entry
/// (`(Box[V = (T) -> Int64]).tag()`) has been replaced by its call by then, where the
/// bracket binds the call's types and is no value.
pub(super) struct OpenStructuralEntry {
    /// The entry, to print as written.
    pub(super) entry: Rc<NodeOccurrence>,
    /// The type parameter, variable or projection inside it.
    pub(super) name: String,
}

/// [`OpenStructuralEntry`] for one entry of a type value's bracket; `None` for a nominal
/// entry, a constant, and a carried type that names nothing open.
fn open_structural_entry(kb: &KnowledgeBase, entry: &Rc<NodeOccurrence>) -> Option<OpenStructuralEntry> {
    let Some(Expr::Spliced(carried)) = entry.as_expr() else {
        return None;
    };
    open_name_in_type(kb, carried).map(|name| OpenStructuralEntry {
        entry: Rc::clone(entry),
        name,
    })
}

/// The first part of the type `ty` that stands for no one type where an operation body is
/// loaded, by its written name: a variable, a type parameter — lowered as its variable or
/// as a reference to its symbol, by the scope that declares it — or a projection off a
/// value (`s.Elem`). Read through the view, on whichever carrier the type rides.
fn open_name_in_type<V: TermView>(kb: &KnowledgeBase, ty: &V) -> Option<String> {
    let param_name = |s: Symbol| {
        type_param_global_var(kb, s).map(|_| short_name_of(kb.local_name_of(s)).to_string())
    };
    match ty.head(kb) {
        ViewHead::Var(Var::Global(v)) => Some(kb.local_name_of(v.name()).to_string()),
        ViewHead::Ident(s) => param_name(s),
        ViewHead::Functor {
            functor: s,
            pos_arity: 0,
            named_arity: 0,
        } => param_name(s),
        ViewHead::Functor { pos_arity, .. } => {
            if let TypeExtractor::ExprCarried { value, member } = extract_type(kb, ty) {
                let receiver = match value.head(kb) {
                    ViewHead::Ident(s) | ViewHead::Functor { functor: s, .. } => {
                        short_name_of(kb.local_name_of(s)).to_string()
                    }
                    _ => "…".to_string(),
                };
                return Some(format!("{receiver}.{}", short_name_of(kb.local_name_of(member))));
            }
            (0..pos_arity)
                .filter_map(|i| ty.pos_arg(kb, i))
                .find_map(|child| open_name_in_type(kb, &child))
                .or_else(|| {
                    ty.named_keys(kb)
                        .into_iter()
                        .filter_map(|key| ty.named_arg(kb, key))
                        .find_map(|child| open_name_in_type(kb, &child))
                })
        }
        _ => None,
    }
}
