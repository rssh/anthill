//! Proposal 077 S3.4 (060.1 §9 item 4; §8.13, §8.16, §8.17) — A RELATION OF FACTS IS SELECTED BY
//! TYPE.
//!
//! A relation of facts whose column types leave a slot open is PARAMETRIZED. An entity's facts
//! are at their sort's type parameters: `holder(h: wrap(1))` is a `Holder[E = Int64]`. A bare
//! relation of facts is at its joined columns' open slots: `fact empties([])` is at `List`'s `T`,
//! open there (§8.17). Its facts' types must leave the slot open to join so: `fact pairs([1])`
//! beside `fact pairs(["a"])` joins to some type, and is not parametrized. A goal over such a
//! relation is at the type its clause fixes, and selects the facts at that type.
//!
//! The facts' side: each fact of such a relation has its columns' types in its head,
//! `HeadTypes(…)` ([`file_fact_type_keys`], `kb::typed_head`; 060 §6), an open slot a variable
//! there: `fact holder(h: wrap(1))` has `HeadTypes(Wrap[T = Int64])`. The goals' side, in the typer: once a clause or a query is typed ([`settle_fact_goals`]),
//! each goal it commits to over such a relation is read at its type:
//!
//! * a goal that fixes no type is refused (§8.13, decided), naming what fixes it: the receiver
//!   bracket of an entity's goal (`Holder[E = T].holder(h: ?w)`), an argument's type for a bare
//!   relation's;
//! * any other goal's type is written on it in the clause's own terms ([`FactGoalKey`],
//!   [`stamp_fact_goal_keys`]): a type the clause fixes as it is, a type parameter of the clause
//!   by its frame slot, `__any_type` where the goal is at every instance. The routing pass puts
//!   it in the goal's citation marker with each parameter's `SortDomain` dictionary in its place,
//!   and refuses a parameter no `SortDomain` reaches (§9 item 6). When the goal runs, the
//!   resolver reads each dictionary as the type it names ([`sort_domain_dictionary_type`]) and
//!   asks the tree for the facts at that type.

use super::*;

/// The nullary name a goal's key holds where it selects nothing: a fact open at a slot (§8.17), a
/// goal at every instance of one (§8.20), a requirement slot.
pub(crate) const FACT_KEY_ANY: &str = "__any_type";

/// A goal the clause commits to over an ENTITY's facts, as the walk met it: the goal is at a
/// fresh instance of its sort's own application, and `slots` are that instance's variables for
/// the parameters the key reads ([`fact_key_params_of_sort`]), in declared order.
#[derive(Clone)]
pub(super) struct EntityFactGoal {
    pub(super) goal: Rc<NodeOccurrence>,
    pub(super) functor: Symbol,
    pub(super) sort: Symbol,
    pub(super) slots: Vec<(Symbol, VarId)>,
}

/// The types one goal puts its relation's columns at, in its clause's own terms: `HeadTypes(…)`
/// (060 §6).
#[derive(Clone)]
pub(super) struct FactGoalKey {
    pub(super) goal: Rc<NodeOccurrence>,
    pub(super) key: TermId,
}

/// The type parameters of `sort` a fact key reads, each with its canonical variable, in declared
/// order: all but a named requirement slot (`O` of `Ranked[T, O]`), which a value never fixes
/// and a citation fills only by writing it (060.1 §8.2).
pub(crate) fn fact_key_params_of_sort(kb: &mut KnowledgeBase, sort: Symbol) -> Vec<(Symbol, VarId)> {
    let slots: Vec<String> = kb
        .named_requirement_slots(kb.canonical_sort_sym(sort))
        .iter()
        .map(|s| kb.local_name_of(s.binder).to_string())
        .collect();
    sort_type_params_as_pairs(kb, sort)
        .iter()
        .filter(|(param, _)| {
            let short = short_name_of(kb.local_name_of(*param));
            !slots.iter().any(|s| s == short)
        })
        .map(|(param, var)| match kb.get_term(*var) {
            Term::Var(Var::Global(v)) => (*param, *v),
            _ => unreachable!("a published type parameter's canonical variable is a Var::Global term"),
        })
        .collect()
}

/// The type a goal over `functor`'s facts is at when `functor` constructs an entity of a sort
/// with type parameters the key reads: a fresh instance of the sort's own application, the sort,
/// and the instance's variable for each parameter ([`EntityFactGoal::slots`]). `None` for any
/// other functor, for a sort with no such parameter, whose facts are not parametrized, and for a
/// constructor with no fact ([`entity_with_facts`]), which has none to select.
pub(super) fn entity_fact_goal_position(
    kb: &mut KnowledgeBase,
    functor: Symbol,
) -> Option<(Value, Symbol, Vec<(Symbol, VarId)>)> {
    if !entity_with_facts(kb, functor) {
        return None;
    }
    let sort = kb.sort_of_constructor(functor)?;
    let params = fact_key_params_of_sort(kb, sort);
    if params.is_empty() {
        return None;
    }
    let own = Value::term(own_application(kb, sort));
    let mut inst = ParamInstantiation::new();
    let (own, _) = instantiate_declared_type(kb, &own, &mut inst);
    let slots = params
        .into_iter()
        .map(|(param, canonical)| {
            let fresh = *inst.get(&canonical.raw())?;
            match kb.get_term(fresh) {
                Term::Var(Var::Global(v)) => Some((param, *v)),
                _ => None,
            }
        })
        .collect::<Option<Vec<_>>>()?;
    Some((own, sort, slots))
}

/// The variables a construction of the clause stands up for a parameter it holds no value of
/// (060.1 §8.20, [`ClauseConstraints::every_instance`]), as they walk: a goal at one is at every
/// instance there. Not one a variable of the clause is typed at: such a construction's open slot
/// holds that variable's value, which is no value at every instance. Not a variable a `<=>` makes
/// the value of something other than a variable (`?l` of `?l <=> []`): its value is that side's,
/// whose own variables are the clause's.
pub(super) fn every_instance_vars(kb: &mut KnowledgeBase, site: ClauseSite<'_>, st: &ClauseConstraints) -> Vec<VarId> {
    let defined = defined_by_a_value(kb, site);
    let mut held: Vec<VarId> = Vec::new();
    let mut seen_held = HashSet::new();
    let typed: Vec<Value> = st
        .var_types
        .iter()
        .filter(|(d, _)| !defined.contains(*d))
        .map(|(_, ty)| ty.clone())
        .collect();
    for ty in typed {
        let ty = walk_type_deep_value(kb, &st.subst, &ty);
        crate::kb::node_occurrence::collect_value_type(kb, &ty, &mut held, &mut seen_held);
    }
    st.every_instance
        .iter()
        .filter_map(|v| walked_var(kb, &st.subst, *v))
        .filter(|v| !held.iter().any(|h| h.raw() == v.raw()))
        .collect()
}

/// What the clause holds a fact goal's slot at, as the key reads it.
struct SlotReading<'a> {
    /// The clause's frame, by De Bruijn index ([`clause_type_frame`]): a variable in it is the
    /// clause's own type parameter at that index.
    frame: &'a [VarId],
    /// The rigids the clause's head bounds read its parameters at ([`settle_head_bounds`]).
    rigids: &'a [(VarId, VarId)],
    /// Variables a construction of the clause holds at every instance ([`every_instance_vars`]).
    every: &'a [VarId],
    /// The goal's copies of its sort's parameters that stand at the clause's own instance
    /// ([`at_the_clause_instance`]), each with that parameter's canonical variable.
    placed: &'a [(VarId, VarId)],
}

/// `ty`, a fact goal's slot as the clause's typing leaves it, in the clause's own terms
/// ([`FactGoalKey`]); `Err` with the variables nothing fixes, which §8.13 refuses. A clause type
/// parameter is its De Bruijn index where the frame holds it, and its canonical variable where it
/// does not — a parameter of the clause's sort the clause never names, which no `SortDomain` of
/// the clause can reach and the routing refuses for (§9 item 6).
fn slot_in_clause_terms(kb: &mut KnowledgeBase, ty: &Value, at: &SlotReading<'_>) -> Result<TermId, Vec<VarId>> {
    let any = fact_key_any(kb);
    let ty = unrigidify_clause_types(kb, at.rigids, ty);
    let mut all: Vec<VarId> = Vec::new();
    crate::kb::node_occurrence::collect_value_type(kb, &ty, &mut all, &mut HashSet::new());
    let mut outside: Vec<VarId> = Vec::new();
    type_vars_outside_requirement_slots(kb, &ty, &mut outside, &mut HashSet::new());
    let among = |set: &[VarId], v: VarId| set.iter().any(|x| x.raw() == v.raw());
    let in_frame = |v: VarId| at.frame.iter().position(|f| f.raw() == v.raw());
    let mut sigma = Substitution::new();
    let mut unfixed: Vec<VarId> = Vec::new();
    for v in all {
        let to: TermId = if !among(&outside, v) || among(at.every, v) {
            any
        } else if let Some(d) = in_frame(v) {
            kb.alloc(Term::Var(Var::DeBruijn(d as u32)))
        } else if let Some(&(_, canonical)) = at.placed.iter().find(|(copy, _)| copy.raw() == v.raw()) {
            match in_frame(canonical) {
                Some(d) => kb.alloc(Term::Var(Var::DeBruijn(d as u32))),
                None => kb.alloc(Term::Var(Var::Global(canonical))),
            }
        } else if kb.is_canonical_type_param_var(v) {
            kb.alloc(Term::Var(Var::Global(v)))
        } else {
            unfixed.push(v);
            continue;
        };
        sigma.bind_term(kb, v, to);
    }
    if !unfixed.is_empty() {
        return Err(unfixed);
    }
    let in_terms = walk_type_deep_value(kb, &sigma, &ty);
    Ok(crate::kb::node_occurrence::value_to_term(kb, &in_terms)
        .expect("a fact goal's slot is a type, which has a term"))
}

/// The [`FACT_KEY_ANY`] term.
pub(crate) fn fact_key_any(kb: &mut KnowledgeBase) -> TermId {
    let sym = kb.intern(FACT_KEY_ANY);
    kb.alloc(Term::Ref(sym))
}

/// The key of a goal on the facts of `functor`: the types it puts the columns at, its open slots at
/// `slots` ([`fact_column_types`]), each spelled as a key spells one ([`key_type_unnamed`]).
fn goal_fact_key_term(kb: &mut KnowledgeBase, functor: Symbol, slots: &[TermId]) -> TermId {
    let relation = relation_fact_slots(kb, functor);
    let first = kb
        .rules_by_functor_iter(functor)
        .next()
        .expect("a goal over facts is on a relation that has some");
    let parts: Vec<Value> = slots.iter().map(|slot| Value::term(*slot)).collect();
    let columns = fact_column_types(kb, first, &relation, &parts, KeySide::Goal);
    let types: Vec<TermId> = columns
        .iter()
        .map(|column| {
            let term = crate::kb::node_occurrence::value_to_term(kb, column).expect("a column's type has a term");
            key_type_unnamed(kb, term, KeySide::Goal)
        })
        .collect();
    kb.head_types_term(&types)
}

/// The type that `goal`, over the facts of the entity `functor`, puts each parameter of the entity's
/// sort at: the types of its key read against the types that the entity declares for its fields. A
/// parameter that no field names, or that the goal is at every instance of, is left out.
pub(super) fn entity_params_at_goal(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
    functor: Symbol,
) -> Vec<(Symbol, Value)> {
    let relation = relation_fact_slots(kb, functor);
    let (Some(key), FactSlots::Entity(params)) = (goal.fact_key(), &relation) else { return Vec::new() };
    let first = kb.rules_by_functor_iter(functor).next().expect("an entity with facts has one");
    let name = kb.intern("entity_params_at_goal");
    let slots: Vec<VarId> = params.iter().map(|_| kb.fresh_var(name)).collect();
    let parts: Vec<Value> = slots.iter().map(|v| Value::Var(Var::Global(*v))).collect();
    let declared = fact_column_types(kb, first, &relation, &parts, KeySide::Goal);
    let at: Vec<TermId> = match kb.get_term(key) {
        Term::Fn { pos_args, .. } => pos_args.to_vec(),
        _ => Vec::new(),
    };
    let mut pins = Substitution::new();
    for (at, declared) in at.into_iter().zip(&declared) {
        let mut trial = pins.clone();
        if pin_type_vars(kb, &mut trial, &Value::term(at), declared) {
            pins = trial;
        }
    }
    let any = Value::term(fact_key_any(kb));
    let found = params.iter().zip(&slots).filter_map(|((param, _), slot)| {
        let at = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(*slot)));
        let fixed = !matches!(at.head(kb), ViewHead::Var(Var::Global(v)) if slots.contains(&v));
        (fixed && !matches!((&at, &any), (Value::Term { id: a, .. }, Value::Term { id: b, .. }) if a == b))
            .then_some((*param, at))
    });
    found.collect()
}

/// The type of each argument of the fact `rid`, or of a goal on its relation, in the order a head
/// holds them ([`relation_slots`]): the relation's own column types with its open slots at `parts`.
/// A column the relation gives no type, and a variable of one that is no slot, is a wildcard.
fn fact_column_types(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    relation: &FactSlots,
    parts: &[Value],
    side: KeySide,
) -> Vec<Value> {
    let slots = relation_slots(kb, rid);
    let (columns, open): (Vec<(SlotKey, ColumnType)>, Vec<VarId>) = match relation {
        FactSlots::None => unreachable!("a relation with no open slot has no fact's type to write"),
        FactSlots::Entity(params) => {
            let functor = kb
                .rule_head_value(rid)
                .head(kb)
                .functor_sym()
                .expect("an entity's fact is headed by its constructor");
            let fields: Vec<(Symbol, Value)> = kb
                .entity_field_types(functor)
                .map(|fields| fields.to_vec())
                .unwrap_or_default();
            let of = |kb: &KnowledgeBase, slot: &SlotKey| match slot {
                SlotKey::Pos(i) => fields.get(*i).map(|(_, ty)| ty.clone()),
                SlotKey::Named(k) => {
                    let label = kb.local_name_of(*k);
                    fields
                        .iter()
                        .find(|(field, _)| kb.local_name_of(*field) == label)
                        .map(|(_, ty)| ty.clone())
                }
            };
            let columns = slots
                .iter()
                .filter_map(|slot| Some((*slot, ColumnType::Of(of(kb, slot)?))))
                .collect();
            (columns, params.iter().map(|(_, v)| *v).collect())
        }
    };
    assert_eq!(open.len(), parts.len(), "a fact's type has one part for each open slot");
    // Renamed first: a part may hold the very variable a slot is, a goal's in the sort's own rule.
    let (columns, renaming) = freshen_columns_renaming(kb, &columns);
    let mut at = Substitution::new();
    for (var, copy) in renaming {
        match open.iter().position(|v| v.raw() == var.raw()) {
            Some(i) => at.bind_value(kb, copy, parts[i].clone()),
            None => {
                let any = key_wildcard(kb, side);
                at.bind_term(kb, copy, any);
            }
        }
    }
    slots
        .iter()
        .map(|slot| match columns.iter().find(|(s, _)| s == slot) {
            Some((_, ColumnType::Of(ty))) => walk_type_deep_value(kb, &at, ty),
            _ => Value::term(key_wildcard(kb, side)),
        })
        .collect()
}

/// Which key [`key_type_unnamed`] spells: a fact's, filed in the tree, or a goal's, which selects
/// the facts filed under a key it matches.
#[derive(Clone, Copy)]
pub(crate) enum KeySide {
    Fact,
    Goal,
}

/// 077 S3b.6c (kernel-language §4.4) — `ty`, a type in a fact key, with each function type in it
/// spelled as the column test relates two function types, so a goal at a function type selects
/// the facts whose value a column of that type admits ([`key_function_type`]):
///  * an arrow and the `Function[A, B, E]` it stands for, which a `SortDomain` dictionary names
///    when the goal runs, are spelled alike;
///  * no names for its parameters: two function types that differ only in their parameters'
///    names are one type. A name the type's own parts read (`k` of `(k: Cell[V = Int64]) -> Unit
///    @ {Modify[k]}`) is read as the parameter it names ([`key_place`]), as unification renames
///    one arrow's parameters to another's ([`function_parts_at_one_binders`]);
///  * a positional parameter list, its labels `_1.._n`, has a wildcard at each label
///    ([`positional_labels_wildcarded`]): it meets any labels by position, as a list of labels
///    meets the same labels in the same order, and no other (`unify_arrow_params`).
///
/// And with each argument of a sort labelled by its parameter's NAME, which is what a label says
/// wherever two types are met: a type read off a written value labels it by the parameter itself,
/// `Option.T`, and a declared one by `T`. MEASURED while the key kept them (2026-12-27): `c1(id:
/// ?i, v: some("x"))` found nothing over `fact c1(id: 1, v: some("x"))` and `v: E`, with no
/// message, and so for a `List` and a construction of the program's own, where `c1(id: ?i, v:
/// opt(1))`, whose type an operation declares, found the fact.
///
/// A fact's wildcard is a variable, which the tree files as one; a goal's is `__any_type`
/// ([`key_wildcard`]). `ty` itself where no function type in it changes.
///
/// MEASURED before (2026-12-20, `docs/measurements/077-s3b/6c/`, the `fn-` programs): no fact
/// that holds a function was found at a function type. `fact fholder(h: inc)`, `inc(x: Int64)`,
/// was filed under `Arrow(…, binders: [x])`; `FH[E = (Int64) -> Int64].fholder(h: ?w)` looked up
/// an arrow with no binders, and `FH[E = (x: Int64) -> Int64]` found nothing either; a goal at a
/// type a type parameter names looked up `Function[A, B, E]`.
pub(crate) fn key_type_unnamed(kb: &mut KnowledgeBase, ty: TermId, side: KeySide) -> TermId {
    key_type_at_depth(kb, ty, side, 0)
}

/// [`key_type_unnamed`] of `ty`, inside `depth` arrows of the key.
fn key_type_at_depth(kb: &mut KnowledgeBase, ty: TermId, side: KeySide, depth: usize) -> TermId {
    if let Some(spelled) = key_function_type(kb, ty, side, depth) {
        return spelled;
    }
    let Term::Fn {
        functor,
        pos_args,
        named_args,
    } = kb.get_term(ty).clone()
    else {
        return ty;
    };
    let pos: SmallVec<[TermId; 4]> = pos_args
        .iter()
        .map(|arg| key_type_at_depth(kb, *arg, side, depth))
        .collect();
    let named: SmallVec<[(Symbol, TermId); 2]> = named_args
        .iter()
        .map(|(key, arg)| {
            let name = short_name_of(kb.local_name_of(*key)).to_owned();
            (kb.intern(&name), key_type_at_depth(kb, *arg, side, depth))
        })
        .collect();
    if pos == pos_args && named == named_args {
        return ty;
    }
    kb.alloc(Term::Fn {
        functor,
        pos_args: pos,
        named_args: named,
    })
}

/// [`key_type_unnamed`] at a function type `depth` arrows deep, in either spelling — an arrow or
/// a `Function[A, B, E]`, read as the unifier reads them ([`arrow_parts_extracted`]) — as one
/// arrow with no binders: each of its own parameters a part reads named by its place
/// ([`key_place`]), its parts spelled so, and a part a `Function` leaves out, which constrains
/// nothing, a wildcard. `None` where `ty` is no function type.
fn key_function_type(kb: &mut KnowledgeBase, ty: TermId, side: KeySide, depth: usize) -> Option<TermId> {
    let view = TermIdView(ty);
    let extracted = extract_callable_type(kb, &view);
    let (param, result, row) = arrow_parts_extracted(kb, &extracted)?;
    let row = row.map(|row| callable_row(kb, &view, row));
    let mut at_places: HashMap<Symbol, Symbol> = HashMap::new();
    for (i, place) in extracted_own_binders(kb, &extracted).unwrap_or_default().into_iter().enumerate() {
        if let Some(place) = place {
            let name = key_place(kb, depth, i);
            at_places.insert(place, name);
        }
    }
    let spell = |kb: &mut KnowledgeBase, part: Value| -> TermId {
        let part = substitute_ref_syms_value(kb, &part, &at_places);
        let term = crate::kb::node_occurrence::value_to_term(kb, &part).expect("a function type's part has a term");
        key_type_at_depth(kb, term, side, depth + 1)
    };
    let param = match param {
        Some(param) => {
            let param = spell(kb, param);
            positional_labels_wildcarded(kb, param, side)
        }
        None => key_wildcard(kb, side),
    };
    let result = spell(kb, result);
    let row = match row {
        Some(row) => {
            let row = spell(kb, row);
            key_row_in_order(kb, row)
        }
        None => key_wildcard(kb, side),
    };
    Some(kb.make_arrow_from_effects_rows_binders(param, result, row, None))
}

/// `row`, a function type's effect row in a key, with its effects in the order a row built from
/// them has ([`KnowledgeBase::build_canonical_effects_rows`]): a row is a set, and a row written
/// in a type keeps the order it was written in. `row` itself where it is no row of effects and row
/// variables. MEASURED with the written order: over `two(k: Cell[V = Int64]) -> Unit effects
/// {Error, Modify[k]}`, `FH[E = (c: Cell[V = Int64]) -> Unit @ {Modify[c], Error}]` found nothing.
fn key_row_in_order(kb: &mut KnowledgeBase, row: TermId) -> TermId {
    fn named(kb: &KnowledgeBase, t: TermId, key: &str) -> Option<TermId> {
        let key = kb.lookup_symbol(key)?;
        match kb.get_term(t) {
            Term::Fn { named_args, .. } => named_args.iter().find(|(k, _)| *k == key).map(|(_, a)| *a),
            _ => None,
        }
    }
    fn effects(kb: &KnowledgeBase, e: TermId, out: &mut Vec<TermId>) -> bool {
        match kb.effect_ctor_of(&TermIdView(e)) {
            Some(EffectCtor::Merge) => match (named(kb, e, "left"), named(kb, e, "right")) {
                (Some(left), Some(right)) => effects(kb, left, out) && effects(kb, right, out),
                _ => false,
            },
            Some(EffectCtor::Present | EffectCtor::Absent | EffectCtor::Guarded) => {
                out.push(e);
                true
            }
            Some(EffectCtor::Open) => match named(kb, e, "tail").and_then(|t| kb.row_tail_var_of(t)) {
                Some(tail) => {
                    out.push(tail);
                    true
                }
                None => false,
            },
            Some(EffectCtor::EmptyRow) => true,
            None => false,
        }
    }
    let Some(expr) = named(kb, row, "effects_expr") else {
        return row;
    };
    let mut parts: Vec<TermId> = Vec::new();
    if !effects(kb, expr, &mut parts) {
        return row;
    }
    kb.build_canonical_effects_rows(&parts)
}

/// The name a key gives the `i`-th parameter (from 0) of an arrow `depth` arrows deep in it. A
/// parameter is seen in its own arrow and in the arrows inside it, so the two numbers name it
/// there, and an inner arrow's own parameter is not an outer one's: `(k: Cell[V = Int64]) -> (u:
/// Cell[V = Int64]) -> Unit @ {Modify[k]}` is not `… @ {Modify[u]}`. MEASURED with the position
/// alone (`_1` at every depth): a goal at either found a fact holding the other.
fn key_place(kb: &mut KnowledgeBase, depth: usize, i: usize) -> Symbol {
    kb.intern(&format!("__key_place_{depth}_{i}"))
}

/// A key's wildcard: a fact's is a variable, which the tree files as one, a goal's `__any_type`
/// ([`FACT_KEY_ANY`]).
fn key_wildcard(kb: &mut KnowledgeBase, side: KeySide) -> TermId {
    match side {
        KeySide::Fact => {
            let name = kb.intern("key_wildcard");
            let var = kb.fresh_var(name);
            kb.alloc(Term::Var(Var::Global(var)))
        }
        KeySide::Goal => fact_key_any(kb),
    }
}

/// `param`, an arrow's parameter list, with a wildcard for each label where the list is
/// positional, its labels `_1.._n` in order ([`key_type_unnamed`]); `param` itself otherwise.
fn positional_labels_wildcarded(kb: &mut KnowledgeBase, param: TermId, side: KeySide) -> TermId {
    let TypeExtractor::NamedTuple(fields) = extract_type(kb, &TermIdView(param)) else {
        return param;
    };
    let positional = fields
        .iter()
        .enumerate()
        .all(|(i, (label, _))| crate::intern::is_positional_label_at(kb.local_name_of(*label), i));
    if fields.is_empty() || !positional {
        return param;
    }
    let element_sym = kb.resolve_symbol("anthill.prelude.NamedTupleElement");
    let tuple_sym = kb.resolve_symbol("anthill.prelude.TypeExtractor.NamedTuple");
    let (fields_key, name_key, type_key) = (kb.intern("fields"), kb.intern("name"), kb.intern("type"));
    let elements: Vec<TermId> = fields
        .iter()
        .map(|(_, ty)| {
            let label = key_wildcard(kb, side);
            let ty = crate::kb::node_occurrence::value_to_term(kb, ty).expect("a parameter's type has a term");
            let mut args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
            args.push((name_key, label));
            args.push((type_key, ty));
            kb.make_entity_term(element_sym, SmallVec::new(), args)
        })
        .collect();
    let list = kb.build_list(&elements);
    let mut args: SmallVec<[(Symbol, TermId); 2]> = SmallVec::new();
    args.push((fields_key, list));
    kb.make_entity_term(tuple_sym, SmallVec::new(), args)
}

/// 077 S3.4 (060.1 §8.13, §9 item 4) — THE TYPE EACH GOAL OVER THE FACTS OF AN ENTITY WITH A TYPE
/// PARAMETER IS AT, once the clause is typed: at its sort's parameters
/// ([`ClauseConstraints::fact_goals`]), its receiver bracket read here, in the clause's own terms
/// (`Holder[E = T].holder(h: ?w)`). A fact of a bare relation writes no type (proposal 060 §2), so a
/// goal on it selects none by type. Each slot is a type the clause fixes, a type parameter of the
/// clause, or a value at every instance ([`slot_in_clause_terms`]); the keys are left in
/// [`ClauseConstraints::fact_keys`].
///
/// A slot nothing fixes is refused, where `refuse` says the clause is held to §9 here: the goal
/// would select its facts by reading the type off a value when it runs, which §9 withdraws. The
/// refusal names the receiver bracket. Not a goal already refused for what an
/// argument writes, as [`refuse_unfixed_relation_goals`] holds its goals.
#[allow(clippy::too_many_arguments)]
pub(super) fn settle_fact_goals(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &mut ClauseConstraints,
    frame: &[VarId],
    rigids: &[(VarId, VarId)],
    refuse: bool,
    disagreements: &mut Vec<ClauseDisagreement>,
) {
    let entity_goals = std::mem::take(&mut st.fact_goals);
    if entity_goals.is_empty() {
        return;
    }
    // The receiver brackets first: what one fixes is fixed for the slots read below.
    for goal in &entity_goals {
        read_entity_goal_bracket(kb, st, goal, frame, rigids, disagreements);
    }
    let every = every_instance_vars(kb, site, st);
    let refused_already = |disagreements: &[ClauseDisagreement], st: &ClauseConstraints, goal: &Rc<NodeOccurrence>| {
        let extent = occurrence_extent(goal);
        disagreements
            .iter()
            .chain(st.found.iter())
            .any(|d| d.span.zip(extent).is_some_and(|(s, e)| span_within(s, e)))
    };
    let mut keys: Vec<FactGoalKey> = Vec::new();
    for goal in &entity_goals {
        let unwritten: Vec<VarId> = goal.slots.iter().map(|(_, v)| *v).collect();
        let placed_copies = at_the_clause_instance(kb, site, goal.functor, unwritten);
        let placed: Vec<(VarId, VarId)> = goal
            .slots
            .iter()
            .filter(|(_, copy)| placed_copies.iter().any(|p| p.raw() == copy.raw()))
            .filter_map(|(param, copy)| {
                let canonical = match kb.get_term(kb.canonical_type_param_var(*param)?) {
                    Term::Var(Var::Global(v)) => *v,
                    _ => unreachable!("a published type parameter's canonical variable is a Var::Global term"),
                };
                Some((walked_var(kb, &st.subst, *copy)?, canonical))
            })
            .collect();
        let at = SlotReading {
            frame,
            rigids,
            every: &every,
            placed: &placed,
        };
        let mut slots: Vec<TermId> = Vec::with_capacity(goal.slots.len());
        let mut open: Option<(Symbol, Vec<VarId>)> = None;
        for (param, copy) in &goal.slots {
            let walked = walk_type_deep_value(kb, &st.subst, &Value::Var(Var::Global(*copy)));
            match slot_in_clause_terms(kb, &walked, &at) {
                Ok(t) => slots.push(t),
                Err(unfixed) => {
                    open.get_or_insert((*param, unfixed));
                }
            }
        }
        match open {
            None => keys.push(FactGoalKey {
                goal: Rc::clone(&goal.goal),
                key: goal_fact_key_term(kb, goal.functor, &slots),
            }),
            Some((param, unfixed)) if refuse && !refused_already(disagreements, st, &goal.goal) => {
                let own = entity_goal_type(kb, goal);
                let own = walk_type_deep_value(kb, &st.subst, &own);
                let slot = open_slot_named(kb, &own, &unfixed);
                disagreements.push(ClauseDisagreement {
                    span: Some(goal.goal.span),
                    context: TypeErrorContext::RuleColumn {
                        relation: goal.functor,
                        column: param,
                    },
                    misfit: Misfit::UnfixedFactGoal {
                        ty: own,
                        slot,
                        sort: goal.sort,
                    },
                });
            }
            Some(_) => {}
        }
    }
    st.fact_keys = keys;
}

/// The sort application an entity fact goal is at: its sort at the goal's copy of each
/// parameter the key reads.
fn entity_goal_type(kb: &mut KnowledgeBase, goal: &EntityFactGoal) -> Value {
    let base = kb.make_sort_ref(goal.sort);
    let pairs: Vec<(Symbol, TermId)> = goal
        .slots
        .iter()
        .map(|(param, copy)| (*param, kb.alloc(Term::Var(Var::Global(*copy)))))
        .collect();
    Value::term(kb.make_parameterized_type(base, &pairs))
}

/// An entity goal's RECEIVER BRACKET (`Holder[E = T].holder(h: ?w)`), read in the clause's own
/// terms — a type parameter of the clause through its frame, at the rigid a head bound reads it at
/// — and met with the goal's copy of each parameter it writes. A bracket on another sort, or one
/// that does not fit the goal's arguments, is a disagreement at the goal.
fn read_entity_goal_bracket(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    goal: &EntityFactGoal,
    frame: &[VarId],
    rigids: &[(VarId, VarId)],
    disagreements: &mut Vec<ClauseDisagreement>,
) {
    let Some(written) = call_recv_type_of(&goal.goal).cloned() else {
        return;
    };
    let opened = if frame.is_empty() {
        written
    } else {
        crate::kb::node_occurrence::open_value_type(kb, &written, frame).0
    };
    let mut rigidify = Substitution::new();
    for &(rigid, param) in rigids {
        let term = kb.alloc(Term::Var(Var::Rigid(rigid)));
        rigidify.bind_term(kb, param, term);
    }
    let bracket = walk_type_deep_value(kb, &rigidify, &opened);
    let own = entity_goal_type(kb, goal);
    let on_its_sort = sort_application_parts(kb, &bracket)
        .is_some_and(|(base, _)| same_sort_canonical(kb, base, goal.sort));
    if !on_its_sort {
        disagreements.push(ClauseDisagreement {
            span: Some(goal.goal.span),
            context: TypeErrorContext::RuleColumn {
                relation: goal.functor,
                column: goal.slots[0].0,
            },
            misfit: Misfit::Types {
                expected: own,
                actual: bracket,
                quoted: None,
            },
        });
        return;
    }
    let Some((_, written)) = sort_application_parts(kb, &bracket) else {
        unreachable!("a bracket on the goal's sort is a sort application");
    };
    for entry in receiver_bracket_entries(kb, &TypingEnv::empty(), goal.sort, &written) {
        let Some(&(param, copy)) = goal.slots.iter().find(|(p, _)| *p == entry.param) else {
            continue;
        };
        let mut trial = st.subst.clone();
        trial.contradiction = false;
        let at = Value::Var(Var::Global(copy));
        if unify_types(kb, &mut trial, &at, &entry.value) && !trial.is_contradiction() {
            let contradiction = st.subst.contradiction;
            st.subst = trial;
            st.subst.contradiction = contradiction;
        } else {
            let actual = walk_type_deep_value(kb, &st.subst, &at);
            disagreements.push(ClauseDisagreement {
                span: Some(goal.goal.span),
                context: TypeErrorContext::RuleColumn {
                    relation: goal.functor,
                    column: param,
                },
                misfit: Misfit::types(kb, &st.subst, &entry.value, &actual),
            });
        }
    }
}

/// 077 S3.4 — write each key the clause's typing read ([`settle_fact_goals`]) on its goal, and
/// clear it from every other goal of `body` a key was written on before: a goal the clause no
/// longer holds at a parametrized relation keeps none.
pub(super) fn stamp_fact_goal_keys(body: &[Rc<NodeOccurrence>], keys: &[FactGoalKey]) {
    let mut stack: Vec<Rc<NodeOccurrence>> = body.to_vec();
    while let Some(occ) = stack.pop() {
        let key = keys.iter().find(|k| Rc::ptr_eq(&k.goal, &occ)).map(|k| k.key);
        if key.is_some() || occ.fact_key().is_some() {
            occ.set_fact_key(key);
        }
        if let Some(expr) = occ.as_expr() {
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
        }
    }
}

/// 077 S3.4 (060.1 §9 item 4; §8.17) — FILE THE FACTS OF EACH PARAMETRIZED RELATION THE LOAD
/// WROTE A CLAUSE OF UNDER THEIR TYPE: each fact of the relation, of this load or an earlier
/// one, with the types its own type gives its columns ([`KnowledgeBase::file_head_types`]), and every other
/// clause of it under none. The facts with a type are those of an entity whose sort has a type
/// parameter: a fact of a bare relation writes no type (proposal 060 §2), and has no key.
///
/// But a rule's head has the types it writes (proposal 060 §6, [`rule_head_types`]), and where the
/// rules write different ones a goal chooses among them (§4).
///
/// The relations an earlier load's clause of was filed again, for
/// [`retype_readers_of_refiled_relations`].
pub(super) fn file_fact_type_keys(kb: &mut KnowledgeBase, loaded: &Loaded<'_>) -> Vec<Refiled> {
    let mut functors: Vec<Symbol> = Vec::new();
    let mut seen: HashSet<Symbol> = HashSet::new();
    for index in loaded.rules.clone() {
        let rid = RuleId(index as u32);
        let Some(functor) = kb.rule_head_value(rid).head(kb).functor_sym() else {
            continue;
        };
        if seen.insert(functor) {
            functors.push(functor);
        }
    }
    let mut refiled: Vec<Refiled> = Vec::new();
    for functor in functors {
        let clauses = kb.rules_by_functor(functor);
        let slots = relation_fact_slots(kb, functor);
        let (new, earlier): (Vec<RuleId>, Vec<RuleId>) =
            clauses.iter().partition(|rid| loaded.rules.contains(&rid.index()));
        let mut filed_again = false;
        let mut by_type = !matches!(slots, FactSlots::None);
        let types: Vec<(RuleId, Option<TermId>)> = match &slots {
            // An entity whose facts are all at one type: its fields' types, in the facts this load's
            // files write. No goal chooses among them; a fact the loader derives keeps its `?`s.
            FactSlots::None if is_entity_of_no_parameter(kb, functor) => {
                let entity = FactSlots::Entity(Vec::new());
                let mut of_facts = Vec::new();
                for &rid in &new {
                    if kb.is_fact(rid) && kb.clause_origin(rid) == crate::kb::ClauseOrigin::Source {
                        of_facts.push((rid, Some(fact_head_types(kb, rid, &entity, &[]))));
                    }
                }
                of_facts
            }
            // The types its rules' heads write (proposal 060 §6).
            FactSlots::None => match rule_head_types(kb, functor, &clauses) {
                None => clauses.iter().map(|&rid| (rid, None)).collect(),
                Some(HeadTypes { of_clauses, differ }) => {
                    // A goal chooses among them by type: one of an earlier load chose among the
                    // clauses there were then.
                    if differ && !new.is_empty() && !earlier.is_empty() {
                        filed_again = true;
                        by_type = true;
                    }
                    of_clauses
                }
            },
            FactSlots::Entity(params) => clauses
                .iter()
                .map(|&rid| {
                    let parts = entity_fact_parts(kb, rid, params);
                    (rid, Some(fact_head_types(kb, rid, &slots, &parts)))
                })
                .collect(),
        };
        // Was it a relation whose goals select by type before this load: rules of different types,
        // or facts with a type in their heads?
        let selected_before = !new.is_empty()
            && !earlier.is_empty()
            && (rule_head_types(kb, functor, &earlier).is_some_and(|t| t.differ)
                || (earlier.iter().all(|&rid| kb.is_fact(rid) && kb.head_writes_a_type(rid))));
        for (rid, types) in types {
            let moved = kb.file_head_types(rid, types);
            filed_again |= moved && !loaded.rules.contains(&rid.index());
        }
        if filed_again {
            refiled.push(Refiled {
                relation: functor,
                by_type,
                chosen_by_sealed: by_type && selected_before,
            });
        }
    }
    refiled
}

/// A relation an earlier load's fact of was filed again ([`file_fact_type_keys`]), or one whose
/// rules a goal chooses among by type (060 §4) that this load added a clause to.
pub(super) struct Refiled {
    pub(super) relation: Symbol,
    /// Its facts are filed by type now. Not so where the load made it a relation of no type: a
    /// rule among its clauses, or its columns joined to types with no open slot. A goal on such a
    /// relation is matched against every head, whatever key it holds.
    pub(super) by_type: bool,
    /// Its clauses had types in their heads before this load, and have them now (060 §4). A sealed
    /// load's goal on it holds the types it was asked at then, and is not typed again: it would
    /// miss the clause this load added. Not so where the heads have no types now
    /// ([`Self::by_type`]): the goal reaches every one of them.
    pub(super) chosen_by_sealed: bool,
}

/// 077 S3.4 — A LATER LOAD THAT CHANGES HOW A RELATION'S CLAUSES ARE FILED CHANGES WHAT THE EARLIER
/// GOALS ON IT SELECT ([`Refiled`]): a goal's key is written where its clause is typed. A clause of
/// an earlier load no seal holds is typed again at every load, but not one whose goals ride in their
/// citation markers: the routing put them there after its typing. So each such clause with a goal on
/// a relation filed again has its markers taken off, and the rule sweep types it as one load over
/// both would.
///
/// A CLAUSE ITS OWN LOAD ELABORATED IS NOT TYPED AGAIN: a body its requirements were woven into
/// ([`body_was_woven`]), or one holding a value paired with its dictionary
/// ([`occ_holds_instance_pair`]). The sweep has no case for either form, and the clause as written
/// is not kept. It would select by the types it was asked at, so the load is refused where the
/// relation is filed by type now (user, 2026-12-05), and by every load after
/// ([`report_stale_fact_selections`]). Where it is not ([`Refiled::by_type`]), a goal on it is
/// matched against every head, whatever key it holds: the load stands. Stricter than one load at a
/// goal under `not`, `|` or a quantifier, which selects at every type in either: this does not tell
/// such a goal apart.
///
/// A fact writes no type, so a later fact of a bare relation files nothing again (060 §3).
///
/// Not a clause of this load, which this run types. Not a refused load's either: that load
/// reported it, and its corrected retry is not refused over it again
/// ([`KnowledgeBase::is_clause_of_a_refused_load`]).
///
/// A sealed load's clauses are not typed again: a later clause that changes how a sealed relation's
/// columns read is refused ([`clauses_that_change_a_sealed_relation`]), and so is one added to a
/// relation whose clauses a sealed goal chose among by type ([`Refiled::chosen_by_sealed`]).
pub(super) fn retype_readers_of_refiled_relations(kb: &mut KnowledgeBase, refiled: &[Refiled], loaded: &Loaded<'_>) {
    if refiled.is_empty() {
        return;
    }
    for rid in RuleBodies::SealedOnly.rules(kb) {
        if kb.is_fact(rid) || !refiled.iter().any(|r| r.chosen_by_sealed) {
            continue;
        }
        let read = relations_read(kb, rid);
        for r in refiled.iter().filter(|r| r.chosen_by_sealed && read.contains(&r.relation)) {
            refuse_elaborated_reader(kb, rid, r.relation, loaded);
        }
    }
    let carrier_reads = kb.register_pass(CARRIER_PROVIDER_DICTIONARY_PASS);
    for rid in RuleBodies::NotSealed.rules(kb) {
        if kb.is_fact(rid) || loaded.rules.contains(&rid.index()) {
            continue;
        }
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        let elaborated = body_was_woven(kb, rid, &body, carrier_reads)
            || body.iter().any(|n| occ_holds_instance_pair(kb, n));
        // A body with neither a marker nor an elaboration is typed again by the sweep as it is.
        if !elaborated && !body.iter().any(|n| occ_holds_goal_marker(kb, n)) {
            continue;
        }
        let read = relations_read(kb, rid);
        let read: Vec<&Refiled> = refiled.iter().filter(|r| read.contains(&r.relation)).collect();
        if read.is_empty() {
            continue;
        }
        if !elaborated {
            let unmarked = body_without_goal_markers(kb, &body);
            kb.set_rule_body_nodes(rid, unmarked);
            continue;
        }
        if kb.is_clause_of_a_refused_load(rid) {
            continue;
        }
        for r in read.into_iter().filter(|r| r.by_type) {
            refuse_elaborated_reader(kb, rid, r.relation, loaded);
        }
    }
}

/// The relations `rid`'s goals are on: a goal's in its citation marker, a bare goal's functor.
fn relations_read(kb: &KnowledgeBase, rid: RuleId) -> HashSet<Symbol> {
    goal_sites(kb, rid)
        .iter()
        .filter_map(|site| match goal_marker(kb, site) {
            Some(marker) => Some(marker.relation),
            None => match site.as_expr() {
                Some(Expr::Apply { functor, .. }) => Some(*functor),
                _ => None,
            },
        })
        .collect()
}

/// [`retype_readers_of_refiled_relations`]'s refusal: `reader`, a clause its own load elaborated,
/// selects `relation`'s facts, which this load files by other types. The message says it in the
/// author's words (user, 2026-12-05): a fact changes the types the facts are looked up by, and
/// the rule's body was built with its providers at its load — a weave of its requirements, or a
/// value passed with its provider. Recorded on the
/// knowledge base ([`KnowledgeBase::stale_fact_selections`]) and raised by
/// [`report_stale_fact_selections`]. Said at the first clause of this load that changes how the
/// relation's columns read on its own, else at the first clause of it this load wrote that has a
/// place. A column read apart is how the slots move, but not only how: a clause that widens a
/// column with no slot can be named before the one that opens a slot. The relation is the same.
fn refuse_elaborated_reader(
    kb: &mut KnowledgeBase,
    reader: RuleId,
    relation: Symbol,
    loaded: &Loaded<'_>,
) {
    let (later, earlier): (Vec<RuleId>, Vec<RuleId>) = kb
        .rules_by_functor_iter(relation)
        .partition(|rid| loaded.rules.contains(&rid.index()));
    let mut culprit = None;
    if let Some(before) = relation_columns_over(kb, &earlier, ColumnsOf::Goal) {
        for &rid in &later {
            let mut one = earlier.clone();
            one.push(rid);
            let changes = relation_columns_over(kb, &one, ColumnsOf::Goal)
                .is_some_and(|with| first_column_read_apart(kb, &before, &with).is_some());
            if changes {
                culprit = Some(rid);
                break;
            }
        }
    }
    let site = culprit
        .and_then(|rid| kb.rule_head_span(rid))
        .or_else(|| later.iter().find_map(|&rid| kb.rule_head_span(rid)));
    let name = kb.qualified_name_of(relation).to_string();
    let reader_name = match kb.rule_head_value(reader).head(kb).functor_sym() {
        Some(functor) => kb.qualified_name_of(functor).to_string(),
        None => unreachable!("a clause with a body is headed by its relation"),
    };
    let message = format!(
        "A rule or a fact for '{name}', whose rules write different types at a column, was \
         added. '{reader_name}' was loaded earlier, and which rules of '{name}' it calls was \
         chosen then (proposal 060 §4). Its body is not checked again. Load them in one call"
    );
    kb.note_stale_fact_selection(crate::kb::StaleFactSelection {
        reader,
        relation,
        message,
        site,
    });
}

/// Every refusal [`refuse_elaborated_reader`] recorded, this load's and an earlier one's: a
/// refused load does not unwind, so the knowledge base it left behind is refused again by every
/// later load.
pub(super) fn report_stale_fact_selections(
    kb: &KnowledgeBase,
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    for stale in kb.stale_fact_selections() {
        errors.push(TypeError::ChangesEarlierFactSelection {
            span: stale.site.map(|s| s.span),
            message: stale.message.clone(),
        });
        sources.push(stale.site.map(|s| s.source));
    }
}

/// Is `functor` the constructor of a sort whose type a fact key reads no parameter of?
fn is_entity_of_no_parameter(kb: &mut KnowledgeBase, functor: Symbol) -> bool {
    kb.is_entity_constructor(functor)
        && kb
            .sort_of_constructor(functor)
            .is_some_and(|sort| fact_key_params_of_sort(kb, sort).is_empty())
}

/// What a relation's facts are keyed by ([`file_fact_type_keys`]).
enum FactSlots {
    /// Not a parametrized relation of facts: no clause of it has a key.
    None,
    /// An entity's constructor, its sort's parameters the key reads
    /// ([`fact_key_params_of_sort`]).
    Entity(Vec<(Symbol, VarId)>),
}

/// Is `functor` an entity's constructor with a fact among its clauses? Each fact is of one type, its
/// value's, and a goal at a type selects it by that, whether or not a rule gives more values of the
/// entity: a rule's head is filed at the types that it writes, and at every type where it writes
/// none ([`entity_fact_parts`]).
fn entity_with_facts(kb: &KnowledgeBase, functor: Symbol) -> bool {
    kb.is_entity_constructor(functor) && kb.rules_by_functor_iter(functor).any(|rid| kb.is_fact(rid))
}

fn relation_fact_slots(kb: &mut KnowledgeBase, functor: Symbol) -> FactSlots {
    if !entity_with_facts(kb, functor) {
        return FactSlots::None;
    }
    let Some(sort) = kb.sort_of_constructor(functor) else {
        return FactSlots::None;
    };
    let params = fact_key_params_of_sort(kb, sort);
    if params.is_empty() {
        FactSlots::None
    } else {
        FactSlots::Entity(params)
    }
}

/// An entity fact's key: its type's argument at each parameter the key reads, read off the
/// value as the head writes it. A parameter its fields do not fix is open there (§8.17).
fn entity_fact_parts(kb: &mut KnowledgeBase, rid: RuleId, params: &[(Symbol, VarId)]) -> Vec<Value> {
    let written = kb.rule_type_bounds(rid).to_vec();
    entity_parts_at(kb, rid, params, &written)
}

/// [`entity_fact_parts`], the head's variables at `of_vars`, by their place in the clause's frame.
fn entity_parts_at(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    params: &[(Symbol, VarId)],
    of_vars: &[(u32, Value)],
) -> Vec<Value> {
    let head = kb.rule_head_value(rid).clone();
    // A clause's own variable is typed "not known" (`value_type_term`'s reflect placeholder):
    // open there, so a variable, and filed at every instance.
    let ty = written_value_type_term(kb, &Substitution::new(), &head);
    let ty = open_type_placeholders(kb, &ty);
    let ty = at_the_types_of_vars(kb, rid, &head, ty, of_vars);
    let mut parts: Vec<Value> = Vec::with_capacity(params.len());
    for (param, _) in params {
        let short = short_name_of(kb.local_name_of(*param)).to_owned();
        let part = match ty.named_field(kb, &short) {
            Some(item) => item.to_value(),
            None => Value::Var(Var::Global(kb.fresh_var(*param))),
        };
        parts.push(part);
    }
    parts
}

/// `ty`, the type of the entity that the head of clause `rid` builds, at what the types of the head's
/// variables say of it: `rule wrap(?x: Int64) :- …` gives a `Wrap[Int64]`, and so does `rule wrap(v:
/// some(?x)) :- ?x <=> 3` over `entity wrap(v: Option[E])`.
fn at_the_types_of_vars(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    head: &Value,
    ty: Value,
    bounds: &[(u32, Value)],
) -> Value {
    let sort = head.head(kb).functor_sym().and_then(|f| kb.sort_of_constructor(f));
    let (Some(sort), false) = (sort, bounds.is_empty()) else { return ty };
    let constructor = head.head(kb).functor_sym().expect("its sort was read from it");
    let fields = kb.entity_field_types(constructor).map(|f| f.to_vec()).unwrap_or_default();
    let own = Value::term(own_application(kb, sort));
    let mut inst = ParamInstantiation::new();
    let (own, _) = instantiate_declared_type(kb, &own, &mut inst);
    let name = kb.intern("t");
    let frame = kb.fresh_rule_frame(rid, name);
    let mut subst = Substitution::new();
    if !unify_types(kb, &mut subst, &own, &ty) {
        return ty;
    }
    for (slot, _, d) in rule_head_var_slots(kb, rid) {
        let Some((_, bound)) = bounds.iter().find(|(b, _)| *b == d) else { continue };
        let field = match slot {
            SlotKey::Pos(i) => fields.get(i),
            SlotKey::Named(k) => fields.iter().find(|(f, _)| kb.local_name_of(*f) == kb.local_name_of(k)),
        };
        let Some((_, field)) = field.cloned() else { continue };
        let (field, _) = instantiate_declared_type(kb, &field, &mut inst);
        let bound = crate::kb::node_occurrence::open_value_type(kb, bound, &frame).0;
        let mut trial = subst.clone();
        if unify_types(kb, &mut trial, &field, &bound) && !trial.is_contradiction() {
            subst = trial;
        }
    }
    // An argument that is no variable: as the clause types it, its variables at their types.
    let args: Vec<(SlotKey, TermId)> = match kb.fact_head_term(rid).map(|t| kb.get_term(t)) {
        Some(Term::Fn { pos_args, named_args, .. }) => {
            let pos = pos_args.iter().enumerate().map(|(i, a)| (SlotKey::Pos(i), *a));
            pos.chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), *a))).collect()
        }
        _ => Vec::new(),
    };
    for (slot, arg) in args {
        if matches!(kb.get_term(arg), Term::Var(_)) || debruijn_vars(kb, arg).is_empty() {
            continue;
        }
        let field = match slot {
            SlotKey::Pos(i) => fields.get(i),
            SlotKey::Named(k) => fields.iter().find(|(f, _)| kb.local_name_of(*f) == kb.local_name_of(k)),
        };
        let Some((_, field)) = field.cloned() else { continue };
        let (field, _) = instantiate_declared_type(kb, &field, &mut inst);
        let mut st = ClauseConstraints::new();
        st.subst = subst.clone();
        for (d, bound) in bounds {
            st.var_types.insert(*d, crate::kb::node_occurrence::open_value_type(kb, bound, &frame).0);
        }
        collect_term_type_constraints(kb, arg, Some(&field), &mut st);
        if !st.subst.is_contradiction() && st.found.is_empty() {
            subst = st.subst;
        }
    }
    walk_type_deep_value(kb, &subst, &own)
}

/// File the rule `rid`, once it is typed, at the type of the entity that its head builds, where the
/// entity has facts: `rule wrap(v: ?x) :- ?x <=> 7` gives a `Wrap[Int64]`, and no answer to a goal at
/// `Wrap[String]`.
pub(super) fn file_entity_rule(kb: &mut KnowledgeBase, rid: RuleId, var_types: &HashMap<u32, Value>) {
    let Some(functor) = kb.rule_head_value(rid).head(kb).functor_sym() else { return };
    if kb.is_fact(rid) || !entity_with_facts(kb, functor) {
        return;
    }
    let slots = relation_fact_slots(kb, functor);
    if let FactSlots::Entity(params) = &slots {
        let found: Vec<(u32, Value)> = var_types.iter().map(|(d, ty)| (*d, ty.clone())).collect();
        let parts = entity_parts_at(kb, rid, params, &found);
        let types = fact_head_types(kb, rid, &slots, &parts);
        kb.file_head_types(rid, Some(types));
    }
}

/// The types in the head of the fact `rid`, its relation's open slots at `parts`
/// ([`fact_column_types`], [`stored_head_types`]).
fn fact_head_types(kb: &mut KnowledgeBase, rid: RuleId, relation: &FactSlots, parts: &[Value]) -> TermId {
    let columns = fact_column_types(kb, rid, relation, parts, KeySide::Fact);
    stored_head_types(kb, &columns, &[])
}

/// `HeadTypes(columns…)` as a stored head holds it: a variable of `frame`, the clause's own opened,
/// is the De Bruijn variable at its place, and any other the KB's `?`
/// ([`KnowledgeBase::untyped_column`]), in the order they first stand. So it is one term for one
/// list of types, and a head filed again at the same types is left where it is.
pub(super) fn stored_head_types(kb: &mut KnowledgeBase, columns: &[Value], frame: &[VarId]) -> TermId {
    let parts = columns;
    // Each function type as a key spells one ([`key_type_unnamed`]), before the variables are
    // numbered: a positional parameter list's wildcards are variables, numbered with the rest.
    let parts: Vec<Value> = parts
        .iter()
        .map(|part| {
            let term = crate::kb::node_occurrence::value_to_term(kb, part).expect("a fact's type has a term");
            Value::term(key_type_unnamed(kb, term, KeySide::Fact))
        })
        .collect();
    let parts = &parts[..];
    let mut vars: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for part in parts {
        crate::kb::node_occurrence::collect_value_type(kb, part, &mut vars, &mut seen);
    }
    let mut sigma = Substitution::new();
    let mut untyped = 0;
    for v in &vars {
        let closed = match frame.iter().position(|f| f.raw() == v.raw()) {
            Some(d) => kb.alloc(Term::Var(Var::DeBruijn(d as u32))),
            None => {
                untyped += 1;
                kb.untyped_column(untyped - 1)
            }
        };
        sigma.bind_term(kb, *v, closed);
    }
    let types: Vec<TermId> = parts
        .iter()
        .map(|part| {
            let closed = walk_type_deep_value(kb, &sigma, part);
            crate::kb::node_occurrence::value_to_term(kb, &closed).expect("a column's type has a term")
        })
        .collect();
    kb.head_types_term(&types)
}

/// 077 S3.4 (default 3 of the S3 design) — THE TYPE A `SortDomain` DICTIONARY NAMES, as a goal's
/// type key reads it when the goal runs: its provider's carrier type, each parameter a condition
/// covers at the type its sub-dictionary names, and each other parameter the wildcard
/// (`__any_type`, [`FACT_KEY_ANY`]): the selection is partial there, and the column's check keeps
/// the rest out. A dictionary whose provider has no `SortDomain` entry — an absence's — names no
/// type the key reads: the wildcard. A tuple's names its components, as at load.
///
/// 077 S3b.6c — a tuple's was the wildcard too, and a clause that types no column at the tuple
/// checks nothing after the key. MEASURED before (2026-12-20): over `fact pholder(h: (1, 2))`,
/// `(1, "x")`, `(a: 1, b: 2)` and `5`, `rule goR[A](?t) :- SortDomain[T = A], P[T =
/// A].pholder(h: ?t)` answered all four at `goR[A = (Int64, Int64)](?t)`, and `P[T = (Int64,
/// Int64)].pholder(h: ?t)`, written so, answers `(1, 2)`. With function types read
/// ([`key_type_unnamed`]), `goR[A = (Int64, Int64) -> Int64](?t)` answered `inc(x: Int64)` too.
pub(crate) fn sort_domain_dictionary_type(
    kb: &mut KnowledgeBase,
    dict: &crate::eval::dictionary::Dictionary,
) -> TermId {
    // A typed column's dictionary is its type's `SortDomain` one (proposal 077.1).
    dictionary_named_type(kb, dict, crate::kb::fill_derive::DomainMember::Check, DictionaryReading::FactKey, &mut fact_key_any)
}

/// 077 S3.5 (060.1 §9 item 5) — THE TYPE A CLAUSE'S TYPE VARIABLE IS AT, read off the `SortDomain`
/// dictionary its citation passed for it: the type the dictionary names, as
/// [`sort_domain_dictionary_type`] reads it, a tuple's components named too, and each part the
/// dictionary names no type for a de Bruijn variable, numbered from 0 in the order met. Returns
/// the term and how many such variables it holds; the resolver opens each to a fresh variable
/// ([`crate::kb::KnowledgeBase::substitute_vars_transient`]), so nothing is interned per clause
/// opened. An absence (060.1 §8.20) names nothing: the whole is variable 0.
pub(crate) fn sort_domain_dictionary_carrier_type(
    kb: &mut KnowledgeBase,
    dict: &crate::eval::dictionary::Dictionary,
    // The spec `dict` is of: that of the read it was passed for (proposal 077.1).
    member: crate::kb::fill_derive::DomainMember,
) -> (TermId, u32) {
    let mut open = 0u32;
    let ty = dictionary_named_type(kb, dict, member, DictionaryReading::Carrier, &mut |kb| {
        let v = kb.alloc(Term::Var(Var::DeBruijn(open)));
        open += 1;
        v
    });
    (ty, open)
}

/// What [`dictionary_named_type`] reads a dictionary as.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DictionaryReading {
    /// A goal's type key ([`sort_domain_dictionary_type`]).
    FactKey,
    /// The type a clause's type variable is at ([`sort_domain_dictionary_carrier_type`]).
    Carrier,
}

/// The walk of [`sort_domain_dictionary_type`] and [`sort_domain_dictionary_carrier_type`]: each
/// part the dictionary names no type for is `unnamed`'s. A tuple's dictionary names its
/// components: the tuple's `SortDomain` dictionary bundles its components' under their labels
/// (`typing::rules::domain_dictionary_over`).
fn dictionary_named_type(
    kb: &mut KnowledgeBase,
    dict: &crate::eval::dictionary::Dictionary,
    // Proposal 077.1 — which spec `dict` is a dictionary of: its conditions start where that
    // spec's layout places them, and each is a dictionary of the spec the layout names for it.
    member: crate::kb::fill_derive::DomainMember,
    reading: DictionaryReading,
    unnamed: &mut dyn FnMut(&mut KnowledgeBase) -> TermId,
) -> TermId {
    let carrier = dict.impl_sort();
    if kb.named_tuple_sort().map(|t| kb.canonical_sort_sym(t)) == Some(kb.canonical_sort_sym(carrier)) {
        if let Some(parts) = tuple_component_dictionaries(dict) {
            let mut fields: Vec<(Symbol, TermId)> = Vec::with_capacity(parts.len());
            for (label, sub) in parts {
                fields.push((label, dictionary_named_type(kb, &sub, member, reading, unnamed)));
            }
            return kb.make_named_tuple_type(&fields);
        }
    }
    // 077 S3b.6b++ — a closed effect row's provider holds one provider per effect, under the
    // row's head (`typing::relation::sort_domain_route`).
    if effects_rows_sym(kb) == Some(carrier) {
        let chain_slots = domain_spec_half(kb, member);
        let mut labels: Vec<TermId> = Vec::with_capacity(dict.arity());
        for k in chain_slots..dict.arity() {
            let sub = dict.sub(k).expect("a sub below the arity");
            labels.push(dictionary_named_type(kb, &sub, member, reading, unnamed));
        }
        return kb.build_canonical_effects_rows(&labels);
    }
    let Some(entry) = crate::kb::fill_derive::domain_layout(kb, carrier, member) else {
        return unnamed(kb);
    };
    let base = kb.make_sort_ref(carrier);
    // 077 S3b.6b++ (decided with the user 2026-12-15, "Check at load") — a sort checked only at
    // load holds no provider at its parameters (`SearchAnswer::TyperOnly`). A
    // clause's type variable reads it as the bare sort: at run time a part of that sort holds
    // whatever its parameters, in every conformance check. MEASURED before: read as `Marker[T = ?t]`, the column's conformance refused
    // `mi` at `Wrap[T = (Marker[T = Int64]) -> Int64].el(mi)`, since the subtype relation binds
    // no variable at an invariant parameter, while `check` at the same type held. A fact key
    // keeps the wildcard there, which selects every parameter too.
    // A sort whose `fill` gives no value holds none either (`SearchAnswer::NoValue`).
    if reading == DictionaryReading::Carrier
        && (crate::kb::fill_derive::is_typer_only_sort(kb, carrier)
            || crate::kb::fill_derive::fill_of_no_value(kb, carrier))
    {
        return base;
    }
    let binders = sort_domain_binder_slots(kb, carrier, member);
    let mut bindings: Vec<(Symbol, TermId)> = Vec::with_capacity(entry.params.len());
    for (j, param) in entry.params.iter().enumerate() {
        let at = entry.conditions.iter().position(|&c| c == j);
        let sub = at.and_then(|k| dict.sub(entry.sub_offset + k));
        let sub_member = at.map_or(member, |k| entry.condition_members[k]);
        let ty = match sub {
            // 077 S3b.6b++ — a parameter the type leaves unwritten stays unwritten; a value's
            // one-value provider names the value.
            Some(sub) if kb.is_type_value_unwritten(sub.impl_sort()) => continue,
            Some(sub) if kb.is_one_value_provider(sub.impl_sort()) => match sub.at() {
                Some(value) => value,
                None => unnamed(kb),
            },
            Some(sub) => dictionary_named_type(kb, &sub, sub_member, reading, unnamed),
            // A named requirement's parameter is read off its slot, below.
            None if binders.iter().any(|(key, _, _)| *key == param.key) => continue,
            None => unnamed(kb),
        };
        bindings.push((param.key, ty));
    }
    // 077 S3b.6b++ — a named requirement's slot holds the provider its binder names: `SortedSet`'s
    // `O` is the sort whose provider it is (`relation::named_requirement_route`).
    for (key, slot, _) in binders {
        let ty = match dict.sub(slot) {
            Some(sub) if kb.is_type_value_unwritten(sub.impl_sort()) => continue,
            Some(sub) if kb.type_param_syms_of(sub.impl_sort()).is_empty() => kb.make_sort_ref(sub.impl_sort()),
            _ => unnamed(kb),
        };
        bindings.push((key, ty));
    }
    if bindings.is_empty() {
        return base;
    }
    kb.make_parameterized_type(base, &bindings)
}

/// The components of a tuple's `SortDomain` or `SortDomainFill` dictionary, each with its label:
/// the dictionary's own, or, where it holds its spec's chain first, those of the labelled
/// dictionary after it (`relation::tuple_domain_dictionary_term`). `None` where the labels and
/// the sub-dictionaries do not pair up.
pub(crate) fn tuple_component_dictionaries(
    dict: &crate::eval::dictionary::Dictionary,
) -> Option<Vec<(Symbol, crate::eval::dictionary::Dictionary)>> {
    let Some(labels) = dict.labels() else {
        let components = dict.sub(dict.arity().checked_sub(1)?)?;
        return components.labels().is_some().then(|| tuple_component_dictionaries(&components))?;
    };
    if labels.len() != dict.arity() {
        return None;
    }
    labels
        .into_iter()
        .enumerate()
        .map(|(k, label)| Some((label, dict.sub(k)?)))
        .collect()
}
