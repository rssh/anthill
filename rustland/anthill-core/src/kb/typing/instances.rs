//! Proposal 073 §2 — a value of an abstract type is an instance of its sort.
//!
//! A sort that receives on itself is its own carrier (kernel-language §8.1): `List provides
//! Stream`, and a `List` is a `Stream`. A value typed at such a sort, when the sort has no
//! constructors of its own (`Stream`, `FiniteStream`, a user's `Mergeable`), is some
//! provider's value, and it is an instance: the pair of the provider's dictionary, fixed where
//! the provider was known, and the provider's value (`anthill.realization.runtime.Instance`).
//! Nothing at run time reads the value to find the dictionary.
//!
//! The pair is made where a value of a known sort is used at the abstract type — an argument,
//! a result, a field, an element — and taken apart where a call on it enters the member its
//! dictionary names. Which values are pairs is decided by the static type alone: a value typed
//! at the abstract sort is one, a value typed at a provider is not.

use super::*;

/// What a value becomes where it is used (073 §2, §6.4). Stamped by the typer on the node
/// whose value it converts, and on a member reached through a dictionary for the member's
/// result; applied by eval.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InstanceConversion {
    /// Pair the value with the dictionary `dict` evaluates to where the conversion runs — a
    /// `Dictionary(…)` construction, or a `var_ref` forward of the frame's own slot.
    Pack { dict: TermId },
    /// Pair the value with the dictionary of the instance the call was made on — a member's
    /// result typed `Self` at a call on an instance (`Mergeable.merge(x, y)` answers a
    /// `Mergeable`, `Bag.merge` a `Bag`).
    PackAtReceiver,
    /// An entity of `sort` whose fields typed at a parameter of the sort are converted by
    /// that parameter's conversion (`Option[T = List]` used at `Option[T = Stream]`), at any
    /// depth of the sort's own recursion (`List`'s `tail`): for each constructor, the fields
    /// converted and how. A constructor not listed converts nothing (`none`, `nil`).
    Fields {
        sort: Symbol,
        ctors: Vec<(Symbol, Vec<(Symbol, FieldConversion)>)>,
    },
    /// A tuple whose components are converted, each under its label (`_1`, … for a positional
    /// one): `(a: Box, b: Int64)` used at `(a: Describe, b: Int64)`.
    Tuple {
        components: Vec<(Symbol, InstanceConversion)>,
    },
    /// A function whose result is converted: `Car.mk`'s `(xs: List) -> Carrier` used at the
    /// spec's `(xs: List) -> Base` answers a `Base` instance where it is applied.
    Function { result: Box<InstanceConversion> },
    /// A `Dictionary.instance[S]()` call (proposal 074 §2) is the dictionary of `S`: the node
    /// is not reduced as a call, and its value is the dictionary `dict` evaluates to — a
    /// construction built at load, or a forward of the frame's own slot
    /// ([`dictionary_instance_call`]).
    BuiltDictionary { dict: TermId },
    /// A value of a sort that requires a sort with a dictionary, used where that sort's provider
    /// is expected (proposal 074 stage 3, decided with the user 2026-11-24): `requires` is
    /// subtyping and a demand at once, so the position holds the provider the demand found at
    /// load, the dictionary `dict` evaluates to. The value is evaluated, its effects kept, and is
    /// not what the position holds: `probe(circle(r: 1))` over `enum Shape requires Desc[T =
    /// Int64]` hands `probe` IntDesc.
    ToProvider { dict: TermId },
}

/// Is `sort` an abstract sort whose values are instances (073 §2): it receives on itself
/// ([`spec_is_self_representing`]) and has no constructors of its own — `Stream`,
/// `FiniteStream`, a user's `Mergeable`, and a spec whose members are all defaults its
/// carriers may override. A user's
/// own sort is one before any provider of it is in sight: a later load may add one, and a body
/// typed once before it (a sealed load's) must already treat the sort's values as instances. A
/// library sort no one provides is the host's (`Function`, `Set`;
/// [`spec_warrants_abstract_check`]). A sort
/// that receives on a parameter (`Iterable`'s `C`, `Additive`'s `T`) is not one: its providers'
/// values are not its values (kernel-language §8.2). Nor is a sort whose values the host
/// represents ([`host_represents`]: `LogicalStream`, whose values are the host's stream handles,
/// though `Relation` provides it). Memoized on the knowledge base; eval asks it where it pairs a value.
pub fn is_abstract_carrier_sort(kb: &KnowledgeBase, sort: Symbol) -> bool {
    let canon = kb.canonical_sort_sym(sort);
    if let Some(&cached) = kb.abstract_carrier_cache.borrow().get(&canon) {
        return cached;
    }
    let answer = spec_warrants_abstract_check(kb, canon)
        && !kb.sort_has_constructors(canon)
        && receives_on_itself(kb, canon)
        && !host_represents(kb, canon);
    kb.abstract_carrier_cache.borrow_mut().insert(canon, answer);
    answer
}

/// Does `sort` receive on itself — an operation of its own takes one ([`spec_is_self_representing`]),
/// or it provides, for its carriers, a sort that does and has no constructors (`Mid` with no
/// operation of its own, `provides Strm[T = T]`: a `Mid` is a `Strm`)?
fn receives_on_itself(kb: &KnowledgeBase, sort: Symbol) -> bool {
    if spec_is_self_representing(kb, sort) {
        return true;
    }
    provides_rows_of_provider(kb, sort).any(|row| {
        !same_sort_canonical(kb, row.spec_base, sort)
            && spec_is_self_representing(kb, row.spec_base)
            && !kb.sort_has_constructors(row.spec_base)
    })
}

/// Does the host represent the values of `sort`: does it implement an operation receiving one
/// (`LogicalStream.splitFirst`, over the host's stream handles)?
fn host_represents(kb: &KnowledgeBase, sort: Symbol) -> bool {
    crate::kb::op_requirements::operations_of_sort(kb, sort)
        .iter()
        .any(|&op| {
            host_implements(kb, op)
                && lookup_operation_info_full(kb, op)
                    .and_then(|info| self_receiver_param_index(kb, &info.params, sort))
                    .is_some()
        })
}

/// The goal a provision `provider provides spec[C = Self]` answers with at the carrier the goal
/// writes for `spec`'s carrier column, where `provider` is a sort with abstract values
/// ([`is_abstract_carrier_sort`]) and that carrier is a concrete sort providing it (073 §2):
/// `Stream provides Iterable[C = Self]` asked at `Iterable[C = List[T = Int64], …]` is
/// `Stream[T = Int64, E = …]` at `List`. The instance of `spec` there is that carrier's
/// instance of `provider`: `Stream`'s default bodies, reached as `Iterable`'s members, run
/// at it, and the carrier's own member answers where it writes one. `None` for any other
/// candidate, and at a carrier that is itself abstract (`Iterable[C = Stream]`), whose values
/// are instances already.
///
/// `None` too where `provider` provides `spec` at one of its own parameters, and not for its
/// carriers ([`provides_for_its_carriers`]). `Mid provides Sp2[T = T]`, where `Mid` writes
/// `name(x: T)`, answers `Sp2[T = V]` with `Mid`'s dictionary at `T = V`, as any provision does
/// (where `Mid` writes no member of `Sp2`, the provision is a conversion, and no candidate).
/// The instance of `Mid` at `V` is `V`'s `Mid[T = Int64]`, and it was the answer: a dictionary
/// of `Sp2` from
/// `V` laid out as `Mid`'s, where one that `V`'s own `Sp2[T = Int64]` answers is laid out as
/// `Sp2`'s. Each such pair is laid out one way ([`dict_layout`]), so the two could not both be.
pub(super) fn carrier_own_instance_goal(
    kb: &mut KnowledgeBase,
    goal: &SortGoal,
    provider: Symbol,
    impl_subst: &[(Symbol, Value)],
) -> Option<SortGoal> {
    if same_sort_canonical(kb, provider, goal.spec_sort)
        || !is_abstract_carrier_sort(kb, provider)
        || !provides_for_its_carriers(kb, provider, goal.spec_sort)
    {
        return None;
    }
    // The carrier the goal is asked at: a self-receiver spec's own (`Walk` at `Deep`), else the
    // value of the spec's carrier parameter (`Iterable[C = List]`).
    let (head, args) = match &goal.carrier {
        Some(c) => (kb.canonical_sort_sym(c.sort), c.args.clone()),
        None => {
            let column = spec_carrier_param_or_sole(kb, goal.spec_sort)?;
            let carrier_ty = goal_binding_value(kb, goal, column)?.clone();
            let head = sort_functor_of_view(kb, &carrier_ty)?;
            let head = kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head));
            (head, receiver_type_args(kb, &carrier_ty))
        }
    };
    if same_sort_canonical(kb, head, provider)
        || is_sort_param_symbol(kb, head)
        || !kb.has_kind(head, crate::kb::SymbolKind::Sort)
        || is_abstract_carrier_sort(kb, head)
        || !sort_provides(kb, head, provider)
    {
        return None;
    }
    let provider_qn = kb.qualified_name_of(provider).to_string();
    // The provider's parameters as the carrier's own provision says them at the carrier's
    // type (`List provides Stream[T = T, E = {}]` at `List[T = Int64]`), else as the candidate
    // matched them.
    let mut visited: SmallVec<[Symbol; 4]> = SmallVec::new();
    let through = bindings_through_provisions(kb, head, provider, &args, &mut visited);
    let own: Vec<Symbol> = kb.type_param_syms_of(provider).to_vec();
    let raw: Vec<(Symbol, Value)> = match through {
        Some(bindings) => bindings.into_iter().collect(),
        None => impl_subst
            .iter()
            .filter(|(p, _)| own.contains(p))
            .cloned()
            .collect(),
    };
    let bindings: SmallVec<[(Symbol, Value); 2]> = raw
        .into_iter()
        .map(|(p, v)| {
            let short = kb.local_name_of(p).to_owned();
            (spec_param_key(kb, &provider_qn, &short, p), v)
        })
        .collect();
    Some(SortGoal {
        spec_sort: provider,
        bindings,
        carrier: Some(GoalCarrier { sort: head, args, at_slot: false }),
        left_open: SmallVec::new(),
    })
}

/// The sort with abstract values through whose provision for its carriers `provider` reaches
/// `spec` (`Mid` for `Box` at `Top`, over `Box provides Mid` and `Mid provides Top[C = Self]`),
/// where `provider` provides `spec` by no provision of its own. `None` otherwise.
///
/// A provision the loader derived for `provider` is its own unless it is a sort's provision for
/// its carriers read at it ([`read_at_the_carrier`]), and so is the one the resolver answers
/// with: `V provides Sp2[T = Int64]`, derived from `V provides Mid[T = Int64]` and `Mid provides
/// Sp2[T = T]`. Counted as `Mid`'s, a dictionary of `Sp2` from `V` was predicted laid out as
/// `Mid`'s, one slot, where the resolver built `Sp2`'s, none, and the load panicked at the WI-866
/// check (since 3999aab91; `docs/measurements/077-s3b/wi866/`).
///
/// The sort found on the way is asked only whether it reaches `spec`, not whether it provides
/// it for its carriers. That is enough while `provider` has no provision of `spec`: the
/// resolver then builds no dictionary of `spec` from `provider` but through such a sort.
///
/// A DOMAIN IS ITS SORT'S OWN (kernel-language §5.3, "A sort has one domain"): `Stream provides
/// SortDomainFill[Stream[…]]` says nothing of `List`, whose `SortDomainFill` is made from its
/// own constructors and stored as no row ([`domain_made_at_the_call`]).
pub(super) fn spec_reached_through_abstract_provision(
    kb: &KnowledgeBase,
    spec: Symbol,
    provider: Symbol,
) -> Option<Symbol> {
    if same_sort_canonical(kb, spec, provider)
        || is_domain_spec(kb, spec)
        || provides_rows_of_provider(kb, provider).any(|row| {
            same_sort_canonical(kb, row.spec_base, spec) && !read_at_the_carrier(kb, &row)
        })
    {
        return None;
    }
    provides_rows_of_provider(kb, provider)
        .map(|row| row.spec_base)
        .find(|&a| {
            !same_sort_canonical(kb, a, spec)
                && is_abstract_carrier_sort(kb, a)
                && sort_provides(kb, a, spec)
        })
}

/// Proposal 073 §2 — does the sort with abstract values `sort` provide `spec` FOR ITS CARRIERS:
/// is a carrier's instance of `spec` the carrier's own instance of `sort`? It is where `spec`
/// receives on itself (`FiniteStream provides Stream[T = T, E = E]`: a `FiniteStream` is a
/// `Stream`), or where the provision binds `spec`'s carrier to `sort` (`Mid provides Top[C =
/// Self]`). A provision at one of `sort`'s own parameters is not one (`Mid provides Sp2[T = T]`,
/// with `Sp2.name(x: T)`). It says what `Sp2` is at `Mid`'s `T`. A carrier of `Mid` has its own
/// provision of `Sp2`, at its own `T`: `V provides Sp2[T = Int64]`, which the loader derives
/// from `V provides Mid[T = Int64]`. And `Mid`'s instance at `V` is no answer to `Sp2[T = V]`.
pub(super) fn provides_for_its_carriers(kb: &KnowledgeBase, sort: Symbol, spec: Symbol) -> bool {
    let spec = kb.canonical_sort_sym(spec);
    if spec_is_self_representing(kb, spec) {
        return true;
    }
    let Some(carrier) = spec_carrier_param_or_sole(kb, spec) else {
        return false;
    };
    let carrier = kb.local_name_of(carrier);
    provides_rows_of_provider(kb, sort).any(|row| {
        same_sort_canonical(kb, row.spec_base, spec)
            && row.bindings(kb).iter().any(|(param, bound)| {
                kb.local_name_of(*param) == carrier && composed_self_reference(kb, sort, bound)
            })
    })
}

/// Is `row`, a provision of a carrier, one the loader derived from a provision a sort with
/// abstract values makes for its carriers ([`provides_for_its_carriers`])? Then it is that
/// sort's provision read at the carrier, and none of the carrier's own: `Rewrap provides
/// Stream`, derived from `Rewrap provides FiniteStream`, is answered by `Rewrap`'s instance of
/// `FiniteStream`. A row derived through any other provision is the carrier's own, and the
/// resolver answers with it as with a written one (`V provides Sp2[T = Int64]`).
pub(super) fn read_at_the_carrier(kb: &KnowledgeBase, row: &ProvidesRow) -> bool {
    kb.derived_provision_origin_of(row.rid).is_some_and(|origin| {
        is_abstract_carrier_sort(kb, origin) && provides_for_its_carriers(kb, origin, row.spec_base)
    })
}

/// How one field of a constructor is converted inside [`InstanceConversion::Fields`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldConversion {
    /// A field typed at the sort's parameter: that parameter's conversion.
    Param(Box<InstanceConversion>),
    /// A field typed at the sort itself at its own parameters (`List`'s `tail`): the whole
    /// conversion again.
    Recur,
}

/// The conversion of a value of type `actual` used at type `expected` (073 §2): a pair where a
/// value of another sort meets an abstract sort, a constructor's fields where the two types are
/// one sort whose parameters differ that way (`Option[T = Pair[A, B = List]]` at `Option[T =
/// Pair[A, B = Stream]]`), and `None` where the value is used as it is. `receiver` is the sort
/// of the instance a call was made on, whose values typed `Self` are paired with that instance
/// ([`InstanceConversion::PackAtReceiver`]); `None` outside a member's result.
///
/// An `Err` names a type the value cannot be converted at: a field whose type uses a converted
/// parameter other than as itself, or a dictionary no provision answers.
pub(crate) fn conversion_between(
    kb: &mut KnowledgeBase,
    actual: &Value,
    expected: &Value,
    receiver: Option<Symbol>,
    scope: &DictChain,
    rigids: &[(VarId, TermId)],
) -> Result<Option<InstanceConversion>, String> {
    // A function: its result converted where it is applied. A parameter it would have to
    // take converted is refused, not dropped.
    if let (Some((act_param, act_result, _)), Some((exp_param, exp_result, _))) =
        (arrow_parts(kb, actual), arrow_parts(kb, expected))
    {
        if let (Some(a), Some(e)) = (&act_param, &exp_param) {
            if conversion_between(kb, e, a, None, scope, rigids)?.is_some() {
                return Err(format!(
                    "a function taking `{}` used where one taking `{}` is wanted: its argument \
                     would have to be converted where it is applied",
                    type_display_name_value(kb, a),
                    type_display_name_value(kb, e),
                ));
            }
        }
        return Ok(
            conversion_between(kb, &act_result, &exp_result, receiver, scope, rigids)?.map(
                |result| InstanceConversion::Function {
                    result: Box::new(result),
                },
            ),
        );
    }
    let (exp_fields, act_fields) = (
        named_tuple_fields(kb, expected),
        named_tuple_fields(kb, actual),
    );
    if !exp_fields.is_empty() && !act_fields.is_empty() {
        let mut components: Vec<(Symbol, InstanceConversion)> = Vec::new();
        for (i, (label, ety)) in exp_fields.iter().enumerate() {
            let name = kb.local_name_of(*label).to_owned();
            let at = act_fields
                .iter()
                .find(|(l, _)| kb.local_name_of(*l) == name)
                .or_else(|| {
                    crate::intern::positional_label_index(&name).and_then(|_| act_fields.get(i))
                })
                .map(|(l, t)| (*l, t.clone()));
            let Some((act_label, aty)) = at else {
                continue;
            };
            if let Some(c) = conversion_between(kb, &aty, ety, receiver, scope, rigids)? {
                components.push((act_label, c));
            }
        }
        return Ok((!components.is_empty()).then_some(InstanceConversion::Tuple { components }));
    }
    let (Some(exp_head), Some(act_head)) = (
        sort_functor_of_view(kb, expected),
        sort_functor_of_view(kb, actual),
    ) else {
        return Ok(None);
    };
    let exp_head = kb.canonical_sort_sym(kb.type_arg_owner(exp_head).unwrap_or(exp_head));
    let act_head = kb.canonical_sort_sym(kb.type_arg_owner(act_head).unwrap_or(act_head));
    // A value of a sort that refines a sort with a dictionary — `enum Shape requires Desc[T =
    // Int64]` — used where that sort's provider is expected: the provider its `requires` finds at
    // load (decided with the user 2026-11-24). A dictionary of a refining sort is compatible as
    // it is, and is not converted.
    if exp_head != act_head
        && takes_a_provider(kb, exp_head)
        && kb.has_kind(act_head, crate::kb::SymbolKind::Sort)
        && sort_class(kb, act_head) != SortClass::Dictionary
        && sort_refines(kb, act_head, exp_head)
    {
        let shown = type_display_name_value(kb, expected);
        let keyed = keyed_bindings_of(kb, exp_head, expected).ok_or_else(|| {
            format!(
                "a `{}` used where the provider of `{shown}` is expected, which leaves a parameter \
                 open: no provider is chosen at an open type",
                kb.qualified_name_of(act_head)
            )
        })?;
        let dict = build_spec_dictionary_in(kb, scope, rigids, exp_head, keyed, None).map_err(|why| {
            format!(
                "a `{}` used where the provider of `{shown}` is expected: its `requires` finds \
                 none — {why}",
                kb.qualified_name_of(act_head)
            )
        })?;
        return Ok(Some(InstanceConversion::ToProvider { dict }));
    }
    if is_abstract_carrier_sort(kb, exp_head) {
        if exp_head == act_head {
            return Ok(None);
        }
        if receiver.is_some_and(|r| kb.canonical_sort_sym(r) == act_head) {
            return Ok(Some(InstanceConversion::PackAtReceiver));
        }
        // A type parameter, or a type that names no sort, is used as it is.
        if !kb.has_kind(act_head, crate::kb::SymbolKind::Sort) || is_sort_param_symbol(kb, act_head)
        {
            return Ok(None);
        }
        let available: Vec<RequiresEntry> = scope.entries().to_vec();
        let dict = dictionary_at_in_scope(
            kb, exp_head, act_head, actual, expected, &available, scope, rigids,
        )?;
        return Ok(Some(InstanceConversion::Pack { dict }));
    }
    if exp_head != act_head || !kb.sort_has_constructors(exp_head) {
        return Ok(None);
    }
    let (Some((_, act_args)), Some((_, exp_args))) = (
        parametric_view_parts(kb, actual),
        parametric_view_parts(kb, expected),
    ) else {
        return Ok(None);
    };
    let params: Vec<Symbol> = kb.type_param_syms_of(exp_head).to_vec();
    let mut per_param: Vec<(Symbol, InstanceConversion)> = Vec::new();
    for (index, &param) in params.iter().enumerate() {
        let (Some(a), Some(e)) = (
            type_arg_of(kb, &act_args, param, index),
            type_arg_of(kb, &exp_args, param, index),
        ) else {
            continue;
        };
        if let Some(c) = conversion_between(kb, &a, &e, receiver, scope, rigids)? {
            per_param.push((param, c));
        }
    }
    if per_param.is_empty() {
        return Ok(None);
    }
    let param_vars: Vec<(Symbol, VarId)> = sort_type_params_as_pairs(kb, exp_head)
        .iter()
        .filter_map(|(p, t)| Some((*p, declared_type_param_vid(kb, &Value::term(*t))?)))
        .collect();
    let mut ctors: Vec<(Symbol, Vec<(Symbol, FieldConversion)>)> = Vec::new();
    for ctor in kb.constructors_of_sort(exp_head) {
        let Some(fields) = kb.entity_field_types(ctor).map(|f| f.to_vec()) else {
            continue;
        };
        let mut converted: Vec<(Symbol, FieldConversion)> = Vec::new();
        for (field, fty) in fields {
            match field_shape(kb, exp_head, &fty) {
                FieldShape::Param { param, .. } => {
                    if let Some((_, c)) = per_param.iter().find(|(p, _)| *p == param) {
                        converted.push((field, FieldConversion::Param(Box::new(c.clone()))));
                    }
                    continue;
                }
                // The sort at its own parameters (`List`'s `tail`): the whole conversion.
                FieldShape::Own => {
                    converted.push((field, FieldConversion::Recur));
                    continue;
                }
                FieldShape::Other => {}
            }
            let mentions = per_param.iter().any(|(p, _)| {
                type_mentions_var(
                    kb,
                    &fty,
                    param_vars.iter().find(|(q, _)| q == p).map(|(_, v)| *v),
                )
            });
            if mentions {
                return Err(format!(
                    "field `{}` of `{}` holds `{}` other than as itself",
                    kb.local_name_of(field),
                    kb.qualified_name_of(ctor),
                    type_display_name_value(kb, &fty),
                ));
            }
        }
        if !converted.is_empty() {
            ctors.push((ctor, converted));
        }
    }
    Ok(Some(InstanceConversion::Fields {
        sort: exp_head,
        ctors,
    }))
}

/// Does the type `ty` mention the type variable `var` anywhere?
fn type_mentions_var(kb: &KnowledgeBase, ty: &Value, var: Option<VarId>) -> bool {
    let Some(var) = var else {
        return false;
    };
    if declared_type_param_vid(kb, ty) == Some(var) {
        return true;
    }
    parametric_view_parts(kb, ty).is_some_and(|(_, args)| {
        args.iter()
            .any(|(_, v)| type_mentions_var(kb, v, Some(var)))
    })
}

/// The goal whose answer is the instance of the abstract sort `abstract_sort` at a value of type
/// `actual`, whose sort is `carrier`, used at type `expected`.
fn abstract_instance_goal(
    kb: &mut KnowledgeBase,
    abstract_sort: Symbol,
    carrier: Symbol,
    actual: &Value,
    expected: &Value,
) -> SortGoal {
    let args = receiver_type_args(kb, actual);
    // The abstract sort's parameters as the carrier's own provision says them at the value's
    // type (`List[T = Int64]`, `List provides Stream[T = T, E = {}]`: `T = Int64, E = {}`);
    // where the carrier provides the sort only through another, as the type the value is used
    // at writes them.
    let spec_qn = kb.qualified_name_of(abstract_sort).to_string();
    let mut visited: SmallVec<[Symbol; 4]> = SmallVec::new();
    let raw: SmallVec<[(Symbol, Value); 2]> =
        match bindings_through_provisions(kb, carrier, abstract_sort, &args, &mut visited) {
            Some(bindings) => bindings,
            None => parametric_view_parts(kb, expected)
                .map(|(_, args)| args)
                .unwrap_or_default(),
        };
    let bindings: SmallVec<[(Symbol, Value); 2]> = raw
        .into_iter()
        .map(|(p, v)| {
            let short = kb.local_name_of(p).to_owned();
            (spec_param_key(kb, &spec_qn, &short, p), v)
        })
        .collect();
    // A parameter neither the provision nor the slot writes — one a chain of provisions says
    // (`Deep` at `Walk` through `Mid`) — is left open: the goal holds a variable there, which
    // the provision answering it binds.
    let mut bindings = bindings;
    open_unwritten_params(kb, abstract_sort, &mut bindings);
    SortGoal {
        spec_sort: abstract_sort,
        bindings,
        carrier: Some(GoalCarrier {
            sort: carrier,
            args,
            at_slot: false,
        }),
        left_open: SmallVec::new(),
    }
}

/// The dictionary of the abstract sort `abstract_sort` at a value of type `actual`, whose sort
/// is `carrier`, used at type `expected`, as a value (073 §2): built at load from the provisions
/// alone, for a value a rule's goal passes at a column of that sort, which no scope holds a
/// requirement for. `Err` says why none is built.
pub(crate) fn instance_dictionary_at(
    kb: &mut KnowledgeBase,
    abstract_sort: Symbol,
    carrier: Symbol,
    actual: &Value,
    expected: &Value,
) -> Result<Value, String> {
    let goal = abstract_instance_goal(kb, abstract_sort, carrier, actual, expected);
    match fetch_built_dictionary(kb, goal, false, DefaultRung::Consult) {
        FindDictFetch::Fetched(dict) => Ok(dict.into_value()),
        FindDictFetch::Undecided { detail } | FindDictFetch::Defect { detail } => {
            Err(detail.replace(" at run time:", ":"))
        }
        FindDictFetch::Guard(_) => Err(format!(
            "nothing provides `{}` at `{}`",
            kb.qualified_name_of(abstract_sort),
            type_display_name_value(kb, actual),
        )),
    }
}

/// The dictionary expression of the abstract sort `abstract_sort` at a value of type `actual`,
/// whose sort is `carrier`: the instance of `carrier`'s provision, built at load, resolved in a
/// scope — `available` is the enclosing chain the resolution may forward from, `chain` its
/// frame names.
pub(crate) fn dictionary_at_in_scope(
    kb: &mut KnowledgeBase,
    abstract_sort: Symbol,
    carrier: Symbol,
    actual: &Value,
    expected: &Value,
    available: &[RequiresEntry],
    chain: &DictChain,
    // The body's type parameters as its rigids: a requirement in scope at one of them covers
    // that parameter only (`Iterable[C = Source]` is no `Iterable[C = Stream]`).
    rigids: &[(VarId, TermId)],
) -> Result<TermId, String> {
    let goal = abstract_instance_goal(kb, abstract_sort, carrier, actual, expected);
    let subst = Substitution::new();
    let sigma = SigmaCtx {
        subst: &subst,
        param_rigids: rigids,
    };
    let scope = ResolutionScope {
        available_requires: available,
        sigma: Some(&sigma),
        pin: None,
        sub_goal_requires: &[],
    };
    let why = |kb: &KnowledgeBase, what: &str| {
        format!(
            "`{}` used at `{}`: {what}",
            kb.qualified_name_of(carrier),
            kb.qualified_name_of(abstract_sort)
        )
    };
    match resolve(kb, &goal, &scope) {
        ResolutionResult::Resolved(tree) => {
            let syms = ProjectionSyms::resolve(kb)
                .ok_or_else(|| why(kb, "no dictionary can be built in this knowledge base"))?;
            // WI-20261216-P0R3N — an instance whose provider gives an operation of its spec no
            // single implementation is refused where it would be built, naming the operation.
            if let Some((op, tie)) = instance_supplier_tie(kb, &tree) {
                let refused = tie.type_error(op, None, None).format(kb);
                return Err(why(kb, &refused));
            }
            emit_tree_as_projection(kb, chain, &tree, &syms).ok_or_else(|| {
                why(
                    kb,
                    "its instance reads a requirement this scope does not hold",
                )
            })
        }
        // Two instances of the sort answer for the carrier — one provider reaching it through
        // two sorts that provide it (`Carrier provides MidA`, `Carrier provides MidB`, each
        // providing `Spec`): the value has no one instance, and typing it at one of those
        // sorts where it is used says which.
        ResolutionResult::Ambiguous { tie, .. }
            if tie.at_call_goal
                && tie
                    .candidates
                    .iter()
                    .all(|c| is_abstract_carrier_sort(kb, *c)) =>
        {
            let names = tie_candidate_names(kb, &tie);
            let first = tie
                .candidates
                .first()
                .map(|c| kb.local_name_of(*c).to_string())
                .unwrap_or_default();
            Err(why(
                kb,
                &format!(
                    "{} instances of `{}` answer for it ({}), and nothing says which — type \
                     the value at one of them where it is used (`let v: {first}[…] = …`)",
                    names.len(),
                    kb.qualified_name_of(abstract_sort),
                    names.join(", "),
                ),
            ))
        }
        other => Err(why(kb, &describe_resolution_failure(kb, &other))),
    }
}

/// How the type `fty` of a field of a constructor of `sort` reads the sort's parameters.
enum FieldShape {
    /// A parameter of the sort, written as the parameter's own variable (`cons`'s `head`).
    Param { index: usize, param: Symbol },
    /// The sort at its own parameters, each at its own name or position (`cons`'s `tail`).
    Own,
    /// Anything else: a ground type, or the sort at other arguments.
    Other,
}

fn field_shape(kb: &KnowledgeBase, sort: Symbol, fty: &Value) -> FieldShape {
    let param_at = |ty: &Value| -> Option<(usize, Symbol)> {
        let vid = declared_type_param_vid(kb, ty)?;
        sort_type_params_as_pairs(kb, sort)
            .iter()
            .enumerate()
            .find(|(_, (_, t))| declared_type_param_vid(kb, &Value::term(*t)) == Some(vid))
            .map(|(i, (p, _))| (i, *p))
    };
    if let Some((index, param)) = param_at(fty) {
        return FieldShape::Param { index, param };
    }
    let head = sort_functor_of_view(kb, fty)
        .map(|h| kb.canonical_sort_sym(kb.type_arg_owner(h).unwrap_or(h)));
    if head != Some(kb.canonical_sort_sym(sort)) {
        return FieldShape::Other;
    }
    let own = parametric_view_parts(kb, fty)
        .map(|(_, args)| args)
        .unwrap_or_default();
    // Every parameter written, each at the parameter's own name or its own position.
    let at_own = own.len() == sort_type_params_as_pairs(kb, sort).len()
        && own.iter().all(|(label, v)| {
            param_at(v).is_some_and(|(index, param)| {
                let label = kb.local_name_of(*label);
                label == kb.local_name_of(param)
                    || crate::intern::positional_label_index(label) == Some(index)
            })
        });
    if at_own {
        FieldShape::Own
    } else {
        FieldShape::Other
    }
}

/// The argument `args` give the sort's parameter `param`, declared `index`-th: by name, or by
/// position where the type writes its arguments positionally (`Option[Pair[…]]`).
fn type_arg_of(
    kb: &KnowledgeBase,
    args: &[(Symbol, Value)],
    param: Symbol,
    index: usize,
) -> Option<Value> {
    let name = kb.local_name_of(param);
    args.iter()
        .find(|(p, _)| {
            let label = kb.local_name_of(*p);
            label == name || crate::intern::positional_label_index(label) == Some(index)
        })
        .map(|(_, v)| v.clone())
}

/// The type of a field typed `fty` of a constructor of `sort`, in a value of type `ty`
/// (`sort` applied to `args`): a parameter of the sort is its argument there (`cons`'s `head`
/// at `List[T = Sp]` is `Sp`), the sort at its own parameters is `ty` (`tail`); `None` for a
/// field whose type is neither.
pub(crate) fn field_type_at(
    kb: &KnowledgeBase,
    sort: Symbol,
    fty: &Value,
    ty: &Value,
    args: &[(Symbol, Value)],
) -> Option<Value> {
    match field_shape(kb, sort, fty) {
        FieldShape::Param { index, param } => type_arg_of(kb, args, param, index),
        FieldShape::Own => Some(ty.clone()),
        FieldShape::Other => None,
    }
}

/// The dictionary a value that is an instance (`Instance(dict, value)`, 073 §2) carries, read
/// through the view on any carrier; `None` for any other value.
pub(crate) fn instance_dictionary_of<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Value> {
    let instance = kb.try_resolve_symbol("anthill.realization.runtime.Instance")?;
    match v.head(kb) {
        ViewHead::Functor {
            functor,
            pos_arity: 2,
            named_arity: 0,
        } if functor == instance => v.pos_arg(kb, 0).map(|d| d.to_value()),
        _ => None,
    }
}

/// The provider's value an instance holds, `value` of `Instance(dict, value)`; `None` for any
/// other value.
pub(crate) fn instance_value_of<V: TermView>(kb: &KnowledgeBase, v: &V) -> Option<Value> {
    instance_dictionary_of(kb, v)?;
    v.pos_arg(kb, 1).map(|value| value.to_value())
}

/// The sort with abstract values ([`is_abstract_carrier_sort`]) the type `ty` is headed by.
pub(crate) fn abstract_carrier_of(kb: &KnowledgeBase, ty: &Value) -> Option<Symbol> {
    let head = sort_functor_of_view(kb, ty)?;
    let head = kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head));
    is_abstract_carrier_sort(kb, head).then_some(head)
}

/// The sorts with constructors whose values are values of `sort`, a sort with abstract values
/// ([`is_abstract_carrier_sort`]): each sort with constructors that provides it, once — its own
/// providers in the order their provisions are filed, then those reached through a provider
/// that has no constructors of its own. What a value read at `sort` from outside is tagged
/// among (`term_ser`).
pub(crate) fn data_providers_of_abstract_sort(kb: &KnowledgeBase, sort: Symbol) -> Vec<Symbol> {
    let mut providers: Vec<Symbol> = Vec::new();
    let mut seen: Vec<Symbol> = vec![kb.canonical_sort_sym(sort)];
    let mut pending: Vec<Symbol> = vec![sort];
    while let Some(spec) = pending.pop() {
        for row in provides_rows_of_spec(kb, spec) {
            let provider = kb.canonical_sort_sym(row.provider);
            if seen.contains(&provider) {
                continue;
            }
            seen.push(provider);
            if kb.sort_has_constructors(provider) {
                providers.push(provider);
            } else {
                pending.push(provider);
            }
        }
    }
    providers
}

/// Does `provider`, a sort with constructors that provides the sort with abstract values `sort`
/// ([`data_providers_of_abstract_sort`]), provide it at an application the bindings `written`
/// (each a parameter's short name and its ground type) admit? A binding its provision writes as
/// a ground type must be the written one: `Bike provides Sk[T = String]` is no `Sk[T = Int64]`.
/// One the provision leaves to the provider's parameters, one `written` does not name, and a
/// provider reaching `sort` through another provider with no provision of its own, admit any.
/// Read off the provisions without resolution, for a reader holding the KB alone (`term_ser`'s
/// shape, which a writer walks); the dictionary a value read there is paired with is still built
/// by resolution, and refused where the provision's contract has no answer.
pub(crate) fn provider_admitted_at(
    kb: &KnowledgeBase,
    provider: Symbol,
    sort: Symbol,
    written: &[(String, Value)],
) -> bool {
    let text = |v: &Value| type_is_ground(kb, v).then(|| type_qualified_text(kb, &crate::kb::term_view::ViewItem::Value(v)));
    let mut rows = provides_rows_of_provider(kb, provider)
        .filter(|row| same_sort_canonical(kb, row.spec_base, sort))
        .peekable();
    if rows.peek().is_none() {
        return true;
    }
    rows.any(|row| {
        row.bindings(kb).iter().all(|(key, provided)| {
            let name = kb.local_name_of(*key);
            match (written.iter().find(|(w, _)| w == name), text(provided)) {
                (Some((_, wanted)), Some(provided)) => text(wanted).is_none_or(|wanted| wanted == provided),
                _ => true,
            }
        })
    })
}

/// The functor of a value of an abstract type, `Instance(dict, value)` (073 §2).
pub(crate) const INSTANCE_QNAME: &str = "anthill.realization.runtime.Instance";

/// Is the application `functor(pos_args…, named_args…)` a pair, `Instance(dict, value)`?
/// Asked of every application the typer meets, so the cheap tests come first.
pub(super) fn is_instance_pair(
    kb: &KnowledgeBase,
    functor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> bool {
    pos_args.len() == 2
        && named_args.is_empty()
        && kb.local_name_of(functor) == "Instance"
        && kb.try_resolve_symbol(INSTANCE_QNAME) == Some(functor)
}

/// WI-20261129-AAGB8 — the type of a pair `occ`, `Instance(dict, value)`, that a goal holds
/// as a value: one a host read with `term_ser::decode_value` (or made with `as_instance`) and
/// built a goal of, term to term. The pair names its provider, not the sort it is held at —
/// `Car`'s dictionary is the same at every spec `Car` provides — so its type is its PLACE's:
/// `expected`, which must be headed by a sort with abstract values. It is held to that place as
/// `term_ser::as_instance` holds a pair given to it (the one pairing): its dictionary is the one
/// the place builds for its value, its value is of a provider at that place, and nothing in it
/// is a variable. Its children are not typed: the dictionary is a value here, not the
/// construction an elaborated body holds under the same functor.
///
/// Refused where no place gives it a type (a bare pair under `PartialEq.eq`, whose `T` nothing
/// fixes — `?x: Sp` with `?x <=> pair` gives one), and where it does not fit the place.
pub(super) fn type_instance_pair(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    expected: Option<&Value>,
    span: Option<Span>,
) -> Result<Value, TypeError> {
    let printed = |kb: &KnowledgeBase| crate::persistence::print::TermPrinter::new(kb).print_occurrence(occ);
    let refusal = |expected: String, actual: String| TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::InstancePair,
        expected,
        actual,
    };
    let Some(place) = expected.filter(|t| abstract_carrier_of(kb, t).is_some()) else {
        let at = expected.map_or_else(
            || "a place that gives it no type".to_owned(),
            |t| format!("`{}`, which is no sort with abstract values", type_display_name_value(kb, t)),
        );
        return Err(refusal(
            "a value of an abstract type at a place that gives its type — a parameter or a field \
             typed at a sort with abstract values, or a variable declared at one (`?x: Sp`, with \
             `?x <=> …`): the pair names its provider, not the sort it is held at"
                .to_owned(),
            format!("`{}` at {at}", printed(kb)),
        ));
    };
    let pair = Value::Node(Rc::clone(occ));
    match crate::persistence::term_ser::as_instance(kb, &pair, place) {
        Ok(_) => Ok(place.clone()),
        Err(e) => Err(refusal(
            format!("a pair that fits its place, `{}`", type_display_name_value(kb, place)),
            format!("`{}`: {e}", printed(kb)),
        )),
    }
}

/// How deep below an argument [`placed_value_field_hints`] looks for a pair: deep enough for a
/// pair under the parameter-typed fields of the data a decoded value nests it in (`Box(v: some(
/// value: <pair>))`, `S(xs: cons(head: <pair>, …))`), and bounded so that a long spine built by
/// name is walked a fixed number of levels at each constructor, not to its end at every one.
const PAIR_HINT_DEPTH: usize = 4;

/// Does `node` hold a pair `Instance(dict, value)` within [`PAIR_HINT_DEPTH`] levels of it?
/// `instance` is the pair's functor.
fn holds_instance_pair(instance: Symbol, node: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![(Rc::clone(node), 0)];
    while let Some((n, depth)) = stack.pop() {
        let Some(expr) = n.as_expr() else { continue };
        if let Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        } = expr
        {
            if *functor == instance && pos_args.len() == 2 && named_args.is_empty() {
                return true;
            }
        }
        if depth < PAIR_HINT_DEPTH {
            for_each_child(expr, |c| stack.push((Rc::clone(c), depth + 1)));
        }
    }
    false
}

/// The hints an entity constructor written as an application, as a goal built term to term holds
/// one, gives an argument whose type its place says, and not the argument alone: one that is or
/// holds a pair (`Parked(v: <pair>)`, WI-20261129-AAGB8), which [`type_instance_pair`] types at
/// its place, and one that is or holds a set literal (`box(s: {1, 3})`), whose provider and whose
/// element, where it writes none, are its field's ([`desugar_set_literal`]). The hint is the
/// field's type at the construction's instance, read off `expected` where the field is typed in
/// the sort's parameters (`some(value: <pair>)` at `Option[T = Sp]`), the declared type where it
/// names none (`v: Sp`). A hint another reading already gave is kept, and only a ground type is
/// given.
///
/// A pair deeper than [`PAIR_HINT_DEPTH`] below a field typed in the sort's parameters takes no
/// place from it, and is refused asking for one.
pub(super) fn placed_value_field_hints(
    kb: &mut KnowledgeBase,
    ctor: Symbol,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    expected: &Option<Value>,
    pos_hints: &mut [Option<Value>],
    named_hints: &mut [Option<Value>],
) {
    let instance = kb.try_resolve_symbol(INSTANCE_QNAME);
    let holds = |a: &Rc<NodeOccurrence>| {
        instance.is_some_and(|instance| holds_instance_pair(instance, a))
            || holds_a_set_literal(kb, a)
    };
    let pos_holds: Vec<bool> = pos_args.iter().map(holds).collect();
    let named_holds: Vec<bool> = named_args.iter().map(|(_, a)| holds(a)).collect();
    if !pos_holds.iter().chain(&named_holds).any(|h| *h) {
        return;
    }
    let Some(fields) = kb.entity_field_types(ctor).map(|f| f.to_vec()) else {
        return;
    };
    let place = |kb: &mut KnowledgeBase, field: Symbol| -> Option<Value> {
        let declared = fields.iter().find(|(f, _)| *f == field)?.1.clone();
        let ground = |kb: &KnowledgeBase, t: &Value| resolved_type_is_ground(kb, t) && !type_mentions_type_var(kb, t);
        ctor_field_expected(kb, ctor, field, expected)
            .filter(|t| ground(kb, t))
            .or_else(|| ground(kb, &declared).then_some(declared))
    };
    // A positional argument fills the fields no named one names, in declared order, as the
    // construction fills them (`rank_positional_among_unnamed`).
    let named: Vec<Symbol> = named_args.iter().map(|(s, _)| *s).collect();
    let unnamed: Vec<Symbol> = fields.iter().map(|(f, _)| *f).filter(|f| !named.contains(f)).collect();
    for ((holds, hint), field) in pos_holds.iter().zip(pos_hints.iter_mut()).zip(&unnamed) {
        if hint.is_none() && *holds {
            *hint = place(kb, *field);
        }
    }
    for (((label, _), holds), hint) in named_args.iter().zip(&named_holds).zip(named_hints.iter_mut()) {
        if hint.is_none() && *holds {
            *hint = place(kb, *label);
        }
    }
}

/// `value` paired with `dict`, `Instance(dict, value)`, as a node at `value`'s place.
pub(crate) fn instance_pair_node(
    instance: Symbol,
    dict: Value,
    value: &Rc<NodeOccurrence>,
) -> Rc<NodeOccurrence> {
    let node = |e: Expr| NodeOccurrence::new_expr(e, value.span, value.owner);
    node(Expr::Apply {
        recv_type: None,
        functor: instance,
        pos_args: vec![node(Expr::Spliced(dict)), Rc::clone(value)],
        named_args: Vec::new(),
        type_args: Vec::new(),
    })
}

/// Does the type `ty` name a sort with abstract values, at its head or in an argument
/// (`Stream[…]`, `List[T = Sp]`)? What decides that a value at `ty` holds instances.
pub(crate) fn type_names_abstract_carrier(kb: &KnowledgeBase, ty: &Value) -> bool {
    if let Some(head) = sort_functor_of_view(kb, ty) {
        let head = kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head));
        if is_abstract_carrier_sort(kb, head) {
            return true;
        }
    }
    if matches!(type_head(kb, ty), TypeHead::NamedTuple) {
        return named_tuple_fields(kb, ty)
            .iter()
            .any(|(_, component)| type_names_abstract_carrier(kb, component));
    }
    parametric_view_parts(kb, ty)
        .is_some_and(|(_, args)| args.iter().any(|(_, a)| type_names_abstract_carrier(kb, a)))
}

/// A goal's bindings of `spec` with each parameter they leave unwritten (an effect row
/// apart) bound to a fresh variable: the goal leaves it open, and the provision answering it
/// binds it. A goal missing a binding matches no provision at all.
pub(super) fn open_unwritten_params(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    bindings: &mut SmallVec<[(Symbol, Value); 2]>,
) {
    let spec_qn = kb.qualified_name_of(spec).to_string();
    for param in kb.type_param_syms_of(spec).to_vec() {
        let short = kb.local_name_of(param).to_owned();
        if bindings.iter().any(|(k, _)| kb.local_name_of(*k) == short)
            || sort_param_is_effect_row(kb, spec, &short)
        {
            continue;
        }
        let name = kb.intern(&short);
        let var = kb.fresh_var(name);
        let open = Value::term(kb.alloc(Term::Var(Var::Global(var))));
        bindings.push((spec_param_key(kb, &spec_qn, &short, param), open));
    }
}

/// 060.1 §8.20 (WI-20261127-DAPCN S2) — `ty`, a type at its sort, as the spec `spec` that sort
/// provides reads it: `IntBag[N = ?n]` at `Bag` is `Bag[E = ?n]` under `IntBag provides Bag[E =
/// N]`, read through the carrier's own provision or a chain of them
/// ([`bindings_through_provisions`]). `None` where `ty` is no sort's application or no
/// provision leads from its sort to `spec`.
pub(super) fn type_as_provided_spec(kb: &mut KnowledgeBase, ty: &Value, spec: Symbol) -> Option<Value> {
    let (carrier, args) = sort_application_parts(kb, ty)?;
    let mut visited: SmallVec<[Symbol; 4]> = SmallVec::new();
    let through = bindings_through_provisions(kb, carrier, spec, &args, &mut visited)?;
    let spec_qn = kb.qualified_name_of(spec).to_string();
    let named: Vec<(Symbol, Value)> = through
        .into_iter()
        .map(|(p, v)| {
            let short = kb.local_name_of(p).to_owned();
            (spec_param_key(kb, &spec_qn, &short, p), v)
        })
        .collect();
    let base = kb.make_sort_ref(spec);
    let (span, owner) = site_of(ty);
    Some(parameterized_value(kb, base, &named, span, owner))
}

/// The parameters of `spec` as the provisions from `carrier` to it say them at a value of
/// `carrier` whose type writes `args` (keyed by the parameter the type wrote, or positionally):
/// the carrier's own provision (`List provides Stream[T = T, E = {}]` at `List[T = Int64]`), or
/// one composed along a chain of them (`Carrier provides Mid[A = T]`, `Mid provides Spec[P = A,
/// Q = Int64]` at `Carrier[T = Int64]`: `P = Int64, Q = Int64`). `None` where no provision
/// leads from the carrier to the spec.
fn bindings_through_provisions(
    kb: &mut KnowledgeBase,
    carrier: Symbol,
    spec: Symbol,
    args: &[(Symbol, Value)],
    visited: &mut SmallVec<[Symbol; 4]>,
) -> Option<SmallVec<[(Symbol, Value); 2]>> {
    let carrier = kb.canonical_sort_sym(carrier);
    if visited.contains(&carrier) {
        return None;
    }
    visited.push(carrier);
    // The carrier's own parameters at the value: what its provisions' views are written in.
    let own: Vec<Symbol> = kb.type_param_syms_of(carrier).to_vec();
    let at_value: Vec<(Symbol, Value)> = own
        .iter()
        .enumerate()
        .filter_map(|(i, p)| {
            let name = kb.local_name_of(*p);
            args.iter()
                .find(|(k, _)| {
                    let label = kb.local_name_of(*k);
                    label == name || crate::intern::positional_label_index(label) == Some(i)
                })
                .map(|(_, v)| (*p, v.clone()))
        })
        .collect();
    if let Some(view) = provider_spec_view_bindings(kb, carrier, spec) {
        return Some(
            view.into_iter()
                .map(|(k, v)| {
                    let v = sigma_subst_type(kb, &v, &at_value);
                    (k, v)
                })
                .collect(),
        );
    }
    let rows: Vec<(Symbol, SmallVec<[(Symbol, Value); 2]>)> =
        provides_rows_of_provider(kb, carrier)
            .map(|row| (row.spec_base, row.bindings(kb)))
            .collect();
    for (middle, view) in rows {
        if same_sort_canonical(kb, middle, spec) || !sort_provides(kb, middle, spec) {
            continue;
        }
        // The middle sort's parameters at this value, keyed by its own parameters.
        let middle_args: Vec<(Symbol, Value)> = view
            .into_iter()
            .map(|(k, v)| {
                let v = sigma_subst_type(kb, &v, &at_value);
                (k, v)
            })
            .collect();
        if let Some(found) = bindings_through_provisions(kb, middle, spec, &middle_args, visited) {
            return Some(found);
        }
    }
    None
}

/// The type a provider's `value`, read from outside any body, has at a place of type `place`
/// headed by a sort with abstract values (073 §2): its sort, with each parameter that the
/// provisions from it to that sort tie to one of the sort's parameters read from the place's
/// binding, and each other one from the value ([`host_value_type`]). So `cons(car(n: 1), nil)` at
/// `Stream[T = Sp]` is a `List[T = Sp]` (`List provides Stream[T = T]`), its elements at `Sp`,
/// not the `List[T = Car]` they read as; and `nil`, which fixes no `T`, is a `List[T = Int64]` at
/// `Stream[T = Int64]` — as a body's typer types the same value, the expected type flowing in.
/// A parameter the provisions leave free (`Bin provides Sq`, its `V`), or one the place leaves
/// unwritten, is the value's; an effect row is the provision's. The value's own type at a place
/// that is no sort with abstract values, or where no provision leads to it, which the place then
/// refuses.
///
/// The provider is read off the value's constructor, or the declared result of the operation
/// it applies, and the value is typed only where a parameter is the value's: a long list at
/// `Stream` costs no native stack (`host_value_type` recurses down a value's fields).
///
/// `Err` where the place's binding contradicts the one a provision fixes; where a parameter the
/// value fixes is fixed by a pair it holds, which does not say the sort it is held at (a
/// dictionary holds no types, 074 §3), so `bin(v: Instance(<Car's Sp>, car(n: 1)))` at `Sq` is
/// refused naming `V`; and where the value's reading of a parameter does not unify with it.
///
/// THE INVERSE of [`bindings_through_provisions`]: the provider's parameters go through it as
/// their canonical variables, and what comes out is unified with the place's bindings.
pub(crate) fn provided_type_at_place(kb: &mut KnowledgeBase, value: &Value, place: &Value) -> Result<Value, String> {
    let Some(spec) = abstract_carrier_of(kb, place) else {
        return Ok(host_value_type(kb, value));
    };
    let read_off = match value.head(kb) {
        ViewHead::Functor { functor, .. } => kb.sort_of_constructor(functor).or_else(|| {
            crate::kb::op_info::lookup_operation_info(kb, functor).and_then(|rec| sort_functor_of_view(kb, &rec.return_type))
        }),
        _ => None,
    };
    let head = match read_off {
        Some(head) => head,
        None => {
            let ty = host_value_type(kb, value);
            match sort_functor_of_view(kb, &ty) {
                Some(head) => head,
                None => return Ok(ty),
            }
        }
    };
    let provider = kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head));
    let params = kb.type_param_syms_of(provider).to_vec();
    if params.is_empty() {
        return Ok(Value::term(kb.make_sort_ref(provider)));
    }
    let canonical: Vec<(Symbol, Value)> = params
        .iter()
        .filter_map(|p| published_param_var(kb, provider, *p).map(|v| (*p, Value::term(v))))
        .collect();
    let mut visited: SmallVec<[Symbol; 4]> = SmallVec::new();
    let Some(through) = bindings_through_provisions(kb, provider, spec, &canonical, &mut visited) else {
        return Ok(host_value_type(kb, value));
    };
    // A binding's parameter of `spec`, by the name it is keyed by or its position.
    let spec_params = kb.type_param_syms_of(spec).to_vec();
    let param_name = |kb: &KnowledgeBase, key: Symbol| -> String {
        let label = kb.local_name_of(key);
        crate::intern::positional_label_index(label)
            .and_then(|i| spec_params.get(i))
            .map_or_else(|| label.to_owned(), |p| kb.local_name_of(*p).to_owned())
    };
    let written = receiver_type_args(kb, place);
    let mut subst = Substitution::new();
    for (key, bound) in &through {
        let name = param_name(kb, *key);
        if sort_param_is_effect_row(kb, spec, &name) {
            continue;
        }
        // A parameter the place leaves unwritten ties nothing here: it is read from the value below.
        let Some((_, at)) = written.iter().find(|(k, _)| param_name(kb, *k) == name) else {
            continue;
        };
        if !unify_types(kb, &mut subst, bound, at) {
            return Err(format!("it is no `{}`", type_display_name_value(kb, place)));
        }
    }
    let unbound = |kb: &KnowledgeBase, subst: &Substitution, var: &Value| match var.head(kb) {
        ViewHead::Var(Var::Global(vid)) => subst.resolve_as_value(vid).is_none(),
        _ => false,
    };
    if canonical.iter().any(|(_, var)| unbound(kb, &subst, var)) {
        // The parameters the place does not fix: as the value reads them.
        let read = host_value_type(kb, value);
        let own = receiver_type_args(kb, &read);
        let instance = kb.try_resolve_symbol("anthill.realization.runtime.Instance");
        for (param, var) in &canonical {
            if !unbound(kb, &subst, var) {
                continue;
            }
            let name = kb.local_name_of(*param).to_owned();
            let Some((_, at)) = own.iter().find(|(k, _)| kb.local_name_of(*k) == name) else {
                continue;
            };
            if instance.is_some_and(|i| type_mentions_sort(kb, at, i)) {
                return Err(format!(
                    "`{}`'s parameter `{name}` is fixed neither by the place nor by the value: the value \
                     holds a pair there, which does not say the sort it is held at",
                    kb.qualified_name_of(provider)
                ));
            }
            if !unify_types(kb, &mut subst, var, at) {
                return Err(format!(
                    "`{}`'s parameter `{name}` does not read as `{}` from the value",
                    kb.qualified_name_of(provider),
                    type_display_name_value(kb, at)
                ));
            }
        }
    }
    let bindings = reconstruct_sort_params(kb, provider, &subst);
    let base = kb.make_sort_ref(provider);
    Ok(Value::term(if bindings.is_empty() {
        base
    } else {
        kb.make_parameterized_type(base, &bindings)
    }))
}

/// Does the type `ty` name `sort` anywhere: as its head, or in a type it is applied to?
fn type_mentions_sort(kb: &KnowledgeBase, ty: &Value, sort: Symbol) -> bool {
    let ViewHead::Functor { functor, pos_arity, .. } = ty.head(kb) else {
        return false;
    };
    functor.plain() == sort.plain()
        || (0..pos_arity).any(|i| ty.pos_arg(kb, i).is_some_and(|a| type_mentions_sort(kb, &a.to_value(), sort)))
        || ty
            .named_keys(kb)
            .into_iter()
            .any(|k| ty.named_arg(kb, k).is_some_and(|a| type_mentions_sort(kb, &a.to_value(), sort)))
}

/// The conversion of the result of `member`, reached by a call of `spec_op` made on an
/// instance (073 §2), to the result type the call was typed at: `spec_op`'s own, at the
/// abstract sort. `Relation.splitFirst` answers `B = LogicalStream[…]` where `Stream.splitFirst`
/// says `B = Stream[…]`; `Bag.merge` answers a `Bag` where `Mergeable.merge` says `Self`.
pub(crate) fn member_result_conversion(
    kb: &mut KnowledgeBase,
    spec_op: Symbol,
    member: Symbol,
) -> Result<Option<InstanceConversion>, String> {
    let (Some(spec_info), Some(member_info)) = (
        crate::kb::op_info::lookup_operation_info(kb, spec_op),
        crate::kb::op_info::lookup_operation_info(kb, member),
    ) else {
        return Ok(None);
    };
    let receiver = impl_parent_sort_of_op(kb, member);
    conversion_between(
        kb,
        &member_info.return_type,
        &spec_info.return_type,
        receiver,
        &DictChain::empty(),
        &[],
    )
}

/// The parameter of `params`, an operation of `spec_sort`, a call is made on: the one declared
/// at the sort itself (`splitFirst(s: Self)`), or else the one declared at the sort's carrier
/// parameter (`FiniteCollection.collect(c: C)`).
pub fn receiver_param_index(
    kb: &KnowledgeBase,
    params: &[(Symbol, Value)],
    spec_sort: Symbol,
) -> Option<usize> {
    if let Some(i) = self_receiver_param_index(kb, params, spec_sort) {
        return Some(i);
    }
    let carrier = spec_carrier_param(kb, spec_sort)?;
    let carrier_var = sort_type_params_as_pairs(kb, spec_sort)
        .iter()
        .find(|(p, _)| *p == carrier)
        .and_then(|(_, t)| declared_type_param_vid(kb, &Value::term(*t)))?;
    params
        .iter()
        .position(|(_, ty)| declared_type_param_vid(kb, ty) == Some(carrier_var))
}

/// The abstract sort a call of `op`, an operation of `spec_sort`, is made on (073 §2): the
/// static sort of the argument at the operation's receiver ([`receiver_param_index`]), where
/// that is an abstract carrier sort ([`is_abstract_carrier_sort`]) providing `spec_sort` or
/// being it. `None` for a receiver of a known sort, a type parameter's value, or an operation
/// with no receiver.
#[allow(clippy::too_many_arguments)]
pub(super) fn instance_receiver_sort(
    kb: &KnowledgeBase,
    op: &OperationInfoFull,
    spec_sort: Symbol,
    pos_params: &[Option<usize>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> Option<Symbol> {
    let idx = receiver_param_index(kb, &op.params, spec_sort)?;
    let ty = supplied_arg_type(
        kb,
        &op.params,
        pos_params,
        idx,
        pos_results,
        named_args,
        named_results,
    )?;
    let head = carrier_sort_of_value(kb, &ty)?;
    let head = kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head));
    (is_abstract_carrier_sort(kb, head)
        && (same_sort_canonical(kb, head, spec_sort) || sort_provides(kb, head, spec_sort)))
    .then_some(head)
}

/// Stamp, on every node of the typed body `body` whose value is used at an abstract type, the
/// conversion that makes it the instance it is there (073 §2, §6.4): the body's value against
/// the declared result, an argument against the parameter of the operation the call goes to, a
/// field or a list element against its slot at the constructed type, a branch against the type
/// of the expression it is a branch of. And on a call the typer sent to a member of another
/// sort than the operation it names, the conversion of the member's result to the type the
/// call was typed at. The dictionaries are built here, in the body's scope (`env`).
pub(super) fn stamp_instance_conversions(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    // Where the body's value is used: an operation's result, a const's value.
    at: TypeErrorContext,
    body: &Rc<NodeOccurrence>,
    declared: &Value,
) -> Vec<TypeError> {
    let mut errors = Vec::new();
    let chain = env.enclosing_frame_chain().clone();
    let rigids: Vec<(VarId, TermId)> = env.param_rigids().to_vec();
    let mut walk = InstanceWalk {
        chain: &chain,
        rigids: &rigids,
        env,
        locals: Vec::new(),
        param_conversions: Vec::new(),
        errors: &mut errors,
    };
    walk.node(kb, body, Some(declared.clone()), &at);
    errors
}

/// Is the call `occ`, answered by `member`, typed at `member`'s own sort?
fn typed_at_member_provider(kb: &KnowledgeBase, occ: &NodeOccurrence, member: Symbol) -> bool {
    let (Some(provider), Some(call_ty)) = (impl_parent_of_op(kb, member), occ.inferred_type()) else {
        return false;
    };
    parametric_view_parts(kb, &call_ty)
        .map(|(base, _)| base)
        .or_else(|| sort_functor_of_view(kb, &call_ty))
        .is_some_and(|base| same_sort_canonical(kb, base, provider))
}

/// The result `member` declares, at the call `occ`: each type parameter it mentions read off
/// the call's arguments, by unifying the member's parameter types with their inferred types.
/// The declared result alone holds the member's own parameters, at which nothing provides
/// anything: `HashSet.intersection`'s `HashSet[T = T]` answering `Set.intersection({1, 2},
/// {2})` is a `HashSet[T = Int64]`, and the conversion to the spec's `Set` reads its
/// `Hash[T]` there (WI-20260926-QCJ0B; at the declaration it was refused, "`Hash[T =
/// HashSet.T]` does not hold"). A parameter no argument fixes stays a variable.
fn member_result_at_call(
    kb: &mut KnowledgeBase,
    member: &crate::kb::op_info::OpInfoRecord,
    spec_op: Symbol,
    occ: &NodeOccurrence,
) -> Value {
    let mut inst = ParamInstantiation::new();
    let (result, mentions) = instantiate_declared_type(kb, &member.return_type, &mut inst);
    if !mentions {
        return member.return_type.clone();
    }
    let (pos_args, named_args) = match occ.as_expr() {
        Some(Expr::Apply { pos_args, named_args, .. }) => (pos_args, named_args),
        Some(Expr::ApplyWithin { args, named_args, .. }) => (args, named_args),
        // No other node is classified as a call a member answers.
        _ => return result,
    };
    // Each argument at the parameter it stands at: positionally, then a named one by its
    // label. One with no type yet, or one that does not unify, binds nothing here; the
    // parameter it leaves open is then refused where the result is converted, loudly, as it
    // was before this read ("`Hash[T = HashSet.T]` beneath it does not hold").
    let at = |name: Symbol| member.params.iter().find(|(p, _)| kb.local_name_of(*p) == kb.local_name_of(name));
    let mut pairs: Vec<(Value, Value)> = Vec::new();
    for ((_, declared), arg) in member.params.iter().zip(pos_args.iter()) {
        if let Some(actual) = arg.inferred_type() {
            pairs.push((declared.clone(), actual));
        }
    }
    for (label, arg) in named_args {
        if let (Some((_, declared)), Some(actual)) = (at(*label), arg.inferred_type()) {
            pairs.push((declared.clone(), actual));
        }
    }
    let mut sigma = Substitution::new();
    for (declared, actual) in pairs {
        let (param, _) = instantiate_declared_type(kb, &declared, &mut inst);
        unify_types(kb, &mut sigma, &param, &actual);
    }
    // WI-20261204-41GH9 (078 §3.4) — A CALL WITH NO VALUE OF THE SPEC, answered by the ladder:
    // `Coll.empty[T = Int64]()` runs `ByRed.empty`, whose arguments fix none of `ByRed`'s
    // parameters. The call is typed at the spec (`Coll[T = Int64]`), and the provision the
    // ladder took (`ByRed provides Coll[T = T]`) says which `ByRed` that is: its head, at the
    // same instantiation, read against the call's type. Without it the conversion of the
    // member's result to the spec met `ByRed[T = ?]` and refused `Red[T = ?]` beneath it.
    if let (Some(spec), Some(provider), Some(call_ty)) = (
        spec_op_parent_sort(kb, spec_op),
        impl_parent_of_op(kb, member.op_sym),
        occ.inferred_type(),
    ) {
        let spec_canon = kb.canonical_sort_sym(spec);
        let heads: Vec<SmallVec<[(Symbol, Value); 2]>> = provides_rows_of_provider(kb, provider)
            .filter(|row| kb.canonical_sort_sym(row.spec_base) == spec_canon)
            .map(|row| provision_bindings(kb, &row.spec_view))
            .collect();
        let at_call: SmallVec<[(Symbol, Value); 2]> = parametric_view_parts(kb, &call_ty)
            .filter(|(base, _)| kb.canonical_sort_sym(*base) == spec_canon)
            .map(|(_, args)| args)
            .unwrap_or_default();
        for head in heads {
            let mut trial = sigma.clone();
            let mut meets = true;
            for (key, written) in &head {
                let Some(actual) = binding_for_param(kb, &at_call, *key, BindingKeyMatch::Label) else {
                    continue;
                };
                let actual = actual.clone();
                let (written, _) = instantiate_declared_type(kb, written, &mut inst);
                if !unify_types(kb, &mut trial, &written, &actual) {
                    meets = false;
                    break;
                }
            }
            if meets {
                sigma = trial;
                break;
            }
        }
    }
    crate::kb::node_occurrence::subst_value_type(kb, &result, &sigma).0
}

struct InstanceWalk<'a> {
    chain: &'a DictChain,
    rigids: &'a [(VarId, TermId)],
    /// The body's environment: the types of its parameters.
    env: &'a TypingEnv,
    /// The types of the binders the walk is under, innermost last: a lambda's parameter, a
    /// `let`'s variable — what a call of a function value reads its parameter types from.
    locals: Vec<(Symbol, Value)>,
    /// The lambda parameters handed a provider's value where the lambda reads an instance:
    /// each read of one converts it.
    param_conversions: Vec<(Symbol, InstanceConversion)>,
    errors: &'a mut Vec<TypeError>,
}

impl InstanceWalk<'_> {
    /// `slot` is the type the value of `occ` is used at, and `site` where: what a refusal of
    /// the value there is located by.
    fn node(
        &mut self,
        kb: &mut KnowledgeBase,
        occ: &Rc<NodeOccurrence>,
        slot: Option<Value>,
        site: &TypeErrorContext,
    ) {
        let NodeKind::Expr { expr, .. } = &occ.kind else {
            return;
        };
        let own = occ.inferred_type();
        let mut edge: Option<InstanceConversion> = None;
        // A lambda met at an arrow slot converts its own body at the slot's result and its
        // parameter where it is read (the `Lambda` arm below): it takes no conversion whole.
        let converts_itself = matches!(expr, Expr::Lambda { .. });
        if let (Some(slot), Some(actual), false) = (slot.as_ref(), own.as_ref(), converts_itself) {
            match conversion_between(kb, actual, slot, None, self.chain, self.rigids) {
                Ok(c) => edge = c,
                Err(why) => self.refuse(occ, site, why),
            }
        }
        let member = self.member_result(kb, occ, site);
        match (member, edge) {
            (Some(m), None) => occ.set_instance_conversion(m),
            (None, Some(e)) => occ.set_instance_conversion(e),
            (Some(_), Some(_)) => self.refuse(
                occ,
                site,
                "a member's result converted to the call's type and again where it is used".into(),
            ),
            (None, None) => {}
        }
        match expr {
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.node(kb, condition, None, site);
                self.node(kb, then_branch, own.clone(), site);
                self.node(kb, else_branch, own, site);
            }
            Expr::Match {
                scrutinee,
                branches,
            } => {
                self.node(kb, scrutinee, None, site);
                for b in branches {
                    if let Some(g) = &b.guard {
                        self.node(kb, g, None, site);
                    }
                    self.node(kb, &b.body, own.clone(), site);
                }
            }
            Expr::Let {
                pattern,
                value,
                body,
            } => {
                // A `let` that writes the type of its variable is where its value meets that
                // type (`let p: Peek[…] = h`).
                let written = pattern
                    .pattern_type_ann()
                    .map(|ann| Value::Node(Rc::clone(ann)));
                let at_let = match pattern_var(pattern) {
                    Some(var) => TypeErrorContext::LetBinding { var },
                    None => site.clone(),
                };
                self.node(kb, value, written.clone(), &at_let);
                let bound = pattern_var(pattern).zip(written.or_else(|| value.inferred_type()));
                let pushed = bound.is_some();
                if let Some(b) = bound {
                    self.locals.push(b);
                }
                self.node(kb, body, own, site);
                if pushed {
                    self.locals.pop();
                }
            }
            Expr::Lambda { param, body } => {
                let parts = own.as_ref().and_then(|t| arrow_parts(kb, t));
                // Met at an arrow slot (an argument the callee types as a function), the
                // lambda answers the slot's result, and is handed the slot's parameter: where
                // that is a provider's value its own type reads as an instance, each use of the
                // parameter converts it.
                let at_slot = slot.as_ref().and_then(|t| arrow_parts(kb, t));
                let own_param = parts.as_ref().and_then(|(p, _, _)| p.clone());
                let handed = at_slot.as_ref().and_then(|(p, _, _)| p.clone());
                let param_conversion = match (pattern_var(param), &own_param, &handed) {
                    (Some(name), Some(own_ty), Some(handed_ty)) => {
                        match conversion_between(
                            kb,
                            handed_ty,
                            own_ty,
                            None,
                            self.chain,
                            self.rigids,
                        ) {
                            Ok(Some(c)) => Some((name, c)),
                            Ok(None) => None,
                            Err(why) => {
                                self.refuse(occ, site, why);
                                None
                            }
                        }
                    }
                    _ => None,
                };
                let bound = pattern_var(param).zip(own_param);
                let pushed = bound.is_some();
                if let Some(b) = bound {
                    self.locals.push(b);
                }
                let converted_param = param_conversion.is_some();
                if let Some(pc) = param_conversion {
                    self.param_conversions.push(pc);
                }
                let result_slot = at_slot.map(|(_, r, _)| r).or(parts.map(|(_, r, _)| r));
                self.node(kb, body, result_slot, site);
                if converted_param {
                    self.param_conversions.pop();
                }
                if pushed {
                    self.locals.pop();
                }
            }
            Expr::VarRef { name } | Expr::Ref(name) | Expr::Ident(name)
                if self.param_conversions.iter().any(|(n, _)| n == name) =>
            {
                let conv = self
                    .param_conversions
                    .iter()
                    .rev()
                    .find(|(n, _)| n == name)
                    .map(|(_, c)| c.clone())
                    .expect("found above");
                if occ.has_instance_conversion() {
                    self.refuse(
                        occ,
                        site,
                        "a lambda's parameter converted where it is read and again where it is used"
                            .into(),
                    );
                } else {
                    occ.set_instance_conversion(conv);
                }
            }
            Expr::Apply {
                functor,
                pos_args,
                named_args,
                ..
            } => {
                let target = occ.classified_target().unwrap_or(*functor);
                // A call through a dictionary (a requirement, a lambda's) enters the member the
                // dictionary names where it runs, which takes its arguments as the call has them;
                // a default body it lands on pairs its receiver there (`positions_to_pair`).
                let through_dictionary = matches!(
                    occ.call_class(),
                    Some(
                        CallClass::DeferToRequirement { .. } | CallClass::DeferToDictionary { .. }
                    )
                );
                // A constructor applied by its name (`H.holder([a, 5])` a rewrite leaves in a
                // body) takes its arguments at its fields, as its construction does.
                if crate::kb::op_info::lookup_operation_info(kb, target).is_none()
                    && kb.entity_field_types(*functor).is_some()
                {
                    self.constructor_fields(kb, *functor, own.as_ref(), pos_args, named_args, site);
                    return;
                }
                // A relation the body cites (`dflted(c)`) takes each argument at its column, and a
                // column that holds instances pairs a provider's value there, as a parameter of
                // that type does.
                if crate::kb::op_info::lookup_operation_info(kb, target).is_none()
                    && kb.cites_a_relation(*functor)
                {
                    let columns = instance_columns(kb, *functor);
                    let column = |kb: &KnowledgeBase, key: SlotKey| {
                        columns.iter().find(|(s, _)| same_slot(kb, s, &key)).map(|(_, t)| t.clone())
                    };
                    for (i, a) in pos_args.iter().enumerate() {
                        let label = kb.intern(&crate::intern::positional_label(i + 1));
                        let at = TypeErrorContext::RuleColumn {
                            relation: *functor,
                            column: label,
                        };
                        let slot = column(kb, SlotKey::Pos(i));
                        self.node(kb, a, slot, &at);
                    }
                    for (name, a) in named_args {
                        let at = TypeErrorContext::RuleColumn {
                            relation: *functor,
                            column: *name,
                        };
                        let slot = column(kb, SlotKey::Named(*name));
                        self.node(kb, a, slot, &at);
                    }
                    return;
                }
                let mut params: Vec<(Symbol, Value)> = if through_dictionary {
                    Vec::new()
                } else if let Some(at_call) = occ.call_params().filter(|_| target == *functor) {
                    // The parameters of the operation the call names, as its σ reads them —
                    // where the call enters that operation; a call the typer sent to a member
                    // takes the member's.
                    at_call.to_vec()
                } else {
                    match crate::kb::op_info::lookup_operation_info(kb, target) {
                        Some(info) => info.params.clone(),
                        // A call of a function value: the parameters its arrow type says.
                        None => {
                            self.callable_params(kb, *functor, pos_args.len() + named_args.len())
                        }
                    }
                };
                // A call decided at load through a provision that answers the spec for values
                // of an abstract type (`StrmIter provides Iter[C = Strm[T = A]]`) takes its
                // receiver at that type: the `One` it is given is a `Strm` there.
                if let Some((index, at)) = provision_carrier_slot(kb, occ, target) {
                    if let Some(slot) = params.get_mut(index) {
                        slot.1 = at;
                    }
                }
                let at_param = |param: Symbol| TypeErrorContext::OperationArgument {
                    op_name: target,
                    param,
                };
                // A positional argument takes the parameter the labels leave it, as the call
                // binds it (`Sp.op(o, 2, s: w)`: `o` is `a`).
                let pos_params = positional_param_indices(kb, &params, pos_args.len(), named_args);
                for (i, a) in pos_args.iter().enumerate() {
                    let (slot, at) = match pos_params
                        .get(i)
                        .copied()
                        .flatten()
                        .and_then(|p| params.get(p))
                    {
                        Some((p, t)) => (Some(t.clone()), at_param(*p)),
                        None => (None, site.clone()),
                    };
                    self.node(kb, a, slot, &at);
                }
                for (name, a) in named_args {
                    let slot = params
                        .iter()
                        .find(|(p, _)| kb.local_name_of(*p) == kb.local_name_of(*name))
                        .map(|(_, t)| t.clone());
                    self.node(kb, a, slot, &at_param(*name));
                }
            }
            Expr::Constructor {
                name,
                pos_args,
                named_args,
                ..
            } => {
                if is_list_literal_functor(kb, *name) {
                    let elem = own
                        .as_ref()
                        .and_then(|t| parametric_view_parts(kb, t))
                        .and_then(|(_, args)| args.into_iter().next().map(|(_, v)| v));
                    for (index, a) in pos_args.iter().enumerate() {
                        let at = TypeErrorContext::CollectionElement {
                            construct: "list",
                            index,
                            source: ElementTypeSource::Declared,
                        };
                        self.node(kb, a, elem.clone(), &at);
                    }
                    for (_, a) in named_args {
                        self.node(kb, a, None, site);
                    }
                } else {
                    self.constructor_fields(kb, *name, own.as_ref(), pos_args, named_args, site);
                }
            }
            other => {
                let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
                for_each_child(other, |c| children.push(Rc::clone(c)));
                for c in children {
                    self.node(kb, &c, None, site);
                }
            }
        }
    }

    /// The arguments of a construction of `ctor`, each at its field's type in the constructed
    /// type `own` ([`field_type_at`]: a field typed at a parameter of the sort is at the
    /// parameter's argument there).
    fn constructor_fields(
        &mut self,
        kb: &mut KnowledgeBase,
        ctor: Symbol,
        own: Option<&Value>,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        site: &TypeErrorContext,
    ) {
        let fields: Vec<(Symbol, Value)> = kb
            .entity_field_types(ctor)
            .map(|f| f.to_vec())
            .unwrap_or_default();
        let sort = kb.sort_of_constructor(ctor);
        let inst: SmallVec<[(Symbol, Value); 2]> = own
            .and_then(|t| parametric_view_parts(kb, t))
            .map(|(_, args)| args)
            .unwrap_or_default();
        let at = |kb: &KnowledgeBase, fty: &Value| -> Value {
            match (sort, own) {
                (Some(sort), Some(own)) => {
                    field_type_at(kb, sort, fty, own, &inst).unwrap_or_else(|| fty.clone())
                }
                _ => fty.clone(),
            }
        };
        let at_field = |field: Symbol| TypeErrorContext::EntityField {
            entity: ctor,
            field,
        };
        let pos_fields = positional_param_indices(kb, &fields, pos_args.len(), named_args);
        for (a, taken) in pos_args.iter().zip(pos_fields) {
            let (slot, site) = match taken.and_then(|f| fields.get(f)) {
                Some((f, t)) => (Some(at(kb, t)), at_field(*f)),
                None => (None, site.clone()),
            };
            self.node(kb, a, slot, &site);
        }
        for (fname, a) in named_args {
            let slot = fields
                .iter()
                .find(|(f, _)| kb.local_name_of(*f) == kb.local_name_of(*fname))
                .map(|(_, t)| at(kb, t));
            self.node(kb, a, slot, &at_field(*fname));
        }
    }

    /// The parameter types of the function value `name` binds, called with `arity` arguments:
    /// its arrow's parameter, or that tuple's components.
    fn callable_params(
        &self,
        kb: &mut KnowledgeBase,
        name: Symbol,
        arity: usize,
    ) -> Vec<(Symbol, Value)> {
        let ty = self
            .locals
            .iter()
            .rev()
            .find(|(n, _)| *n == name)
            .map(|(_, t)| t.clone())
            .or_else(|| self.env.lookup_var(name));
        let Some(ty) = ty else {
            return Vec::new();
        };
        let Some((Some(param), _, _)) = arrow_parts(kb, &ty) else {
            return Vec::new();
        };
        if arity == 1 {
            return vec![(name, param)];
        }
        named_tuple_fields(kb, &param)
    }

    /// A call the typer sent to a member of another sort than the operation it names, typed at
    /// that operation: the member's result converted to it.
    fn member_result(
        &mut self,
        kb: &mut KnowledgeBase,
        occ: &Rc<NodeOccurrence>,
        site: &TypeErrorContext,
    ) -> Option<InstanceConversion> {
        let (spec_op, member, tree) = match occ.call_class()? {
            CallClass::PinNow {
                spec_op_sym,
                impl_op_sym,
            } => (spec_op_sym, impl_op_sym, None),
            CallClass::ConcreteApplyWithin {
                spec_op_sym,
                fn_target_sym,
                resolved_tree,
                ..
            } => (spec_op_sym, fn_target_sym, resolved_tree),
            _ => return None,
        };
        if spec_op == member {
            return None;
        }
        // WI-20261204-41GH9 — a call TYPED AT THE PROVIDER the dispatch chose: a bracket naming
        // it binds the spec's `Self` to it (`Set.empty[Set = HashSet, T = Int64]()` is a
        // `HashSet[T = Int64]`), so the member's result is the call's value as it stands, and
        // the calls on it are pinned to the provider's members. Converted to the spec, the
        // value reached `HashSet.insert` as an instance and its body met no field `m`.
        if typed_at_member_provider(kb, occ, member) {
            return None;
        }
        let (Some(spec_info), Some(member_info)) = (
            crate::kb::op_info::lookup_operation_info(kb, spec_op),
            crate::kb::op_info::lookup_operation_info(kb, member),
        ) else {
            return None;
        };
        // WI-20261204-41GH9 (078 §3.4) — A CALL WITH NO VALUE OF ITS SPEC, answered by the
        // ladder and typed at the spec (`Set.empty[T = Int64]()` is a `Set[T = Int64]`): the
        // value is packed with the dictionary its dispatch built, which is the provider the
        // ladder chose with every slot it filled in silence — `SortedSet`'s `O` included, and
        // one the caller's own requirement answers inside a generic body, which no type
        // spells. Nothing is resolved again from the member's result type.
        let spec = spec_op_parent_sort(kb, spec_op);
        if let (Some(tree), Some(spec)) = (tree.as_ref(), spec) {
            let packs_at_spec = is_abstract_carrier_sort(kb, spec)
                && sort_functor_of_view(kb, &spec_info.return_type)
                    .is_some_and(|head| same_sort_canonical(kb, head, spec))
                && tree
                    .impl_sort()
                    .zip(impl_parent_of_op(kb, member))
                    .is_some_and(|(p, q)| same_sort_canonical(kb, p, q));
            if packs_at_spec {
                // WI-20261216-P0R3N — a provider giving an operation no single implementation
                // builds no dictionary: refused, naming the operation.
                if let Some((op, tie)) = instance_supplier_tie(kb, tree) {
                    let refused = tie.type_error(op, None, None).format(kb);
                    self.refuse(occ, site, refused);
                    return None;
                }
                return match ProjectionSyms::resolve(kb)
                    .and_then(|syms| emit_tree_as_projection(kb, self.chain, tree, &syms))
                {
                    Some(dict) => Some(InstanceConversion::Pack { dict }),
                    // The dispatch built a dictionary this body cannot hand on — one reading a
                    // requirement its scope does not hold. Refused, not converted again from
                    // the member's result, which is not the dictionary the call was answered by.
                    None => {
                        self.refuse(
                            occ,
                            site,
                            format!(
                                "`{}`'s value at `{}` is the dictionary its dispatch built, \
                                 which reads a requirement this scope does not hold",
                                kb.qualified_name_of(spec_op),
                                kb.qualified_name_of(spec),
                            ),
                        );
                        None
                    }
                };
            }
        }
        let mut member_result = member_result_at_call(kb, &member_info, spec_op, occ);
        if let (Some(tree), Some(spec)) = (tree.as_ref(), spec) {
            if let Some(filled) = provider_type_with_filled_slots(kb, &member_result, spec, tree) {
                member_result = filled;
            }
        }
        match conversion_between(
            kb,
            &member_result,
            &spec_info.return_type,
            None,
            self.chain,
            self.rigids,
        ) {
            Ok(c) => c,
            Err(why) => {
                self.refuse(occ, site, why);
                None
            }
        }
    }

    fn refuse(&mut self, occ: &Rc<NodeOccurrence>, site: &TypeErrorContext, why: String) {
        self.errors.push(TypeError::Other {
            site: TypeError::here(),
            span: Some(occ.span.span),
            context: site.clone(),
            expected: "one instance for a value used at an abstract type".into(),
            actual: why,
        });
    }
}

/// For a call classified through a provision (its resolved tree's provider `P`, spec `B`): the
/// index of `target`'s parameter at `B`'s carrier parameter and the type `P`'s provision binds
/// that carrier to, where that type is a sort with abstract values. `None` otherwise.
fn provision_carrier_slot(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    target: Symbol,
) -> Option<(usize, Value)> {
    let tree = match occ.call_class()? {
        CallClass::ConcreteApplyWithin {
            resolved_tree: Some(tree),
            ..
        } => tree,
        _ => return None,
    };
    let provider = tree.impl_sort()?;
    let spec = tree.spec_sort();
    let carrier_param = spec_carrier_param(kb, spec)?;
    let view = provider_spec_view_bindings(kb, provider, spec)?;
    let name = kb.local_name_of(carrier_param).to_owned();
    let at = view
        .iter()
        .find(|(k, _)| kb.local_name_of(*k) == name)
        .map(|(_, v)| v.clone())?;
    let head = sort_functor_of_view(kb, &at)?;
    let head = kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head));
    if !is_abstract_carrier_sort(kb, head) {
        return None;
    }
    let info = crate::kb::op_info::lookup_operation_info(kb, target)?;
    let index = receiver_param_index(kb, &info.params, spec)?;
    Some((index, at))
}

/// The variable a binder pattern binds, where it binds one plainly (`x`, `x: T`).
pub(super) fn pattern_var(pattern: &Rc<NodeOccurrence>) -> Option<Symbol> {
    match pattern.as_pattern()? {
        Pattern::Var { name } => Some(*name),
        _ => None,
    }
}

/// Is `functor` the constructor a list literal is read as in an operation body?
fn is_list_literal_functor(kb: &KnowledgeBase, functor: Symbol) -> bool {
    kb.qualified_name_of(functor) == "anthill.reflect.ListLiteral"
}

/// Proposal 074 §1.1, §2 — the refusal of a spec application written where a dictionary of
/// that spec is expected (`add2(Additive[T = Int64], 2, 3)` over `x: Additive`): a spec
/// application is a type wherever it is written, and a dictionary is written
/// `Dictionary.instance[Additive[T = Int64]]()` ([`dictionary_instance_call`]). Proposal 073
/// part 2 read it as the instance there, one written form with two meanings. `None` where the
/// node is no such application — nothing or a `Type` expected, another sort written — and it
/// is the type value it spells.
pub(super) fn spec_application_where_a_dictionary_is_expected(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    head: Symbol,
    expected: Option<&Value>,
) -> Option<TypeError> {
    let spec = match extract_type(kb, expected?) {
        TypeExtractor::SortRef(s) => s,
        TypeExtractor::Parameterized { base, .. } => base,
        _ => return None,
    };
    let spec = kb.canonical_sort_sym(spec);
    if kb.canonical_sort_sym(head) != spec || spec_over_parameter(kb, spec).is_none() {
        return None;
    }
    let written = crate::persistence::print::TermPrinter::new(kb).print_occurrence(occ);
    Some(TypeError::Other {
        site: TypeError::here(),
        span: Some(occ.span.span),
        context: TypeErrorContext::SpecInstance { spec },
        expected: format!(
            "a dictionary of `{}`, written `Dictionary.instance[{written}]()`",
            kb.local_name_of(spec)
        ),
        actual: format!(
            "the type `{written}`: a spec application is a type wherever it is written \
             (proposal 074 §1.1)"
        ),
    })
}

/// Proposal 074 §2 — `Dictionary.instance[S]()`, a built-in with no definition in the
/// language, as `TypeValue.type_value` is: the dictionary of the spec application `S`, typed
/// `S`. Its bracket is read by a rule of its own: its one positional entry binds `S`, and
/// every key names a provider by the spec's short name (`[Additive[T = Meters], Additive =
/// MetersAdd]`), as a call of the spec's operation names one (kernel-language §5.4); without
/// a positional entry `S` is the type the call is expected at, a type parameter of the body at
/// its rigid. The dictionary is built here, at load, and stamped on the call
/// ([`InstanceConversion::BuiltDictionary`]), which eval delivers in place of a call: at a
/// known type the provider §8.7's order selects (group one), at a type rigid under a clause
/// the clause's own (group two).
///
/// A sort with operations and no parameter has one type, and its provider is chosen there; a
/// sort with a dictionary that nothing provides is its own provider, the dictionary of its own
/// bodies — a module's, and one with parameters named so here (proposal 074 stage 3).
///
/// Refused, each naming why: an argument; the receiver spelling `Dictionary[S = …].instance()`;
/// `S` fixed by nothing; a data sort, an abstract sort with values of its own, and one whose
/// chain declares no operation (whose values are its providers'); an application leaving a
/// slot of a parameter open, at any depth; a key naming no provider of the spec; an `S` no
/// provision answers; and a sort nothing provides one of whose operations has nothing to run.
#[allow(clippy::too_many_arguments)]
pub(super) fn dictionary_instance_call(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    occ: &Rc<NodeOccurrence>,
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    span: Option<Span>,
    expected: Option<&Value>,
) -> Result<TypeResult, TypeError> {
    let refuse = |expected: String, actual: String| TypeError::Other {
        site: TypeError::here(),
        span,
        context: TypeErrorContext::DictionaryInstance,
        expected,
        actual,
    };
    if !pos_args.is_empty() || !named_args.is_empty() {
        return Err(refuse(
            "no argument: `Dictionary.instance[S]()` takes its spec application in its \
             bracket"
                .into(),
            format!("{} argument(s)", pos_args.len() + named_args.len()),
        ));
    }
    if let Some(recv) = call_recv_type_of(occ) {
        let recv = type_display_name_value(kb, recv);
        return Err(refuse(
            "the spec application in `instance`'s bracket, `Dictionary.instance[Spec[…]]()`"
                .into(),
            format!("the receiver `{recv}`, which binds no `S` of the built-in"),
        ));
    }
    let entries: Vec<(Option<Symbol>, Value)> =
        call_type_args_of(occ).map(<[_]>::to_vec).unwrap_or_default();
    let mut positional = entries.iter().filter(|(k, _)| k.is_none()).map(|(_, v)| v);
    let written = positional.next().cloned();
    if positional.next().is_some() {
        return Err(refuse(
            "one positional entry, the spec application `S`".into(),
            "two: every other entry of the bracket is a key naming a provider".into(),
        ));
    }
    let s_type = match (&written, expected) {
        // An alias in either is read through before it reaches here, on either carrier
        // (`an_alias_in_the_bracket_or_the_expected_type_is_the_application`).
        (Some(w), _) => written_type_at_body_rigids(kb, env, w),
        (None, Some(e)) => e.clone(),
        (None, None) => {
            return Err(refuse(
                "`S` fixed by the bracket or by the type the call is expected at".into(),
                "nothing fixes it: write `Dictionary.instance[Spec[…]]()`".into(),
            ));
        }
    };
    let shown = type_display_name_value(kb, &s_type);
    let (spec, bindings) = match extract_type(kb, &s_type) {
        TypeExtractor::SortRef(s) => (s, Vec::new()),
        TypeExtractor::Parameterized { base, bindings } => (base, bindings),
        _ => {
            return Err(refuse(
                "a spec application".into(),
                format!("`{shown}`, which names no sort{}", unfixed_tail(&written)),
            ));
        }
    };
    let spec = kb.canonical_sort_sym(spec);
    let name = kb.local_name_of(spec).to_owned();
    let why_none = match sort_class(kb, spec) {
        SortClass::Dictionary => None,
        SortClass::Data => Some(format!(
            "`{shown}`: `{name}` is a data sort, with constructors: its values are its own and it \
             has no dictionary of its operations; the dictionary of a spec it provides is \
             written at the spec (`Dictionary.instance[PartialEq[T = {name}]]()`)"
        )),
        SortClass::OwnValues => Some(format!(
            "`{shown}`: `{name}` is an abstract sort with values of its own, and a value typed \
             `{name}` is one of them, with its dictionary, not a dictionary"
        )),
        SortClass::OperationFree => Some(format!(
            "`{shown}`: nothing in `{name}`'s chain declares an operation, so it has no \
             dictionary: a value typed `{name}` is one of its providers', and a requirement of it \
             passes nothing at run time"
        )),
    };
    if let Some(why) = why_none {
        return Err(refuse("a spec application".into(), why));
    }
    // A sort with no parameter has one dictionary at its one type (proposal 074 stage 3):
    // its provider, chosen as any provider at one type is, or its own where nothing provides it.
    let params = kb.type_params_of_sort(spec);
    // Every parameter of the spec is written, with no slot open at any depth (`Additive[T =
    // List]` leaves `List`'s `T`): the dictionary is at the type its application names, and no
    // value chooses one (058 §3.9). Keyed as a written `requires` keys them, by short name.
    let mut keyed: Vec<(Symbol, Value)> = Vec::with_capacity(params.len());
    for short in params {
        let bound = bindings
            .iter()
            .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short)
            .map(|(_, ty)| ty.clone());
        // Proposal 074 stage 8 (H1): at a HIGHER-KINDED parameter the binding is a constructor,
        // whose open parameters are the slot's (`Mon[M = Option]`), BY NAME (WI-20261124-H31PJ):
        // written in full where it leaves the slot's names open with every binding it writes
        // determined. MEASURED before: `Dictionary.instance[Mon[M = Option]]()` refused, "leaves
        // `M` with a slot open".
        let slot_param = kb.type_param_sym_of(spec, &short);
        let slots: Vec<String> = slot_param
            .map(|p| kb.type_param_syms_of(p).to_vec())
            .unwrap_or_default()
            .iter()
            .map(|q| short_name_of(kb.local_name_of(*q)).to_string())
            .collect();
        let open = match &bound {
            None => Some("unwritten"),
            Some(ty) if !slots.is_empty() => match constructor_of(kb, ty) {
                Some(ctor) if slot_param.is_some_and(|p| constructor_fits_slot_names(kb, &ctor, p)) => ctor
                    .written
                    .iter()
                    .any(|(_, w)| {
                        let expanded = expand_sorts_deep(kb, w, SlotVar::Flexible);
                        !type_is_determined(kb, &expanded)
                    })
                    .then_some("with a slot open"),
                ctor => {
                    let left = match ctor.map(|c| c.open) {
                        Some(open) if !open.is_empty() => open
                            .iter()
                            .map(|o| format!("`{}`", short_name_of(kb.local_name_of(*o))))
                            .collect::<Vec<_>>()
                            .join(", "),
                        _ => "none".to_string(),
                    };
                    let wanted: Vec<String> = slots.iter().map(|q| format!("`{q}`")).collect();
                    return Err(refuse(
                        format!(
                            "a constructor leaving {} open at `{short}` (`{short}[{}]`)",
                            wanted.join(", "),
                            slots.join(", "),
                        ),
                        format!(
                            "`{shown}` binds `{short}` to `{}`, which leaves {left} open{}",
                            type_display_name_value(kb, ty),
                            unfixed_tail(&written)
                        ),
                    ));
                }
            },
            // Proposal 074 stage 8 (H5): `TypeValue` alone has an answer at a slot a type leaves
            // open, the type with the slot unwritten — `Dictionary.instance[TypeValue[T =
            // Option]]()` names `Option`. MEASURED before: refused, "leaves `T` with a slot open".
            Some(_) if type_value_spec_sym(kb).is_some_and(|tv| same_sort_canonical(kb, tv, spec)) => None,
            Some(ty) => {
                let expanded = expand_sorts_deep(kb, ty, SlotVar::Flexible);
                (!type_is_determined(kb, &expanded)).then_some("with a slot open")
            }
        };
        if let Some(how) = open {
            return Err(refuse(
                format!("every parameter of `{name}` written"),
                format!(
                    "`{shown}` leaves `{short}` {how}, and a dictionary is at the type its \
                     application names{}",
                    unfixed_tail(&written)
                ),
            ));
        }
        keyed.push((kb.intern(&short), bound.expect("an unwritten parameter returned above")));
    }
    let pin = match provider_key_pin(kb, spec, &entries) {
        Ok(pin) => pin,
        Err(why) => return Err(refuse(format!("a provider of `{name}`"), why)),
    };
    // A sort with a dictionary that nothing provides is its own provider, the dictionary of its
    // own bodies (proposal 074 stage 3), after a clause in scope: a module's is resolved as any
    // provider is, and one with parameters is named as its own here, where the bracket names it.
    // The first refusal is kept where the sort named as its own fails too: it is the search's.
    let dict = match build_spec_dictionary(kb, env, spec, keyed.clone(), pin.as_ref()) {
        Err(first) if pin.is_none() && provides_rows_of_spec(kb, spec).next().is_none() => {
            let own = InstanceSelection {
                spec_sort: spec,
                slot: SelectedSlot::Unnamed,
                provider: SelectedProvider::Witness(spec),
                slots: Vec::new(),
                args: Vec::new(),
            };
            build_spec_dictionary(kb, env, spec, keyed, Some(&own)).map_err(|_| first)
        }
        built => built,
    }
    .map_err(|why| refuse(format!("the dictionary of `{shown}`"), why))?;
    occ.set_instance_conversion(InstanceConversion::BuiltDictionary { dict });
    Ok(TypeResult::pure_value(s_type, env.clone(), Rc::clone(occ)))
}

/// Is `fn_sym` `anthill.realization.runtime.Dictionary.instance`, the built-in
/// [`dictionary_instance_call`] types?
pub(crate) fn is_dictionary_instance_op(kb: &KnowledgeBase, fn_sym: Symbol) -> bool {
    kb.qualified_name_of(fn_sym) == DICTIONARY_INSTANCE_QNAME
}

/// The built-in's qualified name — the one spelling of it, read by the C++ generator too.
pub const DICTIONARY_INSTANCE_QNAME: &str = "anthill.realization.runtime.Dictionary.instance";

/// The tail a refusal adds where `S` was taken from the expected type rather than written.
fn unfixed_tail(written: &Option<Value>) -> &'static str {
    if written.is_some() {
        ""
    } else {
        "; nothing fixes it here, and the bracket writes it: `Dictionary.instance[Spec[…]]()`"
    }
}

/// The provider a key of `Dictionary.instance`'s bracket names (`Additive = MetersAdd`), keyed
/// by the spec's short name, as a pin of `build_dep_projection`. `Ok(None)` where no key is
/// written; `Err` for a key naming another spec, or a sort that does not provide the spec.
fn provider_key_pin(
    kb: &mut KnowledgeBase,
    spec: Symbol,
    entries: &[(Option<Symbol>, Value)],
) -> Result<Option<InstanceSelection>, String> {
    let spec_short = short_name_of(kb.local_name_of(spec)).to_owned();
    let mut pin: Option<InstanceSelection> = None;
    for (key, value) in entries {
        let Some(key) = key else { continue };
        let key_short = short_name_of(kb.local_name_of(*key)).to_owned();
        if key_short != spec_short {
            return Err(format!(
                "the key `{key_short}`: a key of `Dictionary.instance`'s bracket names a \
                 provider by the spec's short name, `{spec_short} = …`"
            ));
        }
        if pin.is_some() {
            return Err(format!("`{spec_short}` named twice"));
        }
        let provider = sort_functor_of_view(kb, value)
            .map(|s| kb.canonical_sort_sym(s))
            .filter(|&s| kb.has_kind(s, crate::kb::SymbolKind::Sort));
        let Some(provider) = provider else {
            return Err(format!(
                "`{spec_short} = {}`, which names no sort",
                type_display_name_value(kb, value)
            ));
        };
        if !sort_provides(kb, provider, spec) {
            return Err(format!(
                "`{}`, which provides no `{spec_short}`",
                kb.local_name_of(provider)
            ));
        }
        // Proposal 074 stage 4: the provider's own type arguments as the key writes them.
        let args = witness_type_args(kb, provider, value);
        pin = Some(InstanceSelection {
            spec_sort: spec,
            slot: SelectedSlot::Unnamed,
            provider: SelectedProvider::Witness(provider),
            slots: Vec::new(),
            args,
        });
    }
    Ok(pin)
}

/// The dictionary of `spec` at `keyed` (every parameter written, keyed by short name), built
/// where it is written: by kernel-language §8.7's order at a known type, the clause's own under
/// `requires Additive[T = X]`, the parameter's under `x: Additive`; `pin` the provider a
/// bracket names. `Err` says why none is built.
fn build_spec_dictionary(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    spec: Symbol,
    keyed: Vec<(Symbol, Value)>,
    pin: Option<&InstanceSelection>,
) -> Result<TermId, String> {
    let chain = env.enclosing_frame_chain().clone();
    build_spec_dictionary_in(kb, &chain, env.param_rigids(), spec, keyed, pin)
}

/// Does a position typed at `sort` hold its provider — a sort with a dictionary, over a
/// parameter (`Desc[T = Int64]`) or with none (`Ticker`, proposal 074 stage 3)?
pub(crate) fn takes_a_provider(kb: &KnowledgeBase, sort: Symbol) -> bool {
    spec_over_parameter(kb, sort).is_some() || is_parameterless_dictionary_sort(kb, sort)
}

/// The bindings `ty`, an application of `spec`, writes for each parameter of `spec`, keyed by
/// short name as a written `requires` keys them; `None` where one is unwritten or left open.
fn keyed_bindings_of(kb: &mut KnowledgeBase, spec: Symbol, ty: &Value) -> Option<Vec<(Symbol, Value)>> {
    let bindings = match extract_type(kb, ty) {
        TypeExtractor::SortRef(_) => Vec::new(),
        TypeExtractor::Parameterized { bindings, .. } => bindings,
        _ => return None,
    };
    let mut keyed = Vec::new();
    for short in kb.type_params_of_sort(spec) {
        let bound = bindings
            .iter()
            .find(|(k, _)| short_name_of(kb.local_name_of(*k)) == short)
            .map(|(_, v)| v.clone())?;
        let expanded = expand_sorts_deep(kb, &bound, SlotVar::Flexible);
        if !type_is_determined(kb, &expanded) {
            return None;
        }
        keyed.push((kb.intern(&short), bound));
    }
    Some(keyed)
}

/// [`build_spec_dictionary`] in the frame `chain`, its body's rigids `rigids`.
fn build_spec_dictionary_in(
    kb: &mut KnowledgeBase,
    chain: &DictChain,
    rigids: &[(VarId, TermId)],
    spec: Symbol,
    keyed: Vec<(Symbol, Value)>,
    pin: Option<&InstanceSelection>,
) -> Result<TermId, String> {
    let (Some(view), Some(syms)) = (sort_view_value(kb, spec, keyed), ProjectionSyms::resolve(kb))
    else {
        return Err(
            "no dictionary can be built in this knowledge base: it holds no `anthill.reflect`"
                .into(),
        );
    };
    let dep = RequiresEntry {
        required_sort: spec,
        spec: view,
        supply: SupplySource::Required,
        binder: None,
    };
    let sub_chains: Vec<Vec<RequiresEntry>> = chain
        .iter()
        .map(|e| direct_requires_chain(kb, e.required_sort))
        .collect();
    let subst = Substitution::new();
    let sigma = SigmaCtx {
        subst: &subst,
        param_rigids: rigids,
    };
    let mut failure: Option<ResolutionResult> = None;
    let mut tie: Option<(Symbol, UnsuppliedDispatch)> = None;
    match build_dep_projection(
        kb,
        &dep,
        chain,
        &sub_chains,
        &syms,
        Some(&sigma),
        Some(&mut failure),
        Some(&mut tie),
        pin,
        false,
    ) {
        Some(dict) if tie.is_none() => Ok(dict),
        // What the provider supplies twice, said as the call by name says it: before, a tie
        // here read "no dictionary this scope can build or hold".
        _ => Err(match (tie, &failure) {
            (Some((spec_op, refusal)), _) => refusal.sentence(kb, spec_op),
            (None, Some(f)) => describe_resolution_failure(kb, f),
            (None, None) => "no dictionary this scope can build or hold".into(),
        }),
    }
}

/// Proposal 073 §3 — in a spec's own default body, a call of the spec's operation at the
/// body's own carrier (`size(c)` in `Holder.size2(c: C) = size(c)`) takes the instance the body
/// runs at: the dictionary the body was entered with (`__req_self`). The call's class, or `None`
/// for any other call: one outside the spec's own body, or at a carrier the call names.
#[allow(clippy::too_many_arguments)]
pub(super) fn call_at_own_instance(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    subst: &Substitution,
    op: &OperationInfoFull,
    fn_sym: Symbol,
    spec_sort: Symbol,
    pos_params: &[Option<usize>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
    pos_results: &[Result<TypeResult, TypeError>],
    named_results: &[Result<TypeResult, TypeError>],
) -> Option<CallClass> {
    let own = env.enclosing_sort()?;
    if !same_sort_canonical(kb, own, spec_sort) {
        return None;
    }
    // At the body's own carrier but another instance — another parameter fixed elsewhere (`G = F`
    // in `confused(c: C) -> F = wrapG(c)`): not the instance the body runs at, whose provider
    // this would read (proposal 074 stage 8 part 2; MEASURED: `"s"` where `Int64` is declared).
    if sibling_at_another_instance(kb, subst, env, spec_sort).is_some() {
        return None;
    }
    let carrier = spec_carrier_param(kb, spec_sort)?;
    let carrier_var = sort_type_params_as_pairs(kb, spec_sort)
        .iter()
        .find(|(p, _)| *p == carrier)
        .and_then(|(_, t)| declared_type_param_vid(kb, &Value::term(*t)))?;
    let rigid = env
        .param_rigids()
        .iter()
        .find(|(v, _)| *v == carrier_var)
        .map(|(_, r)| *r)?;
    let idx = receiver_param_index(kb, &op.params, spec_sort)?;
    let ty = supplied_arg_type(
        kb,
        &op.params,
        pos_params,
        idx,
        pos_results,
        named_args,
        named_results,
    )?;
    if !views_structurally_equal(kb, &ty, &Value::term(rigid)) {
        return None;
    }
    let syms = ProjectionSyms::resolve(kb)?;
    let req_self = kb.intern("__req_self");
    let dict = build_req_var_ref(kb, &syms, req_self);
    let short = short_name_of(kb.qualified_name_of(fn_sym)).to_owned();
    let op_short_sym = kb.intern(&short);
    Some(CallClass::DeferToDictionary {
        spec_op_sym: fn_sym,
        op_short_sym,
        dict,
    })
}
