//! WI-20261124-YFD7F S2 — THE EVIDENCE RULE: which argument of a rule-body goal a typed column
//! of its callee need not check, nor fill, again.
//!
//! A typed column `?x: B` of a relational clause runs two goals at every call
//! ([`install_typed_head_domain_goals`]): the guard in front of the body, and the fill after it,
//! which walks a ground value whole. A recursion on a part of a value its clause has already
//! checked walked that part again at every level — `mem(?x, ?l: List[T = Int64])` on its own
//! tail was quadratic in steps. What a call carries to its callee is the citation marker's
//! slots, one per requirement read of the callee's layout, and every fillable typed column
//! has a read (S1). So the caller says what it knows there: the slot `__trusted(d)`
//! ([`crate::kb::resolve::TRUSTED_READ`]) hands the column's dictionary AND the fact that the
//! argument conforms and that its generation is owned upstream; the callee's guard and fill
//! then run as no goal (S3, the resolver's body open).
//!
//! A call passes `__trusted` only for an argument the caller has ESTABLISHED, at a type that
//! is the callee's bound:
//!  * a typed column of the caller that has a fill — at the callee's bound itself, the
//!    caller's own check and fill cover it, or its caller's where it was trusted in turn, down
//!    to a clause that was handed a plain slot or none, whose fill runs: a query's goal, a
//!    host's call, a citation that hands no trust; at a type narrower than the bound, only
//!    where the bound's domain holds every value of the bound (below);
//!  * 077 S3b step 5 — a CHECK-ONLY column of the caller, which its typing typed at a type with
//!    no variable and which has its type's `check` and no fill, for a check-only column of the
//!    callee only ([`GoalEvidence`]). Its check covers the value: at an unbound argument it
//!    waits until the body binds it. A callee column with a fill that trusted it would drop
//!    the fill that generates the value, and the caller has no fill to generate it;
//!  * a part of an established value destructured by a committed `<=>` on the way to the
//!    goal — a conjunct of the clause, or of the branch of `|` the goal is in, never one of
//!    another branch (WI-20261124-C6VN0) — at the type of its field in the established type
//!    ([`field_type_at`]): `?t` of `?l <=> cons(head: ?, tail: ?t)`, `?l` a
//!    `List[T = Int64]`, is a `List[T = Int64]`; the root's fill fills every hole of it;
//!  * 077 S3b step 3 — the variable a bounded quantifier binds (`forall ?x in ?l`,
//!    `some ?x in ?l`), at the element type of the list it ranges over where that list is
//!    established: the quantifier is the conjunction, or the disjunction, of its instances in
//!    the clause's own frame (`resolve::step_bounded_quant`), so the list's fill covers each;
//!  * a literal, typed at load; and (077 S3b step 3) a nullary constructor of the bound's sort,
//!    and a construction of one whose every field the goal writes with an argument established
//!    at that field's type in the bound: `red`, `box(v: red)`, `box(v: ?c)` where `?c` is; a
//!    list literal whose every element is established at the element type, and a tuple whose
//!    every component is, at its own: `[red, ?c]`, `(red, 1)`. Only at a sort whose domain is
//!    derived from its constructors: a written domain may list fewer values than the sort has;
//!  * (077 S3b step 3) a call that holds no variable, of an operation with no type parameter
//!    that declares no effect, where its declared result type is the bound or narrower:
//!    `theRed()`. Its value is a value of that type (type preservation); the type the clause's
//!    typing met the call with at the column is not read. A generic operation's result is at
//!    the call's instance, which is not read here, and is not trusted. An operation that
//!    declares an effect may not reduce: a raise is caught at the bridge, and the call stays in
//!    the goal as written, where the callee's guard refutes it.
//!
//! The established type is the one the CHECK established — the caller column's stored bound
//! and the fields of it — never the typer's stamp at the goal, which the goal's own column
//! may have unified into the argument (`?l: List[T = ?e]` passed to a `List[T = Int64]`
//! column reads `?e` as `Int64` there, and the caller's check admits a `List[T = String]`).
//! It matches the callee's bound where that is ground and the established type is ground
//! and compatible with it — the bound itself, or (077 S3b step 3) a narrower type only where the
//! bound's domain holds every value of the bound: a written domain may refute a value of a sort
//! that refines it, which the caller's check at the refining sort admitted (`circle(r: 2)` of
//! `Circle`, at `Shape` over `fill(circle(r: 1))`). Where the bound mentions a variable: in a
//! goal of the clause's own relation that reaches the clause itself, at the bound with the same
//! variables (memU's `List[T = ?e]` on its own tail), and (077 S3b step 3) at the type the goal
//! fixes the bound at, where the goal's column types ([`stamp_goal_column_types`]) put each of
//! its variables at a type with no variable: `Wrap[T = Bool].el(true)` over `rule el(?x: T)` in
//! `sort Wrap[T]` is at `Bool`. That type is the CALLEE's side, the type its check and fill
//! would run at; what the argument is established at is still the caller's check's. A type
//! there with no domain (`M` at `Map[K = String, V = Int64]`, an interface) is passed as it is
//! (077 S3.3) and not trusted: a trusted slot always wraps a dictionary (060.1 §8.18). Every
//! other argument is passed what it was before: a check.
//!
//! 077 S3b step 3 — a goal under a negation, a bounded quantifier or a `forall … -:` is on the
//! path as a conjunct is. `not` runs once its goal is ground (`resolve::step_naf`), so a value
//! the clause established is a ground one there, which the clause's own fill walks after the
//! body whatever the negation answered; a bounded quantifier's instances are goals of the
//! clause's frame; and a `forall … -:` runs its consequents as goals of the clause, its
//! binders rigid witnesses nothing establishes and its antecedents assumptions, not goals.
//!
//! NOT COVERED, each keeping its check: a variable no goal of the clause established; a call
//! with a variable, of a generic operation, or of one that declares an effect; a goal of a
//! clause holding a cut; a query's
//! goal; a column with no fill (no domain, or a bound that states a requirement), which has no
//! read to route to.
//!
//! An operation body's citation is trusted where its argument binds the column, by another
//! rule: the argument is a value of the body, at the column's type or narrower as the typer
//! checked it ([`super::relation`], `citation_requirement_routes`).

use super::*;

/// What clause `rid` has established of its variables on the way to one of its goals
/// ([`GoalEvidence::at_goal`]): each variable's type, as its check established it, closed in the
/// clause's frame.
#[derive(Clone)]
pub(super) struct Evidence {
    types: HashMap<u32, Value>,
}

/// 077 S3b step 5 — what clause `rid` has established on the way to one of its goals, for each
/// kind of column of the callee: a check-only column of the clause establishes its type for a
/// check-only callee column only (the module doc).
pub(super) struct GoalEvidence {
    /// From the clause's columns with a fill, and what follows from them on the way to the goal.
    filled: Evidence,
    /// From its check-only columns too: what a check-only callee column reads.
    checked: Evidence,
}

impl GoalEvidence {
    /// What clause `rid` has established on the way to its goal `site`; `None` where `site`
    /// stands under a goal other than a conjunction, a disjunction, a negation, a bounded
    /// quantifier or a `forall … -:`'s consequents ([`path_to_goal`]), where nothing the clause
    /// established is carried to it, where the clause holds a cut, and where `site` is no goal
    /// of the clause's body at all.
    pub(super) fn at_goal(kb: &mut KnowledgeBase, rid: RuleId, site: &Rc<NodeOccurrence>) -> Option<Self> {
        let fd = find_dictionary_symbol(kb)?;
        let unify = kb.try_resolve_symbol("anthill.kernel.unify")?;
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
        // A CUT commits past whatever the clause's goals left open, and trust moves the
        // callee's fill to the clause's own, after the body: `once(len1(?l))` would commit to
        // `len1`'s first proof with the list's cells still open, and the clause's fill then
        // enumerate them all, where the callee's fill had committed to its first. A clause
        // holding a cut — `once`, an `if`, a priority rule expand to one — trusts nothing.
        if holds_a_cut(kb, &body) {
            return None;
        }
        let path = path_to_goal(kb, &body, site, unify)?;
        let bounds: Vec<(u32, Value)> = kb.rule_type_bounds(rid).to_vec();
        let mut filled: HashMap<u32, Value> = HashMap::new();
        let mut checked: HashMap<u32, Value> = HashMap::new();
        // The columns the typed-head pass gave a read: those with a fill, and the check-only.
        for goal in &body {
            // A parameter read (077 S3.3) is of a type variable, no column's.
            if !is_typed_head_domain_goal(kb, goal) || is_domain_param_read(kb, goal) {
                continue;
            }
            let Some(Expr::Apply { functor, pos_args, .. }) = goal.as_expr() else {
                continue;
            };
            if *functor != fd {
                continue;
            }
            let Some(Expr::Var(Var::DeBruijn(d))) = pos_args.get(2).and_then(|a| a.as_expr()) else {
                unreachable!("a typed column's read is of its column variable");
            };
            let Some((_, bound)) = bounds.iter().find(|(b, _)| b == d) else {
                unreachable!("a typed column's read is of a column with a bound");
            };
            let ty = dealiased(kb, bound);
            if !kb.is_check_only_bound(rid, *d) {
                filled.insert(*d, ty.clone());
            }
            checked.insert(*d, ty);
        }
        let any_check_only = checked.len() > filled.len();
        let filled = Evidence::along(kb, &path, filled);
        let checked = if any_check_only { Evidence::along(kb, &path, checked) } else { filled.clone() };
        Some(GoalEvidence { filled, checked })
    }

    /// The evidence the column at De Bruijn index `column` of the callee's clause `callee` reads:
    /// a check-only column reads the clause's check-only columns too.
    fn for_column(&self, kb: &KnowledgeBase, callee: RuleId, column: u32) -> &Evidence {
        if kb.is_check_only_bound(callee, column) {
            &self.checked
        } else {
            &self.filled
        }
    }
}

impl Evidence {
    /// What the clause's columns establish, `types`, carried through the `<=>` goals on `path`
    /// and the binders of the quantifiers the goal stands in, to a fixpoint: each pass that types
    /// no new variable ends it.
    fn along(kb: &mut KnowledgeBase, path: &GoalPath, mut types: HashMap<u32, Value>) -> Self {
        loop {
            let known = types.len();
            for goal in &path.unifications {
                let Some(Expr::Apply { pos_args, .. }) = goal.as_expr() else {
                    continue;
                };
                let [left, right] = pos_args.as_slice() else {
                    continue;
                };
                if let Some(t) = var_type(&types, left) {
                    bind_pattern(kb, &mut types, &t, right);
                }
                if let Some(t) = var_type(&types, right) {
                    bind_pattern(kb, &mut types, &t, left);
                }
            }
            for (binder, collection) in &path.binders {
                if types.contains_key(binder) {
                    continue;
                }
                if let Some(element) = var_type(&types, collection).and_then(|t| list_element_type(kb, &t)) {
                    types.insert(*binder, element);
                }
            }
            if types.len() == known {
                break;
            }
        }
        Evidence { types }
    }

    /// The type `arg`, an argument of the goal, is established at where it is a variable the
    /// clause established.
    fn var_established(&self, arg: &Rc<NodeOccurrence>) -> Option<Value> {
        var_type(&self.types, arg)
    }

    /// 077 S3b step 3 — does `arg`, an argument the goal writes, conform to `ty`, a type with no
    /// variable, by what the clause established on the way to the goal? A variable the clause
    /// established at a type with no variable that is `ty`, or narrower where `ty`'s domain holds
    /// every value of it ([`domain_holds_every_value`]); a literal of a sort that is `ty` or
    /// narrower, where that domain does; a nullary constructor of `ty`'s sort; a construction of
    /// one whose every field the goal writes with an argument that conforms to the field's type
    /// in `ty`; a list
    /// literal whose every element conforms to `ty`'s element type; a tuple whose every
    /// component conforms to its own; a call with no variable of an operation with no type
    /// parameter and no effect whose declared result type is `ty` or narrower. Anything else
    /// does not: a variable the clause did not establish, a call with a variable, of a generic
    /// operation or of one that declares an effect, a construction that leaves a field
    /// unwritten (the loader gives it a fresh variable, a hole no check of the caller covers),
    /// a constructor of another sort than `ty`'s.
    fn conforms(&self, kb: &mut KnowledgeBase, arg: &Rc<NodeOccurrence>, ty: &Value) -> bool {
        let Some(expr) = arg.as_expr() else {
            return false;
        };
        match expr {
            Expr::Var(Var::DeBruijn(d)) => {
                let Some(established) = self.types.get(d).cloned() else {
                    return false;
                };
                let Ok(term) = crate::kb::node_occurrence::value_to_term(kb, &established) else {
                    return false;
                };
                if term_mentions_var(kb, term) || !types_compatible(kb, &mut Substitution::new(), &established, ty) {
                    return false;
                }
                // At `ty` itself the caller's check is the callee's. At a narrower type it says
                // only that the value is of `ty`, as a constructor does: over `Shape`'s written
                // domain `fill(circle(r: 1))`, `circle(r: 2)` is a `Circle`, which refines
                // `Shape`, and `Shape`'s check refutes it.
                crate::kb::term_view::views_structurally_equal(kb, &established, ty) || domain_holds_every_value(kb, ty)
            }
            // A literal says only that the value is of its sort, as a constructor does, so it is
            // evidence only where the domain at `ty` holds every value of `ty` (kernel-language
            // §5.3). No program reaches a literal at a type where it does not, and no row drives
            // the test: a literal's sort is a sealed standard-library primitive, the standard
            // library writes no domain, and providing a spec makes no subtype.
            Expr::Const(lit) => {
                let sort = literal_sort(kb, lit);
                types_compatible(kb, &mut Substitution::new(), &sort, ty) && domain_holds_every_value(kb, ty)
            }
            Expr::Ref(ctor) if kb.entity_field_types(*ctor).is_some_and(|f| f.is_empty()) => {
                self.construction_conforms(kb, *ctor, &[], &[], ty)
            }
            // A tuple: each component the type has, written once — a positional one at its
            // position, a named one by its label — and each conforming to the component's type.
            Expr::TupleLit { positional, named } => {
                let Some(components) = schema_fields(kb, ty) else {
                    return false;
                };
                if components.len() != positional.len() + named.len() {
                    return false;
                }
                let (positional, named) = (positional.clone(), named.clone());
                components.iter().enumerate().all(|(i, (label, component))| {
                    let written = if i < positional.len() {
                        crate::intern::is_positional_label_at(kb.local_name_of(*label), i)
                            .then(|| Rc::clone(&positional[i]))
                    } else {
                        named.iter().find(|(n, _)| n == label).map(|(_, a)| Rc::clone(a))
                    };
                    written.is_some_and(|a| self.conforms(kb, &a, component))
                })
            }
            _ => match expr_call_parts(expr) {
                Some((ctor, pos_args, named_args)) if kb.sort_of_constructor(ctor).is_some() => {
                    let (pos_args, named_args) = (pos_args.to_vec(), named_args.to_vec());
                    self.construction_conforms(kb, ctor, &pos_args, &named_args, ty)
                }
                // A call that holds no variable: its value is ground where the goal runs, and is
                // a value of the operation's declared result type (type preservation). Only that
                // type is read, never the call's type as the clause's typing met it with the
                // column, which the column's own type may have narrowed. A generic operation's
                // result is at the call's instance, which is not read here, so it is not trusted.
                Some((op, _, _)) if !holds_a_variable(arg) => {
                    let Some(info) = crate::kb::op_info::lookup_operation_info(kb, op) else {
                        return false;
                    };
                    // An operation that declares an effect may not reduce: a raise inside the
                    // body is caught at the bridge, and the call stays in the goal as written.
                    // The callee's guard is what refutes it there (`isColour(boom())` answers
                    // nothing); trusted, nothing would, and the goal would hold.
                    if !info.type_params.is_empty() || !info.effects.is_empty() {
                        return false;
                    }
                    let result = dealiased(kb, &info.return_type);
                    let Ok(term) = crate::kb::node_occurrence::value_to_term(kb, &result) else {
                        return false;
                    };
                    !term_mentions_var(kb, term)
                        && types_compatible(kb, &mut Substitution::new(), &result, ty)
                        && domain_holds_every_value(kb, ty)
                }
                _ => false,
            },
        }
    }

    /// [`Self::conforms`] for a construction of `ctor`: `ctor` is a constructor of `ty`'s sort,
    /// whose domain is derived from its constructors, and each of its fields is written, with an
    /// argument that conforms to the field's type in `ty` — the sort's parameters at `ty`'s
    /// arguments, as the loader reads a fact's field.
    fn construction_conforms(
        &self,
        kb: &mut KnowledgeBase,
        ctor: Symbol,
        pos_args: &[Rc<NodeOccurrence>],
        named_args: &[(Symbol, Rc<NodeOccurrence>)],
        ty: &Value,
    ) -> bool {
        let Some(sort) = kb.sort_of_constructor(ctor) else {
            return false;
        };
        if sort_functor_of_view(kb, ty).map(|s| kb.canonical_sort_sym(s)) != Some(kb.canonical_sort_sym(sort)) {
            return false;
        }
        // A constructor says the value is in the sort's domain only where the domain is derived
        // from the constructors. A written one may list fewer: over `fill(hr)`, `fill(hg)` the
        // check refutes `hb`, which `Hue` declares.
        if kb.domain_answer(sort) != Some(crate::kb::DomainAnswer::MadeRules) {
            return false;
        }
        let Some(fields) = kb.entity_field_types(ctor).map(<[_]>::to_vec) else {
            return false;
        };
        let args: Vec<(Symbol, Value)> = parametric_view_parts(kb, ty).map(|(_, a)| a.into_vec()).unwrap_or_default();
        let mut at_ty = Substitution::new();
        for (param, value) in &args {
            if let Some(vid) = type_param_vid_in_sort(kb, sort, *param) {
                at_ty.bind_value(kb, vid, value.clone());
            }
        }
        let Some(at_fields) = arguments_at_fields(kb, &fields, pos_args, named_args) else {
            return false;
        };
        for ((_, field_ty), arg) in fields.iter().zip(at_fields) {
            let Some(arg) = arg else {
                return false;
            };
            // The field's type in `ty`: a parameter of the sort is its argument there, and the
            // sort at its own parameters is `ty` (`cons`'s `tail`), as a destructured field is
            // read ([`field_type_at`]); any other field type with the sort's parameters put at
            // `ty`'s arguments, where that leaves no variable.
            let field_ty = match field_type_at(kb, sort, field_ty, ty, &args) {
                Some(at) => at,
                None => {
                    let walked = walk_type_value(kb, &at_ty, field_ty);
                    let Ok(term) = crate::kb::node_occurrence::value_to_term(kb, &walked) else {
                        return false;
                    };
                    if term_mentions_var(kb, term) {
                        return false;
                    }
                    walked
                }
            };
            if !self.conforms(kb, &arg, &field_ty) {
                return false;
            }
        }
        true
    }
}

/// 077 S3b step 3 — does the domain at `ty` hold every value of `ty`? Where every sort `ty`
/// reaches — through its arguments, a tuple's components, and its constructors' field types —
/// has a domain derived from its constructors, one of a sort with no constructors, a primitive
/// type's, or none. Not where one is
/// WRITTEN by a program: a written domain may list fewer values than its sort has (over `fill(hr)`,
/// `fill(hg)` the check refutes `hb`, which `Hue` declares), and a sort whose field is at such a
/// sort is checked through it (`entity Palette(main: Hue)`). A value the typer has at `ty` is
/// then in its domain, and the column's check of it is owed nothing. `false` for a type with a
/// variable: what it is at is not known here.
///
/// A PRIMITIVE TYPE'S WRITTEN DOMAIN HOLDS EVERY VALUE OF THE TYPE (proposal 077 S4). Its
/// values are literals, which the typer types by their kind (`true` is a `Bool`, `3` an
/// `Int64`), and its domain is the one the standard library writes for it (`bool.anthill`: `rule
/// fill(true) :- true`, `rule fill(false) :- true`; `int64.anthill`: `rule check(?x) :-
/// is_int64(?x)`, the test of an `Int64` literal, and the three types beside it alike). The
/// two are held to agree by the library's text, as they were by the Rust code that made these
/// domains until S4, and by a test that drives it
/// (`wi_v69ps_s4_primitive_domains_test`). NOTHING HERE CHECKS THE BLOCK: under a library whose
/// `Bool` leaves `false` out, a typechecked `false` is trusted at a typed column and passes with
/// no test, while the same value asked as a query has no answer (that file's
/// `a_block_that_leaves_false_out_answers_true_alone` pins it). Read as any written domain,
/// a primitive type's would take the answer `false` here to every type that reaches it, and each
/// typechecked value passed at one would be checked again when the program runs. The rule goes
/// with the mark of a trusted call, when the rewrite of proposal 060 is built
/// (WI-20261221-KRBX3, S3.2 and S4): there the load runs a written domain's `check` on each
/// value a program writes (060 §8), and nothing asks this.
pub(super) fn domain_holds_every_value(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    let Ok(top) = crate::kb::node_occurrence::value_to_term(kb, ty) else {
        return false;
    };
    if term_mentions_var(kb, top) {
        return false;
    }
    let mut stack = vec![top];
    let mut seen: HashSet<Symbol> = HashSet::new();
    while let Some(t) = stack.pop() {
        let heads = std::cell::RefCell::new(Vec::new());
        term_any_subterm(kb, t, &|_, term| {
            if let Term::Ref(s) | Term::Fn { functor: s, .. } = term {
                heads.borrow_mut().push(*s);
            }
            false
        });
        for head in heads.into_inner() {
            if !seen.insert(head) {
                continue;
            }
            match kb.domain_answer(head) {
                Some(crate::kb::DomainAnswer::WrittenRules(_))
                    if !crate::kb::load::is_prelude_sort_qn(
                        kb.qualified_name_of(kb.canonical_sort_sym(head)),
                    ) =>
                {
                    return false
                }
                // A sort parameter in a field type stands for the argument `ty` writes, which
                // the walk reads where it is written.
                _ => {
                    for ctor in kb.constructors_of_sort(head) {
                        for (_, field_ty) in kb.entity_field_types(ctor).map(<[_]>::to_vec).unwrap_or_default() {
                            let Ok(field) = crate::kb::node_occurrence::value_to_term(kb, &field_ty) else {
                                return false;
                            };
                            stack.push(field);
                        }
                    }
                }
            }
        }
    }
    true
}

/// Does `node` hold a variable, at any depth?
fn holds_a_variable(node: &Rc<NodeOccurrence>) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = vec![Rc::clone(node)];
    while let Some(n) = stack.pop() {
        let Some(expr) = n.as_expr() else { continue };
        if matches!(expr, Expr::Var(_)) {
            return true;
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    false
}

/// The argument a construction writes at each of `fields`, in declared order: a field written by
/// name is that argument, and the positional ones fill the fields no name writes, in order.
/// `None` where an argument is left over — a positional one past the fields, or a name no field
/// has.
fn arguments_at_fields(
    kb: &KnowledgeBase,
    fields: &[(Symbol, Value)],
    pos_args: &[Rc<NodeOccurrence>],
    named_args: &[(Symbol, Rc<NodeOccurrence>)],
) -> Option<Vec<Option<Rc<NodeOccurrence>>>> {
    if named_args
        .iter()
        .any(|(k, _)| !fields.iter().any(|(name, _)| kb.local_name_of(*name) == kb.local_name_of(*k)))
    {
        return None;
    }
    let mut positional = pos_args.iter();
    let at_fields = fields
        .iter()
        .map(|(name, _)| {
            named_args
                .iter()
                .find(|(k, _)| kb.local_name_of(*k) == kb.local_name_of(*name))
                .map(|(_, a)| Rc::clone(a))
                .or_else(|| positional.next().cloned())
        })
        .collect();
    positional.next().is_none().then_some(at_fields)
}

/// 077 S3b step 3 — the element type of `ty` where it is a list type (`List[T = E]` is `E`): the
/// type of `cons`'s `head` in it, read as a destructured field is ([`field_type_at`]).
fn list_element_type(kb: &mut KnowledgeBase, ty: &Value) -> Option<Value> {
    let cons = kb.try_resolve_symbol("anthill.prelude.List.cons")?;
    let sort = kb.sort_of_constructor(cons)?;
    if sort_functor_of_view(kb, ty).map(|s| kb.canonical_sort_sym(s)) != Some(kb.canonical_sort_sym(sort)) {
        return None;
    }
    let fields = kb.entity_field_types(cons)?.to_vec();
    let (_, head_ty) = fields.iter().find(|(name, _)| kb.local_name_of(*name) == "head")?;
    let args: Vec<(Symbol, Value)> = parametric_view_parts(kb, ty).map(|(_, a)| a.into_vec()).unwrap_or_default();
    field_type_at(kb, sort, head_ty, ty, &args)
}

/// Does `body` hold a cut, at any depth?
fn holds_a_cut(kb: &KnowledgeBase, body: &[Rc<NodeOccurrence>]) -> bool {
    let mut stack: Vec<Rc<NodeOccurrence>> = body.to_vec();
    while let Some(node) = stack.pop() {
        if kb.get_builtin_view(&Value::Node(Rc::clone(&node))) == Some(crate::kb::resolve::BuiltinTag::Cut) {
            return true;
        }
        if let Some(expr) = node.as_expr() {
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
        }
    }
    false
}

/// The established type of `side`, where it is a variable of the clause.
fn var_type(types: &HashMap<u32, Value>, side: &Rc<NodeOccurrence>) -> Option<Value> {
    match side.as_expr()? {
        Expr::Var(Var::DeBruijn(d)) => types.get(d).cloned(),
        _ => None,
    }
}

/// `ty` with the alias at its head read as its target, as the typed-head pass reads a bound.
fn dealiased(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    let t = crate::kb::node_occurrence::value_to_term(kb, ty).expect("a bound is a type, which has a term");
    Value::term(dealias_type(kb, t))
}

/// Type the variables of `pattern`, a side of a `<=>` whose other side is established at `ty`:
/// a variable at `ty` itself, the first type it is given; a construction of a constructor of
/// `ty`'s sort, each argument at its field's type in `ty` ([`field_type_at`]), where the field
/// says one. Anything else — an operation's call, a list literal, a constructor of another sort
/// — types nothing.
fn bind_pattern(kb: &mut KnowledgeBase, types: &mut HashMap<u32, Value>, ty: &Value, pattern: &Rc<NodeOccurrence>) {
    let Some(expr) = pattern.as_expr() else { return };
    if let Expr::Var(Var::DeBruijn(d)) = expr {
        types.entry(*d).or_insert_with(|| ty.clone());
        return;
    }
    let Some((ctor, pos_args, named_args)) = expr_call_parts(expr) else {
        return;
    };
    let Some(fields) = kb.entity_field_types(ctor).map(<[_]>::to_vec) else {
        return;
    };
    let Some(sort) = kb.sort_of_constructor(ctor) else {
        return;
    };
    if sort_functor_of_view(kb, ty).map(|s| kb.canonical_sort_sym(s)) != Some(kb.canonical_sort_sym(sort)) {
        return;
    }
    let args: Vec<(Symbol, Value)> = parametric_view_parts(kb, ty)
        .map(|(_, args)| args.into_vec())
        .unwrap_or_default();
    let (pos_args, named_args) = (pos_args.to_vec(), named_args.to_vec());
    // A field written by name is that argument; the positional ones fill the fields no name
    // writes, in declared order.
    let mut positional = pos_args.iter();
    let at_fields: Vec<Option<Rc<NodeOccurrence>>> = fields
        .iter()
        .map(|(name, _)| {
            named_args
                .iter()
                .find(|(k, _)| kb.local_name_of(*k) == kb.local_name_of(*name))
                .map(|(_, a)| Rc::clone(a))
                .or_else(|| positional.next().cloned())
        })
        .collect();
    for ((_, fty), arg) in fields.iter().zip(at_fields) {
        let Some(arg) = arg else { continue };
        if let Some(field_ty) = field_type_at(kb, sort, fty, ty, &args) {
            bind_pattern(kb, types, &field_ty, &arg);
        }
    }
}

/// What stands on the path from the top of a clause's body to one of its goals
/// ([`path_to_goal`]).
struct GoalPath {
    /// The `<=>` goals of every conjunction the goal stands in.
    unifications: Vec<Rc<NodeOccurrence>>,
    /// The bounded quantifiers the goal stands in, each as its binder's variable and the
    /// collection it ranges over.
    binders: Vec<(u32, Rc<NodeOccurrence>)>,
}

/// The path from the top of `goals` (a conjunction) to `site`: the `<=>` conjuncts of every
/// conjunction it stands in, through the branch of each `|` it is in and (077 S3b step 3) into
/// the goal of a `not`, the body of a bounded quantifier (`forall ?x in l`, `some ?x in l`) and
/// the consequents of a `forall … -:` (the module doc says why each carries what the clause
/// established). `None` where `site` is reached through any other goal, or not at all.
fn path_to_goal(
    kb: &KnowledgeBase,
    goals: &[Rc<NodeOccurrence>],
    site: &Rc<NodeOccurrence>,
    unify: Symbol,
) -> Option<GoalPath> {
    use crate::kb::resolve::BuiltinTag;
    let mut flat: Vec<Rc<NodeOccurrence>> = Vec::new();
    for goal in goals {
        conjuncts(kb, goal, &mut flat);
    }
    let mut path = GoalPath {
        unifications: flat
            .iter()
            .filter(|g| matches!(g.as_expr(), Some(Expr::Apply { functor, pos_args, .. }) if *functor == unify && pos_args.len() == 2))
            .cloned()
            .collect(),
        binders: Vec::new(),
    };
    for goal in &flat {
        if Rc::ptr_eq(goal, site) {
            return Some(path);
        }
        let Some((functor, pos_args, _)) = goal.as_expr().and_then(expr_call_parts) else {
            continue;
        };
        // What the goal holds that `site` may be in: each a list of goals, and the binder the
        // goals are under where it is a bounded quantifier's.
        let inner: Vec<(Vec<Rc<NodeOccurrence>>, Option<(u32, Rc<NodeOccurrence>)>)> =
            match (kb.builtin_of(functor), pos_args) {
                // A disjunction (a conjunction was flattened above): the branch `site` is in.
                _ if kb.is_goal_connective(functor, pos_args.len()) => {
                    pos_args.iter().map(|branch| (vec![Rc::clone(branch)], None)).collect()
                }
                (Some(BuiltinTag::Not), [negand]) => vec![(vec![Rc::clone(negand)], None)],
                (Some(BuiltinTag::ForallIn | BuiltinTag::SomeIn), [binder, collection, body]) => {
                    let binder = match binder.as_expr() {
                        Some(Expr::Var(Var::DeBruijn(d))) => Some((*d, Rc::clone(collection))),
                        _ => None,
                    };
                    vec![(tuple_goals(kb, body), binder)]
                }
                (Some(BuiltinTag::ForallImpl), [_, _, consequents]) => vec![(tuple_goals(kb, consequents), None)],
                _ => continue,
            };
        for (goals, binder) in inner {
            if let Some(more) = path_to_goal(kb, &goals, site, unify) {
                path.unifications.extend(more.unifications);
                path.binders.extend(binder);
                path.binders.extend(more.binders);
                return Some(path);
            }
        }
    }
    None
}

/// The goals of a quantifier's body, a `tuple(…)` of them as the loader writes it
/// (`resolve::unwrap_tuple_args` reads it the same way); the node itself where it is no tuple.
fn tuple_goals(kb: &KnowledgeBase, body: &Rc<NodeOccurrence>) -> Vec<Rc<NodeOccurrence>> {
    match body.as_expr().and_then(expr_call_parts) {
        Some((functor, pos_args, _)) if kb.local_name_of(functor) == "tuple" => pos_args.to_vec(),
        _ => vec![Rc::clone(body)],
    }
}

/// The slot a goal of clause `rid` passes the typed column whose `SortDomain` read is `read`, of
/// the callee's clause `callee`, where the evidence rule trusts the argument at it: `__trusted(d)`,
/// `d` the dictionary the goal's bracket built for the column where it built one (`bracket`),
/// else the dictionary built at load of the bound where it is ground or of the type the goal
/// fixes it at, else the caller's own read of the same column. `None` where it does not, and for
/// a read that is no typed column's.
pub(super) fn trusted_slot(
    kb: &mut KnowledgeBase,
    evidence: &GoalEvidence,
    rid: RuleId,
    site: &Rc<NodeOccurrence>,
    callee: RuleId,
    read: &Rc<NodeOccurrence>,
    bracket: Option<Value>,
) -> Option<Value> {
    if !is_typed_head_domain_goal(kb, read) || is_domain_param_read(kb, read) {
        return None;
    }
    let fd = find_dictionary_symbol(kb)?;
    let Some(Expr::Apply { pos_args, .. }) = read.as_expr() else {
        return None;
    };
    let Some(Expr::Var(Var::DeBruijn(column))) = pos_args.get(2).and_then(|a| a.as_expr()) else {
        return None;
    };
    let column = *column;
    let evidence = evidence.for_column(kb, callee, column);
    let bound = kb.rule_type_bounds(callee).iter().find(|(d, _)| *d == column)?.1.clone();
    let bound = dealiased(kb, &bound);
    let key = rule_head_var_slots(kb, callee).into_iter().find(|(_, _, d)| *d == column)?.0;
    let arg = goal_arg_at(kb, site, &key)?;
    let trusted = crate::kb::resolve::trusted_read_symbol(kb);
    let bound_term = crate::kb::node_occurrence::value_to_term(kb, &bound).expect("a bound has a term");
    let own_recursion = callee == rid
        && evidence
            .var_established(&arg)
            .is_some_and(|established| crate::kb::term_view::views_structurally_equal(kb, &established, &bound));
    let inner = if !term_mentions_var(kb, bound_term) {
        if !evidence.conforms(kb, &arg, &bound) {
            return None;
        }
        ground_domain_dictionary(kb, bound_term, crate::kb::fill_derive::DomainMember::Check)?
    } else if own_recursion {
        // At a bound with a variable, the clause's own column at its own variables: the
        // caller's read of it is the callee's, handed on.
        let Some(Expr::Var(Var::DeBruijn(d))) = requirement_read_out(kb, fd, read).and_then(|o| o.as_expr()) else {
            unreachable!("a typed column's read has a variable `out`");
        };
        let d = *d;
        kb.alloc(Term::Var(Var::DeBruijn(d)))
    } else {
        // 077 S3b step 3 — at a bound with a variable, the type the goal fixes it at, where
        // that has none: the type the callee's check and fill would run at.
        let at = column_bound_at_goal(kb, site, callee, &bound)?;
        let at_term = crate::kb::node_occurrence::value_to_term(kb, &at).expect("a type has a term");
        // A type with no domain there (`M` at `Map[K = String, V = Int64]`, an interface) is
        // passed as it is, no dictionary (077 S3.3), and a trusted slot wraps one (060.1 §8.18).
        if !bound_is_fillable(kb, at_term) || !evidence.conforms(kb, &arg, &at) {
            return None;
        }
        ground_domain_dictionary(kb, at_term, crate::kb::fill_derive::DomainMember::Check)?
    };
    let inner = match bracket {
        Some(dict) => crate::kb::node_occurrence::value_to_term(kb, &dict).expect("a built dictionary is a term"),
        None => inner,
    };
    Some(Value::term(kb.alloc(Term::Fn {
        functor: trusted,
        pos_args: SmallVec::from_slice(&[inner]),
        named_args: SmallVec::new(),
    })))
}

/// The argument goal `site` writes at its callee's column `key`.
fn goal_arg_at(kb: &KnowledgeBase, site: &Rc<NodeOccurrence>, key: &SlotKey) -> Option<Rc<NodeOccurrence>> {
    let Some(Expr::Apply { pos_args, named_args, .. }) = site.as_expr() else {
        return None;
    };
    match key {
        SlotKey::Pos(i) => pos_args.get(*i).cloned(),
        SlotKey::Named(k) => named_args.iter().find(|(n, _)| same_label(kb, *n, *k)).map(|(_, a)| Rc::clone(a)),
    }
}
