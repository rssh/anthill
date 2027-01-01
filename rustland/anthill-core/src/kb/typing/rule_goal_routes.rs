//! WI-20261102-ATVC1 — RULE → RULE IMPLICIT ARGUMENTS (060-implementation §7.3, S7).
//!
//! A rule-body goal whose callee's clauses take dictionaries — their requirement reads —
//! carries what it passes them in the citation marker the resolver already reads for a
//! citation's root goal ([`crate::kb::resolve::WITHIN_REQUIREMENTS`]):
//!
//! ```text
//!   rule outer(?a, ?b, ?c) :- cmp(?a, ?b, ?c)
//!     ⇒   __within_requirements(cmp(?a, ?b, ?c), cmp, ?f)
//! ```
//!
//! one slot per position of the callee's layout ([`requirement_read_counts`]). A slot is
//!  * a requirement the clause declares, at the instance the goal is at (060.1 §1), or one its
//!    sort states, at the type the goal puts at the sort's parameter, which the clause reads
//!    for the goal ([`install_sort_requirement_reads`]), or, for a goal of the clause's own
//!    relation at the clause's own column types, what the clause took, handed on down the
//!    recursion — the variable the clause's read binds;
//!  * a dictionary built at load, where the goal's bracket or its arguments fix the instance
//!    (`Wrap[T = Int64].el(?x)`, `cmp(1, 2, ?c)`);
//!  * `__unrouted`, where nothing is passed: a read that is no guard. A guard at a type nothing
//!    at the goal fixes is refused instead (proposal 073 §6.2), and so is one at a type the
//!    clause declares nothing at, its sort's requirement at another instance included; a
//!    citation that leaves the callee's sort parameter free there is refused
//!    (`refuse_goals_left_free`).
//!
//! REPLACE, NOT INHERIT (op-to-rule-requirement-channel.md §1): what a goal passes is what
//! the typer routes to it here, never what its clause happened to receive.

use super::*;

/// The pass that wraps a goal in its citation marker.
const RULE_GOAL_ROUTES_PASS: &str = "anthill.kb.passes.rule_goal_routes";

/// The pass that gives a sort's clause the read of a requirement its sort states, for a goal
/// ([`install_sort_requirement_reads`]).
pub(super) const SORT_REQUIREMENT_READ_PASS: &str = "anthill.kb.passes.sort_requirement_read";

/// What one slot of a goal's marker passes ([`route_goal`]).
enum GoalSlot {
    /// A requirement the clause reads: its variable, or a part of what it holds
    /// ([`held_part_operand`]).
    Own(Rc<NodeOccurrence>),
    /// A dictionary built at load: from the goal's bracket, or at a concrete instance.
    Built(Value),
    Unrouted,
}

/// WI-20261102-ATVC1 — give every rule-body goal whose callee takes dictionaries the ones its
/// clause routes to it. AFTER [`infer_rule_body_requirements`] and the guards' installation,
/// whose reads are what a callee takes; routing adds no read, so no clause's layout depends on
/// the order its callers are routed in.
///
/// Idempotent: a clause already routed is left as it is, unless a callee's layout has changed
/// under it since (a later load added clauses), when its goals are routed again.
///
/// Answers the bracketed goals refused, each at its goal ([`bracketed_goal_routes`]).
pub(super) fn route_rule_goal_requirements(
    kb: &mut KnowledgeBase,
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let mut refused = Vec::new();
    let Some(mut routing) = Routing::new(kb) else {
        return refused;
    };
    lower_own_parameter_spec_goals(kb, routing.syms.fd, &mut refused);
    refuse_typed_variables_with_unmet_requirements(kb, routing.syms.fd, &mut refused);
    install_sort_requirement_reads(kb, routing.syms.fd);
    // The clauses this run routes, by relation.
    let mut clauses: Vec<(RuleId, Symbol)> = Vec::new();
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid) || rule_body_is_typed_once(kb, rid) {
            continue;
        }
        // An equation's guard is run by the rewriter, which passes nothing: a bracket there,
        // or in its right-hand side, is read by no one. Not a LAW's guard (WI-20261117-8J8NG):
        // an untagged guarded `=` law is run by a proof from Γ, which passes it the instances
        // it holds (`law_type_instantiation`), and its goals are routed them as a clause's are
        // — so `nz(?b)` in `div[A](mul(?a, ?b: A), ?b) = ?a :- EuclideanDomain[T = A], …,
        // nz(?b)` is passed the law's `EuclideanDomain`, where it was passed nothing in any
        // load and the proof was undecided. Its right-hand side is still read by no one.
        if kb.has_equational_head(rid) {
            let law = kb.is_guarded_eq_law(rid) && !kb.is_directional_equation(rid);
            if !kb.is_clause_of_a_refused_load(rid) {
                let mut written: Vec<Rc<NodeOccurrence>> =
                    if law { Vec::new() } else { kb.rule_body_nodes(rid).to_vec() };
                written.extend(kb.rule_equation_rhs_node(rid));
                // An equation's head is renamed by no block (`block_rule_names_of` reads an
                // application's), so no equation is a block's rule.
                let at = WrittenIn::Clause { rid, of_a_block: false };
                refuse_unread_brackets(kb, &written, &[], false, at, &mut refused);
            }
            if !law {
                continue;
            }
        }
        let Value::Term { id: head, .. } = kb.rule_head_value(rid).clone() else {
            continue;
        };
        let Some(relation) = kb.head_functor(head) else {
            continue;
        };
        if holds_goal_marker(kb, rid) {
            if !routing.has_stale_marker(kb, rid) {
                continue;
            }
            let body = body_without_goal_markers(kb, kb.rule_body_nodes(rid));
            kb.set_rule_body_nodes(rid, body);
        }
        clauses.push((rid, relation));
    }
    // A written domain's `check` copied from its `fill` (077 S3b) is routed as the clause it
    // copies, and where that clause is refused, so is the copy, for the same fault: one fault,
    // one refusal, the clause's. MEASURED: a bracket on a parameter no condition reads was
    // refused twice, as `fill` and as `check` (`wi_v69ps_provision_rule_members_test`'s `Pair`).
    // A copy's refusal is held until every clause is routed, and reported where the clause it
    // copies drew none: the fault is then the copy's alone.
    let mut drew: HashSet<RuleId> = HashSet::new();
    let mut held = Vec::new();
    for (rid, relation) in clauses {
        let mut own = Vec::new();
        if !kb.is_clause_of_a_refused_load(rid) {
            let written: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
            // A written domain's `check` copied from its `fill` is of the block `fill` is written in,
            // and of no block where `fill` is the sort's own (kernel-language §8.7).
            let of_a_block = kb.is_clause_of_a_block(rid);
            let at = WrittenIn::Clause { rid, of_a_block };
            refuse_unread_brackets(kb, &written, &goal_sites(kb, rid), true, at, &mut own);
        }
        route_clause_goals(kb, &mut routing, rid, relation, &mut own);
        match kb.written_check_copy_of(rid) {
            Some(original) => held.push((original, own)),
            None => {
                if !own.is_empty() {
                    drew.insert(rid);
                }
                refused.extend(own);
            }
        }
    }
    for (original, own) in held {
        if !drew.contains(&original) {
            refused.extend(own);
        }
    }
    refused
}

/// What [`route_rule_goal_requirements`] carries from clause to clause.
struct Routing {
    syms: RouteSyms,
    /// Each callee's layout ([`requirement_read_counts`]), read once per pass.
    layouts: HashMap<Symbol, Rc<[(RuleId, usize)]>>,
    /// 077 S3.5d — what each clause was refused for holding no `SortDomain` at, once a clause: two
    /// goals at one such type are one fault (`dom(?y) | dom(?y)`).
    unheld_refused: HashSet<(RuleId, UnheldGoal)>,
}

impl Routing {
    /// `None` in a KB that never loaded the requirement reads' kernel.
    fn new(kb: &mut KnowledgeBase) -> Option<Self> {
        let fd = find_dictionary_symbol(kb)?;
        let within = kb.try_resolve_symbol(crate::kb::resolve::WITHIN_REQUIREMENTS)?;
        let marker_pass = kb.register_pass(RULE_GOAL_ROUTES_PASS);
        let unrouted = match crate::kb::resolve::unrouted_read(kb) {
            Value::SymbolRef(s) => s,
            other => unreachable!("the unrouted slot is a symbol, got {other:?}"),
        };
        Some(Routing {
            syms: RouteSyms {
                fd,
                within,
                marker_pass,
                unrouted,
            },
            layouts: HashMap::new(),
            unheld_refused: HashSet::new(),
        })
    }

    fn layout(&mut self, kb: &KnowledgeBase, relation: Symbol) -> Rc<[(RuleId, usize)]> {
        Rc::clone(
            self.layouts
                .entry(relation)
                .or_insert_with(|| requirement_read_counts(kb, relation).into()),
        )
    }

    /// Does a marker of `rid` hold another number of slots than its callee's layout has
    /// positions now — a callee given clauses by a later load?
    fn has_stale_marker(&mut self, kb: &KnowledgeBase, rid: RuleId) -> bool {
        goal_sites(kb, rid).iter().any(|n| {
            goal_marker(kb, n).is_some_and(|m| {
                let total: usize = self.layout(kb, m.relation).iter().map(|(_, c)| c).sum();
                m.slots.len() != total
            })
        })
    }
}

/// The symbols [`route_rule_goal_requirements`] builds markers with, resolved once.
struct RouteSyms {
    fd: Symbol,
    within: Symbol,
    marker_pass: crate::kb::occurrence::PassId,
    unrouted: Symbol,
}

/// Proposal 073 §6.2 — a query is typed where it is read, as a rule body is: each goal of the
/// conjunction `query` whose callee's clauses read a dictionary rides in its citation marker,
/// as a rule body's goal does, carrying the dictionary the goal's own types build at load — its
/// arguments, its bracket, and a variable at the type the query's goals give it, where their
/// columns agree on one (`src(?x), keep(?x, ?t)` over an `Int64` `src`). A query has no caller,
/// so a requirement at a type the query leaves open is refused, naming it, and none is read from
/// a value when the goal runs. `Err` with the refusals.
///
/// Every query is held to 060.1 §9 item 2 here, "a query is a rule body with no head" (§8.15):
/// a goal that leaves a type of its relation open, or whose lambda does not fit its column, is
/// refused. One typing for every entry (077 S3.5c): a query read from source or from the
/// command line, a goal handed to a raw door, a query a program assembles at run time
/// (`KB.execute`, a combinator's relation, a host's guard). A query rebuilt from a value the
/// load typed is not typed again: it hands on what that typing gave it (`TypedQuery`). Each
/// refusal with the file its place is in, where that is known.
pub(crate) fn route_query_goals(
    kb: &mut KnowledgeBase,
    query: &[Rc<NodeOccurrence>],
) -> Result<Vec<Rc<NodeOccurrence>>, Vec<(TypeError, Option<crate::span::SourceId>)>> {
    let query: Vec<Rc<NodeOccurrence>> = query
        .iter()
        .map(|g| query_type_values_at(kb, g, BodyPos::Goal(GoalCommit::Top)).unwrap_or_else(|| Rc::clone(g)))
        .collect();
    route_goals(kb, &query, None)
}

/// 077 S3.5c item 6 — A TYPE WRITTEN AS DATA IN A QUERY IS ITS TYPE VALUE (proposal 055 §1), as a
/// rule body's walk records it where it is written. The two builders of a query's goals, the
/// written query's walk and a value's occurrence
/// ([`crate::kb::node_occurrence::value_as_occurrence`]), keep it a plain
/// reference, which nothing typed until a query was typed as a rule body is. MEASURED, refused as
/// a reference no walk classified: `DeclarationMeta(name: Tagged)` handed to `kb.resolve`,
/// `held(t: Pair[A = Int64, B = String])` and `TypeHolder(t: Item[])` written.
///
/// Classified here, at the door both builders share, by the walks' own rule for a bare name: a
/// name whose data reading is its type, a sort with no constructor or operation of its name, or
/// a type face (`Item[]`). A constructor's bare name is its instance and an operation's is its
/// call, as in a rule body, and both are left as they are. A sort's application written as data
/// is the type it spells, and its bindings are a type context. `None` where nothing beneath
/// `occ` is one.
fn query_type_values_at(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    pos: BodyPos,
) -> Option<Rc<NodeOccurrence>> {
    let expr = occ.as_expr()?;
    if pos == BodyPos::Value {
        if let Some(head) = data_type_head(kb, expr) {
            return Some(type_value_at(kb, occ, head, expr));
        }
    }
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
    for_each_child(expr, |c| children.push(Rc::clone(c)));
    let positions = child_body_positions(kb, expr, pos, children.len());
    let mut changed = false;
    let new_children: Vec<Rc<NodeOccurrence>> = children
        .iter()
        .zip(positions)
        .map(|(c, p)| match query_type_values_at(kb, c, p) {
            Some(n) => {
                changed = true;
                n
            }
            None => Rc::clone(c),
        })
        .collect();
    changed.then(|| crate::kb::simp_rewrite::reassemble(occ, &new_children))
}

/// The type `expr`, written in a data slot, spells: a name whose data reading is its type
/// ([`KnowledgeBase::is_type_value_head`], the walks' one predicate for a bare name), or an
/// application of one with named bindings alone (a bracket, as the walks normalize it).
fn data_type_head(kb: &KnowledgeBase, expr: &Expr) -> Option<Symbol> {
    match expr {
        Expr::Ref(s) if kb.is_type_value_head(*s) => Some(*s),
        Expr::Apply {
            functor,
            pos_args,
            type_args,
            recv_type: None,
            ..
        } if pos_args.is_empty() && type_args.is_empty() && kb.is_type_value_head(*functor) => {
            Some(*functor)
        }
        _ => None,
    }
}

/// The type value `head` with `expr`'s named bindings, each read in a type context, where a
/// constructor is named by its face already (the written query's walk binds it so, and a type
/// built at run time is made so, `KnowledgeBase::make_sort_ref`): a type's name or application
/// is its type value there too, and anything else (a constant, a variable, an operation bound
/// to a spec's member) is left as written.
fn type_value_at(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, head: Symbol, expr: &Expr) -> Rc<NodeOccurrence> {
    let named_args: Vec<(Symbol, Rc<NodeOccurrence>)> = match expr {
        Expr::Apply { named_args, .. } => named_args
            .iter()
            .map(|(key, value)| {
                let typed = value
                    .as_expr()
                    .and_then(|e| Some(type_value_at(kb, value, data_type_head(kb, e)?, e)));
                (*key, typed.unwrap_or_else(|| Rc::clone(value)))
            })
            .collect(),
        _ => Vec::new(),
    };
    occ.rebuilt_expr(Expr::TypeValue {
        head,
        pos_args: Vec::new(),
        named_args,
    })
}

/// [`route_query_goals`], or a quantified constraint's goals with the constraint's site
/// (`constraint`, [`type_constraint_goals`]).
///
/// 077 S3.5c item 6 — A QUERY IS TYPED AS A CLAUSE WITH NO CALLER, through a rule's typing
/// (kernel-language §5.3, "a query is a rule body with no head"): its goals are typed as a rule
/// body's ([`collect_query_var_types`]), walked as a rule body's ([`walk_query_goals`]), and held
/// to what a rule body is held to. A law applies; a call that performs an effect is refused, and
/// so is every position that does not fit, and a variable its goals put at two types that do not
/// meet. The walked goals are the ones that run. What a query is held to of its own is that it has
/// no caller: a type its goals leave open is refused (060.1 §9 item 2), and so is a call owing a
/// dictionary at a type nothing fixes ([`checked_spec_op_calls`]). The refusals each with the file
/// it is in, where that is known.
fn route_goals(
    kb: &mut KnowledgeBase,
    query: &[Rc<NodeOccurrence>],
    constraint: Option<ConstraintSite<'_>>,
) -> Result<Vec<Rc<NodeOccurrence>>, Vec<(TypeError, Option<crate::span::SourceId>)>> {
    let Some(mut routing) = Routing::new(kb) else {
        return Ok(query.to_vec());
    };
    let domain = constraint.map_or_else(|| kb.global_scope().owner(), |c| c.domain);
    let site = ClauseSite::Query {
        domain,
        goals: query,
        refuse: true,
        constraint,
    };
    let written_mark = kb.written_values.len();
    let typing = collect_query_var_types(kb, site);
    let unproven = settle_written_values(kb, written_mark, &[]);
    // 077 S3.4, S3.5b — each goal over a parametrized relation's facts at the type the query
    // fixes, and each goal at the types it puts its relation's columns at, for the routing below.
    // A query has no type parameter: its key is that type.
    stamp_fact_goal_keys(query, &typing.fact_keys);
    stamp_goal_column_types(query, &typing.column_types);
    if typing.contradiction {
        // As a rule's: its variables' types are unreliable, and it is typed no further.
        let (span, context) = match constraint {
            Some(c) => (Some(c.site), TypeErrorContext::Constraint { label: c.label }),
            None => (
                query.first().map(|g| g.span),
                TypeErrorContext::rule(kb.intern("query"), RuleField::Whole),
            ),
        };
        let error = TypeError::Other {
            site: TypeError::here(),
            span: span.map(|s| s.span),
            context,
            expected: "consistent variable types".to_string(),
            actual: "contradictory variable types".to_string(),
        };
        return Err(vec![(error, span.map(|s| s.source))]);
    }
    // 077 S3b.6b++ (decided with the user 2026-12-16, "Pass the function") — a nullary
    // operation's name the typing read as its function value (§5.4) is that value in the goals
    // that run, as in a rule body ([`goals_with_settled_values`]): `col0(seven)` passes it. A
    // payload it read likewise is in its `some(…)`.
    let settled_goals: Vec<Rc<NodeOccurrence>>;
    let (query, site) = if typing.settled.is_empty() {
        (query, site)
    } else {
        let mut env = TypingEnv::empty();
        env.mark_rule_body_dispatch();
        if let Some(c) = constraint {
            env.set_rule_scope(c.domain);
        }
        let (goals, refused) = goals_with_settled_values(kb, &env, query, &typing.settled);
        if !refused.is_empty() {
            return Err(refused);
        }
        settled_goals = goals;
        let site = ClauseSite::Query {
            domain,
            goals: &settled_goals,
            refuse: true,
            constraint,
        };
        (&settled_goals[..], site)
    };
    let mut sites = query.to_vec();
    for goal in query {
        nested_goals(kb, goal, &mut sites);
    }
    // Each variable at the type the columns its goals cite agree on, else at the type the typing
    // fixes: where the walk reads it, and where the routing below does.
    let fixed: HashMap<u32, Value> = typing
        .var_types
        .iter()
        .filter(|(_, ty)| type_is_fixed(kb, ty))
        .map(|(var, ty)| (*var, ty.clone()))
        .collect();
    stamp_query_variable_types(kb, query, &sites, &fixed);
    // A bracket nothing reads — on a goal of a relation that declares nothing for it, or on a
    // relation that is no goal — is refused, as in a rule body (060.1 §2), never dropped. A
    // spec's rule member at a concrete bracket is lowered below, or refused there: one refusal.
    let mut refused = Vec::new();
    refuse_unread_brackets(kb, query, &sites, true, WrittenIn::Query, &mut refused);
    let typed = typed_query_variables(kb, query, &sites);
    if !typed.is_empty() {
        refuse_misfitting_typed_variables(kb, query, &typed, &mut refused);
        stamp_typed_variable_types(kb, query, &sites, &typed, &mut refused);
    }
    let walked = walk_query_goals(kb, site, &sites, &typing.var_types, &mut refused);
    // 077 S3b step 2 (user, 2026-12-10, "Read brackets in queries") — a spec's rule member at a
    // concrete bracket (`SortDomain[T = List[T = Letter]].check(nil())`), read through the
    // dictionary built here as a clause's is (`lower_concrete_member_goals`): after the walk,
    // which typed the goal as written at its bracket; before the routing.
    let walked = lower_query_member_goals(kb, walked, &mut refused);
    let mut sites = walked.clone();
    for goal in &walked {
        nested_goals(kb, goal, &mut sites);
    }
    // A leaf the walk built — a law's right side — at the type its variable has, as a rule's
    // stamps are written on the walked body.
    stamp_query_variable_types(kb, &walked, &sites, &fixed);
    let tested = match constraint {
        Some(c) => with_constraint_tests(kb, walked.clone(), c.bounds, &typing.var_types),
        None if typed.is_empty() => walked.clone(),
        None => with_query_tests(kb, walked.clone(), &typing.var_types),
    };
    let filled = with_query_fills(kb, tested, &typed, &typing.var_types, &typing.for_fills);
    let filled = without_typed_variable_marks(kb, filled);
    let (walked, sites) = if filled.len() == walked.len() && filled.iter().zip(&walked).all(|(a, b)| Rc::ptr_eq(a, b)) {
        (walked, sites)
    } else {
        let walked = lower_query_member_goals(kb, filled, &mut refused);
        let mut sites = walked.clone();
        for goal in &walked {
            nested_goals(kb, goal, &mut sites);
        }
        (walked, sites)
    };
    // Every position that does not fit, as a rule's. What the walk refused at a place that holds
    // it is not refused again.
    let (mut errors, mut sources): (Vec<TypeError>, Vec<Option<crate::span::SourceId>>) =
        refused.into_iter().unzip();
    push_clause_disagreements(kb, &typing.disagreements, &mut errors, &mut sources);
    let mut refused: Vec<(TypeError, Option<crate::span::SourceId>)> = errors.into_iter().zip(sources).collect();
    refused.extend(unproven);
    // A goal riding in its citation marker was routed where its citation was typed — a
    // relation's query a typed body returned, drained later with the conditions run-time code
    // added to it: the marker is its routing, and routing it again would wrap the marker in
    // another. Its variables are still typed by it, above.
    let marked: Vec<Rc<NodeOccurrence>> = sites
        .iter()
        .filter_map(|s| goal_marker(kb, s).map(|m| Rc::clone(m.goal)))
        .collect();
    let sites: Vec<Rc<NodeOccurrence>> = sites
        .into_iter()
        .filter(|s| !marked.iter().any(|g| Rc::ptr_eq(g, s)))
        .collect();
    let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> =
        checked_spec_op_calls(kb, &sites, &typed, constraint, &mut refused);
    // 077 S3.4 — the goals over a parametrized relation's facts, each at the type the query
    // fixes (above).
    let keyed: Vec<(Rc<NodeOccurrence>, TermId)> = sites
        .iter()
        .filter_map(|s| s.fact_key().map(|key| (Rc::clone(s), key)))
        .collect();
    for site in sites {
        let Some(callee) = relation_goal_callee(kb, &site) else {
            continue;
        };
        if call_type_args_of(&site).is_some() && !relation_declares_type_params(kb, callee) {
            continue;
        }
        if let Some(marker) = route_goal(kb, &mut routing, GoalWriter::Query, &site, callee, &mut refused) {
            wraps.push((site, marker));
        }
    }
    for (site, key) in keyed {
        write_fact_type(kb, &routing, site, key, &mut wraps);
    }
    let mut refused = leave_unproved_to_refused_goals(kb, refused);
    if !refused.is_empty() {
        // A goal two checks refuse alike — the walk, and the check of a call owing a dictionary —
        // reports once, as `check_rule_body_goal_readings` has it.
        let mut seen = HashSet::new();
        refused.retain(|(e, src)| {
            seen.insert((*src, e.span(kb).map(|sp| (sp.start, sp.end)), e.to_load_error(kb).to_string()))
        });
        return Err(refused);
    }
    // Paired last, as a rule body's calls are after its requirements are read: a requirement is
    // read off the argument's type, which the pair does not say.
    let routed = sites_replaced(kb, &walked, &wraps);
    Ok(routed.iter().map(|goal| calls_paired(kb, goal)).collect())
}

/// The query's `goals` with each spec's rule member at a concrete bracket lowered, at any depth
/// ([`lower_concrete_member_goal`], the lowering a clause's goals take); its refusals join
/// `refused`.
fn lower_query_member_goals(
    kb: &mut KnowledgeBase,
    goals: Vec<Rc<NodeOccurrence>>,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) -> Vec<Rc<NodeOccurrence>> {
    let mut sites = goals.clone();
    for goal in &goals {
        nested_goals(kb, goal, &mut sites);
    }
    let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
    for site in sites {
        // Proposal 077.1 §5 — a goal that leaves a type argument out, at its value's type first.
        let goal = match goal_at_its_values_type(kb, None, &site) {
            Some(Ok(at)) => at,
            Some(Err(refusal)) if !is_caller_fill(kb, &site) => {
                refused.push(refusal);
                continue;
            }
            Some(Err(_)) | None => Rc::clone(&site),
        };
        match lower_concrete_member_goal(kb, &goal) {
            // A `?` of a query is no variable that its answer gives (proposal 077.1's `check`
            // that only tests, [`drop_unread_lists`]).
            Some(Ok(lowered)) => {
                let unread = |kb: &KnowledgeBase, open: Var| {
                    let open = Value::Var(open);
                    super::elaborate::value_is_anonymous_wildcard(kb, &open)
                };
                let lowered = test_with_no_list(kb, &lowered, &unread).unwrap_or(lowered);
                wraps.push((site, lowered))
            }
            Some(Err(refusal)) => refused.push(refusal),
            None => {}
        }
    }
    if wraps.is_empty() {
        return goals;
    }
    sites_replaced(kb, &goals, &wraps)
}

/// 077 S3.5c item 6 — THE QUERY'S GOALS WALKED AS A RULE BODY'S ARE ([`dispatch_calls_in_occ`]),
/// as `type_rule_bodies` walks a clause's: each goal the walk reads ([`occ_needs_call_dispatch`]),
/// or that holds a call the query owes a dictionary for ([`owes_a_dictionary_at`]), from the top,
/// each variable at its type ([`TypingEnv::lookup_query_var`]). The walk applies the laws,
/// dispatches the dots and the spec operations' calls, and refuses what a rule body may not hold:
/// an effect a call performs (kernel-language §5.3), a function handed over that performs one, an
/// argument that does not fit its parameter. Each goal as it is to run: the walked one, where it
/// was walked. `var_types` is the query's typing ([`collect_query_var_types`]).
fn walk_query_goals(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    sites: &[Rc<NodeOccurrence>],
    var_types: &HashMap<u32, Value>,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) -> Vec<Rc<NodeOccurrence>> {
    let ClauseSite::Query { goals, constraint, .. } = site else {
        unreachable!("a rule's body is walked by `type_rule_bodies`");
    };
    let mut calls = Vec::new();
    for s in sites {
        if owes_a_dictionary_at(kb, s) {
            calls.push(Rc::clone(s));
        }
    }
    // A goal riding in its citation marker, or holding a woven call, was typed by the load that
    // built it, and holds forms the walk has no surface case for: a rule body holding one is not
    // typed again for that reason (`type_rule_bodies`). Such a goal reaches a query when a
    // program hands one on at run time. MEASURED: `negate(viaBoth(x, 3))` handed the walk its
    // marker's ground sentinel, refused as a name that names nothing
    // (`wi_p7vp4_rule_body_requirements_test::a_negated_partly_routed_citation_decides`).
    //
    // A goal holding a value paired with its dictionary IS walked: a host builds such a pair as
    // well as a load's routing does (`term_ser::decode_value`), and a call on it reads the pair's
    // own dictionary where the walk types the call (WI-20261129-AAGB8), as the query's typing
    // did before item 6. MEASURED: with such a goal not walked, seven rows of
    // `wi_aagb8_abstract_value_goal_test` were refused, "a requirement, `Sp`, fixed where the
    // call of `aagb8.Sp.size` is written".
    let walks: Vec<bool> = goals
        .iter()
        .map(|g| {
            !(occ_holds_goal_marker(kb, g) || occ_holds_woven_call(g))
                && (occ_needs_call_dispatch(kb, g) || calls.iter().any(|c| holds_node(g, c)))
        })
        .collect();
    if !walks.contains(&true) {
        return goals.to_vec();
    }
    // Each variable at the type the typing gives it, by its id; one the typing gives none is at a
    // type of its own, open, which the call it is an argument of may fix from its other
    // arguments: `?x = 3` compares at `Int64`, and `?a = ?b` is at a type nothing fixes. Each
    // anonymous `?` is a variable of its own.
    let mut vars: Vec<VarId> = Vec::new();
    for goal in goals {
        for_each_var_leaf(goal, &mut |var, _| {
            if let Var::Global(vid) = var {
                vars.push(vid);
            }
        });
    }
    let mut types: HashMap<VarId, Value> = HashMap::new();
    for vid in vars {
        if types.contains_key(&vid) {
            continue;
        }
        let ty = match var_types.get(&vid.raw()) {
            Some(ty) => ty.clone(),
            None => Value::Var(Var::Global(kb.fresh_var(vid.name()))),
        };
        types.insert(vid, ty);
    }
    let mut env = TypingEnv::empty();
    env.set_query_var_types(Rc::new(types));
    env.mark_rule_body_dispatch();
    // A constraint is read in the scope it is written in, as a rule body is: an `internal`
    // member is visible there.
    if let Some(c) = constraint {
        env.set_rule_scope(c.domain);
    }
    let simp = simp_gate(kb);
    // What a refusal names the clause by: `query`, or the constraint's label.
    let name = site.name(kb);
    let mut out = Vec::with_capacity(goals.len());
    for (goal, walk) in goals.iter().zip(walks) {
        if !walk {
            out.push(Rc::clone(goal));
            continue;
        }
        let mut errors = Vec::new();
        // A query's goals are its top-level goals, as a rule's body atoms are.
        let walked = dispatch_calls_in_occ(kb, &env, &simp, goal, Some(name), &mut errors);
        refused.extend(errors.into_iter().map(|e| (e, Some(goal.span.source))));
        out.push(walked);
    }
    out
}

/// 077 S3.5c — EACH QUANTIFIED CONSTRAINT'S GOALS, TYPED AS ONE QUERY (kernel-language §6.2):
/// the condition's and the body's together, as λProlog types `∀x. C(x) ⊃ B(x)` — the binder at
/// one type, which its occurrences in both give it. Held to §9 as a written query is, and to
/// what a rule body's goals are held to besides ([`route_goals`]). The guard runs
/// the goals this typing gives (`KnowledgeBase::check_guards_except`); a constraint the typing
/// refuses is not checked against the facts (§8.4), its refusals its report.
///
/// At every typer run, after the rules are typed: a goal reads its relation's columns as their
/// clauses' typing stamped them, and the clauses and facts it selects may have changed since the
/// last run, as a rule body's may. A constraint an earlier load refused is typed again, and
/// refused again where nothing changed it: a later load is not told it holds.
pub(super) fn type_constraint_goals(
    kb: &mut KnowledgeBase,
    errors: &mut Vec<TypeError>,
    sources: &mut Vec<Option<crate::span::SourceId>>,
) {
    for (index, goals, source) in kb.constraint_goals_to_type() {
        let crate::kb::GuardSource::Written { symbol, site, .. } = source else {
            unreachable!("a constraint's goals are a written constraint's");
        };
        let constraint = ConstraintSite {
            label: symbol,
            site,
            domain: goals.domain,
            bounds: &goals.bounds,
        };
        match route_goals(kb, &goals.written, Some(constraint)) {
            Ok(typed) => {
                let asked = goals.written.len();
                let typed = crate::kb::TypedQuery::of_query(typed.into_iter().map(Value::Node).collect(), asked);
                kb.set_constraint_typing(index, crate::kb::ConstraintTyping::Typed(typed));
            }
            Err(refused) => {
                for (e, source) in refused {
                    errors.push(e);
                    // Every goal of the constraint is in the file it is written in.
                    sources.push(source.or(Some(site.source)));
                }
                kb.set_constraint_typing(index, crate::kb::ConstraintTyping::Refused);
            }
        }
    }
}

/// Does `arg` hold, at any depth, an application of an operation — a call, not a construction?
fn holds_an_operation_call(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![Rc::clone(arg)];
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        if matches!(expr, Expr::Apply { functor, .. }
            if kb.entity_field_types(*functor).is_none() && kb.op_record(*functor).is_some())
        {
            return true;
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    false
}

/// Is `site` a call a query owes a dictionary for (proposal 073 §6.2): a spec operation's that
/// owes an instance or an operation's that takes dictionaries ([`takes_dictionaries`]), or a
/// `<=>` holding such a call ([`calls_an_operation_owing_a_dictionary`]). A comparison is one.
fn owes_a_dictionary_at(kb: &mut KnowledgeBase, site: &Rc<NodeOccurrence>) -> bool {
    let unify = kb.unify_functor();
    match site.as_expr() {
        Some(Expr::Apply { functor, .. }) if *functor == unify => calls_an_operation_owing_a_dictionary(kb, site),
        Some(Expr::Apply { functor, .. }) => {
            let functor = *functor;
            owes_an_instance(kb, functor) || takes_dictionaries(kb, functor)
        }
        _ => false,
    }
}

/// Proposal 073 §6.2 — each call of the query's walked goals (`sites`, its goals and the goals in
/// their proved slots) that the query owes a dictionary for ([`owes_a_dictionary_at`]), as the
/// walk decided it ([`walk_query_goals`]): a call at a type a provider answers is the member it
/// reaches; one at a type nothing provides, or at a type nothing fixes, is refused, a query having
/// no caller to pass the instance. `Marker.tag(1, ?t)` is `Int64.tag`; `Marker.tag(1.5, ?t)`,
/// `Marker.tag(?x, ?t)` and `?t <=> Marker.tag(?x)` are refused. Each call paired with the goal it
/// runs as, a call on an instance reading the instance's own dictionary.
fn checked_spec_op_calls(
    kb: &mut KnowledgeBase,
    sites: &[Rc<NodeOccurrence>],
    typed: &[TypedQueryVariable],
    constraint: Option<ConstraintSite<'_>>,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) -> Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> {
    let mut calls = Vec::new();
    for s in sites {
        if owes_a_dictionary_at(kb, s) {
            calls.push(Rc::clone(s));
        } else {
            // WI-20260929-05ZQE — a resolver builtin's call at a carrier the goal fixes, which
            // owes no dictionary and is typed for nothing else, is asked as a clause's is: at a
            // carrier that is no instance of its spec nothing answers it.
            for check in builtin_calls_at_fixed_carriers(kb, s) {
                if let Some(refusal) = check.refusal(kb) {
                    refused.push((refusal, Some(s.span.source)));
                }
            }
        }
    }
    if calls.is_empty() {
        return Vec::new();
    }
    // The typed variables (`?x: T`), each read at its type in the goal it types
    // ([`stamp_typed_variable_types`]); a name several variables share — the anonymous `?` — is
    // none of them.
    let mut by_name: HashMap<Symbol, (VarId, bool)> = HashMap::new();
    for site in sites {
        for_each_var_leaf(site, &mut |var, _| {
            let Var::Global(vid) = var else { return };
            let entry = by_name.entry(vid.name()).or_insert((vid, false));
            entry.1 |= entry.0 != vid;
        });
    }
    let declared: Vec<VarId> = typed
        .iter()
        .map(|variable| variable.var)
        .filter(|var| by_name.get(&var.name()).is_some_and(|(_, shared)| !*shared))
        .collect();
    let fd = find_dictionary_symbol(kb);
    let mut out = Vec::new();
    for call in calls {
        let mut errors = Vec::new();
        let mut applications = Vec::new();
        check_occ_spec_op_requirements(kb, &call, fd, &[], &mut errors, &mut applications);
        errors.extend(applications.iter().filter_map(|a| a.refusal(kb)));
        // A call on an instance reads the instance's own dictionary, as in a rule body; what
        // is left to a clause after that is refused below (WI-20261129-AAGB8).
        let typed = weave_query_instance_reads(kb, &call, &declared);
        if errors.is_empty() {
            errors.extend(calls_left_to_a_clause(kb, &typed, constraint));
        }
        if errors.is_empty() {
            out.push((call, typed));
        } else {
            refused.extend(errors.into_iter().map(|e| (e, Some(call.span.source))));
        }
    }
    out
}

/// Is `functor` a spec operation whose call owes an instance — a body-less member or a defaulted
/// one, which no host code or resolver builtin answers for every carrier? A comparison
/// (`PartialOrd.gt`) is one: at a type the query leaves open it is refused, as in a clause.
fn owes_an_instance(kb: &KnowledgeBase, functor: Symbol) -> bool {
    (lookup_spec_op_dispatch(kb, functor).is_some() || defaulted_spec_op_parent(kb, functor).is_some())
        && (!kb.is_builtin(functor) || is_semantic_equality(kb, functor))
        && !host_implements(kb, functor)
}

/// Is `functor` an operation whose call is handed dictionaries — its sort's `requires` or its
/// own: a call the typer passes them to, as a rule body's call ([`dispatch_calls_in_occ`]), so
/// none is built from the values when it runs.
fn takes_dictionaries(kb: &mut KnowledgeBase, functor: Symbol) -> bool {
    kb.op_record(functor).is_some()
        && !kb.is_entity_constructor(functor)
        && !op_dict_entries(kb, functor).is_empty()
}

/// Does `goal` call, anywhere in it, a spec operation that owes an instance ([`owes_an_instance`])
/// or an operation that takes dictionaries ([`takes_dictionaries`])? Inside a compound form — a
/// `let`, an `if`, a `match`, a `lambda` — any spec operation's call owes one, a resolver builtin's
/// too (WI-20261105-CBRD2): the interpreter evaluates the form, where no builtin answers it, so
/// `6 <=> (let a = 5  a + 1)` is typed as a rule body's form is and its `a + 1` is `Int64.add`'s
/// call, where the run dispatched `Additive.add` from the value.
fn calls_an_operation_owing_a_dictionary(kb: &mut KnowledgeBase, goal: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![(Rc::clone(goal), false)];
    while let Some((node, in_form)) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        if matches!(expr, Expr::Apply { functor, .. }
            if owes_an_instance(kb, *functor)
                || takes_dictionaries(kb, *functor)
                || (in_form && spec_op_in_a_form(kb, *functor)))
        {
            return true;
        }
        let in_form = in_form || !pattern_child_indices(expr).is_empty() || node.is_compound_syntax();
        for_each_child(expr, |c| stack.push((Rc::clone(c), in_form)));
    }
    false
}

/// Is `functor` a spec operation the interpreter dispatches when a compound form calls it: a
/// body-less member or a defaulted one, whatever a resolver builtin or a host binding answers for
/// it elsewhere — `Additive.add`, which the run dispatched to `Int64.add` from the value
/// ([`calls_an_operation_owing_a_dictionary`]).
fn spec_op_in_a_form(kb: &KnowledgeBase, functor: Symbol) -> bool {
    lookup_spec_op_dispatch(kb, functor).is_some() || defaulted_spec_op_parent(kb, functor).is_some()
}

/// The calls in a query's typed goal `typed` that the typer left open — to a clause's condition,
/// or unresolved at a type nothing at the call fixes (`Marker.tag(?x, ?t)`) — each refused: a query has no clause
/// to supply the dictionary and no caller to pass it, and none is read from the value when the
/// goal runs (proposal 073 §6.2). A written query's refusal is in the context of the goal's
/// relation, which its rendering names ([`super::super::load::query_goal_refusal`]); a
/// constraint's names the constraint, which has no caller either.
fn calls_left_to_a_clause(
    kb: &KnowledgeBase,
    typed: &Rc<NodeOccurrence>,
    constraint: Option<ConstraintSite<'_>>,
) -> Vec<TypeError> {
    let mut out = Vec::new();
    let mut stack = vec![Rc::clone(typed)];
    while let Some(node) = stack.pop() {
        let Some(expr) = node.as_expr() else { continue };
        let Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        } = expr
        else {
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
            continue;
        };
        let spec_text = |spec: Symbol| format!("`{}`", short_name_of(kb.qualified_name_of(spec)));
        let open = match (node.clause_condition(), node.call_class()) {
            (Some(ClauseCondition::Dispatch { spec } | ClauseCondition::SortRequires { spec }), _)
            | (None, Some(CallClass::UnresolvedSpecOp { spec_sort_sym: spec, .. })) => Some(spec_text(spec)),
            (Some(ClauseCondition::Slots), _) => {
                Some(format!("the requirements of `{}`", kb.qualified_name_of(*functor)))
            }
            // A call the typer pinned to its member is decided at load, whatever the carrier
            // reading below says of its arguments' sorts: `PartialEq.eq(?a, ?b)` at `?a: Sp`,
            // where `SpEq provides PartialEq[T = Sp]`, is `SpEq.eq`, as the same goal in a rule
            // body is — and that reading counts a sort with abstract values as no carrier
            // (WI-20261129-AAGB8).
            (None, Some(CallClass::PinNow { .. })) => None,
            (None, _) => spec_at_an_unknown_carrier(kb, *functor, pos_args, named_args).map(spec_text),
        };
        if let Some(requirement) = open {
            let (context, the, a) = match constraint {
                Some(c) => (TypeErrorContext::Constraint { label: c.label }, "the constraint", "a constraint"),
                None => (
                    TypeErrorContext::rule(*functor, RuleField::Body),
                    "the query",
                    "a query",
                ),
            };
            out.push(TypeError::Other {
                site: TypeError::here(),
                span: Some(node.span.span),
                context,
                expected: format!(
                    "a requirement, {requirement}, fixed where the call of `{}` is written",
                    kb.qualified_name_of(*functor)
                ),
                actual: format!(
                    "{the} puts it at a type nothing fixes, and {a} has no caller to pass the \
                     dictionary: give the argument a known type{}",
                    structural_equality_hint(kb, *functor)
                ),
            });
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    out
}

/// Each variable of a query's goals `sites` given the type the columns its relation goals put
/// it at agree on, where that is a concrete type — what a clause's typing gives the same
/// variable of the same goals in a rule body. Two columns, one at a sort with abstract values and
/// one at a type that provides it, meet at the provider (`carSrc(?s), dflted(?s, ?r)`: a `Car`).
/// A variable two columns put at other different types, or one only an open column reaches,
/// stays untyped. One no column types takes the type the query's typing fixes for it (`fixed`,
/// [`collect_query_var_types`]): `?x` of `?x = 3` is an `Int64`. A leaf stamped already keeps
/// its type: a typed variable's, or one an earlier stamping wrote.
///
/// A COLUMN IN A GOAL THE QUERY DOES NOT COMMIT TO TYPES ONLY THAT GOAL'S OWN VARIABLES, as in a
/// clause: a negand, a branch of `|`, a quantifier's body ([`Scopes`]). `bad(?x) :- tagV(?x), not
/// isInt(?x)` leaves `tagV`'s `T` open, and the written query of the same goals is refused for it.
/// Read here, `isInt`'s `Int64` stamped `?x`, and since 060.1 §9 item 4 the stamp is the domain
/// `tagV`'s typed column fills through: `KB.execute` of `tagV(?x), not(isInt(?x))` answered
/// nothing, where `wrap(red)` is the answer, and `tagV(?x), (isInt(?x) | true)` dropped
/// `wrap(red)` too.
fn stamp_query_variable_types(
    kb: &mut KnowledgeBase,
    query: &[Rc<NodeOccurrence>],
    sites: &[Rc<NodeOccurrence>],
    fixed: &HashMap<u32, Value>,
) {
    let scopes = Scopes::of_query(kb, query);
    let mut types: HashMap<VarId, Option<Value>> = HashMap::new();
    for site in sites {
        let scope = scopes.innermost(site);
        let Some(Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        }) = site.as_expr()
        else {
            continue;
        };
        if !kb.cites_a_relation(*functor) || kb.has_kind(*functor, crate::intern::SymbolKind::Operation) {
            continue;
        }
        let args = pos_args
            .iter()
            .enumerate()
            .map(|(i, a)| (SlotKey::Pos(i), a))
            .chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), a)));
        for (slot, arg) in args {
            let Some(Expr::Var(Var::Global(vid))) = arg.as_expr() else {
                continue;
            };
            if scope.is_some_and(|n| scopes.occurs_outside(*vid, n)) {
                continue;
            }
            let Some(ty) = stamped_column_type(kb, *functor, &slot) else {
                continue;
            };
            let agreed = types.entry(*vid).or_insert_with(|| Some(ty.clone()));
            if let Some(seen) = agreed.clone().filter(|seen| !views_structurally_equal(kb, seen, &ty)) {
                // Two columns meet where one is a sort with abstract values the other's type
                // provides: the variable is the provider's value, as in a clause.
                let none = Substitution::new();
                *agreed = if provides_the_slot(kb, &none, &ty, &seen) {
                    Some(ty.clone())
                } else if provides_the_slot(kb, &none, &seen, &ty) {
                    Some(seen)
                } else {
                    None
                };
            }
        }
    }
    for site in sites {
        for_each_var_leaf(site, &mut |var, leaf| {
            if let Var::Global(vid) = var {
                let ty = match types.get(&vid) {
                    Some(Some(ty)) => Some(ty),
                    _ => fixed.get(&vid.raw()),
                };
                if let Some(ty) = ty.filter(|_| leaf.inferred_type().is_none()) {
                    leaf.set_inferred_type(ty.clone());
                }
            }
        });
    }
}

/// The goals of a query it does not commit to, as [`stamp_query_variable_types`] reads them: a
/// `not`'s negand, each branch of `|`, a bounded quantifier's binder and body, a discharge's
/// binders, hypotheses and consequent. Each is a SCOPE, which types its own variables for itself
/// alone, as a clause's typing reads the same goals (kernel-language §5.3). Held: each goal under
/// a scope, with the innermost one; and how many leaves each variable has in the query and in
/// each scope.
struct Scopes {
    /// Each goal under a scope, by its node, with the innermost scope's index in `leaves`.
    within: HashMap<*const NodeOccurrence, usize>,
    /// Each scope's leaves, by variable.
    leaves: Vec<HashMap<VarId, usize>>,
    /// The query's leaves, by variable.
    total: HashMap<VarId, usize>,
}

impl Scopes {
    /// The scopes of the query whose goals are `query`.
    fn of_query(kb: &KnowledgeBase, query: &[Rc<NodeOccurrence>]) -> Scopes {
        let mut scopes = Scopes {
            within: HashMap::new(),
            leaves: Vec::new(),
            total: var_leaves(query.iter()),
        };
        for goal in query {
            scopes.read(kb, goal, None);
        }
        scopes
    }

    /// `goal`, under the innermost scope `scope`, and the goals in its proved slots.
    fn read(&mut self, kb: &KnowledgeBase, goal: &Rc<NodeOccurrence>, scope: Option<usize>) {
        use crate::kb::resolve::BuiltinTag;
        if let Some(n) = scope {
            self.within.insert(Rc::as_ptr(goal), n);
        }
        let Some(expr) = goal.as_expr() else { return };
        let Some((functor, pos_args, _)) = expr_call_parts(expr) else { return };
        let arity = pos_args.len();
        let branches = (kb.is_goal_connective(functor, arity) && !kb.is_goal_conjunction(functor, arity))
            || kb.builtin_of(functor) == Some(BuiltinTag::PushChoice);
        let negand = kb.builtin_of(functor) == Some(BuiltinTag::Not);
        let binds = matches!(
            kb.builtin_of(functor),
            Some(BuiltinTag::ForallIn | BuiltinTag::SomeIn | BuiltinTag::ForallImpl)
        );
        if branches {
            // Each branch of `|` is a scope of its own: two branches may type a variable apart.
            for branch in proved_goal_children(kb, expr) {
                let n = self.open(var_leaves(std::iter::once(&branch)));
                self.read(kb, &branch, Some(n));
            }
        } else if negand || binds {
            // One scope: the connective's own slots — its negand, its binders and hypotheses, its
            // body — and not its data, a quantifier's collection.
            let own: Vec<Rc<NodeOccurrence>> = kb
                .goal_slot_readings(functor, arity)
                .iter()
                .filter_map(|slot| pos_args.get(slot.index).map(Rc::clone))
                .collect();
            let n = self.open(var_leaves(own.iter()));
            for child in proved_goal_children(kb, expr) {
                self.read(kb, &child, Some(n));
            }
        } else {
            // A conjunction, a citation marker, `SLDProof.of`: its goals stand where it does.
            for child in proved_goal_children(kb, expr) {
                self.read(kb, &child, scope);
            }
        }
    }

    /// A new scope whose leaves are `leaves`; its index.
    fn open(&mut self, leaves: HashMap<VarId, usize>) -> usize {
        self.leaves.push(leaves);
        self.leaves.len() - 1
    }

    /// The innermost scope `site` is under, if any.
    fn innermost(&self, site: &Rc<NodeOccurrence>) -> Option<usize> {
        self.within.get(&Rc::as_ptr(site)).copied()
    }

    /// Does `var` occur in the query outside scope `scope`? Its leaves there are fewer than the
    /// query's.
    fn occurs_outside(&self, var: VarId, scope: usize) -> bool {
        self.total.get(&var).copied().unwrap_or(0) > self.leaves[scope].get(&var).copied().unwrap_or(0)
    }
}

/// How many leaves each variable has in `goals`.
fn var_leaves<'a>(goals: impl Iterator<Item = &'a Rc<NodeOccurrence>>) -> HashMap<VarId, usize> {
    let mut leaves: HashMap<VarId, usize> = HashMap::new();
    for goal in goals {
        for_each_var_leaf(goal, &mut |var, _| {
            if let Var::Global(vid) = var {
                *leaves.entry(vid).or_default() += 1;
            }
        });
    }
    leaves
}

/// A query's typed variable (proposal 010.1 §3.1), at the guard its type added (`check`), as
/// [`typed_query_variable_of`] reads it: the variable, its type and the goal it is written in;
/// and whether the guard stands at the query's top level, where the type reaches the whole query
/// as a head's bound reaches the whole body.
pub(super) struct TypedQueryVariable {
    check: Rc<NodeOccurrence>,
    pub(super) var: VarId,
    pub(super) bound: Value,
    written_in: Rc<NodeOccurrence>,
    at_top: bool,
}

impl TypedQueryVariable {
    /// The relation a refusal of the variable names: the goal the type is written in names it; a
    /// value-built one may be a connective's spine, and then the guard does, which is a call by
    /// construction.
    fn relation(&self) -> Symbol {
        self.written_in
            .as_expr()
            .and_then(expr_call_parts)
            .or_else(|| self.check.as_expr().and_then(expr_call_parts))
            .map(|(functor, _, _)| functor)
            .expect("a typed variable's guard is a call: `typed_query_variable_of` read it as one")
    }
}

/// The typed variables of a query's `sites`, in site order ([`TypedQueryVariable`]).
fn typed_query_variables(
    kb: &mut KnowledgeBase,
    query: &[Rc<NodeOccurrence>],
    sites: &[Rc<NodeOccurrence>],
) -> Vec<TypedQueryVariable> {
    let typed: Vec<(Rc<NodeOccurrence>, VarId, Value, Rc<NodeOccurrence>)> = sites
        .iter()
        .filter_map(|site| {
            typed_query_variable_of(kb, site)
                .map(|(var, bound, written_in)| (Rc::clone(site), var, bound, written_in))
        })
        .collect();
    if typed.is_empty() {
        return Vec::new();
    }
    let mut top_level = Vec::new();
    for goal in query {
        conjuncts(kb, goal, &mut top_level);
    }
    typed
        .into_iter()
        .map(|(check, var, bound, written_in)| {
            let at_top = top_level.iter().any(|g| Rc::ptr_eq(g, &check));
            TypedQueryVariable {
                check,
                var,
                bound,
                written_in,
                at_top,
            }
        })
        .collect()
}

/// A query's typed variable (proposal 010.1 §3.1) is held to the type the query's columns give
/// it, as a rule head's bound is held to the type its body gives (`settle_head_bounds`): one
/// whose type does not fit is refused where the query is read, rather than answering nothing.
/// Its goals stand around the goal it is written in, so one written at the query's top level is
/// held to the whole query, as a head's bound is to the whole body, and one written in a negand
/// or a branch to the goal it is written in.
fn refuse_misfitting_typed_variables(
    kb: &mut KnowledgeBase,
    query: &[Rc<NodeOccurrence>],
    typed: &[TypedQueryVariable],
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) {
    // The goals' types alone: a goal left open is refused where the query is stamped.
    let whole = query_goal_var_types(kb, query);
    for typed_var in typed {
        let TypedQueryVariable {
            var,
            bound,
            written_in,
            at_top,
            ..
        } = typed_var;
        let own;
        let columns = if *at_top {
            &whole
        } else {
            own = query_goal_var_types(kb, std::slice::from_ref(written_in));
            &own
        };
        let Some(column) = columns.get(&var.raw()) else {
            continue;
        };
        if unify_types(kb, &mut Substitution::new(), column, bound) {
            continue;
        }
        let relation = typed_var.relation();
        let printer = crate::persistence::print::TermPrinter::new(kb);
        let (column, bound) = (printer.print_value(column), printer.print_value(bound));
        refused.push((
            TypeError::Other {
                site: TypeError::here(),
                span: Some(written_in.span.span),
                context: TypeErrorContext::rule(relation, RuleField::Whole),
                expected: format!(
                    "`?{}` at the type its column holds, `{column}`",
                    kb.local_name_of(var.name())
                ),
                actual: format!("the query types it `{bound}`"),
            },
            Some(written_in.span.source),
        ));
    }
}

/// WI-20261124-C6VN0 — A QUERY'S TYPED VARIABLE IS READ AT ITS TYPE in the goal it is written in
/// (kernel-language §5.3), as a rule body reads a head variable at its bound: every occurrence
/// of the variable there — and in the guard its type added — is stamped with the type, over what
/// the columns gave it. [`refuse_misfitting_typed_variables`] has refused a column the type does
/// not fit, so what is written over is an open slot (`List[T = ?]` under `List[Int64]`), never
/// another type. At the top of the query the goal is the whole query, as a head's bound reaches
/// the whole body; under `not` or in a branch of `|` it is that negand or branch. Before this only
/// the guard read the type, and `PartialEq.eq(?xs: List[Int64], ?ys: List[Int64])` was refused,
/// nothing fixing the element.
///
/// A variable is read at one type where it is read: two types for it whose goals meet — both at
/// the top, or one inside the goal the other types — are refused, naming both, and nothing is
/// stamped. Two branches of `|` may each type it, each branch reading its own.
fn stamp_typed_variable_types(
    kb: &mut KnowledgeBase,
    query: &[Rc<NodeOccurrence>],
    sites: &[Rc<NodeOccurrence>],
    typed: &[TypedQueryVariable],
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) {
    // Each typed variable's scope: `None` is the whole query.
    let scopes: Vec<Option<&Rc<NodeOccurrence>>> = typed
        .iter()
        .map(|t| (!t.at_top).then_some(&t.written_in))
        .collect();
    let meet = |a: Option<&Rc<NodeOccurrence>>, b: Option<&Rc<NodeOccurrence>>| match (a, b) {
        (Some(a), Some(b)) => holds_node(a, b) || holds_node(b, a),
        _ => true,
    };
    let mut clash = false;
    for i in 0..typed.len() {
        for j in i + 1..typed.len() {
            let (TypedQueryVariable { var: var_i, bound: bound_i, written_in: written_i, .. }, TypedQueryVariable { var: var_j, bound: bound_j, .. }) =
                (&typed[i], &typed[j]);
            if var_i != var_j || views_structurally_equal(kb, bound_i, bound_j) || !meet(scopes[i], scopes[j]) {
                continue;
            }
            clash = true;
            let relation = typed[i].relation();
            let printer = crate::persistence::print::TermPrinter::new(kb);
            let (first, second) = (printer.print_value(bound_i), printer.print_value(bound_j));
            refused.push((
                TypeError::Other {
                    site: TypeError::here(),
                    span: Some(written_i.span.span),
                    context: TypeErrorContext::rule(relation, RuleField::Whole),
                    expected: format!(
                        "`?{}` at one type where it is read",
                        kb.local_name_of(var_i.name())
                    ),
                    actual: format!("the query types it `{first}` and `{second}` there"),
                },
                Some(written_i.span.source),
            ));
        }
    }
    if clash {
        return;
    }
    let pass = typed_query_variable_pass(kb);
    for (TypedQueryVariable { var, bound, .. }, scope) in typed.iter().zip(&scopes) {
        // In a negand or a branch: the goal and every goal its typed variables added around it —
        // the guard and the type's `fill` — each synthesized from that goal.
        let roots: Vec<Rc<NodeOccurrence>> = match scope {
            None => query.to_vec(),
            Some(written_in) => std::iter::once(Rc::clone(written_in))
                .chain(sites.iter().filter(|site| {
                    site.synthesized_by() == Some(pass)
                        && site.synthesized_from().is_some_and(|from| Rc::ptr_eq(from, written_in))
                }).cloned())
                .collect(),
        };
        for root in &roots {
            for_each_var_leaf(root, &mut |v, leaf| {
                if v == Var::Global(*var) {
                    leaf.set_inferred_type(bound.clone());
                }
            });
        }
    }
}

/// Is `node` `root` or a node under it?
fn holds_node(root: &Rc<NodeOccurrence>, node: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![Rc::clone(root)];
    while let Some(n) = stack.pop() {
        if Rc::ptr_eq(&n, node) {
            return true;
        }
        if let Some(expr) = n.as_expr() {
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
        }
    }
    false
}

/// The goals `goal` holds together, through its conjunctions (`KnowledgeBase::is_goal_conjunction`),
/// `goal` itself where it is no conjunction.
pub(super) fn conjuncts(kb: &KnowledgeBase, goal: &Rc<NodeOccurrence>, out: &mut Vec<Rc<NodeOccurrence>>) {
    match goal.as_expr().and_then(expr_call_parts) {
        Some((functor, pos_args, _)) if kb.is_goal_conjunction(functor, pos_args.len()) => {
            for arg in pos_args {
                conjuncts(kb, arg, out);
            }
        }
        _ => out.push(Rc::clone(goal)),
    }
}

/// The type of each variable of the query's goals `query` that the goals fix, read as a clause's
/// typing reads a rule body's goals ([`collect_occurrence_type_constraints`]), the goals' types
/// alone: what a call's declared parameters and its other arguments say of it. Keyed by the
/// variable's raw id; none where the goals disagree. For the typed variables' check
/// ([`refuse_misfitting_typed_variables`]), which holds a written type to it.
///
/// It refuses nothing, and writes nothing on the goals: the query's own typing does
/// ([`collect_query_var_types`]). MEASURED when it wrote: settling nothing, it cleared what the
/// query's own typing wrote, and `holder(?w: Wrap[T = Int64])` was matched against both facts.
fn query_goal_var_types(kb: &mut KnowledgeBase, query: &[Rc<NodeOccurrence>]) -> HashMap<u32, Value> {
    let mut st = ClauseConstraints::new();
    for goal in query {
        collect_occurrence_type_constraints(kb, goal, None, BodyPos::Goal(GoalCommit::Top), true, &mut st);
    }
    // Two declared positions of one variable that disagree: the query's own typing refuses it.
    if st.subst.is_contradiction() {
        return HashMap::new();
    }
    let site = ClauseSite::Query {
        domain: kb.global_scope().owner(),
        goals: query,
        refuse: false,
        constraint: None,
    };
    settle_late_positions(kb, site, &mut st, &mut Vec::new());
    let subst = std::mem::take(&mut st.subst);
    st.var_types
        .into_iter()
        .filter_map(|(var, mut ty)| {
            loop {
                let (resolved, changed) = crate::kb::node_occurrence::subst_value_type(kb, &ty, &subst);
                ty = resolved;
                if !changed {
                    break;
                }
            }
            type_is_fixed(kb, &ty).then_some((var, ty))
        })
        .collect()
}

/// The concrete type every clause of `relation` gives its column `slot`, as the load typed it:
/// a fact's argument at that slot, a rule's head variable there as its clause's typing stamped
/// it. `None` where a clause gives none, gives an open type, or two clauses differ. Read off
/// what the load stamped, not by typing the stored bodies again: a body the requirement weave
/// elaborated no longer types its variables as the clause was written.
fn stamped_column_type(kb: &mut KnowledgeBase, relation: Symbol, slot: &SlotKey) -> Option<Value> {
    let rids: Vec<RuleId> = kb.rules_by_functor_iter(relation).collect();
    let mut agreed: Option<Value> = None;
    for rid in rids {
        let head = kb.fact_head_term(rid)?;
        let Term::Fn { pos_args, named_args, .. } = kb.get_term(head).clone() else {
            return None;
        };
        let arg = match slot {
            SlotKey::Pos(i) => pos_args.get(*i).copied(),
            SlotKey::Named(k) => named_args
                .iter()
                .find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*k))
                .map(|(_, a)| *a),
        }?;
        let ty = match kb.get_term(arg) {
            Term::Var(Var::DeBruijn(d)) => {
                let d = *d;
                clause_var_stamps(kb, rid).into_iter().find(|(seen, _)| *seen == d)?.1
            }
            // A term's type, which the check below keeps only where it is concrete.
            _ => value_type_term(kb, &Substitution::new(), &Value::term(arg)),
        };
        if !instance_is_concrete(kb, &ty) {
            return None;
        }
        match &agreed {
            Some(seen) if !views_structurally_equal(kb, seen, &ty) => return None,
            Some(_) => {}
            None => agreed = Some(ty),
        }
    }
    agreed
}

/// Proposal 073 §2 — the columns of `relation` that hold instances: a column the clause typing
/// puts at a sort with abstract values (`?s` of `dflted(?s, ?x) :- Sp.dflt(?s, ?x)`, an `Sp`)
/// and each clause writes as a variable, with that type.
pub(super) fn instance_columns(kb: &mut KnowledgeBase, relation: Symbol) -> Vec<(SlotKey, Value)> {
    let Some(columns) = rule_goal_columns(kb, relation, ColumnsOf::Goal) else {
        return Vec::new();
    };
    let rids: Vec<RuleId> = kb.rules_by_functor_iter(relation).collect();
    columns
        .into_iter()
        .filter_map(|(slot, ty)| {
            let ColumnType::Of(ty) = ty else {
                return None;
            };
            abstract_carrier_of(kb, &ty)?;
            rids.iter()
                .all(|&rid| head_slot_is_a_variable(kb, rid, &slot))
                .then_some((slot, ty))
        })
        .collect()
}

/// Does the clause `rid` write its head slot `slot` as a variable?
fn head_slot_is_a_variable(kb: &KnowledgeBase, rid: RuleId, slot: &SlotKey) -> bool {
    let Some(head) = kb.fact_head_term(rid) else {
        return false;
    };
    let Term::Fn { pos_args, named_args, .. } = kb.get_term(head) else {
        return false;
    };
    let arg = match slot {
        SlotKey::Pos(i) => pos_args.get(*i).copied(),
        SlotKey::Named(k) => named_args
            .iter()
            .find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*k))
            .map(|(_, a)| *a),
    };
    arg.is_some_and(|a| matches!(kb.get_term(a), Term::Var(_)))
}

/// One head slot, a named one by its field's name.
pub(super) fn same_slot(kb: &KnowledgeBase, a: &SlotKey, b: &SlotKey) -> bool {
    match (a, b) {
        (SlotKey::Pos(i), SlotKey::Pos(j)) => i == j,
        (SlotKey::Named(x), SlotKey::Named(y)) => kb.local_name_of(*x) == kb.local_name_of(*y),
        _ => false,
    }
}

/// Proposal 073 §2 — `site`, a goal of `callee`, with each argument at a column that holds
/// instances ([`instance_columns`]) paired with its sort's dictionary, built at load, as an
/// operation body pairs an argument at a parameter of that type: `dflted(car(n: 1), ?r)`
/// passes `Instance(<Car's Sp>, car(n: 1))`. A value at the column's own sort is an instance
/// already and passes as it is, as does a clause's variable no position types, which the column
/// types. A query's variable there is refused: a query has no caller to pass the instance, and
/// another of its goals that would bind it is no caller either. `Ok(None)` where nothing is
/// paired; refused where the argument's type is open there, or its sort has no instance of the
/// column's.
fn pack_instance_arguments(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
    callee: Symbol,
    in_query: bool,
) -> Result<Option<Rc<NodeOccurrence>>, TypeError> {
    let Some(Expr::Apply {
        recv_type,
        functor,
        pos_args,
        named_args,
        type_args,
    }) = site.as_expr()
    else {
        return Ok(None);
    };
    let columns = instance_columns(kb, callee);
    if columns.is_empty() {
        return Ok(None);
    }
    let Some(instance_sym) = kb.try_resolve_symbol("anthill.realization.runtime.Instance") else {
        return Ok(None);
    };
    let mut changed = false;
    let mut pack = |kb: &mut KnowledgeBase, slot: SlotKey, arg: &Rc<NodeOccurrence>| {
        let Some((_, column)) = columns.iter().find(|(s, _)| same_slot(kb, s, &slot)) else {
            return Ok(Rc::clone(arg));
        };
        let packed = pack_instance_argument(kb, callee, column, arg, instance_sym, in_query)?;
        changed |= !Rc::ptr_eq(&packed, arg);
        Ok(packed)
    };
    let pos: Vec<Rc<NodeOccurrence>> = pos_args
        .iter()
        .enumerate()
        .map(|(i, a)| pack(kb, SlotKey::Pos(i), a))
        .collect::<Result<_, TypeError>>()?;
    let named: Vec<(Symbol, Rc<NodeOccurrence>)> = named_args
        .iter()
        .map(|(k, a)| Ok((*k, pack(kb, SlotKey::Named(*k), a)?)))
        .collect::<Result<_, TypeError>>()?;
    Ok(changed.then(|| {
        site.rebuilt_expr(Expr::Apply {
            recv_type: recv_type.clone(),
            functor: *functor,
            pos_args: pos,
            named_args: named,
            type_args: type_args.clone(),
        })
    }))
}

/// [`pack_instance_arguments`] for one argument `arg` at a column of type `column`.
fn pack_instance_argument(
    kb: &mut KnowledgeBase,
    callee: Symbol,
    column: &Value,
    arg: &Rc<NodeOccurrence>,
    instance_sym: Symbol,
    in_query: bool,
) -> Result<Rc<NodeOccurrence>, TypeError> {
    // A pair already: a goal routed again once a callee's layout changed.
    if matches!(arg.as_expr(), Some(Expr::Apply { functor, .. }) if *functor == instance_sym) {
        return Ok(Rc::clone(arg));
    }
    let sort = abstract_carrier_of(kb, column).expect("an instance column is at an abstract sort");
    let refusal = |kb: &mut KnowledgeBase, why: String| TypeError::Other {
        site: TypeError::here(),
        span: Some(arg.span.span),
        context: TypeErrorContext::rule(callee, RuleField::Body),
        expected: format!(
            "a value whose sort provides `{}`, the type of the column of `{}` it is passed at",
            short_name_of(kb.qualified_name_of(sort)),
            kb.qualified_name_of(callee),
        ),
        actual: why,
    };
    let is_var = matches!(arg.as_expr(), Some(Expr::Var(_)));
    let untyped_var = is_var && arg.inferred_type().is_none();
    let ty = goal_arg_type(kb, arg).filter(|_| !untyped_var);
    // An instance already, or a variable the column types: as it is — but in a query, which no
    // caller passes one to.
    if ty.as_ref().is_none_or(|ty| abstract_carrier_of(kb, ty).is_some()) {
        if in_query && is_var {
            let why = format!(
                "a variable of the query, for which no caller passes an instance of `{}`: pass a \
                 value of a sort that provides it",
                short_name_of(kb.qualified_name_of(sort)),
            );
            return Err(refusal(kb, why));
        }
        return Ok(Rc::clone(arg));
    }
    let ty = ty.expect("read above");
    if sort_functor_of_view(kb, &ty).is_none() || !instance_is_concrete(kb, &ty) {
        let why = format!(
            "a value at `{}`, a type nothing at the goal fixes, so no instance of `{}` is known \
             for it",
            type_display_name_value(kb, &ty),
            short_name_of(kb.qualified_name_of(sort)),
        );
        return Err(refusal(kb, why));
    }
    let context = TypeErrorContext::rule(callee, RuleField::Body);
    let dict = match instance_dictionary_at_place(kb, sort, &ty, column, context) {
        Ok(dict) => dict,
        Err(why) => {
            let why = format!("a `{}`: {why}", type_display_name_value(kb, &ty));
            return Err(refusal(kb, why));
        }
    };
    Ok(instance_pair_node(instance_sym, dict, arg))
}

/// The dictionary a value of the concrete type `ty` is paired with at a place of type `column`,
/// headed by `sort`, a sort with abstract values (073 §2): the place's own written type first —
/// `Car provides Sp[T = Int64]` is no `Sp[T = String]`, though `Car`'s provision answers for
/// `Sp` — and then the instance `ty`'s provision answers with. `context` is read only where the
/// type does not fit, to build a message this does not keep.
fn instance_dictionary_at_place(
    kb: &mut KnowledgeBase,
    sort: Symbol,
    ty: &Value,
    column: &Value,
    context: TypeErrorContext,
) -> Result<Value, String> {
    let carrier = carrier_at_place(kb, ty, column, context)?;
    instance_dictionary_at(kb, sort, carrier, ty, column)
}

/// The sort a value of the concrete type `ty` is an instance of at a place of type `column`, a
/// type headed by a sort with abstract values: `ty`'s own sort, once `ty` is checked against the
/// place's written type (see [`instance_dictionary_at_place`]).
fn carrier_at_place(kb: &mut KnowledgeBase, ty: &Value, column: &Value, context: TypeErrorContext) -> Result<Symbol, String> {
    let fits = matches!(
        validate_arg_against_param(kb, &mut Substitution::new(), ty, column, None, context, None),
        ArgValidation::Ok
    );
    if !fits {
        return Err(format!("it is no `{}`", type_display_name_value(kb, column)));
    }
    let carrier = sort_functor_of_view(kb, ty)
        .ok_or_else(|| format!("`{}` names no sort", type_display_name_value(kb, ty)))?;
    Ok(kb.canonical_sort_sym(kb.type_arg_owner(carrier).unwrap_or(carrier)))
}

/// The dictionary a value of type `ty`, read from outside any body at its declared type `column`
/// — a type headed by a sort with abstract values (073 §2) — is paired with: the pair an
/// operation body builds where a value of a provider is used at the abstract sort, and a rule
/// body's argument at such a column ([`pack_instance_argument`]). For `term_ser`, whose decoder
/// reads `ty` off the value ([`host_value_type`]) and whose `as_instance` reads it from the place
/// as well ([`provided_type_at_place`]), since a value read from outside does not say every
/// parameter its place fixes (`nil` at `Stream[T = Int64]`). Refused where `ty` is no `column`,
/// where nothing fixes it, or where no provision answers for it.
pub(crate) fn instance_dictionary_at_read_type(kb: &mut KnowledgeBase, ty: &Value, column: &Value) -> Result<Value, String> {
    let sort = abstract_carrier_of(kb, column).ok_or_else(|| {
        format!("`{}` is no sort with abstract values", type_display_name_value(kb, column))
    })?;
    if !instance_is_concrete(kb, ty) {
        return Err(format!(
            "a value at `{}`, a type nothing fixes, so no instance of `{}` is known for it",
            type_display_name_value(kb, ty),
            short_name_of(kb.qualified_name_of(sort)),
        ));
    }
    // No operation, rule or field is being checked: the place is the value's own.
    let context = TypeErrorContext::LetBinding { var: sort };
    let carrier = carrier_at_place(kb, ty, column, context)?;
    instance_dictionary_at(kb, sort, carrier, ty, column)
}

/// Proposal 073 §2 — the body of `rid` with each argument of an operation's call at a parameter
/// typed by a sort with abstract values paired with its sort's dictionary at load, as an
/// operation body's argument is: `head(cons(7, nil))` passes `Instance(<List's Stream>, cons(7,
/// nil))`, and `total([car(n: 1), van(n: 2)])` at `xs: List[T = Sp]` each element at `Sp`. A
/// value whose type the clause does not know is passed as it is, and nothing pairs it when the
/// call runs. `None` where nothing is paired.
fn pack_call_arguments(kb: &mut KnowledgeBase, rid: RuleId) -> Option<Vec<Rc<NodeOccurrence>>> {
    let instance_sym = kb.try_resolve_symbol("anthill.realization.runtime.Instance")?;
    let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let packed: Vec<Rc<NodeOccurrence>> =
        body.iter().map(|g| pack_calls_under(kb, g, instance_sym, &[], &[])).collect();
    packed
        .iter()
        .zip(&body)
        .any(|(a, b)| !Rc::ptr_eq(a, b))
        .then_some(packed)
}

/// `goal`, one no rule's body holds, with its calls' arguments paired as a rule body's are at load
/// ([`pack_call_arguments`]). Not every instance can be read off a value when the call runs: a
/// `HashSet` does not say what its elements are, and `ok({1, 2})` over `s: Set[T = Int64]` failed
/// there, as an error of the evaluator's own.
pub(super) fn calls_paired(
    kb: &mut KnowledgeBase,
    goal: &Rc<NodeOccurrence>,
) -> Rc<NodeOccurrence> {
    match kb.try_resolve_symbol("anthill.realization.runtime.Instance") {
        Some(instance) => pack_calls_under(kb, goal, instance, &[], &[]),
        None => Rc::clone(goal),
    }
}

/// `goal`, an equation's guard or a goal of a contract, with its calls dispatched as a rule body's
/// are ([`dispatch_calls_in_occ`]). It is no clause's, and no equation is applied in it. Its
/// calls' arguments are yet to be paired ([`calls_paired`]).
pub(super) fn goal_dispatched(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    goal: &Rc<NodeOccurrence>,
    errors: &mut Vec<TypeError>,
) -> Rc<NodeOccurrence> {
    dispatch_calls_in_occ(kb, env, &(false, Vec::new()), goal, None, errors)
}

/// [`pack_call_arguments`] for the tree under `node`, children first. `known` gives the type of
/// an argument by its term where the caller knows more of it than the argument itself says (a
/// call's argument substituted into its callee's guard), and `unpaired` the terms of the arguments
/// that are a name the caller binds, which are not paired, whatever type their place carries. A
/// call held in a quote is data, and nothing in it is paired.
pub(super) fn pack_calls_under(
    kb: &mut KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    instance_sym: Symbol,
    known: &[(TermId, Value)],
    unpaired: &[TermId],
) -> Rc<NodeOccurrence> {
    let Some(expr) = node.as_expr() else {
        return Rc::clone(node);
    };
    // A quote holds what is written: a pair put in it is no part of the fact that has the quote.
    if expr_call_parts(expr).is_some_and(|(functor, ..)| kb.is_quote_functor(functor)) {
        return Rc::clone(node);
    }
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
    for_each_child(expr, |c| children.push(Rc::clone(c)));
    let rebuilt: Vec<Rc<NodeOccurrence>> =
        children.iter().map(|c| pack_calls_under(kb, c, instance_sym, known, unpaired)).collect();
    let node = crate::kb::simp_rewrite::reassemble(node, &rebuilt);
    let (functor, pos_args, named_args) = match node.as_expr() {
        Some(Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        }) => (*functor, pos_args.clone(), named_args.clone()),
        Some(Expr::ApplyWithin {
            functor,
            args,
            named_args,
            ..
        }) => (*functor, args.clone(), named_args.clone()),
        _ => return node,
    };
    let target = node.classified_target().unwrap_or(functor);
    let params: Vec<(Symbol, Value)> = match node.call_params().filter(|_| target == functor) {
        Some(at_call) => at_call.to_vec(),
        None => match crate::kb::op_info::lookup_operation_info(kb, target) {
            Some(info) => info.params.clone(),
            None => return node,
        },
    };
    if !params.iter().any(|(_, ty)| type_names_abstract_carrier(kb, ty)) {
        return node;
    }
    let pos_params = positional_param_indices(kb, &params, pos_args.len(), &named_args);
    let mut changed = false;
    let pos: Vec<Rc<NodeOccurrence>> = pos_args
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let at = pos_params.get(i).copied().flatten().and_then(|p| params.get(p));
            match at.and_then(|(_, ty)| pack_at_type(kb, a, ty, instance_sym, known, unpaired)) {
                Some(packed) => {
                    changed = true;
                    packed
                }
                None => Rc::clone(a),
            }
        })
        .collect();
    let named: Vec<(Symbol, Rc<NodeOccurrence>)> = named_args
        .iter()
        .map(|(k, a)| {
            let at = params.iter().find(|(p, _)| kb.local_name_of(*p) == kb.local_name_of(*k));
            match at.map(|(_, ty)| ty.clone()).and_then(|ty| pack_at_type(kb, a, &ty, instance_sym, known, unpaired)) {
                Some(packed) => {
                    changed = true;
                    (*k, packed)
                }
                None => (*k, Rc::clone(a)),
            }
        })
        .collect();
    if !changed {
        return node;
    }
    let expr = match node.as_expr().expect("read above").clone() {
        Expr::Apply {
            recv_type,
            functor,
            type_args,
            ..
        } => Expr::Apply {
            recv_type,
            functor,
            pos_args: pos,
            named_args: named,
            type_args,
        },
        Expr::ApplyWithin {
            functor,
            requirements,
            type_args,
            ..
        } => Expr::ApplyWithin {
            functor,
            args: pos,
            named_args: named,
            requirements,
            type_args,
        },
        _ => unreachable!("a call, read above"),
    };
    node.rebuilt_expr(expr)
}

/// `arg` as a value at type `expected`: paired where `expected` is a sort with abstract values
/// and `arg` is of a sort that provides it, its fields so where it is a construction, or a tuple,
/// at a type that holds such a sort (`cons(car(n: 1), nil)` at `List[T = Sp]`, `(a: car(n: 1), b:
/// 2)` at `(a: Sp, b: Int64)`). `None` where nothing is
/// paired: a value at the abstract sort already, or one whose type is not known here.
fn pack_at_type(
    kb: &mut KnowledgeBase,
    arg: &Rc<NodeOccurrence>,
    expected: &Value,
    instance_sym: Symbol,
    known: &[(TermId, Value)],
    unpaired: &[TermId],
) -> Option<Rc<NodeOccurrence>> {
    match arg.as_expr()? {
        Expr::Apply { functor, .. } if *functor == instance_sym => return None,
        _ => {}
    }
    // An argument with no term form (a `lambda`) is none of the terms `unpaired` and `known`
    // name, so neither answers for it (WI-20261221-0H36M: it reified to `⊥`, and a debug build
    // asserted).
    if !unpaired.is_empty()
        && crate::kb::node_occurrence::try_occurrence_to_term(kb, arg)
            .is_some_and(|t| unpaired.contains(&t))
    {
        return None;
    }
    if let Some(sort) = abstract_carrier_of(kb, expected) {
        let untyped_var = matches!(arg.as_expr(), Some(Expr::Var(_))) && arg.inferred_type().is_none();
        // A type the typer gave the argument where its value alone says less (`[]` handed to a
        // `List[T = Int64]`) is the argument's: its own stamp, or the one `known` gives its term.
        let known_ty = (!known.is_empty())
            .then(|| {
                let term = crate::kb::node_occurrence::try_occurrence_to_term(kb, arg)?;
                known.iter().find(|(t, _)| *t == term).map(|(_, ty)| ty.clone())
            })
            .flatten();
        let ty = match arg.inferred_type().or(known_ty).filter(|t| instance_is_concrete(kb, t)) {
            Some(t) => t,
            None => goal_arg_type(kb, arg).filter(|_| !untyped_var)?,
        };
        // A type its element leaves open (`[]`'s `List[T = ?]`) still names its carrier, and a
        // provision that does not read the open part builds there (`List provides Stream`);
        // one that does (`ListShow` over `Show[T = E]`) fails to, and the value is left as it is.
        if abstract_carrier_of(kb, &ty).is_some() {
            return None;
        }
        let carrier = sort_functor_of_view(kb, &ty)?;
        let carrier = kb.canonical_sort_sym(kb.type_arg_owner(carrier).unwrap_or(carrier));
        let dict = instance_dictionary_at(kb, sort, carrier, &ty, expected).ok()?;
        return Some(instance_pair_node(instance_sym, dict, arg));
    }
    if !type_names_abstract_carrier(kb, expected) {
        return None;
    }
    if matches!(type_head(kb, expected), TypeHead::NamedTuple) {
        let Some((None, positional, named)) = construction_parts(kb, arg) else {
            return None;
        };
        let labelled: Vec<(String, Rc<NodeOccurrence>)> = positional
            .iter()
            .enumerate()
            .map(|(i, a)| (crate::intern::positional_label(i), Rc::clone(a)))
            .chain(
                named
                    .iter()
                    .map(|(label, a)| (kb.local_name_of(*label).to_owned(), Rc::clone(a))),
            )
            .collect();
        let components: Vec<Rc<NodeOccurrence>> = labelled
            .into_iter()
            .map(|(label, a)| {
                tuple_component_type(kb, expected, &label)
                    .and_then(|ty| pack_at_type(kb, &a, &ty, instance_sym, known, unpaired))
                    .unwrap_or(a)
            })
            .collect();
        let packed = crate::kb::simp_rewrite::reassemble(arg, &components);
        return (!Rc::ptr_eq(&packed, arg)).then_some(packed);
    }
    let (_, type_args) = parametric_view_parts(kb, expected)?;
    match arg.as_expr()? {
        Expr::ListLit(elems) => {
            let elem = type_args.first().map(|(_, t)| t.clone())?;
            let mut changed = false;
            let packed: Vec<Rc<NodeOccurrence>> = elems
                .iter()
                .map(|e| match pack_at_type(kb, e, &elem, instance_sym, known, unpaired) {
                    Some(p) => {
                        changed = true;
                        p
                    }
                    None => Rc::clone(e),
                })
                .collect();
            changed.then(|| arg.rebuilt_expr(Expr::ListLit(packed)))
        }
        Expr::Apply {
            recv_type,
            functor,
            pos_args,
            named_args,
            type_args: written,
        } => {
            let sort = kb.sort_of_constructor(*functor)?;
            let fields = kb.entity_field_types(*functor)?.to_vec();
            let mut changed = false;
            let mut field_at = |kb: &mut KnowledgeBase, field: Option<&(Symbol, Value)>, a: &Rc<NodeOccurrence>| {
                let packed = field
                    .and_then(|(_, fty)| field_type_at(kb, sort, fty, expected, &type_args))
                    .and_then(|ty| pack_at_type(kb, a, &ty, instance_sym, known, unpaired));
                match packed {
                    Some(p) => {
                        changed = true;
                        p
                    }
                    None => Rc::clone(a),
                }
            };
            let pos: Vec<Rc<NodeOccurrence>> =
                pos_args.iter().enumerate().map(|(i, a)| field_at(kb, fields.get(i), a)).collect();
            let named: Vec<(Symbol, Rc<NodeOccurrence>)> = named_args
                .iter()
                .map(|(k, a)| {
                    let field = fields.iter().find(|(f, _)| kb.local_name_of(*f) == kb.local_name_of(*k));
                    (*k, field_at(kb, field, a))
                })
                .collect();
            changed.then(|| {
                arg.rebuilt_expr(Expr::Apply {
                    recv_type: recv_type.clone(),
                    functor: *functor,
                    pos_args: pos,
                    named_args: named,
                    type_args: written.clone(),
                })
            })
        }
        _ => None,
    }
}

/// Route the goals of `rid`, and store the body.
fn route_clause_goals(
    kb: &mut KnowledgeBase,
    routing: &mut Routing,
    rid: RuleId,
    relation: Symbol,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) {
    if let Some(body) = pack_call_arguments(kb, rid) {
        kb.set_rule_body_nodes(rid, body);
    }
    let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
    for site in goal_sites(kb, rid) {
        let Some(callee) = relation_goal_callee(kb, &site) else {
            continue;
        };
        let writer = GoalWriter::Clause { rid, relation };
        if let Some(marker) = route_goal(kb, routing, writer, &site, callee, refused) {
            wraps.push((site, marker));
        }
    }
    route_fact_goals(kb, routing, rid, relation, &mut wraps, refused);
    if wraps.is_empty() {
        return;
    }
    let body = sites_replaced(kb, kb.rule_body_nodes(rid), &wraps);
    kb.set_rule_body_nodes(rid, body);
}

/// 077 S3.4 (060.1 §9 items 4 and 6) — each goal of clause `rid` over a parametrized relation of
/// facts rides in its citation marker with the key it selects its facts by
/// ([`crate::kb::resolve::WITHIN_FACT_TYPE`]): the key the clause's typing wrote on it
/// ([`stamp_fact_goal_keys`]), each type parameter of the clause in it read through its
/// `SortDomain` ([`fact_key_in_run_terms`]). A goal whose key reaches a parameter no `SortDomain` of
/// the clause names is refused, naming the guard to write.
fn route_fact_goals(
    kb: &mut KnowledgeBase,
    routing: &Routing,
    rid: RuleId,
    relation: Symbol,
    wraps: &mut Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)>,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) {
    let fd = routing.syms.fd;
    for site in goal_sites(kb, rid) {
        let Some(key) = site.fact_key() else {
            continue;
        };
        let Some(Expr::Apply { functor, .. }) = site.as_expr() else {
            unreachable!("a goal over facts is an application");
        };
        let functor = *functor;
        let key = match fact_key_in_run_terms(kb, fd, rid, key) {
            Ok(key) => key,
            Err(param) => {
                refused.push((
                    fact_goal_without_domain(kb, rid, relation, functor, &site, param),
                    Some(site.span.source),
                ));
                continue;
            }
        };
        write_fact_type(kb, routing, site, key, wraps);
    }
}

/// 077 S3.4 — write `key`, the type the goal `site` selects a parametrized relation's facts by,
/// in its citation marker as its `fact_type` entry ([`crate::kb::resolve::WITHIN_FACT_TYPE`]):
/// on the marker its routing built, or on one of its own, which carries nothing else.
fn write_fact_type(
    kb: &mut KnowledgeBase,
    routing: &Routing,
    site: Rc<NodeOccurrence>,
    key: TermId,
    wraps: &mut Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)>,
) {
    let Some(Expr::Apply { functor, .. }) = site.as_expr() else {
        unreachable!("a goal over facts is an application");
    };
    let functor = *functor;
    let label = kb.intern(crate::kb::resolve::WITHIN_FACT_TYPE);
    let (span, owner) = (site.span, site.owner);
    let entry = (label, NodeOccurrence::new_expr(Expr::Spliced(Value::term(key)), span, owner));
    match wraps.iter_mut().find(|(s, _)| Rc::ptr_eq(s, &site)) {
        Some((_, marker)) => {
            let Some(Expr::Apply {
                recv_type,
                functor,
                pos_args,
                named_args,
                type_args,
            }) = marker.as_expr()
            else {
                unreachable!("a citation marker is an application");
            };
            let mut named_args = named_args.clone();
            named_args.push(entry);
            *marker = marker.rebuilt_expr(Expr::Apply {
                recv_type: recv_type.clone(),
                functor: *functor,
                pos_args: pos_args.clone(),
                named_args,
                type_args: type_args.clone(),
            });
        }
        None => {
            let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
            let marker = NodeOccurrence::synthesized_call(
                routing.syms.within,
                vec![with_type_args(&site, Vec::new()), node(Expr::Ref(functor))],
                vec![entry],
                Rc::clone(&site),
                routing.syms.marker_pass,
                owner,
            );
            wraps.push((site, marker));
        }
    }
}

/// A type parameter a fact goal's key reaches that no `SortDomain` of its clause names: its frame
/// slot, or the variable of a sort's parameter the clause's frame does not hold.
#[derive(Clone, Copy, Debug)]
enum FactKeyParam {
    Slot(u32),
    Unheld(VarId),
}

/// 077 S3.4 — `key`, a fact goal's key in its clause's own terms ([`FactGoalKey`]), in the terms the
/// clause RUNS in: each type parameter of the clause in it (`Var::DeBruijn(d)`) the variable its
/// `SortDomain` dictionary is read into — a typed column's parameter read of it
/// ([`domain_param_read_slot`]), or a `SortDomain` guard at it (`SortDomain[T = T]`) — which the
/// resolver reads as the type the dictionary names (default 3 of the S3 design). `Err` with the
/// first parameter no such read names (§9 item 6).
///
/// A `SortDomainFill` names a type too, and not always the whole of it: that of `Set[Int64]` holds
/// nothing at its parameter. A clause that holds one alone has taken a `SortDomain` read for the
/// key ([`take_reads_for_fact_keys`]).
fn fact_key_in_run_terms(kb: &mut KnowledgeBase, fd: Symbol, rid: RuleId, key: TermId) -> Result<TermId, FactKeyParam> {
    let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let reads = clause_requirement_reads(kb, fd, &body);
    use crate::kb::fill_derive::DomainMember;
    let mut dictionaries: Vec<(u32, u32)> = Vec::new();
    for read in &reads {
        // A requirement that a sort's rule writes at the sort's parameter (`SortDomain[A]`).
        let of_type = domain_type_read_type(kb, read).and_then(|(spec, at)| match at.head(kb) {
            ViewHead::Var(Var::DeBruijn(d)) => Some((d, domain_read_member(kb, spec))),
            _ => None,
        });
        let at = match domain_param_read_slot(kb, read) {
            Some(d) => Some((d, domain_param_read_member(kb, read))),
            None if of_type.is_some() => of_type,
            None => guard_read_parts(kb, read).and_then(|(spec, carrier, instance)| {
                let member = DomainMember::of_spec(kb, spec)?;
                (debruijn_vars(kb, instance.expect_term()) == [carrier]).then_some((carrier, member))
            }),
        };
        let Some((d, DomainMember::Check)) = at else { continue };
        let Some(Expr::Var(Var::DeBruijn(out))) = requirement_read_out(kb, fd, read).and_then(|o| o.as_expr()) else {
            continue;
        };
        if !dictionaries.iter().any(|(p, _)| *p == d) {
            dictionaries.push((d, *out));
        }
    }
    // The key was written before the clause took its reads: a parameter of the clause's sort that
    // no column names is the sort's variable in it, and a slot of the frame since such a read.
    let globals = kb.rule_globals(rid).to_vec();
    let slot_of = move |v: VarId| globals.iter().position(|g| *g == v).map(|at| (globals.len() - 1 - at) as u32);
    fn walk(
        kb: &mut KnowledgeBase,
        t: TermId,
        slot_of: &dyn Fn(VarId) -> Option<u32>,
        dictionaries: &[(u32, u32)],
    ) -> Result<TermId, FactKeyParam> {
        let read_at = |d: u32| dictionaries.iter().find(|(p, _)| *p == d).map(|&(_, out)| out);
        match kb.get_term(t).clone() {
            Term::Var(v @ (Var::DeBruijn(_) | Var::Global(_))) => {
                let (slot, unread) = match v {
                    Var::DeBruijn(d) => (Some(d), FactKeyParam::Slot(d)),
                    Var::Global(v) => (slot_of(v), FactKeyParam::Unheld(v)),
                    Var::Rigid(_) => unreachable!("matched above"),
                };
                let Some(out) = slot.and_then(read_at) else { return Err(unread) };
                Ok(kb.alloc(Term::Var(Var::DeBruijn(out))))
            }
            Term::Fn {
                functor,
                pos_args,
                named_args,
            } => {
                let mut pos: SmallVec<[TermId; 4]> = SmallVec::with_capacity(pos_args.len());
                for a in pos_args {
                    pos.push(walk(kb, a, slot_of, dictionaries)?);
                }
                let mut named: SmallVec<[(Symbol, TermId); 2]> = SmallVec::with_capacity(named_args.len());
                for (k, a) in named_args {
                    named.push((k, walk(kb, a, slot_of, dictionaries)?));
                }
                Ok(kb.alloc(Term::Fn {
                    functor,
                    pos_args: pos,
                    named_args: named,
                }))
            }
            _ => Ok(t),
        }
    }
    walk(kb, key, &slot_of, &dictionaries)
}

/// 060.1 §9 item 6 — the refusal of a goal over `functor`'s facts, in clause `rid` of `relation`,
/// at a type parameter of the clause no `SortDomain` of it names: a goal over facts selects them
/// by type, and at a parameter the type is known when the goal runs only through its
/// `SortDomain`, which the clause states with a guard.
fn fact_goal_without_domain(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    relation: Symbol,
    functor: Symbol,
    site: &Rc<NodeOccurrence>,
    param: FactKeyParam,
) -> TypeError {
    let of_var = |v: VarId| {
        let name = kb.type_param_of_canonical_var(v).unwrap_or(v.name());
        short_name_of(kb.local_name_of(name)).to_owned()
    };
    let name = match param {
        FactKeyParam::Slot(d) => kb
            .rule_type_params(rid)
            .iter()
            .find(|(_, p)| *p == d)
            .map(|(name, _)| short_name_of(kb.local_name_of(*name)).to_owned())
            .unwrap_or_else(|| {
                let globals = kb.rule_globals(rid);
                of_var(globals[globals.len() - 1 - d as usize])
            }),
        FactKeyParam::Unheld(v) => of_var(v),
    };
    TypeError::Other {
        site: TypeError::here(),
        span: Some(site.span.span),
        context: TypeErrorContext::rule(relation, RuleField::Body),
        expected: format!(
            "a `SortDomain` the clause holds at `{name}`, which names the type this goal over `{}`'s \
             facts selects them by when it runs",
            kb.local_name_of(functor),
        ),
        actual: format!(
            "the goal is at the clause's type parameter `{name}`, and the clause holds no `SortDomain` \
             there: a goal over facts selects them by their type, and reads no type off a value \
             (proposal 060.1 §9 items 4 and 6) — write the guard, `:- SortDomain[T = {name}]`"
        ),
    }
}

/// Where a routed goal is written: a clause of `relation`, or a query, which no caller passes
/// a requirement and which is typed where it is read (proposal 073 §6.2).
#[derive(Clone, Copy)]
enum GoalWriter {
    Clause { rid: RuleId, relation: Symbol },
    Query,
}

impl GoalWriter {
    fn clause(self) -> Option<RuleId> {
        match self {
            GoalWriter::Clause { rid, .. } => Some(rid),
            GoalWriter::Query => None,
        }
    }
}

/// The marker `site` — a goal of `callee` written by `writer` — rides in, or `None` where it
/// passes its callee nothing.
fn route_goal(
    kb: &mut KnowledgeBase,
    routing: &mut Routing,
    writer: GoalWriter,
    site: &Rc<NodeOccurrence>,
    callee: Symbol,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) -> Option<Rc<NodeOccurrence>> {
    let packed = match pack_instance_arguments(kb, site, callee, matches!(writer, GoalWriter::Query)) {
        Ok(packed) => packed,
        Err(refusal) => {
            refused.push((refusal, Some(site.span.source)));
            return None;
        }
    };
    let counts = routing.layout(kb, callee);
    let total: usize = counts.iter().map(|(_, n)| n).sum();
    // The type arguments of a goal are no part of the term that is matched: they leave it here where
    // the callee reads no provider too.
    if total == 0 && packed.is_none() && call_type_args_of(site).is_none() {
        return None;
    }
    // The bracket's instance, built here: nothing a caller passes can change it — a sort's
    // bracket on the relation, or the goal's own on what the relation declares (060.1 §2).
    // Beside it, what the goal fixes each parameter of the callee's sort to — its bracket, an
    // argument at a column typed with it, the parameter's default — which a guard of the callee
    // that names one is built at; read for a goal with no bracket where a guard is built.
    let bracketed = call_recv_type_of(site).is_some() || call_type_args_of(site).is_some();
    let (built, mut sort_params): (_, Option<Vec<CitedParam>>) = if bracketed {
        let mut misfits = Vec::new();
        let (routes, params) = match bracketed_goal_routes(kb, site, callee, &mut misfits) {
            Ok(routes) => routes,
            Err(refusal) => {
                refused.push((refusal, Some(site.span.source)));
                return None;
            }
        };
        for misfit in misfits {
            refused.push(citation_misfit_error(kb, callee, site.span, misfit));
        }
        (routes, Some(params))
    } else {
        (SmallVec::new(), None)
    };
    // A goal of the clause's own relation at its own column types: the clause's parameters,
    // at its own offset in the layout.
    let own: Option<(usize, Vec<Rc<NodeOccurrence>>)> = match writer {
        GoalWriter::Clause { rid, relation } if callee == relation => Some(rid),
        _ => None,
    }
    .map(|rid| {
            let at = counts.iter().position(|(r, _)| *r == rid)?;
            if !keeps_its_column_types(kb, rid, site) || !keeps_its_instance(kb, rid, site) {
                return None;
            }
            let offset: usize = counts[..at].iter().map(|(_, n)| n).sum();
            let fd = routing.syms.fd;
            let vars = clause_requirement_reads(kb, fd, kb.rule_body_nodes(rid))
                .iter()
                .map(|read| Rc::clone(requirement_read_out(kb, fd, read).expect("a read has an `out`")))
                .collect();
            Some((offset, vars))
        })
    .flatten();
    // Each position of the layout as the clause and the read it is, for the routes a declared
    // requirement of the clause gives (`declared_route`).
    let positions: Vec<(RuleId, usize)> = counts
        .iter()
        .flat_map(|&(r, n)| (0..n).map(move |k| (r, k)))
        .collect();
    let mut callee_reads: HashMap<RuleId, Vec<Rc<NodeOccurrence>>> = HashMap::new();
    let mut tie: Option<(Symbol, Symbol)> = None;
    // Two requirements the caller's sort states with no name at instances the goal's both fit.
    let mut instances_tie: Option<(String, String)> = None;
    // Where the goal cannot be read as a citation of its callee, for the guard it builds.
    let mut unread: Option<TypeError> = None;
    // The caller's frame slots for its sort's parameters, which a requirement it hands on is at.
    let caller_sort_slots: Vec<u32> = writer.clause().map(|rid| sort_param_slots(kb, rid)).unwrap_or_default();
    let declared: Vec<GuardRoute> = positions
        .iter()
        .map(|&(crid, k)| {
            let fd = routing.syms.fd;
            let params = callee_reads
                .entry(crid)
                .or_insert_with(|| clause_requirement_reads(kb, fd, kb.rule_body_nodes(crid)));
            let Some(read) = params.get(k) else {
                return GuardRoute::NoGuard;
            };
            let read = Rc::clone(read);
            // 077 S3.3 — a typed column's parameter read: the parameter's `SortDomain` where the
            // goal fixes it ([`domain_param_route`]).
            if let Some(p) = domain_param_read_slot(kb, &read) {
                let want = domain_param_read_member(kb, &read);
                let route = domain_param_route(kb, fd, writer.clause(), site, callee, crid, p, want);
                return match is_written_test(kb, fd, crid, &read) {
                    true => written_test_route(kb, fd, writer.clause(), route, bracketed),
                    false => route,
                };
            }
            // 077 S3b.6b+ — the callee's implicit `SortDomain` read: the `SortDomain` of its type
            // at the types the goal fixes, routed as a typed column's read is, the caller's own
            // implicit read of it where it takes one.
            if let Some((read_of, tau)) = domain_type_read_type(kb, &read) {
                let want = domain_read_member(kb, read_of);
                let route = match domain_type_at_goal(kb, writer.clause(), site, callee, crid, &tau) {
                    Ok(Some(at)) => match (
                        stamped_type_route(kb, fd, writer.clause(), &at, want, &|kb, part| {
                            let shown = part.unwrap_or_else(|| type_display_name_value(kb, &at));
                            every_instance_refusal_text(kb, callee, &EveryInstanceOf::Type(shown), false)
                        }),
                        writer.clause(),
                    ) {
                        (GuardRoute::NoGuard, Some(rid)) => match callers_domain_type_read(kb, fd, rid, &at, want) {
                            Some(out) => GuardRoute::Declared(out),
                            None => match unheld_at_goal(kb, fd, rid, site, crid, None, &at, want) {
                                Some(unheld) => GuardRoute::Unheld(unheld, want),
                                None => GuardRoute::NoGuard,
                            },
                        },
                        (route, _) => route,
                    },
                    Ok(None) => GuardRoute::NoGuard,
                    Err(DomainTypeMiss::Unread(refusal)) => {
                        unread.get_or_insert(refusal);
                        GuardRoute::NoGuard
                    }
                    // A bracket's citation has refused the parameter it leaves unfixed: one
                    // fault, one refusal.
                    Err(DomainTypeMiss::Unfixed(_)) if bracketed => GuardRoute::NoGuard,
                    Err(DomainTypeMiss::Unfixed(why)) => GuardRoute::UnfixedType(why),
                };
                return match is_written_test(kb, fd, crid, &read) {
                    true => written_test_route(kb, fd, writer.clause(), route, bracketed),
                    false => route,
                };
            }
            let Some((spec, carrier, instance)) = guard_read_parts(kb, &read) else {
                // A read the callee takes for a call is passed the requirement the caller's sort
                // states at the call's receiver, which the caller reads for it
                // (`install_sort_requirement_reads`); a slot read, the slot's requirement at the
                // goal's types where they make it concrete, or the caller's own guard where its
                // carrier is a parameter of the caller ([`slot_read_at_goal`]); any other passes
                // what it did.
                let handed = writer.clause().and_then(|rid| {
                    let (spec, at_goal) = call_read_at_goal(kb, rid, &caller_sort_slots, site, crid, &read)?;
                    sort_requirement_read(kb, fd, rid, spec, &at_goal)
                });
                if let Some(var) = handed {
                    return GuardRoute::Declared(var);
                }
                // A read the callee takes for a call that is its sort's requirement (060.1
                // §8.2; a spec's own rule reads the spec, §3), at a concrete type the goal puts
                // the call's receiver at: built here, as a guard's at that type is.
                // `viaGood(?y) :- src(?y), Pred.good(?y)` over `sort Pred { rule good(?x: T) :-
                // ok(?x) }` passes `Pred[T = Leaf]`'s. Where the provisions build none there, the
                // goal is refused as for a guard.
                if let Some((read_spec, slot, stated)) = sorts_call_read_instance(kb, crid, &read) {
                    let at = guard_carrier_at_goal(kb, site, crid, slot);
                    // At a type parameter of the caller, the requirement its one element: the
                    // caller's own guard of the spec there, as for a slot read.
                    let only_the_carrier = debruijn_vars(kb, stated) == [slot];
                    if let Some(var) = at
                        .as_ref()
                        .filter(|_| only_the_carrier)
                        .zip(writer.clause())
                        .and_then(|(at, caller)| callers_own_guard(kb, fd, caller, read_spec, at, &mut tie))
                    {
                        return GuardRoute::Declared(var);
                    }
                    if let Some(at) = at.filter(|at| instance_is_concrete(kb, at)) {
                        if sort_params.is_none() {
                            match goal_sort_param_values(kb, site, callee) {
                                Ok(params) => sort_params = Some(params),
                                Err(refusal) => {
                                    unread.get_or_insert(refusal);
                                    return GuardRoute::NoGuard;
                                }
                            }
                        }
                        let sort_params = sort_params.as_deref().expect("read above");
                        return match dictionary_at_goal(kb, site, callee, crid, slot, &Value::term(stated), &at, sort_params) {
                            Ok(dict) => GuardRoute::Concrete(dict),
                            Err(GoalDictMiss::Unfixed(_)) if bracketed => GuardRoute::NoGuard,
                            Err(GoalDictMiss::Unfixed(why) | GoalDictMiss::Fetch(why)) => GuardRoute::Unbuilt(read_spec, why),
                        };
                    }
                }
                return slot_read_at_goal(kb, fd, writer.clause(), site, crid, &read, &mut tie)
                    .unwrap_or(GuardRoute::NoGuard);
            };
            let at = guard_carrier_at_goal(kb, site, crid, carrier);
            // Each other type parameter the guard names at an element, with the caller's
            // parameter the goal puts there (`Conv[A = X, B = U]` reached at the caller's `U`).
            let elements: Vec<(u32, u32)> = guard_element_vars(kb, crid, instance.expect_term(), carrier)
                .into_iter()
                .filter_map(|e| {
                    let rid = writer.clause()?;
                    let at_e = guard_carrier_at_goal(kb, site, crid, e)?;
                    Some((e, caller_param_at(kb, rid, &at_e)?))
                })
                .collect();
            if let Some(var) = at.as_ref().zip(writer.clause()).and_then(|(at, rid)| {
                declared_route(kb, fd, rid, spec, carrier, &elements, &instance, at, &mut tie)
            }) {
                return GuardRoute::Declared(var);
            }
            // Kernel-language §5.3 — the caller's requirement holds its spec's `requires` chain:
            // where none of the caller's is the callee's own, one that holds it passes that part.
            if let Some(rid) = writer.clause().filter(|_| tie.is_none()) {
                let params: Vec<u32> = kb.rule_type_params(rid).iter().map(|(_, d)| *d).collect();
                let at_goal =
                    guard_instance_at_goal(kb, rid, &params, site, crid, carrier, instance.expect_term());
                if let Some(at_goal) = at_goal {
                    let held = clause_guards(kb, fd, rid);
                    match taken_from_guards(kb, &held, spec, &Value::term(at_goal.instance), site) {
                        TakenRequirement::Part(part) => return GuardRoute::Declared(part),
                        TakenRequirement::Two(first, second) => {
                            tie = Some((first, second));
                            return GuardRoute::NoGuard;
                        }
                        TakenRequirement::None => {}
                    }
                }
            }
            match at {
                Some(at) if instance_is_concrete(kb, &at) => {
                    if sort_params.is_none() {
                        match goal_sort_param_values(kb, site, callee) {
                            Ok(params) => sort_params = Some(params),
                            Err(refusal) => {
                                unread.get_or_insert(refusal);
                                return GuardRoute::NoGuard;
                            }
                        }
                    }
                    let sort_params = sort_params.as_deref().expect("read above");
                    let dict = dictionary_at_goal(
                        kb,
                        site,
                        callee,
                        crid,
                        carrier,
                        &instance,
                        &at,
                        sort_params,
                    );
                    match dict {
                        Ok(dict) => GuardRoute::Concrete(dict),
                        // A bracket's citation has refused the parameter it leaves unfixed
                        // (`CarriedMisfit::Unfixed`, above): one fault, one refusal.
                        Err(GoalDictMiss::Unfixed(_)) if bracketed => GuardRoute::NoGuard,
                        Err(GoalDictMiss::Unfixed(why) | GoalDictMiss::Fetch(why)) => {
                            GuardRoute::Unbuilt(spec, why)
                        }
                    }
                }
                // A requirement the clause's sort states at the goal's instance is read by the
                // clause and passed (`install_sort_requirement_reads`); one it states at another
                // is no more the clause's than one it does not state, and one it states under two
                // names is two the goal says neither of.
                // 077 S3b.6b++ — or at the clause's own sort's parameter, in its frame with no
                // column there: a citation of the clause fixes it by its bracket, as it fixes an
                // implicit `SortDomain` read's (`take_guard_parameter_into_frame`).
                Some(at)
                    if writer.clause().is_some_and(|rid| {
                        type_reaches_the_head(kb, rid, &at) || caller_slot_at(kb, rid, &at, &caller_sort_slots).is_some()
                    }) =>
                {
                    let rid = writer.clause().expect("the guard reaches the clause's head");
                    let at_goal = guard_instance_at_goal(
                        kb,
                        rid,
                        &caller_sort_slots,
                        site,
                        crid,
                        carrier,
                        instance.expect_term(),
                    );
                    let states = match &at_goal {
                        Some(at_goal) => sort_states_requirement(kb, rid, spec, &Value::term(at_goal.instance)),
                        None => SortStates::No,
                    };
                    match (states, at_goal) {
                        // The requirement the sort states there, which the clause reads for the goal.
                        (SortStates::Once(_), Some(at_goal)) => match sort_requirement_read(kb, fd, rid, spec, &at_goal) {
                            Some(out) => GuardRoute::Declared(out),
                            None => GuardRoute::Undeclared(spec, None),
                        },
                        (SortStates::Twice(first, second), _) => {
                            tie.get_or_insert((first, second));
                            GuardRoute::NoGuard
                        }
                        (SortStates::TwoInstances(first, second), _) => {
                            instances_tie.get_or_insert((first, second));
                            GuardRoute::NoGuard
                        }
                        (SortStates::No, _) if clause_sort_supplies(kb, rid, spec) => {
                            GuardRoute::Undeclared(spec, Some(kb.rule_domain(rid)))
                        }
                        _ => GuardRoute::Undeclared(spec, None),
                    }
                }
                at => GuardRoute::Open(OpenGuard {
                    spec,
                    clause: crid,
                    carrier,
                    instance,
                    at,
                }),
            }
        })
        .collect();
    if let Some(refusal) = unread {
        refused.push((refusal, Some(site.span.source)));
        return None;
    }
    // 060.1 §8.2 (the user, 2026-11-04; and 2026-11-19 for a goal with no bracket) — a read the
    // callee's clause takes off a NAMED requirement slot of a variable's type (`?p <=> box(a:
    // ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)` in `sort Box` with `requires O: WeakOrd[T]`) is
    // filled only by what the citation writes for the slot. A bracketed goal is read so above;
    // one with no bracket is read the same way for those reads, and is refused, naming the
    // slot, where its arguments' types leave it unwritten (`Box.order(Box.box(a: 1, b: 5),
    // ?c)`), as the bracket that leaves it out is. Nothing is read from the value.
    let carried: Vec<usize> = if bracketed {
        Vec::new()
    } else {
        positions
            .iter()
            .enumerate()
            .filter(|(j, _)| matches!(declared.get(*j), Some(GuardRoute::NoGuard)))
            .filter(|(_, &(crid, k))| {
                callee_reads
                    .get(&crid)
                    .and_then(|reads| reads.get(k))
                    .is_some_and(|read| read_off_a_named_slot(kb, crid, read))
            })
            .map(|(j, _)| j)
            .collect()
    };
    let mut carried_built: SmallVec<[Option<TermId>; 2]> = SmallVec::new();
    if !carried.is_empty() {
        let mut misfits = Vec::new();
        let routes = match bracketed_goal_routes(kb, site, callee, &mut misfits) {
            Ok((routes, _)) => routes,
            Err(refusal) => {
                refused.push((refusal, Some(site.span.source)));
                return None;
            }
        };
        let mut slot_refused = false;
        for misfit in misfits {
            if matches!(
                misfit,
                CarriedMisfit::SlotUnwritten { .. }
                    | CarriedMisfit::NotAnswered { .. }
                    | CarriedMisfit::TwoProviders { .. }
            ) {
                refused.push(citation_misfit_error(kb, callee, site.span, misfit));
                slot_refused = true;
            }
        }
        if slot_refused {
            return None;
        }
        carried_built = (0..total)
            .map(|j| if carried.contains(&j) { routes.get(j).copied().flatten() } else { None })
            .collect();
    }
    if let Some((first, second)) = tie {
        refused.push((
            TypeError::Other {
                site: TypeError::here(),
                span: Some(site.span.span),
                context: TypeErrorContext::rule(callee, RuleField::Whole),
                expected: format!(
                    "one requirement of the clause for the goal of `{}`",
                    kb.qualified_name_of(callee)
                ),
                actual: format!(
                    "the goal needs a requirement two of the clause's hold, `{}` and `{}` — one \
                     sort at one type under two names, two dictionaries — and nothing at the goal \
                     says which",
                    kb.local_name_of(first),
                    kb.local_name_of(second),
                ),
            },
            Some(site.span.source),
        ));
        return None;
    }
    if let Some((first, second)) = instances_tie {
        refused.push((
            TypeError::Other {
                site: TypeError::here(),
                span: Some(site.span.span),
                context: TypeErrorContext::rule(callee, RuleField::Whole),
                expected: format!(
                    "one requirement of the clause's sort for the goal of `{}`",
                    kb.qualified_name_of(callee)
                ),
                actual: format!(
                    "the sort states two the goal fits, `{first}` and `{second}` — two \
                     dictionaries — and nothing at the goal says which"
                ),
            },
            Some(site.span.source),
        ));
        return None;
    }
    // 060.1 §1 — at a concrete instance the requirement is built from the provisions at
    // load, and the goal is refused where none builds it, as an operation's call is.
    // A clause whose guard the loader refused is refused for it, and what it lacks follows.
    let refused_load = writer.clause().is_some_and(|rid| kb.has_a_refused_guard(rid));
    // The relation the refusals below are about: the clause's own, or the query's callee.
    let relation = match writer {
        GoalWriter::Clause { relation, .. } => relation,
        GoalWriter::Query => callee,
    };
    // 077 S3.5e — nor for a goal the clause's typing refused (`mark_refused_goals`): at a carrier
    // the goal fixes, the provision's elements are the goal's columns' types, and a column at
    // another type is refused there, "expected String, got Int64", where the guard at that type
    // has no provider. One fault, one refusal, as for the `SortDomain` read (`unheld_at_goal`).
    let typing_refused = site.column_types().is_some_and(|stamp| stamp.refused);
    if let Some((expected, why)) = declared.iter().find_map(|g| match g {
        GuardRoute::Unbuilt(spec, why) if !refused_load && !typing_refused => Some((
            format!(
                "a `{spec_name}` the provisions build at the types the goal of `{callee_name}` is at",
                spec_name = short_name_of(kb.qualified_name_of(*spec)),
                callee_name = kb.qualified_name_of(callee),
            ),
            why.clone(),
        )),
        GuardRoute::Unmet { expected, actual } if !refused_load && !typing_refused => {
            Some((expected.clone(), actual.clone()))
        }
        GuardRoute::UnfixedType(why) if !refused_load && !typing_refused => Some((
            format!("a `SortDomain` at a type the goal of `{}` fixes", kb.qualified_name_of(callee)),
            why.clone(),
        )),
        _ => None,
    }) {
        refused.push((
            TypeError::Other {
                site: TypeError::here(),
                span: Some(site.span.span),
                context: TypeErrorContext::rule(relation, RuleField::Body),
                expected,
                actual: why,
            },
            Some(site.span.source),
        ));
        return None;
    }
    // 060.1 §1 — a goal at an instance that names a type variable of the clause is supplied
    // by what the clause declares, and refused where it declares nothing there.
    if let Some((spec, sort_states)) = declared.iter().find_map(|g| match g {
        GuardRoute::Undeclared(spec, sort_states) if !refused_load => Some((*spec, *sort_states)),
        _ => None,
    }) {
        let spec_name = short_name_of(kb.qualified_name_of(spec)).to_owned();
        let sort_states = match sort_states {
            Some(sort) => format!(
                "the clause's sort `{}` states `{spec_name}` at another instance, ",
                short_name_of(kb.qualified_name_of(sort)),
            ),
            None => String::new(),
        };
        refused.push((
            TypeError::Other {
                site: TypeError::here(),
                span: Some(site.span.span),
                context: TypeErrorContext::rule(relation, RuleField::Body),
                expected: format!(
                    "a requirement of `{spec_name}` the clause declares, at the type the goal of \
                     `{callee_name}` is at",
                    callee_name = kb.qualified_name_of(callee),
                ),
                actual: format!(
                    "{sort_states}the clause declares none, and a rule takes no dictionary it \
                     does not declare: {}",
                    crate::parse::desugar_target::DECLARE_A_REQUIREMENT,
                ),
            },
            Some(site.span.source),
        ));
        return None;
    }
    // 073 §6.2 — a requirement at a type nothing at the goal fixes is refused: a variable the
    // clause's body binds, which no head column reaches and so no caller can type, or a query's
    // variable, a query having no caller. Nothing is read from the value when the goal runs.
    if let Some(open) = declared.iter().enumerate().find_map(|(j, g)| match g {
        GuardRoute::Open(open) if !refused_load && !matches!(built.get(j), Some(Some(_))) => {
            Some(open.clone())
        }
        _ => None,
    }) {
        let refusal = open_requirement_refusal(kb, writer, relation, callee, site, &open);
        refused.push((refusal, Some(site.span.source)));
        return None;
    }
    // 077 S3.5d — a typed column's parameter read at a type the clause holds no `SortDomain` at,
    // which neither the goal's bracket nor the clause's own recursion passes it.
    let own_passes = |j: usize| {
        own.as_ref()
            .and_then(|(offset, vars)| vars.get(j.checked_sub(*offset)?))
            .is_some()
    };
    if let (Some(rid), Some((unheld, want))) = (
        writer.clause(),
        declared.iter().enumerate().find_map(|(j, g)| match g {
            GuardRoute::Unheld(unheld, want)
                if !refused_load
                    && !matches!(built.get(j), Some(Some(_)))
                    && !matches!(carried_built.get(j), Some(Some(_)))
                    && !own_passes(j) =>
            {
                Some((unheld.clone(), *want))
            }
            _ => None,
        }),
    ) {
        // A citation of the clause does not refuse the goal again ([`goals_passing_nothing`]).
        if let Some(stamp) = site.column_types() {
            site.set_column_types(Some(crate::kb::node_occurrence::GoalColumnStamp { unheld: true, ..stamp }));
        }
        if routing.unheld_refused.insert((rid, unheld.clone())) {
            let refusal = unheld_goal_refusal(kb, rid, relation, callee, site, &unheld, want);
            refused.push((refusal, Some(site.span.source)));
        }
        return None;
    }
    // WI-20261216-N0XG2 — a `SortDomain` read at a type the argument is at every instance of,
    // where nothing above refused the goal, and neither the goal's bracket nor the clause's own
    // recursion passes it, as for an unheld read.
    if let Some(why) = declared.iter().enumerate().find_map(|(j, g)| match g {
        GuardRoute::EveryInstance(why)
            if !refused_load
                && !typing_refused
                && !matches!(built.get(j), Some(Some(_)))
                && !matches!(carried_built.get(j), Some(Some(_)))
                && !own_passes(j) =>
        {
            Some(why.clone())
        }
        _ => None,
    }) {
        refused.push((
            TypeError::Other {
                site: TypeError::here(),
                span: Some(site.span.span),
                context: TypeErrorContext::rule(relation, RuleField::Body),
                expected: format!("a `SortDomain` at a type the goal of `{}` fixes", kb.qualified_name_of(callee)),
                actual: why,
            },
            Some(site.span.source),
        ));
        return None;
    }
    let slots: Vec<GoalSlot> = (0..total)
        .map(|j| {
            if let Some(Some(t)) = built.get(j).or(carried_built.get(j)) {
                GoalSlot::Built(Value::term(*t))
            } else if let Some(GuardRoute::Declared(var)) = declared.get(j) {
                GoalSlot::Own(Rc::clone(var))
            } else if let Some(GuardRoute::Concrete(dict)) = declared.get(j) {
                GoalSlot::Built(dict.clone())
            } else if let Some(var) = own
                .as_ref()
                .and_then(|(offset, vars)| vars.get(j.checked_sub(*offset)?))
            {
                GoalSlot::Own(Rc::clone(var))
            } else {
                GoalSlot::Unrouted
            }
        })
        .collect();
    // The goal's own bracket (060.1 §2) rides on the marker, not on the goal it wraps: a
    // goal is matched as the term it writes, and the bracket is no argument of it. The goal
    // gets it back where the marker is read as the goal written ([`body_without_goal_markers`]).
    let bracket: Vec<(Option<Symbol>, Value)> = match site.as_expr() {
        Some(Expr::Apply { type_args, .. }) => type_args.clone(),
        _ => Vec::new(),
    };
    if bracket.is_empty() && packed.is_none() && slots.iter().all(|s| matches!(s, GoalSlot::Unrouted)) {
        return None;
    }
    // The type the goal's bracket fixes a guard's parameter at (060.1 §8.10), which the clause
    // is read at: `keep[A = Int64](?x, ?t)` checks `?x` at `Int64`. A type the goal's arguments
    // give needs none — each column then holds its own argument — and binding one column's
    // there would narrow another column typed at their join.
    let carriers: Vec<(usize, Value)> = positions
        .iter()
        .enumerate()
        .filter(|(j, _)| matches!(built.get(*j), Some(Some(_))))
        .filter_map(|(j, &(crid, k))| {
            let read = callee_reads.get(&crid)?.get(k)?;
            let (_, carrier, _) = guard_read_parts(kb, read)?;
            let param = kb.rule_type_params(crid).iter().position(|(_, d)| *d == carrier)?;
            let name = kb.rule_type_params(crid)[param].0;
            bracket_binding(kb, &bracket, name, param).map(|ty| (j, ty))
        })
        .collect();
    let (span, owner) = (site.span, site.owner);
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let mut pos_args: Vec<Rc<NodeOccurrence>> = Vec::with_capacity(total + 2);
    pos_args.push(with_type_args(packed.as_ref().unwrap_or(site), Vec::new()));
    pos_args.push(node(Expr::Ref(callee)));
    for slot in slots {
        pos_args.push(match slot {
            GoalSlot::Own(var) => node(var.as_expr().expect("a parameter's variable, or a part of it").clone()),
            GoalSlot::Built(dict) => node(Expr::Spliced(dict)),
            GoalSlot::Unrouted => node(Expr::Ref(routing.syms.unrouted)),
        });
    }
    let named_args: Vec<(Symbol, Rc<NodeOccurrence>)> = carriers
        .into_iter()
        .map(|(j, ty)| {
            let key = kb.intern(&format!("{}{j}", crate::kb::resolve::WITHIN_CARRIER_PREFIX));
            (key, node(Expr::Spliced(ty)))
        })
        .collect();
    Some(NodeOccurrence::synthesized_expr(
        Expr::Apply {
            recv_type: None,
            functor: routing.syms.within,
            pos_args,
            named_args,
            type_args: bracket,
        },
        Rc::clone(site),
        routing.syms.marker_pass,
        owner,
    ))
}

/// A guard the goal puts at a type nothing fixes ([`GuardRoute::Open`]): its spec, the callee's
/// clause and the frame slot of its carrier, its instance, and the type the goal puts there,
/// where it says one.
#[derive(Clone)]
struct OpenGuard {
    spec: Symbol,
    clause: RuleId,
    carrier: u32,
    instance: Value,
    at: Option<Value>,
}

/// The refusal of a goal of `callee` whose guard `open` it puts at a type nothing fixes: a
/// requirement no caller passes (proposal 073 §6.2), named with the type it is open at and, at a
/// type with a head, what the provisions say there (`ListShow`'s `E` at `List[T = ?]`).
fn open_requirement_refusal(
    kb: &mut KnowledgeBase,
    writer: GoalWriter,
    relation: Symbol,
    callee: Symbol,
    site: &Rc<NodeOccurrence>,
    open: &OpenGuard,
) -> TypeError {
    let OpenGuard { spec, clause, carrier, instance, at } = open;
    let (spec, at) = (*spec, at.clone());
    let param = kb
        .rule_type_params(*clause)
        .iter()
        .find(|(_, d)| d == carrier)
        .map(|(name, _)| *name);
    let why = at
        .clone()
        .filter(|t| !matches!(t.head(kb), ViewHead::Var(_)))
        .and_then(|t| dictionary_at_goal(kb, site, callee, *clause, *carrier, instance, &t, &[]).err())
        .map(|miss| match miss {
            GoalDictMiss::Unfixed(why) | GoalDictMiss::Fetch(why) => why,
        });
    let spec_name = short_name_of(kb.qualified_name_of(spec)).to_string();
    let callee_name = kb.local_name_of(callee).to_string();
    let param_name = param.map(|p| kb.local_name_of(p).to_string());
    let requirement = match &param_name {
        Some(p) => format!("`{spec_name}` at `{callee_name}`'s `{p}`"),
        None => format!("`{spec_name}`"),
    };
    let open_at = match at.as_ref().filter(|t| !matches!(t.head(kb), ViewHead::Var(_))) {
        Some(t) => match &why {
            Some(why) => format!(
                "at `{}`, which leaves a type open ({why})",
                type_display_name_value(kb, t)
            ),
            None => format!("at `{}`, which leaves a type open", type_display_name_value(kb, t)),
        },
        None => "at a type nothing fixes".to_string(),
    };
    let bracket = match &param_name {
        Some(p) => format!(", or write the goal's bracket, `{callee_name}[{p} = …](…)`"),
        None => String::new(),
    };
    let actual = match writer {
        GoalWriter::Clause { .. } => format!(
            "the goal puts it {open_at}: a variable the clause's body binds, which no head column \
             reaches, so no caller can pass the dictionary, and none is read from the value when \
             the goal runs — give the argument a type{bracket}"
        ),
        GoalWriter::Query => format!(
            "the query puts it {open_at}, and a query has no caller to pass the dictionary: give \
             the argument a known type{bracket}"
        ),
    };
    TypeError::Other {
        site: TypeError::here(),
        span: Some(site.span.span),
        context: TypeErrorContext::rule(relation, RuleField::Body),
        expected: format!("a requirement, {requirement}, fixed where the goal is written"),
        actual,
    }
}

/// The type a goal's bracket binds a rule's declared type parameter `name` to — by its name,
/// or positionally at `index` of the declared list (positional = named) — or `None` where it
/// binds none.
fn bracket_binding(
    kb: &KnowledgeBase,
    bracket: &[(Option<Symbol>, Value)],
    name: Symbol,
    index: usize,
) -> Option<Value> {
    if let Some((_, ty)) = bracket
        .iter()
        .find(|(k, _)| k.is_some_and(|k| kb.local_name_of(k) == kb.local_name_of(name)))
    {
        return Some(ty.clone());
    }
    bracket.iter().filter(|(k, _)| k.is_none()).nth(index).map(|(_, ty)| ty.clone())
}

/// What one position of a callee's layout is given by the goal ([`route_goal`]), where it is
/// a guard the callee's clause declares.
enum GuardRoute {
    /// The caller's own guard of the requirement at the goal's instance ([`declared_route`]), or
    /// the part of one that holds it ([`taken_from_guards`]).
    Declared(Rc<NodeOccurrence>),
    /// A concrete instance: the dictionary built there at load.
    Concrete(Value),
    /// An instance that names a type variable of the caller, which declares nothing there, and
    /// the caller's sort where it states the spec at another instance.
    Undeclared(Symbol, Option<Symbol>),
    /// An instance at a type nothing at the goal fixes — a type no head column of the caller
    /// reaches, or a query's variable — which no caller can pass.
    Open(OpenGuard),
    /// A concrete instance nothing provides, or two providers answer: why, as the fetch says.
    Unbuilt(Symbol, String),
    /// Proposal 077.1 §6 — a typed column's read at a type whose sort requires what nothing
    /// provides ([`unmet_at_goal`]): what was expected, and why it is not there.
    Unmet { expected: String, actual: String },
    /// 077 S3b.6b+ — the callee's implicit `SortDomain` read at a type that names a parameter of
    /// its sort, which nothing at the goal fixes ([`domain_type_at_goal`]): why.
    UnfixedType(String),
    /// 077 S3.5d — a typed column's parameter read at a type of the caller's it holds no
    /// `SortDomain` at, or no `SortDomainFill` where that is what the column reads
    /// ([`unheld_at_goal`]): refused where nothing else at the goal routes it.
    Unheld(UnheldGoal, crate::kb::fill_derive::DomainMember),
    /// WI-20261216-N0XG2 — a `SortDomain` read at a type the goal's argument is at every instance
    /// of ([`every_instance_refusal_text`]): why. Refused where nothing else refuses the goal: a
    /// guard the same type leaves open is refused for that, once.
    EveryInstance(String),
    /// No guard: the route is what it was.
    NoGuard,
}

/// 077 S3.5d (060.1 §9 item 5) — what the type a goal puts a typed column's variable at is to the
/// clause that holds no `SortDomain` there ([`GuardRoute::Unheld`]).
#[derive(Clone, PartialEq, Eq, Hash)]
enum UnheldGoal {
    /// The type of a head column the clause leaves open: an untyped column whose type is a
    /// variable, or one of some type (`?x: ?t`).
    OpenColumn(Symbol),
    /// A parameter of the sort the clause is written in, which no column of it carries.
    SortParam(Symbol),
    /// 077 S3b (`d29`) — a type parameter the clause's head introduces, which a goal's bracket
    /// names and no column of it carries: a citation fixes it by its bracket and passes no
    /// `SortDomain` there.
    OwnParam(Symbol),
    /// A type nothing in the clause fixes: one a variable of its body is of some type at, or one
    /// only a scope gives. The type variable it holds.
    Unfixed(Var),
    /// 077 S3b.6b+ — a type deeper than any a rule takes implicitly
    /// ([`MAX_IMPLICIT_DOMAIN_DEPTH`]): one that grows with each citation of a recursion at a
    /// larger instance. The goal's bracket, shown, where it writes one.
    Grows(Option<String>),
    /// 077 S3b.6b+ — a type (shown) whose `SortDomain` the clause holds no read of, though a
    /// citation fixes each of its variables: a clause that takes no implicit read — an equation,
    /// or a clause an earlier load routed.
    Whole(String),
}

/// Why [`dictionary_at_goal`] builds no dictionary, said as the goal's refusal.
enum GoalDictMiss {
    /// The guard names a parameter of the callee's sort and the goal fixes nothing for it.
    Unfixed(String),
    /// The fetch's account: no provision there, or two that answer.
    Fetch(String),
}

/// The dictionary of the callee's guard `instance` (closed over `callee_clause`'s frame) at
/// the types goal `site` gives its carrier — `at` — and its elements, built from the
/// provisions as a read at those types would fetch it. An element at a parameter of the sort
/// `callee` is written in stands where the goal fixes it (`sort_params`, [`cited_param_values`]):
/// `Box[P = Bool].g(…)` builds `g`'s `Sp[C = A, P = P]` at `P = Bool`. `Err` with what the fetch
/// says where it fetches none — no provision there, or two that answer — and where the goal
/// fixes nothing for such a parameter.
#[allow(clippy::too_many_arguments)]
fn dictionary_at_goal(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
    callee: Symbol,
    callee_clause: RuleId,
    carrier: u32,
    instance: &Value,
    at: &Value,
    sort_params: &[CitedParam],
) -> Result<Value, GoalDictMiss> {
    let name = kb.intern("goal_instance");
    let fresh = kb.fresh_rule_frame(callee_clause, name);
    let mut pins = Substitution::new();
    pins.bind_value(kb, fresh[carrier as usize], at.clone());
    let instance_term = instance.expect_term();
    for element in guard_element_vars(kb, callee_clause, instance_term, carrier) {
        match guard_carrier_at_goal(kb, site, callee_clause, element) {
            Some(ty) if instance_is_concrete(kb, &ty) => {
                pins.bind_value(kb, fresh[element as usize], ty);
            }
            _ => {
                return Err(GoalDictMiss::Fetch(
                    "the goal's arguments fix no type at the guard's elements".to_string(),
                ))
            }
        }
    }
    let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, instance, &fresh);
    let ground = walk_type_deep_value(kb, &pins, &opened);
    let (ground, unfixed) =
        cited_sort_params(kb, sort_params, callee_clause, &fresh, &pins, &ground);
    if let Some(param) = unfixed {
        let sort = kb.local_name_of(kb.rule_domain(callee_clause)).to_owned();
        let param = kb.local_name_of(param).to_owned();
        return Err(GoalDictMiss::Unfixed(format!(
            "the guard names `{sort}`'s `{param}`, and nothing at the goal fixes it: write it in \
             the goal's bracket, `{sort}[{param} = …].{}(…)`, or pass an argument at a column \
             typed `{param}`",
            kb.local_name_of(callee),
        )));
    }
    fetch_at_goal(kb, &ground, at).map_err(GoalDictMiss::Fetch)
}

/// The dictionary of the ground `spec` at its carrier's type `at`, built from the provisions as
/// a read at those types fetches it; `Err` with what the fetch says where it fetches none — no
/// provision there, or two that answer — said of the goal at load.
///
/// AND WHERE A PROVIDER IN IT SUPPLIES AN OPERATION TWICE ([`instance_supplier_tie`]), as an
/// operation's call building a dictionary is refused for it (WI-20261025-7K84M): the provider is
/// chosen here, and no default chooses between two texts of one. Through a clause, the dispatch
/// of the tied operation was left unreduced when the clause ran, and the goal answered nothing
/// definite (WI-20261025-MS797).
pub(super) fn fetch_at_goal(kb: &mut KnowledgeBase, spec: &Value, at: &Value) -> Result<Value, String> {
    let none = Substitution::new();
    let fetched = match fetch_tree_from_type(kb, &none, spec, at, DefaultRung::Consult, None) {
        Ok(tree) => {
            if let Some((op, tie)) = instance_supplier_tie(kb, &tree) {
                let dep = type_display_name_value(kb, spec);
                return Err(tie.type_error(op, None, Some(dep)).format(kb));
            }
            fetched_dictionary_of_tree(kb, &tree)
        }
        Err(miss) => miss,
    };
    match fetched {
        FindDictFetch::Fetched(dict) => Ok(dict.into_stored(kb)),
        FindDictFetch::Guard(FindDictOutcome::DontFire) => {
            Err(format!("nothing provides `{}` there", type_display_name_value(kb, spec)))
        }
        // The fetch's account, said of a read at run time; here it is the goal's, at load.
        FindDictFetch::Undecided { detail } | FindDictFetch::Defect { detail } => {
            Err(detail.replace(" at run time:", ":"))
        }
        FindDictFetch::Guard(_) => {
            Err(format!("`{}` is not decided by the goal's types", type_display_name_value(kb, spec)))
        }
    }
}

/// A slot read `callee_clause` takes for a call it wove — `find_dictionary(Desc, pick, ?#0, slot:
/// 0, out: ?#2)` for `pick(?b, ?r)` over `pick(x: Box) requires Desc[T = x.E]` — at goal `site`,
/// written by clause `caller` where it is one: the slot's requirement at the types the goal gives
/// the call's arguments. Where those types fix it, its dictionary built from the provisions as the
/// call's own would be (`r(box(v: red()), ?r)` builds `Desc[T = Red]`), or what the fetch says
/// where nothing provides it there; where its carrier, its only element, is a parameter of the
/// caller, the caller's own guard of the spec there (`r(?b, ?r)` in `g[A](?b: Box[E = A], ?r) :-
/// Desc[T = A], …`), as [`declared_route`] hands a guard read. `None` for any other read, a read
/// under a form (which derives its own), an argument that is no head column of the callee or that
/// the goal gives no type, and a requirement left open otherwise: the bridge derives that one when
/// the call runs.
fn slot_read_at_goal(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    caller: Option<RuleId>,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    read: &Rc<NodeOccurrence>,
    tie: &mut Option<(Symbol, Symbol)>,
) -> Option<GuardRoute> {
    let Some(Expr::Apply {
        pos_args, named_args, ..
    }) = read.as_expr()
    else {
        return None;
    };
    if named_args.iter().any(|(k, _)| kb.local_name_of(*k) == REQUIREMENT_IN_FORM_LABEL) {
        return None;
    }
    let slot = named_args
        .iter()
        .find(|(k, _)| kb.local_name_of(*k) == REQUIREMENT_SLOT_LABEL)
        .and_then(|(_, v)| match v.as_expr() {
            Some(Expr::Const(crate::kb::term::Literal::Int(n))) => usize::try_from(*n).ok(),
            _ => None,
        })?;
    let Some(Expr::Ref(op)) = pos_args.get(1).and_then(|o| o.as_expr()) else {
        return None;
    };
    let op = *op;
    let entry = op_dict_entries(kb, op).entries().get(slot)?.clone();
    let rec = crate::kb::op_info::lookup_operation_info(kb, op)?;
    let args = pos_args.get(2..)?;
    if args.len() != rec.params.len() {
        return None;
    }
    let Some(Expr::Apply {
        pos_args: goal_pos,
        named_args: goal_named,
        ..
    }) = site.as_expr()
    else {
        return None;
    };
    // Each argument of the call, a head column of the callee, at the type the goal gives it.
    let columns = rule_head_var_slots(kb, callee_clause);
    let mut types: Vec<Value> = Vec::with_capacity(args.len());
    for arg in args {
        let Some(Expr::Var(Var::DeBruijn(d))) = arg.as_expr() else {
            return None;
        };
        let column = columns.iter().find(|(_, _, v)| v == d).map(|(key, _, _)| *key)?;
        let at = match column {
            SlotKey::Pos(i) => goal_pos.get(i),
            SlotKey::Named(k) => goal_named.iter().find(|(n, _)| same_label(kb, *n, k)).map(|(_, a)| a),
        }
        .cloned()?;
        types.push(goal_arg_type(kb, &at)?);
    }
    let (subst, param_arg_types) = pin_params_from_args(kb, op, &rec.params, &[], Some(&types), true);
    let spec = ground_entry_spec(kb, op, &entry, &param_arg_types, &subst).ok()?;
    let carrier = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(entry.required_sort))?;
    // The grounding answers the spec on the carrier its entry is written on (a sort view); the
    // fetch reads the application, which the entry's goal spells.
    let concrete = instance_is_concrete(kb, &spec);
    let goal = goal_from_requires_entry(
        kb,
        &RequiresEntry {
            spec,
            ..entry.clone()
        },
    )?;
    let at = goal.bindings.iter().find(|(k, _)| same_label(kb, *k, carrier)).map(|(_, v)| v.clone())?;
    if !concrete {
        // At a parameter of the caller, its only element: the caller's own guard of the spec there.
        if goal.bindings.len() != 1 {
            return None;
        }
        return callers_own_guard(kb, fd, caller?, entry.required_sort, &at, tie).map(GuardRoute::Declared);
    }
    let base = kb.make_sort_ref(goal.spec_sort);
    let spec = parameterized_value(kb, base, &goal.bindings, crate::kb::node_occurrence::empty_span(), None);
    Some(match fetch_at_goal(kb, &spec, &at) {
        Ok(dict) => GuardRoute::Concrete(dict),
        Err(why) => GuardRoute::Unbuilt(entry.required_sort, why),
    })
}

/// The dictionary of `spec` that clause `caller` holds at its type parameter `at`, a type its
/// typing stamped: what a goal of `caller` passes for a requirement of `spec` its callee reads
/// there. The variable of its own guard of `spec`, or, with none, the part of a guard that holds
/// it (kernel-language §5.3, [`taken_from_guards`]). `None` where `at` is no parameter of `caller`
/// or nothing holds it; and where two do that their names alone tell apart, `tie` then holding the
/// names, for the goal says neither ([`declared_route`]).
fn callers_own_guard(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    caller: RuleId,
    spec: Symbol,
    at: &Value,
    tie: &mut Option<(Symbol, Symbol)>,
) -> Option<Rc<NodeOccurrence>> {
    let caller_carrier = caller_param_at(kb, caller, at)?;
    let guards = clause_guards(kb, fd, caller);
    let own: Vec<&HeldGuard> = guards
        .iter()
        .filter(|g| {
            g.carrier == caller_carrier && same_sort_canonical(kb, g.spec, spec)
        })
        .collect();
    if let Some(first) = own.first() {
        // Two at two instances, another parameter of the spec telling them apart: the callee's
        // read is of the carrier alone, and says neither.
        if own.iter().any(|g| g.instance.expect_term() != first.instance.expect_term()) {
            return None;
        }
        if let [Some(one), Some(two), ..] = own.iter().map(|g| g.name).collect::<Vec<_>>()[..] {
            *tie = Some((one, two));
            return None;
        }
        return Some(Rc::clone(&first.out));
    }
    let carrier = Value::term(kb.alloc(Term::Var(Var::DeBruijn(caller_carrier))));
    let instance = spec_at_its_carrier(kb, spec, &carrier)?;
    let site = Rc::clone(kb.rule_body_nodes(caller).first()?);
    match taken_from_guards(kb, &guards, spec, &instance, &site) {
        TakenRequirement::Part(part) => Some(part),
        TakenRequirement::Two(first, second) => {
            *tie = Some((first, second));
            None
        }
        TakenRequirement::None => None,
    }
}

/// A guard that a clause reads, as [`taken_from_guards`] asks it: its spec, its instance in the
/// clause's frame, the variable its dictionary is read into and the name it is written under.
pub(super) struct HeldGuard {
    pub(super) spec: Symbol,
    /// The slot of the type parameter it is at.
    pub(super) carrier: u32,
    pub(super) instance: Value,
    pub(super) out: Rc<NodeOccurrence>,
    pub(super) name: Option<Symbol>,
}

/// The guards clause `rid` reads, in body order.
fn clause_guards(kb: &KnowledgeBase, fd: Symbol, rid: RuleId) -> Vec<HeldGuard> {
    clause_requirement_reads(kb, fd, kb.rule_body_nodes(rid))
        .into_iter()
        .filter_map(|own| {
            let (spec, carrier, instance) = guard_read_parts(kb, &own)?;
            let out = Rc::clone(requirement_read_out(kb, fd, &own)?);
            let name = match out.as_expr() {
                Some(Expr::Var(Var::DeBruijn(d))) => {
                    kb.rule_provider_requirements(rid).iter().find(|r| r.dictionary == *d).and_then(|r| r.name)
                }
                _ => None,
            };
            Some(HeldGuard { spec, carrier, instance, out, name })
        })
        .collect()
}

/// `spec` applied at `at`, the type of its carrier parameter, every other parameter unwritten.
/// `None` for a spec with no such parameter.
pub(super) fn spec_at_its_carrier(kb: &mut KnowledgeBase, spec: Symbol, at: &Value) -> Option<Value> {
    let spec = kb.canonical_sort_sym(spec);
    let param = spec_carrier_param_or_sole(kb, spec)?;
    let short = kb.local_name_of(param).to_owned();
    let key = kb.intern(&short);
    let base = kb.make_sort_ref(spec);
    let at = crate::kb::node_occurrence::value_to_term(kb, at).ok()?;
    Some(Value::term(kb.make_parameterized_type(base, &[(key, at)])))
}

/// What [`taken_from_guards`] finds.
pub(super) enum TakenRequirement {
    None,
    /// The part of a guard's dictionary that the requirement is, as the operand that names it.
    Part(Rc<NodeOccurrence>),
    /// Two guards told apart by their names alone each hold one: their names.
    Two(Symbol, Symbol),
}

/// Kernel-language §5.3 — A REQUIREMENT THE CLAUSE DECLARES HOLDS ITS SPEC'S `requires` CHAIN, as
/// an operation's does (§8.7): under `Eq[B]` the clause holds `PartialEq[B]`, and passes it to a
/// rule that needs it, or reads a rule that `PartialEq` declares through it. The requirement of
/// `spec` at `instance`, a type over the clause's frame, taken out of one of `guards`: to any
/// depth, the shallowest first, then in the order written, each step composed through the
/// bindings of the `requires` line it takes — the search an operation's call makes
/// ([`scope_chain_cover`]), refused at two names as it is ([`scope_requirement_tie`]). A
/// parameter of `spec` that `instance` leaves unwritten is the guard's to say.
///
/// Every variable of the frame is rigid: a guard at `B` holds nothing at `C`.
pub(super) fn taken_from_guards(
    kb: &mut KnowledgeBase,
    guards: &[HeldGuard],
    spec: Symbol,
    instance: &Value,
    site: &Rc<NodeOccurrence>,
) -> TakenRequirement {
    let spec = kb.canonical_sort_sym(spec);
    let holds: Vec<&HeldGuard> = guards
        .iter()
        .filter(|g| transitive_required_sorts(kb, g.spec).iter().any(|s| same_sort_canonical(kb, *s, spec)))
        .collect();
    if holds.is_empty() {
        return TakenRequirement::None;
    }
    // One fresh variable per slot that the guards or the instance name.
    let mut slots: Vec<u32> = debruijn_vars(kb, instance.expect_term());
    for g in &holds {
        slots.extend(debruijn_vars(kb, g.instance.expect_term()));
    }
    let name = kb.intern("held_requirement");
    let frame: Vec<VarId> = (0..slots.iter().max().map_or(0, |m| m + 1)).map(|_| kb.fresh_var(name)).collect();
    let rigids: Vec<(VarId, TermId)> =
        frame.iter().map(|&v| (v, kb.alloc(Term::Var(Var::Rigid(v))))).collect();
    let mut entries: Vec<RequiresEntry> = Vec::with_capacity(holds.len());
    for g in &holds {
        let opened = crate::kb::node_occurrence::open_value_type(kb, &g.instance, &frame).0;
        let Some(view) = requirement_spec_view(kb, g.spec, &opened) else {
            return TakenRequirement::None;
        };
        entries.push(RequiresEntry {
            required_sort: kb.canonical_sort_sym(g.spec),
            spec: view,
            supply: SupplySource::Required,
            binder: g.name,
        });
    }
    let placed: Vec<(u32, TermId)> = rigids.iter().enumerate().map(|(i, &(_, r))| (i as u32, r)).collect();
    let at = Value::term(place_debruijn(kb, instance.expect_term(), &placed));
    let spec_qn = kb.qualified_name_of(spec).to_string();
    let written = parametric_view_parts(kb, &at).map(|(_, args)| args).unwrap_or_default();
    let mut bindings: SmallVec<[(Symbol, Value); 2]> = SmallVec::new();
    for (key, value) in written {
        let short = kb.local_name_of(key).to_owned();
        bindings.push((spec_param_key(kb, &spec_qn, &short, key), value));
    }
    let left_open = sort_type_params_as_pairs(kb, spec)
        .iter()
        .map(|(p, _)| *p)
        .filter(|p| !bindings.iter().any(|(k, _)| same_label(kb, *k, *p)))
        .collect();
    let goal = SortGoal { spec_sort: spec, bindings, carrier: None, left_open };
    let empty = Substitution::new();
    let sigma = SigmaCtx { subst: &empty, param_rigids: &rigids };
    let scope = ResolutionScope {
        available_requires: &entries,
        sigma: Some(&sigma),
        pin: None,
        sub_goal_requires: &[],
    };
    if let Some((first, second)) = scope_requirement_tie(kb, &scope, &goal, false) {
        return TakenRequirement::Two(first, second);
    }
    match scope_chain_cover(kb, &scope, &goal) {
        Some((i, path)) => TakenRequirement::Part(held_part_operand(kb, holds[i], &path, site)),
        None => TakenRequirement::None,
    }
}

/// The part of `guard`'s dictionary at `path`, as an operand the resolver reads where the goal
/// runs (`resolve::taken_requirement`): each step `__domain_sub(D, k)`, the `k`-th part of `D`,
/// which is the `k`-th entry of its spec's chain; and out of a `SortDomain` dictionary its
/// `SortDomainFill` one, `__domain_fill(D)`, which reads a type standing for the dictionary too
/// ([`domain_evidence_as`]).
fn held_part_operand(
    kb: &mut KnowledgeBase,
    guard: &HeldGuard,
    path: &[usize],
    site: &Rc<NodeOccurrence>,
) -> Rc<NodeOccurrence> {
    use crate::kb::fill_derive::DomainMember;
    let node = |e: Expr| NodeOccurrence::new_expr(e, site.span, site.owner);
    let mut part = node(guard.out.as_expr().expect("a guard's dictionary is a variable").clone());
    let mut of = kb.canonical_sort_sym(guard.spec);
    for &k in path {
        let held = direct_requires_chain_rc(kb, of)[k].required_sort;
        let held = kb.canonical_sort_sym(held);
        let of_domain = DomainMember::of_spec(kb, of) == Some(DomainMember::Check)
            && DomainMember::of_spec(kb, held) == Some(DomainMember::Fill);
        let (functor, pos_args) = match of_domain {
            true => (crate::kb::fill_derive::DOMAIN_FILL_OF, vec![part]),
            false => {
                let index = node(Expr::Const(Literal::Int(k as i64)));
                (crate::kb::fill_derive::DOMAIN_SUB, vec![part, index])
            }
        };
        part = node(Expr::Apply {
            recv_type: None,
            functor: kb.try_resolve_symbol(functor).unwrap_or_else(|| panic!("`{functor}` is a bootstrap builtin")),
            pos_args,
            named_args: Vec::new(),
            type_args: Vec::new(),
        });
        of = held;
    }
    part
}

/// Proposal 077 S3.3 (060.1 §9 items 4 and 6) — what goal `site` passes the parameter read of
/// `callee_clause` at its type variable `p` ([`domain_param_read_slot`]): the variable's
/// `SortDomain` at the type the goal puts it at.
///
/// 077 S3.5b — that type is the one the goal's clause's typing gave it, where the typing wrote the
/// goal's column types on it ([`stamped_param_at`], [`stamped_type_route`]); since S3.5c a goal
/// under a negation, in a branch of `|` or in a quantifier's body too, read in its scope. A goal no
/// typing wrote them on — a drained query's, a guard's (077 S3.5c, step 4), one of a clause the
/// load refuses — is read by the types of its arguments, as S3.3 read every goal:
///  * At a CONCRETE type, the dictionary built at load ([`concrete_domain_or_type`]).
///  * At a type variable of the CALLER, the caller's own `SortDomain` there: its parameter read,
///    or its written `SortDomain` guard ([`callers_own_domain`]).
///  * Where, at each column the variable is in, the goal's argument is a construction holding no
///    variable whose type leaves the variable open (`[]` at every element; 060.1 §8.20)
///    ([`fixed_at_every_instance`]): REFUSED at load, the value holding nothing of the type
///    ([`every_instance_refusal_text`], WI-20261216-N0XG2).
///  * Else nothing: unrouted, the column's fill reads the type off the value, as before S3.3.
///
/// 077 S3.5d — a stamped goal at a type that holds a variable of the caller's typing the caller
/// holds no `SortDomain` read at is [`GuardRoute::Unheld`] ([`unheld_at_goal`]), and refused where
/// nothing else at the goal routes the read. A query's goal is not: a query has no caller, and a
/// type it leaves open is refused where it is typed (S3.5c).
///
/// Proposal 077.1 — `want` is the spec the callee reads there ([`domain_param_read_member`]):
/// `SortDomainFill` alone, where no column of the callee tests a value at the variable.
#[allow(clippy::too_many_arguments)]
fn domain_param_route(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    caller: Option<RuleId>,
    site: &Rc<NodeOccurrence>,
    callee: Symbol,
    callee_clause: RuleId,
    p: u32,
    want: crate::kb::fill_derive::DomainMember,
) -> GuardRoute {
    // WI-20261216-N0XG2 — refused at load where the argument is at every instance of the type.
    let every_instance = |kb: &mut KnowledgeBase, part: Option<String>| {
        let open = match part {
            Some(shown) => EveryInstanceOf::Type(shown),
            None => every_instance_slot(kb, callee_clause, p),
        };
        every_instance_refusal_text(kb, callee, &open, false)
    };
    // The route at the type `at` the goal puts the variable at.
    let at_type = |kb: &mut KnowledgeBase, at: Value| -> GuardRoute {
        let route = stamped_type_route(kb, fd, caller, &at, want, &every_instance);
        if let (GuardRoute::NoGuard, Some(rid)) = (&route, caller) {
            // 077 S3b.6b+ — the `SortDomain` of the type the caller took implicitly.
            if let Some(out) = callers_domain_type_read(kb, fd, rid, &at, want) {
                return GuardRoute::Declared(out);
            }
            // 077 S3.5d — a variable of the caller's it holds no `SortDomain` at.
            if let Some(unheld) = unheld_at_goal(kb, fd, rid, site, callee_clause, Some(p), &at, want) {
                return GuardRoute::Unheld(unheld, want);
            }
        }
        route
    };
    match param_at_goal(kb, caller, site, callee_clause, p) {
        StampedAt::At(at) => return at_type(kb, at),
        // 077 S3b — a parameter of the callee's sort that no written bound names, which a written
        // `SortDomain[T = A].check(?x, [], ?)` took into its frame (`block_members::
        // lower_parameter_domain_goal`). Where the head of another clause of the relation writes a
        // type that names it at a column, `rule r(?x: T) :- true` beside `rule r(?x) :-
        // SortDomain[T].check(?x, [], ?)`, the goal puts it where its column types put that column
        // ([`column_param_at`]), or is refused where they leave it open ([`unheld_at_goal`]).
        // Where none does, a goal with no bracket fixes nothing for it,
        // and is refused, as for the implicit read ([`domain_type_at_goal`]). A bracket's
        // citation refuses it there (`relation::domain_param_citation_route`): one fault, one
        // refusal. MEASURED before (2026-12-19, and on e262e1a28): over `rule go(?t) :- vals(?t,
        // ?x), SortDomain[T = A].check(?x, [], ?), Wrap[T = A].el(?x)` in `sort Fwd[A]`, `rule bare(?t)
        // :- Fwd.go(?t)` loaded, and answered each value of `vals` conditionally, "the type of a
        // typed column is open where its value `1` is checked: no citation passed it"; over
        // `fact holds(true)` and `fact holds(5)`, `rule viaHolds(?v) :- holds(?v), Wrap.isT(?v)`
        // loaded, and answered `true` and `5`, the check reading each value's own type.
        StampedAt::Open => {
            let bracketed = call_recv_type_of(site).is_some() || call_type_args_of(site).is_some();
            if !bracketed && !a_column_names_slot(kb, callee_clause, p) {
                if let Some(param) = callee_sort_param_at(kb, callee_clause, p) {
                    return match column_param_at(kb, site, callee, param) {
                        ColumnParamAt::At(at) => at_type(kb, at),
                        // The goal's argument there does not meet the column, which its typing
                        // refused: one fault, one refusal.
                        ColumnParamAt::Unsaid if site.column_types().is_some_and(|stamp| stamp.refused) => {
                            GuardRoute::NoGuard
                        }
                        // Nothing at the goal fixes the parameter: refused, never passed nothing.
                        ColumnParamAt::NoColumn | ColumnParamAt::Unsaid => GuardRoute::UnfixedType(
                            nothing_at_the_goal_fixes(kb, callee, callee_clause, param, UnfixedRead::AtParam),
                        ),
                    };
                }
            }
            return GuardRoute::NoGuard;
        }
        // The clause never answers the goal, so it is passed nothing.
        StampedAt::NotItsHead => return GuardRoute::NoGuard,
        StampedAt::Unstamped => {}
    }
    let at = guard_carrier_at_goal(kb, site, callee_clause, p);
    if let Some(at) = at.as_ref().filter(|at| instance_is_concrete(kb, at)) {
        if let Some(unmet) = unmet_route(kb, caller, at) {
            return unmet;
        }
        return match crate::kb::node_occurrence::value_to_term(kb, at)
            .ok()
            .and_then(|at| concrete_domain_or_type(kb, at, want))
        {
            Some(dict) => GuardRoute::Concrete(Value::term(dict)),
            None => GuardRoute::NoGuard,
        };
    }
    if let Some(var) = at
        .as_ref()
        .zip(caller)
        .and_then(|(at, caller)| callers_own_domain(kb, fd, caller, at, want))
    {
        return GuardRoute::Declared(var);
    }
    if fixed_at_every_instance(kb, site, callee_clause, p) {
        return GuardRoute::EveryInstance(every_instance(kb, None));
    }
    GuardRoute::NoGuard
}

/// 077 S3.5d (060.1 §9 item 5; question 6 (a) of the design doc) — why goal `site` of clause
/// `caller` passes `callee_clause`'s parameter read at its type variable `p` nothing, where that
/// is S3.5d's to refuse: `at`, the type the goal puts the variable at, holds a variable of the
/// caller's typing the caller holds no `SortDomain` read at ([`callers_own_domain`]). A citation
/// of the caller can type such a variable — its column's, its sort's parameter — but it passes the
/// caller no dictionary there, so nothing passes one on; and where nothing types the variable,
/// nothing can.
///
/// `None` — not this refusal's — where the clause's typing refused the goal already (060.1 §9
/// item 2's "left open", an argument's misfit: [`mark_refused_goals`]), or where its bracket is
/// one its relation declares nothing for, refused where it is written (`refuse_unread_brackets`).
/// One fault, one refusal.
#[allow(clippy::too_many_arguments)]
fn unheld_at_goal(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    caller: RuleId,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    p: Option<u32>,
    at: &Value,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<UnheldGoal> {
    if site.column_types().is_some_and(|stamp| stamp.refused) {
        return None;
    }
    if let Some(Expr::Apply { functor, .. }) = site.as_expr() {
        if call_type_args_of(site).is_some() && !relation_declares_type_params(kb, *functor) {
            return None;
        }
    }
    if type_depth(kb, at) > MAX_IMPLICIT_DOMAIN_DEPTH {
        // A citation of the clause's own relation at a bracket: a recursion at a larger
        // instance, the bracket shown. Any other goal: a type past the bound.
        let relation_of = |kb: &KnowledgeBase, rid: RuleId| match kb.rule_head_value(rid) {
            Value::Term { id, .. } => kb.head_functor(*id),
            _ => None,
        };
        let recursion = relation_of(kb, caller).is_some() && relation_of(kb, caller) == relation_of(kb, callee_clause);
        let bracket = call_recv_type_of(site)
            .cloned()
            .filter(|_| recursion)
            .map(|rt| type_display_at_sort_params(kb, &rt));
        return Some(UnheldGoal::Grows(bracket));
    }
    let vars = type_vars_of(kb, at);
    // A closed type: its `SortDomain` is built at load, or the type passes as itself
    // ([`stamped_type_route`]). Not this refusal's.
    if vars.is_empty() {
        return None;
    }
    // 077 S3b.6b+ — where a citation of the clause fixes every variable of the type, the clause
    // takes the type's `SortDomain` implicitly (`implicit_domain_need`): the variable the goal is
    // refused for is one no citation fixes.
    let mut unfixable = None;
    for v in &vars {
        if !citation_fixes(kb, caller, *v) {
            unfixable = Some(*v);
            break;
        }
    }
    let unread = match unfixable {
        Some(v) => v,
        None => match vars
            .into_iter()
            .find(|v| callers_own_domain(kb, fd, caller, &Value::Var(*v), want).is_none())
        {
            Some(v) => v,
            // Each variable held, and the type's own `SortDomain` not: a whole-type test the
            // clause took no implicit read of — an equation, a clause an earlier load routed, or
            // one whose read the pre-pass could not place in its frame. Refused here, never left
            // to fail where the value is checked.
            None => return Some(UnheldGoal::Whole(type_display_at_sort_params(kb, at))),
        },
    };
    // A head column whose type holds it, one the clause leaves open.
    if let Some(column) = open_column_of(kb, caller, site, callee_clause, p, unread) {
        return Some(UnheldGoal::OpenColumn(column));
    }
    // A parameter of the caller's sort: written in the goal's bracket (`Box[T = U].held(?b)` in
    // `sort Outer[U]`), the parameter's own variable; or one a goal on a relation of the
    // caller's sort leaves unwritten, at the caller's instance (`held(?b)` in `sort Box[T]`).
    if let Some(param) = unread
        .as_global()
        .and_then(|vid| kb.type_param_of_canonical_var(vid))
        .filter(|param| sort_encloses(kb, kb.rule_domain(caller), *param))
    {
        return Some(UnheldGoal::SortParam(param));
    }
    if let Some(param) = p
        .and_then(|p| callee_sort_param_at(kb, callee_clause, p))
        .filter(|param| sort_encloses(kb, kb.rule_domain(caller), *param))
    {
        return Some(UnheldGoal::SortParam(param));
    }
    // A type parameter the caller's head introduces, which only a goal's bracket names
    // (`rule goJ[B](?t) :- vals(?t, ?x), Wrap[T = B].el(?x)`).
    if let Some(slot) = caller_param_at(kb, caller, &Value::Var(unread)) {
        if let Some(&(param, _)) = kb.rule_type_params(caller).iter().find(|(_, d)| *d == slot) {
            return Some(UnheldGoal::OwnParam(param));
        }
    }
    Some(UnheldGoal::Unfixed(unread))
}

/// The head column of clause `caller` that goal `site` passes whole — the column's own variable as
/// the argument — at a column of `callee_clause` whose bound names its type variable `p`, or
/// `None`.
fn head_column_at_param(
    kb: &KnowledgeBase,
    caller: RuleId,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    p: u32,
) -> Option<Symbol> {
    let callee_slots = rule_head_var_slots(kb, callee_clause);
    kb.rule_type_bounds(callee_clause).iter().find_map(|(column, bound)| {
        if !kb.mentions_var(bound, &|v| v == Var::DeBruijn(p)) {
            return None;
        }
        let (key, _, _) = callee_slots.iter().find(|(_, _, d)| d == column)?;
        head_column_passed_at(kb, caller, site, *key)
    })
}

/// 077 S3b — [`head_column_at_param`] where no written bound of `callee_clause` names `p`: the
/// head column of clause `caller` that goal `site` passes whole at a column of the relation whose
/// type, as the head of another clause of the relation writes it, names the callee's sort parameter at
/// `p` ([`column_param_at`]). The refusal names the variable that the goal passes there.
fn checked_column_at_param(
    kb: &mut KnowledgeBase,
    caller: RuleId,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    p: u32,
) -> Option<Symbol> {
    let param = callee_sort_param_at(kb, callee_clause, p)?;
    let g = type_param_global_var(kb, param)?;
    // The relation's clauses are filed under their head's functor (`rules_by_functor`).
    let functor = kb.rule_head_value(callee_clause).head(kb).functor_sym()?;
    let columns = rule_goal_columns_unopened(kb, functor, ColumnsOf::Goal)?;
    columns.iter().find_map(|(key, ty)| match ty {
        ColumnType::Of(ty) if kb.mentions_var(ty, &|v| v == Var::Global(g)) => {
            head_column_passed_at(kb, caller, site, *key)
        }
        _ => None,
    })
}

/// The argument a goal writes at its callee's column `key`: a positional one by its place, a
/// named one by its label's local name.
fn goal_arg_by_key<'a>(
    kb: &KnowledgeBase,
    goal_pos: &'a [Rc<NodeOccurrence>],
    goal_named: &'a [(Symbol, Rc<NodeOccurrence>)],
    key: SlotKey,
) -> Option<&'a Rc<NodeOccurrence>> {
    match key {
        SlotKey::Pos(i) => goal_pos.get(i),
        SlotKey::Named(k) => goal_named
            .iter()
            .find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(k))
            .map(|(_, a)| a),
    }
}

/// The head column of clause `caller` that goal `site` passes whole at the callee's column `key`
/// — the column's own variable as the argument — or `None`.
fn head_column_passed_at(kb: &KnowledgeBase, caller: RuleId, site: &Rc<NodeOccurrence>, key: SlotKey) -> Option<Symbol> {
    let Some(Expr::Apply {
        pos_args: goal_pos,
        named_args: goal_named,
        ..
    }) = site.as_expr()
    else {
        return None;
    };
    let arg = goal_arg_by_key(kb, goal_pos, goal_named, key)?;
    let Some(Expr::Var(Var::DeBruijn(d))) = arg.as_expr() else {
        return None;
    };
    rule_head_var_slots(kb, caller)
        .iter()
        .find(|(_, _, c)| c == d)
        .map(|(_, name, _)| *name)
}

/// The parameter of the sort `callee_clause` is written in that its frame slot `p` stands for
/// ([`sort_param_slots`]), or `None`.
pub(super) fn callee_sort_param_at(kb: &KnowledgeBase, callee_clause: RuleId, p: u32) -> Option<Symbol> {
    let globals = kb.rule_globals(callee_clause);
    kb.type_param_syms_of(kb.rule_domain(callee_clause))
        .iter()
        .copied()
        .find(|param| type_param_global_var(kb, *param).and_then(|v| frame_slot_of(globals, v)) == Some(p))
}

/// Is `param` a parameter of `sort`, or of a sort `sort` is declared in?
pub(super) fn sort_encloses(kb: &KnowledgeBase, sort: Symbol, param: Symbol) -> bool {
    let mut at = Some(sort).filter(|s| kb.has_kind(*s, crate::intern::SymbolKind::Sort));
    while let Some(s) = at {
        if kb.type_param_syms_of(s).contains(&param) {
            return true;
        }
        at = impl_parent_sort_of_op(kb, s);
    }
    false
}

/// 077 S3.5d — the refusal of goal `site` of `callee`, written in clause `rid` of `relation`,
/// which cites a typed column at a type the clause holds no `SortDomain` at ([`UnheldGoal`]).
fn unheld_goal_refusal(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    relation: Symbol,
    callee: Symbol,
    site: &Rc<NodeOccurrence>,
    unheld: &UnheldGoal,
    // The spec that the callee's column reads.
    want: crate::kb::fill_derive::DomainMember,
) -> TypeError {
    let owner = reported_owner(kb, rid, Some(relation)).unwrap_or(relation);
    let caller = short_name_of(kb.qualified_name_of(owner)).to_string();
    let callee_name = kb.qualified_name_of(callee).to_string();
    let spec = want.spec_name();
    let callee_short = short_name_of(&callee_name).to_string();
    // Where the goal is and why nothing passes there, as one clause of the sentence.
    let (what, repair) = match unheld {
        UnheldGoal::OpenColumn(column) => {
            let column = kb.local_name_of(*column);
            (
                format!("the type of its column `?{column}`, which it leaves open, and holds no `{spec}` there"),
                format!("write the type of `?{column}` in `{caller}`'s head"),
            )
        }
        // An equation is held to what a rule is held to (user, 2026-12-08), and takes the repairs
        // an equation can write. Its sides are no columns that carry the parameter: it reads a
        // type through its condition (WI-582), and `require` names a parameter its head
        // introduces. So the refusal names that, or the goal at a closed type, and not a column.
        // MEASURED: `rule weight(?a: T) = weight(?b) :- related(?a, ?b)` is refused as written,
        // and `rule weight[A](?a: A) = weight(?b) :- require SortDomain[T = A], related(?a, ?b)`
        // loads.
        UnheldGoal::SortParam(param) if kb.has_equational_head(rid) => {
            let param = kb.local_name_of(*param);
            (
                format!(
                    "its sort's parameter `{param}`. An equation holds a `{spec}` only by its \
                     condition, and this one requires none at `{param}`"
                ),
                format!(
                    "introduce a parameter, write it in an argument's type and require its domain, \
                     `rule {caller}[A](?x: A) = … :- require {spec}[T = A], …`, or cite \
                     `{callee_short}` at a closed type"
                ),
            )
        }
        // A requirement its sort states there is the clause's too (§8.1), but it is passed at a
        // column (`sort_param_slots`): with none, no citation passes one, as for a guard.
        UnheldGoal::SortParam(param) => {
            let param = kb.local_name_of(*param);
            (
                format!(
                    "its sort's parameter `{param}`, which no column of `{caller}` carries, so no \
                     citation of `{caller}` passes a `{spec}` there"
                ),
                format!("type a column of `{caller}` at `{param}`, or cite `{callee_short}` at a closed type"),
            )
        }
        UnheldGoal::OwnParam(param) => {
            let param = kb.local_name_of(*param);
            (
                format!(
                    "its type parameter `{param}`, which no column of `{caller}` carries, so no \
                     citation of `{caller}` passes a `{spec}` there"
                ),
                format!("type a column of `{caller}` at `{param}` (`?x: {param}`)"),
            )
        }
        UnheldGoal::Grows(Some(bracket)) => (
            format!(
                "`{bracket}`, a larger type than its own: the `{spec}` `{caller}` takes \
                 implicitly grows with each citation of the recursion, with no end"
            ),
            "cite the recursion at the clause's own parameters, or at a closed type".to_string(),
        ),
        UnheldGoal::Grows(None) => (
            format!(
                "a type deeper than {MAX_IMPLICIT_DOMAIN_DEPTH} levels, past the deepest `{spec}` \
                 `{caller}` takes implicitly"
            ),
            format!("cite `{callee_short}` at a closed type"),
        ),
        UnheldGoal::Whole(shown) => (
            format!("`{shown}`, and holds no `{spec}` of it"),
            format!("cite `{callee_short}` at a closed type"),
        ),
        UnheldGoal::Unfixed(_) => (
            format!("a type nothing in it fixes, and holds no `{spec}` there"),
            "write the type in the goal's bracket, or give the argument there a type, by a value \
             of it or a goal the clause commits to"
                .to_string(),
        ),
    };
    TypeError::Other {
        site: TypeError::here(),
        span: Some(site.span.span),
        context: TypeErrorContext::rule(owner, RuleField::Body),
        expected: format!("a `{spec}` `{caller}` holds at the type the goal of `{callee_name}` is at"),
        actual: format!(
            "`{caller}` cites `{callee_name}` at {what}. A relation reads no type off a value \
             (proposal 060.1 §9): {repair}"
        ),
    }
}

/// What a goal's column types ([`stamp_goal_column_types`]) say of the type a callee clause's
/// type variable is at ([`stamped_param_at`]).
enum StampedAt {
    /// The goal carries none: no typing wrote them on it ([`domain_param_route`]).
    Unstamped,
    /// No column whose type names the variable puts it at a type.
    Open,
    /// The type, in the terms the goal's clause's typing writes on its variables' leaves.
    At(Value),
    /// The goal writes no argument at a slot of the clause's head — a named one the goal writes
    /// positionally, or the other way — so its shape is not the head's, and the clause never
    /// answers it. The column types are the goal's own application ([`settle_goal_column_types`]),
    /// so a goal that fits the head has a type at each of its slots.
    NotItsHead,
}

/// 077 S3b.6b+ — the type goal `site` puts `callee_clause`'s type variable `p` at, for a read of
/// the `SortDomain` there: [`stamped_param_at`], except at a goal that stands at its clause's
/// instance ([`sibling_param_at`]), and at a parameter of the callee's sort that no column of it
/// carries, which the goal's bracket writes ([`bracket_param_at`]).
fn param_at_goal(
    kb: &mut KnowledgeBase,
    caller: Option<RuleId>,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    p: u32,
) -> StampedAt {
    // A goal of an entity has no column types: it is at the type that it selects the facts by.
    if let (Some(Expr::Apply { functor, .. }), Some(_)) = (site.as_expr(), site.fact_key()) {
        let param = callee_sort_param_at(kb, callee_clause, p);
        let found = entity_params_at_goal(kb, site, *functor).into_iter().find(|(q, _)| Some(*q) == param);
        if let Some((_, at)) = found {
            return StampedAt::At(at);
        }
    }
    let stamped = stamped_param_at(kb, site, callee_clause, p);
    if matches!(stamped, StampedAt::Open) {
        if let Some(at) = bracket_param_at(kb, site, callee_clause, p) {
            return StampedAt::At(at);
        }
    }
    let Some(caller) = caller else {
        return stamped;
    };
    let open = match &stamped {
        StampedAt::At(at) => match at.head(kb) {
            ViewHead::Var(v) => Some(v),
            _ => return stamped,
        },
        StampedAt::Open => None,
        StampedAt::NotItsHead | StampedAt::Unstamped => return stamped,
    };
    match sibling_param_at(kb, caller, site, callee_clause, p, open) {
        Some(at) => StampedAt::At(at),
        None => stamped,
    }
}

/// 077 S3b (decided with the user 2026-12-19, "Refuse go2 too") — the type goal `site`'s bracket
/// writes for `callee_clause`'s sort parameter at frame slot `p`, where no column of the callee
/// carries it, so no column type stamped on the goal says it: the slot a written `SortDomain[T =
/// A].check(?x, [], ?)` takes into the clause's frame (`block_members::lower_parameter_domain_goal`).
/// `Fwd[A = Option[T = A]].go(?t)` puts `go`'s `A` at `Option[T = A]`, in the caller's terms.
/// `None` where the goal has no bracket ([`sibling_param_at`] reads that one) or does not write
/// the parameter.
///
/// MEASURED before (2026-12-19, and on e262e1a28): over `go(?t) :- opts(?t, ?x), SortDomain[T =
/// A].check(?x, [], ?)` in `sort Fwd` with `A`, and `goN(?t) :- Fwd[A = Option[T = A]].go(?t)`,
/// `Fwd[A = Int64].goN(?t)` answered every value of `opts`, `1` and `some(value: "a")` among
/// them: the read was passed nothing, and the check read a type its frame left open.
fn bracket_param_at(kb: &mut KnowledgeBase, site: &Rc<NodeOccurrence>, callee_clause: RuleId, p: u32) -> Option<Value> {
    call_recv_type_of(site)?;
    callee_sort_param_at(kb, callee_clause, p)?;
    sort_param_at_goal(kb, site, callee_clause, p)
}

/// 077 S3b.6b+ — a goal with no bracket on a relation of a sort that encloses its clause stands at
/// the clause's instance, as an operation's sibling call does: the callee's sort parameter is the
/// clause's own there, `T` in `rule counted(1) :- dom(?w)` of `sort Pair[T]`. The clause's typing
/// opens the callee's parameters fresh at each goal (`relation::open_citation_params`), so the
/// type its stamp puts there, `open`, is a variable no citation fixes, or none. This reads the
/// clause's parameter in its place: the variable the clause takes its implicit `SortDomain` at.
///
/// `None` — the stamp stands — where the goal has a bracket, where `p` is no parameter of such a
/// sort, where the stamp's variable is one a citation fixes, and where it is the type of a head
/// column the clause leaves open ([`open_column_of`]): such a column is refused as left open,
/// whatever the goal (077 S3.5d).
fn sibling_param_at(
    kb: &mut KnowledgeBase,
    caller: RuleId,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    p: u32,
    open: Option<Var>,
) -> Option<Value> {
    if call_recv_type_of(site).is_some() {
        return None;
    }
    let param = callee_sort_param_at(kb, callee_clause, p)?;
    if !sort_encloses(kb, kb.rule_domain(caller), param) {
        return None;
    }
    if let Some(v) = open {
        if citation_fixes(kb, caller, v) || open_column_of(kb, caller, site, callee_clause, Some(p), v).is_some() {
            return None;
        }
    }
    type_param_global_var(kb, param).map(|g| Value::Var(Var::Global(g)))
}

/// 077 S3.5d — the head column of clause `caller` whose type holds `unread`, a variable of its
/// typing: an untyped column, or one of some type (a typed one holds its read); or a column passed
/// whole where the callee's bound names `p`, its type given in a scope alone (a branch's goal types
/// it for the branch, `(tagV(?y), …) | false`). 077 S3b: where no bound of the callee names `p`,
/// a column the typer types with the callee's sort parameter there stands in for one
/// ([`checked_column_at_param`]).
fn open_column_of(
    kb: &mut KnowledgeBase,
    caller: RuleId,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    p: Option<u32>,
    unread: Var,
) -> Option<Symbol> {
    let columns = rule_head_var_slots(kb, caller);
    if let Some(column) = clause_var_stamps(kb, caller)
        .into_iter()
        .find(|(d, stamp)| columns.iter().any(|(_, _, c)| c == d) && kb.mentions_var(stamp, &|w| w == unread))
        .and_then(|(d, _)| columns.iter().find(|(_, _, c)| *c == d).map(|(_, name, _)| *name))
    {
        return Some(column);
    }
    let p = p?;
    if let Some(column) = head_column_at_param(kb, caller, site, callee_clause, p) {
        return Some(column);
    }
    if a_column_names_slot(kb, callee_clause, p) {
        return None;
    }
    checked_column_at_param(kb, caller, site, callee_clause, p)
}

/// What the columns of a relation say of the type a goal
/// puts its sort's parameter at ([`column_param_at`]).
enum ColumnParamAt {
    /// No column of the relation has a type that names the parameter.
    NoColumn,
    /// The type the goal's column types put it at.
    At(Value),
    /// A column names it, and the goal's column types fix nothing there: its argument there does
    /// not meet the column, or the goal carries no column types.
    Unsaid,
}

/// 077 S3b — the type goal `site` puts `param`, a parameter of its callee's sort, at, read off
/// the columns of the relation `callee` whose type, as the heads write it (proposal 060 §3), names it
/// ([`rule_goal_columns_unopened`]): `isH`'s in `rule isH(?x: T) :- true`, and none in `rule isT(?x)
/// :- SortDomain[T].check(?x, [], ?)`. Each such column's type, the parameter opened fresh, is met with
/// the type the goal's column types put there, as [`stamped_param_at`] meets a written bound.
fn column_param_at(kb: &mut KnowledgeBase, site: &Rc<NodeOccurrence>, callee: Symbol, param: Symbol) -> ColumnParamAt {
    let Some(g) = type_param_global_var(kb, param) else {
        return ColumnParamAt::NoColumn;
    };
    let Some(columns) = rule_goal_columns_unopened(kb, callee, ColumnsOf::Goal) else {
        return ColumnParamAt::NoColumn;
    };
    let naming: Vec<(SlotKey, Value)> = columns
        .iter()
        .filter_map(|(slot, ty)| match ty {
            ColumnType::Of(ty) if kb.mentions_var(ty, &|v| v == Var::Global(g)) => Some((*slot, ty.clone())),
            _ => None,
        })
        .collect();
    if naming.is_empty() {
        return ColumnParamAt::NoColumn;
    }
    let Some(stamp) = site.column_types() else {
        return ColumnParamAt::Unsaid;
    };
    let stamp = Value::term(stamp.columns);
    let keys = stamp.named_keys(kb);
    let name = kb.intern("column_param_at");
    let fresh = kb.fresh_var(name);
    let mut open = Substitution::new();
    let fresh_term = kb.alloc(Term::Var(Var::Global(fresh)));
    open.bind_term(kb, g, fresh_term);
    let mut pins = Substitution::new();
    for (slot, ty) in naming {
        let at = match slot {
            SlotKey::Pos(i) => stamp.pos_arg(kb, i),
            SlotKey::Named(k) => keys
                .iter()
                .find(|n| kb.local_name_of(**n) == kb.local_name_of(k))
                .and_then(|n| stamp.named_arg(kb, *n)),
        };
        let Some(at) = at.map(|a| a.to_value()) else {
            continue;
        };
        let opened = walk_type_deep_value(kb, &open, &ty);
        let mut trial = pins.clone();
        if pin_type_vars(kb, &mut trial, &at, &opened) {
            pins = trial;
        }
    }
    let at = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(fresh)));
    // A variable the goal's column types do not hold is the parameter's own: nothing fixed it.
    match at.head(kb) {
        ViewHead::Var(v) if !kb.mentions_var(&stamp, &|w| w == v) => ColumnParamAt::Unsaid,
        _ => ColumnParamAt::At(at),
    }
}

/// 077 S3.5b — the type goal `site` puts `callee_clause`'s type variable `p` at, as the column
/// types its clause's typing wrote on it say ([`stamp_goal_column_types`]): each column of the
/// callee clause whose bound names `p`, its bound opened fresh and met with the type the goal is
/// at there, in one substitution. A column whose type does not meet its bound — a type the bound
/// is wider than, which pins nothing — says nothing.
///
/// 077 S3.5c — a typed variable INSIDE a head argument (`nested[T](wrap(?x: T))`) is no column:
/// the argument is typed with each typed variable in it at its bound (`Wrap[T = T]`), and that
/// type is met with the one the goal is at there. Such a bound was skipped without a word, and
/// the goal passed nothing: `nested(?w), ?w <=> wrap(v: green)` read `T` off the value.
fn stamped_param_at(kb: &mut KnowledgeBase, site: &Rc<NodeOccurrence>, callee_clause: RuleId, p: u32) -> StampedAt {
    let Some(stamp) = site.column_types() else {
        return StampedAt::Unstamped;
    };
    let stamp = Value::term(stamp.columns);
    let name = kb.intern("stamped_route");
    let fresh = kb.fresh_rule_frame(callee_clause, name);
    let slots = rule_head_var_slots(kb, callee_clause);
    let bounds = kb.rule_type_bounds(callee_clause).to_vec();
    let keys = stamp.named_keys(kb);
    let at_goal = |kb: &mut KnowledgeBase, key: SlotKey| -> Option<Value> {
        let at = match key {
            SlotKey::Pos(i) => stamp.pos_arg(kb, i),
            SlotKey::Named(k) => keys
                .iter()
                .find(|n| kb.local_name_of(**n) == kb.local_name_of(k))
                .and_then(|n| stamp.named_arg(kb, *n)),
        };
        at.map(|a| a.to_value())
    };
    let names_p = |kb: &KnowledgeBase, ty: &Value| kb.mentions_var(ty, &|v| v == Var::DeBruijn(p));
    let mut pins = Substitution::new();
    // A column that is a typed variable: its bound.
    for (column, bound) in &bounds {
        if !names_p(kb, bound) {
            continue;
        }
        let Some((key, _, _)) = slots.iter().find(|(_, _, d)| d == column) else {
            continue; // inside an argument: read below
        };
        let Some(at) = at_goal(kb, *key) else {
            return StampedAt::NotItsHead;
        };
        let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, bound, &fresh);
        let mut trial = pins.clone();
        if pin_type_vars(kb, &mut trial, &at, &opened) {
            pins = trial;
        }
    }
    // A typed variable inside a head argument: the argument, typed with each one at its bound.
    let inside: Vec<(u32, Value)> = bounds
        .iter()
        .filter(|(d, _)| !slots.iter().any(|(_, _, s)| s == d))
        .cloned()
        .collect();
    if inside.iter().any(|(_, bound)| names_p(kb, bound)) {
        let head = kb
            .fact_head_term(callee_clause)
            .expect("a clause with a typed variable has a head term");
        let args: Vec<(SlotKey, TermId)> = match kb.get_term(head) {
            Term::Fn { pos_args, named_args, .. } => pos_args
                .iter()
                .enumerate()
                .map(|(i, a)| (SlotKey::Pos(i), *a))
                .chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), *a)))
                .collect(),
            _ => Vec::new(),
        };
        for (key, arg) in args {
            let held: Vec<&(u32, Value)> = inside
                .iter()
                .filter(|(d, _)| kb.mentions_var(&TermIdView(arg), &|v| v == Var::DeBruijn(*d)))
                .collect();
            if !held.iter().any(|(_, bound)| names_p(kb, bound)) {
                continue;
            }
            let Some(at) = at_goal(kb, key) else {
                return StampedAt::NotItsHead;
            };
            let mut st = ClauseConstraints::new();
            st.subst = pins.clone();
            for (d, bound) in held {
                let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, bound, &fresh);
                st.var_types.insert(*d, opened);
            }
            let whole = kb.fresh_var(name);
            let whole = Value::term(kb.alloc(Term::Var(Var::Global(whole))));
            collect_term_type_constraints(kb, arg, Some(&whole), &mut st);
            // An argument its own bounds do not type says nothing.
            if st.subst.contradiction || !st.found.is_empty() {
                continue;
            }
            let typed = walk_type_deep_value(kb, &st.subst, &whole);
            let mut trial = st.subst;
            if pin_type_vars(kb, &mut trial, &at, &typed) {
                pins = trial;
            }
        }
    }
    let at = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(fresh[p as usize])));
    // A variable the goal's column types do not hold is the callee's own: nothing fixed it.
    match at.head(kb) {
        ViewHead::Var(v) if !kb.mentions_var(&stamp, &|w| w == v) => StampedAt::Open,
        _ => StampedAt::At(at),
    }
}

/// 077 S3.5b (060.1 §9 item 5) — the `SortDomain` dictionary a goal passes a callee's type
/// variable its column types put at `at` ([`stamped_param_at`]):
///  * `__any_type`, a type the goal is at every instance of (060.1 §8.20): WI-857's absence;
///  * a variable of the caller's: the caller's own `SortDomain` there, its parameter read or its
///    written guard ([`callers_own_domain`]);
///  * a concrete type: the dictionary built at load, or the type itself where it has no domain
///    ([`concrete_domain_or_type`]) — a type that holds no projection ([`passes_as_itself`]);
///  * any other: its sort's dictionary over its parts', each part's as above, a ground part's
///    built at load ([`ground_part_dictionary`]): `List[T = __any_type]` over the absence,
///    `List[T = E]` over the caller's read of `E`, a tuple over its components'.
///
/// Nothing where a part has none — a variable of the caller's it holds no `SortDomain` of, a
/// query's variable —: unrouted, the column's fill reads the type off the value (S3.5d refuses
/// the first at load).
fn stamped_type_route(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    caller: Option<RuleId>,
    at: &Value,
    want: crate::kb::fill_derive::DomainMember,
    every_instance: &dyn Fn(&mut KnowledgeBase, Option<String>) -> String,
) -> GuardRoute {
    let any = fact_key_any(kb);
    let term = crate::kb::node_occurrence::value_to_term(kb, at).expect("a column's type is a type, which has a term");
    // WI-20261216-N0XG2 — a type the goal is at every instance of: refused at load.
    if term == any {
        return GuardRoute::EveryInstance(every_instance(kb, None));
    }
    if let Some(unmet) = unmet_route(kb, caller, at) {
        return unmet;
    }
    if let Term::Var(_) = kb.get_term(term) {
        return match caller.and_then(|caller| callers_own_domain(kb, fd, caller, at, want)) {
            Some(read) => GuardRoute::Declared(read),
            None => GuardRoute::NoGuard,
        };
    }
    // A part at every instance (`List[T = ?]`), shown as the unknown it is to the author.
    let unknown = kb.alloc(Term::Var(Var::DeBruijn(0)));
    let (shown, holds_any) = replace_subterm(kb, term, any, unknown);
    if !holds_any && passes_as_itself(kb, term) {
        return match concrete_domain_or_type(kb, term, want) {
            Some(dict) => GuardRoute::Concrete(Value::term(dict)),
            None => GuardRoute::NoGuard,
        };
    }
    let (Some(spec), Some(syms)) = (want.spec(kb), ProjectionSyms::resolve(kb)) else {
        return GuardRoute::NoGuard;
    };
    // WI-20261216-N0XG2 — a part the goal is at every instance of: refused at load.
    if holds_any {
        let shown = type_display_name(kb, shown);
        return GuardRoute::EveryInstance(every_instance(kb, Some(shown)));
    }
    let built = domain_dictionary_over(
        kb,
        &syms,
        spec,
        term,
        &mut |kb, v| match v {
            Var::Global(_) => {
                let (out, of) = callers_own_domain_slot(kb, fd, caller?, &Value::Var(v), want)?;
                let dict = kb.alloc(Term::Var(Var::DeBruijn(out)));
                domain_evidence_as(kb, dict, of, want)
            }
            _ => None,
        },
        &mut |kb, ty| ground_part_dictionary(kb, &syms, spec, ty),
    );
    match built {
        Some(dict) => GuardRoute::Concrete(Value::term(dict)),
        None => GuardRoute::NoGuard,
    }
}

/// `at` as a refusal shows it to the clause's author: a parameter of a sort by the name its
/// declaration wrote (`Marker[T = A]`), not by the variable the typing holds for it, which has
/// none (`Marker[T = ?_]`).
pub(super) fn type_display_at_sort_params(kb: &mut KnowledgeBase, at: &Value) -> String {
    let named = rewrite_type_leaves(kb, at, &|kb, leaf| match leaf.head(kb) {
        ViewHead::Var(Var::Global(v)) => {
            let param = kb.type_param_of_canonical_var(v)?;
            Some(Value::term(kb.make_name_term_from_sym(param)))
        }
        _ => None,
    })
    .unwrap_or_else(|| at.clone());
    type_display_name_value(kb, &named)
}

/// `term` with each occurrence of `from` replaced by `to`, and whether there was one.
pub(super) fn replace_subterm(kb: &mut KnowledgeBase, term: TermId, from: TermId, to: TermId) -> (TermId, bool) {
    if term == from {
        return (to, true);
    }
    let Term::Fn {
        functor,
        pos_args,
        named_args,
    } = kb.get_term(term).clone()
    else {
        return (term, false);
    };
    let mut any = false;
    let mut pos: SmallVec<[TermId; 4]> = SmallVec::with_capacity(pos_args.len());
    for a in pos_args {
        let (a, hit) = replace_subterm(kb, a, from, to);
        any |= hit;
        pos.push(a);
    }
    let mut named: SmallVec<[(Symbol, TermId); 2]> = SmallVec::with_capacity(named_args.len());
    for (k, a) in named_args {
        let (a, hit) = replace_subterm(kb, a, from, to);
        any |= hit;
        named.push((k, a));
    }
    if !any {
        return (term, false);
    }
    let rebuilt = kb.alloc(Term::Fn {
        functor,
        pos_args: pos,
        named_args: named,
    });
    (rebuilt, true)
}

/// Proposal 077 S3.3 — the `SortDomain` dictionary a citation passes at the concrete type `ty`,
/// built at load ([`sort_domain_route`]); at a type with no domain to build (a function type, an
/// abstract sort), the type itself, which the fill reads as the conformance check a dictionary
/// built from the type at run time gives. `None` in a KB with no `SortDomain`.
///
/// Proposal 077.1 — `want` says of which spec: `SortDomainFill` or `SortDomain`.
pub(super) fn concrete_domain_or_type(
    kb: &mut KnowledgeBase,
    ty: TermId,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<TermId> {
    let spec = want.spec(kb)?;
    let syms = ProjectionSyms::resolve(kb)?;
    Some(ground_part_dictionary(kb, &syms, spec, ty).unwrap_or(ty))
}

/// Proposal 077.1 §4 — why the closed type `ty` provides no `SortDomain`, which a clause that is
/// called at it reads; `None` where it provides one.
pub(super) fn no_sort_domain_at(kb: &mut KnowledgeBase, ty: TermId) -> Option<String> {
    let spec = crate::kb::fill_derive::DomainMember::Check.spec(kb)?;
    let ty = Value::term(ty);
    let instance = spec_at_its_carrier(kb, spec, &ty)?;
    fetch_at_goal(kb, &instance, &ty).err()
}

/// Proposal 077.1 §4 — is `read`, a `SortDomain` read of clause `rid` for a type that its callers
/// fix, the requirement of a test that the clause WRITES: a goal `SortDomain[T]` or
/// `SortDomain[T].check(?x, [], ?)` at its sort's parameter? A typed column's read, and one taken
/// for a goal, are not: at a type that provides none, the typer has checked the column's value.
///
/// So is a goal that hands the requirement that the clause's SORT states to a rule whose own test is
/// written ([`hands_on_a_written_test`]).
pub(super) fn is_written_test(kb: &mut KnowledgeBase, fd: Symbol, rid: RuleId, read: &Rc<NodeOccurrence>) -> bool {
    writes_a_test(kb, fd, rid, read) || hands_on_a_written_test(kb, fd, rid, read, &mut HashSet::new())
}

/// Does clause `rid`, whose sort states `requires SortDomain[T]`, hand `read`, the `SortDomain` at
/// that `T`, to a rule that tests with it: `rule inner(?v, ?y: T) :- SortDomain[T].narrow(?v, ?y, ?)`
/// in `sort Wrap[T]`? A clause with no such line is refused itself where it hands one on
/// ([`written_test_route`]), so only a sort's line leaves the test to be seen here. Over it,
/// `Wrap[(Int64) -> Int64].inner(?x, ?y)` loaded, and had no answer.
///
/// `seen`: the reads asked already, each a clause and the variable it binds, for rules that call each
/// other. A clause has one for each parameter: `Two[T, T].tb(…)` hands one `SortDomain` to the two of
/// `Two[A, B]`, and `tb` tests with the second alone.
fn hands_on_a_written_test(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    read: &Rc<NodeOccurrence>,
    seen: &mut HashSet<(RuleId, u32)>,
) -> bool {
    let Some(Expr::Var(Var::DeBruijn(out))) = requirement_read_out(kb, fd, read).and_then(|o| o.as_expr()) else {
        return false;
    };
    if !seen.insert((rid, *out)) {
        return false;
    }
    let slots = match (domain_param_read_slot(kb, read), domain_type_read_type(kb, read)) {
        (Some(p), _) => vec![p],
        (None, Some((_, tau))) => debruijn_vars(kb, tau.expect_term()),
        (None, None) => return false,
    };
    let (Some(spec), Some(first)) = (kb.try_resolve_symbol(SORT_DOMAIN_SPEC), kb.rule_body_nodes(rid).first().cloned())
    else {
        return false;
    };
    let spec = kb.canonical_sort_sym(spec);
    let held: Vec<u32> = slots
        .into_iter()
        .filter(|&slot| {
            let at = Value::term(kb.alloc(Term::Var(Var::DeBruijn(slot))));
            clause_holds_spec_at(kb, rid, spec, &at, &first)
        })
        .collect();
    if held.is_empty() {
        return false;
    }
    // The goals as written: a routed one rides in its marker.
    let body = body_without_goal_markers(kb, kb.rule_body_nodes(rid));
    let mut sites = body.clone();
    for goal in &body {
        nested_goals(kb, goal, &mut sites);
    }
    for site in sites {
        let Some(callee) = relation_goal_callee(kb, &site) else { continue };
        let clauses: Vec<RuleId> = kb.rules_by_functor(callee);
        for clause in clauses {
            for theirs in clause_requirement_reads(kb, fd, &kb.rule_body_nodes(clause).to_vec()) {
                let tau = match (domain_param_read_slot(kb, &theirs), domain_type_read_type(kb, &theirs)) {
                    (Some(p), _) => Value::term(kb.alloc(Term::Var(Var::DeBruijn(p)))),
                    (None, Some((_, tau))) => tau,
                    (None, None) => continue,
                };
                let Ok(Some(at)) = domain_type_at_goal(kb, Some(rid), &site, callee, clause, &tau) else { continue };
                let (mut vars, mut met) = (Vec::new(), HashSet::new());
                crate::kb::node_occurrence::collect_value_type(kb, &at, &mut vars, &mut met);
                let ours = vars.into_iter().any(|v| caller_slot_at(kb, rid, &Value::Var(Var::Global(v)), &held).is_some());
                if ours && (writes_a_test(kb, fd, clause, &theirs) || hands_on_a_written_test(kb, fd, clause, &theirs, seen)) {
                    return true;
                }
            }
        }
    }
    false
}

/// [`is_written_test`] of a goal that clause `rid` writes itself.
fn writes_a_test(kb: &KnowledgeBase, fd: Symbol, rid: RuleId, read: &Rc<NodeOccurrence>) -> bool {
    fn asks(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, tests: &[Symbol], d: u32) -> bool {
        let Some(expr) = occ.as_expr() else { return false };
        if let Some((functor, [of, ..], _)) = expr_call_parts(expr) {
            if tests.contains(&functor) && matches!(of.as_expr(), Some(Expr::Var(Var::DeBruijn(k))) if *k == d) {
                return true;
            }
        }
        let mut found = false;
        for_each_child(expr, |c| found = found || asks(kb, c, tests, d));
        found
    }
    let Some(Expr::Var(Var::DeBruijn(d))) = requirement_read_out(kb, fd, read).and_then(|o| o.as_expr()) else {
        return false;
    };
    let tests: Vec<Symbol> = [HAS_DOMAIN_GOAL, APPLY_CHECK_GOAL, APPLY_CHECK_OPEN_GOAL]
        .into_iter()
        .filter_map(|qn| kb.try_resolve_symbol(qn))
        .collect();
    kb.rule_body_nodes(rid).iter().any(|goal| asks(kb, goal, &tests, *d))
}

/// `route` of a goal's read of the `SortDomain` that its callee's test WRITES ([`is_written_test`]).
/// Refused at a type that provides none, for which `route` passes the type itself, and in a caller
/// that passes what it takes with no line written: its own caller would learn nothing of the test.
/// Where the goal writes a type argument (`bracketed`), it is a citation, which refused the type
/// (`relation::domain_route_at`): one fault, one refusal.
fn written_test_route(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    caller: Option<RuleId>,
    route: GuardRoute,
    bracketed: bool,
) -> GuardRoute {
    let Some(spec) = kb.try_resolve_symbol(SORT_DOMAIN_SPEC) else { return route };
    let passed: Vec<u32> = match &route {
        GuardRoute::Concrete(passed) => {
            let passed = passed.expect_term();
            let dictionary = crate::kb::term_view::dictionary_view_syms(kb).map(|(ctor, _)| ctor);
            if kb.head_functor(passed) != dictionary {
                return match no_sort_domain_at(kb, passed) {
                    Some(_) if bracketed => GuardRoute::NoGuard,
                    Some(why) => GuardRoute::Unbuilt(spec, why),
                    None => route,
                };
            }
            debruijn_vars(kb, passed)
        }
        GuardRoute::Declared(out) => match out.as_expr() {
            Some(Expr::Var(Var::DeBruijn(d))) => vec![*d],
            _ => return route,
        },
        _ => return route,
    };
    let Some(caller) = caller else { return route };
    // A rule of a provision's block tests with the condition that the provision writes, and is
    // refused where it writes none ([`route_member_reads`]).
    if kb.is_clause_of_a_block(caller) {
        return route;
    }
    let reads = clause_requirement_reads(kb, fd, &kb.rule_body_nodes(caller).to_vec());
    for read in &reads {
        let out = match requirement_read_out(kb, fd, read).and_then(|o| o.as_expr()) {
            Some(Expr::Var(Var::DeBruijn(d))) => *d,
            _ => continue,
        };
        let at = domain_param_read_slot(kb, read)
            .map(|p| vec![p])
            .or_else(|| domain_type_read_type(kb, read).map(|(_, tau)| debruijn_vars(kb, tau.expect_term())));
        let Some(at) = at.filter(|_| passed.contains(&out)) else { continue };
        for slot in at {
            if !clause_writes_sort_domain_at(kb, fd, caller, slot, &reads) {
                return GuardRoute::Undeclared(spec, None);
            }
        }
    }
    route
}

/// Does clause `rid`, whose reads are `reads`, hold the `SortDomain` of its frame slot `slot` by a
/// line that it or its sort writes?
fn clause_writes_sort_domain_at(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    slot: u32,
    reads: &[Rc<NodeOccurrence>],
) -> bool {
    let mut tested = false;
    for read in reads {
        let at = domain_param_read_slot(kb, read)
            .map(|p| vec![p])
            .or_else(|| domain_type_read_type(kb, read).map(|(_, tau)| debruijn_vars(kb, tau.expect_term())));
        tested = tested || (at.is_some_and(|at| at == [slot]) && writes_a_test(kb, fd, rid, read));
    }
    let (Some(spec), Some(site)) = (kb.try_resolve_symbol(SORT_DOMAIN_SPEC), kb.rule_body_nodes(rid).first().cloned())
    else {
        return tested;
    };
    let at = Value::term(kb.alloc(Term::Var(Var::DeBruijn(slot))));
    let spec = kb.canonical_sort_sym(spec);
    tested || clause_holds_spec_at(kb, rid, spec, &at, &site)
}

/// WI-20261216-N0XG2 (kernel-language §5.3, 060.1 §8.20) — what of clause `rid` a citation leaves
/// at every instance, where the clause reads the `SortDomain` of its frame slot `p`: a type
/// parameter its head declares, which the citation's bracket writes, or a variable of its
/// columns' bounds (`?e` in `?r: Result[T = String, E = ?e]`), which no bracket names.
pub(super) fn every_instance_slot(kb: &mut KnowledgeBase, rid: RuleId, p: u32) -> EveryInstanceOf {
    if let Some(&(param, _)) = kb.rule_type_params(rid).iter().find(|(_, slot)| *slot == p) {
        return EveryInstanceOf::Param(param);
    }
    // A frame slot past the clause's named variables has no source name.
    let name_at = |kb: &KnowledgeBase, d: u32| {
        let globals = kb.rule_globals(rid);
        globals.len().checked_sub(1 + d as usize).map(|i| globals[i].name())
    };
    let Some(var) = name_at(kb, p) else {
        return EveryInstanceOf::Unnamed;
    };
    // A slot 077 S3.2 made a parameter has the slot's name: it is the column's `x.T`.
    for (d, bound) in kb.rule_type_bounds(rid).to_vec() {
        let Some(column) = name_at(kb, d) else { continue };
        for key in bound.named_keys(kb) {
            let Some(child) = named_child_value(kb, &bound, key) else { continue };
            let at_p = crate::kb::node_occurrence::value_to_term(kb, &child)
                .is_ok_and(|t| matches!(kb.get_term(t), Term::Var(Var::DeBruijn(q)) if *q == p));
            if at_p && kb.local_name_of(key) == kb.local_name_of(var) {
                return EveryInstanceOf::Projection { column, slot: key };
            }
        }
    }
    EveryInstanceOf::Var(var)
}

/// What a citation is at every instance of ([`every_instance_refusal_text`]).
#[derive(Debug, Clone)]
pub(crate) enum EveryInstanceOf {
    /// A type parameter the cited clause's head declares (`rule pairU[A](…)`).
    Param(Symbol),
    /// A variable of the cited clause's column bounds, by its source name.
    Var(Symbol),
    /// A slot of a column's bound that proposal 077 S3.2 made a parameter (`x.T` of `?x: List`).
    Projection { column: Symbol, slot: Symbol },
    /// A type the cited clause reads the `SortDomain` of, which the citation leaves a part of
    /// open, shown.
    Type(String),
    /// A type variable of the cited clause's frame no source name is written for.
    Unnamed,
}

/// WI-20261216-N0XG2 (kernel-language §5.3, 060.1 §8.20) — why a citation of `relation` is refused
/// whose argument is at every instance of `open`, a type the cited clause reads the `SortDomain`
/// of: the argument holds no value of it, so nothing names it and no dictionary is built for it.
/// The repair is what fixes it there: the bracket for a declared parameter; else a type for the
/// argument — a `let` that writes it in an operation's body, a variable the clause's head types
/// in a rule's — or the type written in the relation's head. It used to pass an absence, refused
/// only where a column's fill read it (proposal 077 S3.3).
pub(super) fn every_instance_refusal_text(
    kb: &KnowledgeBase,
    relation: Symbol,
    open: &EveryInstanceOf,
    in_operation: bool,
) -> String {
    let rel = short_name_of(kb.qualified_name_of(relation));
    let (what, repair) = match open {
        EveryInstanceOf::Param(param) => {
            let param = kb.local_name_of(*param);
            (
                format!("`{rel}`'s type parameter `{param}`"),
                format!("write it in the bracket, `{rel}[{param} = …](…)`"),
            )
        }
        EveryInstanceOf::Var(var) => (format!("`{rel}`'s `?{}`", kb.local_name_of(*var)), String::new()),
        EveryInstanceOf::Projection { column, slot } => (
            format!("`{rel}`'s `{}.{}`", kb.local_name_of(*column), kb.local_name_of(*slot)),
            String::new(),
        ),
        EveryInstanceOf::Type(shown) => (format!("a part of `{shown}`, which `{rel}` reads"), String::new()),
        EveryInstanceOf::Unnamed => (format!("a type variable `{rel}`'s columns read"), String::new()),
    };
    let repair = if !repair.is_empty() {
        repair
    } else if in_operation {
        format!("give the argument a type, with a `let` that writes it, or write the type in `{rel}`'s head")
    } else {
        format!(
            "give the argument a type, through a variable the clause's head types, or write the type \
             in `{rel}`'s head"
        )
    };
    format!(
        "the argument is at every instance of {what} — `ok(value: \"s\")` is a `Result` of every \
         error type, `[]` a list of every element type — so it holds no value of that type, and no \
         `SortDomain` can be passed for it. A relation reads no type off a value (proposal 060.1 \
         §9): {repair}"
    )
}

/// Proposal 077 S3.3 — the dictionary variable clause `caller` holds of `SortDomain` at its type
/// variable `at`, a type its typing stamped on a body leaf: its parameter read there
/// ([`domain_param_read_slot`]), else its guard `SortDomain[T = X]` at it. `None` where `at` is
/// no variable of the caller's it holds one at.
///
/// Proposal 077.1 — as the evidence of `want`'s spec: a `SortDomain` the caller holds brings the
/// `SortDomainFill`, and not the other way.
fn callers_own_domain(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    caller: RuleId,
    at: &Value,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<Rc<NodeOccurrence>> {
    let (out, of) = callers_own_domain_slot(kb, fd, caller, at, want)?;
    let site = Rc::clone(kb.rule_body_nodes(caller).first()?);
    let out = NodeOccurrence::new_expr(Expr::Var(Var::DeBruijn(out)), site.span, site.owner);
    domain_evidence_node(kb, out, of, want)
}

/// [`callers_own_domain`] as the variable's frame slot, and the spec it is read of.
fn callers_own_domain_slot(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    caller: RuleId,
    at: &Value,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<(u32, crate::kb::fill_derive::DomainMember)> {
    use crate::kb::fill_derive::DomainMember;
    let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(caller).to_vec();
    // Each read of the caller's `SortDomain` at one of its variables, by the variable's slot: the
    // parameter reads first, which a guard at the same variable duplicates.
    let mut held: Vec<(u32, u32, DomainMember)> = Vec::new();
    let mut guards: Vec<(u32, u32, DomainMember)> = Vec::new();
    for read in clause_requirement_reads(kb, fd, &body) {
        let Some(Expr::Var(Var::DeBruijn(out))) = requirement_read_out(kb, fd, &read).and_then(|o| o.as_expr()) else {
            continue;
        };
        let out = *out;
        if let Some(p) = domain_param_read_slot(kb, &read) {
            held.push((p, out, domain_param_read_member(kb, &read)));
        } else if let Some((spec, carrier, instance)) = guard_read_parts(kb, &read) {
            if let Some(of) = DomainMember::of_spec(kb, spec) {
                if debruijn_vars(kb, instance.expect_term()) == [carrier] {
                    guards.push((carrier, out, of));
                }
            }
        } else if let Some((spec, tau)) = domain_type_read_type(kb, &read) {
            // 077 S3b.6b+ — the clause's implicit read at a variable (`add_domain_type_read`).
            if let ViewHead::Var(Var::DeBruijn(slot)) = tau.head(kb) {
                guards.push((slot, out, domain_read_member(kb, spec)));
            }
        }
    }
    held.extend(guards);
    // A `SortDomainFill` alone is nothing where `SortDomain` is wanted.
    held.retain(|&(_, _, of)| of == want || of == DomainMember::Check);
    if held.is_empty() {
        return None;
    }
    let slots: Vec<u32> = held.iter().map(|(s, _, _)| *s).collect();
    let slot = caller_slot_at(kb, caller, at, &slots)?;
    best_domain_evidence(held.into_iter().filter(|(s, _, _)| *s == slot).map(|(_, out, of)| (of, out)), want)
}

/// Proposal 077 S3.3 (060.1 §8.20) — does goal `site` fix `callee_clause`'s type variable `p` by
/// arguments at EVERY instance of it? At each column whose bound names `p`, a construction that
/// holds no variable and no call, whose type ([`construction_type_at_goal`]) leaves `p` open: `[]`
/// at `List[T = ?]`, `ok(value: "s")` at `Result[T = String, E = ?]` for `E`. Such an argument
/// fixes the variable as an operation call's does, and holds nothing of its type.
///
/// `false` where a column the variable is in has no argument, one holding a variable, one whose
/// type puts `p` at a type (`ok(value: red)` for `T`, which holds a `Colour`), or one whose type
/// is not known here — a value a goal built at run time splices in, which nothing at the goal
/// types. A shape alone cannot say: `ok(value: red)` holds no variable and is at `T = Colour`.
fn fixed_at_every_instance(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    p: u32,
) -> bool {
    let Some(Expr::Apply {
        pos_args: goal_pos,
        named_args: goal_named,
        ..
    }) = site.as_expr()
    else {
        return false;
    };
    let name = kb.intern("every_instance");
    let fresh = kb.fresh_rule_frame(callee_clause, name);
    let slots = rule_head_var_slots(kb, callee_clause);
    let mut any = false;
    for (column, bound) in kb.rule_type_bounds(callee_clause).to_vec() {
        if !kb.mentions_var(&bound, &|v| v == Var::DeBruijn(p)) {
            continue;
        }
        let Some((key, _, _)) = slots.iter().find(|(_, _, d)| *d == column) else {
            return false;
        };
        let arg = goal_arg_by_key(kb, goal_pos, goal_named, *key);
        let Some(arg) = arg else {
            return false;
        };
        let mut holds_a_variable = false;
        for_each_var_leaf(arg, &mut |_, _| holds_a_variable = true);
        if holds_a_variable || holds_an_operation_call(kb, arg) {
            return false;
        }
        let Some(arg_ty) = construction_type_at_goal(kb, arg) else {
            return false;
        };
        let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, &bound, &fresh);
        let mut pins = Substitution::new();
        if !pin_type_vars(kb, &mut pins, &arg_ty, &opened) {
            return false;
        }
        let at = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(fresh[p as usize])));
        let open = matches!(at.head(kb), ViewHead::Var(_))
            || matches!(extract_type(kb, &at), TypeExtractor::TypeVar(_));
        if !open {
            return false;
        }
        any = true;
    }
    any
}

/// The type the type variable at frame slot `carrier` of `callee_clause` — its guard's carrier
/// or an element — stands at in the goal `site`: the callee column whose bound names it, met
/// with the type of the goal's argument there ([`goal_arg_type`]; a construction's at what its
/// fields write, [`construction_type_at_goal`]). `None` where no column says.
fn guard_carrier_at_goal(
    kb: &mut KnowledgeBase,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    carrier: u32,
) -> Option<Value> {
    let Some(Expr::Apply {
        pos_args: goal_pos,
        named_args: goal_named,
        ..
    }) = site.as_expr()
    else {
        return None;
    };
    let name = kb.intern("declared_route");
    let fresh = kb.fresh_rule_frame(callee_clause, name);
    let slots = rule_head_var_slots(kb, callee_clause);
    // A column whose argument is an untyped variable puts the carrier at a variable, or at its
    // placeholder (`TypeVar(?logical_var)`), which fixes nothing: another column's type is read
    // first (`related(?x, 3)` is at `Int64`, as `related(3, ?x)` is).
    let mut placeholder = None;
    for (column, bound) in kb.rule_type_bounds(callee_clause).to_vec() {
        if !kb.mentions_var(&bound, &|v| v == Var::DeBruijn(carrier)) {
            continue;
        }
        let Some((key, _, _)) = slots.iter().find(|(_, _, d)| *d == column) else {
            continue;
        };
        let arg = goal_arg_by_key(kb, goal_pos, goal_named, *key);
        // A construction is at what its fields write even where that leaves a parameter open, as
        // `[]` is at `List[T = ?]`: `ok(value: 5)` is at `Result[T = Int64, E = ?]`, so it puts
        // `T` at `Int64`, and `E` at the placeholder below. Read through `goal_arg_type` alone,
        // which takes a construction only where its type is whole, it put `T` at nothing, and a
        // guard or a column's `SortDomain` there went unrouted (077 S3.3).
        let Some(arg_ty) = arg.and_then(|a| construction_type_at_goal(kb, a).or_else(|| goal_arg_type(kb, a))) else {
            continue;
        };
        let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, &bound, &fresh);
        let mut pins = Substitution::new();
        if !pin_type_vars(kb, &mut pins, &arg_ty, &opened) {
            continue;
        }
        let x = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(fresh[carrier as usize])));
        if !matches!(&x, Value::Var(Var::Global(v)) if *v == fresh[carrier as usize]) {
            if matches!(x.head(kb), ViewHead::Var(_)) || type_mentions_type_var(kb, &x) {
                placeholder.get_or_insert(x);
                continue;
            }
            return Some(x);
        }
    }
    placeholder.or_else(|| sort_param_at_goal(kb, site, callee_clause, carrier))
}

/// 077 S3b.6b++ — the type goal `site` puts `callee_clause`'s frame slot `p` at, where `p` stands
/// for a parameter of the callee's sort that no column carries (the read a spec goal at the
/// parameter takes, `lower_own_parameter_spec_goals`): what the goal's bracket writes for it
/// (`States[T = Int64].has(?d)` puts it at `Int64`), or, with no bracket, the parameter itself —
/// a goal with no bracket on its own sort stands at the clause's own parameters, as an implicit
/// `SortDomain` read's does ([`domain_type_at_goal`]). `None` where `p` stands for no parameter
/// of the callee's sort, and where the bracket writes nothing for it.
fn sort_param_at_goal(kb: &mut KnowledgeBase, site: &Rc<NodeOccurrence>, callee_clause: RuleId, p: u32) -> Option<Value> {
    let param = callee_sort_param_at(kb, callee_clause, p)?;
    if call_recv_type_of(site).is_none() {
        return type_param_global_var(kb, param).map(|g| Value::Var(Var::Global(g)));
    }
    let Some(Expr::Apply { functor, .. }) = site.as_expr() else {
        return None;
    };
    let params = goal_sort_param_values(kb, site, *functor).ok()?;
    cited_param_written(&params, param).map(|written| type_params_as_vars(kb, &written))
}

/// Does `ty` — a type the typing of clause `rid` gives a call's or goal's argument — name a
/// variable of the type of one of the clause's head columns? Such a type is one a caller can
/// fix, and a requirement at it is the clause's to declare; a type no head column reaches is
/// fixed by no caller, and a requirement at it is refused (proposal 073 §6.2). A type with no
/// variable in it reaches no head.
pub(super) fn type_reaches_the_head(kb: &mut KnowledgeBase, rid: RuleId, ty: &Value) -> bool {
    let vars = type_vars_of(kb, ty);
    if vars.is_empty() {
        return false;
    }
    let columns: Vec<u32> = rule_head_var_slots(kb, rid).iter().map(|(_, _, d)| *d).collect();
    clause_var_stamps(kb, rid)
        .into_iter()
        .filter(|(d, _)| columns.contains(d))
        .any(|(_, stamp)| kb.mentions_var(&stamp, &|v| vars.contains(&v)))
}

/// Is `ty` a type the clause has fixed: no variable, no wildcard and no unwritten slot in it?
pub(super) fn instance_is_concrete(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    instance_names_no_variable(kb, ty) && !leaves_a_slot_open(kb, ty)
}

/// Does `ty` name no variable and no wildcard? A slot it leaves unwritten is neither
/// (`Duo[A = Bool]`, `Duo`'s `B` unwritten).
pub(super) fn instance_names_no_variable(kb: &KnowledgeBase, ty: &Value) -> bool {
    fn names_a_variable<V: TermView>(kb: &KnowledgeBase, ty: &V) -> bool {
        if type_var_name_of_view(kb, ty).is_some() {
            return true;
        }
        match ty.head(kb) {
            ViewHead::Var(_) => true,
            ViewHead::Functor { pos_arity, .. } => view_any_child(kb, ty, pos_arity, |c| names_a_variable(kb, c)),
            _ => false,
        }
    }
    type_is_ground(kb, ty) && !names_a_variable(kb, ty)
}

/// The type of a rule-body goal's argument that is a construction (`pr(a: 4, b: 5)`, `[5]`),
/// at its arguments' types; `None` for any other argument, and for a construction whose fields
/// that does not fix. An entity's is left open where nothing in it writes a parameter — a named
/// requirement slot (`Pair2[…, O = ?]`) — for the column it meets to say ([`goal_arg_type`]
/// requires it concrete).
pub(super) fn construction_type_at_goal(kb: &mut KnowledgeBase, arg: &Rc<NodeOccurrence>) -> Option<Value> {
    match arg.as_expr() {
        Some(Expr::Constructor { .. } | Expr::Apply { .. }) if !holds_an_operation_call(kb, arg) => {
            entity_construction_type(kb, arg)
        }
        Some(Expr::ListLit(_) | Expr::SetLit(_)) => goal_arg_type(kb, arg),
        Some(Expr::Ref(ctor)) if kb.entity_field_types(*ctor).is_some_and(|f| f.is_empty()) => goal_arg_type(kb, arg),
        _ => None,
    }
}

/// The type of `arg`, a construction of an entity, at its fields' types ([`goal_arg_type`]), each
/// concrete; the parameters no field fixes left open. `None` for any other argument, and where a
/// field's type is not concrete.
fn entity_construction_type(kb: &mut KnowledgeBase, arg: &Rc<NodeOccurrence>) -> Option<Value> {
    let Some(
        Expr::Constructor {
            name: functor,
            pos_args,
            named_args,
            ..
        }
        | Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        },
    ) = arg.as_expr()
    else {
        return None;
    };
    kb.entity_field_types(*functor)?;
    let pos: Vec<Value> = pos_args.iter().map(|a| goal_arg_type(kb, a)).collect::<Option<_>>()?;
    let named: Vec<(Symbol, Value)> = named_args
        .iter()
        .map(|(k, a)| Some((*k, goal_arg_type(kb, a)?)))
        .collect::<Option<_>>()?;
    if pos.iter().chain(named.iter().map(|(_, t)| t)).any(|t| !instance_is_concrete(kb, t)) {
        return None;
    }
    Some(constructor_value_type(kb, *functor, &pos, &named))
}

/// The type of a rule-body goal's argument: a variable's, as the clause's typing stamps it (a
/// fresh variable where it stamps none: a type the clause has not fixed), a literal's, and a
/// constructor's at its arguments' types. `None` for a constructor whose type the value typer
/// reads with a wildcard: it cannot tell a variable of the clause there from any other type.
pub(super) fn goal_arg_type(kb: &mut KnowledgeBase, arg: &Rc<NodeOccurrence>) -> Option<Value> {
    // A ground construction is at the type its value carries — `[5]`, a `cons` over `nil`,
    // whose `nil` alone leaves the element open.
    let construction = match arg.as_expr() {
        Some(Expr::Constructor { .. } | Expr::ListLit(_) | Expr::SetLit(_)) => true,
        Some(Expr::Apply { functor, .. }) => kb.entity_field_types(*functor).is_some(),
        _ => false,
    };
    // Not one holding a call: the value's type reads an unreduced call as its functor
    // (`some(Set.insert(…))` at `Option[T = Set.insert]`).
    if construction && !holds_an_operation_call(kb, arg) {
        let carried = value_type_term(kb, &Substitution::new(), &Value::Node(Rc::clone(arg)));
        // A collection literal is at its carried type even where that leaves the element open
        // (`[]` at `List[T = ?]`): the type a requirement at it is open at.
        if instance_is_concrete(kb, &carried)
            || matches!(arg.as_expr(), Some(Expr::ListLit(_) | Expr::SetLit(_)))
        {
            return Some(carried);
        }
    }
    match arg.as_expr() {
        Some(Expr::Const(lit)) => Some(literal_sort(kb, lit)),
        Some(Expr::Constructor { name: functor, .. } | Expr::Apply { functor, .. })
            if kb.entity_field_types(*functor).is_some() =>
        {
            let ty = entity_construction_type(kb, arg)?;
            instance_is_concrete(kb, &ty).then_some(ty)
        }
        // A constructor written with no field, `rod()`, is its bare name.
        // Its type even where it leaves a parameter open (`nil` at `List[T = ?]`): the type a
        // requirement at it is open at, which no caller fixes.
        Some(Expr::Ref(ctor)) if kb.entity_field_types(*ctor).is_some_and(|f| f.is_empty()) => {
            Some(constructor_value_type(kb, *ctor, &[], &[]))
        }
        _ => Some(arg.inferred_type().unwrap_or_else(|| {
            let name = kb.intern("goal_arg");
            Value::Var(Var::Global(kb.fresh_var(name)))
        })),
    }
}

/// 060.1 §1 — A GOAL AT THE CALLER'S INSTANCE PASSES THE CALLER'S REQUIREMENT: where the
/// callee's `read` is a guard its clause declares (`rule oddS[E](?l: List[T = E]) :- WeakOrd[T
/// = E], …`) and the goal `site` writes it at a type parameter of the caller's clause `rid`
/// that the caller's own guard states the same requirement at, the dictionary of the
/// caller's guard read, `out` of its read. So `oddS(?t)` in `evenS[E](?l: List[T = E]) :-
/// WeakOrd[T = E], ?l <=> cons(?h, ?t), …`, `?t` a `List[T = E]`, hands `oddS` what `evenS`
/// holds, at every turn of the recursion, and a citation's bracket on `outer[A]` reaches the
/// `cmp[A]` its body calls.
///
/// `at` is the type the guard's carrier stands at in the goal ([`guard_carrier_at_goal`]).
/// `None` where it is another type than a parameter of the caller (a concrete one, `cmp(1, 2,
/// ?c)`, or a larger one, `List[T = E]`), or where the caller declares no guard of the spec
/// there.
fn declared_route(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    spec: Symbol,
    carrier: u32,
    elements: &[(u32, u32)],
    instance: &Value,
    at: &Value,
    tie: &mut Option<(Symbol, Symbol)>,
) -> Option<Rc<NodeOccurrence>> {
    // The caller's parameter the carrier stands at, as its frame numbers it.
    let caller_carrier = caller_param_at(kb, rid, at)?;
    let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let held: Vec<(Rc<NodeOccurrence>, Option<Symbol>)> = clause_requirement_reads(kb, fd, &body)
        .into_iter()
        .filter_map(|own| {
            let (own_spec, own_carrier, own_instance) = guard_read_parts(kb, &own)?;
            if own_carrier != caller_carrier
                || !same_sort_canonical(kb, own_spec, spec)
                || !same_instance_at_the_goal(kb, instance, carrier, &own_instance, own_carrier, elements)
            {
                return None;
            }
            let out = Rc::clone(requirement_read_out(kb, fd, &own)?);
            let name = match out.as_expr() {
                Some(Expr::Var(Var::DeBruijn(d))) => kb
                    .rule_provider_requirements(rid)
                    .iter()
                    .find(|r| r.dictionary == *d)
                    .and_then(|r| r.name),
                _ => None,
            };
            Some((out, name))
        })
        .collect();
    // Two of the caller's requirements under two names hold it: two dictionaries, and the goal
    // says which of neither (§8.6), as a citation two named requirements answer is refused.
    if let [(_, Some(first)), (_, Some(second)), ..] = held.as_slice() {
        *tie = Some((*first, *second));
        return None;
    }
    held.into_iter().next().map(|(out, _)| out)
}

/// The type the clause's typing stamped on each of `rid`'s variables, read off its first
/// leaf in the body, by De Bruijn index.
pub(super) fn clause_var_stamps(kb: &KnowledgeBase, rid: RuleId) -> Vec<(u32, Value)> {
    let mut stamps: Vec<(u32, Value)> = Vec::new();
    for g in kb.rule_body_nodes(rid) {
        for_each_var_leaf(g, &mut |var, leaf| {
            let Var::DeBruijn(d) = var else { return };
            if stamps.iter().any(|(seen, _)| *seen == d) {
                return;
            }
            if let Some(ty) = leaf.inferred_type() {
                stamps.push((d, ty));
            }
        });
    }
    stamps
}

/// The type parameter of clause `rid` that `at` — a type its typing stamped on a body leaf —
/// is, by its frame slot: each bound of the clause's head columns is met with the stamp on its
/// column's variable, which is how the typing's variable for a parameter is told. `None` for
/// any other type.
pub(super) fn caller_param_at(kb: &mut KnowledgeBase, rid: RuleId, at: &Value) -> Option<u32> {
    let params: Vec<u32> = kb.rule_type_params(rid).iter().map(|(_, d)| *d).collect();
    caller_slot_at(kb, rid, at, &params)
}

/// The frame slot among `params` of clause `rid` that `at` — a type its typing stamped on a
/// body leaf — is, read as [`caller_param_at`] reads a declared type parameter.
///
/// A PARAMETER OF THE SORT the clause is written in is read off the frame: the typing names it by
/// its canonical variable, and the frame holds that variable at the parameter's slot
/// ([`sort_param_slots`]). Not off a stamp, as a declared parameter is: a stamp is on the first
/// leaf of a column's variable in the body, and a column the body never uses has none. So in
/// `sort Fwd` with `A`, `rule goOther(?a: A, ?t) :- vals(?t, ?x), Wrap[T = A].el(?x)` holds
/// `A`'s `SortDomain` at `?a`'s read and passes it to `el` (kernel-language §5.3, "A rule holds
/// the `SortDomain` of each type variable its typed columns name"), where it was refused for a
/// column of `goOther` at `A` it said was not there (proposal 077 S3b.6b+).
///
/// So is a type parameter the clause's HEAD introduces, where a goal's bracket names it: the
/// bracket writes the frame's own variable for it. So `rule goH[B](?b: B, ?t) :- vals(?t, ?x),
/// el2[T = B](?x)` holds `B`'s `SortDomain` at `?b`'s read and passes it to `el2`, where it was
/// refused, "a type nothing in it fixes", for `?b`, which the body never uses, has no stamp
/// (077 S3b, `d29`). A typing's variable for the parameter is still told by a stamp, below.
pub(super) fn caller_slot_at(kb: &mut KnowledgeBase, rid: RuleId, at: &Value, params: &[u32]) -> Option<u32> {
    let crate::kb::term_view::ViewHead::Var(target) = crate::kb::term_view::TermView::head(at, kb) else {
        return None;
    };
    if let Var::Global(v) = target {
        if let Some(slot) = frame_slot_of(kb.rule_globals(rid), v).filter(|slot| params.contains(slot)) {
            return Some(slot);
        }
    }
    let stamps = clause_var_stamps(kb, rid);
    let name = kb.intern("declared_route");
    let frame_len = (kb.rule_arity(rid) as usize).max(kb.rule_globals(rid).len());
    // One frame for every bound: each is pinned in a substitution of its own.
    let fresh: Vec<VarId> = (0..frame_len).map(|_| kb.fresh_var(name)).collect();
    for (column, bound) in kb.rule_type_bounds(rid).to_vec() {
        let Some((_, stamp)) = stamps.iter().find(|(d, _)| *d == column) else {
            continue;
        };
        let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, &bound, &fresh);
        let mut pins = Substitution::new();
        if !pin_type_vars(kb, &mut pins, stamp, &opened) {
            continue;
        }
        for &c in params {
            let x = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(fresh[c as usize])));
            if matches!(crate::kb::term_view::TermView::head(&x, kb), crate::kb::term_view::ViewHead::Var(v) if v == target) {
                return Some(c);
            }
        }
    }
    None
}

/// The De Bruijn index of frame global `var` among `globals`, a clause's frame: the position
/// counted from the frame's end ([`KnowledgeBase::extend_rule_frame_with_bounds`]).
pub(super) fn frame_slot_of(globals: &[VarId], var: VarId) -> Option<u32> {
    let position = globals.iter().position(|g| *g == var)?;
    Some((globals.len() - 1 - position) as u32)
}

/// The frame slots of clause `rid` that stand for parameters of the sort it is written in: the
/// clause variable a typed head at the parameter (`?x: T`) is bound to, or a `check` at it reads
/// its dictionary through (077 S3b step 2, `lower_parameter_domain_goal`). A parameter neither
/// names has none.
pub(super) fn sort_param_slots(kb: &KnowledgeBase, rid: RuleId) -> Vec<u32> {
    let globals = kb.rule_globals(rid);
    kb.type_param_syms_of(kb.rule_domain(rid))
        .iter()
        .filter_map(|&param| frame_slot_of(globals, type_param_global_var(kb, param)?))
        .collect()
}

/// Proposal 077 S3b.6b++ (kernel-language §5.3; decided with the user 2026-12-13, "Refuse it") — A
/// SPEC GOAL AT A PARAMETER OF THE CLAUSE'S OWN SORT: `WeakOrd[T = T]` in a rule of `sort
/// States[T]`. §5.3 says a rule of a sort holds the requirements its sort states. The parameter is
/// no type at run time, so the goal, searched for there, answered nothing (MEASURED:
/// `States[T = Int64].has(?d)` with `requires WeakOrd[T = T]`, `Silent[T = Int64].dom(?d)`), and a
/// goal its sort states nothing for loaded clean. Each is decided here:
///
/// - `SortDomain` at the parameter, or at a type built of it, holds by the domain the rule takes
///   with no line written ([`add_domain_type_read`]): `Silent[T = Int64].dom(?d)` gives 1.
/// - Another spec the sort states at the parameter holds by that requirement: the clause reads it
///   as it reads one it hands on to a goal ([`add_sort_requirement_read`]), and each citation fills
///   the read at the type it fixes: `States[T = Int64].has(?d)` gives 1.
/// - Where the sort states nothing there, the goal is refused, naming the two ways to write it.
///
/// A goal decided so becomes `true`: what it asks is the read's to answer, at the citation. Before
/// the sort's requirements are handed on ([`install_sort_requirement_reads`]), which then finds the
/// read such a goal takes.
///
/// IN A RULE OF A PROVISION'S `where` BLOCK the goal holds by the provision's conditions, which are in
/// scope there (kernel-language §8.7): a call reaches the rule only through the provider, and the
/// provider is built only where they hold. `SortDomain` is read from the condition
/// (`block_members::route_member_reads`, which refuses it where the provision writes none); another
/// spec is asked of the conditions here ([`provision_condition_states`]). MEASURED 2027-01-01 with
/// such a rule left out: `rule fill(lbox(?v)) :- SortDomain[E], SortDomainFill[E].fill(?v)` in a
/// block loaded, with the condition and without it, and gave no value.
fn lower_own_parameter_spec_goals(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) {
    let pass = kb.register_pass(SORT_REQUIREMENT_READ_PASS);
    for rid in kb.live_rule_ids() {
        if kb.is_fact(rid)
            || kb.has_equational_head(rid)
            || rule_body_is_typed_once(kb, rid)
            || kb.is_clause_of_a_refused_load(rid)
            || holds_goal_marker(kb, rid)
            || kb.type_param_syms_of(kb.rule_domain(rid)).is_empty()
        {
            continue;
        }
        let relation = match kb.rule_head_value(rid).clone() {
            Value::Term { id, .. } => kb.head_functor(id),
            _ => None,
        };
        let Some(relation) = relation else {
            continue;
        };
        let of_a_block = kb.is_clause_of_a_block(rid);
        let mut wraps: Vec<(Rc<NodeOccurrence>, Rc<NodeOccurrence>)> = Vec::new();
        for site in goal_sites(kb, rid) {
            let Some((spec, carrier, instance)) = own_parameter_spec_goal(kb, rid, &site) else {
                continue;
            };
            // Each parameter of the sort the goal names, in the clause's frame, where no column
            // or read put it there already: a citation fixes it there, by its bracket.
            for g in own_sort_param_vars_in(kb, rid, instance) {
                if frame_slot_of(kb.rule_globals(rid), g).is_none() {
                    kb.prepend_rule_frame_var(rid, g);
                }
            }
            let decided = match type_in_clause_frame(kb, rid, instance) {
                None => Err(format!(
                    "the goal holds a variable beside the sort's parameter, which no citation fixes: \
                     give the rule a type parameter of its own and the guard at it (`rule {}[B](?x: B, …) \
                     :- {}[…], …`)",
                    kb.local_name_of(relation),
                    kb.local_name_of(spec),
                )),
                Some(_) if is_domain_spec(kb, spec) => own_parameter_domain_goal(kb, rid, fd, pass, spec, instance),
                Some(framed) if of_a_block => {
                    provision_condition_states(kb, rid, relation, spec, framed).map(|()| Expr::Const(Literal::Bool(true)))
                }
                Some(framed) => own_parameter_requirement_read(kb, rid, fd, pass, relation, spec, carrier, framed)
                    .map(|()| Expr::Const(Literal::Bool(true))),
            };
            match decided {
                Ok(lowered) => wraps.push((
                    Rc::clone(&site),
                    NodeOccurrence::synthesized_expr(lowered, Rc::clone(&site), pass, site.owner),
                )),
                Err(why) => refused.push((
                    TypeError::Other {
                        site: TypeError::here(),
                        span: Some(site.span.span),
                        context: TypeErrorContext::rule(relation, RuleField::Body),
                        expected: format!(
                            "a requirement `{}` states{}, for the goal `{}` at its parameter",
                            kb.local_name_of(kb.rule_domain(rid)),
                            if of_a_block { ", or a condition of the block's provision" } else { "" },
                            type_display_name_value(kb, &Value::term(instance)),
                        ),
                        actual: why,
                    },
                    Some(site.span.source),
                )),
            }
        }
        if wraps.is_empty() {
            continue;
        }
        let body = sites_replaced(kb, kb.rule_body_nodes(rid), &wraps);
        kb.set_rule_body_nodes(rid, body);
    }
}

/// Does `goal`, a requirement at a parameter of its sort in rule `rid` of a provision's block, hold by
/// a condition of the provision, or by one that the sort writes ([`lower_own_parameter_spec_goals`])?
/// One holds it that asks the same spec at the same types, or a spec that requires it there.
fn provision_condition_states(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    relation: Symbol,
    spec: Symbol,
    goal: TermId,
) -> Result<(), String> {
    // The copy of a `fill` rule in a made `check` asks what that rule asks, which is judged there.
    if kb.written_check_copy_of(rid).is_some() {
        return Ok(());
    }
    if !matches!(sort_states_requirement(kb, rid, spec, &Value::term(goal)), SortStates::No) {
        return Ok(());
    }
    let written = framed_written(kb, rid, goal);
    let asked = type_params_as_vars(kb, &Value::term(written));
    let asked = named_bindings(kb, &asked);
    let provisions: Vec<(Symbol, Symbol)> =
        kb.rule_members_of_relation(relation).map(|((provider, of, _), _)| (provider.sym(), of)).collect();
    for &(provider, of) in &provisions {
        // A provision in more than one clause may have no block, which the loader refuses.
        let Ok((conditions, _)) = block_layout(kb, provider, of) else { return Ok(()) };
        for condition in conditions {
            let crate::kb::ProvisionCondition::Spec(condition) = condition else { continue };
            let Some(head) = spec_base_functor(kb, &condition) else { continue };
            let mut held = vec![condition.clone()];
            held.extend(requires_chain(kb, head).into_iter().map(|entry| {
                let at_condition = rewrite_type_leaves(kb, &entry.spec, &|kb, leaf| {
                    let name = ref_or_nullary_name_view(kb, leaf)?;
                    spec_binding_value(kb, &condition, kb.local_name_of(name))
                });
                at_condition.unwrap_or(entry.spec)
            }));
            for held in held {
                if !spec_base_functor(kb, &held).is_some_and(|s| same_sort_canonical(kb, s, spec)) {
                    continue;
                }
                let held = type_params_as_vars(kb, &held);
                let same = |(name, value): &(String, Value)| {
                    spec_binding_value(kb, &held, name).is_some_and(|v| views_structurally_equal(kb, &v, value))
                };
                if asked.iter().all(same) {
                    return Ok(());
                }
            }
        }
    }
    let goal = type_display_name_value(kb, &Value::term(written));
    let of = provisions.first().map_or("…", |&(_, of)| kb.local_name_of(of));
    Err(format!("the provision of `{of}` states none: write `:- {goal}` on the provision"))
}

/// `SortDomain[T = τ]`, `τ` the clause's own sort's parameter or a type built of it, lowered
/// ([`lower_own_parameter_spec_goals`]): the clause takes the domain of `τ` with no line written
/// ([`add_domain_type_read`]), and the goal asks whether what a citation passes there names a
/// domain, `__has_domain(?d)` ([`HAS_DOMAIN_GOAL`]) — so `Silent[T = Opaque].dom(?d)` answers
/// nothing, as `SortDomain[T = Opaque]` written there does.
fn own_parameter_domain_goal(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    pass: crate::kb::occurrence::PassId,
    // `SortDomain` or `SortDomainFill` (proposal 077.1): the read taken is of the one written.
    spec: Symbol,
    instance: TermId,
) -> Result<Expr, String> {
    let at = carrier_binding(kb, kb.canonical_sort_sym(spec), instance).expect("the goal binds the spec's carrier");
    let want = domain_read_member(kb, spec);
    add_domain_type_read(kb, rid, fd, pass, &Value::term(at), want);
    // The variable the read binds.
    let out = type_in_clause_frame(kb, rid, at).and_then(|tau| callers_domain_type_read_in_frame(kb, fd, rid, tau, want));
    let (Some(out), Some(has_domain)) = (out, kb.try_resolve_symbol(HAS_DOMAIN_GOAL)) else {
        unreachable!("the clause holds the read it took, and the kernel names `__has_domain`")
    };
    Ok(Expr::Apply {
        recv_type: None,
        functor: has_domain,
        pos_args: vec![out],
        named_args: Vec::new(),
        type_args: Vec::new(),
    })
}

/// A spec goal of clause `rid` at a parameter of its own sort ([`lower_own_parameter_spec_goals`]):
/// the spec, its carrier parameter, and the goal as an instance term. `None` for any other goal:
/// a call, a member goal (`Spec[…].m(…)`), a sort with no carrier, and a type application whose
/// carrier names no parameter of the clause's sort (`WeakOrd[T = Int64]` is searched for, and a
/// rule's own type parameter is its guard).
fn own_parameter_spec_goal(kb: &mut KnowledgeBase, rid: RuleId, site: &Rc<NodeOccurrence>) -> Option<(Symbol, Symbol, TermId)> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        type_args,
        recv_type: None,
        ..
    }) = site.as_expr()
    else {
        return None;
    };
    if !pos_args.is_empty() || !type_args.is_empty() || !kb.is_type_value_head(*functor) {
        return None;
    }
    let spec = kb.canonical_sort_sym(*functor);
    let carrier = spec_carrier_param_or_sole(kb, spec)?;
    let instance = crate::kb::node_occurrence::value_to_term(kb, &Value::Node(Rc::clone(site))).ok()?;
    let at = carrier_binding(kb, spec, instance)?;
    (!own_sort_param_vars_in(kb, rid, at).is_empty()).then_some((spec, carrier, instance))
}

/// A GOAL OF A RULE THAT A SPEC DECLARES, in a rule of a sort, at the sort's own parameter: the
/// variable that holds the dictionary it is answered through, and the read that gives it, where the
/// clause has none yet. A rule of a sort holds the requirements its sort states (kernel-language
/// §5.3), and in `sort Pick[T]` itself it is called at some `Pick`, as an operation of `Pick` is:
///
/// ```text
/// sort Pick[T]
///   rule pick(?x: T)
///   rule both(?x: T, ?y: T) :- Pick[T].pick(?x), Pick[T].pick(?y)
/// end
/// ```
///
/// `both` takes the dictionary of `Pick[T]`, which a citation passes at the type it fixes for `T`,
/// as it passes any requirement the clause hands on ([`add_sort_requirement_read`]). `bracket` is
/// the goal's type, written or given to it by [`member_goal_type`].
///
/// `None` for a goal at another type, for one whose sort states no such requirement, which is
/// refused as any goal that nothing reads is, and for `SortDomain` and `SortDomainFill`, which a
/// clause takes by a read of their own ([`domain_param_read`]). `Err`, saying why, where the sort
/// states two.
#[allow(clippy::type_complexity)]
pub(super) fn own_parameter_member_dictionary(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    member: Symbol,
    bracket: &Value,
    site: &Rc<NodeOccurrence>,
) -> Option<Result<(Symbol, Rc<NodeOccurrence>, Option<Rc<NodeOccurrence>>), String>> {
    let owner = rule_member_spec(kb, member)?;
    let instance = crate::kb::node_occurrence::value_to_term(kb, bracket).ok()?;
    let spec = kb.canonical_sort_sym(Value::term(instance).head(kb).functor_sym()?);
    if is_domain_spec(kb, spec) || !spec_reaches(kb, spec, owner) {
        return None;
    }
    // At the sort's parameter itself: a requirement's read is at no type built of one, and one at a
    // type parameter of the rule is a guard's.
    let at = carrier_binding(kb, spec, instance)?;
    let at_own = match kb.get_term(at) {
        Term::Var(Var::DeBruijn(slot)) => sort_param_slots(kb, rid).contains(slot),
        Term::Fn { .. } => false,
        _ => !own_sort_param_vars_in(kb, rid, at).is_empty(),
    };
    if !at_own {
        return None;
    }
    for g in own_sort_param_vars_in(kb, rid, instance) {
        if frame_slot_of(kb.rule_globals(rid), g).is_none() {
            kb.prepend_rule_frame_var(rid, g);
        }
    }
    let framed = type_in_clause_frame(kb, rid, instance)?;
    let sort = kb.local_name_of(kb.rule_domain(rid)).to_string();
    let stated = match sort_states_requirement(kb, rid, spec, &Value::term(framed)) {
        SortStates::Once(stated) => stated,
        SortStates::No => return None,
        SortStates::Twice(first, second) => {
            return Some(Err(format!(
                "`{sort}`'s requirements hold two under two names, `{}` and `{}`, and the goal names neither",
                kb.local_name_of(first),
                kb.local_name_of(second),
            )))
        }
        SortStates::TwoInstances(first, second) => {
            return Some(Err(format!("`{sort}` states two the goal fits, `{first}` and `{second}`")))
        }
    };
    let Term::Var(Var::DeBruijn(slot)) = *kb.get_term(carrier_binding(kb, spec, stated)?) else {
        return None;
    };
    let fd = find_dictionary_symbol(kb)?;
    let (dictionary, read) = sort_requirement_read_of(kb, rid, fd, spec, slot, stated, site);
    Some(Ok((spec, dictionary, read)))
}

/// THE TYPE OF A GOAL OF A RULE THAT A SPEC DECLARES, WHERE THE GOAL WRITES NONE: `Pick.pick(?x)` is
/// the goal at the one requirement of `Pick` that the clause has, so that the goal is held to it as
/// one that writes it is, and its value is typed at it.
///
/// - a requirement that the clause writes, `rule r[E](?x: E) :- Pick[E], Pick.pick(?x)`;
/// - with none of those, the spec's own parameters in a rule of the spec, and elsewhere the one
///   requirement of the clause's sort that holds the spec, `Pick[A]` of `sort W[A] requires
///   Pick[A]`.
///
/// `None` where there is none, or two: the passes that read such a goal refuse it and say so.
pub(super) fn member_goal_type(kb: &mut KnowledgeBase, rid: RuleId, member: Symbol) -> Option<TermId> {
    let owner = rule_member_spec(kb, member)?;
    if is_domain_spec(kb, owner) {
        return None;
    }
    let mut written: Vec<TermId> = Vec::new();
    for r in kb.rule_provider_requirements(rid).to_vec() {
        let spec = sort_functor_of_view(kb, &Value::term(r.instance)).map(|s| kb.canonical_sort_sym(s));
        if spec.is_some_and(|spec| spec_reaches(kb, spec, owner)) {
            written.push(r.instance);
        }
    }
    match written.as_slice() {
        [] => {}
        [one] => return Some(*one),
        _ => return None,
    }
    let site = Rc::clone(kb.rule_body_nodes(rid).first()?);
    if !matches!(held_member_part(kb, rid, owner, &site), HeldMember::None) {
        return None;
    }
    let sort = kb.rule_domain(rid);
    let at_own = |kb: &mut KnowledgeBase, param: Symbol| {
        type_param_global_var(kb, param).map(|v| kb.alloc(Term::Var(Var::Global(v))))
    };
    if same_sort_canonical(kb, sort, owner) {
        let params: Vec<Symbol> = kb.type_param_syms_of(sort).to_vec();
        let mut named = Vec::with_capacity(params.len());
        for p in params {
            named.push((p, at_own(kb, p)?));
        }
        return Some(instance_term(kb, owner, named));
    }
    match requirements_holding(kb, sort, owner).as_slice() {
        &[(spec, carrier, param)] => {
            let at = at_own(kb, param)?;
            Some(instance_term(kb, spec, vec![(carrier, at)]))
        }
        _ => None,
    }
}

/// The parameters of `sort` at which its requirements hold the spec `owner`, each once, with the
/// spec that holds it there and that spec's carrier parameter: `Pick` at `A` where `sort W[A]`
/// writes `requires Pick[A]`.
pub(super) fn requirements_holding(kb: &mut KnowledgeBase, sort: Symbol, owner: Symbol) -> Vec<(Symbol, Symbol, Symbol)> {
    let mut held: Vec<(Symbol, Symbol, Symbol)> = Vec::new();
    for entry in requires_chain(kb, sort) {
        let spec = kb.canonical_sort_sym(entry.required_sort);
        if is_domain_spec(kb, spec) || !spec_reaches(kb, spec, owner) {
            continue;
        }
        let Some(carrier) = spec_carrier_param_or_sole(kb, spec) else { continue };
        let param = spec_binding_value(kb, &entry.spec, kb.local_name_of(carrier)).and_then(|at| match at.head(kb) {
            ViewHead::Var(Var::Global(v)) => kb.type_param_of_canonical_var(v),
            _ => {
                let v = type_param_global_var(kb, ref_or_nullary_name_view(kb, &at)?)?;
                kb.type_param_of_canonical_var(v)
            }
        });
        let Some(param) = param.filter(|p| sort_encloses(kb, sort, *p)) else { continue };
        if !held.iter().any(|(_, _, at)| *at == param) {
            held.push((spec, carrier, param));
        }
    }
    held
}

/// The type `instance`, an application of `spec`, binds at `spec`'s carrier parameter.
fn carrier_binding(kb: &KnowledgeBase, spec: Symbol, instance: TermId) -> Option<TermId> {
    let carrier = spec_carrier_param_or_sole(kb, spec)?;
    let Term::Fn { named_args, .. } = kb.get_term(instance) else {
        return None;
    };
    named_args
        .iter()
        .find(|(key, _)| same_label(kb, *key, carrier))
        .map(|(_, at)| *at)
}

/// `framed`, a term in clause `rid`'s frame, with each frame slot that stands for a parameter of
/// the clause's sort written as the parameter's name again: the goal as its author wrote it, for a
/// refusal to quote.
fn framed_written(kb: &mut KnowledgeBase, rid: RuleId, framed: TermId) -> TermId {
    match kb.get_term(framed).clone() {
        Term::Var(Var::DeBruijn(slot)) => match callee_sort_param_at(kb, rid, slot) {
            Some(param) => kb.alloc(Term::Ref(param)),
            None => framed,
        },
        Term::Fn { .. } => kb.map_fn_children(framed, |kb, child| framed_written(kb, rid, child)),
        _ => framed,
    }
}

/// The canonical variables of the parameters of clause `rid`'s sort — its own, or an enclosing
/// sort's — that `ty` names, by variable or by name, each once, in the order met.
pub(super) fn own_sort_param_vars_in(kb: &KnowledgeBase, rid: RuleId, ty: TermId) -> Vec<VarId> {
    let domain = kb.rule_domain(rid);
    let mut found: Vec<VarId> = Vec::new();
    let mut stack = vec![ty];
    while let Some(t) = stack.pop() {
        let term = kb.get_term(t).clone();
        let var = match &term {
            Term::Var(Var::Global(g)) => Some(*g),
            Term::Ref(s) | Term::Ident(s) => type_param_global_var(kb, *s),
            _ => None,
        };
        if let Some(g) = var.filter(|g| {
            kb.type_param_of_canonical_var(*g)
                .is_some_and(|param| sort_encloses(kb, domain, param))
        }) {
            if !found.contains(&g) {
                found.push(g);
            }
            continue;
        }
        if let Term::Fn {
            pos_args, named_args, ..
        } = term
        {
            stack.extend(pos_args.iter().copied());
            stack.extend(named_args.iter().map(|(_, a)| *a));
        }
    }
    found
}

/// The read of the requirement of `spec` clause `rid`'s sort states at the goal's instance
/// `framed`, in the clause's frame ([`lower_own_parameter_spec_goals`]): taken as a requirement the
/// clause hands on to a goal is ([`add_sort_requirement_read`]), unless the clause reads it
/// already. Refused, saying why, where the sort states none there, states two, or the goal's
/// carrier is a type built of the parameter, which no requirement's read is at.
#[allow(clippy::too_many_arguments)]
fn own_parameter_requirement_read(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    pass: crate::kb::occurrence::PassId,
    relation: Symbol,
    spec: Symbol,
    carrier: Symbol,
    framed: TermId,
) -> Result<(), String> {
    let sort = kb.local_name_of(kb.rule_domain(rid)).to_string();
    let spec_name = kb.local_name_of(spec).to_string();
    let relation = kb.local_name_of(relation).to_string();
    let carrier_name = kb.local_name_of(carrier).to_string();
    let written = framed_written(kb, rid, framed);
    let goal = type_display_name_value(kb, &Value::term(written));
    let none = || {
        format!(
            "`{sort}` states none: write `requires {goal}` on the sort, or give the rule a type \
             parameter of its own and the guard at it (`rule {relation}[B](?x: B, …) :- \
             {spec_name}[{carrier_name} = B], …`)"
        )
    };
    let slot = match carrier_binding(kb, spec, framed).map(|at| kb.get_term(at).clone()) {
        Some(Term::Var(Var::DeBruijn(slot))) => slot,
        _ => return Err(none()),
    };
    match sort_states_requirement(kb, rid, spec, &Value::term(framed)) {
        SortStates::Once(stated) => {
            let at_goal = GuardAtGoal::stated_at(kb, slot, stated);
            if sort_requirement_read(kb, fd, rid, spec, &at_goal).is_none() {
                add_sort_requirement_read(kb, rid, fd, pass, &HandedOn { spec, at_goal });
            }
            Ok(())
        }
        SortStates::No => Err(none()),
        SortStates::Twice(first, second) => Err(format!(
            "`{sort}`'s requirements hold two under two names, `{}` and `{}`, and the goal names neither",
            kb.local_name_of(first),
            kb.local_name_of(second),
        )),
        SortStates::TwoInstances(first, second) => Err(format!(
            "`{sort}` states two the goal fits, `{first}` and `{second}`"
        )),
    }
}

/// `ty`, a type in clause `rid`'s frame, with each of its slots the variable the frame holds there
/// ([`frame_slot_of`] read backwards).
fn frame_slots_opened(kb: &mut KnowledgeBase, rid: RuleId, ty: &Value) -> Value {
    let by_slot: Vec<VarId> = kb.rule_globals(rid).iter().rev().copied().collect();
    crate::kb::node_occurrence::open_value_type(kb, ty, &by_slot).0
}

/// The read of the requirement of `spec` that clause `rid`'s sort states at `framed`, an instance in
/// the clause's frame, unless the clause reads it already. Was one taken?
pub(super) fn take_sort_requirement(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    pass: crate::kb::occurrence::PassId,
    spec: Symbol,
    framed: &Value,
) -> bool {
    let Some(at_goal) = sort_requirement_at_goal(kb, rid, spec, framed) else {
        return false;
    };
    if sort_requirement_read(kb, fd, rid, spec, &at_goal).is_some() {
        return false;
    }
    add_sort_requirement_read(kb, rid, fd, pass, &HandedOn { spec, at_goal });
    true
}

/// The requirement of `spec` that clause `rid`'s sort states at `framed`, as the guard that the
/// clause reads: `None` where the sort states none there, or two, or where it stands at no single
/// parameter of the sort (`requires Rank[Pack[T]]`), which no read is at.
fn sort_requirement_at_goal(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    spec: Symbol,
    framed: &Value,
) -> Option<GuardAtGoal> {
    let SortStates::Once(stated) = sort_states_requirement(kb, rid, spec, framed) else {
        return None;
    };
    match carrier_binding(kb, spec, stated).map(|at| kb.get_term(at).clone())? {
        Term::Var(Var::DeBruijn(slot)) => Some(GuardAtGoal::stated_at(kb, slot, stated)),
        _ => None,
    }
}

/// Can clause `rid` read the requirement of `spec` that its sort states at `framed`
/// ([`sort_requirement_at_goal`])?
pub(super) fn sort_requirement_is_readable(kb: &mut KnowledgeBase, rid: RuleId, spec: Symbol, framed: &Value) -> bool {
    sort_requirement_at_goal(kb, rid, spec, framed).is_some()
}

/// Proposal 077.1 §6 — a type `at` that a goal of clause `rid` passes for a type parameter, in the
/// clause's frame: each type variable of the clause's typing at the frame slot it stands for.
/// `None` where one stands for none, which the goal's routing says ([`unheld_at_goal`]).
fn passed_type_in_frame(kb: &mut KnowledgeBase, rid: RuleId, at: &Value) -> Option<TermId> {
    let mut params: Vec<u32> = kb.rule_type_params(rid).iter().map(|(_, d)| *d).collect();
    params.extend(sort_param_slots(kb, rid));
    let mut slots: Vec<(Var, u32)> = Vec::new();
    for v in type_vars_of(kb, at) {
        slots.push((v, caller_slot_at(kb, rid, &Value::Var(v), &params)?));
    }
    let framed = rewrite_type_leaves(kb, at, &|kb, leaf| match leaf.head(kb) {
        ViewHead::Var(v) => {
            let (_, slot) = slots.iter().find(|(of, _)| *of == v)?;
            Some(Value::term(kb.alloc(Term::Var(Var::DeBruijn(*slot)))))
        }
        _ => None,
    })
    .unwrap_or_else(|| at.clone());
    crate::kb::node_occurrence::value_to_term(kb, &framed).ok()
}

/// Proposal 077.1 §6 — why a goal of `caller` cannot pass the domain of the type `at`: a sort in it
/// requires what neither the provisions nor the caller provides. `taken` gets the requirements of
/// the caller's sort that it passes.
fn unmet_at_goal(
    kb: &mut KnowledgeBase,
    caller: Option<RuleId>,
    at: &Value,
    taken: &mut Vec<RequiresEntry>,
) -> Option<UnmetRequirement> {
    match caller {
        Some(rid) => {
            let framed = passed_type_in_frame(kb, rid, at)?;
            unmet_at_clause(kb, rid, framed, taken)
        }
        None => {
            let at = crate::kb::node_occurrence::value_to_term(kb, at).ok()?;
            unmet_at_closed(kb, at)
        }
    }
}

/// The refusal of a goal of `caller` that passes `at`, where [`unmet_at_goal`] finds one.
fn unmet_route(kb: &mut KnowledgeBase, caller: Option<RuleId>, at: &Value) -> Option<GuardRoute> {
    let unmet = unmet_at_goal(kb, caller, at, &mut Vec::new())?;
    let owes = caller.filter(|_| unmet.open).map(|rid| what_the_clause_owes(kb, rid, &unmet));
    let (expected, actual) = unmet_text(kb, &unmet, owes.as_deref());
    Some(GuardRoute::Unmet { expected, actual })
}

/// 060.1 §1, §8.2 — A REQUIREMENT THE CLAUSE'S SORT STATES, HANDED ON TO A GOAL. A rule of a
/// sort declares no requirement its sort states. Where a goal's callee guards one at the type the
/// goal puts at the sort's parameter — `rule viaH(?x: T, ?t) :- keep(?x, ?t)` in `sort Holder`
/// with `requires Marker[T = T]`, under `rule keep[A](?x: A, ?t) :- Marker[A], …` — the clause
/// reads the requirement as a guard of its own is read, and the goal passes that read
/// ([`declared_route`]). A citation fixing the sort's parameter fills it as it fills any guard
/// at a typed head: `Holder[T = Int64].viaH(1, ?t)` passes `Int64`'s `Marker`. A requirement the
/// sort states under a name is read under it, so a citation's bracket selects it by the name.
///
/// Before any goal is routed, so a read given here is in its clause's layout when the clause's
/// callers are routed; to a fixed point, since a clause given one is a callee whose callers in
/// the sort may take one in turn — a later round asks only the goals of a relation an earlier
/// one gave a read. A clause routed already is left as it is, unless a callee's layout has
/// changed under it, when it is routed again ([`route_rule_goal_requirements`]) and read here
/// first.
fn install_sort_requirement_reads(kb: &mut KnowledgeBase, fd: Symbol) {
    let pass = kb.register_pass(SORT_REQUIREMENT_READ_PASS);
    // The relations given a read in the round before; `None` in the first round, which asks
    // every goal.
    let mut grown: Option<HashSet<Symbol>> = None;
    loop {
        let mut grew: HashSet<Symbol> = HashSet::new();
        for rid in kb.live_rule_ids() {
            if kb.is_fact(rid)
                || kb.has_equational_head(rid)
                || rule_body_is_typed_once(kb, rid)
                || (holds_goal_marker(kb, rid) && !holds_stale_marker(kb, rid))
            {
                continue;
            }
            if grown.is_none() && take_reads_for_fact_keys(kb, fd, rid, pass) {
                if let Value::Term { id, .. } = kb.rule_head_value(rid).clone() {
                    grew.extend(kb.head_functor(id));
                }
            }
            for (site, callee) in cited_goals(kb, rid) {
                if grown.as_ref().is_some_and(|grown| !grown.contains(&callee)) {
                    continue;
                }
                for (crid, _) in requirement_read_counts(kb, callee) {
                    let reads = clause_requirement_reads(kb, fd, &kb.rule_body_nodes(crid).to_vec());
                    for read in reads {
                        // 077 S3b.6b+ — a `SortDomain` the goal needs that nothing the clause
                        // holds builds: the clause takes it, with no line written.
                        let needs = implicit_domain_needs(kb, fd, rid, &site, callee, crid, &read);
                        let added = match needs.is_empty() {
                            false => needs.iter().fold(false, |added, (need, want)| {
                                add_domain_type_read(kb, rid, fd, pass, need, *want) || added
                            }),
                            true => {
                                // 077 S3b.6b++ — a guard the callee reads at its sort's parameter
                                // with no column there, which the goal puts at this clause's own
                                // parameter: the clause takes the parameter into its frame, as an
                                // implicit `SortDomain` read takes it ([`add_domain_type_read`]).
                                take_guard_parameter_into_frame(kb, rid, &site, crid, &read);
                                // Read again for each: a read taken above may have put a
                                // parameter of the sort in the frame. A clause with none hands
                                // nothing on.
                                let slots = sort_param_slots(kb, rid);
                                match (!slots.is_empty())
                                    .then(|| handed_on_requirement(kb, fd, rid, &slots, &site, crid, &read))
                                    .flatten()
                                {
                                    Some(handed) => {
                                        add_sort_requirement_read(kb, rid, fd, pass, &handed);
                                        true
                                    }
                                    None => false,
                                }
                            }
                        };
                        // Proposal 077.1 §6 — the requirements of the clause's sort that a type
                        // it passes needs. Last: a read taken above may have put a parameter of
                        // the sort in the frame.
                        let mut taken = Vec::new();
                        if let Some(p) = domain_param_read_slot(kb, &read) {
                            if let StampedAt::At(at) = param_at_goal(kb, Some(rid), &site, crid, p) {
                                unmet_at_goal(kb, Some(rid), &at, &mut taken);
                            }
                        }
                        let added = take_requirements_of_the_sort(kb, rid, fd, pass, &taken) || added;
                        if added {
                            if let Value::Term { id, .. } = kb.rule_head_value(rid).clone() {
                                grew.extend(kb.head_functor(id));
                            }
                        }
                    }
                }
            }
        }
        if grew.is_empty() {
            break;
        }
        grown = Some(grew);
    }
}

/// Proposal 077.1 — a goal of clause `rid` over a parametrized relation's facts selects them by a
/// type, and each type parameter in it is named by its `SortDomain` ([`fact_key_in_run_terms`]).
/// Where the clause holds the parameter's `SortDomainFill` alone — its column is at `(A) -> Int64`,
/// a type that is not tested — the clause takes the `SortDomain` read with no line written: at a
/// type that provides none, a citation passes the type itself. MEASURED with the key read off the
/// `SortDomainFill`: over facts at `(Set[Int64]) -> Int64` and `(Set[String]) -> Int64`, `rule
/// go(?f: (A) -> Int64) :- FH[E = (A) -> Int64].fh(h: ?f)` answered both at `A = Set[Int64]`.
/// Where it holds neither the goal is refused ([`fact_goal_without_domain`]).
fn take_reads_for_fact_keys(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    pass: crate::kb::occurrence::PassId,
) -> bool {
    use crate::kb::fill_derive::DomainMember;
    let mut taken = false;
    let keys: Vec<TermId> = goal_sites(kb, rid).iter().filter_map(|site| site.fact_key()).collect();
    for key in keys {
        for v in type_vars_of(kb, &Value::term(key)) {
            let at = frame_slots_opened(kb, rid, &Value::Var(v));
            if callers_own_domain(kb, fd, rid, &at, DomainMember::Check).is_none()
                && callers_own_domain(kb, fd, rid, &at, DomainMember::Fill).is_some()
            {
                taken |= add_domain_type_read(kb, rid, fd, pass, &at, DomainMember::Check);
            }
        }
    }
    taken
}

/// Each goal of clause `rid` that cites a relation, with the relation: a goal as written, or the
/// goal a citation marker wraps.
fn cited_goals(kb: &KnowledgeBase, rid: RuleId) -> Vec<(Rc<NodeOccurrence>, Symbol)> {
    goal_sites(kb, rid)
        .into_iter()
        .filter_map(|site| match goal_marker(kb, &site) {
            Some(marker) => Some((Rc::clone(marker.goal), marker.relation)),
            None => relation_goal_callee(kb, &site).map(|callee| (site, callee)),
        })
        .collect()
}

/// Does a citation marker of `rid` hold another number of slots than its callee's layout has
/// positions now ([`Routing::has_stale_marker`], read without its memo, which a read added here
/// would leave behind)?
fn holds_stale_marker(kb: &KnowledgeBase, rid: RuleId) -> bool {
    goal_sites(kb, rid).iter().any(|n| {
        goal_marker(kb, n).is_some_and(|m| {
            let total: usize = requirement_read_counts(kb, m.relation).iter().map(|(_, c)| c).sum();
            m.slots.len() != total
        })
    })
}

/// The requirement of its sort that clause `rid` reads for goal `site` to pass `read`, a guard
/// of `callee_clause` or a read it takes for a call ([`install_sort_requirement_reads`]): the
/// requirement as the sort states it, in `rid`'s frame, where the sort states one that the read's
/// instance at the goal ([`guard_instance_at_goal`], [`call_read_at_goal`]) is
/// ([`sort_states_requirement`]) and the clause does not read it already.
fn handed_on_requirement(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    slots: &[u32],
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    read: &Rc<NodeOccurrence>,
) -> Option<HandedOn> {
    let (spec, at_goal) = match guard_read_parts(kb, read) {
        Some((spec, carrier, instance)) => (
            spec,
            guard_instance_at_goal(kb, rid, slots, site, callee_clause, carrier, instance.expect_term())?,
        ),
        None => call_read_at_goal(kb, rid, slots, site, callee_clause, read)?,
    };
    let SortStates::Once(stated) = sort_states_requirement(kb, rid, spec, &Value::term(at_goal.instance)) else {
        return None;
    };
    if sort_requirement_read(kb, fd, rid, spec, &at_goal).is_some() {
        return None;
    }
    Some(HandedOn {
        spec,
        at_goal: GuardAtGoal::stated_at(kb, at_goal.carrier, stated),
    })
}

/// 077 S3b.6b++ — where `read`, a guard read of `callee_clause`, is at a parameter of the callee's
/// sort no column carries, and goal `site` of clause `rid` puts it at a parameter of `rid`'s own
/// sort ([`sort_param_at_goal`]), that parameter's variable in `rid`'s frame, where nothing put it
/// there: so the clause can read the requirement its sort states there, for the goal
/// ([`handed_on_requirement`]). `inner(?d) :- has(?d)` in `sort States[T]` with `requires
/// WeakOrd[T = T]`, over `has(?d) :- WeakOrd[T = T], …`.
fn take_guard_parameter_into_frame(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    read: &Rc<NodeOccurrence>,
) {
    let Some((_, carrier, _)) = guard_read_parts(kb, read) else {
        return;
    };
    let at = sort_param_at_goal(kb, site, callee_clause, carrier);
    let Some(ViewHead::Var(Var::Global(g))) = at.as_ref().map(|at| at.head(kb)) else {
        return;
    };
    let ours = kb
        .type_param_of_canonical_var(g)
        .is_some_and(|param| sort_encloses(kb, kb.rule_domain(rid), param));
    if ours && frame_slot_of(kb.rule_globals(rid), g).is_none() {
        kb.prepend_rule_frame_var(rid, g);
    }
}

/// The dictionary variable of clause `rid`'s read of a requirement of `spec` that `need` — a
/// callee's read at the goal, in `rid`'s frame — is: one at `need`'s carrier that binds as `need`
/// does every parameter `need` writes ([`install_sort_requirement_reads`]). A parameter `need`
/// leaves unwritten the read may bind: the sort's requirement fixes what the callee leaves open.
fn sort_requirement_read(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    spec: Symbol,
    need: &GuardAtGoal,
) -> Option<Rc<NodeOccurrence>> {
    let wanted = named_bindings(kb, &Value::term(need.instance));
    clause_requirement_reads(kb, fd, &kb.rule_body_nodes(rid).to_vec())
        .into_iter()
        .find(|own| match guard_read_parts(kb, own) {
            Some((own_spec, own_carrier, own_instance)) => {
                own_carrier == need.carrier
                    && same_sort_canonical(kb, own_spec, spec)
                    && wanted.iter().all(|(name, value)| {
                        spec_binding_value(kb, &own_instance, name)
                            .is_some_and(|own| views_structurally_equal(kb, value, &own))
                    })
            }
            // The clause's read for a call of its own, where it is the requirement the sort
            // states at the same parameter: one dictionary, which a citation fills as the
            // sort's (`route_requirement_read`), and `need` asks of the sort's requirement.
            None => own_call_read_is_the_sorts(kb, rid, spec, need.carrier, own),
        })
        .and_then(|own| requirement_read_out(kb, fd, &own).cloned())
}

/// Is `read`, a read clause `rid` takes for a call, the requirement of `spec` its sort states
/// with the carrier at frame slot `carrier` ([`sorts_requirement_call_read_slot`])?
fn own_call_read_is_the_sorts(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    spec: Symbol,
    carrier: u32,
    read: &Rc<NodeOccurrence>,
) -> bool {
    let Some((own_spec, op, args)) = call_read_parts(kb, read) else {
        return false;
    };
    same_sort_canonical(kb, own_spec, spec)
        && sorts_requirement_call_read_slot(kb, rid, spec, op, args) == Some(carrier)
}

/// A read for a call of a spec's member — `find_dictionary(Marker, tag, ?#2, out: ?#4)` — as
/// its spec, the member and the call's arguments. `None` for a guard's read and a slot read.
fn call_read_parts<'a>(
    kb: &KnowledgeBase,
    read: &'a Rc<NodeOccurrence>,
) -> Option<(Symbol, Symbol, &'a [Rc<NodeOccurrence>])> {
    let Some(Expr::Apply {
        pos_args, named_args, ..
    }) = read.as_expr()
    else {
        return None;
    };
    if named_args.iter().any(|(k, _)| {
        let label = kb.local_name_of(*k);
        label == PROVIDER_CARRIER_TYPE_LABEL || label == REQUIREMENT_SLOT_LABEL
    }) {
        return None;
    }
    match (pos_args.first()?.as_expr(), pos_args.get(1)?.as_expr()) {
        (Some(Expr::Ref(spec)), Some(Expr::Ref(op))) => Some((*spec, *op, &pos_args[2..])),
        _ => None,
    }
}

/// `spec[carrier = ?#slot]`: the spec with its carrier parameter at frame slot `slot`, what a
/// read for a call at a receiver there needs.
pub(super) fn carrier_instance(kb: &mut KnowledgeBase, spec: Symbol, slot: u32) -> Option<TermId> {
    let carrier_key = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec))?;
    let at_carrier = kb.alloc(Term::Var(Var::DeBruijn(slot)));
    Some(kb.alloc(Term::Fn {
        functor: spec,
        pos_args: SmallVec::new(),
        named_args: SmallVec::from_slice(&[(carrier_key, at_carrier)]),
    }))
}

/// Each binding an instance writes, by its parameter's local name.
fn named_bindings(kb: &KnowledgeBase, instance: &Value) -> Vec<(String, Value)> {
    instance
        .named_keys(kb)
        .into_iter()
        .filter_map(|k| Some((kb.local_name_of(k).to_owned(), named_child_value(kb, instance, k)?)))
        .collect()
}

/// A guard's instance at a goal, in the citing clause's frame ([`guard_instance_at_goal`]): the
/// slots of its carrier and of each element the goal puts at a parameter of the clause's sort,
/// and the instance with each of them there and each element the goal fixes at a concrete type.
struct GuardAtGoal {
    carrier: u32,
    elements: Vec<u32>,
    instance: TermId,
}

impl GuardAtGoal {
    /// A requirement of the clause's sort, `stated`, as the guard it is read as with its carrier
    /// at frame slot `carrier`: every other De Bruijn index of the instance is an element.
    fn stated_at(kb: &KnowledgeBase, carrier: u32, stated: TermId) -> Self {
        let elements = debruijn_vars(kb, stated)
            .into_iter()
            .filter(|v| *v != carrier)
            .collect();
        GuardAtGoal {
            carrier,
            elements,
            instance: stated,
        }
    }
}

/// The instance `instance` of `callee_clause`'s guard at `carrier` stands at in goal `site` of
/// clause `rid`, written in `rid`'s frame: the carrier at the parameter of `rid`'s sort the goal
/// puts it at — one of `slots` — and each other variable of the instance at a parameter of the
/// sort or at the concrete type the goal puts it at. `None` where the goal puts one at another
/// type.
fn guard_instance_at_goal(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    slots: &[u32],
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    carrier: u32,
    instance: TermId,
) -> Option<GuardAtGoal> {
    if slots.is_empty() {
        return None;
    }
    let carrier_at = guard_carrier_at_goal(kb, site, callee_clause, carrier)?;
    let carrier_slot = caller_slot_at(kb, rid, &carrier_at, slots)?;
    let mut placed: Vec<(u32, TermId)> = vec![(carrier, kb.alloc(Term::Var(Var::DeBruijn(carrier_slot))))];
    let mut elements = Vec::new();
    for var in debruijn_vars(kb, instance) {
        if var == carrier {
            continue;
        }
        let at = guard_carrier_at_goal(kb, site, callee_clause, var)?;
        if let Some(slot) = caller_slot_at(kb, rid, &at, slots) {
            elements.push(slot);
            placed.push((var, kb.alloc(Term::Var(Var::DeBruijn(slot)))));
        } else if instance_is_concrete(kb, &at) {
            let ty = crate::kb::node_occurrence::value_to_term(kb, &at)
                .expect("a type the goal puts a guard's element at is a type, which has a term");
            placed.push((var, ty));
        } else {
            return None;
        }
    }
    Some(GuardAtGoal {
        carrier: carrier_slot,
        elements,
        instance: place_debruijn(kb, instance, &placed),
    })
}

/// A read `callee_clause` takes for a call of a spec's member — `find_dictionary(Marker, tag,
/// ?#2, out: ?#4)` for `Marker.tag(?x, ?t)` — at goal `site` of clause `rid`: the spec, and the
/// instance the read is at in `rid`'s frame, the spec with its carrier at the parameter of `rid`'s
/// sort — one of `slots` — the goal puts the call's receiver at. `None` for a guard's read, which
/// carries its instance ([`guard_instance_at_goal`]), a slot read and a `SortDomain` read, a
/// read whose receiver is no head column of the callee, and where the goal puts the receiver at
/// another type.
fn call_read_at_goal(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    slots: &[u32],
    site: &Rc<NodeOccurrence>,
    callee_clause: RuleId,
    read: &Rc<NodeOccurrence>,
) -> Option<(Symbol, GuardAtGoal)> {
    if slots.is_empty() {
        return None;
    }
    let (spec, op, args) = call_read_parts(kb, read)?;
    if is_domain_spec(kb, spec) {
        return None;
    }
    let info = crate::kb::op_info::lookup_operation_info(kb, op)?;
    let receiver = receiver_param_index(kb, &info.params, spec)?;
    let Some(Expr::Var(Var::DeBruijn(witness))) = args.get(receiver).and_then(|a| a.as_expr()) else {
        return None;
    };
    let witness = *witness;
    // The goal's argument at the callee's column the receiver is.
    let Some(Expr::Apply {
        pos_args: goal_pos,
        named_args: goal_named,
        ..
    }) = site.as_expr()
    else {
        return None;
    };
    let column = rule_head_var_slots(kb, callee_clause)
        .into_iter()
        .find(|(_, _, d)| *d == witness)
        .map(|(key, _, _)| key)?;
    let arg = goal_arg_by_key(kb, goal_pos, goal_named, column)
    .cloned()?;
    let at = goal_arg_type(kb, &arg)?;
    let carrier = caller_slot_at(kb, rid, &at, slots)?;
    let instance = carrier_instance(kb, spec, carrier)?;
    Some((
        spec,
        GuardAtGoal {
            carrier,
            elements: Vec::new(),
            instance,
        },
    ))
}

/// Is the read clause `rid` takes for a call of `op`, a member of `spec`, whose arguments are
/// `read_args` (the read's from its third on), the requirement `rid`'s sort states — the call's
/// receiver a head column typed at a parameter of the sort that the sort's requirement of `spec`
/// has as its carrier? `Conv.conv(?x, ?r)` with `?x: T` in `sort Two2` with `requires Conv[A = T,
/// B = U]` is (060.1 §8.2).
pub(super) fn call_read_is_the_sorts_requirement(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    spec: Symbol,
    op: Symbol,
    read_args: &[Rc<NodeOccurrence>],
) -> bool {
    sorts_requirement_call_read_slot(kb, rid, spec, op, read_args).is_some()
}

/// [`call_read_is_the_sorts_requirement`], answering the frame slot of the sort's parameter the
/// call's receiver is typed at.
fn sorts_requirement_call_read_slot(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    spec: Symbol,
    op: Symbol,
    read_args: &[Rc<NodeOccurrence>],
) -> Option<u32> {
    let slots = sort_param_slots(kb, rid);
    if slots.is_empty() {
        return None;
    }
    let receiver = crate::kb::op_info::lookup_operation_info(kb, op)
        .and_then(|info| receiver_param_index(kb, &info.params, spec))?;
    let Some(Expr::Var(Var::DeBruijn(witness))) = read_args.get(receiver).and_then(|a| a.as_expr()) else {
        return None;
    };
    let at_param = kb
        .rule_type_bounds(rid)
        .iter()
        .find(|(column, _)| column == witness)
        .and_then(|(_, bound)| match bound.head(kb) {
            ViewHead::Var(Var::DeBruijn(slot)) => Some(slot),
            _ => None,
        })
        .filter(|slot| slots.contains(slot));
    let slot = at_param?;
    let need = carrier_instance(kb, spec, slot)?;
    matches!(sort_states_requirement(kb, rid, spec, &Value::term(need)), SortStates::Once(_)).then_some(slot)
}

/// Is `read`, a read clause `rid` takes for a call, one a named requirement slot of a type its
/// typing gives a variable may state — the slot's spec the read's, its sort the head of the type
/// (`Box[T = t, O = o]` for `?p` beside `WeakOrd.compare(?x, ?y, ?c)` under `requires O:
/// WeakOrd[T]`)? The citation's reading ([`bracketed_goal_routes`]) decides whether one does.
fn read_off_a_named_slot(kb: &mut KnowledgeBase, rid: RuleId, read: &Rc<NodeOccurrence>) -> bool {
    let Some((spec, _, _)) = call_read_parts(kb, read) else {
        return false;
    };
    clause_var_stamps(kb, rid).into_iter().any(|(_, ty)| {
        let TypeExtractor::Parameterized { base, .. } = extract_type(kb, &ty) else {
            return false;
        };
        kb.named_requirement_slots(base)
            .iter()
            .any(|slot| slot.spec_base.is_some_and(|s| same_sort_canonical(kb, s, spec)))
    })
}

/// The requirement of its sort that `read`, a read clause `rid` takes for a call, is
/// ([`call_read_is_the_sorts_requirement`]): its spec, the frame slot of the sort's parameter the
/// call's receiver is typed at, and the requirement as the sort states it there, in `rid`'s frame.
fn sorts_call_read_instance(kb: &mut KnowledgeBase, rid: RuleId, read: &Rc<NodeOccurrence>) -> Option<(Symbol, u32, TermId)> {
    let (spec, op, args) = call_read_parts(kb, read)?;
    let args = args.to_vec();
    let slot = sorts_requirement_call_read_slot(kb, rid, spec, op, &args)?;
    let need = carrier_instance(kb, spec, slot)?;
    match sort_states_requirement(kb, rid, spec, &Value::term(need)) {
        SortStates::Once(stated) => Some((spec, slot, stated)),
        _ => None,
    }
}

/// The De Bruijn indices `term` names, each once, in the order met.
pub(super) fn debruijn_vars(kb: &KnowledgeBase, term: TermId) -> Vec<u32> {
    let mut out = Vec::new();
    add_debruijn_vars(kb, term, &mut out);
    out
}

/// [`debruijn_vars`] of `term` added to `out`, each index `out` does not hold yet.
pub(super) fn add_debruijn_vars(kb: &KnowledgeBase, term: TermId, out: &mut Vec<u32>) {
    match kb.get_term(term) {
        Term::Var(Var::DeBruijn(i)) => {
            if !out.contains(i) {
                out.push(*i);
            }
        }
        Term::Fn {
            pos_args,
            named_args,
            ..
        } => {
            for a in pos_args.iter().chain(named_args.iter().map(|(_, a)| a)) {
                add_debruijn_vars(kb, *a, out);
            }
        }
        _ => {}
    }
}

/// `term` with each De Bruijn index `from` of `placed` replaced by its term, all at once.
fn place_debruijn(kb: &mut KnowledgeBase, term: TermId, placed: &[(u32, TermId)]) -> TermId {
    match kb.get_term(term) {
        Term::Var(Var::DeBruijn(i)) => match placed.iter().find(|(from, _)| from == i) {
            Some((_, to)) => *to,
            None => term,
        },
        Term::Fn { .. } => kb.map_fn_children(term, |kb, child| place_debruijn(kb, child, placed)),
        _ => term,
    }
}

/// A requirement of its sort a clause reads for a goal ([`handed_on_requirement`]): its spec and
/// its instance at the goal.
struct HandedOn {
    spec: Symbol,
    at_goal: GuardAtGoal,
}

/// What the sort a clause is written in states of a requirement ([`sort_states_requirement`]).
pub(super) enum SortStates {
    /// Nothing at that instance.
    No,
    /// One requirement: its instance in the clause's frame, each of the sort's parameters at the
    /// clause variable standing for it, and as written where it has none.
    Once(TermId),
    /// Two, each under a name of its own: two dictionaries, and nothing says which.
    Twice(Symbol, Symbol),
    /// Two with no name, at two instances the goal's both fit: two dictionaries, as written.
    TwoInstances(String, String),
}

/// What the sort clause `rid` is written in states of the requirement `instance` of `spec`,
/// written in `rid`'s frame: the requirements of the sort's chain that bind as `instance` does
/// every parameter `instance` writes — a clause variable standing for the sort's parameter where
/// `instance` writes that variable — or, in a spec's own rule, the spec at its own parameters.
/// One `instance` leaves unwritten the sort may fix: a guard's omitted element restricts nothing,
/// and the read the clause takes is the sort's requirement as stated. Two such requirements
/// under two names are two (§8.6); one beside unnamed ones is that one.
pub(super) fn sort_states_requirement(kb: &mut KnowledgeBase, rid: RuleId, spec: Symbol, instance: &Value) -> SortStates {
    let written = named_bindings(kb, instance);
    let globals = kb.rule_globals(rid).to_vec();
    // The frame slot of the sort's parameter a binding names.
    let slot_of = |kb: &KnowledgeBase, binding: &Value| -> Option<u32> {
        let var = match binding.head(kb) {
            ViewHead::Var(Var::Global(v)) => v,
            _ => type_param_global_var(kb, ref_or_nullary_name_view(kb, binding)?)?,
        };
        frame_slot_of(&globals, var)
    };
    let domain = kb.rule_domain(rid);
    // A spec's own rule reads the spec at its own parameters (060.1 §3): each binding the
    // instance writes is the clause variable standing for the parameter of that name.
    if same_sort_canonical(kb, domain, spec) {
        let params: Vec<Symbol> = kb.type_param_syms_of(domain).to_vec();
        let own = written.iter().all(|(name, value)| {
            let ViewHead::Var(Var::DeBruijn(at)) = value.head(kb) else {
                return false;
            };
            params
                .iter()
                .find(|p| kb.local_name_of(**p) == name.as_str())
                .and_then(|p| frame_slot_of(&globals, type_param_global_var(kb, *p)?))
                == Some(at)
        });
        if !own {
            return SortStates::No;
        }
        let named: Vec<(Symbol, TermId)> = params
            .iter()
            .map(|&p| {
                let at = type_param_global_var(kb, p)
                    .and_then(|v| frame_slot_of(&globals, v))
                    .map(|slot| kb.alloc(Term::Var(Var::DeBruijn(slot))));
                (p, at.unwrap_or_else(|| kb.alloc(Term::Ref(p))))
            })
            .collect();
        return SortStates::Once(instance_term(kb, spec, named));
    }
    let at_instance = |kb: &KnowledgeBase, entry: &RequiresEntry| {
        same_sort_canonical(kb, entry.required_sort, spec)
            && written.iter().all(|(name, value)| {
                let Some(stated) = spec_binding_value(kb, &entry.spec, name) else {
                    return false;
                };
                match value.head(kb) {
                    ViewHead::Var(Var::DeBruijn(at)) => slot_of(kb, &stated) == Some(at),
                    _ => views_structurally_equal(kb, value, &stated),
                }
            })
    };
    let mut stated: Vec<RequiresEntry> = Vec::new();
    for entry in requires_chain(kb, domain) {
        let at_instance = at_instance(kb, &entry);
        let again = stated.iter().any(|e| {
            e.binder == entry.binder && (e.binder.is_some() || same_type_bindings(kb, spec, &e.spec, &entry.spec))
        });
        if at_instance && !again {
            stated.push(entry);
        }
    }
    let mut names = stated.iter().filter_map(|e| e.binder);
    if let (Some(first), Some(second)) = (names.next(), names.next()) {
        return SortStates::Twice(first, second);
    }
    // Two the sort states under two names that each HOLD the instance beneath them — `requires
    // A: Ord[T]` and `requires B: Ord[T]` both hold a `WeakOrd[T]` — are two dictionaries as well
    // (§5.2: "each covers it, or holds a dictionary that does"). The entries beneath them carry no
    // name, so the walk above took them for one (found by /code-review, 2026-12-17).
    let roots = requires_tree(kb, domain);
    let holders: Vec<&RequiresEntry> = roots
        .iter()
        .filter(|root| {
            root.entry.binder.is_some()
                && flatten_requires_tree(std::slice::from_ref(*root))
                    .iter()
                    .any(|e| at_instance(kb, e))
        })
        .map(|root| &root.entry)
        .collect();
    for (i, a) in holders.iter().enumerate() {
        for b in &holders[i + 1..] {
            if let (true, Some(first), Some(second)) = (named_apart_at_one_goal(kb, a, b), a.binder, b.binder) {
                return SortStates::Twice(first, second);
            }
        }
    }
    // One named beside unnamed ones is that one; the named one states it. Two unnamed at two
    // instances the goal's both fit are two requirements, and the goal says neither.
    let entry = match stated.iter().find(|e| e.binder.is_some()) {
        Some(named) => named.clone(),
        None => match stated.as_slice() {
            [] => return SortStates::No,
            [one] => one.clone(),
            [first, second, ..] => {
                return SortStates::TwoInstances(
                    render_requires_entry(kb, first),
                    render_requires_entry(kb, second),
                )
            }
        },
    };
    let entry = entry.spec;
    let params: Vec<Symbol> = kb.type_param_syms_of(kb.canonical_sort_sym(spec)).to_vec();
    let mut named: Vec<(Symbol, TermId)> = Vec::with_capacity(params.len());
    for p in params {
        let Some(binding) = spec_binding_value(kb, &entry, kb.local_name_of(p)) else {
            continue;
        };
        let term = crate::kb::node_occurrence::value_to_term(kb, &binding)
            .expect("a requirement's binding is a type, which has a term");
        named.push((p, place_sort_params(kb, &globals, term)));
    }
    SortStates::Once(instance_term(kb, spec, named))
}

/// Do two requirements of `spec` bind each of its type parameters alike — one instance, whatever
/// members each binds?
fn same_type_bindings(kb: &KnowledgeBase, spec: Symbol, a: &Value, b: &Value) -> bool {
    kb.type_param_syms_of(kb.canonical_sort_sym(spec)).iter().all(|p| {
        let name = kb.local_name_of(*p);
        match (spec_binding_value(kb, a, name), spec_binding_value(kb, b, name)) {
            (Some(x), Some(y)) => views_structurally_equal(kb, &x, &y),
            (None, None) => true,
            _ => false,
        }
    })
}

/// `spec[…named]`, its bindings in the order the store keeps a record's, each under the label a
/// written instance has there, the parameter's own name: `Pick[T = E]` that a rule writes and the
/// `Pick[T = A]` that a sort states are one requirement where `E` is passed for `A`, and are
/// compared by their labels ([`same_instance_at_the_goal`]).
fn instance_term(kb: &mut KnowledgeBase, spec: Symbol, mut named: Vec<(Symbol, TermId)>) -> TermId {
    for (key, _) in &mut named {
        let label = kb.local_name_of(*key).to_string();
        *key = kb.intern(&label);
    }
    kb.canonicalize_record_named_args(spec, &mut named);
    kb.alloc(Term::Fn {
        functor: spec,
        pos_args: SmallVec::new(),
        named_args: named.into_iter().collect(),
    })
}

/// `term` with each parameter of a clause's sort it names — by its name or as its variable — at
/// the clause variable standing for it, where the frame `globals` has one.
fn place_sort_params(kb: &mut KnowledgeBase, globals: &[VarId], term: TermId) -> TermId {
    let param_var = match kb.get_term(term) {
        Term::Var(Var::Global(v)) => Some(*v),
        Term::Ref(s) | Term::Ident(s) => type_param_global_var(kb, *s),
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } if pos_args.is_empty() && named_args.is_empty() => type_param_global_var(kb, *functor),
        _ => None,
    };
    if let Some(slot) = param_var.and_then(|v| frame_slot_of(globals, v)) {
        return kb.alloc(Term::Var(Var::DeBruijn(slot)));
    }
    match kb.get_term(term) {
        Term::Fn { .. } => kb.map_fn_children(term, |kb, child| place_sort_params(kb, globals, child)),
        _ => term,
    }
}

/// Give clause `rid` the read of the requirement `handed` names, in the form a written guard's
/// read has (`install_rule_provider_dictionaries`) — `find_dictionary(Marker[T = ?#0], Marker,
/// ?#0, out: ?#d, carrier_type: true)`, each element's variable after the carrier's — before the
/// body's goals.
fn add_sort_requirement_read(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    pass: crate::kb::occurrence::PassId,
    handed: &HandedOn,
) {
    let anchor = Rc::clone(kb.rule_body_nodes(rid).first().expect("a clause with a goal has a body"));
    let (read, _) = sort_requirement_read_node(kb, rid, fd, pass, handed, &anchor);
    kb.prepend_generated_body_goals(rid, vec![read]);
}

/// 077 S3b.6b+ (kernel-language §5.3) — THE `SortDomain` A GOAL OF CLAUSE `rid` NEEDS AND NOTHING
/// THE CLAUSE HOLDS BUILDS, which the clause takes with no line written: the type goal `site`
/// puts `read` at — a typed column's parameter read of `callee_clause` ([`stamped_param_at`]),
/// or its own implicit read ([`domain_type_at_goal`]) — where that type holds a variable, the
/// clause's own reads build no dictionary there ([`stamped_type_route`]), and a citation of the
/// clause fixes each variable it holds: a parameter of the clause's sort, or one its head
/// introduces ([`citation_fixes`]). `Wrap[T = A].el(?x)` in a rule of `sort Fwd` with `A` that
/// no column carries needs `A`'s; `Wrap[T = Marker[T = A]].el(?m)` needs `Marker[T = A]`'s
/// whole, a whole-type test being built from no `SortDomain` of `A`. `None` where the goal's
/// typing refused it already, or where a variable no citation fixes is in the type: that goal is
/// refused where it is routed ([`unheld_at_goal`]).
fn implicit_domain_needs(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    site: &Rc<NodeOccurrence>,
    callee: Symbol,
    callee_clause: RuleId,
    read: &Rc<NodeOccurrence>,
) -> Vec<(Value, crate::kb::fill_derive::DomainMember)> {
    let Some(at) = implicit_domain_need(kb, fd, rid, site, callee, callee_clause, read) else {
        return Vec::new();
    };
    // A type whose domain is built from its variables' (`Option[T = A]`, a tuple over `A`) needs
    // each variable's the clause holds none of, as a typed column's dictionary is built
    // ([`stamped_type_route`]): one read at `A` serves every type over `A`, and a recursion at a
    // larger instance (`Fwd[A = Option[T = A]].go(…)`) builds its own from it. A whole-type test
    // (`Marker[T = A]`) is built from no variable's `SortDomain`: the clause takes it whole.
    let (at, want) = at;
    match missing_domain_vars(kb, fd, rid, &at, want) {
        Some(vars) => vars.into_iter().map(|(v, want)| (Value::Var(v), want)).collect(),
        None => vec![(at, want)],
    }
}

/// The variables of `at` whose `SortDomain` clause `rid` holds none of, where `at`'s domain is
/// built from its variables' ([`domain_dictionary_over`]), or `None` where it is not — a
/// whole-type test in it, or a ground part with no domain to build. Each with the spec the type's
/// dictionary of `want`'s spec asks of it.
fn missing_domain_vars(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    at: &Value,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<Vec<(Var, crate::kb::fill_derive::DomainMember)>> {
    let syms = ProjectionSyms::resolve(kb)?;
    let any = fact_key_any(kb);
    let term = crate::kb::node_occurrence::value_to_term(kb, at).ok()?;
    let name = kb.intern("any_type");
    let any_var = kb.fresh_var(name);
    let stand_in = kb.alloc(Term::Var(Var::Global(any_var)));
    let (term, _) = replace_subterm(kb, term, any, stand_in);
    let missing: std::cell::RefCell<Vec<(Var, crate::kb::fill_derive::DomainMember)>> =
        std::cell::RefCell::new(Vec::new());
    domain_dictionary_at(
        kb,
        &syms,
        want,
        term,
        &mut |kb, v, asked| match v {
            // A part at every instance is refused where the goal is routed; nothing is missing.
            Var::Global(g) if g == any_var => Some(kb.alloc(Term::Var(v))),
            Var::Global(_) => {
                if callers_own_domain(kb, fd, rid, &Value::Var(v), asked).is_none()
                    && !missing.borrow().contains(&(v, asked))
                {
                    missing.borrow_mut().push((v, asked));
                }
                Some(kb.alloc(Term::Var(v)))
            }
            _ => None,
        },
        &mut |kb, ty, asked| {
            let spec = asked.spec(kb)?;
            ground_part_dictionary(kb, &syms, spec, ty)
        },
    )?;
    // A `SortDomain` holds the `SortDomainFill`: one read serves both.
    let mut missing = missing.into_inner();
    let tested: Vec<Var> = missing
        .iter()
        .filter(|(_, asked)| *asked == crate::kb::fill_derive::DomainMember::Check)
        .map(|(v, _)| *v)
        .collect();
    missing.retain(|(v, asked)| *asked == crate::kb::fill_derive::DomainMember::Check || !tested.contains(v));
    Some(missing)
}

/// The type [`implicit_domain_needs`] reads a goal's `SortDomain` at, where the clause takes it.
fn implicit_domain_need(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    site: &Rc<NodeOccurrence>,
    callee: Symbol,
    callee_clause: RuleId,
    read: &Rc<NodeOccurrence>,
) -> Option<(Value, crate::kb::fill_derive::DomainMember)> {
    if site.column_types().is_some_and(|stamp| stamp.refused) {
        return None;
    }
    let (at, want) = if let Some(p) = domain_param_read_slot(kb, read) {
        let StampedAt::At(at) = param_at_goal(kb, Some(rid), site, callee_clause, p) else {
            return None;
        };
        (at, domain_param_read_member(kb, read))
    } else if let Some((read_of, tau)) = domain_type_read_type(kb, read) {
        let at = domain_type_at_goal(kb, Some(rid), site, callee, callee_clause, &tau).ok()??;
        (at, domain_read_member(kb, read_of))
    } else {
        return None;
    };
    // Only whether the read is routed is asked here: the refusal's words are not read.
    if instance_is_concrete(kb, &at)
        || !matches!(stamped_type_route(kb, fd, Some(rid), &at, want, &|_, _| String::new()), GuardRoute::NoGuard)
    {
        return None;
    }
    let vars = type_vars_of(kb, &at);
    if vars.is_empty() || !vars.into_iter().all(|v| citation_fixes(kb, rid, v)) {
        return None;
    }
    // A type that grows with each citation — a recursion at a larger instance over a whole-type
    // test, `Fwd[A = Option[T = A]].go(…)` over `Marker[T = A]` — asks for reads with no end:
    // refused where the goal is routed ([`UnheldGoal::Grows`]).
    if type_depth(kb, &at) > MAX_IMPLICIT_DOMAIN_DEPTH {
        return None;
    }
    Some((at, want))
}

/// 077 S3b.6b+ — the deepest type a rule takes an implicit `SortDomain` read of
/// ([`implicit_domain_need`]). A type a program writes is far shallower; one past it grows with
/// each citation, and the clause would take reads with no end.
const MAX_IMPLICIT_DOMAIN_DEPTH: usize = 32;

/// How deeply `ty`'s applications nest: 0 for a variable or a name, 1 for `Int64`'s
/// application, and one more for each level of arguments.
fn type_depth(kb: &KnowledgeBase, ty: &Value) -> usize {
    fn depth<V: TermView>(kb: &KnowledgeBase, ty: &V) -> usize {
        match ty.head(kb) {
            ViewHead::Functor { pos_arity, .. } => {
                let mut deepest = 0;
                view_any_child(kb, ty, pos_arity, |c| {
                    deepest = deepest.max(depth(kb, c));
                    false
                });
                deepest + 1
            }
            _ => 0,
        }
    }
    depth(kb, ty)
}

/// Each variable the type `ty` holds, once, in the order it holds them.
pub(super) fn type_vars_of(kb: &KnowledgeBase, ty: &Value) -> Vec<Var> {
    fn collect<V: TermView>(kb: &KnowledgeBase, ty: &V, out: &mut Vec<Var>) {
        match ty.head(kb) {
            ViewHead::Var(v) => {
                if !out.contains(&v) {
                    out.push(v);
                }
            }
            ViewHead::Functor { pos_arity, .. } => {
                view_any_child(kb, ty, pos_arity, |c| {
                    collect(kb, c, out);
                    false
                });
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    collect(kb, ty, &mut out);
    out
}

/// 077 S3b.6b+ — does a citation of clause `rid` fix the type variable `v` of its typing: a
/// parameter of the sort the clause is written in (its bracket, or the citing clause's own
/// instance), or a type parameter its head introduces (the type of the argument at its column)?
pub(super) fn citation_fixes(kb: &mut KnowledgeBase, rid: RuleId, v: Var) -> bool {
    // A frame slot of the clause stands for the variable the frame holds there: a parameter of the
    // sort a head's bound put in the frame (`rule go3(?t, ?y: B) :- Fwd[A = B].go(?t)`).
    let v = match frame_slots_opened(kb, rid, &Value::Var(v)).head(kb) {
        ViewHead::Var(opened) => opened,
        _ => v,
    };
    if let Var::Global(g) = v {
        if kb
            .type_param_of_canonical_var(g)
            .is_some_and(|param| sort_encloses(kb, kb.rule_domain(rid), param))
        {
            return true;
        }
    }
    // A type parameter the head introduces is fixed by the argument at a column whose type
    // names it. One only a goal's bracket names is fixed by the citation's bracket, which passes
    // no `SortDomain` for it: no implicit read is taken there, and the goal is refused
    // ([`UnheldGoal::OwnParam`]).
    column_slot_at(kb, rid, &Value::Var(v)).is_some()
}

/// The frame slot of clause `rid` that the type variable `at` of its typing is, where a typed column
/// of its head names it: a type parameter it declares, or one that the column's type leaves
/// unwritten or unnamed — `rule pick(?x: List) :- ?x <=> [?]` is read as `pick[E](?x: List[E])`, and
/// its argument fixes the type of the element.
fn column_slot_at(kb: &mut KnowledgeBase, rid: RuleId, at: &Value) -> Option<u32> {
    let mut slots: Vec<u32> = Vec::new();
    for (_, bound) in kb.rule_type_bounds(rid) {
        slots.extend(type_vars_of(kb, bound).into_iter().filter_map(|v| match v {
            Var::DeBruijn(slot) => Some(slot),
            _ => None,
        }));
    }
    caller_slot_at(kb, rid, at, &slots)
}

/// Does a head column's type bound of clause `rid` name its frame slot `slot`?
pub(super) fn a_column_names_slot(kb: &KnowledgeBase, rid: RuleId, slot: u32) -> bool {
    kb.rule_type_bounds(rid)
        .iter()
        .any(|(_, bound)| type_vars_of(kb, bound).contains(&Var::DeBruijn(slot)))
}

/// `ty`, a type of clause `rid`'s typing, in its frame: each parameter of the clause's sort at
/// the frame slot that holds its variable, and each type parameter its head introduces at its
/// own ([`caller_param_at`]). `None` where `ty` holds any other variable, or a parameter of the
/// sort the frame holds no slot for.
pub(super) fn type_in_clause_frame(kb: &mut KnowledgeBase, rid: RuleId, ty: TermId) -> Option<TermId> {
    let sort_param_var = |kb: &KnowledgeBase, t: &Term| -> Option<VarId> {
        let g = match t {
            Term::Var(Var::Global(g)) => *g,
            Term::Ref(s) | Term::Ident(s) => type_param_global_var(kb, *s)?,
            _ => return None,
        };
        kb.type_param_of_canonical_var(g)
            .filter(|param| sort_encloses(kb, kb.rule_domain(rid), *param))
            .map(|_| g)
    };
    let term = kb.get_term(ty).clone();
    if let Some(g) = sort_param_var(kb, &term) {
        let slot = frame_slot_of(kb.rule_globals(rid), g)?;
        return Some(kb.alloc(Term::Var(Var::DeBruijn(slot))));
    }
    match term {
        // A slot of the clause's frame already: a goal's type read in the frame
        // ([`param_at_goal`]), a parameter of the sort a head's bound put there
        // (`rule go3(?t, ?y: B) :- Fwd[A = B].go(?t)`).
        Term::Var(Var::DeBruijn(slot)) if (slot as usize) < kb.rule_globals(rid).len() => Some(ty),
        Term::Var(v) => {
            let slot = caller_param_at(kb, rid, &Value::Var(v)).or_else(|| column_slot_at(kb, rid, &Value::Var(v)))?;
            Some(kb.alloc(Term::Var(Var::DeBruijn(slot))))
        }
        Term::Fn { .. } => {
            let failed = std::cell::Cell::new(false);
            let placed = kb.map_fn_children(ty, |kb, child| match type_in_clause_frame(kb, rid, child) {
                Some(placed) => placed,
                None => {
                    failed.set(true);
                    child
                }
            });
            (!failed.get()).then_some(placed)
        }
        _ => Some(ty),
    }
}

/// 077 S3b.6b+ — give clause `rid` the IMPLICIT `SortDomain` read of `need`, a type of its
/// typing ([`implicit_domain_need`]): `find_dictionary(SortDomain[T = τ], SortDomain, out: ?#d,
/// domain_type: true)` ([`REQUIREMENT_DOMAIN_TYPE_LABEL`]), `τ` the type in the clause's frame,
/// before the body's goals. A parameter of the clause's sort the type holds is taken into the
/// frame first, as a `check` at it takes it (077 S3b step 2, `lower_parameter_domain_goal`): a
/// citation fixes it there, by its bracket. `false` where the clause holds that read already.
fn add_domain_type_read(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    pass: crate::kb::occurrence::PassId,
    need: &Value,
    want: crate::kb::fill_derive::DomainMember,
) -> bool {
    let Some(spec) = want.spec(kb) else {
        return false;
    };
    let Some(key) = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec)) else {
        return false;
    };
    for v in type_vars_of(kb, need) {
        let Var::Global(g) = v else { continue };
        let ours = kb
            .type_param_of_canonical_var(g)
            .is_some_and(|param| sort_encloses(kb, kb.rule_domain(rid), param));
        if ours && frame_slot_of(kb.rule_globals(rid), g).is_none() {
            kb.prepend_rule_frame_var(rid, g);
        }
    }
    let need = crate::kb::node_occurrence::value_to_term(kb, need).expect("a type a goal needs is a type, which has a term");
    let Some(tau) = type_in_clause_frame(kb, rid, need) else {
        return false;
    };
    if callers_domain_type_read_in_frame(kb, fd, rid, tau, want).is_some() {
        return false;
    }
    let anchor = Rc::clone(kb.rule_body_nodes(rid).first().expect("a clause with a goal has a body"));
    let instance = instance_term(kb, spec, vec![(key, tau)]);
    let name = kb.intern("domain");
    let d = kb.fresh_var(name);
    let d_index = kb.prepend_rule_frame_var(rid, d);
    let (span, owner) = (anchor.span, anchor.owner);
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let out_label = kb.intern(REQUIREMENT_OUT_LABEL);
    let type_label = kb.intern(REQUIREMENT_DOMAIN_TYPE_LABEL);
    let read = NodeOccurrence::synthesized_call(
        fd,
        vec![
            node(Expr::Spliced(Value::term(instance))),
            node(Expr::Ref(spec)),
        ],
        vec![
            (out_label, node(Expr::Var(Var::DeBruijn(d_index)))),
            (type_label, node(Expr::Const(Literal::Bool(true)))),
        ],
        Rc::clone(&anchor),
        pass,
        owner,
    );
    kb.prepend_generated_body_goals(rid, vec![read]);
    true
}

/// 077 S3b.6b+ — the spec and the type `τ` of a rule's IMPLICIT `SortDomain` read
/// ([`add_domain_type_read`]), in its clause's frame, or `None` for any other read. By
/// provenance and by label: an author's own `find_dictionary` is never one.
pub(super) fn domain_type_read_type(kb: &KnowledgeBase, read: &NodeOccurrence) -> Option<(Symbol, Value)> {
    read.synthesized_by()?;
    let Some(Expr::Apply {
        pos_args, named_args, ..
    }) = read.as_expr()
    else {
        return None;
    };
    if !named_args
        .iter()
        .any(|(k, _)| kb.local_name_of(*k) == REQUIREMENT_DOMAIN_TYPE_LABEL)
    {
        return None;
    }
    let Some(Expr::Spliced(instance)) = pos_args.first()?.as_expr() else {
        return None;
    };
    let spec = sort_functor_of_view(kb, instance)?;
    let key = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec))?;
    Some((spec, spec_binding_value(kb, instance, kb.local_name_of(key))?))
}

/// 077 S3b.6b+ — the variable clause `rid`'s implicit `SortDomain` read of `at`, a type of its
/// typing, binds, or `None` where it holds none ([`add_domain_type_read`]); as the evidence of
/// `want`'s spec ([`domain_evidence_node`]).
fn callers_domain_type_read(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    at: &Value,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<Rc<NodeOccurrence>> {
    let at = crate::kb::node_occurrence::value_to_term(kb, at).ok()?;
    let tau = type_in_clause_frame(kb, rid, at)?;
    callers_domain_type_read_in_frame(kb, fd, rid, tau, want)
}

/// The variable clause `rid`'s implicit `SortDomain` read of `tau`, a type in its frame, binds.
fn callers_domain_type_read_in_frame(
    kb: &mut KnowledgeBase,
    fd: Symbol,
    rid: RuleId,
    tau: TermId,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<Rc<NodeOccurrence>> {
    let tau = Value::term(tau);
    let mut held: Vec<(Rc<NodeOccurrence>, crate::kb::fill_derive::DomainMember)> = Vec::new();
    for read in clause_requirement_reads(kb, fd, &kb.rule_body_nodes(rid).to_vec()) {
        let Some((spec, own)) = domain_type_read_type(kb, &read) else { continue };
        if views_structurally_equal(kb, &own, &tau) {
            let of = domain_read_member(kb, spec);
            held.extend(requirement_read_out(kb, fd, &read).cloned().map(|out| (out, of)));
        }
    }
    let (out, of) = best_domain_evidence(held.into_iter().map(|(out, of)| (of, out)), want)?;
    domain_evidence_node(kb, out, of, want)
}

/// Which of the two specs `spec`, that of a domain read, is.
pub(super) fn domain_read_member(kb: &KnowledgeBase, spec: Symbol) -> crate::kb::fill_derive::DomainMember {
    crate::kb::fill_derive::DomainMember::of_spec(kb, spec)
        .expect("a domain read is of `SortDomainFill` or of `SortDomain`")
}

/// Proposal 077.1 — of the evidence `held` at one type, that of `want`'s spec, or the `SortDomain`
/// one, which holds the `SortDomainFill` too. `None` where only a `SortDomainFill` is held and
/// `SortDomain` is wanted.
fn best_domain_evidence<T>(
    held: impl Iterator<Item = (crate::kb::fill_derive::DomainMember, T)>,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<(T, crate::kb::fill_derive::DomainMember)> {
    use crate::kb::fill_derive::DomainMember;
    let mut brings = None;
    for (of, out) in held {
        if of == want {
            return Some((out, of));
        }
        if of == DomainMember::Check && brings.is_none() {
            brings = Some((out, of));
        }
    }
    brings
}

/// The variable `out` of a clause's read of `of`'s spec, as the evidence of `want`'s
/// ([`domain_evidence_as`]): itself, or `__domain_fill(out)`.
fn domain_evidence_node(
    kb: &KnowledgeBase,
    out: Rc<NodeOccurrence>,
    of: crate::kb::fill_derive::DomainMember,
    want: crate::kb::fill_derive::DomainMember,
) -> Option<Rc<NodeOccurrence>> {
    if of == want {
        return Some(out);
    }
    if want == crate::kb::fill_derive::DomainMember::Check {
        return None;
    }
    let functor = kb.try_resolve_symbol(crate::kb::fill_derive::DOMAIN_FILL_OF)?;
    let (span, owner) = (out.span, out.owner);
    let part = Expr::Apply {
        recv_type: None,
        functor,
        pos_args: vec![out],
        named_args: Vec::new(),
        type_args: Vec::new(),
    };
    Some(NodeOccurrence::new_expr(part, span, owner))
}

/// `ty` with each type parameter it names by its name (`B`, as a bracket writes it) at its
/// canonical variable, as the typing names it.
pub(crate) fn type_params_as_vars(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    rewrite_type_leaves(kb, ty, &|kb, leaf| {
        let name = ref_or_nullary_name_view(kb, leaf)?;
        type_param_global_var(kb, name).map(|g| Value::Var(Var::Global(g)))
    })
    .unwrap_or_else(|| ty.clone())
}

/// Why [`domain_type_at_goal`] puts a callee's implicit read at no type.
enum DomainTypeMiss {
    /// The type names a parameter of the callee's sort the goal fixes nothing for.
    Unfixed(String),
    /// The goal cannot be read as a citation of its callee.
    Unread(TypeError),
}

/// Which `SortDomain` read of a callee a goal fixes nothing for ([`nothing_at_the_goal_fixes`]).
#[derive(Clone, Copy)]
enum UnfixedRead {
    /// The read at its sort's parameter itself: the frame slot a written `SortDomain[T =
    /// A].check(?x, [], ?)` takes ([`domain_param_route`]).
    AtParam,
    /// Its implicit read of a type that names the parameter ([`domain_type_at_goal`]).
    OfAType,
}

/// Why a goal passes `callee_clause`'s `SortDomain` read nothing, where the read is `read` of its
/// sort's parameter `param` and the goal fixes nothing for it: the bracket to write.
fn nothing_at_the_goal_fixes(
    kb: &KnowledgeBase,
    callee: Symbol,
    callee_clause: RuleId,
    param: Symbol,
    read: UnfixedRead,
) -> String {
    let sort = kb.local_name_of(kb.rule_domain(callee_clause));
    let param = kb.local_name_of(param);
    let callee = kb.local_name_of(callee);
    let read = match read {
        UnfixedRead::AtParam => "at",
        UnfixedRead::OfAType => "of a type that names",
    };
    format!(
        "`{callee}` takes the `SortDomain` {read} `{sort}`'s `{param}`, and nothing at the goal fixes \
         it: write it in the goal's bracket, `{sort}[{param} = …].{callee}(…)`"
    )
}

/// 077 S3b.6b+ — the type goal `site` of clause `caller` (`None` for a query's) puts `tau` at, a
/// type in `callee_clause`'s frame that its implicit `SortDomain` read is of: each type parameter
/// a column of the callee carries at the type the goal's column types put it at
/// ([`stamped_param_at`]); a parameter of the callee's sort no column carries at what the goal
/// writes for it — its bracket, else the parameter's default ([`goal_sort_param_values`]) — and,
/// in a goal with no bracket written in a clause of the callee's sort, at the caller's own, the
/// goal being at the caller's instance (`go(?t)` in `sort Fwd`). `Ok(None)` where the clause never
/// answers the goal, or the type holds a variable of the callee's the goal leaves open.
fn domain_type_at_goal(
    kb: &mut KnowledgeBase,
    caller: Option<RuleId>,
    site: &Rc<NodeOccurrence>,
    callee: Symbol,
    callee_clause: RuleId,
    tau: &Value,
) -> Result<Option<Value>, DomainTypeMiss> {
    let name = kb.intern("domain_type_at_goal");
    let fresh = kb.fresh_rule_frame(callee_clause, name);
    let mut pins = Substitution::new();
    let mut params: Option<Vec<CitedParam>> = None;
    let tau_term = crate::kb::node_occurrence::value_to_term(kb, tau).expect("an implicit read's type is a type");
    for k in debruijn_vars(kb, tau_term) {
        let at = match param_at_goal(kb, caller, site, callee_clause, k) {
            StampedAt::At(at) => at,
            StampedAt::NotItsHead => return Ok(None),
            StampedAt::Open | StampedAt::Unstamped => {
                let Some(param) = callee_sort_param_at(kb, callee_clause, k) else {
                    return Ok(None);
                };
                let at_callers = call_recv_type_of(site).is_none()
                    && caller.is_some_and(|rid| sort_encloses(kb, kb.rule_domain(rid), param));
                let written = if at_callers {
                    type_param_global_var(kb, param).map(|g| Value::Var(Var::Global(g)))
                } else {
                    if params.is_none() {
                        params = Some(goal_sort_param_values(kb, site, callee).map_err(DomainTypeMiss::Unread)?);
                    }
                    params.as_deref().and_then(|params| cited_param_written(params, param))
                };
                // A parameter the bracket writes by its name is its variable, as the typing
                // names it.
                let written = written.map(|w| type_params_as_vars(kb, &w));
                let Some(written) = written else {
                    return Err(DomainTypeMiss::Unfixed(nothing_at_the_goal_fixes(
                        kb,
                        callee,
                        callee_clause,
                        param,
                        UnfixedRead::OfAType,
                    )));
                };
                written
            }
        };
        pins.bind_value(kb, fresh[k as usize], at);
    }
    let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, tau, &fresh);
    Ok(Some(walk_type_deep_value(kb, &pins, &opened)))
}

/// The read of the requirement `handed` names, for clause `rid`, in the form a written guard's
/// read has ([`add_sort_requirement_read`]), anchored at `anchor`, and the variable its `out`
/// binds — a new clause variable, the frame extended by it. The caller places the read.
fn sort_requirement_read_node(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    pass: crate::kb::occurrence::PassId,
    handed: &HandedOn,
    anchor: &Rc<NodeOccurrence>,
) -> (Rc<NodeOccurrence>, Rc<NodeOccurrence>) {
    let HandedOn {
        spec,
        at_goal: GuardAtGoal {
            carrier,
            ref elements,
            instance,
        },
    } = *handed;
    let dict_name = kb.intern("dict");
    let d = kb.fresh_var(dict_name);
    let d_index = kb.prepend_rule_frame_var(rid, d);
    let (span, owner) = (anchor.span, anchor.owner);
    let node = |e: Expr| NodeOccurrence::new_expr(e, span, owner);
    let spec_ref = Value::term(kb.alloc(Term::Ref(spec)));
    let out_label = kb.intern(REQUIREMENT_OUT_LABEL);
    let carrier_label = kb.intern(PROVIDER_CARRIER_TYPE_LABEL);
    let out = node(Expr::Var(Var::DeBruijn(d_index)));
    let named_args = vec![
        (out_label, Rc::clone(&out)),
        (carrier_label, node(Expr::Const(Literal::Bool(true)))),
    ];
    let read = NodeOccurrence::synthesized_call(
        fd,
        [
            node(Expr::Spliced(Value::term(instance))),
            node(Expr::Spliced(spec_ref)),
            node(Expr::Var(Var::DeBruijn(carrier))),
        ]
        .into_iter()
        .chain(elements.iter().map(|e| node(Expr::Var(Var::DeBruijn(*e)))))
        .collect(),
        named_args,
        Rc::clone(anchor),
        pass,
        owner,
    );
    (read, out)
}

/// What the sort clause `rid` is written in states for a call of a member of `spec` at the
/// sort's parameter at frame slot `slot`, the call's bracket (`bracket`, its receiver's written
/// type) writing what else it says ([`sort_requirement_for_call`]).
pub(super) enum SortCallRequirement {
    /// Nothing the call's bracket writes picks among what the sort states: the read the clause
    /// takes for it is routed where the rule is cited, as before.
    Unpicked,
    /// The one requirement the bracket picks, in the clause's frame.
    Picked(TermId),
    /// Two with no name the call fits, rendered: refused, nothing at the call saying which.
    Two(String, String),
    /// One instance stated under two names (`requires Plus: Mon[T = T]`, `requires Times:
    /// Mon[T = T]`): two dictionaries, refused as an operation body's call naming neither is
    /// (WI-20261013-50ZMN; the user, 2026-12-17: "yes, refuse").
    Named(Symbol, Symbol),
}

/// [`SortCallRequirement`] of a call of `spec` at the sort parameter at frame slot `slot` of
/// clause `rid`, written with the receiver bracket `bracket` (`Conv[A = T, B = Bool]`) or none.
pub(super) fn sort_requirement_for_call(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    spec: Symbol,
    slot: u32,
    bracket: Option<&Value>,
) -> SortCallRequirement {
    sort_requirement_stated(kb, rid, spec, slot, bracket, false)
}

/// [`sort_requirement_for_call`], and where `whole` the one requirement the sort states at the
/// instance is `Picked` whether or not the bracket writes more than the carrier: `bracket` is
/// then the instance itself, a call's own `requires` at its σ (WI-20261216-P0R3N), which reads
/// the sort's requirement as it stands rather than leaving it to the citation's route.
pub(super) fn sort_requirement_stated(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    spec: Symbol,
    slot: u32,
    bracket: Option<&Value>,
    whole: bool,
) -> SortCallRequirement {
    let Some(carrier_key) = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec)) else {
        return SortCallRequirement::Unpicked;
    };
    let globals = kb.rule_globals(rid).to_vec();
    let mut named: Vec<(Symbol, TermId)> = vec![(carrier_key, kb.alloc(Term::Var(Var::DeBruijn(slot))))];
    let mut written = false;
    for (key, value) in bracket.map(|b| named_bindings(kb, b)).unwrap_or_default() {
        if key == kb.local_name_of(carrier_key) {
            continue;
        }
        let Some(param) = sort_type_params_as_pairs(kb, kb.canonical_sort_sym(spec))
            .iter()
            .map(|(p, _)| *p)
            .find(|p| kb.local_name_of(*p) == key)
        else {
            continue;
        };
        let Ok(term) = crate::kb::node_occurrence::value_to_term(kb, &value) else {
            continue;
        };
        named.push((param, place_sort_params(kb, &globals, term)));
        written = true;
    }
    let asked = instance_term(kb, spec, named);
    match sort_states_requirement(kb, rid, spec, &Value::term(asked)) {
        SortStates::TwoInstances(first, second) => SortCallRequirement::Two(first, second),
        SortStates::Twice(first, second) => SortCallRequirement::Named(first, second),
        SortStates::Once(stated) if written || whole => SortCallRequirement::Picked(stated),
        _ => SortCallRequirement::Unpicked,
    }
}

/// The clause's read of its sort's requirement `stated` of `spec` at frame slot `slot` — the
/// one it holds, or a new one ([`sort_requirement_read_node`], anchored at `anchor`) with the
/// read to place before the body — and the variable its `out` binds.
pub(super) fn sort_requirement_read_of(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    spec: Symbol,
    slot: u32,
    stated: TermId,
    anchor: &Rc<NodeOccurrence>,
) -> (Rc<NodeOccurrence>, Option<Rc<NodeOccurrence>>) {
    let handed = HandedOn {
        spec,
        at_goal: GuardAtGoal::stated_at(kb, slot, stated),
    };
    if let Some(var) = sort_requirement_read(kb, fd, rid, spec, &handed.at_goal) {
        return (var, None);
    }
    let pass = kb.register_pass(SORT_REQUIREMENT_READ_PASS);
    let (read, var) = sort_requirement_read_node(kb, rid, fd, pass, &handed, anchor);
    (var, Some(read))
}

/// The specs clause `rid`'s sort states at its parameter at frame slot `slot` under two names —
/// [`sort_states_requirement`]'s `Twice` — each with its instance at the slot and the two names:
/// what [`sort_requirements_at_slot`] returns none of, for a caller that must know whether a
/// dictionary it builds would be built from one of them (`composed_from_sort_requirements`).
pub(super) fn sort_requirements_named_twice_at_slot(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    slot: u32,
) -> Vec<(Symbol, Value, Symbol, Symbol)> {
    let mut out = Vec::new();
    for spec in specs_required_at_slot(kb, rid, slot, true) {
        let Some(key) = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec)) else {
            continue;
        };
        let at = kb.alloc(Term::Var(Var::DeBruijn(slot)));
        let asked = instance_term(kb, spec, vec![(key, at)]);
        if let SortStates::Twice(first, second) = sort_states_requirement(kb, rid, spec, &Value::term(asked)) {
            out.push((spec, Value::term(asked), first, second));
        }
    }
    out
}

/// Kernel-language §5.3, 060.1 §8.2 — THE REQUIREMENTS CLAUSE `rid`'S SORT STATES AT ITS
/// PARAMETER at frame slot `slot`, with no name and once, each as the guard the clause reads it
/// as: its spec, its instance in the clause's frame and the variable its read binds, and the read
/// itself where the clause holds none yet ([`sort_requirement_read_node`], anchored at
/// `anchor`), for the caller to place. `PartialEq[T = T]` of `sort Box requires PartialEq[T =
/// T]` at `T`'s slot: the condition `Box`'s equality at `Self` is built over in its rules, as in
/// its operations. A requirement stated under a name is the citation's to write (§8.2), and two
/// the slot's instance both fit are no one requirement: neither is returned.
pub(super) fn sort_requirements_at_slot(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    fd: Symbol,
    slot: u32,
    anchor: &Rc<NodeOccurrence>,
) -> Vec<(Symbol, Value, Rc<NodeOccurrence>, Option<Rc<NodeOccurrence>>)> {
    let mut out = Vec::new();
    for spec in specs_required_at_slot(kb, rid, slot, false) {
        let Some(key) = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(spec)) else {
            continue;
        };
        let at = kb.alloc(Term::Var(Var::DeBruijn(slot)));
        let asked = instance_term(kb, spec, vec![(key, at)]);
        let SortStates::Once(stated) = sort_states_requirement(kb, rid, spec, &Value::term(asked))
        else {
            continue;
        };
        let (var, read) = sort_requirement_read_of(kb, rid, fd, spec, slot, stated, anchor);
        out.push((spec, Value::term(stated), var, read));
    }
    out
}

/// The specs of the requirements clause `rid`'s sort states at its parameter at frame slot
/// `slot` — each spec once, in its requires chain's order: those stated under a name where
/// `named` ([`sort_requirements_named_twice_at_slot`]), those stated with none where not
/// ([`sort_requirements_at_slot`]).
fn specs_required_at_slot(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    slot: u32,
    named: bool,
) -> Vec<Symbol> {
    let domain = kb.rule_domain(rid);
    let globals = kb.rule_globals(rid).to_vec();
    let mut specs: Vec<Symbol> = Vec::new();
    for entry in requires_chain(kb, domain) {
        if entry.binder.is_some() != named || specs.iter().any(|s| same_sort_canonical(kb, *s, entry.required_sort)) {
            continue;
        }
        let Some(key) = spec_carrier_param_or_sole(kb, kb.canonical_sort_sym(entry.required_sort)) else {
            continue;
        };
        let at_slot = spec_binding_value(kb, &entry.spec, kb.local_name_of(key)).is_some_and(|binding| {
            let var = match binding.head(kb) {
                ViewHead::Var(Var::Global(v)) => Some(v),
                _ => ref_or_nullary_name_view(kb, &binding).and_then(|s| type_param_global_var(kb, s)),
            };
            var.and_then(|v| frame_slot_of(&globals, v)) == Some(slot)
        });
        if at_slot {
            specs.push(entry.required_sort);
        }
    }
    specs
}

/// A guard's read (`find_dictionary(WeakOrd[T = ?#1], WeakOrd, ?#1, out: ?#0, carrier_type:
/// true)`) as its spec, the frame slot of its carrier and its instance; `None` for any other
/// read.
pub(super) fn guard_read_parts(kb: &KnowledgeBase, read: &Rc<NodeOccurrence>) -> Option<(Symbol, u32, Value)> {
    let Some(Expr::Apply {
        pos_args,
        named_args,
        ..
    }) = read.as_expr()
    else {
        return None;
    };
    if !named_args
        .iter()
        .any(|(k, _)| kb.local_name_of(*k) == PROVIDER_CARRIER_TYPE_LABEL)
    {
        return None;
    }
    let Some(Expr::Spliced(instance)) = pos_args.first()?.as_expr() else {
        return None;
    };
    let Some(Expr::Var(Var::DeBruijn(carrier))) = pos_args.get(2)?.as_expr() else {
        return None;
    };
    let spec = sort_functor_of_view(kb, instance)?;
    Some((spec, *carrier, instance.clone()))
}

/// Are two guards' instances one requirement up to where each puts its carrier — `a`'s at
/// slot `ca` of its frame, `b`'s at `cb` of its own — and its elements — each `(e, p)` of
/// `elements` an element `a` names at `e` and `b` at `p`? Every other binding is the same
/// type, with no other variable of either frame.
fn same_instance_at_the_goal(
    kb: &KnowledgeBase,
    a: &Value,
    ca: u32,
    b: &Value,
    cb: u32,
    elements: &[(u32, u32)],
) -> bool {
    let carriers = (Var::DeBruijn(ca), Var::DeBruijn(cb));
    let mut renamed = vec![carriers];
    views_alike_up_to_renaming(kb, a, b, &mut renamed)
        && renamed.iter().all(|pair| {
            *pair == carriers
                || elements
                    .iter()
                    .any(|(e, p)| *pair == (Var::DeBruijn(*e), Var::DeBruijn(*p)))
        })
}

/// Where the goals [`refuse_unread_brackets`] walks are written, as its refusal names the place:
/// the clause, whose frame names a variable its bracket holds, and whether it is a provision's
/// `where` block's, whose parameter's domain is read through a condition of the provision.
#[derive(Clone, Copy)]
enum WrittenIn {
    Clause { rid: RuleId, of_a_block: bool },
    Query,
}

impl WrittenIn {
    fn said(self) -> &'static str {
        match self {
            WrittenIn::Clause { .. } => "a rule body",
            WrittenIn::Query => "a query",
        }
    }
}

/// The type variables the type in a `SortDomain` goal's bracket HOLDS, as its refusal names them
/// ([`refuse_unread_brackets`]): the type parameters, each by the name its declaration wrote, and
/// every other variable, one of the clause's or the query's own, by its own name. `None` for a
/// bracket of another spec, for a type that is one variable — the parameter itself, which has
/// hints of its own — and for a type that holds none.
fn sort_domain_bracket_variables(
    kb: &KnowledgeBase,
    node: &NodeOccurrence,
    written_in: WrittenIn,
) -> Option<(Vec<String>, Vec<String>)> {
    let Some(Expr::Apply {
        recv_type: Some(recv), ..
    }) = node.as_expr()
    else {
        return None;
    };
    if !is_domain_spec(kb, recv.head(kb).functor_sym()?) {
        return None;
    }
    let at = recv.named_field(kb, "T")?.to_value();
    if matches!(at.head(kb), ViewHead::Var(_)) {
        return None;
    }
    let frame: &[VarId] = match written_in {
        WrittenIn::Clause { rid, .. } => kb.rule_globals(rid),
        WrittenIn::Query => &[],
    };
    let (mut parameters, mut own) = (Vec::new(), Vec::new());
    for var in type_vars_of(kb, &at) {
        let held = match var {
            Var::Global(v) | Var::Rigid(v) => Some(v),
            Var::DeBruijn(q) => frame.len().checked_sub(1 + q as usize).map(|i| frame[i]),
        };
        match held.and_then(|v| kb.type_param_of_canonical_var(v)) {
            Some(parameter) => parameters.push(short_name_of(kb.local_name_of(parameter)).to_string()),
            None => own.push(match held {
                Some(v) => format!("?{}", kb.local_name_of(v.name())),
                None => "?".to_string(),
            }),
        }
    }
    (!parameters.is_empty() || !own.is_empty()).then_some((parameters, own))
}

/// A sort's bracket on a relation named in `written` — a clause's body, or an equation's —
/// where no routing reads it: anywhere but at one of the clause's goal `sites`
/// (`?r <=> Wrap[T = Int64].el`), or as a goal of a relation with no clause of its own
/// (`SortDomainFill[T = Colour].fill(?x)`, a spec's rule). Refused: read by no one, the relation
/// would answer at every instance.
///
/// `members_lowered`: whether [`lower_concrete_member_goals`] has read `written`'s goals — a
/// clause's, which it lowered or refused — or will ([`lower_query_member_goals`], a query's, 077
/// S3b step 2). A rule member's goal at a concrete bracket is then its to answer for, and not
/// refused again here. Nothing lowers an equation's.
fn refuse_unread_brackets(
    kb: &mut KnowledgeBase,
    written: &[Rc<NodeOccurrence>],
    sites: &[Rc<NodeOccurrence>],
    members_lowered: bool,
    written_in: WrittenIn,
    refused: &mut Vec<(TypeError, Option<crate::span::SourceId>)>,
) {
    let place = written_in.said();
    let mut stack: Vec<Rc<NodeOccurrence>> = written.to_vec();
    let mut unread: Vec<(Rc<NodeOccurrence>, Symbol, bool)> = Vec::new();
    while let Some(node) = stack.pop() {
        // A goal that the load adds has the report of the type it is added for.
        if super::caller_fills::is_caller_fill(kb, &node) {
            continue;
        }
        let Some(expr) = node.as_expr() else { continue };
        if let Expr::Apply {
            recv_type,
            functor,
            type_args,
            ..
        } = expr
        {
            let relation = kb.cites_a_relation(*functor)
                && !kb.has_kind(*functor, crate::intern::SymbolKind::Operation);
            let goal = relation && sites.iter().any(|s| Rc::ptr_eq(s, &node));
            // A clause's member goal at a concrete bracket was lowered, or refused where it could
            // not be (077 S3.1): one refusal, not two. MEASURED with the lowering off and this
            // skip kept, such a goal loaded and answered nothing — so the skip reads the flag,
            // never the goal's shape alone. A query's is lowered after its walk (077 S3b step 2,
            // `lower_query_member_goals`), and an equation's by no one.
            let lowered_there = members_lowered && goal && concrete_member_goal(kb, &node).is_some();
            if relation && recv_type.is_some() && !lowered_there && (!goal || !kb.has_clauses_under(*functor)) {
                unread.push((Rc::clone(&node), *functor, goal));
            }
            // The goal's own bracket (060.1 §2) is read where the goal is routed, on a relation
            // that declares type parameters; anywhere else, nothing reads it.
            if relation && !type_args.is_empty() && !(goal && relation_declares_type_params(kb, *functor)) {
                let error = if goal {
                    TypeError::TypeArgsOnNonOperation {
                        span: Some(node.span.span),
                        callee: *functor,
                    }
                } else {
                    let name = kb.qualified_name_of(*functor).to_string();
                    TypeError::Other {
                        site: TypeError::here(),
                        span: Some(node.span.span),
                        context: TypeErrorContext::rule(*functor, RuleField::Whole),
                        expected: format!("the relation written without the bracket, `{name}(…)`"),
                        actual: format!(
                            "a bracket on `{name}` in {place} is read where the relation is a \
                             goal, and is not here — the binding would be dropped. Write it as a \
                             goal, or cite it from an operation body"
                        ),
                    }
                };
                refused.push((error, Some(node.span.source)));
            }
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    for (node, relation, goal) in unread {
        let name = kb.qualified_name_of(relation).to_string();
        let actual = if goal {
            // A spec's rule: what answers it is a provider's clause, and a goal reaches none.
            let fill = kb.try_resolve_symbol(SORT_DOMAIN_FILL);
            let is_fill = fill.map(|f| kb.canonical_sym(f)) == Some(kb.canonical_sym(relation));
            // At a type parameter (`SortDomain[T = B]`), what reads its domain is a condition of
            // the sort's `SortDomainFill` block, which hands its `fill` that domain (proposal 077 S2b).
            let at_parameter = matches!(
                node.as_expr(),
                Some(Expr::Apply { recv_type: Some(recv), .. })
                    if recv.named_field(kb, "T").is_some_and(|t| matches!(t.head(kb), ViewHead::Var(_)))
            );
            // The spec whose condition reads it: the bracket's own (`SortDomain` for `fill`).
            let bracket_spec = match node.as_expr() {
                Some(Expr::Apply { recv_type: Some(recv), .. }) => recv.head(kb).functor_sym(),
                _ => None,
            };
            let member_of_a_spec = rule_member_spec(kb, relation).is_some();
            // 077 S4 step 5 — a `SortDomain` goal at a type that HOLDS a type variable
            // (`SortDomainFill[T = MPair[E = E]].fill(?i)`) is read where the clause has the
            // `SortDomain` of each variable it holds: in a provision's `where` block, from the
            // provision's condition at it (`block_members`' `Lowered::Over`). Left here, one has
            // none, and the refusal names them.
            let held = sort_domain_bracket_variables(kb, &node, written_in);
            let spec_name = bracket_spec.map_or("SortDomain", |s| kb.local_name_of(s)).to_string();
            let domain = match (is_fill, at_parameter, bracket_spec) {
                _ if held.is_some() => {
                    let (parameters, own) = held.expect("checked");
                    let quoted = |names: &[String]| names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
                    if !own.is_empty() {
                        format!(
                            "; the bracket's type holds {}, which is no type parameter, so no \
                             `{spec_name}` is passed for it",
                            quoted(&own),
                        )
                    } else {
                        let conditions = parameters
                            .iter()
                            .map(|p| format!("{spec_name}[T = {p}]"))
                            .collect::<Vec<_>>()
                            .join(", ");
                        let read = if matches!(written_in, WrittenIn::Clause { of_a_block: true, .. }) {
                            format!("write `:- {conditions}` on the provision")
                        } else {
                            format!("`provides {spec_name}[T = …] :- {conditions} where …`")
                        };
                        format!(
                            "; the bracket's type holds the type parameter{} {}, and such a goal \
                             is read in a provision's `where` block, through a `{spec_name}` \
                             condition of the provision at each parameter the type holds — {read}",
                            if parameters.len() == 1 { "" } else { "s" },
                            quoted(&parameters),
                        )
                    }
                }
                (_, true, Some(spec)) if is_fill || member_of_a_spec => {
                    let spec = kb.local_name_of(spec).to_string();
                    format!(
                        "; a parameter's `{spec}` is read in its sort's `{spec}` block, through a \
                         condition of the provision — `provides {spec}[T = …] :- {spec}[T = B] \
                         where …` — or through a requirement the \
                         clause states (`:- {spec}[T = A]`), or its sort (`requires {spec}[T = A]`)"
                    )
                }
                (true, false, _) => "; a variable typed at the sort is filled by its \
                     `SortDomainFill` — write `rule colours(?x: Colour) :- true` and the goal \
                     `colours(?x)` for `SortDomainFill[T = Colour].fill(?x)`"
                    .to_string(),
                _ => String::new(),
            };
            format!(
                "a sort's type bracket on `{name}` in {place} is not read — `{name}` has no \
                 clause of its own, so the goal reaches none the bracket could select{domain}"
            )
        } else {
            format!(
                "a sort's type bracket on `{name}` in {place} is not read where the relation \
                 is no goal — a value is passed no type argument, so the binding would be \
                 dropped and the relation read at every instance. Write it as a goal, where the \
                 bracket selects the instance, cite it from an operation body, or write it \
                 without the bracket"
            )
        };
        refused.push((
            TypeError::Other {
                site: TypeError::here(),
                span: Some(node.span.span),
                context: TypeErrorContext::rule(relation, RuleField::Whole),
                expected: format!("the relation written without the bracket, `{name}(…)`"),
                actual,
            },
            Some(node.span.source),
        ));
    }
}

/// The goals of clause `rid` a marker may stand for: the body's own and every goal in a
/// connective's proved slot beneath them, in the order [`infer_rule_body_requirements`] takes
/// them.
pub(super) fn goal_sites(kb: &KnowledgeBase, rid: RuleId) -> Vec<Rc<NodeOccurrence>> {
    let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
    let mut sites = body.clone();
    for goal in &body {
        nested_goals(kb, goal, &mut sites);
    }
    sites
}

/// The goals of clause `rid` that pass their callee nothing at some position of its layout,
/// each with its callee: a goal in its citation marker with an `__unrouted` slot, and a bare goal
/// of a relation whose clauses read a dictionary, which its marker would have passed nothing
/// at all — but one the routing refused for a type the clause holds no `SortDomain` at (077
/// S3.5d), the clause's own fault, refused once where it is routed.
pub(super) fn goals_passing_nothing(kb: &mut KnowledgeBase, rid: RuleId) -> Vec<(Rc<NodeOccurrence>, Symbol)> {
    let unrouted = match crate::kb::resolve::unrouted_read(kb) {
        Value::SymbolRef(s) => s,
        other => unreachable!("the unrouted slot is a symbol, got {other:?}"),
    };
    let mut goals = Vec::new();
    for site in goal_sites(kb, rid) {
        if let Some(marker) = goal_marker(kb, &site) {
            if marker
                .slots
                .iter()
                .any(|slot| matches!(slot.as_expr(), Some(Expr::Ref(s)) if *s == unrouted))
            {
                goals.push((Rc::clone(marker.goal), marker.relation));
            }
        } else if let Some(callee) = relation_goal_callee(kb, &site) {
            // 077 S3.5d — a goal refused for a type its clause holds no `SortDomain` at is that
            // clause's fault, refused once, where the clause is routed.
            if site.column_types().is_some_and(|stamp| stamp.unheld) {
                continue;
            }
            if requirement_read_counts(kb, callee).iter().any(|(_, n)| *n > 0) {
                goals.push((site, callee));
            }
        }
    }
    goals
}

/// The relation `site` is a goal of — a name with clauses, and no operation's — or `None`.
fn relation_goal_callee(kb: &KnowledgeBase, site: &NodeOccurrence) -> Option<Symbol> {
    if goal_marker(kb, site).is_some() {
        return None;
    }
    let Some(Expr::Apply { functor, .. }) = site.as_expr() else {
        return None;
    };
    // An entity has rules too: `rule bx(id: 5, v: ?v) :- SortDomain[E], …` in the sort of `bx`.
    let has_rules = |f| kb.is_entity_constructor(f) && kb.rules_by_functor_iter(f).any(|rid| !kb.is_fact(rid));
    ((kb.cites_a_relation(*functor) || has_rules(*functor))
        && !kb.has_kind(*functor, crate::intern::SymbolKind::Operation)
        && kb.builtin_of(*functor).is_none())
    .then_some(*functor)
}

/// Does `rid`'s body hold a goal's citation marker?
fn holds_goal_marker(kb: &KnowledgeBase, rid: RuleId) -> bool {
    kb.rule_body_nodes(rid).iter().any(|n| occ_holds_goal_marker(kb, n))
}

/// Does this body goal hold a goal's citation marker — itself, or in a connective's proved
/// slot beneath it?
pub(super) fn occ_holds_goal_marker(kb: &KnowledgeBase, goal: &Rc<NodeOccurrence>) -> bool {
    let mut sites = vec![Rc::clone(goal)];
    nested_goals(kb, goal, &mut sites);
    sites.iter().any(|n| goal_marker(kb, n).is_some())
}

/// Does `goal` hold a value the routing paired with its dictionary ([`pack_call_arguments`])?
/// A body holding one was typed by the load that routed it.
pub(super) fn occ_holds_instance_pair(kb: &KnowledgeBase, goal: &Rc<NodeOccurrence>) -> bool {
    let Some(instance) = kb.try_resolve_symbol("anthill.realization.runtime.Instance") else {
        return false;
    };
    let mut stack = vec![Rc::clone(goal)];
    while let Some(n) = stack.pop() {
        let Some(expr) = n.as_expr() else { continue };
        if matches!(expr, Expr::Apply { functor, .. } if *functor == instance) {
            return true;
        }
        for_each_child(expr, |c| stack.push(Rc::clone(c)));
    }
    false
}


/// 077 S3b.6b+ — does `goal`, a goal of `rid`'s own relation, cite it at the clause's own
/// instance: does a bracket on the clause's sort write each parameter it names as that
/// parameter? A bracket that puts one at another type (`Fwd[A = Option[T = A]].go(…)`) cites the
/// relation at another instance, whose `SortDomain`s are not the clause's own, though no column
/// of the goal says so where no column carries the parameter.
fn keeps_its_instance(kb: &mut KnowledgeBase, rid: RuleId, goal: &Rc<NodeOccurrence>) -> bool {
    let Some(rt) = call_recv_type_of(goal).cloned() else {
        return true;
    };
    let Some((_, written)) = sort_application_parts(kb, &rt) else {
        return true;
    };
    let params: Vec<Symbol> = kb.type_param_syms_of(kb.rule_domain(rid)).to_vec();
    written.iter().all(|(key, value)| {
        let value = type_params_as_vars(kb, value);
        params
            .iter()
            .find(|p| kb.local_name_of(**p) == kb.local_name_of(*key))
            .and_then(|p| type_param_global_var(kb, *p))
            .is_some_and(|g| matches!(value, Value::Var(Var::Global(v)) if v == g))
    })
}

/// Does `goal` — a goal of `rid`'s own relation — write each argument at the type the clause
/// gives the head column it binds? Then each of the callee clause's parameters is at the type
/// of the clause's own, and the clause hands on what it took. Every head position must be a
/// variable with a stamped type, and the argument for it must have the same.
fn keeps_its_column_types(kb: &KnowledgeBase, rid: RuleId, goal: &Rc<NodeOccurrence>) -> bool {
    let Some(Expr::Apply {
        pos_args,
        named_args,
        ..
    }) = goal.as_expr()
    else {
        return false;
    };
    let Value::Term { id: head, .. } = kb.rule_head_value(rid) else {
        return false;
    };
    let (head_pos, head_named) = match kb.get_term(*head) {
        Term::Fn {
            pos_args,
            named_args,
            ..
        } => (pos_args.clone(), named_args.clone()),
        _ => (SmallVec::new(), SmallVec::new()),
    };
    if head_pos.len() != pos_args.len() || head_named.len() != named_args.len() {
        return false;
    }
    let stamps = clause_var_stamps(kb, rid);
    let same = |column: TermId, arg: &Rc<NodeOccurrence>| {
        let Term::Var(Var::DeBruijn(d)) = kb.get_term(column) else {
            return false;
        };
        let Some((_, at_head)) = stamps.iter().find(|(seen, _)| seen == d) else {
            return false;
        };
        arg.inferred_type()
            .is_some_and(|at_goal| views_structurally_equal(kb, at_head, &at_goal))
    };
    head_pos.iter().zip(pos_args).all(|(c, a)| same(*c, a))
        && head_named.iter().all(|(k, c)| {
            named_args
                .iter()
                .find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*k))
                .is_some_and(|(_, a)| same(*c, a))
        })
}

/// `body` with each goal riding in its citation marker read as the goal it carries — the clause
/// as written, for a reader outside the resolver (`KnowledgeBase::program_clause`), to which the
/// dictionaries a marker passes are no part of the clause's meaning.
pub(crate) fn body_without_goal_markers(
    kb: &KnowledgeBase,
    body: &[Rc<NodeOccurrence>],
) -> Vec<Rc<NodeOccurrence>> {
    body.iter()
        .map(|g| {
            map_proved_goals(kb, g, &|kb, n| {
                let m = goal_marker(kb, n)?;
                Some(match n.as_expr() {
                    Some(Expr::Apply { type_args, .. }) if !type_args.is_empty() => {
                        with_type_args(m.goal, type_args.clone())
                    }
                    _ => Rc::clone(m.goal),
                })
            })
        })
        .collect()
}

/// `goal`, an application, with the bracket `type_args` in place of its own; `goal` itself
/// where the two are both empty.
fn with_type_args(goal: &Rc<NodeOccurrence>, type_args: Vec<(Option<Symbol>, Value)>) -> Rc<NodeOccurrence> {
    match goal.as_expr() {
        Some(Expr::Apply {
            recv_type,
            functor,
            pos_args,
            named_args,
            type_args: own,
        }) if !(own.is_empty() && type_args.is_empty()) => goal.rebuilt_expr(Expr::Apply {
            recv_type: recv_type.clone(),
            functor: *functor,
            pos_args: pos_args.clone(),
            named_args: named_args.clone(),
            type_args,
        }),
        _ => Rc::clone(goal),
    }
}

