//! Proposal 060 §8 (WI-20261221-KRBX3) — THE LOAD RUNS THE `check` ON EACH VALUE THAT THE
//! PROGRAM WRITES AT A TYPED POSITION. A sort that writes its own `fill` rules may leave out values
//! that its constructors build: over `rule fill(pair(?a, ?b)) :- SortDomainFill[Colour].fill(?a),
//! SortDomainFill[Colour].fill(?b), ?a != ?b` the value `pair(a: red, b: red)` is no `Pair`.
//!
//! WHICH VALUES. A construction of a constructor of such a sort. At a sort whose domain the load
//! makes from the constructors every construction of proven parts is a value, so of a list or of a
//! box of pairs only the pairs are asked. The five sorts of `anthill.prelude` with literals are
//! left out: the library's `check` of each is the test that the typing of a literal makes.
//!
//! WHERE. The positions of [`super::unproved_values`], in a rule's body, in a query and in a
//! constraint; a head with no variable, a fact's; and each construction in the body of an
//! operation or in a constant's value. A variable that `<=>` makes such a construction hands it on
//! to its positions. A typed variable of the rule head does not: the load narrows the value there
//! (`caller_fills::with_narrows`).
//!
//! WHEN. The typing notes the value ([`WrittenValue`]), and [`settle_written_values`] runs the
//! `check` once every rule of the typer's run is elaborated: it holds, and the value is proven; it
//! has no answer, or it waits for a part that the load does not have, and the value is refused.

use super::*;
use crate::kb::resolve::ResolveConfig;
use crate::parse::desugar_target as dt;

/// A construction at a typed position whose `check` the load runs.
#[derive(Clone)]
pub(crate) struct WrittenValue {
    pub(super) value: Rc<NodeOccurrence>,
    /// Its type, the parameters of the clause in it.
    pub(super) ty: Value,
    /// The sort whose `fill` rules the program writes.
    pub(super) sort: Symbol,
    /// The position.
    pub(super) context: TypeErrorContext,
    /// Where it is, and the variable that stands there with this value.
    pub(super) at: crate::span::SourceSpan,
    pub(super) var: Option<Symbol>,
    /// In a body that has no goals: an operation's, or a constant's value.
    pub(super) no_goals: bool,
}

/// The constructor that `occ` applies.
pub(super) fn built_constructor(kb: &KnowledgeBase, occ: &NodeOccurrence) -> Option<Symbol> {
    let functor = match occ.as_expr()? {
        // A name in an operation's body is a `VarRef`.
        Expr::Ref(f) | Expr::Ident(f) | Expr::VarRef { name: f } => *f,
        expr => clause_call_parts(expr)?.0,
    };
    is_construction_functor(kb, functor).then_some(functor)
}

/// Is `occ` a construction: of a constructor, or a literal of a list, a set or a tuple?
pub(super) fn is_construction(kb: &KnowledgeBase, occ: &NodeOccurrence) -> bool {
    matches!(occ.as_expr(), Some(Expr::ListLit(_) | Expr::SetLit(_) | Expr::TupleLit { .. }))
        || built_constructor(kb, occ).is_some()
}

/// The sort that `occ` constructs a value of, where the program writes that sort's `fill` rules.
pub(super) fn constructs_at_written_fill(kb: &KnowledgeBase, occ: &NodeOccurrence) -> Option<Symbol> {
    let functor = built_constructor(kb, occ)?;
    let sort = kb.canonical_sort_sym(kb.sort_of_constructor(functor)?);
    writes_its_fill(kb, sort).then_some(sort)
}

/// Does the program write the `fill` rules of `sort` ([module doc](self))?
pub(super) fn writes_its_fill(kb: &KnowledgeBase, sort: Symbol) -> bool {
    matches!(kb.fill_answer(sort), Some(crate::kb::DomainAnswer::WrittenRules(_)))
        && !crate::kb::load::is_prelude_sort_qn(kb.qualified_name_of(kb.canonical_sort_sym(sort)))
}

/// The outermost constructions in `occ` whose `check` the load runs.
pub(super) fn written_in(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, out: &mut Vec<Rc<NodeOccurrence>>) {
    let Some(expr) = occ.as_expr() else { return };
    if type_written_as_term(kb, expr) || unproved_values::is_quoted_call(kb, expr) {
        return;
    }
    if constructs_at_written_fill(kb, occ).is_some() {
        out.push(Rc::clone(occ));
        return;
    }
    for_each_child(expr, |c| written_in(kb, c, out));
}

/// Notes each construction in the bodies of `ops` and in the values of `constants`: every one is at
/// a parameter, a result, a field or a `let`, and the typer has typed it.
pub(super) fn note_body_values(kb: &mut KnowledgeBase, ops: &[Symbol], constants: &[Symbol]) {
    let bodies: Vec<Rc<NodeOccurrence>> = ops
        .iter()
        .filter_map(|&op| kb.op_body_node(op).cloned())
        .chain(constants.iter().filter_map(|&c| kb.const_body_node(c).cloned()))
        .collect();
    for body in bodies {
        let mut found = Vec::new();
        written_in(kb, &body, &mut found);
        for value in found {
            let sort = constructs_at_written_fill(kb, &value).expect("found as one");
            let params = !kb.type_param_syms_of(sort).is_empty();
            let typed = value.inferred_type().filter(|_| params);
            let ty = typed.unwrap_or_else(|| Value::term(own_application(kb, sort)));
            let context = TypeErrorContext::Construction { ctor: built_constructor(kb, &value).expect("found as one") };
            kb.written_values.push(WrittenValue {
                at: value.span,
                value,
                ty,
                sort,
                context,
                var: None,
                no_goals: true,
            });
        }
    }
}

/// A value with the type of its position.
pub(super) type AtType = (Rc<NodeOccurrence>, Value, TypeErrorContext);

/// What `value`, at the type `want`, is built of, each with the type it stands at, where that type
/// names a sort listed by its `fill` rules: what each branch of an `if` or a `match` gives, the body
/// of a `let` and of a lambda, the elements of a list, the components of a tuple, and the fields of
/// a generic constructor. The type of the whole may say less than that of a part: over `enum Circle
/// requires Shape`, `[s, circle(r: 5)]` is a `List[Shape]`. `None` for a value with no such parts,
/// which is judged as it stands. A field of a closed type is a position of its own.
pub(super) fn parts_at(kb: &mut KnowledgeBase, (value, want, context): &AtType) -> Option<Vec<AtType>> {
    let parts = typed_parts(kb, value, want)?;
    Some(at_listed_sorts(kb, parts, context))
}

/// What `value`, at the type `want`, is built of, each with the type it stands at ([`parts_at`]).
pub(super) fn typed_parts(
    kb: &mut KnowledgeBase,
    value: &Rc<NodeOccurrence>,
    want: &Value,
) -> Option<Vec<(Rc<NodeOccurrence>, Value)>> {
    let mut parts: Vec<(Rc<NodeOccurrence>, Value)> = Vec::new();
    match value.as_expr()? {
        Expr::If { then_branch, else_branch, .. } => {
            parts.extend([then_branch, else_branch].map(|b| (Rc::clone(b), want.clone())));
        }
        Expr::Match { branches, .. } => parts.extend(branches.iter().map(|b| (Rc::clone(&b.body), want.clone()))),
        Expr::Let { body, .. } | Expr::Proof { body, .. } => parts.push((Rc::clone(body), want.clone())),
        Expr::Lambda { body, .. } | Expr::LambdaWithin { body, .. } => {
            let (_, result, _) = arrow_parts(kb, want)?;
            parts.push((Rc::clone(body), result));
        }
        Expr::ListLit(elements) | Expr::SetLit(elements) => elements_at(kb, want, elements, &mut parts)?,
        Expr::TupleLit { positional, named } => components_at(kb, want, positional, named, &mut parts)?,
        expr => {
            let (functor, pos_args, named_args) = clause_call_parts(expr)?;
            // An operation's body holds a literal as its constructor.
            let form = kb.qualified_name_of(functor);
            if [dt::LIST_LITERAL, dt::SET_LITERAL].iter().any(|of| form == dt::qualified(of)) {
                elements_at(kb, want, pos_args, &mut parts)?;
                return Some(parts);
            }
            if form == dt::qualified(dt::TUPLE_LITERAL) {
                components_at(kb, want, pos_args, named_args, &mut parts)?;
                return Some(parts);
            }
            let sort = kb.canonical_sort_sym(kb.sort_of_constructor(functor)?);
            let bindings = match extract_type(kb, want) {
                TypeExtractor::Parameterized { base, bindings } if kb.canonical_sort_sym(base) == sort => bindings,
                _ => return None,
            };
            let mut at = Substitution::new();
            for param in kb.type_param_syms_of(sort).to_vec() {
                let same = |k: Symbol| short_name_of(kb.local_name_of(k)) == short_name_of(kb.local_name_of(param));
                let given = bindings.iter().find(|(k, _)| same(*k)).map(|(_, ty)| ty.clone());
                if let (Some(var), Some(given)) = (type_param_global_var(kb, param), given) {
                    at.bind_value(kb, var, given);
                }
            }
            let fields = kb.entity_field_types(functor)?.to_vec();
            for (i, (field, ty)) in fields.iter().enumerate() {
                if !unproved_values::type_names_a_variable(kb, ty) {
                    continue;
                }
                let named = named_args.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*field));
                if let Some(part) = pos_args.get(i).or(named.map(|(_, a)| a)) {
                    parts.push((Rc::clone(part), walk_type_deep_value(kb, &at, ty)));
                }
            }
        }
    }
    Some(parts)
}

/// Those of `parts` whose type names a sort listed by its `fill` rules.
fn at_listed_sorts(
    kb: &mut KnowledgeBase,
    parts: Vec<(Rc<NodeOccurrence>, Value)>,
    context: &TypeErrorContext,
) -> Vec<AtType> {
    let mut of_term = |ty: Value| {
        let ty = crate::kb::node_occurrence::value_to_term(kb, &ty).ok()?;
        let ty = Value::term(dealias_type(kb, ty));
        unproved_values::names_a_sort_listed_by_its_fill(kb, &ty).then_some(ty)
    };
    parts.into_iter().filter_map(|(e, ty)| Some((e, of_term(ty)?, context.clone()))).collect()
}

/// The elements of a list or a set at the type `want`, each at its first type argument.
fn elements_at(
    kb: &KnowledgeBase,
    want: &Value,
    elements: &[Rc<NodeOccurrence>],
    parts: &mut Vec<(Rc<NodeOccurrence>, Value)>,
) -> Option<()> {
    let ty = element_type(kb, want)?;
    parts.extend(elements.iter().map(|e| (Rc::clone(e), ty.clone())));
    Some(())
}

/// The type of the elements of a list or a set at the type `want`: its first type argument.
pub(super) fn element_type(kb: &KnowledgeBase, want: &Value) -> Option<Value> {
    let TypeExtractor::Parameterized { base, bindings } = extract_type(kb, want) else { return None };
    let of_element = kb.type_param_syms_of(kb.canonical_sort_sym(base)).first().copied()?;
    let same = |k: Symbol| short_name_of(kb.local_name_of(k)) == short_name_of(kb.local_name_of(of_element));
    bindings.iter().find(|(k, _)| same(*k)).map(|(_, ty)| ty.clone())
}

/// The components of a tuple at the type `want`, each at the type of its own.
fn components_at(
    kb: &KnowledgeBase,
    want: &Value,
    positional: &[Rc<NodeOccurrence>],
    named: &[(Symbol, Rc<NodeOccurrence>)],
    parts: &mut Vec<(Rc<NodeOccurrence>, Value)>,
) -> Option<()> {
    let TypeExtractor::NamedTuple(fields) = extract_type(kb, want) else { return None };
    parts.extend(positional.iter().zip(&fields).map(|(e, (_, ty))| (Rc::clone(e), ty.clone())));
    for (name, e) in named {
        let of_name = fields.iter().find(|(k, _)| kb.local_name_of(*k) == kb.local_name_of(*name));
        parts.extend(of_name.map(|(_, ty)| (Rc::clone(e), ty.clone())));
    }
    Some(())
}

/// Where `have` is narrower than `want` at a sort listed by its `fill` rules
/// ([`unproved_values::listed_wider`]).
pub(super) enum Narrower {
    /// A value, which the `check` of `want` tests.
    Value(Symbol),
    /// A function with a narrower result, which nothing tests.
    Function(Symbol),
}

/// What is expected, and what is said, of `value`, an operation's name or a lambda at the function
/// type `want`, where what it declares is at another sort than `want` says, and one of the two is
/// listed by its `fill` rules: it takes a wider value, `operation size(s: Shape) -> Int64` at `(c:
/// Circle) -> Int64`, or it gives a narrower one. The type of the value itself is the one of its
/// position.
pub(super) fn function_at_other_sorts(
    kb: &mut KnowledgeBase,
    value: &Rc<NodeOccurrence>,
    want: &Value,
) -> Option<(String, String)> {
    let written = |p: &Rc<NodeOccurrence>| p.pattern_type_ann().map(|ty| Value::Node(Rc::clone(ty)));
    let takes: Vec<Option<Value>> = match value.as_expr()? {
        Expr::Lambda { param, .. } | Expr::LambdaWithin { param, .. } => match param.as_pattern() {
            Some(Pattern::Tuple { positional, .. }) => positional.iter().map(written).collect(),
            _ => vec![written(param)],
        },
        _ => {
            let op = named_function_value(kb, value)?;
            let info = crate::kb::op_info::lookup_operation_info(kb, op)?;
            info.params.iter().map(|(_, ty)| Some(ty.clone())).collect()
        }
    };
    let (given, asked, _) = arrow_parts(kb, want)?;
    let gives = named_function_value(kb, value).and_then(|op| crate::kb::op_info::lookup_operation_info(kb, op));
    let printed = |kb: &KnowledgeBase, ty: &Value| crate::persistence::print::TermPrinter::new(kb).print_value(ty);
    if let Some(result) = gives.map(|info| info.return_type.clone()) {
        let (have, asked) = (dealiased(kb, &result)?, dealiased(kb, &asked)?);
        if let Some(wider) = unproved_values::listed_wider(kb, have, asked) {
            let (have, want) = (printed(kb, &result), printed(kb, want));
            let said = narrower_function(&format!("function with the result `{have}`"), &want, kb.local_name_of(wider));
            return Some((format!("a function of `{want}`"), said));
        }
    }
    let given = given?;
    let given = match extract_type(kb, &given) {
        TypeExtractor::NamedTuple(fields) if takes.len() != 1 => fields.into_iter().map(|(_, ty)| ty).collect(),
        _ => vec![given],
    };
    let wider = takes.iter().zip(&given).find_map(|(takes, given)| {
        let given = dealiased(kb, given)?;
        let takes = dealiased(kb, takes.as_ref()?)?;
        unproved_values::listed_wider(kb, given, takes)
    })?;
    let wider = kb.local_name_of(wider);
    let said = format!(
        "one with a parameter of `{wider}`: it is given a value of a narrower sort, which the `fill` rules of \
         `{wider}` may leave out, and nothing tests what a function is given",
    );
    Some((format!("a function of `{}`", printed(kb, want)), said))
}

/// `ty` as a term, with no name that it was written by.
fn dealiased(kb: &mut KnowledgeBase, ty: &Value) -> Option<TermId> {
    let ty = crate::kb::node_occurrence::value_to_term(kb, ty).ok()?;
    Some(dealias_type(kb, ty))
}

pub(super) fn narrower_at(kb: &mut KnowledgeBase, have: TermId, want: TermId) -> Option<Narrower> {
    let (of_have, of_want) = (Value::term(have), Value::term(want));
    // `raise(e)` gives no value.
    if matches!(type_head(kb, &of_have), TypeHead::Nothing) {
        return None;
    }
    if let (Some((_, h_result, _)), Some((_, w_result, _))) = (arrow_parts(kb, &of_have), arrow_parts(kb, &of_want)) {
        let have = dealiased(kb, &h_result)?;
        let want = dealiased(kb, &w_result)?;
        return unproved_values::listed_wider(kb, have, want).map(Narrower::Function);
    }
    let wider = unproved_values::listed_wider(kb, have, want)?;
    // A type with no test is proven by the typechecking alone.
    type_provides(kb, want, crate::kb::fill_derive::DomainMember::Check).then_some(Narrower::Value(wider))
}

/// The refusal of each value in the bodies of `ops` and in the values of `constants` that stands at
/// a type which names a sort with no constructors and with `fill` rules of its own, where the value
/// is of a sort that refines it: neither has a goal that tests it. Each with its file. A construction
/// is noted, for the load to run its `check`.
pub(super) fn narrower_body_values(
    kb: &mut KnowledgeBase,
    ops: &[Symbol],
    constants: &[Symbol],
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    if !kb.a_sort_writes_its_fill() {
        return Vec::new();
    }
    let mut at: Vec<AtType> = Vec::new();
    let mut bodies: Vec<Rc<NodeOccurrence>> = Vec::new();
    for &op in ops {
        let Some(body) = kb.op_body_node(op).cloned() else { continue };
        if let Some(info) = crate::kb::op_info::lookup_operation_info(kb, op) {
            let context = TypeErrorContext::OperationReturn { op_name: op, surface: None };
            at.push((Rc::clone(&body), info.return_type.clone(), context));
        }
        bodies.push(body);
    }
    for &name in constants {
        let Some(body) = kb.const_body_node(name).cloned() else { continue };
        if let Some(ty) = kb.const_type(name).cloned() {
            at.push((Rc::clone(&body), ty, TypeErrorContext::ConstValue { name }));
        }
        bodies.push(body);
    }
    for body in bodies {
        let mut stack = vec![body];
        while let Some(node) = stack.pop() {
            let Some(expr) = node.as_expr() else { continue };
            for_each_child(expr, |c| stack.push(Rc::clone(c)));
            if let Expr::Let { pattern, value, .. } = expr {
                if let Some(written) = pattern.pattern_type_ann() {
                    let var = instances::pattern_var(pattern).unwrap_or_else(|| kb.intern("_"));
                    let ty = Value::Node(Rc::clone(written));
                    at.push((Rc::clone(value), ty, TypeErrorContext::LetBinding { var }));
                }
                continue;
            }
            let Some((functor, pos_args, named_args)) = clause_call_parts(expr) else { continue };
            let columns = match crate::kb::op_info::lookup_operation_info(kb, functor) {
                Some(info) => info.params.clone(),
                None => kb.entity_field_types(functor).unwrap_or_default().to_vec(),
            };
            for (i, (name, ty)) in columns.into_iter().enumerate() {
                let named = named_args.iter().find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(name));
                let Some(arg) = pos_args.get(i).or(named.map(|(_, a)| a)) else { continue };
                let context = match kb.entity_field_types(functor) {
                    Some(_) => TypeErrorContext::EntityField { entity: functor, field: name },
                    None => TypeErrorContext::OperationArgument { op_name: functor, param: name },
                };
                at.push((Rc::clone(arg), ty, context));
            }
        }
    }
    let mut refused: Vec<(TypeError, Option<crate::span::SourceId>)> = Vec::new();
    while let Some(here) = at.pop() {
        if let Some((expected, actual)) = function_at_other_sorts(kb, &here.0, &here.1) {
            let (value, _, context) = here;
            let error = TypeError::Other { site: TypeError::here(), span: Some(value.span.span), context, expected, actual };
            refused.push((error, Some(value.span.source)));
            continue;
        }
        if let Some(parts) = parts_at(kb, &here) {
            at.extend(parts);
            continue;
        }
        let (value, ty, context) = here;
        let Some(have) = value.inferred_type() else { continue };
        let (Ok(have), Ok(want)) = (
            crate::kb::node_occurrence::value_to_term(kb, &have),
            crate::kb::node_occurrence::value_to_term(kb, &ty),
        ) else {
            continue;
        };
        let (have, want) = (dealias_type(kb, have), dealias_type(kb, want));
        let Some(narrower) = narrower_at(kb, have, want) else { continue };
        let (wider, what) = match narrower {
            Narrower::Value(sort) if is_construction(kb, &value) => {
                let (at, ty) = (value.span, Value::term(want));
                kb.written_values.push(WrittenValue { value, ty, sort, context, at, var: None, no_goals: true });
                continue;
            }
            Narrower::Value(wider) => (wider, "value"),
            Narrower::Function(wider) => (wider, "function"),
        };
        let printer = crate::persistence::print::TermPrinter::new(kb);
        let (have, want) = (printer.print_term(have), printer.print_term(want));
        let wider = kb.local_name_of(wider);
        let error = TypeError::Other {
            site: TypeError::here(),
            span: Some(value.span.span),
            context,
            expected: format!("a {what} of `{want}`"),
            actual: match what {
                "value" => format!(
                    "a `{have}`, which the `fill` rules of `{wider}` may leave out, and an operation has no goals \
                     that test it: pass a value of `{want}`",
                ),
                _ => narrower_function(&format!("`{have}`"), &want, wider),
            },
        };
        // A value may stand at two positions: a `let`'s, and that of the `let` itself.
        refused.push((error, Some(value.span.source)));
    }
    refused.reverse();
    refused
}

/// What is said of the function `have` at the function type `want`.
pub(super) fn narrower_function(have: &str, want: &str, wider: &str) -> String {
    format!(
        "a {have}: it gives a value of a narrower sort, which the `fill` rules of `{wider}` may leave out, and \
         nothing tests what a function gives: pass a function of `{want}`",
    )
}

/// What the `check` of a written value says at load.
enum Verdict {
    Holds,
    Fails,
    /// It depends on what the load does not have, or could not be run.
    Waits,
}

/// The values noted from `mark` on, each asked of its `check`, and the refusal of each that is not
/// proven, with its file. `said`: the places of the errors that the load has already. A goal refused
/// for a type that it leaves open is not refused again for a value of which the load cannot tell.
pub(super) fn settle_written_values(
    kb: &mut KnowledgeBase,
    mark: usize,
    said: &[(crate::span::SourceId, crate::span::Span)],
) -> Vec<(TypeError, Option<crate::span::SourceId>)> {
    let noted = kb.written_values.split_off(mark.min(kb.written_values.len()));
    let mut asked: Vec<(String, crate::span::SourceSpan)> = Vec::new();
    let mut refused = Vec::new();
    for w in noted {
        let text = kb.source_text(w.value.span).map(|t| t.split_whitespace().collect::<Vec<_>>().join(" "));
        // A head's term carries no place.
        let text = text.unwrap_or_else(|| {
            crate::persistence::print::TermPrinter::quoting_source(kb).print_value(&Value::Node(Rc::clone(&w.value)))
        });
        // A clause may be typed more than once.
        if asked.contains(&(text.clone(), w.at)) {
            continue;
        }
        asked.push((text.clone(), w.at));
        let verdict = verdict(kb, &w);
        if matches!(verdict, Verdict::Holds) {
            continue;
        }
        let holds_it = |at: &crate::span::Span| at.start <= w.at.span.start && w.at.span.end <= at.end;
        if matches!(verdict, Verdict::Waits) && said.iter().any(|(s, at)| *s == w.at.source && holds_it(at)) {
            continue;
        }
        let sort = kb.local_name_of(w.sort).to_string();
        let value = match w.var {
            Some(var) => format!("`{text}`, the value of `?{}`,", kb.local_name_of(var)),
            None => format!("`{text}`,"),
        };
        let actual = match verdict {
            Verdict::Fails if writes_its_check(kb, w.sort) => format!("{value} which the `check` of `{sort}` refuses"),
            Verdict::Fails => format!("{value} which the `fill` rules of `{sort}` leave out"),
            _ if w.no_goals => format!(
                "{value} of which the load cannot tell whether it is a `{sort}`, and an operation has no goals that \
                 test it: build it in a rule, `rule r(…, ?r: {sort}) :- ?r <=> …`",
            ),
            _ if !tests_when_it_runs(kb, &w.ty) => format!(
                "{value} of which the load cannot tell whether it is a `{sort}`, and its type provides no \
                 `SortDomain`, so nothing can test it when the program runs: write a value of which the load can tell",
            ),
            _ => format!(
                "{value} of which the load cannot tell whether it is a `{sort}`: narrow it with \
                 `SortDomain[{sort}].narrowAndFill(…, ?v)`, and pass `?v`",
            ),
        };
        let error = TypeError::Other {
            site: TypeError::here(),
            span: Some(w.at.span),
            context: w.context,
            expected: format!("a value of `{sort}`"),
            actual,
        };
        refused.push((error, Some(w.at.source)));
    }
    refused
}

/// Does the type `ty` provide a `SortDomain`, whose `narrowAndFill` tests a value when the program runs?
fn tests_when_it_runs(kb: &mut KnowledgeBase, ty: &Value) -> bool {
    use crate::kb::fill_derive::DomainMember;
    let Ok(ty) = crate::kb::node_occurrence::value_to_term(kb, ty) else { return true };
    let ty = dealias_type(kb, ty);
    type_provides(kb, ty, DomainMember::Check)
}

/// Does `sort` write its `check`, where the load makes the one of a sort that writes its `fill` alone?
fn writes_its_check(kb: &KnowledgeBase, sort: Symbol) -> bool {
    kb.domain_rules(sort).is_some_and(|rules| rules.check.is_some())
        && kb.made_provision_at(sort, crate::kb::fill_derive::DomainMember::Check).is_none()
}

/// Runs `SortDomain[T].check(value, [], ?open)`: the variables of the value, and each part that is
/// computed, are new variables, and an answer that gives one of them a value is no proof.
fn verdict(kb: &mut KnowledgeBase, w: &WrittenValue) -> Verdict {
    use crate::kb::fill_derive::DomainMember;
    let (Some(check), Some(nil), Some(spec), Some(any)) = (
        kb.try_resolve_symbol(SORT_DOMAIN_CHECK),
        kb.try_resolve_symbol("anthill.prelude.List.nil"),
        DomainMember::Check.spec(kb),
        kb.try_resolve_symbol("anthill.prelude.Bool"),
    ) else {
        return Verdict::Holds;
    };
    let Some(key) = spec_carrier_param_or_sole(kb, spec) else { return Verdict::Holds };
    let Ok(ty) = crate::kb::node_occurrence::value_to_term(kb, &w.ty) else { return Verdict::Waits };
    let ty = dealias_type(kb, ty);
    // A type with no test, at a function type for one: the goals of its `fill` rules that are no
    // `fill` goals say which constructions it leaves out (proposal 077.1 §7).
    if type_vars_of(kb, &Value::term(ty)).is_empty() && !type_provides(kb, ty, DomainMember::Check) {
        return verdict_of_goals(kb, &w.value);
    }
    // A part at a type parameter is a variable, which no `check` reads: any type stands for it.
    let any = kb.make_sort_ref(any);
    let ty = rewrite_term_leaves(kb, ty, &|kb, leaf| matches!(kb.get_term(leaf), Term::Var(_)).then_some(any));
    let mut vars: Vec<(Option<u32>, VarId)> = Vec::new();
    let value = opened(kb, &w.value, &mut vars);
    let site = &w.value;
    let node = |e: Expr| NodeOccurrence::new_expr(e, site.span, site.owner);
    let name = kb.intern("open");
    let open = kb.fresh_var(name);
    let base = kb.make_sort_ref(spec);
    let at = parameterized_value(kb, base, &[(key, Value::term(ty))], site.span, site.owner);
    let goal = node(Expr::Apply {
        functor: check,
        pos_args: vec![value, node(Expr::Ref(nil)), node(Expr::Var(Var::Global(open)))],
        named_args: Vec::new(),
        type_args: Vec::new(),
        recv_type: Some(at),
    });
    let Some(Ok(goal)) = lower_concrete_member_goal(kb, &goal) else { return Verdict::Waits };
    asked(kb, vec![Value::Node(goal)], &vars)
}

/// What the goals of the `fill` rules of its sort that are no `fill` goals say of the construction
/// `value`, and of each construction in it of a sort that writes such rules.
fn verdict_of_goals(kb: &mut KnowledgeBase, value: &Rc<NodeOccurrence>) -> Verdict {
    use crate::kb::resolve::BuiltinTag;
    let mut parts = Vec::new();
    for_each_child(value.as_expr().expect("a construction"), |c| written_in(kb, c, &mut parts));
    let mut all = Verdict::Holds;
    for part in &parts {
        match verdict_of_goals(kb, part) {
            Verdict::Holds => {}
            Verdict::Fails => return Verdict::Fails,
            Verdict::Waits => all = Verdict::Waits,
        }
    }
    let sort = constructs_at_written_fill(kb, value).expect("noted as one");
    let (Some(syms), Some(fd)) = (kb.sort_domain_member_syms(), find_dictionary_symbol(kb)) else {
        return Verdict::Waits;
    };
    let Some(fill) = kb.rule_member(sort, syms.fill_spec, syms.fill) else { return Verdict::Waits };
    let unify = kb.unify_functor();
    let mut vars: Vec<(Option<u32>, VarId)> = Vec::new();
    let value = opened(kb, value, &mut vars);
    let mut says = Verdict::Fails;
    for rid in kb.rules_by_functor(fill.relation) {
        let Some(head) = kb.rule_head_value(rid).pos_arg(kb, 0).map(|a| a.to_value()) else { continue };
        let name = kb.intern("part");
        let fresh: Vec<VarId> = kb.rule_globals(rid).to_vec().iter().map(|_| kb.fresh_var(name)).collect();
        let Ok(head) = crate::kb::node_occurrence::value_to_term(kb, &head) else { return Verdict::Waits };
        let mut of_value: HashSet<u32> = debruijn_vars(kb, head).into_iter().collect();
        parts_built_in_body(kb, unify, &kb.rule_body_nodes(rid).to_vec(), &mut of_value);
        let head = kb.term_from_debruijn(head, &fresh);
        let head = NodeOccurrence::new_expr(Expr::Spliced(Value::term(head)), value.span, value.owner);
        let mut goals = vec![NodeOccurrence::new_expr(
            Expr::Apply {
                functor: unify,
                pos_args: vec![head, Rc::clone(&value)],
                named_args: Vec::new(),
                type_args: Vec::new(),
                recv_type: None,
            },
            value.span,
            value.owner,
        )];
        for goal in kb.rule_body_nodes(rid).to_vec() {
            // The `fill` of a part, and the reads of the `SortDomainFill` that it takes.
            let of_part = match goal.as_expr().and_then(clause_call_parts) {
                Some((f, [_, x, ..], _)) if kb.builtin_of(f) == Some(BuiltinTag::ApplyDomain) => {
                    x.var_key(kb).is_some_and(|d| of_value.contains(&d))
                }
                _ => false,
            };
            if !of_part && requirement_read_out(kb, fd, &goal).is_none() {
                goals.push(crate::kb::node_occurrence::open_debruijn_node(kb, &goal, &fresh));
            }
        }
        match asked(kb, goals.into_iter().map(Value::Node).collect(), &vars) {
            Verdict::Holds => return all,
            Verdict::Fails => {}
            Verdict::Waits => says = Verdict::Waits,
        }
    }
    says
}

/// Takes into `parts`, variables of the value that the head of a `fill` rule gives, those of each
/// construction that the body makes one of them: `?a` and `?b` in `rule fill(?x) :- ?x <=> pair(?a,
/// ?b), …`, which says what `rule fill(pair(?a, ?b)) :- …` says.
fn parts_built_in_body(kb: &KnowledgeBase, unify: Symbol, body: &[Rc<NodeOccurrence>], parts: &mut HashSet<u32>) {
    fn vars_built_in(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, out: &mut HashSet<u32>) {
        if let Some(d) = occ.var_key(kb) {
            out.insert(d);
        } else if is_construction(kb, occ) {
            for_each_child(occ.as_expr().expect("a construction"), |c| vars_built_in(kb, c, out));
        }
    }
    let joins: Vec<_> = body
        .iter()
        .filter_map(|g| match g.as_expr().and_then(clause_call_parts) {
            Some((f, [a, b], _)) if f == unify => Some((Rc::clone(a), Rc::clone(b))),
            _ => None,
        })
        .collect();
    loop {
        let before = parts.len();
        for (a, b) in &joins {
            for (side, other) in [(a, b), (b, a)] {
                if side.var_key(kb).is_some_and(|d| parts.contains(&d)) {
                    vars_built_in(kb, other, parts);
                }
            }
        }
        if parts.len() == before {
            return;
        }
    }
}

/// What the answers to `goals` say; `vars`, the parts of the value that the load does not have: an
/// answer that gives one of them a value, or makes two of them one, is no proof.
fn asked(kb: &mut KnowledgeBase, goals: Vec<Value>, vars: &[(Option<u32>, VarId)]) -> Verdict {
    let query = crate::kb::TypedQuery::typers_own(goals);
    let (answers, stats) = kb.resolve_typed_with_stats(&query, &ResolveConfig::default());
    let free = |kb: &KnowledgeBase, s: &crate::kb::resolve::Solution| {
        let mut ends = HashSet::new();
        vars.iter().all(|(_, v)| {
            let mut end = *v;
            while let Some(given) = s.subst.resolve_as_value(end) {
                match given.head(kb) {
                    ViewHead::Var(Var::Global(next)) if next != end => end = next,
                    ViewHead::Var(_) => break,
                    _ => return false,
                }
            }
            ends.insert(end)
        })
    };
    if answers.iter().any(|s| s.is_definite() && free(kb, s)) {
        return Verdict::Holds;
    }
    if answers.is_empty() && !stats.truncated && stats.errors.is_empty() {
        return Verdict::Fails;
    }
    Verdict::Waits
}

/// What the `check` of `ty` says of `value`, a value that the program has when it runs; `None` where
/// `ty` names a type parameter or provides no `SortDomain`, and where the `check` waits.
pub(crate) fn holds_at_type(kb: &mut KnowledgeBase, ty: &Value, value: &Value) -> Option<bool> {
    use crate::kb::fill_derive::DomainMember;
    let check = kb.try_resolve_symbol(APPLY_CHECK_GOAL)?;
    let ty = crate::kb::node_occurrence::value_to_term(kb, ty).ok()?;
    let ty = Value::term(dealias_type(kb, ty));
    let Value::Term { id, .. } = ty else { return None };
    if !type_vars_of(kb, &ty).is_empty()
        || value_contains_projection(kb, &ty)
        || !type_provides(kb, id, DomainMember::Check)
    {
        return None;
    }
    let goal = Value::Entity { functor: check, pos: vec![ty, value.clone()].into(), named: Vec::new().into() };
    match asked(kb, vec![goal], &[]) {
        Verdict::Holds => Some(true),
        Verdict::Fails => Some(false),
        Verdict::Waits => None,
    }
}

/// `occ` with a new variable in place of each of its variables and of each part that is no
/// construction and no literal.
fn opened(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    vars: &mut Vec<(Option<u32>, VarId)>,
) -> Rc<NodeOccurrence> {
    let key = occ.var_key(kb);
    let built = match occ.as_expr() {
        Some(Expr::ListLit(_) | Expr::SetLit(_) | Expr::TupleLit { .. } | Expr::Const(_)) => true,
        Some(_) => built_constructor(kb, occ).is_some(),
        None => return Rc::clone(occ),
    };
    if let Some(Expr::Ident(f) | Expr::VarRef { name: f }) = occ.as_expr().filter(|_| built) {
        return NodeOccurrence::new_expr(Expr::Ref(*f), occ.span, occ.owner);
    }
    // An operation's name, a function value.
    if let Some(op) = named_function_value(kb, occ).filter(|_| key.is_none() && !built) {
        return NodeOccurrence::new_expr(Expr::Ref(op), occ.span, occ.owner);
    }
    if key.is_none() && built {
        let mut children = Vec::new();
        for_each_child(occ.as_expr().expect("an expression"), |c| children.push(Rc::clone(c)));
        let children: Vec<_> = children.iter().map(|c| opened(kb, c, vars)).collect();
        return crate::kb::simp_rewrite::reassemble(occ, &children);
    }
    let known = vars.iter().find(|(k, _)| key.is_some() && *k == key).map(|(_, v)| *v);
    let var = known.unwrap_or_else(|| {
        let name = kb.intern("part");
        let var = kb.fresh_var(name);
        vars.push((key, var));
        var
    });
    NodeOccurrence::new_expr(Expr::Var(Var::Global(var)), occ.span, occ.owner)
}
