use std::cell::RefCell;
use std::rc::Rc;

use anthill_core::eval::Value;
use anthill_core::kb::execute::ExecuteOptions as CoreExecuteOptions;
use anthill_core::kb::resolve::{ResolveConfig, SearchStream};
use anthill_core::kb::term::{Literal, Term as CoreTerm, TermId, Var, VarId};
use anthill_core::kb::term_view::TermView;
use anthill_core::kb::KnowledgeBase;

use crate::prelude::{Modifiable, Stream, Type};
use crate::reflect::*;
use anthill_core::kb::reflect_reader as reader;

/// A reflect reader's result, for a host `KB` method with no error channel — the
/// generated trait returns the bare record list. A read the extent seam refused (a
/// bodied rule under a reflect functor, WI-20260923-9R5HN) or a failed mounted source
/// is therefore a LOUD host failure naming the method, where the interpreter's twin
/// answers `EvalError::KbReadFailed`.
fn host_read<T>(method: &str, read: Result<T, reader::ReflectReadError>) -> T {
    read.unwrap_or_else(|e| panic!("KB.{method}: {e}"))
}

// ── Boundary helpers (WI-540) ───────────────────────────────────
//
// The reflect API speaks `Term` (= `ReflectTerm`) and `Symbol` (=
// `ReflectSymbol`); the internal `Value` / `TermId` / `intern::Symbol` are
// converted here, only inside the impl. `Value` never appears in a signature.

/// Lift an internal `Value` into the reflect `Term`.
#[inline]
fn rterm(v: Value) -> Term {
    ReflectTerm::new(v)
}

/// Lift a KB-resident hash-consed `TermId` into the reflect `Term`.
#[inline]
fn term(id: TermId) -> Term {
    ReflectTerm::new(Value::term(id))
}

/// Map a core [`Literal`] to its host [`LiteralRepr`] (struct-variant form).
/// A `BigInt` maps to the first-class `BigIntLiteral` (WI-543) — carrier-
/// faithful, so it is no longer indistinguishable from a real string.
fn literal_to_repr(lit: Literal) -> LiteralRepr {
    match lit {
        Literal::String(s) => LiteralRepr::StringLiteral { value: s },
        Literal::Int(n) => LiteralRepr::IntLiteral { value: n },
        Literal::BigInt(n) => LiteralRepr::BigIntLiteral { value: n },
        Literal::Float(f) => LiteralRepr::FloatLiteral { value: f.into() },
        Literal::Bool(b) => LiteralRepr::BoolLiteral { value: b },
    }
}

/// Inverse of [`literal_to_repr`]: a host [`LiteralRepr`] → core [`Literal`].
/// Total (the enum is closed); a `Float` widens back through `OrderedFloat`.
fn repr_to_literal(r: LiteralRepr) -> Literal {
    match r {
        LiteralRepr::IntLiteral { value } => Literal::Int(value),
        LiteralRepr::BigIntLiteral { value } => Literal::BigInt(value),
        LiteralRepr::FloatLiteral { value } => Literal::Float(value.into()),
        LiteralRepr::StringLiteral { value } => Literal::String(value),
        LiteralRepr::BoolLiteral { value } => Literal::Bool(value),
    }
}

/// Host realization of [`reader::ReifyBuilder`]: emits the generated [`TermRepr`]
/// enum. A `Ref`/`Fn` name rides as a `Symbol` (the spec types it so). Stateless
/// — all carrier state is in the emitted `TermRepr`.
struct TermReprBuilder;

impl reader::ReifyBuilder for TermReprBuilder {
    type Repr = TermRepr;

    fn on_literal(&mut self, _kb: &mut KnowledgeBase, lit: Literal) -> TermRepr {
        TermRepr::ConstRepr {
            value: literal_to_repr(lit),
        }
    }

    fn on_var(&mut self, _kb: &mut KnowledgeBase, name: String) -> TermRepr {
        TermRepr::VarRepr { name }
    }

    fn on_ref(&mut self, _kb: &mut KnowledgeBase, name: anthill_core::intern::Symbol) -> TermRepr {
        TermRepr::RefRepr {
            name: ReflectSymbol::new(name),
        }
    }

    fn on_fn(
        &mut self,
        _kb: &mut KnowledgeBase,
        functor: anthill_core::intern::Symbol,
        args: Vec<TermRepr>,
    ) -> TermRepr {
        TermRepr::FnRepr {
            name: ReflectSymbol::new(functor),
            args,
        }
    }
}

/// Host realization of [`reader::ReflectReader`]: classifies the generated
/// [`TermRepr`] enum. Infallible — the enum is closed and every variant maps to
/// a [`reader::ReflectShape`] (a `QuotedRepr` decodes to a `Const` string, the
/// bridge peer of the interpreter reader). Names ride as `Symbol`.
impl reader::ReflectReader for TermRepr {
    type Error = std::convert::Infallible;

    fn classify(
        self,
        _kb: &KnowledgeBase,
    ) -> Result<reader::ReflectShape<Self>, std::convert::Infallible> {
        Ok(match self {
            TermRepr::ConstRepr { value } => reader::ReflectShape::Const(repr_to_literal(value)),
            TermRepr::VarRepr { name } => reader::ReflectShape::Var(name),
            TermRepr::RefRepr { name } => reader::ReflectShape::Ref(name.symbol()),
            TermRepr::FnRepr { name, args } => reader::ReflectShape::Fn(name.symbol(), args),
            TermRepr::QuotedRepr { source, .. } => {
                reader::ReflectShape::Const(Literal::String(source))
            }
        })
    }
}

/// Build a fieldful `Value::Entity` (no positional args) — the record shape the
/// reflect `LogicalQuery.*` constructors take. Used by the WI-549 guard reifier.
#[inline]
fn lq_entity(
    functor: anthill_core::intern::Symbol,
    named: Vec<(anthill_core::intern::Symbol, Value)>,
) -> Value {
    Value::Entity {
        functor,
        pos: Vec::new().into(),
        named: named.into(),
    }
}

// ── KbBridge ────────────────────────────────────────────────────

pub struct KbBridge {
    pub kb: Rc<RefCell<KnowledgeBase>>,
}

/// The generated `trait KB: Modifiable` — the host bridge is a `Modifiable`
/// resource (marker only; runtime dispatch lives in anthill-core).
impl Modifiable for KbBridge {}

impl KbBridge {
    pub fn new(kb: KnowledgeBase) -> Self {
        Self {
            kb: Rc::new(RefCell::new(kb)),
        }
    }

    /// Lift a name `TermId` (a `Ref`/`Ident`) into the reflect `Symbol`. A
    /// non-ref carrier is interned by its display name (names are references in
    /// practice, so this is a defensive fallback).
    fn sym_of(&self, tid: TermId) -> Symbol {
        let direct = {
            let kb = self.kb.borrow();
            match kb.get_term(tid) {
                CoreTerm::Ref(s) | CoreTerm::Ident(s) => Some(*s),
                _ => None,
            }
        };
        let sym = match direct {
            Some(s) => s,
            None => {
                let name = reader::term_display_name(&self.kb.borrow(), tid);
                self.kb.borrow_mut().intern(&name)
            }
        };
        ReflectSymbol::new(sym)
    }

    /// Reify any [`TermView`] carrier — a hash-consed `TermId` / `Value::Term`,
    /// a `Value::Node` occurrence, a `Value::Entity`, or a value-level `Var` —
    /// to a flat [`TermRepr`]. The single reifier behind both `KB::reify` and
    /// `KB::rules`, via the shared [`reader::reify_walk`] parameterized by
    /// [`TermReprBuilder`] (the interpreter drives the same walk with its own
    /// `Value`-tree builder). Functor/ref names ride as `Symbol` (the spec types
    /// them so); a functor-less aggregate or opaque value in a term slot panics
    /// loudly.
    fn reify_view<V: TermView>(&self, view: &V) -> TermRepr {
        reader::reify_walk(&mut self.kb.borrow_mut(), view, &mut TermReprBuilder)
    }

    /// Decode an operation parameter's `FieldInfo` record into the reflect struct, read
    /// through the view on whichever carrier it rides — a record whose type is an
    /// occurrence is no term. `name` is the name as written, `_` when absent; `type_name`
    /// falls back to the record itself (mirrors the prior inline `operations` params decode).
    fn field_info_of(&self, record: &Value) -> FieldInfo {
        let field = |key: &str| {
            let kb = self.kb.borrow();
            let sym = kb.lookup_symbol(key)?;
            record.named_arg(&kb, sym).map(|c| c.to_value())
        };
        let name = match field("name").map(|v| v.head(&*self.kb.borrow())) {
            Some(anthill_core::kb::term_view::ViewHead::Const(Literal::String(name))) => name,
            _ => "_".to_owned(),
        };
        FieldInfo {
            name,
            type_name: rterm(field("type_name").unwrap_or_else(|| record.clone())),
        }
    }

    /// The already-resolved functor symbol of a by-reference `Type` argument
    /// (WI-632). A `sort`/`entity` reflect op takes the sort BY REFERENCE — the
    /// `Type` carrier wraps a `Value` resolved to its qualified functor at the
    /// caller's write site — so extraction is a pure `type_value_decl` read (the
    /// `facts_of` precedent), the declaration even where the type carries an entity's
    /// type face. Panics loudly on a non-reference: these
    /// `Vec`-returning surfaces have no error channel. `op` names the caller for
    /// the diagnostic.
    fn ref_functor(&self, sort: &Type, op: &str) -> anthill_core::intern::Symbol {
        anthill_core::eval::type_value_decl(&self.kb.borrow(), sort.value()).unwrap_or_else(|| {
            panic!(
                "KB.{op}: argument is not an entity/sort reference (expected a \
                 Ref / Fn / Entity carrier that names a functor)"
            )
        })
    }

    /// Given an already-resolved entity functor, return its field-name symbols.
    /// Prefers the declared entity schema (the `entity_field_types` registry,
    /// WI-515); falls back to inferring the field set from an existing fact with
    /// that functor. `None` means "no declared entity and no matching fact" —
    /// the caller then emits its positional fallback goal. WI-632: the functor
    /// arrives resolved by reference (the caller's `value_functor` extraction),
    /// so there is no name-string resolution and no short-name ambiguity here —
    /// the WI-631 loud-ambiguity stopgap is subsumed at the write site.
    fn find_entity_schema(
        &self,
        functor: anthill_core::intern::Symbol,
    ) -> Option<Vec<anthill_core::intern::Symbol>> {
        let kb = self.kb.borrow();
        if let Some(fields) = kb.entity_field_types(functor) {
            return Some(fields.iter().map(|&(sym, _)| sym).collect());
        }
        let rows = kb
            .read_facts(
                functor,
                &[],
                anthill_core::kb::extent::BodiedRulePolicy::Refuse,
            )
            .unwrap_or_else(|e| panic!("KB.fields: {e}"));
        for row in rows {
            // The fact's fields, read through the view on whichever carrier it rides.
            // Read off a term alone, a relation whose facts all held an occurrence had
            // no schema here, and its query fell to the arity-1 goal below, which
            // matches none of them (MEASURED: `OperationInfo` with every parameter
            // type an occurrence answered zero rows).
            match row.head(&kb) {
                anthill_core::kb::term_view::ViewHead::Functor { .. } => {
                    return Some(row.named_keys(&kb))
                }
                // WI-20260902-CZJ2N — a NULLARY fact head is stored bare, and its
                // schema is the EMPTY field list. Without this arm the scan answered
                // `None`, and `query_to_goals`' `None` branch then builds an ARITY-1
                // goal (`Fn{f, [?_query]}`) that cannot match the stored `Ref(f)` — so
                // `KB.query` over an undeclared 0-ary fact functor returned zero rows
                // where the `Fn` arm used to answer `Some(vec![])` and build a correct
                // 0-ary goal.
                anthill_core::kb::term_view::ViewHead::Ident(_) => return Some(Vec::new()),
                _ => {}
            }
        }
        None
    }

    /// Convert a `LogicalQuery` to goal [`Value`]s and a `ResolveConfig`.
    ///
    /// **THE STREAM IS A BAG OF PROOFS** (WI-FFPGD), so `dedup_answers` is OFF.
    /// This is the SECOND producer of `KB.execute`'s semantics — core's
    /// [`KnowledgeBase::execute_typed_logical_query`] is the other, and it says the same
    /// thing at its own site. `KB.execute` is typed `Stream[Solution]` and a
    /// `Relation` is an unordered bag whose multiplicity is its proof count
    /// (proposal 052), so a query-level answer projection would make `union(r, r)`
    /// yield one row here while the interpreter face yields two — one spec, two
    /// answers. Found by `/code-review`: the first census of this seam covered
    /// `anthill-core/src` only, and this producer builds its goals through
    /// `query_to_goals` rather than core's `lower_query`, so it never touched the
    /// function that carries the decision. That duplication is the standing reason
    /// the two can drift; it predates this and is not fixed here.
    fn query_to_goals_and_config(
        &self,
        query: &LogicalQuery,
    ) -> Result<(Vec<Value>, ResolveConfig), ResolveStreamFailure> {
        let mut config = ResolveConfig {
            dedup_answers: false,
            ..ResolveConfig::default()
        };
        let goals = self.query_to_goals(query, &mut config)?;
        Ok((goals, config))
    }

    /// The stream `KB.execute` and `KB.execute_with` hand out: `query`'s goals run at
    /// `options`' budget.
    fn execute_at(
        &self,
        query: &LogicalQuery,
        options: &CoreExecuteOptions,
    ) -> Result<Box<dyn Stream<Solution, ResolveStreamFailure>>, ResolveStreamFailure> {
        let (goals, mut config) = self.query_to_goals_and_config(query)?;
        config.max_depth = options.max_depth;
        config.max_steps = options.max_steps;
        // A query assembled at run time is typed where it runs, as a written query is, as the
        // interpreter's face of `KB.execute` types it (`KnowledgeBase::type_query_values`, 077
        // S3.5c), and refused the way it raises a refusal: `malformed_query`, naming what
        // refuses it.
        let query = self
            .kb
            .borrow_mut()
            .type_query_values(goals)
            .map_err(|e| ResolveStreamFailure::MalformedQuery { detail: e.to_string() })?;
        let stream = self.kb.borrow().resolve_lazy(&query, &config);
        Ok(Box::new(SearchStreamAdapter::over(&self.kb, Pending::Search(stream))))
    }

    /// Recursively convert a `LogicalQuery` into goal [`Value`]s. A
    /// `PatternQuery`'s `Term` carries an internal `Value` (occurrence-faithful)
    /// reached directly by the typing (`type_query_values`).
    fn query_to_goals(
        &self,
        query: &LogicalQuery,
        config: &mut ResolveConfig,
    ) -> Result<Vec<Value>, ResolveStreamFailure> {
        match query {
            LogicalQuery::EmptyQuery => Ok(vec![]),
            LogicalQuery::PatternQuery { term } => Ok(vec![term.value().clone()]),
            LogicalQuery::SortQuery { sort } => {
                // WI-632: `sort` is a by-reference `Term` (a `Ref` resolved at the
                // caller's write site); extract its already-qualified functor via
                // the shared `value_functor` — no name-string resolution.
                let functor = anthill_core::eval::type_value_decl(&self.kb.borrow(), sort.value())
                    .ok_or_else(|| ResolveStreamFailure::MalformedQuery {
                        detail: "KB.sort_query: `sort` is not a sort reference (expected a \
                                 Ref / Fn / Entity carrier that names a functor)"
                            .to_string(),
                    })?;
                let field_syms = self.find_entity_schema(functor);

                let mut kb = self.kb.borrow_mut();
                match field_syms {
                    Some(field_syms) => {
                        let named_args_vec: Vec<(anthill_core::intern::Symbol, TermId)> =
                            field_syms
                                .iter()
                                .map(|&field_sym| {
                                    let sym_name = format!("?_{}", kb.local_name_of(field_sym));
                                    let var_name = kb.intern(&sym_name);
                                    let vid = kb.fresh_var(var_name);
                                    let var_term = kb.alloc(CoreTerm::Var(Var::Global(vid)));
                                    (field_sym, var_term)
                                })
                                .collect();
                        let goal = kb.alloc(CoreTerm::Fn {
                            functor,
                            pos_args: Default::default(),
                            named_args: named_args_vec.into(),
                        });
                        Ok(vec![Value::term(goal)])
                    }
                    None => {
                        let query_var_sym = kb.intern("?_query");
                        let vid = kb.fresh_var(query_var_sym);
                        let var_term = kb.alloc(CoreTerm::Var(Var::Global(vid)));
                        let goal = kb.alloc(CoreTerm::Fn {
                            functor,
                            pos_args: vec![var_term].into(),
                            named_args: Default::default(),
                        });
                        Ok(vec![Value::term(goal)])
                    }
                }
            }
            LogicalQuery::Conjunction { left, right } => {
                let mut goals = self.query_to_goals(left, config)?;
                goals.extend(self.query_to_goals(right, config)?);
                Ok(goals)
            }
            LogicalQuery::Limited { query, count } => {
                config.max_solutions = *count as usize;
                self.query_to_goals(query, config)
            }
            _ => Err(ResolveStreamFailure::MalformedQuery {
                detail: format!("unsupported query variant: {:?}", query),
            }),
        }
    }

    /// Reify a generated reflect [`LogicalQuery`] into a KB guard [`Value`] built
    /// from the `anthill.reflect.LogicalQuery.*` constructors (WI-549). DISTINCT
    /// from [`query_to_goals`](Self::query_to_goals), which FLATTENS a query to
    /// resolver goals (unwrapping `pattern_query`) — wrong for a guard, whose
    /// structure `collect_trigger_sorts` + `evaluate_guard` must walk intact.
    ///
    /// Built as a `Value::Entity` carrier, uniform with the interpreter's eval-side
    /// reflect builders (`kb_sort_template`) and carrier-faithful: a `PatternQuery`'s
    /// inner term rides verbatim, preserving a `Value::Node` occurrence a hash-consed
    /// `Term::Fn` could not hold. The carrier-agnostic guard machinery (WI-513
    /// `lower_query_with`, `collect_trigger_sorts`) reads it through `TermView`
    /// exactly as it reads the loader's hash-consed form. Total over every enum
    /// variant — no lossy fallback.
    fn reify_logical_query(kb: &mut KnowledgeBase, q: &LogicalQuery) -> Value {
        match q {
            LogicalQuery::EmptyQuery => lq_entity(Self::lq_ctor(kb, "empty_query"), vec![]),
            LogicalQuery::PatternQuery { term } => {
                let f = Self::lq_ctor(kb, "pattern_query");
                let k = kb.intern("term");
                lq_entity(f, vec![(k, term.value().clone())])
            }
            LogicalQuery::SortQuery { sort } => {
                let f = Self::lq_ctor(kb, "sort_query");
                let k = kb.intern("sort");
                lq_entity(f, vec![(k, sort.value().clone())])
            }
            LogicalQuery::Conjunction { left, right } => {
                Self::reify_binary(kb, "conjunction", left, right)
            }
            LogicalQuery::Disjunction { left, right } => {
                Self::reify_binary(kb, "disjunction", left, right)
            }
            LogicalQuery::Negation { query } => {
                let f = Self::lq_ctor(kb, "negation");
                let inner = Self::reify_logical_query(kb, query);
                let k = kb.intern("query");
                lq_entity(f, vec![(k, inner)])
            }
            LogicalQuery::Guarded { query, condition } => {
                let f = Self::lq_ctor(kb, "guarded");
                let inner = Self::reify_logical_query(kb, query);
                let (qk, ck) = (kb.intern("query"), kb.intern("condition"));
                lq_entity(f, vec![(qk, inner), (ck, condition.value().clone())])
            }
            LogicalQuery::Projected { query, vars } => {
                let f = Self::lq_ctor(kb, "projected");
                let inner = Self::reify_logical_query(kb, query);
                let vars_list = Self::reify_string_list(kb, vars);
                let (qk, vk) = (kb.intern("query"), kb.intern("vars"));
                lq_entity(f, vec![(qk, inner), (vk, vars_list)])
            }
            LogicalQuery::Limited { query, count } => {
                let f = Self::lq_ctor(kb, "limited");
                let inner = Self::reify_logical_query(kb, query);
                let (qk, ck) = (kb.intern("query"), kb.intern("count"));
                lq_entity(f, vec![(qk, inner), (ck, Value::Int(*count))])
            }
            // WI-20261124-C6VN0 — a typed variable: the variable and its type ride verbatim,
            // on the carriers they came on, for the lowerer to read (`lower_query_with`).
            LogicalQuery::TypedQuery { var, r#type, query } => {
                let f = Self::lq_ctor(kb, "typed_query");
                let inner = Self::reify_logical_query(kb, query);
                let (vk, tk, qk) = (kb.intern("var"), kb.intern("type"), kb.intern("query"));
                lq_entity(
                    f,
                    vec![(vk, var.value().clone()), (tk, r#type.value().clone()), (qk, inner)],
                )
            }
            // Quantifiers all share `{var, condition, body}` and lower to an
            // enforceable boolean guard (`eval_count_guard`/`eval_forall_guard`).
            LogicalQuery::ForallQ {
                var,
                condition,
                body,
            } => Self::reify_quantifier(kb, "forall_q", var, condition, body),
            LogicalQuery::SomeQ {
                var,
                condition,
                body,
            } => Self::reify_quantifier(kb, "some_q", var, condition, body),
            LogicalQuery::OneQ {
                var,
                condition,
                body,
            } => Self::reify_quantifier(kb, "one_q", var, condition, body),
            LogicalQuery::LoneQ {
                var,
                condition,
                body,
            } => Self::reify_quantifier(kb, "lone_q", var, condition, body),
            LogicalQuery::NoQ {
                var,
                condition,
                body,
            } => Self::reify_quantifier(kb, "no_q", var, condition, body),
            // Aggregations reduce a query to a *value*, not a boolean — they are
            // not constraints, so they cannot be guards. The guard engine cannot
            // lower them (`lower_query_with` → `NotYetImplemented`), so registering
            // one would defer to a misleading panic at the next matching assert
            // (`assert_checked`'s Err arm assumes a load-time `check_all_guards`
            // rejected it — which never runs on this bridge path). Reject loudly
            // and EARLY here instead. The loader never reaches this (its
            // `build_logical_query` returns `None` for `Aggregation`).
            LogicalQuery::CountQ { .. }
            | LogicalQuery::SumQ { .. }
            | LogicalQuery::MinQ { .. }
            | LogicalQuery::MaxQ { .. } => panic!(
                "KB.add_guard: an aggregation LogicalQuery (count_q/sum_q/min_q/max_q) \
                 reduces to a value, not a boolean — it cannot be registered as a guard"
            ),
        }
    }

    /// Reify a binary `{left, right}` LogicalQuery (`conjunction` / `disjunction`).
    fn reify_binary(
        kb: &mut KnowledgeBase,
        short: &str,
        left: &LogicalQuery,
        right: &LogicalQuery,
    ) -> Value {
        let f = Self::lq_ctor(kb, short);
        let l = Self::reify_logical_query(kb, left);
        let r = Self::reify_logical_query(kb, right);
        let (lk, rk) = (kb.intern("left"), kb.intern("right"));
        lq_entity(f, vec![(lk, l), (rk, r)])
    }

    /// Reify a quantifier variant (`forall_q`/`some_q`/`one_q`/`lone_q`/`no_q`) —
    /// all share the `{var, condition, body}` shape (`no ?x: condition -: body`).
    /// `var` (the binder name) rides as a `Symbol` ref matching the spec field type
    /// (`var: Symbol`); it is INERT to evaluation (`eval_count_guard`/
    /// `eval_forall_guard` read only `condition`/`body`) and carries no trigger
    /// sort. (The loader stores this slot as a `String` literal — an inert
    /// representational divergence; the `Symbol` ref is the spec-faithful form.)
    /// `no_q` is the enforced cardinality-zero guard: a 2-cycle
    /// `no ?x: edge(a,?x) -: edge(?x,a)` rejects the assert that completes the cycle.
    fn reify_quantifier(
        kb: &mut KnowledgeBase,
        short: &str,
        var: &Symbol,
        condition: &LogicalQuery,
        body: &LogicalQuery,
    ) -> Value {
        let f = Self::lq_ctor(kb, short);
        let cond = Self::reify_logical_query(kb, condition);
        let bod = Self::reify_logical_query(kb, body);
        let var_ref = kb.alloc(CoreTerm::Ref(var.symbol()));
        let (vk, ck, bk) = (kb.intern("var"), kb.intern("condition"), kb.intern("body"));
        lq_entity(f, vec![(vk, Value::term(var_ref)), (ck, cond), (bk, bod)])
    }

    /// Resolve an `anthill.reflect.LogicalQuery.<short>` constructor symbol, or
    /// panic loudly — a guard cannot be registered without the reflect stdlib
    /// loaded (the symbols `collect_trigger_sorts`/`evaluate_guard` key on).
    fn lq_ctor(kb: &KnowledgeBase, short: &str) -> anthill_core::intern::Symbol {
        kb.try_resolve_symbol(&format!("anthill.reflect.LogicalQuery.{short}"))
            .unwrap_or_else(|| {
                panic!(
                    "KB.add_guard: `anthill.reflect.LogicalQuery.{short}` unavailable — \
                 is anthill.reflect loaded?"
                )
            })
    }

    /// Reify a `Vec<String>` into a prelude `List` cons/nil `Value` of `Value::Str`
    /// elements (the `projected.vars` field). Panics if the prelude `List` ctors
    /// are unavailable, mirroring [`lq_ctor`](Self::lq_ctor).
    fn reify_string_list(kb: &mut KnowledgeBase, items: &[String]) -> Value {
        let cons = kb
            .try_resolve_symbol("anthill.prelude.List.cons")
            .unwrap_or_else(|| panic!("KB.add_guard: `anthill.prelude.List.cons` unavailable"));
        let nil = kb
            .try_resolve_symbol("anthill.prelude.List.nil")
            .unwrap_or_else(|| panic!("KB.add_guard: `anthill.prelude.List.nil` unavailable"));
        let (head, tail) = (kb.intern("head"), kb.intern("tail"));
        let mut acc = lq_entity(nil, vec![]);
        for s in items.iter().rev() {
            acc = lq_entity(cons, vec![(head, Value::Str(s.clone())), (tail, acc)]);
        }
        acc
    }
}

// ── SearchStreamAdapter ─────────────────────────────────────────

/// Adapts a resolver `SearchStream` (consuming `split_first` + `&mut KB`) to the
/// `Stream<Solution, ResolveStreamFailure>` trait. Each pull yields a reflect `Solution`:
/// `definite(subst)` (empty residual) or `undecided(subst, residual)` — mirroring
/// the interpreter's `make_solution_value`, so the host `execute` is verdict- and
/// residual-honest (WI-534, absorbed by WI-540). `subst`/`residual` carry the
/// internal `Value`s wrapped at the boundary.
struct SearchStreamAdapter {
    state: RefCell<Pending>,
    kb: Rc<RefCell<KnowledgeBase>>,
}

/// Where a [`SearchStreamAdapter`]'s search stands between pulls.
///
/// ONE STATE, NOT A STREAM BESIDE A FLAG. An `Option<SearchStream>` read `None` as an ENDED
/// stream wherever a pull had taken the search, so after a caught fault `take_n` / `exists` /
/// `is_empty` answered `Ok([])`, `Ok(false)`, `Ok(true)` — an apparently complete answer set —
/// until a `faulted` flag was put beside it (WI-20260911-8Y5BE, found by `/code-review`). And
/// `is_empty` answered from the stack without pulling, so a search no one had pulled was
/// non-empty whatever its answers: a query with none, or one cut at its depth limit
/// (WI-20260913-P9QBF). Each case is its own state here.
enum Pending {
    /// The search, not yet pulled past its next answer.
    Search(SearchStream),
    /// `is_empty` pulled the next answer to see that there is one; the next pull hands it
    /// out before the search goes on.
    Peeked(anthill_core::kb::resolve::Solution, SearchStream),
    /// A pull found the end: the next pull is the end too.
    Ended,
    /// A pull took the search, and its continuation went to the caller.
    Spent,
    /// A pull raised — a fault, or (WI-20260913-P9QBF) a truncation. Every reader refuses
    /// with `stream_misused`, as the interpreter's `Faulted` slot does, rather than reading
    /// the rows already pulled as a complete answer set.
    Raised,
}

impl SearchStreamAdapter {
    fn over(kb: &Rc<RefCell<KnowledgeBase>>, state: Pending) -> Self {
        SearchStreamAdapter {
            state: RefCell::new(state),
            kb: Rc::clone(kb),
        }
    }

    /// Take the state out for a pull, leaving [`Pending::Spent`]; the reader puts back
    /// what is left.
    fn take_state(&self) -> Pending {
        std::mem::replace(&mut *self.state.borrow_mut(), Pending::Spent)
    }

    /// One pull from `state`: the next answer and the search after it, or the end — which
    /// leaves the adapter [`Pending::Ended`], whichever reader found it.
    ///
    /// A FAULT TAKES THE `Err` ARM — the `Error` effect `execute` declares
    /// (`E = Error[ResolveStreamFailure]`), which this `Result` IS. The resolver reports it
    /// on BOTH exits (`SearchStream::split_first`): at a yield it wins over the row, and at
    /// exhaustion it wins over the empty result.
    ///
    /// WHY IT WINS. A faulted goal residualizes, so the pull it displaces holds an
    /// `undecided(subst, residual)` row. Handing that over while dropping the fault tells the
    /// consumer "this goal has no answer" — a legitimate third outcome — when the truth is
    /// the goal could not be ASKED; and an empty result would call a search with an
    /// un-evaluated branch complete.
    ///
    /// NOT A NEW `Solution` VARIANT, considered and rejected: putting `faulted` beside
    /// `definite`/`undecided` would claim a fault is a kind of ANSWER. WI-519 keeps
    /// undecidedness as data because a self-hosted resolver must inspect which goals stayed
    /// pending — that argument is about an answer-shaped outcome and does not reach an error.
    ///
    /// The displaced row's residual rides in the payload as `goals`. No continuation is
    /// kept, so a caller that catches and pulls again is refused rather than handed more
    /// rows from a search whose premise failed.
    ///
    /// A TRUNCATION TAKES IT TOO (WI-20260913-P9QBF), at exhaustion only: `Ok(None)` would
    /// tell the consumer that the rows it pulled were all there are.
    fn pull(
        &self,
        state: Pending,
    ) -> Result<Option<(anthill_core::kb::resolve::Solution, SearchStream)>, ResolveStreamFailure>
    {
        let pulled = match state {
            Pending::Search(stream) => {
                let result = {
                    let mut kb = self.kb.borrow_mut();
                    stream.split_first(&mut kb)
                };
                result.map_err(|failure| self.failure(failure))?
            }
            Pending::Peeked(sol, rest) => Some((sol, rest)),
            Pending::Ended => None,
            Pending::Spent => {
                return Err(ResolveStreamFailure::StreamMisused {
                    detail: "stream already consumed".into(),
                })
            }
            Pending::Raised => {
                *self.state.borrow_mut() = Pending::Raised;
                return Err(ResolveStreamFailure::StreamMisused {
                    detail: "a pull on a stream whose search already raised".into(),
                });
            }
        };
        if pulled.is_none() {
            *self.state.borrow_mut() = Pending::Ended;
        }
        Ok(pulled)
    }

    /// Wrap one resolver solution as a reflect `Solution`.
    fn make_solution(&self, sol: anthill_core::kb::resolve::Solution) -> Solution {
        // `undecided` is bound and NOT used, deliberately and with a name rather than
        // a `..`: this DATA face's `Solution::Undecided` is a catch-all for every
        // non-definite answer, so it already calls a FLOUNDERED search "undecided" too.
        // The core's new list is the finer distinction (no ANSWER vs no BINDING) and
        // this face has no variant for it yet; a `..` here would hide that gap at the
        // one site that would otherwise show it.
        let anthill_core::kb::resolve::Solution {
            subst,
            residual,
            undecided: _undecided,
        } = sol;
        let subst_bridge: Box<dyn Substitution> =
            Box::new(SubstBridge::from_core(subst, Rc::clone(&self.kb)));
        if residual.is_empty() {
            Solution::Definite {
                subst: subst_bridge,
            }
        } else {
            let residual = residual.into_iter().map(rterm).collect();
            Solution::Undecided {
                subst: subst_bridge,
                residual,
            }
        }
    }
}

impl SearchStreamAdapter {
    /// The declared payload for a search that did not end as an answer set — what every
    /// consuming pull ([`Self::pull`]) maps the resolver's
    /// [`SearchFailure`](anthill_core::kb::resolve::SearchFailure) to, so no drain can hand
    /// a faulted search back as ordinary rows, or a truncated one back as a complete set.
    /// Marks the adapter [`Pending::Raised`].
    ///
    /// A FAULT is `evaluation_failure`. `reason` and `at` are the search's FIRST recorded
    /// fault, and the fault list is cumulative across the whole search; `goals` is the
    /// residual of the answer the fault displaced. The two usually describe one goal — a
    /// faulted goal residualizes — but not always: a fault from an earlier branch that
    /// yielded nothing surfaces on the next yield or at exhaustion, where `goals` may be
    /// empty.
    ///
    /// WI-20260913-P9QBF — A TRUNCATION is `search_truncated`, raised where the stream would
    /// have ended: the rows already pulled are answers, and the end is not the claim that
    /// they were all.
    fn failure(&self, failure: anthill_core::kb::resolve::SearchFailure) -> ResolveStreamFailure {
        use anthill_core::kb::resolve::SearchFailure;
        *self.state.borrow_mut() = Pending::Raised;
        match failure {
            SearchFailure::Faulted(fault) => ResolveStreamFailure::EvaluationFailure {
                goals: fault.residual.into_iter().map(rterm).collect(),
                reason: fault.error.message,
                at: fault
                    .error
                    .at
                    .map(|occ| ReflectNodeOccurrence::new(Value::Node(occ))),
            },
            // WI-20261115-0WT09 — the payload names the limit that cut the search.
            SearchFailure::Truncated { limit } => ResolveStreamFailure::SearchTruncated {
                limit: match limit {
                    anthill_core::kb::resolve::SearchLimit::Depth { max_depth } => {
                        SearchLimit::Depth { max_depth }
                    }
                    anthill_core::kb::resolve::SearchLimit::Steps { max_steps } => {
                        SearchLimit::Steps { max_steps }
                    }
                },
            },
        }
    }
}

impl Stream<Solution, ResolveStreamFailure> for SearchStreamAdapter {
    fn split_first(
        &self,
    ) -> Result<
        Option<(Solution, Box<dyn Stream<Solution, ResolveStreamFailure>>)>,
        ResolveStreamFailure,
    > {
        let state = self.take_state();
        Ok(self.pull(state)?.map(|(sol, rest)| {
            let cont: Box<dyn Stream<Solution, ResolveStreamFailure>> =
                Box::new(Self::over(&self.kb, Pending::Search(rest)));
            (self.make_solution(sol), cont)
        }))
    }

    fn head_option(&self) -> Result<Option<Solution>, ResolveStreamFailure> {
        match self.split_first()? {
            Some((h, _)) => Ok(Some(h)),
            None => Ok(None),
        }
    }

    fn head(&self) -> Result<Solution, ResolveStreamFailure> {
        // WI-567 ergonomic form: the element directly. An empty stream is the
        // declared `Error[EmptyStream]` — surfaced here as a loud `Err`, in the one
        // payload this stream's `E` admits: asking an empty stream for its head is a
        // misuse the caller could have checked for (`isEmpty`).
        match self.split_first()? {
            Some((h, _)) => Ok(h),
            None => Err(ResolveStreamFailure::StreamMisused {
                detail: "Stream::head on an empty solution stream".into(),
            }),
        }
    }

    fn tail(
        &self,
    ) -> Result<Box<dyn Stream<Solution, ResolveStreamFailure>>, ResolveStreamFailure> {
        match self.split_first()? {
            Some((_, t)) => Ok(t),
            None => Ok(Box::new(Self::over(&self.kb, Pending::Ended))),
        }
    }

    fn take_n(&self, n: i64) -> Result<Vec<Solution>, ResolveStreamFailure> {
        let mut results = Vec::new();
        let mut current = self.take_state();
        for _ in 0..n {
            // A fault or a truncation ends the drain loudly, as it does at `split_first`;
            // the state is `Raised` then, and the continuation is not put back.
            match self.pull(current)? {
                Some((sol, rest)) => {
                    results.push(self.make_solution(sol));
                    current = Pending::Search(rest);
                }
                None => {
                    current = Pending::Ended;
                    break;
                }
            }
        }
        *self.state.borrow_mut() = current;
        Ok(results)
    }

    fn is_empty(&self) -> Result<bool, ResolveStreamFailure> {
        // ANSWERED BY A PULL, and the answer it pulled is kept for the next one: the stack
        // says only whether the search has work left, and a search with work left may have
        // no answer in it (WI-20260913-P9QBF). A fault or a truncation raises here as at
        // any pull — "empty" would read a cut search as having no answers.
        let state = self.take_state();
        let (empty, kept) = match state {
            Pending::Peeked(sol, rest) => (false, Pending::Peeked(sol, rest)),
            Pending::Ended => (true, Pending::Ended),
            other => match self.pull(other)? {
                Some((sol, rest)) => (false, Pending::Peeked(sol, rest)),
                None => (true, Pending::Ended),
            },
        };
        *self.state.borrow_mut() = kept;
        Ok(empty)
    }

    fn non_empty(&self) -> Result<bool, ResolveStreamFailure> {
        Ok(!self.is_empty()?)
    }

    fn exists(&self, pred: fn(Solution) -> bool) -> Result<bool, ResolveStreamFailure> {
        // IMPLEMENTABLE WHERE `find` IS NOT, and the difference is the return type:
        // `find` must hand back the element it tested, but the predicate takes a
        // `Solution` by value and `Solution` is not `Clone`. `exists` answers a
        // `bool`, so consuming each element as it is tested costs nothing.
        //
        // Consumes the stream, like `take_n` above; short-circuits on the first hit.
        let mut current = self.take_state();
        while let Some((sol, rest)) = self.pull(current)? {
            if pred(self.make_solution(sol)) {
                return Ok(true);
            }
            current = Pending::Search(rest);
        }
        Ok(false)
    }

    fn find(
        &self,
        _pred: fn(Solution) -> bool,
    ) -> Result<Option<Solution>, ResolveStreamFailure> {
        // `find` returns the matching element, but its predicate consumes the
        // element by value and the reflect `Solution` is not `Clone` (it carries
        // a `Box<dyn Substitution>`), so a tested element cannot also be returned.
        // The host bridge has no `find` caller; surface a loud `Err` rather than a
        // silently wrong answer if one ever appears.
        Err(ResolveStreamFailure::UnsupportedOperation {
            detail: "Stream::find is unsupported on the reflect Solution stream (Solution is \
                     not Clone)"
                .into(),
        })
    }

    fn iterator(&self) -> Box<dyn Stream<Solution, ResolveStreamFailure>> {
        // `iterator(s) = s`: hand this stream's remaining state to the iterator. A raised
        // search's refusal, and an end, hold for both, there being no search to hand over.
        let state = match self.take_state() {
            Pending::Raised => {
                *self.state.borrow_mut() = Pending::Raised;
                Pending::Raised
            }
            Pending::Ended => {
                *self.state.borrow_mut() = Pending::Ended;
                Pending::Ended
            }
            other => other,
        };
        Box::new(Self::over(&self.kb, state))
    }
}

impl KB for KbBridge {
    /// DECISION (WI-546): `kb()` is the spec's *ambient*-KB accessor — a
    /// zero-arg op the runtime answers with the one interpreter-instance KB.
    /// The host has no ambient instance: a `KbBridge` is built explicitly from a
    /// `KnowledgeBase` (`KbBridge::new`), so there is nothing for a static
    /// `kb()` to return. It stays an explicit panic rather than fabricating an
    /// empty KB (which would silently answer queries against the wrong store).
    fn kb() -> Box<dyn KB> {
        panic!("KB.kb(): no ambient host KB — construct a KbBridge from a KnowledgeBase instead")
    }

    /// WI-SPGBP — the scoped load is refused here, for the same reason as [`Self::kb`]
    /// one method up and then some.
    ///
    /// `loaded` is STATIC (no receiver), so like `kb()` it has no KB to layer over: a
    /// `KbBridge` is built explicitly from a `KnowledgeBase`, and there is no ambient
    /// instance for a static method to find. Beyond that, a layer's LIFETIME is owned by
    /// the interpreter's `layer_arena` — the value is discarded when its last holder
    /// drops, and only `Interpreter::sweep_layers` can do the restoring, because that is
    /// the one place holding `&mut KnowledgeBase`. A `Box<dyn KB>` handed out from here
    /// would have no such owner, so the layer would stay applied for the KB's whole
    /// remaining life: a scoped load that never unscopes, which is worse than not
    /// offering one.
    ///
    /// An `Err` rather than the `panic!` above because this signature has a `Result` to
    /// say it with — the same choice `Stream::find` makes a few lines up. A host that
    /// wants a scoped load drives it through an `Interpreter`, where `KB.loaded` is a
    /// registered builtin.
    ///
    /// The error type is `LoadFailed` and not the generic `Error` because
    /// `reflect.anthill` declares `effects Error[LoadFailed]` (027.4): the ROW is what
    /// generates this signature, so a raiser that says what it raises types its host
    /// bridge too. `diagnostics` is a `List[String]` and this refusal is one
    /// diagnostic, which fits that shape exactly.
    fn loaded(_sources: Vec<String>) -> Result<Box<dyn KB>, LoadFailed> {
        Err(LoadFailed::LoadFailed {
            diagnostics: vec![
                "KB.loaded: no scoped load on the host bridge — a layer's lifetime is \
                 owned by an Interpreter's layer arena, which is what discards it; drive \
                 the load through an Interpreter instead"
                    .into(),
            ],
        })
    }

    /// WI-5XBBQ — a layer DELTA has no meaning on the host bridge, for the reason
    /// [`Self::loaded`] one method up gives: a `KbBridge` wraps a plain
    /// `KnowledgeBase` and can hold no layer, because it has no way to make one. The
    /// answer is not "the empty delta" — that would report every candidate as having
    /// contributed nothing, which is the one wrong answer a checker must never get.
    ///
    /// A `panic!` and not an `Err` only because these signatures have no `Result` to
    /// say it with (the same split as `kb()` above versus `loaded` below it).
    fn layer_symbols(&self) -> Vec<LayerSymbol> {
        panic!(
            "KB.layer_symbols: no layer on the host bridge — a scoped load's delta is \
             owned by an Interpreter's layer arena; drive `KB.loaded` through an \
             Interpreter and ask the value it returns"
        )
    }

    /// WI-5XBBQ — see [`Self::layer_symbols`].
    fn layer_clauses(&self) -> Vec<LayerClause> {
        panic!(
            "KB.layer_clauses: no layer on the host bridge — a scoped load's delta is \
             owned by an Interpreter's layer arena; drive `KB.loaded` through an \
             Interpreter and ask the value it returns"
        )
    }

    fn reify(&self, t: Term) -> TermRepr {
        self.reify_view(t.value())
    }

    fn reflect(&self, r: TermRepr) -> Term {
        // The shared inverse walk, via `TermRepr`'s `ReflectReader` classify. It
        // is `Infallible` (closed enum), so the `Err` arm is uninhabited.
        match reader::reflect_walk(&mut self.kb.borrow_mut(), r) {
            Ok(tid) => term(tid),
            Err(never) => match never {},
        }
    }

    // WI-982 — NO `nonvar` / `ground` here. They were a THIRD derivation of two
    // questions the resolver already owns, and "mirrors the core resolver's
    // `value_is_ground`" was the comment on the one that had drifted: it was
    // missing the WI-629 `Entity`/`Tuple` arm, so a compound carrying unbound
    // children fell to `_ => true` and read as GROUND; `nonvar` was missing the
    // `Value::Node` var-occurrence arm the same way. Both are now namespace-level
    // reflect operations answered by `KnowledgeBase::value_is_unbound_var` /
    // `value_is_ground_no_subst`, and the generated `KB` trait no longer declares
    // them — so this file cannot grow a fourth copy without the compiler saying so.

    fn sorts(&self, namespace: Option<String>) -> Vec<SortInfo> {
        let records = host_read(
            "sorts",
            reader::read_sort_infos(&mut self.kb.borrow_mut(), namespace.as_deref()),
        );
        records
            .into_iter()
            .map(|rec| SortInfo {
                name: self.sym_of(rec.name),
                kind: match rec.kind {
                    Some(t) => self.sym_of(t),
                    None => ReflectSymbol::new(self.kb.borrow_mut().intern("sort")),
                },
                definition: term(rec.definition),
                constructors: rec
                    .constructors
                    .into_iter()
                    .map(|t| self.sym_of(t))
                    .collect(),
                operations: rec.operations.into_iter().map(|t| self.sym_of(t)).collect(),
                parameters: rec.parameters.into_iter().map(|t| self.sym_of(t)).collect(),
                requires: rec.requires.into_iter().map(term).collect(),
            })
            .collect()
    }

    fn operations(&self, sort: Type) -> Vec<OperationInfo> {
        let sort_sym = self.ref_functor(&sort, "operations");
        let records = host_read(
            "operations",
            reader::read_operations(&mut self.kb.borrow_mut(), sort_sym),
        );
        // The shared reader yields `effects` / `requires` / `ensures` as carrier-
        // faithful `Value`s. A `denoted` label / clause rides as a `Value::Node`,
        // wrapped via `rterm` — the struct fields are `Term` carriers (newtypes over
        // `Value`; `requires` / `ensures` were `NodeOccurrence` until WI-930), so the
        // bridge holds it verbatim rather than skipping the op (the old
        // `facts_by_sort_name` Term-only drop is gone). `requires` includes the
        // loader's auto-inferred `EffectsRuntime[Effects=E]` clause (WI-320);
        // `ensures` is user clauses only.
        records
            .into_iter()
            .map(|rec| OperationInfo {
                name: self.sym_of(rec.name),
                params: rec
                    .params
                    .into_iter()
                    .map(|record| self.field_info_of(&record))
                    .collect(),
                return_type: rterm(rec.return_type),
                effects: rec.effects.into_iter().map(rterm).collect(),
                requires: rec.requires.into_iter().map(rterm).collect(),
                ensures: rec.ensures.into_iter().map(rterm).collect(),
                type_params: rec.type_params.into_iter().map(term).collect(),
                meta: term(rec.meta),
            })
            .collect()
    }

    fn constructors(&self, sort: Type) -> Vec<String> {
        let sort_sym = self.ref_functor(&sort, "constructors");
        // `let`-bind first to release the `borrow_mut()` RefMut before mapping (see
        // `fields`); the map here doesn't re-borrow, but keep the pattern uniform.
        let members = host_read(
            "constructors",
            reader::members_of_kind(&mut self.kb.borrow_mut(), sort_sym, "Constructor"),
        );
        members
            .into_iter()
            .map(|n| reader::short_of(&n).to_string())
            .collect()
    }

    fn fields(&self, entity: Type) -> Vec<FieldInfo> {
        // WI-632: the entity is passed BY REFERENCE (`fields(kb(), WorkItem)`); the
        // `Type` carrier wraps that referencing `Value`, whose functor is resolved
        // at the caller's write site (no name-string resolution, so no short-name
        // ambiguity). The declared `(field_sym, field_type)` pairs ride carrier-
        // agnostically: a value-in-type field type is a `Value::Node`, surfaced
        // verbatim via `rterm` rather than dropped.
        let functor = self.ref_functor(&entity, "fields");
        let kb = self.kb.borrow();
        match kb.entity_field_types(functor) {
            Some(fields) => fields
                .iter()
                .map(|(field_sym, field_type)| FieldInfo {
                    name: kb.local_name_of(*field_sym).to_owned(),
                    type_name: rterm(field_type.clone()),
                })
                .collect(),
            None => vec![],
        }
    }

    fn rules(&self, sort: Type) -> Vec<TermRepr> {
        let sort_sym = self.ref_functor(&sort, "rules");
        let heads = reader::rule_heads_for_sort(&mut self.kb.borrow_mut(), sort_sym);
        heads.iter().map(|head| self.reify_view(head)).collect()
    }

    fn descriptions(&self, target: Option<String>) -> Vec<DescriptionInfo> {
        // `let`-bind first: `self.sym_of(..)` in the map re-borrows the KB, so the
        // `borrow_mut()` RefMut must be dropped before mapping (see `fields`).
        let records = host_read(
            "descriptions",
            reader::read_descriptions(&mut self.kb.borrow_mut(), target.as_deref()),
        );
        records
            .into_iter()
            .map(|rec| DescriptionInfo {
                target: self.sym_of(rec.target),
                content: rec.content,
                index: rec.index,
            })
            .collect()
    }

    fn execute(
        &self,
        query: LogicalQuery,
    ) -> Result<Box<dyn Stream<Solution, ResolveStreamFailure>>, ResolveStreamFailure> {
        self.execute_at(&query, &CoreExecuteOptions::default())
    }

    /// WI-20261122-96QKW — `execute` at the caller's budget. A limit below 0 is
    /// `MalformedQuery`, refused by the rule the interpreter's face reads
    /// ([`CoreExecuteOptions::from_limits`]).
    fn execute_with(
        &self,
        query: LogicalQuery,
        options: ExecuteOptions,
    ) -> Result<Box<dyn Stream<Solution, ResolveStreamFailure>>, ResolveStreamFailure> {
        let options = CoreExecuteOptions::from_limits(options.max_depth, options.max_steps)
            .map_err(|detail| ResolveStreamFailure::MalformedQuery { detail })?;
        self.execute_at(&query, &options)
    }

    fn facts_of(&self, sort: Type) -> Vec<Term> {
        // The entity is passed as its type (`facts_of(kb(), WorkItem[])`); the
        // `Type` carrier wraps that `Value`. Extract the declaration it names via
        // the shared `type_value_decl` (core's single source — same reader the
        // interpreter `kb_facts_of` uses), then enumerate every asserted fact with
        // that head functor. Carrier-agnostic: `rule_head_value` returns the head
        // `Value` directly, so a value-fact head (e.g. an `OperationInfo` carrying
        // a `denoted` effect, WI-348) rides through rather than being dropped.
        // A non-entity `sort` (a literal, a var, a Fn-with-args) names no fact
        // set — a caller type error, not "zero facts". Surface it loudly
        // (mirroring the interpreter `kb_facts_of`, which raises a type
        // mismatch, and the bridge's own `reify_view` panic discipline) rather
        // than returning an empty list a caller would misread as "none
        // asserted". The trait fixes the return as `Vec<Term>`, so a panic is
        // the only loud channel.
        let functor = anthill_core::eval::type_value_decl(&self.kb.borrow(), sort.value())
            .unwrap_or_else(|| {
                panic!(
                    "KB.facts_of: `sort` is not an entity reference (expected a \
                 Ref / Fn / Entity carrier that names a functor)"
                )
            });
        let kb = self.kb.borrow();
        kb.read_facts(
            functor,
            &[],
            anthill_core::kb::extent::BodiedRulePolicy::Refuse,
        )
        .unwrap_or_else(|e| panic!("KB.facts_of: {e}"))
        .into_iter()
        .map(rterm)
        .collect()
    }

    fn stored_facts_of(&self, sort: Type) -> Vec<StoredRef<Term>> {
        // The capability-carrying companion to `facts_of`: do not reconstruct a
        // reference from the row's content here. `read_stored_facts` returns the
        // owner-minted opaque reference alongside the visible row, uniformly for
        // resident and mounted extents.
        let functor = anthill_core::eval::type_value_decl(&self.kb.borrow(), sort.value())
            .unwrap_or_else(|| {
                panic!(
                    "KB.stored_facts_of: `sort` is not an entity reference (expected a \
                     Ref / Fn / Entity carrier that names a functor)"
                )
            });
        let kb = self.kb.borrow();
        kb.read_stored_facts(functor, anthill_core::kb::extent::BodiedRulePolicy::Refuse)
            .unwrap_or_else(|e| panic!("KB.stored_facts_of: {e}"))
            .into_iter()
            .map(|row| StoredRef::StoredRef {
                value: rterm(row.row),
                reference: ReflectFactRef::new(row.reference),
            })
            .collect()
    }

    fn sort_template(&self, sort: Type) -> LogicalQuery {
        // WI-632: the sort arrives by reference (a `Type` carrying a `Ref`),
        // stored verbatim as the `sort_query.sort` payload — resolution already
        // happened at the caller's write site.
        LogicalQuery::SortQuery {
            sort: rterm(sort.value().clone()),
        }
    }

    /// Assert a fact with integrity checking (WI-546). The fact head must be a
    /// hash-consed term (a denoted value-fact head is loud via `expect_term`).
    /// The fact's sort — the key `assert_checked` triggers guards on and indexes
    /// by — is the head functor's trigger sort (`fact_trigger_sort`, the exact
    /// computation the loader uses for a constraint, so a registered guard
    /// fires); the explicit `sort` reference is the fallback when the head names
    /// no sort. Runtime-asserted facts take that sort as their own domain.
    /// Returns the stored row, or `None` when a registered constraint rejects
    /// the fact (which is then retracted) — the spec's "violated constraint → none".
    fn assert(&mut self, term: Term, sort: Type) -> Option<StoredRef<Term>> {
        let head = term.into_value();
        let arg_sort_sym = anthill_core::eval::type_value_decl(&self.kb.borrow(), sort.value());
        let mut kb = self.kb.borrow_mut();
        kb.assert_checked_persistent(head, arg_sort_sym)
            .unwrap_or_else(|e| panic!("KB.assert: {e}"))
            .map(|row| StoredRef::StoredRef {
                value: rterm(row.row),
                reference: ReflectFactRef::new(row.reference),
            })
    }

    fn add_guard(&mut self, guard: LogicalQuery) -> ConstraintId {
        // WI-549: reify the generated `LogicalQuery` enum into a structured KB
        // guard Value (built from the `anthill.reflect.LogicalQuery.*` ctors) and
        // register it — DISTINCT from `query_to_goals`, which flattens to resolver
        // goals. `add_guard` extracts the trigger sorts (via
        // `collect_trigger_sorts`) so the guard fires on the right facts. The
        // enforceable forms are the quantifiers (`forall_q`/`some_q`/`one_q`/
        // `lone_q`/`no_q`) and `negation`; a bare pattern_query/conjunction is
        // registered but vacuously holds (WI-023/WI-513). Aggregation variants are
        // rejected loudly by `reify_logical_query` (not boolean constraints).
        // `ConstraintId` is a generated unit struct, so the core id is discarded.
        let mut kb = self.kb.borrow_mut();
        let value = Self::reify_logical_query(&mut kb, &guard);
        kb.add_guard(value);
        ConstraintId
    }
}

// ── SubstBridge: impl Substitution ──────────────────────────────
//
// `SubstBridge` carries its own `KnowledgeBase` handle so `apply` / `compose` /
// `lookup` need only the wrapped core substitution (the trait's `&dyn KB`
// param is the spec shape but unused here — the host carries its KB).

impl SubstBridge {
    /// The `VarId` a variable-`Term` carries — as produced by `bindings`
    /// (`Value::Term(Var)`) or a raw `Value::Var`. `None` for a non-var carrier.
    fn vid_of(&self, v: &Value) -> Option<VarId> {
        match v {
            Value::Var(var) => var.as_global(),
            Value::Term { id: tid, .. } => match self.kb.borrow().get_term(*tid) {
                CoreTerm::Var(var) => var.as_global(),
                _ => None,
            },
            _ => None,
        }
    }
}

impl Substitution for SubstBridge {
    fn apply(&self, t: Term, _kb: &dyn KB) -> Term {
        // Carrier-faithful: a `Value::Node` binding substitutes through
        // `reify_value`'s `substitute_occurrence`, preserving identity/span.
        rterm(self.kb.borrow_mut().reify_value(t.value(), &self.inner))
    }

    /// Full composition `σ2 ∘ σ1` (WI-544): (1) apply `s2` to each of self's
    /// binding values (self's range), then (2) extend with `s2`'s standalone
    /// bindings for variables self does not already bind. Step 2 needs to
    /// ENUMERATE `s2` by variable IDENTITY — now possible through the trait via
    /// `bindings()`, which carries each variable as a var `Term` (the VarIds are
    /// otherwise opaque across the `&dyn Substitution` boundary). Mirrors the
    /// interpreter `subst_compose` (which has concrete bindings).
    ///
    /// Step 1 re-applies `s2` via `apply`/`reify_value`, which (WI-547) now
    /// chases a bound *bare* `Value::Var` self-binding too — so a
    /// `z ↦ Value::Var(w)` with `s2 = {w ↦ v}` resolves to `z ↦ v`, not a
    /// dangling `z ↦ w`. Term-/Node-carried vars were always chased.
    fn compose(&self, s2: &dyn Substitution, kb: &dyn KB) -> Box<dyn Substitution> {
        // WI-502 Step 2 — `self`'s constraint store is carried by `.clone()`.
        // `s2`'s constraints are NOT carried here: `s2: &dyn Substitution` only
        // exposes `bindings()` across the trait boundary, with no `constraints()`
        // method. This is a documented limitation, not a silent core drop — the
        // concrete-Substitution `subst_compose` (interp/builtins.rs) carries
        // both. Reachable only once a self-hosted resolver mints constraints
        // (post Step 3); extend the `Substitution` trait with `constraints()` then.
        let mut result = self.inner.clone();
        // WI-569: `bindings` is an `imbl::HashMap` (no `iter_mut`). Map each
        // binding value through `s2` into owned pairs, then re-insert — same
        // keys, new values, so this matches the prior in-place rewrite.
        let updated: Vec<_> = result
            .bindings
            .iter()
            .map(|(var, val)| (*var, s2.apply(rterm(val.clone()), kb).into_value()))
            .collect();
        for (var, val) in updated {
            result.bindings.insert(var, val);
        }
        for (var_term, val_term) in s2.bindings() {
            match self.vid_of(var_term.value()) {
                // Only insert when self lacks the variable — self's (already
                // s2-applied) binding wins on overlap.
                Some(vid) => {
                    result
                        .bindings
                        .entry(vid)
                        .or_insert_with(|| val_term.into_value());
                }
                None => panic!(
                    "SubstBridge::compose: a `bindings()` entry's variable is not a \
                     var Term — the Substitution contract is violated"
                ),
            }
        }
        Box::new(SubstBridge {
            inner: result,
            kb: Rc::clone(&self.kb),
        })
    }

    /// Spec semantics: returns the bound value for ANY variable whose SHORT
    /// (last-segment) name matches — fresh logical vars have no anthill-side
    /// name, so `KB.execute` consumers look up a field by its short name. On a
    /// short-name COLLISION (two distinct vars sharing a tail) the result is the
    /// first match in substitution-map order, i.e. unspecified-which — the same
    /// "any matching variable" looseness the interpreter `lookup` builtin has.
    fn lookup(&self, name: String) -> Option<Term> {
        let kb = self.kb.borrow();
        for (var, val) in self.inner.iter() {
            let var_name = kb.local_name_of(var.name());
            let short = var_name.rsplit('.').next().unwrap_or(var_name);
            if short == name {
                return Some(rterm(val.clone()));
            }
        }
        None
    }

    /// Enumerate the substitution as (variable, value) pairs. The variable
    /// rides as a `Value::Term(Var)` so its identity is recoverable (via
    /// `vid_of`); this is what lets `compose` merge by variable across the
    /// `&dyn Substitution` boundary.
    fn bindings(&self) -> Vec<(Term, Term)> {
        let entries: Vec<(VarId, Value)> = self
            .inner
            .iter()
            .map(|(vid, val)| (*vid, val.clone()))
            .collect();
        let mut kb = self.kb.borrow_mut();
        entries
            .into_iter()
            .map(|(vid, val)| {
                let var_tid = kb.alloc(CoreTerm::Var(Var::Global(vid)));
                (term(var_tid), rterm(val))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use anthill_core::kb::load::{self, NullResolver};
    use anthill_core::kb::KnowledgeBase;
    use anthill_core::parse;

    /// Parse and load a single source snippet into a KbBridge.
    fn load_source_bridge(source: &str) -> KbBridge {
        let parsed = parse::parse(source).expect("parse failed");
        let mut kb = KnowledgeBase::new();
        load::load_all(&mut kb, &[&parsed], &NullResolver).expect("load failed");
        KbBridge::new(kb)
    }

    /// Load the full stdlib and then `source` into a KbBridge. Needed when the test
    /// exercises a path that depends on the reflect stdlib being present — e.g.
    /// a quantified `constraint`, whose loader lowering + guard trigger-sort
    /// extraction resolve `anthill.reflect.LogicalQuery.*` symbols.
    ///
    /// The stdlib AND this crate's own binding layer (`anthill/`): since
    /// WI-20260922-BRT4Y the stdlib declares its host-backed operations
    /// `@[host_implemented]`, and one that no loaded `operation_map` supplies is a load
    /// error, so the stdlib alone does not load.
    fn load_source_bridge_with_stdlib(source: &str) -> KbBridge {
        fn collect(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
            for e in std::fs::read_dir(dir).expect("read stdlib dir").flatten() {
                let p = e.path();
                if p.is_dir() {
                    collect(&p, out);
                } else if p.extension().and_then(|s| s.to_str()) == Some("anthill") {
                    out.push(p);
                }
            }
        }
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let mut files = Vec::new();
        collect(&root.join("../../stdlib/anthill"), &mut files);
        collect(&root.join("anthill"), &mut files);
        assert!(!files.is_empty(), "stdlib empty");
        let parsed: Vec<_> = files
            .iter()
            .map(|f| {
                let src = std::fs::read_to_string(f).expect("read stdlib");
                parse::parse(&src).unwrap_or_else(|e| panic!("parse {}: {e:?}", f.display()))
            })
            .collect();
        // WI-20261009-AN6CQ: as the product loads — the library first, on its own.
        let user = parse::parse(source).expect("parse user source");
        let library: Vec<_> = parsed.iter().collect();
        let mut kb = KnowledgeBase::new();
        load::load_program(&mut kb, &library, &[&user], &NullResolver).unwrap_or_else(|errs| {
            for e in load::LoadError::render_all(&errs) {
                eprintln!("{e}");
            }
            panic!("load failed");
        });
        KbBridge::new(kb)
    }

    /// Drain a `Box<dyn Stream<Solution, ResolveStreamFailure>>` to a `Vec` by pulling
    /// `split_first` to exhaustion. The host `Stream` trait no longer carries an
    /// eager `collect` (proposal library/003, Phase C / WI-589 moved the eager
    /// drains to `FiniteCollection`), so a bounded test drain is spelled out here.
    fn drain(stream: Box<dyn Stream<Solution, ResolveStreamFailure>>) -> Vec<Solution> {
        let mut out = Vec::new();
        let mut next = stream.split_first().expect("split_first failed");
        while let Some((h, rest)) = next {
            out.push(h);
            next = rest.split_first().expect("split_first failed");
        }
        out
    }

    /// A `sort_query` payload: the sort BY REFERENCE (a `Term` naming `qname`),
    /// the way the loader lowers a written sort reference (WI-632). A qualified
    /// `qname` resolves to the real symbol; an unknown one interns fresh.
    fn sort_ref(bridge: &KbBridge, qname: &str) -> ReflectTerm {
        let mut kb = bridge.kb.borrow_mut();
        ReflectTerm::new(Value::term(kb.resolve_qualified_name_term(qname)))
    }

    /// The `Type` carrier for an entity/sort passed BY REFERENCE (WI-632), the
    /// way the loader lowers a written `fields(kb(), Foo)` argument.
    fn type_ref(bridge: &KbBridge, qname: &str) -> Type {
        let mut kb = bridge.kb.borrow_mut();
        Type::new(Value::term(kb.resolve_qualified_name_term(qname)))
    }

    #[test]
    fn execute_sort_query_finds_operations() {
        let bridge = load_source_bridge(
            r#"
sort Store {
  entity store
  operation persist(s: Store, fact: Int64) -> Int64 = fact
  operation retract(s: Store, id: Int64) -> Int64 = id
  operation flush(s: Store) -> Int64 = 0
}
"#,
        );
        let query = LogicalQuery::SortQuery {
            sort: sort_ref(&bridge, "anthill.reflect.OperationInfo"),
        };
        let stream = bridge.execute(query).expect("execute failed");
        let results = drain(stream);
        assert!(
            results.len() >= 3,
            "should find at least 3 OperationInfo facts, got {}",
            results.len()
        );
        // Each result is a definite Solution.
        assert!(
            results
                .iter()
                .all(|s| matches!(s, Solution::Definite { .. })),
            "sort-query solutions should be definite"
        );
    }

    /// A relation with no declared schema is found through its facts on whichever
    /// carrier they ride. Both operations take a parameter whose type holds a value,
    /// so every `OperationInfo` fact of this KB holds an occurrence.
    ///
    /// BACKED OUT (`find_entity_schema` reading a fact's fields off a term alone):
    /// this test FAILS, zero rows.
    #[test]
    fn execute_sort_query_finds_operations_whose_types_hold_a_value() {
        let bridge = load_source_bridge(
            r#"
sort Buf {
  sort T = ?
  sort N = ?
  entity buf(v: T)
}
sort Store {
  entity store
  operation persist(s: Store, b: Buf[T = Int64, N = 3]) -> Int64 = 0
  operation retract(s: Store, b: Buf[T = Int64, N = 4]) -> Int64 = 0
}
"#,
        );
        let query = LogicalQuery::SortQuery {
            sort: sort_ref(&bridge, "anthill.reflect.OperationInfo"),
        };
        let results = drain(bridge.execute(query).expect("execute failed"));
        assert_eq!(results.len(), 2, "one row per operation");
    }

    #[test]
    fn execute_sort_query_nonexistent_is_empty() {
        let bridge = load_source_bridge("sort Foo { entity bar }");
        let query = LogicalQuery::SortQuery {
            sort: sort_ref(&bridge, "Nonexistent"),
        };
        let stream = bridge.execute(query).expect("execute failed");
        let results = drain(stream);
        assert_eq!(
            results.len(),
            0,
            "nonexistent sort query should return 0 results"
        );
    }

    #[test]
    fn execute_empty_query() {
        let bridge = load_source_bridge("sort Foo { entity bar }");
        let query = LogicalQuery::EmptyQuery;
        let stream = bridge.execute(query).expect("execute failed");
        let results = drain(stream);
        assert_eq!(
            results.len(),
            1,
            "empty query should return 1 result (trivial solution)"
        );
        assert!(matches!(results[0], Solution::Definite { .. }));
    }

    /// An ill-typed comparison the resolver cannot ASK. `Tag`'s field is a `Term`, which
    /// says nothing of the value's type, so the typer cannot see the operand sorts and
    /// `gt(?x, 1)` reaches the resolver as a String/Int64 pair. (Read from a fact whose
    /// column the typer reads as `String`, the comparison is refused at load.)
    const FAULTING_COMPARISON: &str = r#"
namespace rstl.fault
  import anthill.prelude.{Int64, String, Bool, PartialOrd}
  import anthill.reflect.{Term}

  entity Tag(v: Term)
  fact Tag(v: "a")
  rule bad :- Tag(v: ?x), PartialOrd.gt(?x, 1)
end
"#;

    /// A search that could not EVALUATE part of the query takes the `Err` arm — the
    /// `Error[ResolveStreamFailure]` effect `execute` declares, which this `Result` is
    /// the Rust mapping of — as a DECLARED variant a handler can destructure.
    ///
    /// BEFORE 0V0F7: the faulted goal residualized, so the pull handed back
    /// `Ok(Some(undecided(subst, residual)))` and the reason went nowhere. BEFORE
    /// 8Y5BE: it took the `Err` arm as `Error(String)`, which a handler could only
    /// substring-match, with no location and the residual dropped.
    ///
    /// `at` is the WRITTEN comparison: its span slices the fixture's own text, on the
    /// rule's line. FAILS WHEN BACKED OUT: without `ResolveError::located_at` at the
    /// step loop, `at` is `None`.
    ///
    /// CONTROL: `execute_pattern_query` passes either way — a healthy query still
    /// streams its rows, so the `Err` arm has not swallowed the ordinary path.
    #[test]
    fn a_faulted_query_takes_the_error_arm() {
        let bridge = load_source_bridge_with_stdlib(FAULTING_COMPARISON);
        let goal = {
            let mut kb = bridge.kb.borrow_mut();
            kb.resolve_qualified_name_term("rstl.fault.bad")
        };
        let query = LogicalQuery::PatternQuery {
            term: ReflectTerm::new(Value::term(goal)),
        };
        let stream = bridge.execute(query).expect("execute builds the stream");
        let (goals, reason, at) = match stream.split_first() {
            Err(ResolveStreamFailure::EvaluationFailure { goals, reason, at }) => {
                (goals, reason, at)
            }
            Err(other) => panic!("a goal that could not be asked is an evaluation_failure, got {other:?}"),
            Ok(_) => panic!(
                "a search that could not be evaluated must take the Err arm, not hand \
                 back an `undecided` row as though the goal merely had no answer"
            ),
        };
        assert!(
            reason.contains("two DIFFERENT literal sorts"),
            "`reason` must carry the resolver's own words, naming the operand sorts; \
             got: {reason}"
        );
        assert!(
            !goals.is_empty(),
            "the faulted pull's residual rides in `goals` rather than being dropped"
        );
        let at = at.expect("the written comparison is a positioned occurrence, so `at` is Some");
        let span = match at.value() {
            Value::Node(occ) => occ.span,
            other => panic!("`at` carries the occurrence itself, got {other:?}"),
        };
        let (start, end) = (span.start() as usize, span.end() as usize);
        assert_eq!(
            FAULTING_COMPARISON.get(start..end),
            Some("PartialOrd.gt(?x, 1)"),
            "`at` must locate the WRITTEN comparison in the fixture, got {start}..{end}"
        );
        let (line, _) = anthill_core::span::LineIndex::new(FAULTING_COMPARISON).line_col(span.start());
        assert_eq!(line, 8, "the comparison is on the fixture's `rule bad` line");
    }

    /// The eager drains report the fault too. `take_n` and `exists` pump the resolver
    /// themselves rather than through this adapter's `split_first`, and when the check
    /// lived in the adapter they skipped it — handing the faulted pull back as an
    /// ordinary `undecided` row (`take_n`) or a plain `false` (`exists`). Found by
    /// `/code-review`; the check now lives in `SearchStream::split_first`, which every
    /// drain goes through. Passes by construction now, and is the row that says so.
    #[test]
    fn the_eager_drains_report_a_fault_too() {
        let bridge = load_source_bridge_with_stdlib(FAULTING_COMPARISON);
        let query = || {
            let mut kb = bridge.kb.borrow_mut();
            LogicalQuery::PatternQuery {
                term: ReflectTerm::new(Value::term(kb.resolve_qualified_name_term("rstl.fault.bad"))),
            }
        };
        let taken = bridge.execute(query()).expect("execute builds the stream").take_n(10);
        assert!(
            matches!(taken, Err(ResolveStreamFailure::EvaluationFailure { .. })),
            "take_n over a faulted search must fail, got {:?}",
            taken.map(|rows| rows.len())
        );
        let exists = bridge.execute(query()).expect("execute builds the stream").exists(|_| false);
        assert!(
            matches!(exists, Err(ResolveStreamFailure::EvaluationFailure { .. })),
            "exists over a faulted search must fail, got {exists:?}"
        );
    }

    /// AFTER A CAUGHT FAULT every direct reader refuses, not only `split_first`. The pull
    /// that faulted took `inner`, and `take_n` / `exists` / `is_empty` used to read that
    /// as an ended stream — `Ok([])`, `Ok(false)`, `Ok(true)`: an empty, apparently
    /// complete answer set. Found by `/code-review`. FAILS WHEN BACKED OUT (the
    /// `faulted` flag): each returns `Ok`.
    #[test]
    fn a_stream_that_faulted_refuses_every_reader() {
        let bridge = load_source_bridge_with_stdlib(FAULTING_COMPARISON);
        let query = {
            let mut kb = bridge.kb.borrow_mut();
            LogicalQuery::PatternQuery {
                term: ReflectTerm::new(Value::term(kb.resolve_qualified_name_term("rstl.fault.bad"))),
            }
        };
        let stream = bridge.execute(query).expect("execute builds the stream");
        assert!(matches!(
            stream.split_first(),
            Err(ResolveStreamFailure::EvaluationFailure { .. })
        ));
        let misused = |r: &Result<(), ResolveStreamFailure>| {
            matches!(r, Err(ResolveStreamFailure::StreamMisused { .. }))
        };
        assert!(misused(&stream.take_n(10).map(|_| ())), "take_n after a fault");
        assert!(misused(&stream.exists(|_| true).map(|_| ())), "exists after a fault");
        assert!(misused(&stream.is_empty().map(|_| ())), "is_empty after a fault");
        assert!(misused(&stream.iterator().take_n(1).map(|_| ())), "the fault travels with iterator()");
    }

    /// WI-20260913-P9QBF — `stuck` is cut at the depth limit with no answer; `again` has one
    /// answer, which every level of `Some1`'s recursion derives again, and is then cut;
    /// `absent` and `present` are complete searches with no answer and with one.
    const CUT_SEARCH: &str = r#"
namespace rstl.cut
  import anthill.prelude.{Int64}

  entity Deep(x: Int64)
  entity Some1(x: Int64)
  entity Link(from: Int64, to: Int64)
  rule Deep(x: ?x) :- Deep(x: ?x)
  fact Some1(x: 1)
  rule Some1(x: ?x) :- Some1(x: ?x)
  fact Link(from: 1, to: 2)
  rule stuck :- Deep(x: 1)
  rule again :- Some1(x: 1)
  rule absent :- Link(from: 2, to: 1)
  rule present :- Link(from: 1, to: 2)
end
"#;

    /// A fresh `execute` stream over the nullary rule `rstl.cut.<name>`.
    fn cut_stream(bridge: &KbBridge, name: &str) -> Box<dyn Stream<Solution, ResolveStreamFailure>> {
        let query = {
            let mut kb = bridge.kb.borrow_mut();
            LogicalQuery::PatternQuery {
                term: ReflectTerm::new(Value::term(
                    kb.resolve_qualified_name_term(&format!("rstl.cut.{name}")),
                )),
            }
        };
        bridge.execute(query).expect("execute builds the stream")
    }

    /// WI-20261122-96QKW — `execute_with` at the caller's budget: `stuck`, an infinite descent,
    /// is cut at the caller's depth or steps, and the cut names that limit; a field left `None`
    /// keeps the default; a limit below 0 is `MalformedQuery` before the search starts.
    ///
    /// FAILS WHEN BACKED OUT (`execute_at` ignoring its options): every cut is depth 100's.
    #[test]
    fn execute_with_runs_at_the_callers_budget() {
        let bridge = load_source_bridge_with_stdlib(CUT_SEARCH);
        let run = |max_depth: Option<i64>, max_steps: Option<i64>| {
            let query = {
                let mut kb = bridge.kb.borrow_mut();
                LogicalQuery::PatternQuery {
                    term: ReflectTerm::new(Value::term(kb.resolve_qualified_name_term("rstl.cut.stuck"))),
                }
            };
            bridge
                .execute_with(query, ExecuteOptions { max_depth, max_steps })
                .and_then(|stream| stream.split_first().map(|r| r.is_some()))
        };
        let depth_cut = |r: &Result<bool, ResolveStreamFailure>, d: i64| {
            matches!(r, Err(ResolveStreamFailure::SearchTruncated {
                limit: SearchLimit::Depth { max_depth },
            }) if *max_depth == d)
        };
        let at_7 = run(Some(7), None);
        assert!(depth_cut(&at_7, 7), "cut at the caller's depth: {at_7:?}");
        let at_50 = run(None, Some(50));
        assert!(
            matches!(at_50, Err(ResolveStreamFailure::SearchTruncated {
                limit: SearchLimit::Steps { max_steps: 50 },
            })),
            "cut at the caller's steps: {at_50:?}"
        );
        let at_default = run(None, None);
        let default_depth = ResolveConfig::default().max_depth as i64;
        assert!(depth_cut(&at_default, default_depth), "`None` keeps the default: {at_default:?}");
        assert!(
            matches!(run(Some(-1), None), Err(ResolveStreamFailure::MalformedQuery { ref detail }) if detail.contains("`max_depth` is -1")),
            "a negative limit is refused, naming the field"
        );
    }

    fn is_truncated<T: std::fmt::Debug>(r: &Result<T, ResolveStreamFailure>) -> bool {
        matches!(
            r,
            Err(ResolveStreamFailure::SearchTruncated {
                limit: SearchLimit::Depth { max_depth },
            }) if *max_depth == ResolveConfig::default().max_depth as i64
        )
    }

    /// A SEARCH CUT AT ITS DEPTH LIMIT TAKES THE `Err` ARM where it would end, as the
    /// declared `search_truncated` naming the limit, on every reader that pulls.
    ///
    /// FAILS WHEN BACKED OUT (the exhaustion arm in `SearchStream::exhausted`): `split_first`
    /// is `Ok(None)`, `take_n` `Ok([])`, `exists` `Ok(false)` and `is_empty` `Ok(true)`; and
    /// with `is_empty` reading the stack, which answers `Ok(false)`.
    #[test]
    fn a_cut_search_takes_the_error_arm_at_its_end() {
        let bridge = load_source_bridge_with_stdlib(CUT_SEARCH);
        let first = cut_stream(&bridge, "stuck").split_first().map(|r| r.is_some());
        assert!(is_truncated(&first), "split_first: {first:?}");
        let taken = cut_stream(&bridge, "stuck").take_n(10).map(|rows| rows.len());
        assert!(is_truncated(&taken), "take_n: {taken:?}");
        let exists = cut_stream(&bridge, "stuck").exists(|_| true);
        assert!(is_truncated(&exists), "exists: {exists:?}");
        let empty = cut_stream(&bridge, "stuck").is_empty();
        assert!(is_truncated(&empty), "is_empty: {empty:?}");
    }

    /// ROWS BEFORE THE CUT COME OUT FIRST, definite, and only the pull that would END the
    /// stream raises; a pull after it is `stream_misused`, not the end.
    ///
    /// FAILS WHEN BACKED OUT (the exhaustion arm): the last pull is `Ok(None)`.
    #[test]
    fn rows_before_the_cut_come_out_first() {
        let bridge = load_source_bridge_with_stdlib(CUT_SEARCH);
        let mut stream = cut_stream(&bridge, "again");
        let mut rows = 0usize;
        let end = loop {
            match stream.split_first() {
                Ok(Some((Solution::Definite { .. }, rest))) => {
                    rows += 1;
                    stream = rest;
                }
                Ok(Some(_)) => panic!("every row before the cut is definite"),
                other => break other.map(|r| r.is_some()),
            }
        };
        assert!(rows >= 1, "the fact's answer comes out before the cut");
        assert!(is_truncated(&end), "the end of the stream: {end:?}");
        assert!(
            matches!(stream.split_first(), Err(ResolveStreamFailure::StreamMisused { .. })),
            "a pull after the raise is refused"
        );
    }

    /// `is_empty` PULLS, and keeps what it pulled for the next pull. It answered from the
    /// resolver's stack, which says only whether the search has work left: a fresh stream
    /// was non-empty whatever its answers. Found under P9QBF, where it called a cut search
    /// (above) non-empty too.
    ///
    /// FAILS WHEN BACKED OUT (`is_empty` reading the stack): `absent` is non-empty. The
    /// `present` half passes either way, and pins that the pulled answer is handed out
    /// once, not dropped and not twice.
    #[test]
    fn is_empty_pulls_and_keeps_the_answer() {
        let bridge = load_source_bridge_with_stdlib(CUT_SEARCH);
        let absent = cut_stream(&bridge, "absent");
        assert!(matches!(absent.is_empty(), Ok(true)), "a search with no answer is empty");
        assert!(matches!(absent.split_first(), Ok(None)), "and its next pull is the end");
        let present = cut_stream(&bridge, "present");
        assert!(matches!(present.is_empty(), Ok(false)), "a search with an answer is not");
        assert!(matches!(present.is_empty(), Ok(false)), "asking twice pulls once");
        assert_eq!(drain(present).len(), 1, "the pulled answer is handed out once");
        assert_eq!(drain(cut_stream(&bridge, "present")).len(), 1, "as without `is_empty`");
    }

    /// A QUERY LIMITED TO `n` ANSWERS ENDS AFTER THE `n`TH, and that end is no truncation:
    /// the consumer asked for no more. `again` has more answers than two before its cut, and
    /// the lazy door ignored `max_solutions`, so the stream ran on to the cut — every row,
    /// then `search_truncated`.
    ///
    /// FAILS WHEN BACKED OUT (the limit in `SearchStream::split_first`): the drain raises
    /// `search_truncated` after more than two rows.
    #[test]
    fn a_limited_query_ends_at_its_limit() {
        let bridge = load_source_bridge_with_stdlib(CUT_SEARCH);
        let query = {
            let mut kb = bridge.kb.borrow_mut();
            LogicalQuery::Limited {
                query: Box::new(LogicalQuery::PatternQuery {
                    term: ReflectTerm::new(Value::term(
                        kb.resolve_qualified_name_term("rstl.cut.again"),
                    )),
                }),
                count: 2,
            }
        };
        let stream = bridge.execute(query).expect("execute builds the stream");
        assert_eq!(drain(stream).len(), 2, "two answers, then the end");
    }

    /// A SPENT OR ENDED ADAPTER ANSWERS AS WHAT IT IS. A pull hands the search to the
    /// continuation it returns, so a reader of the adapter left behind is refused rather
    /// than told the stream is empty (`Ok(true)`, `Ok([])`, `Ok(false)`, which the
    /// `Option` the state was once read through answered). One that found the end answers
    /// the end again, whichever reader found it. And a raised adapter stays raised when
    /// `iterator()` hands its state on.
    ///
    /// Pins the readers of the state enum; passes with each part as written.
    #[test]
    fn a_spent_adapter_is_refused_and_an_ended_one_ends() {
        let bridge = load_source_bridge_with_stdlib(CUT_SEARCH);
        let misused = |r: Result<(), ResolveStreamFailure>, detail: &str| {
            matches!(r, Err(ResolveStreamFailure::StreamMisused { detail: d }) if d == detail)
        };
        let spent = cut_stream(&bridge, "present");
        assert!(matches!(spent.split_first(), Ok(Some(_))));
        assert!(misused(spent.is_empty().map(|_| ()), "stream already consumed"));
        assert!(misused(spent.take_n(1).map(|_| ()), "stream already consumed"));
        assert!(misused(spent.exists(|_| true).map(|_| ()), "stream already consumed"));
        let ended = cut_stream(&bridge, "absent");
        assert!(matches!(ended.split_first(), Ok(None)));
        assert!(matches!(ended.split_first(), Ok(None)), "the end, again");
        assert!(matches!(ended.is_empty(), Ok(true)));
        assert!(matches!(ended.iterator().split_first(), Ok(None)));
        assert!(matches!(ended.split_first(), Ok(None)), "the end stays with the adapter");
        let raised = cut_stream(&bridge, "stuck");
        assert!(is_truncated(&raised.split_first().map(|r| r.is_some())));
        let already = "a pull on a stream whose search already raised";
        assert!(misused(raised.iterator().take_n(1).map(|_| ()), already));
        assert!(misused(raised.take_n(1).map(|_| ()), already), "and stays with the adapter");
    }

    /// CONTROL for `at`, and the reason it is an `Option`: a goal REBUILT by the
    /// substitution has no span. The same fault, asked as the host-built conjunction
    /// `Tag(v: ?x), gt(?x, 1)`, so `?x` reaches the comparison through the frame's
    /// substitution — `at` is `None`, NOT an occurrence with a fabricated `0..0` span. The
    /// carrier was PROBED at `located_at`: `Entity` here, `Node` for the written rule above
    /// (whose `?x` is bound the same way), before 077 S3.5c. Since then `execute` types the
    /// host-built goals where it is asked, on occurrences with no span. The conjunction was
    /// `unify(?x, "a"), gt(?x, 1)` until then: typed, `?x` is a `String` there and the query is
    /// refused, so `?x` is read off `Tag`'s `Term` column, as the written rule reads it.
    ///
    /// Passes with `located_at` backed out (it pins the absence); FAILS if the step loop
    /// ever locates a fault at a span-less goal.
    #[test]
    fn a_fault_on_a_rebuilt_goal_has_no_location() {
        let bridge = load_source_bridge_with_stdlib(FAULTING_COMPARISON);
        let (bind_goal, gt_goal) = {
            let mut kb = bridge.kb.borrow_mut();
            let functor_of = |kb: &mut KnowledgeBase, qname: &str| {
                let t = kb.resolve_qualified_name_term(qname);
                anthill_core::eval::value_functor(kb, &Value::term(t))
                    .unwrap_or_else(|| panic!("`{qname}` names a functor"))
            };
            // The entity's constructor, not the sort it names: the two share the name.
            let tag_sort = functor_of(&mut kb, "rstl.fault.Tag");
            let [tag] = kb.constructors_of_sort(tag_sort)[..] else {
                panic!("`Tag` has one constructor")
            };
            // A field is keyed by its label, as the parser keys it.
            let tag_v = kb.intern("v");
            let gt = functor_of(&mut kb, "anthill.prelude.PartialOrd.gt");
            let sx = kb.intern("?x");
            let vx = kb.fresh_var(sx);
            let var_x = kb.alloc(CoreTerm::Var(Var::Global(vx)));
            let one = kb.alloc(CoreTerm::Const(Literal::Int(1)));
            let bind_goal = kb.alloc(CoreTerm::Fn {
                functor: tag,
                pos_args: Default::default(),
                named_args: vec![(tag_v, var_x)].into(),
            });
            let gt_goal = kb.alloc(CoreTerm::Fn {
                functor: gt,
                pos_args: vec![var_x, one].into(),
                named_args: Default::default(),
            });
            (bind_goal, gt_goal)
        };
        let query = LogicalQuery::Conjunction {
            left: Box::new(LogicalQuery::PatternQuery {
                term: ReflectTerm::new(Value::term(bind_goal)),
            }),
            right: Box::new(LogicalQuery::PatternQuery {
                term: ReflectTerm::new(Value::term(gt_goal)),
            }),
        };
        let stream = bridge.execute(query).expect("execute builds the stream");
        match stream.split_first() {
            Err(ResolveStreamFailure::EvaluationFailure { reason, at, .. }) => {
                assert!(
                    reason.contains("two DIFFERENT literal sorts"),
                    "the same fault as the written rule's, got: {reason}"
                );
                assert!(
                    at.is_none(),
                    "a rebuilt goal has no position; `at` must be absent, got {:?}",
                    at.map(|o| o.value().clone())
                );
            }
            Err(other) => panic!("expected evaluation_failure, got {other:?}"),
            Ok(_) => panic!("the conjunction faults exactly as the rule does"),
        }
    }

    /// WI-20260911-0V0F7 — one program for the three rows below: a raise the resolver
    /// reaches through the SLD→eval bridge, a clause that PROVES beside it, and a
    /// two-clause control with no raise at all.
    ///
    /// A NON-EXHAUSTIVE `sort` MATCH, not the ticket's guard-exhaustible one, and the
    /// substitution is a finding rather than a preference. `match n case k | k > 0 -> k`
    /// routes its guard through `PartialOrd.gt`, whose `requires` slot this KB cannot
    /// fill — `load_source_bridge_with_stdlib` loads the stdlib SOURCE with no Rust host
    /// bindings, where `anthill-core`'s test helper registers them — so the bridged run
    /// dies `Internal("DeferToRequirement: requirement param `__req_weakord` not bound
    /// in caller frame")` and trips `bridge_op_to_eval`'s own debug_assert: a
    /// debug-build ABORT from a program that loads clean. PRE-EXISTING and not this
    /// ticket's (the assert and the requirement path are both untouched here); recorded
    /// because the identical fixture passes in `anthill-core`'s rows, so the difference
    /// is the host-binding set and not the language.
    ///
    /// A `sort` scrutinee's arms are NOT checked for exhaustiveness (unlike an `enum`),
    /// so this loads clean and raises `Error[MatchFailed]` through the HOST channel on
    /// `green` — the effect row stays EMPTY, nothing else in the program warns, and no
    /// requirement dictionary is involved.
    const RAISING_MATCH: &str = r#"
namespace rstl.match
  import anthill.prelude.{Int64}

  sort Colour
    entity red
    entity green
  end

  operation rank(c: Colour) -> Int64 = match c case red() -> 1

  rule bad :- rank(green(), 1), 1 = 2

  rule both :- rank(green(), 1)
  rule both :- rank(red(), 1)

  rule clean :- rank(red(), 1)
  rule clean :- rank(red(), 1)
end
"#;

    /// WI-20260911-0V0F7 — the same `Err` arm, reached by a BRIDGED RAISE rather than
    /// by an ill-typed comparison. The raise is the far more common producer: every
    /// operation whose body can fail at run time now reaches this face through it,
    /// where before the pull handed back an `undecided` row and the callee's failure
    /// went nowhere.
    ///
    /// CONTROL: `execute_pattern_query` passes either way — a healthy query still
    /// streams its rows.
    #[test]
    fn a_bridged_raise_takes_the_error_arm() {
        // `both`, not `bad`: this row is the fault winning over a YIELDED row — `both`'s
        // second clause proves. The exhaustion half is
        // `a_fault_on_a_branch_that_yielded_nothing_is_reported_at_exhaustion` below.
        let bridge = load_source_bridge_with_stdlib(RAISING_MATCH);
        let goal = {
            let mut kb = bridge.kb.borrow_mut();
            kb.resolve_qualified_name_term("rstl.match.both")
        };
        let query = LogicalQuery::PatternQuery {
            term: ReflectTerm::new(Value::term(goal)),
        };
        let stream = bridge.execute(query).expect("execute builds the stream");
        let reason = match stream.split_first() {
            Err(ResolveStreamFailure::EvaluationFailure { reason, .. }) => reason,
            Err(other) => panic!("a bridged raise is an evaluation_failure, got {other:?}"),
            Ok(_) => panic!(
                "an operation that RAN AND RAISED must take the Err arm, not hand back \
                 an `undecided` row as though the goal merely had no answer"
            ),
        };
        assert!(
            reason.contains("match_failed"),
            "the Err must carry the raised PAYLOAD; got: {reason}"
        );
    }

    /// THE OTHER HALF: a fault on a branch that yielded NOTHING, followed by exhaustion.
    /// `rule bad :- rank(green(), 1), 1 = 2` faults on its first goal, which WAITS — a call
    /// that did not run delays its goal (WI-20260926-CYNPE) — and its
    /// sibling then FAILS the branch, so it yields nothing even with `Residuals::Yield`.
    /// (Written as `rank(green(), 1)` alone, as it was, the goal now RESIDUALIZES, and the
    /// fault displaces that answer at the first pull instead — the arm the row above
    /// drives. Before CYNPE the WI-938 hook sent the call to candidate selection, where
    /// `rank` heads no clauses, and the lone goal failed by itself.)
    ///
    /// This row used to PIN `Ok(None)`: `SearchStream::split_first` consumed the stream on
    /// exhaustion and dropped the recorded fault with it, and no consumer could close
    /// that. WI-20260911-8Y5BE moved the fault check to that door, which reports it on
    /// the exhaustion exit too. FAILS WHEN BACKED OUT (the `exhausted` fault check): the
    /// face reports an ordinary empty result for a goal that was never evaluated.
    #[test]
    fn a_fault_on_a_branch_that_yielded_nothing_is_reported_at_exhaustion() {
        let bridge = load_source_bridge_with_stdlib(RAISING_MATCH);
        let goal = {
            let mut kb = bridge.kb.borrow_mut();
            kb.resolve_qualified_name_term("rstl.match.bad")
        };
        let query = LogicalQuery::PatternQuery {
            term: ReflectTerm::new(Value::term(goal)),
        };
        let stream = bridge.execute(query).expect("execute builds the stream");
        match stream.split_first() {
            Err(ResolveStreamFailure::EvaluationFailure { goals, reason, .. }) => {
                assert!(
                    reason.contains("match_failed"),
                    "the Err carries the raised payload; got: {reason}"
                );
                assert!(
                    goals.is_empty(),
                    "reported at exhaustion, so no answer was displaced"
                );
            }
            other => panic!(
                "a search one of whose branches could not be evaluated is not an empty \
                 result; got {:?}",
                other.map(|o| o.is_some())
            ),
        }
    }

    /// THE COST OF THE ARM ABOVE, PINNED RATHER THAN DISCOVERED. A fault is checked
    /// BEFORE the row is built and WINS over it, and the continuation is deliberately
    /// not stored — so a query whose SIBLING candidate answers perfectly well dies at
    /// the first pull with that answer discarded.
    ///
    /// That trade was argued at the site when the arm was written (WI-879's channel:
    /// "the stream is in a faulted state, and the continuation is deliberately not
    /// stored"), and a bridged raise does not change the argument — it changes how
    /// OFTEN the trade is taken, which is why it is measured here instead of left to
    /// be found. A future change that lets the good row through belongs at that site,
    /// and this row is where it announces itself.
    #[test]
    fn a_faulted_branch_costs_a_sibling_candidates_answer() {
        let bridge = load_source_bridge_with_stdlib(RAISING_MATCH);
        let goal = {
            let mut kb = bridge.kb.borrow_mut();
            kb.resolve_qualified_name_term("rstl.match.both")
        };
        let query = LogicalQuery::PatternQuery {
            term: ReflectTerm::new(Value::term(goal)),
        };
        // PULLED TO THE END, not once, because WHICH clause the resolver tries first is
        // discrimination-tree order and not source order — a single pull would assert
        // one of two orders and pass by luck under the other. What is order-independent
        // is that the consumer can never drain this stream: some pull faults, and the
        // `Err` arm stores no continuation, so `Ok(None)` is unreachable.
        let mut stream = bridge.execute(query).expect("execute builds the stream");
        let mut rows = 0;
        loop {
            match stream.split_first() {
                Ok(Some((_, rest))) => {
                    rows += 1;
                    stream = rest;
                    assert!(rows < 8, "the stream must fault, not run away");
                }
                Ok(None) => panic!(
                    "the faulted clause must take the Err arm at some pull — a consumer \
                     that reaches exhaustion has been handed a COMPLETE answer set over \
                     a search one of whose clauses never ran"
                ),
                Err(_) => break,
            }
        }
    }

    /// CONTROL for the row above (passes either way by design): the same shape with NO
    /// raise drains to `Ok(None)`, so what that row measures is the fault and not "a
    /// two-clause query cannot be drained".
    #[test]
    fn a_clean_two_clause_query_drains_to_exhaustion() {
        let bridge = load_source_bridge_with_stdlib(RAISING_MATCH);
        let goal = {
            let mut kb = bridge.kb.borrow_mut();
            kb.resolve_qualified_name_term("rstl.match.clean")
        };
        let query = LogicalQuery::PatternQuery {
            term: ReflectTerm::new(Value::term(goal)),
        };
        let mut stream = bridge.execute(query).expect("execute builds the stream");
        let mut rows = 0;
        loop {
            match stream.split_first() {
                Ok(Some((_, rest))) => {
                    rows += 1;
                    stream = rest;
                    assert!(rows < 8, "the stream must exhaust, not run away");
                }
                Ok(None) => break,
                Err(e) => panic!("a healthy two-clause query must not fault; got {e:?}"),
            }
        }
        // NOT a row COUNT: `clean`'s two clauses prove the same nullary goal, and the
        // resolver dedups identical answers. What the control asserts is the EXIT —
        // `Ok(None)`, i.e. the consumer drained the stream — which is exactly what the
        // row above says a fault makes unreachable.
        assert!(rows >= 1, "`rank(red()) = 1`, so `clean` holds");
    }

    #[test]
    fn execute_pattern_query() {
        let bridge = load_source_bridge(
            r#"
sort Animal { entity dog entity cat }
fact dog
fact cat
"#,
        );
        let goal = {
            let mut kb = bridge.kb.borrow_mut();
            kb.resolve_qualified_name_term("Animal.dog")
        };
        let query = LogicalQuery::PatternQuery {
            term: ReflectTerm::new(Value::term(goal)),
        };
        let stream = bridge.execute(query).expect("execute failed");
        let results = drain(stream);
        assert!(
            results.len() >= 1,
            "pattern query for 'dog' should find at least 1 result, got {}",
            results.len()
        );
    }

    #[test]
    fn execute_limited_query() {
        let bridge = load_source_bridge(
            r#"
sort Store {
  entity store
  operation persist(s: Store, fact: Int64) -> Int64 = fact
  operation retract(s: Store, id: Int64) -> Int64 = id
  operation flush(s: Store) -> Int64 = 0
}
"#,
        );
        let query = LogicalQuery::Limited {
            query: Box::new(LogicalQuery::SortQuery {
                sort: sort_ref(&bridge, "anthill.reflect.OperationInfo"),
            }),
            count: 2,
        };
        let stream = bridge.execute(query).expect("execute failed");
        let results = stream.take_n(2).expect("take_n failed");
        assert!(
            results.len() <= 2,
            "limited query should return at most 2 results, got {}",
            results.len()
        );
        assert!(!results.is_empty(), "should return at least 1 result");
    }

    #[test]
    fn reify_var_carriers_yield_varrepr() {
        // Every var kind reifies to a `VarRepr` (Rigid/DeBruijn read as Opaque
        // heads, recovered via `index_var`) rather than panicking.
        let bridge = load_source_bridge("sort Foo { entity bar }");
        let (global, rigid, debruijn) = {
            let mut kb = bridge.kb.borrow_mut();
            let s = kb.intern("x");
            let vid = kb.fresh_var(s);
            (
                ReflectTerm::new(Value::term(kb.alloc(CoreTerm::Var(Var::Global(vid))))),
                ReflectTerm::new(Value::term(kb.alloc(CoreTerm::Var(Var::Rigid(vid))))),
                ReflectTerm::new(Value::term(kb.alloc(CoreTerm::Var(Var::DeBruijn(0))))),
            )
        };
        for (label, v) in [("global", global), ("rigid", rigid), ("debruijn", debruijn)] {
            assert!(
                matches!(bridge.reify(v), TermRepr::VarRepr { .. }),
                "{label} var carrier should reify to VarRepr",
            );
        }
        // WI-982: the `Value::Var` rows this test used to carry
        // (`bridge.nonvar` / `bridge.ground`) moved to
        // anthill-core's `eval::reflect_builtins::tests::nonvar_and_ground_answer_by_content_not_carrier`,
        // which drives the ONE owner through the registered host op. The bridge
        // no longer answers those two questions at all.
    }

    #[test]
    fn facts_of_enumerates_by_entity_reference() {
        // `facts_of` takes the entity by reference (a `Type` carrying a
        // `Ref(Color.red)` Value) and returns every rule head with that functor.
        // Parity with the interpreter `kb_facts_of` (`rules_by_functor`): the
        // result is exactly the user DATA facts — WI-515 removed the synthetic
        // entity-declaration fact that used to ride along as an extra row.
        let bridge = load_source_bridge(
            r#"
sort Color {
  entity red(shade: Int64)
  entity blue(shade: Int64)
}
fact red(shade: 1)
fact red(shade: 2)
fact blue(shade: 3)
"#,
        );
        // Every returned head carries a GROUND `shade` literal (a data row).
        let ground_count = |facts: &[Term]| -> usize {
            facts
                .iter()
                .filter(|t| match bridge.reify((*t).clone()) {
                    TermRepr::FnRepr { args, .. } => {
                        args.iter().any(|a| matches!(a, TermRepr::ConstRepr { .. }))
                    }
                    _ => false,
                })
                .count()
        };

        let red_ref = {
            let mut kb = bridge.kb.borrow_mut();
            Value::term(kb.resolve_qualified_name_term("Color.red"))
        };
        let reds = bridge.facts_of(Type::new(red_ref));
        assert_eq!(
            reds.len(),
            2,
            "the 2 user facts and nothing else, got {}",
            reds.len()
        );
        assert_eq!(ground_count(&reds), 2, "two ground `red` user facts");

        let blue_ref = {
            let mut kb = bridge.kb.borrow_mut();
            Value::term(kb.resolve_qualified_name_term("Color.blue"))
        };
        let blues = bridge.facts_of(Type::new(blue_ref));
        assert_eq!(blues.len(), 1, "the 1 user fact and nothing else");
        assert_eq!(ground_count(&blues), 1, "one ground `blue` user fact");
    }

    #[test]
    #[should_panic(expected = "not an entity reference")]
    fn facts_of_non_entity_reference_panics() {
        // A `Type` carrying a non-entity Value (a literal) names no functor —
        // a caller type error, surfaced loudly rather than as an empty list.
        let bridge = load_source_bridge("sort Foo { entity bar }");
        let lit = {
            let mut kb = bridge.kb.borrow_mut();
            Value::term(kb.alloc(CoreTerm::Const(Literal::Int(7))))
        };
        let _ = bridge.facts_of(Type::new(lit));
    }

    #[test]
    #[should_panic(expected = "a bodied rule was read where only facts are allowed")]
    fn facts_of_refuses_a_bodied_rule() {
        let bridge = load_source_bridge(
            r#"
sort Color { entity red(shade: Int64) }
fact enabled()
fact red(shade: 1)
rule red(shade: 2) :- enabled()
"#,
        );
        let red_ref = {
            let mut kb = bridge.kb.borrow_mut();
            Value::term(kb.resolve_qualified_name_term("Color.red"))
        };
        let _ = bridge.facts_of(Type::new(red_ref));
    }

    #[test]
    fn fields_by_reference_disambiguates() {
        // WI-632: a short name WI-631 had to reject as ambiguous is now a
        // non-issue — `fields` takes the entity BY REFERENCE, so `Beta.dup` and
        // `Alpha.dup` are two distinct references, each answering its own schema.
        let bridge = load_source_bridge(
            r#"
namespace test.wi632_bridge
  sort Alpha { entity dup(x: Int64) }
  sort Beta { entity dup(y: String) }
end
"#,
        );
        let beta = bridge.fields(type_ref(&bridge, "test.wi632_bridge.Beta.dup"));
        assert_eq!(beta.len(), 1, "Beta.dup has one field");
        let alpha = bridge.fields(type_ref(&bridge, "test.wi632_bridge.Alpha.dup"));
        assert_eq!(alpha.len(), 1, "Alpha.dup has one field");
        assert_eq!(beta[0].name, "y");
        assert_eq!(alpha[0].name, "x");
    }

    #[test]
    #[should_panic(expected = "not an entity/sort reference")]
    fn fields_non_entity_reference_panics() {
        // WI-632: a `Type` carrying a non-entity Value (a literal) names no
        // functor — a caller type error, surfaced loudly (mirrors `facts_of`).
        let bridge = load_source_bridge("sort Foo { entity bar }");
        let lit = {
            let mut kb = bridge.kb.borrow_mut();
            Value::term(kb.alloc(CoreTerm::Const(Literal::Int(7))))
        };
        let _ = bridge.fields(Type::new(lit));
    }

    #[test]
    fn sort_query_by_reference_disambiguates() {
        // WI-632: a short name that WI-631 had to reject as ambiguous is now a
        // non-issue — `sort_query` carries the sort BY REFERENCE, resolved at the
        // write site, so `Beta.dup` and `Alpha.dup` are simply two distinct
        // references. Each lowers to its own sort's goal with no runtime scan.
        let bridge = load_source_bridge(
            r#"
namespace test.wi632_bridge
  sort Alpha { entity dup(x: Int64) }
  sort Beta { entity dup(y: String) }
end
fact test.wi632_bridge.Beta.dup(y: "hi")
"#,
        );
        let query = LogicalQuery::SortQuery {
            sort: sort_ref(&bridge, "test.wi632_bridge.Beta.dup"),
        };
        let stream = bridge
            .execute(query)
            .expect("a resolved reference never errors");
        let results = drain(stream);
        assert_eq!(results.len(), 1, "one Beta.dup fact, unambiguously");
    }

    #[test]
    fn bigint_literal_round_trips_as_bigint() {
        // A BigInt larger than i64 reifies to `BigIntLiteral` (not a lossy
        // `StringLiteral`) and reflects back to a `Const(BigInt)` (WI-543).
        let bridge = load_source_bridge("sort Foo { entity bar }");
        let big: num_bigint::BigInt = "123456789012345678901234567890"
            .parse()
            .expect("parse bigint");
        let term = {
            let mut kb = bridge.kb.borrow_mut();
            ReflectTerm::new(Value::term(
                kb.alloc(CoreTerm::Const(Literal::BigInt(big.clone()))),
            ))
        };
        match bridge.reify(term) {
            TermRepr::ConstRepr {
                value: LiteralRepr::BigIntLiteral { value },
            } => {
                assert_eq!(value, big, "BigInt should survive reify intact");
            }
            other => panic!("expected ConstRepr(BigIntLiteral), got {other:?}"),
        }
        // Reflect the repr back to a term and confirm the core literal.
        let reflected = bridge.reflect(TermRepr::ConstRepr {
            value: LiteralRepr::BigIntLiteral { value: big.clone() },
        });
        let tid = reflected.into_value().expect_term();
        let core_term = bridge.kb.borrow().get_term(tid).clone();
        match core_term {
            CoreTerm::Const(Literal::BigInt(n)) => assert_eq!(n, big),
            other => panic!("expected Const(BigInt), got {other:?}"),
        }
    }

    #[test]
    fn compose_full_union_merges_standalone_bindings() {
        // σ1 = {x ↦ y}, σ2 = {y ↦ 5}. Full compose σ2∘σ1 = {x ↦ 5, y ↦ 5}:
        // `x` is the first-half apply (σ2 applied to σ1's range), `y` is the
        // second-half merge (σ2's standalone binding, absent in σ1). The OLD
        // partial compose dropped `y` — this pins the WI-544 fix.
        let bridge = load_source_bridge("sort Foo { entity bar }");
        // A var-to-var binding carried inside a `Value::Term(Var)` (the common
        // shape real substitutions use). The bare-`Value::Var` shape is covered
        // by `compose_chases_bare_value_var` (WI-547).
        let (vid_x, vid_y, five, var_y) = {
            let mut kb = bridge.kb.borrow_mut();
            let sx = kb.intern("x");
            let sy = kb.intern("y");
            let vx = kb.fresh_var(sx);
            let vy = kb.fresh_var(sy);
            let five = kb.alloc(CoreTerm::Const(Literal::Int(5)));
            let var_y = kb.alloc(CoreTerm::Var(Var::Global(vy)));
            (vx, vy, five, var_y)
        };
        let mut s1_inner = anthill_core::kb::subst::Substitution::new();
        s1_inner.bindings.insert(vid_x, Value::term(var_y));
        let mut s2_inner = anthill_core::kb::subst::Substitution::new();
        s2_inner.bindings.insert(vid_y, Value::term(five));

        let s1 = SubstBridge::from_core(s1_inner, Rc::clone(&bridge.kb));
        let s2 = SubstBridge::from_core(s2_inner, Rc::clone(&bridge.kb));
        let composed = s1.compose(&s2, &bridge);

        // Both variables are bound, both to the literal 5.
        for name in ["x", "y"] {
            let bound = composed
                .lookup(name.to_string())
                .unwrap_or_else(|| panic!("compose result should bind `{name}`"));
            match bridge.reify(bound) {
                TermRepr::ConstRepr {
                    value: LiteralRepr::IntLiteral { value },
                } => assert_eq!(value, 5, "`{name}` should be 5"),
                other => panic!("`{name}` should reify to IntLiteral(5), got {other:?}"),
            }
        }
    }

    #[test]
    fn compose_chases_bare_value_var() {
        // σ1 = {z ↦ Value::Var(w)} (a BARE value-level var, not term-wrapped),
        // σ2 = {w ↦ 7}. compose must chase z → w → 7, not leave z ↦ w dangling
        // (WI-547). Before the fix `reify_value` passed a bare `Value::Var`
        // through, so `z` stayed unresolved.
        let bridge = load_source_bridge("sort Foo { entity bar }");
        let (vid_z, vid_w, seven) = {
            let mut kb = bridge.kb.borrow_mut();
            let sz = kb.intern("z");
            let sw = kb.intern("w");
            let vz = kb.fresh_var(sz);
            let vw = kb.fresh_var(sw);
            let seven = kb.alloc(CoreTerm::Const(Literal::Int(7)));
            (vz, vw, seven)
        };
        let mut s1_inner = anthill_core::kb::subst::Substitution::new();
        s1_inner
            .bindings
            .insert(vid_z, Value::Var(Var::Global(vid_w)));
        let mut s2_inner = anthill_core::kb::subst::Substitution::new();
        s2_inner.bindings.insert(vid_w, Value::term(seven));

        let s1 = SubstBridge::from_core(s1_inner, Rc::clone(&bridge.kb));
        let s2 = SubstBridge::from_core(s2_inner, Rc::clone(&bridge.kb));
        let composed = s1.compose(&s2, &bridge);

        let z = composed
            .lookup("z".to_string())
            .expect("compose should bind `z`");
        match bridge.reify(z) {
            TermRepr::ConstRepr {
                value: LiteralRepr::IntLiteral { value },
            } => assert_eq!(value, 7, "`z` should chase through `w` to 7"),
            other => panic!("`z` should reify to IntLiteral(7), got {other:?}"),
        }
    }

    #[test]
    fn operations_surfaces_requires_and_ensures() {
        // An op with explicit `requires`/`ensures` contract clauses surfaces
        // them as `NodeOccurrence` carriers (WI-545). `ensures` carries only
        // user clauses (no synthetic EffectsRuntime), so it's the clean signal.
        let bridge = load_source_bridge(
            r#"
sort Tank {
  entity tank(fuel: Int64)
  entity Full(t: Tank)
  operation fill(t: Tank) -> Tank requires Full(t) ensures Full(t) = t
}
"#,
        );
        let ops = bridge.operations(type_ref(&bridge, "Tank"));
        let short_name = |o: &OperationInfo| {
            let kb = bridge.kb.borrow();
            let n = kb.local_name_of(o.name.symbol()).to_string();
            n.rsplit('.').next().unwrap_or(&n).to_string()
        };
        let fill = ops
            .iter()
            .find(|o| short_name(o) == "fill")
            .expect("fill op");
        assert!(
            !fill.ensures.is_empty(),
            "fill should surface its `ensures` clause"
        );
        assert!(
            !fill.requires.is_empty(),
            "fill should surface its `requires` clause"
        );
        // Each clause is carried as a goal-term Value.
        match fill.ensures[0].value() {
            Value::Term { .. } => {}
            other => panic!("ensures clause should be a Value::Term goal, got {other:?}"),
        }
    }

    /// An operation's parameters are surfaced by name on whichever carrier their types
    /// ride. The second parameter's type holds a value, so its `FieldInfo` record is no
    /// term, and neither is the list that holds it.
    ///
    /// BACKED OUT (`read_operations` taking `params` as a term): this test FAILS, `fill`
    /// is surfaced with no parameter.
    #[test]
    fn operations_keep_a_parameter_whose_type_holds_a_value() {
        let bridge = load_source_bridge(
            r#"
sort Buf {
  sort T = ?
  sort N = ?
  entity buf(v: T)
}
sort Tank {
  entity tank(fuel: Int64)
  operation fill(t: Tank, b: Buf[T = Int64, N = 3]) -> Tank = t
}
"#,
        );
        let ops = bridge.operations(type_ref(&bridge, "Tank"));
        let short = |sym: anthill_core::intern::Symbol| {
            let kb = bridge.kb.borrow();
            let n = kb.local_name_of(sym).to_string();
            n.rsplit('.').next().unwrap_or(&n).to_string()
        };
        let fill = ops
            .iter()
            .find(|o| short(o.name.symbol()) == "fill")
            .expect("fill op");
        let params: Vec<&str> = fill.params.iter().map(|p| p.name.as_str()).collect();
        assert_eq!(params, ["t", "b"]);
    }

    #[test]
    fn assert_adds_fact_findable_via_facts_of() {
        // Happy path (WI-546): assert returns a fact id and the fact is then
        // enumerable via `facts_of`.
        let mut bridge = load_source_bridge("sort Slot { entity slot(n: Int64) }");
        let (slot5, slot_sort_type, slot_entity_type) = {
            let mut kb = bridge.kb.borrow_mut();
            let slot_sym = kb.try_resolve_symbol("Slot.slot").expect("Slot.slot");
            let slot_sort_sym = kb.try_resolve_symbol("Slot").expect("Slot");
            let n_sym = kb.intern("n");
            let val5 = kb.alloc(CoreTerm::Const(Literal::Int(5)));
            let s5 = kb.alloc(CoreTerm::Fn {
                functor: slot_sym,
                pos_args: Default::default(),
                named_args: vec![(n_sym, val5)].into(),
            });
            let sort_ref = kb.alloc(CoreTerm::Ref(slot_sort_sym));
            let entity_ref = kb.alloc(CoreTerm::Ref(slot_sym));
            (
                s5,
                Type::new(Value::term(sort_ref)),
                Type::new(Value::term(entity_ref)),
            )
        };
        let id = bridge.assert(ReflectTerm::new(Value::term(slot5)), slot_sort_type);
        assert!(id.is_some(), "asserting slot(n:5) should succeed");
        assert!(
            bridge
                .facts_of(slot_entity_type)
                .iter()
                .any(|t| matches!(t.value(), Value::Term { id: tid, .. } if *tid == slot5)),
            "facts_of should see the asserted slot(n:5)",
        );
    }

    #[test]
    fn assert_rejected_by_violated_constraint() {
        // `no_two_cycle` (a quantified guard — the kind the loader enforces)
        // forbids a 2-cycle through `a`. With only `edge(a→b)` loaded it holds;
        // asserting `edge(b→a)` completes the cycle, so the assert is rejected
        // (None) and retracted (WI-546). Mirrors the wi023 quantified-constraint
        // fixture; needs the full stdlib for the constraint's LogicalQuery
        // lowering + guard trigger-sort extraction.
        let mut bridge = load_source_bridge_with_stdlib(
            r#"
namespace test.assert_guard
  sort Node
    entity a
    entity b
  end
  sort Rel
    entity edge(from: Node, to: Node)
  end
  fact edge(from: a, to: b)
  constraint no_two_cycle: no ?x: edge(from: a, to: ?x) -: edge(from: ?x, to: a)
end
"#,
        );
        let (edge_ba, rel_type) = {
            let mut kb = bridge.kb.borrow_mut();
            let edge_sym = kb
                .try_resolve_symbol("test.assert_guard.Rel.edge")
                .expect("edge");
            let rel_sym = kb.try_resolve_symbol("test.assert_guard.Rel").expect("Rel");
            let a_sym = kb
                .try_resolve_symbol("test.assert_guard.Node.a")
                .expect("a");
            let b_sym = kb
                .try_resolve_symbol("test.assert_guard.Node.b")
                .expect("b");
            let a_ref = kb.alloc(CoreTerm::Ref(a_sym));
            let b_ref = kb.alloc(CoreTerm::Ref(b_sym));
            let from = kb.intern("from");
            let to = kb.intern("to");
            // edge(from: b, to: a) — named args canonical (from < to).
            let edge = kb.alloc(CoreTerm::Fn {
                functor: edge_sym,
                pos_args: Default::default(),
                named_args: vec![(from, b_ref), (to, a_ref)].into(),
            });
            let rel_ref = kb.alloc(CoreTerm::Ref(rel_sym));
            (edge, Type::new(Value::term(rel_ref)))
        };
        let rejected = bridge.assert(ReflectTerm::new(Value::term(edge_ba)), rel_type);
        assert!(
            rejected.is_none(),
            "asserting edge(b→a) completes a 2-cycle → rejected by `no_two_cycle`"
        );
    }

    /// A domain with `edge(a→b)` loaded, for the WI-549 `add_guard` tests. Returns
    /// the bridge plus `edge(b→a)` and the `Rel` sort `Type` (the assert args).
    fn guard_fixture() -> (KbBridge, TermId, Type) {
        let bridge = load_source_bridge_with_stdlib(
            r#"
namespace test.add_guard
  sort Node
    entity a
    entity b
  end
  sort Rel
    entity edge(from: Node, to: Node)
  end
  fact edge(from: a, to: b)
end
"#,
        );
        let (edge_ba, rel_type) = {
            let mut kb = bridge.kb.borrow_mut();
            let edge_sym = kb
                .try_resolve_symbol("test.add_guard.Rel.edge")
                .expect("edge");
            let rel_sym = kb.try_resolve_symbol("test.add_guard.Rel").expect("Rel");
            let a_sym = kb.try_resolve_symbol("test.add_guard.Node.a").expect("a");
            let b_sym = kb.try_resolve_symbol("test.add_guard.Node.b").expect("b");
            let a_ref = kb.alloc(CoreTerm::Ref(a_sym));
            let b_ref = kb.alloc(CoreTerm::Ref(b_sym));
            let (from, to) = (kb.intern("from"), kb.intern("to"));
            let edge_ba = kb.alloc(CoreTerm::Fn {
                functor: edge_sym,
                pos_args: Default::default(),
                named_args: vec![(from, b_ref), (to, a_ref)].into(),
            });
            let rel_ref = kb.alloc(CoreTerm::Ref(rel_sym));
            (edge_ba, Type::new(Value::term(rel_ref)))
        };
        (bridge, edge_ba, rel_type)
    }

    #[test]
    fn add_guard_negation_rejects_violating_assert() {
        // WI-549: a guard registered PROGRAMMATICALLY via the bridge's `add_guard`
        // (reifying a `LogicalQuery` enum, NOT from a source constraint) is enforced
        // like a loaded constraint. `negation(pattern_query(edge(b→a)))` = "there is
        // no edge b→a"; it triggers on the `Rel` sort. With only edge(a→b) present
        // it holds; asserting edge(b→a) gives the inner pattern a solution, so the
        // negation fails → the assert is rejected (None) and retracted.
        let (mut bridge, edge_ba, rel_type) = guard_fixture();

        let guard = LogicalQuery::Negation {
            query: Box::new(LogicalQuery::PatternQuery {
                term: ReflectTerm::new(Value::term(edge_ba)),
            }),
        };
        bridge.add_guard(guard);

        let rejected = bridge.assert(ReflectTerm::new(Value::term(edge_ba)), rel_type);
        assert!(
            rejected.is_none(),
            "asserting edge(b→a) violates the programmatic `not(edge(b→a))` guard → rejected"
        );
    }

    #[test]
    fn add_guard_no_q_rejects_two_cycle() {
        // WI-549: the quantifier reify path — a `no_q` cardinality guard built via
        // the bridge mirrors the source `no_two_cycle`: `no ?x: edge(a,?x) -:
        // edge(?x,a)`. The two pattern terms SHARE the logical var `?x` (one VarId).
        // With edge(a→b) loaded the count is 0 (no edge(b→a) yet); asserting edge(b→a)
        // makes ?x=b satisfy both patterns → count 1 ≠ 0 → guard violated → rejected.
        let (mut bridge, edge_ba, rel_type) = guard_fixture();

        let (cond_pat, body_pat, x_name) = {
            let mut kb = bridge.kb.borrow_mut();
            let edge_sym = kb
                .try_resolve_symbol("test.add_guard.Rel.edge")
                .expect("edge");
            let a_sym = kb.try_resolve_symbol("test.add_guard.Node.a").expect("a");
            let a_ref = kb.alloc(CoreTerm::Ref(a_sym));
            let (from, to) = (kb.intern("from"), kb.intern("to"));
            // One shared var `?x` across both patterns — same VarId.
            let x_name = kb.intern("x");
            let x_vid = kb.fresh_var(x_name);
            let x_term = kb.alloc(CoreTerm::Var(Var::Global(x_vid)));
            // condition: edge(from: a, to: ?x)
            let cond = kb.alloc(CoreTerm::Fn {
                functor: edge_sym,
                pos_args: Default::default(),
                named_args: vec![(from, a_ref), (to, x_term)].into(),
            });
            // body: edge(from: ?x, to: a)
            let body = kb.alloc(CoreTerm::Fn {
                functor: edge_sym,
                pos_args: Default::default(),
                named_args: vec![(from, x_term), (to, a_ref)].into(),
            });
            (cond, body, x_name)
        };

        let guard = LogicalQuery::NoQ {
            var: ReflectSymbol::new(x_name),
            condition: Box::new(LogicalQuery::PatternQuery {
                term: ReflectTerm::new(Value::term(cond_pat)),
            }),
            body: Box::new(LogicalQuery::PatternQuery {
                term: ReflectTerm::new(Value::term(body_pat)),
            }),
        };
        bridge.add_guard(guard);

        let rejected = bridge.assert(ReflectTerm::new(Value::term(edge_ba)), rel_type);
        assert!(
            rejected.is_none(),
            "asserting edge(b→a) completes the 2-cycle → rejected by the programmatic `no_q` guard"
        );
    }

    #[test]
    #[should_panic(expected = "reduces to a value, not a boolean")]
    fn add_guard_rejects_aggregation_early() {
        // WI-549: an aggregation LogicalQuery (count_q/sum_q/min_q/max_q) is not a
        // boolean constraint — the guard engine can't lower it, so registering one
        // would defer to a misleading panic at the next matching assert. `add_guard`
        // must reject it LOUDLY and EARLY (at registration), not silently accept it.
        let (mut bridge, _edge_ba, _rel_type) = guard_fixture();
        let x_name = bridge.kb.borrow_mut().intern("x");
        let guard = LogicalQuery::CountQ {
            var: ReflectSymbol::new(x_name),
            condition: Box::new(LogicalQuery::EmptyQuery),
            body: Box::new(LogicalQuery::EmptyQuery),
        };
        bridge.add_guard(guard); // panics in reify_logical_query before registration
    }

    #[test]
    fn introspection_record_ops_map_via_shared_reader() {
        // WI-551: exercise the bridge `sorts`/`fields`/`constructors`/
        // `descriptions`/`rules` entry points DIRECTLY. Before the consolidation
        // only `operations`/`facts_of`/`execute` had bridge tests; these five mapped
        // their own walks untested (verified only via the analogous interpreter
        // builtins). Now they map the shared `reader` records — this pins both the
        // result correctness AND the borrow-safety of the `.map` closures (e.g.
        // `sorts`' `kind: None => self.kb.borrow_mut().intern("sort")` running while
        // the per-field `self.sym_of(..)` borrows the same RefCell).
        let bridge = load_source_bridge(
            r#"
namespace test.wi551_bridge
  sort Color
    entity red(shade: Int64)
    entity blue(shade: Int64)
  end
  describe Color {< a color sort >}
end
"#,
        );
        let short = |sym: &ReflectSymbol| {
            let kb = bridge.kb.borrow();
            let n = kb.local_name_of(sym.symbol()).to_string();
            n.rsplit('.').next().unwrap_or(&n).to_string()
        };

        let ctors = bridge.constructors(type_ref(&bridge, "test.wi551_bridge.Color"));
        assert!(
            ctors.iter().any(|c| c == "red") && ctors.iter().any(|c| c == "blue"),
            "constructors should list red+blue, got {ctors:?}",
        );

        let fields = bridge.fields(type_ref(&bridge, "test.wi551_bridge.Color.red"));
        assert!(
            fields.iter().any(|f| f.name == "shade"),
            "red should surface a `shade` field, got {:?}",
            fields.iter().map(|f| &f.name).collect::<Vec<_>>(),
        );

        let sorts = bridge.sorts(None);
        assert!(
            sorts.iter().any(|s| short(&s.name) == "Color"),
            "sorts(None) should include Color",
        );
        // The namespace filter is honored — a non-matching prefix yields nothing
        // for our sort.
        assert!(
            !bridge
                .sorts(Some("no.such.namespace".into()))
                .iter()
                .any(|s| short(&s.name) == "Color"),
            "a non-matching namespace filter should exclude Color",
        );

        let descs = bridge.descriptions(None);
        assert!(
            descs.iter().any(|d| d.content.contains("a color sort")),
            "descriptions(None) should include Color's text, got {:?}",
            descs.iter().map(|d| &d.content).collect::<Vec<_>>(),
        );

        // `rules` reifies each Rule head via `reify_view` (`let heads` + map, so its
        // borrow path is the same safe shape as the others); smoke-call it to
        // exercise that path. Head reification itself is covered by the reify tests.
        let _ = bridge.rules(type_ref(&bridge, "test.wi551_bridge.Color"));
    }

    /// Drift-guard (WI-540): the reflect `KB` / `Substitution` interface is
    /// GENERATED from `reflect.anthill` (the single source of truth) and
    /// `include!`d. This statically asserts the host bridge implements that
    /// generated interface — so a spec edit that changes the interface, or a
    /// bridge change that diverges from it, is a compile error *here*. The
    /// "bridge == spec, by construction" guarantee, made explicit.
    #[test]
    fn bridge_implements_generated_reflect_interface() {
        fn assert_kb<T: KB>() {}
        fn assert_substitution<T: Substitution>() {}
        assert_kb::<KbBridge>();
        assert_substitution::<SubstBridge>();
    }

    /// Drift-guard (WI-553): the `Stream` trait is GENERATED from
    /// `prelude/stream.anthill` (single source of truth) and `include!`d via
    /// `prelude::stream`. This statically asserts (a) the host
    /// `SearchStreamAdapter` implements that generated trait, and (b) the trait
    /// is object-safe — `KB.execute` returns `Box<dyn Stream<Solution, ResolveStreamFailure>>`,
    /// so a codegen change that breaks dyn-compatibility, or a spec edit that
    /// changes the interface, is a compile error here.
    #[test]
    fn adapter_implements_generated_stream_interface() {
        fn assert_stream<T: Stream<Solution, ResolveStreamFailure>>() {}
        assert_stream::<SearchStreamAdapter>();
        // Fails to compile if `Stream` is not object-safe.
        let _obj_safe: Option<Box<dyn Stream<Solution, ResolveStreamFailure>>> = None;
    }
}
