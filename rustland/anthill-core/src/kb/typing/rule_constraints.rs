//! Collecting type constraints on rule variables from declared types.

use super::*;
use crate::kb::occurrence::function_value_operation;

/// WI-9C2PZ — ONE APPLICATION's instantiation of the type parameters its callee's
/// signature binds: canonical parameter variable (`VarId::raw()`) → the fresh variable
/// THIS call site stands it up as.
///
/// Per APPLICATION, not per parameter position, which is the whole point: `eq(?x, ?y)`
/// declares both arguments at one `T`, so both must land on ONE fresh variable and stay
/// correlated, while the NEXT `eq` in the same rule body gets a different one and is
/// independent.
///
/// Usually empty and allocated lazily for that reason — a concrete signature
/// (`parent(of: String, is: String)`, `Int64.lt(a: Int64, b: Int64)`) mentions no
/// parameter and mints nothing.
pub(super) type ParamInstantiation = HashMap<u32, TermId>;

/// WI-9C2PZ — the variables whose recorded type came from a callee's INSTANTIATED
/// PARAMETER, i.e. from a call, rather than from a declared position of the variable
/// itself.
///
/// The distinction decides who owns a disagreement, and getting it wrong loses a located
/// error. `var_types` answers "what do this variable's own positions say"; a per-call
/// parameter says nothing about the variable and is recorded only as a placeholder — so
/// when a declared position arrives it takes over, and when the two cannot be reconciled
/// the fault is the CALL's, not the variable's. See [`constrain_vid`].
pub(super) type ParamBackedVars = HashSet<u32>;

/// What one clause's typing is collected into: what each variable's own positions say
/// (`var_types`, keyed by De Bruijn index), which of those records are a call's placeholder
/// ([`ParamBackedVars`]), the one substitution over the clause, and the positions read once
/// the walk is done ([`LatePosition`]).
pub(super) struct ClauseConstraints {
    pub(super) var_types: HashMap<u32, Value>,
    pub(super) param_backed: ParamBackedVars,
    pub(super) subst: Substitution,
    late: Vec<LatePosition>,
    /// The arguments of goals that read nothing — on the clause's own relation, or another of
    /// its cycle ([`rule_goal_columns_at`]): their types, and the variables nothing types.
    pub(super) unread: Vec<Value>,
    pub(super) unread_vars: HashSet<u32>,
    /// What the walk found that does not fit — a construction's argument against its field.
    pub(super) found: Vec<ClauseDisagreement>,
    /// Proposal 062 — what each construction makes, judged once the clause is typed
    /// ([`judge_construction_instances`]): a field's argument typed later in the clause
    /// still fixes the instance.
    pub(super) instances: Vec<ConstructionInstance>,
    /// Variables only a demand has typed so far — a call's argument at a parameter of a
    /// stated type —, with the first such demand; any other position, a test among them
    /// (`SortDomain[T = X].check(?v)`, `<=>` against a construction or a literal, a head's bound), takes a
    /// variable off. The arguments a column of some type meets ([`ColumnType::Some`]), read
    /// once every other position is, and the variables nothing types that such a column
    /// takes, with the column.
    pub(super) demand_only: HashMap<u32, Demand>,
    pub(super) some_args: Vec<SomeTypeArg>,
    pub(super) some_typed: HashMap<u32, (Symbol, Symbol)>,
    /// 077 S3b.6b++ — where the clause reads a variable's value at a type ([`ValueRead`]): the
    /// tests that narrow it, and the positions at a type checked only at load, which do not.
    /// Read on a variable of some type ([`judge_some_type_value`]).
    pub(super) value_reads: Vec<(u32, ValueRead)>,
    /// 077 S3b — the type of the clause's one `SortDomain` requirement, which a bare
    /// `SortDomain.check(?x, [], ?)` in its body tests ([`clause_domain_guard`]).
    pub(super) domain_guard: Option<Value>,
    /// 077 S3b — the clause's frame as its typing opens it ([`clause_type_frame`]): what a
    /// check's bracket at a frame slot reads ([`constrain_check_test`]). Empty for a query.
    pub(super) type_frame: Vec<VarId>,
    /// Where a term the walk reads was written, for a term that carries no place of its own
    /// (a head's, a fact's).
    pub(super) at: Option<crate::span::SourceSpan>,
    /// Whether a construction's arguments are checked against its fields, and the reflect
    /// syntax a term stores is read as data: not in an equation's head ([`walk_clause`]).
    pub(super) checks_constructions: bool,
    /// WI-20261124-YFD7F S0 — two PLACEHOLDERS of one variable that disagreed
    /// ([`constrain_vid`]): neither is the variable's own statement, so the first stays and
    /// the second is dropped, and the drop decides nothing by itself. Read where a `<=>` /
    /// `===` side meets a literal ([`settle_equality_sides`]): `?t <=> "x"` typed `?t` a
    /// `String` placeholder first, and the list field read after it (`?l <=> cons(head: ?,
    /// tail: ?t)`) was the dropped one.
    /// Recorded only from a position of a goal the clause commits to (`uncommitted` false):
    /// a `|` branch types a variable for the branch alone.
    pub(super) placeholder_clashes: Vec<(u32, Value, Value)>,
    /// WI-20261124-YFD7F S0 — whether the walk is inside a goal the clause does not commit to
    /// (a `|` branch, a negation, a quantifier's body), set by
    /// [`collect_occurrence_type_constraints`] for what it walks; and the variables such a goal
    /// typed. The walk records a branch's positions with the clause's own (`var_types` is one
    /// map), so a side whose variable is among these says what some branch says, and is not
    /// compared ([`settle_equality_sides`]).
    pub(super) uncommitted: bool,
    pub(super) uncommitted_vars: HashSet<u32>,
    /// 060.1 §8.20 (WI-20261127-DAPCN S2) — the variables a construction stands up for a
    /// parameter of its sort that no field it writes names: `E` of `ok(value: "s")`, `T` of
    /// `nil` or `none`. The value is one at every instance there, as `[]` is a `List` of every
    /// element, so a goal's column met with one is fixed by it, as `lenOf([])` fixes its call's
    /// `T` ([`refuse_unfixed_relation_goals`]).
    pub(super) every_instance: Vec<VarId>,
    /// 077 S3.4 — each goal the clause commits to over an ENTITY's facts, at a fresh instance of
    /// its sort ([`entity_fact_goal_position`]), read once the clause is typed
    /// ([`settle_fact_goals`]).
    pub(super) fact_goals: Vec<EntityFactGoal>,
    /// 077 S3.4 — what [`settle_fact_goals`] read: each goal over a parametrized relation of
    /// facts at its type, in the clause's own terms.
    pub(super) fact_keys: Vec<FactGoalKey>,
    /// 077 S3.5b — what [`settle_goal_column_types`] read: each goal the clause commits to, at the
    /// types it puts its relation's columns at. 077 S3.5c — and each goal it does not commit to,
    /// read in its scope ([`settle_scoped_goals`]).
    pub(super) column_types: Vec<GoalColumnTypes>,
    /// Proposal 060, "The rule", item 2 — each variable of a goal the clause does not commit to, or
    /// of a query's goal, at the type its scope's typing gives it: by its node, since two branches
    /// of `|` may type one variable apart. For the `fill` goals alone ([`super::caller_fills`]).
    pub(super) leaf_types: LeafTypes,
    /// The goals' copies of the clause's own sort's parameters, each with that parameter
    /// ([`copies_of_own_params`]): one that the clause leaves open stands at the clause's instance.
    pub(super) at_own: Vec<(VarId, VarId)>,
    /// What a goal reads of the relation it is on: the types its heads write, or, where the clause is
    /// typed for its own rows, also the types that its clauses give.
    pub(super) columns_of: ColumnsOf,
    /// 077 S3.5c — the scope the walk is in, where it reads a goal the clause does not commit to
    /// ([`ScopedGoals`]); `None` at the clause's own goals.
    scope: Option<usize>,
    /// 077 S3.5c — the goals the clause does not commit to, each in its scope.
    scoped: ScopedGoals,
    /// Whether the occurrence the walk reads next is an argument of an operation's call — set by
    /// the call for its argument, taken by the argument ([`walk_occurrence_type_constraints`]) —
    /// so a lambda written there is met with its parameter as the call's check leaves it
    /// ([`LambdaAt::OperationParameter`]).
    lambda_at_operation: bool,
    /// What the clause's typing settled of the values it holds, for its body to hold them so.
    pub(super) settled: Vec<SettledValue>,
    /// Whether the occurrence the walk reads next fills a slot at which the dispatch walk puts a
    /// `some(…)` around a payload — an operation's parameter or a construction's field, and not a
    /// relation's column — set and taken as [`Self::lambda_at_operation`] is.
    at_coercing_slot: bool,
    /// The calls of the head at `Option` fields ([`judge_head_fields`]).
    pub(super) head_fields: Vec<HeadField>,
    /// The calls the head gives a call, each at the type of the parameter it fills, an inner one
    /// before the one that holds it ([`judge_head_fields`]).
    pub(super) head_call_arguments: Vec<HeadField>,
    /// Whether the walk of the head is in a compound expression or a quote, whose fields are not
    /// held ([`judge_head_fields`]).
    pub(super) in_code: bool,
}

/// A value that the clause's typing settled to be other than it is written, at the type of the
/// position it stands at: the clause's body is rewritten with it before the dispatch walk
/// ([`goals_with_settled_values`]).
#[derive(Clone)]
pub(super) struct SettledValue {
    pub(super) occ: Rc<NodeOccurrence>,
    pub(super) reading: SettledAs,
    pub(super) position: Value,
}

/// What a [`SettledValue`] is.
#[derive(Clone)]
pub(super) enum SettledAs {
    /// 077 S3b.6b++ (decided with the user 2026-12-16, "Pass the function") — the name of this
    /// nullary operation, written without parentheses, is its function value
    /// ([`nullary_function_value_at`]), whose dictionary is built at the position's type.
    Function(Symbol),
    /// WI-20261227-0H77H — a computed value is the payload of the `Option` slot it stands in, and
    /// is held in a `some(…)` ([`settle_typed_position`]).
    OptionPayload,
}

/// 077 S3.5c (060.1 §8.24 (i)) — THE GOALS A CLAUSE DOES NOT COMMIT TO, as its walk met them: a
/// negand, each branch of `|`, a quantifier's body and binders, a discharge's binders, hypotheses
/// and consequent. Each is a SCOPE, which types its variables for itself alone (kernel-language
/// §5.3), as the query typer's scopes are read (`Scopes`, rule_goal_routes). Read once the clause
/// is typed, each scope on a copy of the typing around it ([`settle_scoped_goals`]).
#[derive(Default)]
pub(super) struct ScopedGoals {
    /// Each scope's enclosing one, by index, in the order the walk opened them: a scope after the
    /// one around it. `None` for a scope at the clause's own goals.
    scopes: Vec<Option<usize>>,
    /// Each goal on a relation in a scope, with the scope's index.
    goals: Vec<(usize, Symbol, Rc<NodeOccurrence>)>,
    /// Each goal over an entity's facts in a scope, at a fresh instance of its sort
    /// ([`entity_fact_goal_position`]), with the scope's index.
    fact_goals: Vec<(usize, EntityFactGoal)>,
    /// 077 S3b.6b++ — each `SortDomain[T = X].check(v)` or `.fill(v)` in a scope at a type `X`
    /// checked only at load: the scope's index, `v`, `X`, and the demand `v` is held to
    /// ([`constrain_check_test`], read in [`settle_scoped_goals`]).
    typer_only_tests: Vec<(usize, Rc<NodeOccurrence>, Value, Demand)>,
    /// The `SortDomainFill[…].fill(v)` goals: `v` at the type that the goal names.
    fills: Vec<(usize, Rc<NodeOccurrence>, Demand)>,
    /// 077 S3b — each `SortDomain[T = X].check(?v)` in a scope: the scope's index, `?v`'s and the
    /// test, the scope's own ([`TestBy::Check`]), read in [`settle_scoped_goals`]: `not(SortDomain[T
    /// = A].check(?x, [], ?), Wrap[T = A].el(?x))` proves `?x` there ([`unproved_at_clause_param`]).
    checks: Vec<(usize, u32, Demand)>,
}

impl ClauseConstraints {
    pub(super) fn new() -> Self {
        ClauseConstraints {
            var_types: HashMap::new(),
            param_backed: HashSet::new(),
            subst: Substitution::new(),
            late: Vec::new(),
            unread: Vec::new(),
            unread_vars: HashSet::new(),
            found: Vec::new(),
            instances: Vec::new(),
            demand_only: HashMap::new(),
            some_args: Vec::new(),
            some_typed: HashMap::new(),
            value_reads: Vec::new(),
            domain_guard: None,
            type_frame: Vec::new(),
            at: None,
            placeholder_clashes: Vec::new(),
            uncommitted: false,
            uncommitted_vars: HashSet::new(),
            checks_constructions: true,
            every_instance: Vec::new(),
            fact_goals: Vec::new(),
            fact_keys: Vec::new(),
            column_types: Vec::new(),
            leaf_types: Vec::new(),
            at_own: Vec::new(),
            columns_of: ColumnsOf::Goal,
            scope: None,
            scoped: ScopedGoals::default(),
            lambda_at_operation: false,
            settled: Vec::new(),
            at_coercing_slot: false,
            head_fields: Vec::new(),
            head_call_arguments: Vec::new(),
            in_code: false,
        }
    }

    /// A copy to try one position on: kept where the position fits ([`Self::commit`]),
    /// dropped where it does not, so a position that does not fit pins nothing.
    pub(super) fn trial(&self) -> Self {
        let mut subst = self.subst.clone();
        subst.contradiction = false;
        ClauseConstraints {
            var_types: self.var_types.clone(),
            param_backed: self.param_backed.clone(),
            subst,
            late: Vec::new(),
            unread: self.unread.clone(),
            unread_vars: self.unread_vars.clone(),
            found: Vec::new(),
            instances: Vec::new(),
            demand_only: self.demand_only.clone(),
            some_args: self.some_args.clone(),
            some_typed: self.some_typed.clone(),
            value_reads: self.value_reads.clone(),
            domain_guard: self.domain_guard.clone(),
            type_frame: self.type_frame.clone(),
            at: self.at,
            checks_constructions: self.checks_constructions,
            placeholder_clashes: self.placeholder_clashes.clone(),
            uncommitted: self.uncommitted,
            uncommitted_vars: self.uncommitted_vars.clone(),
            every_instance: self.every_instance.clone(),
            fact_goals: Vec::new(),
            fact_keys: Vec::new(),
            column_types: Vec::new(),
            leaf_types: Vec::new(),
            at_own: Vec::new(),
            columns_of: self.columns_of,
            // A trial reads values and late positions, which hold no goal: it opens no scope and
            // meets no goal of one ([`Self::commit`]).
            scope: self.scope,
            scoped: ScopedGoals::default(),
            lambda_at_operation: self.lambda_at_operation,
            settled: Vec::new(),
            at_coercing_slot: self.at_coercing_slot,
            head_fields: Vec::new(),
            head_call_arguments: Vec::new(),
            in_code: false,
        }
    }

    /// Keep what `trial` learnt, the positions its own walk found included. The flag a
    /// contradiction of the walk set stays as the walk left it: a late position never
    /// sets it.
    fn commit(&mut self, trial: ClauseConstraints) {
        let contradiction = self.subst.contradiction;
        self.var_types = trial.var_types;
        self.param_backed = trial.param_backed;
        self.subst = trial.subst;
        self.subst.contradiction = contradiction;
        self.late.extend(trial.late);
        self.unread = trial.unread;
        self.unread_vars = trial.unread_vars;
        self.found.extend(trial.found);
        self.instances.extend(trial.instances);
        self.demand_only = trial.demand_only;
        self.some_args = trial.some_args;
        self.some_typed = trial.some_typed;
        self.value_reads = trial.value_reads;
        self.placeholder_clashes = trial.placeholder_clashes;
        self.uncommitted_vars = trial.uncommitted_vars;
        self.every_instance = trial.every_instance;
        self.fact_goals.extend(trial.fact_goals);
        self.settled.extend(trial.settled);
        self.head_fields.extend(trial.head_fields);
        self.head_call_arguments.extend(trial.head_call_arguments);
        let ScopedGoals { scopes, goals, fact_goals, typer_only_tests, fills, checks } = trial.scoped;
        assert!(
            scopes.is_empty()
                && goals.is_empty()
                && fact_goals.is_empty()
                && typer_only_tests.is_empty()
                && fills.is_empty()
                && checks.is_empty(),
            "a trial reads values, which hold no goal of a scope"
        );
    }

    /// The values this copy of a clause's typing settled ([`SettledValue`]), each position at the
    /// type the copy reads, for the clause's own typing to hold: a copy reads a goal the clause
    /// holds as written.
    fn settled_values(&mut self, kb: &mut KnowledgeBase) -> Vec<SettledValue> {
        std::mem::take(&mut self.settled)
            .into_iter()
            .map(|mut settled| {
                settled.position = walk_type_deep_value(kb, &self.subst, &settled.position);
                settled
            })
            .collect()
    }

    /// 077 S3.5c — open a scope inside the one the walk is in ([`ScopedGoals`]); its index.
    fn open_scope(&mut self) -> usize {
        self.scoped.scopes.push(self.scope);
        self.scoped.scopes.len() - 1
    }

    /// The scope a goal the clause does not commit to is read in. Every such goal is in one: the
    /// walk opens one where a goal's commitment ends ([`walk_occurrence_type_constraints`]).
    fn goal_scope(&self) -> usize {
        self.scope.expect("a goal the clause does not commit to is in a scope")
    }
}

/// Where a lambda of a goal is written ([`LatePosition::LambdaArg`]), which says what of the
/// position its type is met with ([`settle_lambda_arg`]).
#[derive(Clone, Copy)]
enum LambdaAt {
    /// A relation goal's column, as relation and label: met whole, and refused where it does not
    /// fit, as any argument of the goal is.
    Column { relation: Symbol, column: Symbol },
    /// An operation's parameter, whose call the dispatch walk checks whole: met in its parameters
    /// and result alone.
    OperationParameter,
    /// A construction's field or a collection's element: met whole, no call checking it there.
    Value,
    /// As [`Self::Value`], for an `if`, a `match` or a `let` where a payload of an `Option` is put in
    /// `some(…)` ([`ClauseConstraints::at_coercing_slot`]): it gives the `Option` or the payload.
    OptionValue,
}

/// A position of a clause that types a variable and is read once the walk is done: on a
/// copy of the clause's typing, kept only where it fits. So what these positions say is
/// added to what the walk found, and never makes the walk's contradiction — the one a
/// clause is refused or left undispatched for.
enum LatePosition {
    /// An operation's application in a slot that declares a type (`?c <=> Mk.mk4()`, the
    /// `T` of `<=>`): the call's result is of that type.
    CallResult {
        position: Value,
        /// Whether a payload of the slot is wrapped there ([`ClauseConstraints::at_coercing_slot`]).
        coerces: bool,
        result: CallResult,
        at: crate::span::SourceSpan,
        /// The application, which a [`Self::CalledValue`] names.
        call: Rc<NodeOccurrence>,
    },
    /// `f(a₁…aₙ, ?r)` at goal position, read as the call (§5.3): the last argument is the
    /// call's result. `goal` is the goal written, whose call a lambda in it has typed whole.
    ResultColumn {
        arg: Rc<NodeOccurrence>,
        result: CallResult,
        goal: Rc<NodeOccurrence>,
    },
    /// A goal on a relation: each argument is at the callee's column.
    RuleGoal {
        functor: Symbol,
        goal: Rc<NodeOccurrence>,
    },
    /// 077 S3b — a committed check at a type parameter of the clause, `SortDomain[T = A].check(v)`
    /// or a bare `SortDomain.check(v)` under the clause's guard: `v` at the parameter,
    /// `demand.expected`, read with the clause's parameters rigid, as a goal's column is
    /// ([`record_check_test`]).
    CheckArg {
        value: Rc<NodeOccurrence>,
        demand: Demand,
        /// A `check` tests the value; a `fill` gives one.
        tests: bool,
    },
    /// WI-20261124-YFD7F S0 — a committed `<=>`, `===` or `!==` goal of a rule: its two sides
    /// are at one `T` (`operation unify[T](a: T, b: T)`, `struct_eq` and `struct_neq` alike),
    /// compared once every other position of the clause is read ([`settle_equality_sides`]).
    EqualitySides {
        functor: Symbol,
        a: Rc<NodeOccurrence>,
        b: Rc<NodeOccurrence>,
    },
    /// A dot whose value fills a slot that declares a type (`?y <=> ?p.t`): its type, once
    /// the clause types its receiver.
    DotResult {
        dot: Rc<NodeOccurrence>,
        position: Value,
        /// As [`Self::CallResult`]'s.
        coerces: bool,
    },
    /// One side of an equality that holds a lambda (`?f <=> lambda () -> now()`, `?l <=> [lambda
    /// () -> now()]`): its type, once the clause types what the lambda's body reads, is the
    /// other side's.
    LambdaValue {
        lambda: Rc<NodeOccurrence>,
        other: Rc<NodeOccurrence>,
    },
    /// 060.1 §8.19 / §8.21 (WI-20261127-DAPCN S2) — a lambda written where a position declares
    /// a type: a relation goal's column (`cc(lambda () -> "x", ?r)`), an operation's parameter
    /// (`Error.reify(lambda () -> KB.loaded(…), ?r)`), a construction's field or a collection's
    /// element (`box2(f: lambda () -> "x")`, `[lambda () -> 5]`) — which `at` says. Typed by its
    /// body once the clause types what the body reads, as an operation body types one, and met
    /// with the position ([`settle_lambda_arg`]): a lambda whose body performs nothing is at the
    /// empty row, and its result is the position's. Read as data, it typed nothing, and the
    /// column's row and the call's result stayed open (`() -> String @ ?Rho`, `Result[T = ?X,
    /// …]`).
    LambdaArg {
        lambda: Rc<NodeOccurrence>,
        position: Value,
        at: LambdaAt,
    },
    /// A variable on one side of an equality whose other side constructs a value (`?s <=>
    /// car(n: 1)`): the variable is of the construction's sort where its other positions are
    /// at a type that sort conforms to, a spec it provides (`Sp.dflt(?s, ?r)`), as an
    /// operation body's `let` is of its value's type. Read once every other position is.
    ConstructedValue {
        construction: Rc<NodeOccurrence>,
        var: u32,
    },
    /// A variable on one side of an equality whose other side is an operation's call (`?s <=>
    /// byLength()`): the variable takes what the call's result writes and its other positions
    /// leave unwritten, as an operation body's `let` is of its value's type
    /// ([`with_written_bindings`]). Read once every other position is.
    CalledValue {
        call: Rc<NodeOccurrence>,
        var: u32,
    },
    /// A construction on one side of an equality whose other side calls an operation of a
    /// sort with abstract values at a receiver the clause types at a concrete carrier
    /// (`Stream.splitFirst(vs) <=> some(pair(fst: ?x, snd: ?r))` at `vs: List[T = Bit]`): the
    /// pattern's variables take the carrier member's result where the clause types them at the
    /// abstract sort alone ([`narrow_pattern_at`]). Read once every other position is.
    CalledPattern {
        call: Rc<NodeOccurrence>,
        pattern: Rc<NodeOccurrence>,
    },
    /// A bounded quantifier's binder (`(forall ?e in ?xs: …)`): an element of the collection,
    /// once the clause types it.
    Element {
        binder: Rc<NodeOccurrence>,
        collection: Rc<NodeOccurrence>,
    },
}

/// An operation application's result type at the application's instantiation, and the
/// argument each parameter is filled with — what a projection the result names (`head(s:
/// Self) -> s.T`) is read off.
#[derive(Clone)]
pub(super) struct CallResult {
    pub(super) op: Symbol,
    pub(super) ty: Value,
    params: Vec<(Symbol, ArgType)>,
}

/// The type of a call's argument as a projection reads it: a variable's, once the clause is
/// typed, or the type the argument is known at where it is read.
#[derive(Clone)]
enum ArgType {
    Var(u32),
    Of(Value),
}

/// A position of a clause that does not fit what the rest of the clause says, and so pinned
/// nothing: a load error (068-implementation §6.2, decision 3), named by the position —
/// a construction's field, a rule goal's column, a head's bound, a call's result, a dot, the
/// enclosing sort's parameter the body fixes, a demand on a value of some type.
#[derive(Clone, Debug)]
pub(super) struct ClauseDisagreement {
    pub(super) span: Option<crate::span::SourceSpan>,
    pub(super) context: TypeErrorContext,
    pub(super) misfit: Misfit,
}

/// What did not fit at a [`ClauseDisagreement`].
#[derive(Clone, Debug)]
pub(super) enum Misfit {
    /// The position's type, and the type the clause gives what fills it; `quoted`, the type
    /// written where what fills it is a type written as data, as the operation-body typer
    /// quotes one (`got Type (Box)`).
    Types {
        expected: Value,
        actual: Value,
        quoted: Option<String>,
    },
    /// A demand on a variable a rule goal's column of some type takes, which nothing
    /// narrows: `expected` is the parameter's type (a dot's receiver has none), `column` the
    /// column, as relation and label.
    SomeType {
        expected: Option<Value>,
        var: Symbol,
        column: (Symbol, Symbol),
    },
    /// 077 S3b — a value a rule goal's column of some type gives, at a type that names a type
    /// parameter of the clause, which nothing the clause writes reads there
    /// ([`unproved_at_clause_param`]): `expected` is the type, `var` the variable and `column` the
    /// column of some type, as relation and label; `proof`, what the clause can write.
    Unproved {
        expected: Value,
        proof: ProofToWrite,
        var: Symbol,
        column: (Symbol, Symbol),
    },
    /// Proposal 062 — a construction makes an instance of a sort at which one of the
    /// sort's goals over its parameters fails; the refusal, as the typer raises it.
    SortGoal { error: TypeError },
    /// 060.1 §9 item 2 (WI-20261127-DAPCN S2) — a goal leaves a type of the relation it cites
    /// open: `ty` is the column's type as the clause leaves it, a variable nothing fixes in it,
    /// and `slot` what of it is open, as the message names it ([`refuse_unfixed_relation_goals`],
    /// [`open_slot_named`]).
    Unfixed {
        ty: Value,
        slot: Option<String>,
        /// The relation's declared type parameter the open variable is (§9 items 1–2).
        parameter: Option<Symbol>,
    },
    /// 077 S3.4 (060.1 §8.13) — a goal over an entity's FACTS fixes no type: `ty` is what the goal is
    /// at as the clause leaves it, an application of `sort`, and `slot` what of it is open
    /// ([`settle_fact_goals`]). The context's column is the parameter its receiver bracket fixes.
    UnfixedFactGoal {
        ty: Value,
        slot: Option<String>,
        sort: Symbol,
    },
    /// Proposal 060 §4 — a goal does not say which rules of its relation it calls: `why`, of the
    /// argument at the column, and `written`, what each rule that is left writes there, `None`
    /// for one that writes no type ([`choose_rules_of_goals`]).
    Unchosen {
        why: WhyUnchosen,
        written: Vec<Option<Value>>,
    },
    /// What the position needs and what it holds, said in words: a call's bracket that
    /// names no parameter, leaves one open, or at which a requirement has no provider
    /// (WI-20261129-ZY2BQ).
    Said { expected: String, actual: String },
}

impl Misfit {
    /// The two types, each read to the end through `subst`, a sort's parameter in them by its
    /// name.
    pub(super) fn types(kb: &mut KnowledgeBase, subst: &Substitution, expected: &Value, actual: &Value) -> Self {
        Self::types_quoting(kb, subst, expected, actual, None)
    }

    /// [`Self::types`], quoting what was written in the position.
    fn types_quoting(
        kb: &mut KnowledgeBase,
        subst: &Substitution,
        expected: &Value,
        actual: &Value,
        quoted: Option<String>,
    ) -> Self {
        let expected = walk_type_deep_value(kb, subst, expected);
        let actual = walk_type_deep_value(kb, subst, actual);
        Misfit::Types {
            expected: parameters_named(kb, &expected),
            actual: parameters_named(kb, &actual),
            quoted,
        }
    }
}

/// `ty` with each sort's parameter in it written by its name, as a message names it: the
/// parameter's canonical variable reads as no name at all.
pub(super) fn parameters_named(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    let leaf = |kb: &mut KnowledgeBase, v: &Value| -> Option<Value> {
        let var = match v {
            Value::Term { id, .. } => match kb.get_term(*id) {
                Term::Var(Var::Global(g)) => *g,
                _ => return None,
            },
            Value::Var(Var::Global(g)) => *g,
            _ => return None,
        };
        let param = kb.type_param_of_canonical_var(var)?;
        Some(Value::term(kb.make_name_term_from_sym(param)))
    };
    rewrite_type_leaves(kb, ty, &leaf).unwrap_or_else(|| ty.clone())
}

/// `ty` with each of the clause's own type parameters a RULE declares (060.1 §9 item 1) — held
/// in `rigids` beside its sort's, which [`parameters_named`] names — written by its name, as a
/// sort's is. MEASURED before this: `rule pinnedD[T](?a: T, ?b: Int64) :- ?a <=> ?b` said "expected
/// Int64, got ?T", an unknown nothing fixed, where the sort's twin says "got E".
fn rule_parameters_named(kb: &mut KnowledgeBase, rigids: &[(VarId, VarId)], ty: &Value) -> Value {
    let leaf = |kb: &mut KnowledgeBase, v: &Value| -> Option<Value> {
        let var = match v {
            Value::Term { id, .. } => match kb.get_term(*id) {
                Term::Var(Var::Global(g)) => *g,
                _ => return None,
            },
            Value::Var(Var::Global(g)) => *g,
            _ => return None,
        };
        if kb.is_canonical_type_param_var(var) {
            return None;
        }
        // By its rigid's name: a declared parameter's own, a quantified variable's spelling
        // (060.1 §9 item 3).
        let (rigid, _) = rigids.iter().find(|(_, param)| param.raw() == var.raw())?;
        Some(Value::term(kb.make_name_term_from_sym(rigid.name())))
    };
    rewrite_type_leaves(kb, ty, &leaf).unwrap_or_else(|| ty.clone())
}

/// `ty` as a message writes it: read through what the clause's typing bound, each type parameter of
/// the clause by its name.
pub(super) fn type_in_a_message(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    rigids: &[(VarId, VarId)],
    ty: &Value,
) -> Value {
    let walked = walk_type_deep_value(kb, subst, ty);
    let walked = unrigidify_clause_types(kb, rigids, &walked);
    let named = parameters_named(kb, &walked);
    rule_parameters_named(kb, rigids, &named)
}

impl ClauseDisagreement {
    /// The disagreement with its types as the whole clause leaves them, `subst` its
    /// substitution and `rigids` the parameters its bounds were read at: a variable a later
    /// position typed reads at that type.
    pub(super) fn resolved(
        mut self,
        kb: &mut KnowledgeBase,
        subst: &Substitution,
        rigids: &[(VarId, VarId)],
    ) -> Self {
        match &mut self.misfit {
            Misfit::Types {
                expected, actual, ..
            } => {
                for ty in [expected, actual] {
                    *ty = type_in_a_message(kb, subst, rigids, ty);
                }
            }
            Misfit::Unfixed { ty, .. } | Misfit::UnfixedFactGoal { ty, .. } => {
                *ty = type_in_a_message(kb, subst, rigids, ty);
            }
            Misfit::Unchosen { why, .. } => {
                if let WhyUnchosen::Wider { argument, .. } | WhyUnchosen::TypeParameter { argument, .. } = why {
                    *argument = type_in_a_message(kb, subst, rigids, argument);
                }
            }
            Misfit::Unproved { expected, .. } => {
                *expected = type_in_a_message(kb, subst, rigids, expected);
            }
            _ => {}
        }
        self
    }

    /// The load error this disagreement is.
    pub(super) fn to_type_error(&self, kb: &KnowledgeBase) -> TypeError {
        let span = self.span.map(|s| s.span);
        match &self.misfit {
            Misfit::Types {
                expected,
                actual,
                quoted,
            } => TypeError::TypeMismatch {
                span,
                context: self.context.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                site: TypeError::here(),
                quoted: quoted.clone(),
            },
            Misfit::SomeType {
                expected,
                var,
                column: (relation, label),
            } => TypeError::Other {
                span,
                context: self.context.clone(),
                expected: match expected {
                    Some(ty) => type_display_name_value(kb, ty),
                    None => "a receiver of a known type".to_string(),
                },
                // 077 S3b.6b++ — at a type with a part checked only at load, a test at that type
                // narrows nothing there: the test that narrows is at a type with no such part.
                actual: if let Some((part, depth)) =
                    expected.as_ref().and_then(|ty| typer_only_part_found(kb, ty, TestDepth::Value))
                {
                    format!(
                        "a value of some type: `{}.{}` has no type its clauses share, and `{}` is \
                         checked only at load: {}; pass it through a rule that writes a type for \
                         `{}` in its head, at a type that has a test",
                        kb.local_name_of(*relation),
                        kb.local_name_of(*label),
                        type_display_name_value(kb, &part),
                        typer_only_part_words(depth),
                        kb.local_name_of(*var),
                    )
                } else {
                    let var = kb.local_name_of(*var);
                    let narrow = match expected {
                        Some(ty) => narrow_and_pass(var, &type_display_name_value(kb, ty)),
                        None => format!(
                            "narrow it at its type `X`: `SortDomain[X].narrowAndFill(?{var}, ?y)`, and read `?y`"
                        ),
                    };
                    format!(
                        "a value of some type: `{}.{}` has no type its clauses share; {narrow}",
                        kb.local_name_of(*relation),
                        kb.local_name_of(*label),
                    )
                },
                site: TypeError::here(),
            },
            Misfit::Unproved {
                expected,
                proof,
                var,
                column: (relation, label),
            } => {
                let expected = type_display_name_value(kb, expected);
                let narrow = narrow_and_pass(kb.local_name_of(*var), &expected);
                let var = format!("?{}", kb.local_name_of(*var));
                let head = format!("declare it in the head, `{var}: {expected}`");
                let proof = match proof {
                    ProofToWrite::Check => {
                        format!(
                            "{narrow}, or {head}; \
                             either tests the value, and needs the requirement \
                             `SortDomain[{expected}]` in the body or on the sort"
                        )
                    }
                    ProofToWrite::GuardCheck => format!("{narrow}, or {head}"),
                    ProofToWrite::HeadBound => head,
                };
                TypeError::Other {
                    span,
                    context: self.context.clone(),
                    actual: format!(
                        "a value of some type: `{}.{}` has no type its clauses share, and nothing the \
                         clause writes proves `{var}` has type `{expected}`: a goal's column there \
                         tests it only when the clause runs. To give it the type, {proof}",
                        kb.local_name_of(*relation),
                        kb.local_name_of(*label),
                    ),
                    expected,
                    site: TypeError::here(),
                }
            }
            Misfit::SortGoal { error } => error.clone(),
            Misfit::Unfixed { ty, slot, parameter } => {
                let TypeErrorContext::RuleColumn { relation, column } = &self.context else {
                    unreachable!("an unfixed column is a rule goal's column");
                };
                TypeError::UnfixedRelationColumn {
                    span,
                    relation: *relation,
                    column: *column,
                    ty: ty.clone(),
                    slot: slot.clone(),
                    parameter: *parameter,
                    cited_at: CitedAt::Goal,
                }
            }
            Misfit::UnfixedFactGoal { ty, slot, sort } => {
                let TypeErrorContext::RuleColumn { relation, column } = &self.context else {
                    unreachable!("an unfixed fact goal is a rule goal's");
                };
                TypeError::UnfixedFactGoal {
                    span,
                    relation: *relation,
                    sort: *sort,
                    param: *column,
                    ty: ty.clone(),
                    slot: slot.clone(),
                }
            }
            Misfit::Unchosen { why, written } => {
                let TypeErrorContext::RuleColumn { relation, column } = &self.context else {
                    unreachable!("a goal that says no rule is refused at a column");
                };
                TypeError::RuleNotChosen {
                    span,
                    relation: *relation,
                    column: *column,
                    why: why.clone(),
                    written: written.clone(),
                }
            }
            Misfit::Said { expected, actual } => TypeError::Other {
                span,
                context: self.context.clone(),
                expected: expected.clone(),
                actual: actual.clone(),
                site: TypeError::here(),
            },
        }
    }
}

/// A call's argument at a parameter of a stated type, which needs its value's type known: the
/// parameter, its type and where the argument is written.
#[derive(Clone, Debug)]
pub(super) struct Demand {
    context: TypeErrorContext,
    expected: Value,
    span: Option<crate::span::SourceSpan>,
}

/// An argument a rule goal's column of some type meets, with the column as relation and
/// label ([`meet_some_type`]).
#[derive(Clone)]
pub(super) struct SomeTypeArg {
    arg: Rc<NodeOccurrence>,
    column: (Symbol, Symbol),
}

/// 077 S3b.6b++ — a position that reads a variable's value at a type
/// ([`ClauseConstraints::value_reads`]).
#[derive(Clone)]
pub(super) enum ValueRead {
    /// A test the run time makes at the position's type: a relation's column at a type, a
    /// head's bound, `SortDomain[T = X].check` — `by` says which.
    Test { demand: Demand, by: TestBy },
    /// `<=>` or `===` against a side that is no variable — a construction, a literal, a call —:
    /// a test at that side's type, read once the clause is typed.
    Side(Rc<NodeOccurrence>),
    /// A position at a type checked only at load ([`constrain_var_demanded`]): nothing reads
    /// the value there at run time. Kept to say where the clause put the value at the type.
    TyperOnly(Demand),
    /// `<=>` or `===` against another variable, by its De Bruijn index: the two hold one value,
    /// so a test the clause writes on either reads it ([`unproved_at_clause_param`]).
    Alias(u32),
    /// A goal's column the value did not fit: the clause is refused there, and nothing more is
    /// said of the value ([`judge_some_type_value`]), one fault, one refusal.
    Misfit,
}

/// What makes a [`ValueRead::Test`]: a test the clause writes, or the column of a goal it cites.
/// At a type parameter of the clause, only the first two prove a value of some type is of it
/// ([`unproved_at_clause_param`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TestBy {
    /// `SortDomain[T = X].check(?v)`, written in the body.
    Check,
    /// A bound of the clause's own head (`?x: A`).
    HeadBound,
    /// A goal's column at the type (`Wrap[T = A].el(?x)`): the callee's test.
    Column,
}

/// One clause's typing: each variable's type by De Bruijn index, whether the walk found
/// two declared positions of one variable that disagree, and the late positions that did
/// not fit.
pub(super) struct ClauseTyping {
    pub(super) var_types: HashMap<u32, Value>,
    pub(super) contradiction: bool,
    pub(super) disagreements: Vec<ClauseDisagreement>,
    /// The arguments of goals that read nothing: their types, as `var_types` resolves, and
    /// the variables nothing types.
    pub(super) unread: Vec<Value>,
    pub(super) unread_vars: HashSet<u32>,
    /// The variables of some type: a column of some type takes them, and nothing else types
    /// them ([`demands_on_some_type`]), with that column as relation and label.
    pub(super) some_typed: HashMap<u32, (Symbol, Symbol)>,
    /// 077 S3.4 — each goal over a parametrized relation of facts at the type the clause fixes,
    /// in the clause's own terms ([`settle_fact_goals`]), for the rule typing pass to write on
    /// the goal ([`stamp_fact_goal_keys`]).
    pub(super) fact_keys: Vec<FactGoalKey>,
    /// 077 S3.5b — each goal the clause commits to at the types it puts its relation's columns
    /// at, in the terms `var_types` is in ([`settle_goal_column_types`]), for the rule typing pass
    /// to write on the goal ([`stamp_goal_column_types`]).
    pub(super) column_types: Vec<GoalColumnTypes>,
    /// The types for the clause's `fill` goals.
    pub(super) for_fills: FillTypes,
    /// 077 S3b.6b++ — each nullary operation's name the clause reads as its function value, its
    /// position in the terms `var_types` is in, for the body to hold that value
    /// ([`goals_with_settled_values`]).
    pub(super) settled: Vec<SettledValue>,
}

/// The types that the `fill` goals of a clause are added at ([`super::caller_fills`]), beside
/// [`ClauseTyping::var_types`].
#[derive(Default)]
pub(super) struct FillTypes {
    /// [`ClauseConstraints::leaf_types`], in the terms `var_types` is in.
    pub(super) leaf_types: LeafTypes,
    /// [`ClauseConstraints::at_own`], each variable as the types of `var_types` name it.
    pub(super) at_own: Substitution,
}

/// WI-9C2PZ — the canonical type-parameter VARIABLE a declared-type node denotes, if it
/// denotes one.
///
/// Named `declared_type_param_var` until WI-20260923-N3W68, which is also the name of
/// [`crate::kb::op_info::declared_type_param_var`] — a DIFFERENT question (the variable an
/// operation's own bracket declares, by short name) asked of different arguments. Two
/// functions, one name, in one crate.
///
/// The question is NOT "does this look like a type parameter" but "is this a VARIABLE
/// that [`walk_type`] collapses into one canonical identity KB-wide" — because that
/// collapse is exactly the conflation being repaired, so its set is exactly the set to
/// instantiate. Two spellings reach it and both answer here: a parameter already stored
/// as a `Var::Global` (an operation's bracket parameter, WI-1082's elaborated self
/// slot), and one written as its NAME (`T`, `List.T`), which the loader records against
/// its canonical variable through the WI-954 channel [`type_param_global_var`] reads.
///
/// A name with NO canonical variable — a namespace-level opaque `sort Term = ?` — is
/// `None`, and that is a real distinction rather than a miss: it denotes a rigid abstract
/// type, one thing for every reader, so nothing about it conflates and instantiating it
/// would DESTROY information. `walk_type` leaves it alone for the same reason.
///
/// A HIGHER-KINDED PARAMETER IN FUNCTOR POSITION (`M[T = A]`, where `M` is the `Monad`
/// spec's own parameter — `stdlib/anthill/prelude/delay.anthill` writes it) is likewise
/// `None`, and it is the one spelling this cannot reach. Raised by /code-review; the
/// answer is that there is nothing to reach: `Term::Fn`'s functor is a `Symbol`, not a
/// child term, so no variable is representable there — and `walk_type` does not collapse
/// it either (its `extract_sort_ref_sym` answers `None` for a parameterized type and it
/// returns the term unchanged), so the position never conflates in the first place. The
/// ARGUMENTS of such a type are ordinary children and ARE instantiated. Reaching the
/// functor would take a representation change, not a wider predicate here.
///
/// THE FUNCTOR OF A PARAMETERIZED TYPE IS NOT REACHED, and that is a representation limit
/// rather than an omission (found by /code-review). `Monad.flatMap(m: M[T = A], …)` writes
/// its own parameter `M` in the functor position of a `Term::Fn`, which holds a `Symbol`
/// — there is no term there for a variable to occupy, so a higher-kinded parameter cannot
/// be instantiated in this spelling at all. Nothing conflates through it either:
/// `walk_type` reaches its collapse only via `extract_sort_ref_sym`, which answers `None`
/// for anything parameterized, so `M` is left as itself on both paths. The type's
/// ARGUMENTS are ordinary types and are instantiated normally. Making the functor
/// instantiable is a change to `Term::Fn`, not to this function.
///
/// THE TWO CHANNELS AGREE, MEASURED rather than argued. `walk_type` decides "this name is
/// a variable" by `is_sort_param_symbol` plus a `resolve_sort_alias` target that IS a
/// `Var::Global`; this reads the WI-954 canonical map instead, which WI-954 made the
/// single channel precisely so that route would stop being re-derived. A name the first
/// test accepts and the map does not answer for would be a residual conflation, so it was
/// counted: instrumented across the whole `wi_tests` corpus (3151 tests, full stdlib plus
/// every fixture), ZERO names diverged.
pub(super) fn denoted_type_param_var(kb: &KnowledgeBase, t: TermId) -> Option<VarId> {
    match kb.get_term(t) {
        Term::Var(Var::Global(v)) => Some(*v),
        Term::Ref(sym) | Term::Ident(sym) => type_param_global_var(kb, *sym),
        // WI-359: a bare parameter name also surfaces as a nullary `Fn` — the third
        // spelling WI-359 records for a bare parameter name, for the same reason.
        Term::Fn {
            functor,
            pos_args,
            named_args,
        } if pos_args.is_empty() && named_args.is_empty() => type_param_global_var(kb, *functor),
        _ => None,
    }
}

/// WI-9C2PZ — does `t` mention anything [`instantiate_declared_term`] would rewrite?
///
/// A NON-ALLOCATING pre-scan, and it earns its place: the rewrite has to clone a `Fn`'s
/// argument vectors to release the `kb` borrow before recursing, so without this gate
/// every concrete parameter type in every rule-body call would pay a rebuild to produce
/// itself. Measured on a full stdlib load, the large majority of declared parameter /
/// field types mention no parameter at all (`String`, `Int64`, `List[Term]`).
fn declared_type_mentions_param(kb: &KnowledgeBase, t: TermId) -> bool {
    term_any_subterm(kb, t, &|t, _| denoted_type_param_var(kb, t).is_some())
}

/// WI-9C2PZ — the fresh variable `inst` stands `canonical` up as, minted on first use.
///
/// Named after the parameter it instantiates, so a diagnostic reading the resulting type
/// still says `?T` rather than an anonymous id.
fn instantiated_param_var(
    kb: &mut KnowledgeBase,
    canonical: VarId,
    inst: &mut ParamInstantiation,
) -> TermId {
    if let Some(t) = inst.get(&canonical.raw()) {
        return *t;
    }
    let v = kb.fresh_var(canonical.name());
    let t = kb.alloc(Term::Var(Var::Global(v)));
    inst.insert(canonical.raw(), t);
    t
}

/// WI-9C2PZ — [`instantiate_declared_type`]'s term half: rebuild `t` with every type
/// parameter it mentions replaced by this application's fresh variable for it.
fn instantiate_declared_term(
    kb: &mut KnowledgeBase,
    t: TermId,
    inst: &mut ParamInstantiation,
) -> TermId {
    if let Some(canonical) = denoted_type_param_var(kb, t) {
        return instantiated_param_var(kb, canonical, inst);
    }
    let Term::Fn {
        functor,
        pos_args,
        named_args,
    } = kb.get_term(t)
    else {
        return t;
    };
    let functor = *functor;
    let pos_args = pos_args.clone();
    let named_args = named_args.clone();
    let pos_args: SmallVec<[TermId; 4]> = pos_args
        .into_iter()
        .map(|a| instantiate_declared_term(kb, a, inst))
        .collect();
    let named_args: SmallVec<[(Symbol, TermId); 2]> = named_args
        .into_iter()
        .map(|(k, a)| (k, instantiate_declared_term(kb, a, inst)))
        .collect();
    kb.alloc(Term::Fn {
        functor,
        pos_args,
        named_args,
    })
}

/// WI-9C2PZ — a callee's declared parameter / field type with ITS OWN type parameters
/// instantiated by `inst`, so what this call site records is a type of something HERE.
///
/// WHAT WAS WRONG WITHOUT IT. [`collect_rule_var_types`] reads the declared type straight
/// out of the signature, and every written occurrence of one parameter denotes ONE
/// canonical variable KB-wide (WI-954). So every `eq` call in every rule in the KB
/// recorded the same `anthill.prelude.PartialEq.T` — for variables of unrelated types.
/// WI-741 made that survivable (a bare parameter neither displaces nor contradicts a
/// concrete type, and [`relation_clause_columns`] normalized it to a variable keyed BY
/// THE PARAMETER SYMBOL so column correlation survived) without touching the conflation
/// itself, which cost three things: two independent calls were treated as ONE correlation
/// class (`rule twoeq(?x, ?n) :- gen(?x, ?n), eq(?x, "a"), eq(?n, 1)` gave its two columns
/// one variable, so the CORRECT citation `twoeq("a", 1)` was refused); a variable forced
/// equal to a concrete one did not inherit its type; and which correlation class a
/// variable joined was decided by whichever parameter reached it first.
///
/// Instantiating per application retires all three at the producer, and retires WI-741's
/// two special cases with them: a per-call variable is an ordinary unification variable,
/// so [`constrain_vid`] can just unify. That unification is where `eq(?x, ?y), parent(of:
/// ?x, is: ?)` learns that BOTH variables are `String` — but it learns it into the
/// SUBSTITUTION, so the answer only reaches `var_types` because
/// [`collect_rule_var_types`] now resolves the map through it. The two halves are one
/// change and neither is separately correct; the measurement is at
/// `wi_9c2pz_per_application_type_params_test`'s control table.
///
/// The second half of the answer is WHETHER anything was instantiated — the gate on
/// [`constrain_literal_arg`]'s channel. It is threaded rather than re-derived by walking
/// the result for variables: the two questions have the same answer (after this runs, a
/// declared type carries a flexible variable exactly when this call minted one for it),
/// and only the threaded one says which question is being asked.
///
/// A `Value::Node` type carrier goes through the shared σ walk rather than the term
/// rebuild — the same [`crate::kb::node_occurrence::subst_value_type`] that
/// [`instantiate_poly_type`] freshens a ∀'s binders with, and for its reason: a
/// hand-rolled Node walk drifts from the σ every other rewriter uses.
///
/// NOTHING DRIVES THAT ARM, and saying so is better than letting the green suite imply
/// otherwise. Instrumented across the whole `wi_tests` corpus, a Node-carried declared
/// type reached here exactly TWICE, both times carrying zero variables — so both took the
/// early return and the freshening below has never run. Two bounds follow and neither is
/// a silent skip: the arm is written for the case rather than verified on it, and it
/// reaches the VARIABLE spelling ONLY — a parameter NAME nested inside a Node-carried type
/// (an arrow parameter's `S`, say) would not be reached, and would stay conflated as it is
/// today. Both become live together, when the WI-342 P4 producers start handing this
/// collector Node-carried parameterized types; the population to re-measure is this
/// counter.
pub(super) fn instantiate_declared_type(
    kb: &mut KnowledgeBase,
    ty: &Value,
    inst: &mut ParamInstantiation,
) -> (Value, bool) {
    match ty {
        Value::Term { id, .. } => {
            if !declared_type_mentions_param(kb, *id) {
                return (ty.clone(), false);
            }
            (Value::term(instantiate_declared_term(kb, *id, inst)), true)
        }
        _ => {
            let mut vars: Vec<VarId> = Vec::new();
            let mut seen = HashSet::new();
            crate::kb::node_occurrence::collect_value_type(kb, ty, &mut vars, &mut seen);
            if vars.is_empty() {
                return (ty.clone(), false);
            }
            let mut sigma = Substitution::new();
            for v in vars {
                let t = instantiated_param_var(kb, v, inst);
                sigma.bind_term(kb, v, t);
            }
            (
                crate::kb::node_occurrence::subst_value_type(kb, ty, &sigma).0,
                true,
            )
        }
    }
}

/// WI-20260923-32XFQ — an applied ARGUMENT as the two constraint walkers read it: a rule
/// head's `TermId` argument ([`collect_term_type_constraints`]) or a body OCCURRENCE
/// ([`collect_occurrence_type_constraints`]). The two questions either asks of one, and all
/// that differed between the twins they used to keep "in step on purpose": is it a
/// literal, and is it a variable — keyed by a `Global`'s raw id or a De Bruijn index, the
/// one key space a rule's head term and its body occurrences share.
pub(super) trait ConstrainedArg {
    fn literal(&self, kb: &KnowledgeBase) -> Option<Literal>;
    fn var_key(&self, kb: &KnowledgeBase) -> Option<u32>;
    /// The constructor an entity construction applies, or a constant constructor names.
    fn constructor(&self, kb: &KnowledgeBase) -> Option<Symbol>;
    /// Whether the argument is a bare name — what a `Symbol` slot holds
    /// ([`reflect_slot_admits`]).
    fn is_name(&self, kb: &KnowledgeBase) -> bool;
    /// The name that the argument is, where nothing declares it: a symbolic constant
    /// (kernel-language §5.3).
    fn undeclared_name(&self, kb: &KnowledgeBase) -> Option<Symbol>;
    /// Whether the argument is a type written as data — a value of `Type` (proposal 055 §2).
    fn is_type_value(&self, kb: &KnowledgeBase) -> bool;
    /// The type the argument writes, printed as a mismatch quotes it, where
    /// [`Self::is_type_value`]; `None` for any other argument.
    fn type_value_text(&self, kb: &KnowledgeBase) -> Option<String>;
    /// Where the argument was written, where it carries a place.
    fn span(&self) -> Option<crate::span::SourceSpan>;
}

impl ConstrainedArg for TermId {
    fn literal(&self, kb: &KnowledgeBase) -> Option<Literal> {
        match kb.get_term(*self) {
            Term::Const(lit) => Some(lit.clone()),
            _ => None,
        }
    }
    fn var_key(&self, kb: &KnowledgeBase) -> Option<u32> {
        match kb.get_term(*self) {
            Term::Var(Var::Global(vid)) => Some(vid.raw()),
            Term::Var(Var::DeBruijn(idx)) => Some(*idx),
            _ => None,
        }
    }
    fn constructor(&self, kb: &KnowledgeBase) -> Option<Symbol> {
        match kb.get_term(*self) {
            Term::Fn { functor, .. } | Term::Ref(functor) => Some(*functor),
            _ => None,
        }
        .filter(|f| is_construction_functor(kb, *f))
    }
    fn is_name(&self, kb: &KnowledgeBase) -> bool {
        matches!(kb.get_term(*self), Term::Ref(_))
    }
    fn undeclared_name(&self, kb: &KnowledgeBase) -> Option<Symbol> {
        match kb.get_term(*self) {
            Term::Ident(name) => Some(*name),
            _ => None,
        }
    }
    fn is_type_value(&self, kb: &KnowledgeBase) -> bool {
        is_type_written_as_data(kb, &TermIdView(*self))
    }
    fn type_value_text(&self, kb: &KnowledgeBase) -> Option<String> {
        self.is_type_value(kb).then(|| {
            crate::persistence::print::TermPrinter::new(kb).print_value(&Value::term(*self))
        })
    }
    fn span(&self) -> Option<crate::span::SourceSpan> {
        None
    }
}

impl ConstrainedArg for Rc<NodeOccurrence> {
    fn literal(&self, _kb: &KnowledgeBase) -> Option<Literal> {
        match self.as_expr() {
            Some(Expr::Const(lit)) => Some(lit.clone()),
            _ => None,
        }
    }
    fn var_key(&self, _kb: &KnowledgeBase) -> Option<u32> {
        match self.as_expr() {
            Some(Expr::Var(Var::Global(vid))) => Some(vid.raw()),
            Some(Expr::Var(Var::DeBruijn(idx))) => Some(*idx),
            _ => None,
        }
    }
    fn constructor(&self, kb: &KnowledgeBase) -> Option<Symbol> {
        let expr = self.as_expr()?;
        match expr {
            Expr::Ref(name) => Some(*name),
            _ => expr_call_parts(expr).map(|(functor, _, _)| functor),
        }
        .filter(|f| is_construction_functor(kb, *f))
    }
    fn is_name(&self, _kb: &KnowledgeBase) -> bool {
        matches!(self.as_expr(), Some(Expr::Ref(_)))
    }
    fn undeclared_name(&self, _kb: &KnowledgeBase) -> Option<Symbol> {
        match self.as_expr() {
            Some(Expr::Ident(name)) => Some(*name),
            _ => None,
        }
    }
    fn is_type_value(&self, _kb: &KnowledgeBase) -> bool {
        matches!(self.as_expr(), Some(Expr::TypeValue { .. }))
    }
    fn type_value_text(&self, kb: &KnowledgeBase) -> Option<String> {
        self.is_type_value(kb)
            .then(|| crate::persistence::print::TermPrinter::new(kb).print_occurrence(self))
    }
    fn span(&self) -> Option<crate::span::SourceSpan> {
        Some(self.span)
    }
}

/// WI-9C2PZ — constrain one applied ARGUMENT position: [`constrain_vid`] for a variable,
/// plus the LITERAL channel a variable position does not need — for either walker's
/// carrier ([`ConstrainedArg`]), which is what used to be two twins kept in step by hand.
///
/// A literal argument is not a variable, so it recorded nothing at all — and for a
/// parameter that is the difference between knowing the parameter's type and never
/// knowing it. `rule twoeq(?x, ?n) :- gen(?x, ?n), eq(?x, "a"), eq(?n, 1)` has no other
/// typing source for either column (a rule subgoal types nothing), so without this the
/// two columns instantiate to two unconstrained variables — independent, which is the
/// repair, but also untyped, so `twoeq(1, "a")` would be accepted as readily as
/// `twoeq("a", 1)`. Reading the literal makes the columns `String` and `Int64`. The gate
/// that scopes it is [`constrain_literal_arg`]'s.
///
/// A type written as data is read as a literal is, at `Type`. Anything else that is not a
/// variable constrains nothing here, and the answer is `false`: the position's type is then
/// the argument's own to meet, where its walker reaches it ([`NestedPositions`]).
pub(super) fn constrain_arg<A: ConstrainedArg>(
    kb: &mut KnowledgeBase,
    arg: &A,
    expected_type: &Value,
    instantiated: bool,
    // The call's parameter, where the position is a call's argument, which needs its value's
    // type known.
    demand: Option<Demand>,
    st: &mut ClauseConstraints,
) -> bool {
    if reflect_slot_admits(kb, expected_type, arg.is_name(kb)) {
        return true;
    }
    if let Some(lit) = arg.literal(kb) {
        constrain_literal_arg(kb, &lit, expected_type, instantiated, &mut st.subst);
        return true;
    }
    // A type written as data is a value of `Type`, as a literal is a value of its sort
    // (proposal 055 §2). Walked as data instead, a constructor's type face read as the
    // constructor: `[Untrusted[], 3]` typed its element `Level`, and refused the `3` for it.
    if arg.is_type_value(kb) {
        if instantiated {
            let type_ty = type_type_value(kb);
            unify_types(kb, &mut st.subst, expected_type, &type_ty);
        }
        return true;
    }
    if let Some(vid) = arg.var_key(kb) {
        constrain_vid(kb, vid, expected_type, instantiated, demand, st);
        return true;
    }
    false
}

/// Shared core of [`constrain_arg`]'s variable arm: record the
/// var's expected type, or unify against an existing one (keyed by the var's
/// raw id / De Bruijn idx — the same key space for a rule's head term and its
/// body occurrences, both closed against the same `vars`).
///
/// WI-9C2PZ — A PER-CALL PARAMETER IS A PLACEHOLDER, NOT A STATEMENT ABOUT THE VARIABLE,
/// and the two arms below are what that costs. Every position is UNIFIED now (WI-741's
/// "a bare parameter never unifies" arms are gone — they existed because the parameter
/// was one variable shared by every call in the KB, and [`instantiate_declared_type`]
/// removed that), but two things still turn on where a type came from:
///
///   * A DECLARED position TAKES OVER from a parameter placeholder. `var_types` answers
///     "what do this variable's own positions say", and a callee's parameter says
///     nothing — it is recorded so the correlation survives (`eq(?x, ?y)` puts both
///     variables on one variable), not as an answer.
///   * A DISAGREEMENT INVOLVING A PARAMETER IS THE CALL'S FAULT, NOT THE VARIABLE'S, so
///     it must NOT set `subst.contradiction`. That flag makes [`type_rule_bodies`] skip
///     the rule entirely — no dispatch, no WI-603 stamping, and for a namespace-level
///     rule no report at all — which SUPPRESSES the located error the ordinary call
///     check would raise. MEASURED, three shapes, all found by /code-review after the
///     first cut set the flag unconditionally:
///
///     | rule | before | first cut |
///     |---|---|---|
///     | `row(a: ?a, s: ?s), eq(?a, ?s)` | `eq.b (op-arg): expected Int64, got String` | LOADS CLEAN |
///     | `holder(f: ?f), eq(?f, 0)` | `eq.b (op-arg): expected Float, got Int64` | LOADS CLEAN |
///     | `eq(?x, "s"), scored(pts: ?x)` | `eq.b (op-arg): expected Int64, got String` | LOADS CLEAN |
///
///     The third is why the test is on the RECORD's provenance and not just on this
///     call's: the placeholder was pinned to `String` by a literal, and it is the
///     `scored` position arriving afterwards that must take over so the `eq` call is
///     still checked against `Int64`.
///
/// What still sets the flag is what always did and what nothing else reports: two
/// DECLARED positions of one variable that disagree (`parent(of: ?x, is: ?), scored(who:
/// ?, pts: ?x)`). Entity constructors in goal position are not calls, so no located check
/// covers them — measured, that shape loads clean at namespace level on both trees.
fn constrain_vid(
    kb: &mut KnowledgeBase,
    vid: u32,
    expected_type: &Value,
    from_param: bool,
    demand: Option<Demand>,
    st: &mut ClauseConstraints,
) {
    if st.uncommitted {
        st.uncommitted_vars.insert(vid);
    }
    match demand {
        None => {
            st.demand_only.remove(&vid);
        }
        Some(demand) if !st.var_types.contains_key(&vid) => {
            st.demand_only.insert(vid, demand);
        }
        Some(_) => {}
    }
    let Some(existing) = st.var_types.get(&vid).cloned() else {
        // Nothing known yet — record what this position says.
        st.var_types.insert(vid, expected_type.clone());
        if from_param {
            st.param_backed.insert(vid);
        }
        return;
    };
    let existing_from_param = st.param_backed.contains(&vid);
    // Unify either way: that is what binds a call's parameter to the variable's concrete
    // type, so a SIBLING argument of the same call inherits it.
    let unified = unify_types(kb, &mut st.subst, &existing, expected_type);
    if !unified && !from_param && !existing_from_param {
        st.subst.contradiction = true;
    }
    if !unified && from_param && existing_from_param && !st.uncommitted {
        st.placeholder_clashes.push((vid, existing.clone(), expected_type.clone()));
    }
    // A declared position takes over from a placeholder — including when the two just
    // disagreed, because the declared type is what the variable is and recording it is
    // what leaves the offending CALL checkable.
    if !from_param && existing_from_param {
        st.var_types.insert(vid, expected_type.clone());
        st.param_backed.remove(&vid);
    } else if unified {
        // A binding this position writes and the recorded type leaves unwritten is the
        // variable's ([`with_written_bindings`]).
        let existing = walk_type_deep_value(kb, &st.subst, &existing);
        if let Some(written) = with_written_bindings(kb, &existing, expected_type) {
            st.var_types.insert(vid, written);
        }
    }
}

/// `existing` with each binding `written` writes and it leaves unwritten, where the two are
/// applications of one sort that unify: a parameter a position leaves unwritten is open there
/// (kernel-language §5.2), and a position that writes it says which. `MySet[T = String]` and
/// `MySet[T = String, O = ByLength]` give `MySet[T = String, O = ByLength]`; a binding both
/// write is merged the same way. `None` where `written` adds nothing.
pub(super) fn with_written_bindings(
    kb: &mut KnowledgeBase,
    existing: &Value,
    written: &Value,
) -> Option<Value> {
    // A bare sort is its application with nothing written.
    let application = |t: TypeExtractor| match t {
        TypeExtractor::Parameterized { base, bindings } => Some((base, bindings)),
        TypeExtractor::SortRef(base) => Some((base, Vec::new())),
        _ => None,
    };
    let (base, has) = application(extract_type(kb, existing))?;
    let (other, adds) = application(extract_type(kb, written))?;
    if kb.canonical_sort_sym(base) != kb.canonical_sort_sym(other) {
        return None;
    }
    let mut out = has;
    let mut changed = false;
    for (key, value) in adds {
        match out.iter().position(|(k, _)| same_label(kb, *k, key)) {
            Some(at) => {
                let inner = out[at].1.clone();
                if let Some(merged) = with_written_bindings(kb, &inner, &value) {
                    out[at].1 = merged;
                    changed = true;
                }
            }
            None => {
                out.push((key, value));
                changed = true;
            }
        }
    }
    if !changed {
        return None;
    }
    let base = kb.make_sort_ref(base);
    Some(parameterized_value(
        kb,
        base,
        &out,
        crate::kb::node_occurrence::empty_span(),
        None,
    ))
}

/// WI-246: occurrence-body twin of [`collect_term_type_constraints`] — walk a
/// rule-body goal OCCURRENCE, constraining op-arg (positional) / entity-field
/// (named) var positions to their declared types. Mirrors the term walker's
/// op/entity functor dispatch and recursion, reading `Expr` instead of
/// `Term::Fn` so the typer no longer reads the term body. Control-flow / reflect
/// forms add no constraints themselves but are recursed into via their children.
///
/// Reflect-data forms carry their sub-pattern / param / type-annotation as
/// `TermId` fields (not occ children), which `for_each_child` does not
/// enumerate. They are closed to the rule's De Bruijn space by
/// `node_to_debruijn`, so we type-check them via the term collector — covering
/// op/entity calls nested in a pattern/param exactly as the term walker did.
pub(super) fn collect_occurrence_type_constraints(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    position: Option<&Value>,
    pos: BodyPos,
    committed: bool,
    st: &mut ClauseConstraints,
) {
    // WI-20261124-YFD7F S0 — what this occurrence's positions type is a committed goal's only
    // where the occurrence is ([`ClauseConstraints::uncommitted`]).
    let outer = st.uncommitted;
    st.uncommitted = !committed;
    walk_occurrence_type_constraints(kb, occ, position, pos, committed, st);
    st.uncommitted = outer;
}

/// [`collect_occurrence_type_constraints`]' walk, with `st.uncommitted` set for it.
fn walk_occurrence_type_constraints(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    // The declared type of the position `occ` fills, where its parent is an application
    // that declares one ([`NestedPositions`]); `None` for a top-level goal.
    position: Option<&Value>,
    // Where in the body `occ` sits, as the dispatch walk reads it ([`BodyPos`]): a goal is
    // read as a relation, a call's result column or a call, and data as data.
    pos: BodyPos,
    // Whether `occ` is part of a goal the clause commits to — a conjunct, not a `|` branch,
    // a quantifier's body or a negation ([`GoalCommit::Top`]). Only such a goal's positions
    // are read after the walk: a branch types a variable for the branch alone, so
    // `(pi(?x) | ps(?x))` over an `Int64` and a `String` column would make `?x` the first.
    committed: bool,
    st: &mut ClauseConstraints,
) {
    // Whether `occ` is an argument of an operation's call: its parent says so for it alone, and
    // nothing beneath it inherits it.
    let at_operation = std::mem::take(&mut st.lambda_at_operation);
    let coerces = std::mem::take(&mut st.at_coercing_slot);
    // WI-298: descend into Pattern children so a var living in a pattern's
    // nested type-annotation Expr leaf gets the same op-arg / entity-field
    // constraint walk applied to the rest of the rule. Symmetric with
    // `node_to_debruijn` and `collect_occurrence_global_vars_ordered`.
    if occ.as_pattern().is_some() {
        for_each_pattern_child(occ, |c| {
            collect_occurrence_type_constraints(kb, c, None, BodyPos::Untyped, false, st)
        });
        return;
    }
    let Some(expr) = occ.as_expr() else { return };
    // A type written as a term — the spec instance of a `require[…]`, a projection in it,
    // a sort's bracket written as a value — is no data, and nothing in it is typed.
    if type_written_as_term(kb, expr) {
        return;
    }
    let goal = matches!(pos, BodyPos::Goal(_) | BodyPos::GoalTuple(_));
    // 077 S3b.6b++ (decided with the user 2026-12-15, "Check at load") — AN OPERATION WITH
    // PARAMETERS NAMED WITHOUT PARENTHESES IS ITS FUNCTION VALUE (§5.4), as the run time reads it:
    // at a construction's field or a collection's element it is typed as an operation body types
    // the reference, and met with the position as a lambda is ([`LatePosition::LambdaArg`]) — at
    // a position no type fixed yet too, an element of a list whose type a later goal gives (`?l
    // <=> [fs], colL(?l)`). A nullary one is its function value at a function type its result
    // does not fit, as the clause has typed the position so far (decided with the user
    // 2026-12-16, "Pass the function"): `h0(f: seven)` at `f: () -> Int64`. MEASURED before:
    // refused at load, "expected () -> Int64, got Int64" ([`nullary_function_value_at`]).
    if let Some(position) = position.filter(|_| committed && !goal) {
        if names_a_function_value(kb, occ) || lift_nullary_name(kb, st, occ, position) {
            st.late.push(LatePosition::LambdaArg {
                lambda: Rc::clone(occ),
                position: position.clone(),
                at: if at_operation { LambdaAt::OperationParameter } else { LambdaAt::Value },
            });
            return;
        }
    }
    // A dotted name of an OPERATION is read as its one-segment name is (WI-20261030-4BXDW,
    // [`dotted_citation_operation`]): a nullary one is its call, `S.seven` as `seven()`, and any
    // other is no call — its segments spell a name, and are no `field_access` application's
    // arguments. Read as that application, `?f <=> S.seven` gave `?f` the chain's type and loaded
    // beside `applyThunk(?f)`, undecided at run time, where `?f <=> seven` is refused.
    let no_args: (&[Rc<NodeOccurrence>], &[(Symbol, Rc<NodeOccurrence>)]) = (&[], &[]);
    let parts = match occ
        .is_dot_chain()
        .then(|| dotted_operation_through(kb, occ))
        .flatten()
    {
        Some((op, _)) if operation_is_nullary(kb, op) => Some((op, no_args.0, no_args.1)),
        Some(_) => None,
        // An arrow's components are data, walked below; the arrow itself is no call.
        None => clause_call_parts(expr).filter(|_| !rule_body_type_term(kb, expr)),
    };
    let mut return_nested: Option<NestedPositions> = None;
    let nested = match parts {
        Some((functor, pos_args, named_args)) => {
            if goal {
                refuse_other_arity(kb, occ, functor, pos_args.len() + named_args.len(), st);
                // A `check` the typer lowered to its dispatch (`apply_check`,
                // `typing::block_members`) narrows as the goal written in its place: a relation's
                // columns are typed again off its stored clauses ([`rule_goal_columns_unopened`]),
                // which hold the lowered goal. MEASURED before: over `rule onlyInt(?x) :-
                // SortDomain[T = Int64].check(?x, [], ?)`, a rule body's `onlyInt(true)` was refused at
                // load and the query `onlyInt(true)` answered nothing.
                let mut written = occ;
                while let Some(from) = written.synthesized_from() {
                    written = from;
                }
                if let Some(written) = written.as_expr() {
                    constrain_check_test(kb, written, committed, st);
                }
                // Nor does the dispatch hold the types the rule's declaration writes for its
                // other columns.
                if let (false, true, Some(Expr::Apply { functor, .. })) =
                    (Rc::ptr_eq(written, occ), committed, written.as_expr())
                {
                    if kb.declared_columns.contains_key(functor) {
                        st.late.push(LatePosition::RuleGoal {
                            functor: *functor,
                            goal: Rc::clone(written),
                        });
                    }
                }
            }
            // WI-20261124-YFD7F S0 — `<=>` and `===` are resolver builtins, which the call check
            // that types `=` and `!=` (a spec operation's call) skips
            // (`rule_dispatch::call_dispatch_shape`); their sides meet at one placeholder `T`,
            // so a disagreement there is "the call's fault" ([`constrain_vid`]) with no call
            // check to report it. Their sides are compared here instead, once the clause is
            // typed. A `|` branch types a variable for the branch alone (`committed` false) and
            // is not compared.
            if let ([a, b], true, true) = (pos_args, goal && committed, named_args.is_empty()) {
                if matches!(
                    kb.builtin_of(functor),
                    Some(
                        crate::kb::resolve::BuiltinTag::Unify
                            | crate::kb::resolve::BuiltinTag::StructEq
                            | crate::kb::resolve::BuiltinTag::StructNeq
                    )
                ) {
                    st.late.push(LatePosition::EqualitySides {
                        functor,
                        a: Rc::clone(a),
                        b: Rc::clone(b),
                    });
                }
                // 077 S3b.6b++ — `<=>` and `===` against a side that is no variable test the
                // variable side at that side's type; `!==` tests nothing.
                if matches!(
                    kb.builtin_of(functor),
                    Some(crate::kb::resolve::BuiltinTag::Unify | crate::kb::resolve::BuiltinTag::StructEq)
                ) {
                    for (side, other) in [(a, b), (b, a)] {
                        match (side.var_key(kb), other.var_key(kb)) {
                            (Some(d), None) => st.value_reads.push((d, ValueRead::Side(Rc::clone(other)))),
                            (Some(d), Some(e)) if d != e => st.value_reads.push((d, ValueRead::Alias(e))),
                            _ => {}
                        }
                    }
                }
            }
            if let [binder, collection, ..] = pos_args {
                if matches!(
                    kb.builtin_of(functor),
                    Some(crate::kb::resolve::BuiltinTag::ForallIn | crate::kb::resolve::BuiltinTag::SomeIn)
                ) {
                    st.late.push(LatePosition::Element {
                        binder: Rc::clone(binder),
                        collection: Rc::clone(collection),
                    });
                }
            }
            let bracket = call_bracket_instances(kb, occ, expr, functor);
            // 077 S3.4 — A GOAL OVER AN ENTITY'S FACTS IS AT ITS SORT, at the parameters the
            // clause fixes: the construction meets a fresh instance of the sort's own application,
            // whose variables are read once the clause is typed ([`settle_fact_goals`]). 077 S3.5c
            // — a goal the clause does not commit to too, read in its scope
            // ([`settle_scoped_goals`]): a goal is no value, so the slot a connective declares for
            // it (`not(query: Term)`) is not its type.
            let (fact_own, fact_goal) = match (goal && (position.is_none() || !committed))
                .then(|| entity_fact_goal_position(kb, functor))
                .flatten()
            {
                Some((own, sort, slots)) => (Some(own), Some((sort, slots))),
                None => (None, None),
            };
            let position = fact_own.as_ref().or(position);
            let (mut nested, result) =
                constrain_application(kb, functor, pos_args, named_args, &bracket, position, st);
            if let Some((sort, slots)) = fact_goal {
                let fact_goal = EntityFactGoal {
                    goal: Rc::clone(occ),
                    functor,
                    sort,
                    slots,
                };
                if committed {
                    st.fact_goals.push(fact_goal);
                } else {
                    let scope = st.goal_scope();
                    st.scoped.fact_goals.push((scope, fact_goal));
                }
            }
            // An operation named without parentheses where the call expects a function is that
            // function (§5.4), typed with the call by the dispatch walk, which types the call
            // whole at its parameters; its argument is no call's result. Written alone, as a
            // member (`Box.inc`, an operation body's lowering of a dotted name inside a form),
            // or as a rule body's dotted chain (`S.twice`).
            let written_alone = pos_args
                .iter()
                .chain(named_args.iter().map(|(_, a)| a))
                .any(|a| a.is_paren_less() || a.is_dot_chain());
            if written_alone
                && matches!(
                    call_dispatch_shape(kb, occ, pos),
                    Some(CallDispatch::Fragment | CallDispatch::Checked | CallDispatch::BodyLessSpecOp)
                )
            {
                nested.retain(|(index, ty)| {
                    let arg = pos_args
                        .get(*index)
                        .or_else(|| named_args.get(*index - pos_args.len()).map(|(_, a)| a));
                    !arg.is_some_and(|arg| operation_name_as_function(kb, &st.subst, arg, ty))
                });
            }
            // An equality declares no position for its sides, so a side that holds a lambda
            // gives the other its type itself: the operation-body typer's, read once the
            // clause types what the lambda's body reads. A data walk reads no lambda's type. A
            // call's side is typed by its result ([`LatePosition::CallResult`]).
            if let ([a, b], true) = (pos_args, committed && kb.is_equality_connective_functor(functor)) {
                // So does a side that names an operation's function value (`?g <=> fs`, `?l <=>
                // [fs]`), typed as an operation body types the reference (077 S3b.6b++, decided
                // with the user 2026-12-15, "Check at load").
                for (lambda, other) in [(a, b), (b, a)] {
                    if (!is_operation_call(kb, lambda) || names_a_function_value(kb, lambda))
                        && holds_a_function_value(kb, lambda)
                    {
                        st.late.push(LatePosition::LambdaValue {
                            lambda: Rc::clone(lambda),
                            other: Rc::clone(other),
                        });
                    }
                }
                for (construction, other) in [(a, b), (b, a)] {
                    if let (Some(var), true) = (other.var_key(kb), constructs_a_value(kb, construction)) {
                        st.late.push(LatePosition::ConstructedValue {
                            construction: Rc::clone(construction),
                            var,
                        });
                    }
                }
                for (call, other) in [(a, b), (b, a)] {
                    let is_call = is_operation_call(kb, call) && !names_a_function_value(kb, call);
                    if let (Some(var), true) = (other.var_key(kb), is_call) {
                        st.late.push(LatePosition::CalledValue {
                            call: Rc::clone(call),
                            var,
                        });
                    }
                    if is_call && constructs_a_value(kb, other) {
                        st.late.push(LatePosition::CalledPattern {
                            call: Rc::clone(call),
                            pattern: Rc::clone(other),
                        });
                    }
                }
            }
            // THE CALL'S RESULT IS OF THE SLOT IT FILLS, and at goal position the extra
            // argument of `f(a₁…aₙ, ?r)` is that result (§5.3's functional relation): what
            // the resolver reads the goal as, asked of the resolver. A goal is no value, so
            // the slot a connective declares for it (`not(query: Term)`) is not its type.
            if let Some(result) = result.filter(|_| committed) {
                if goal {
                    if let Some((_, n)) = kb.functional_relation_goal(&Value::Node(Rc::clone(occ)))
                    {
                        if let Some(arg) = pos_args.get(n) {
                            st.late.push(LatePosition::ResultColumn {
                                arg: Rc::clone(arg),
                                result,
                                goal: Rc::clone(occ),
                            });
                        }
                    }
                } else if let Some(position) = position {
                    st.late.push(LatePosition::CallResult {
                        position: position.clone(),
                        coerces,
                        result,
                        at: occ.span,
                        call: Rc::clone(occ),
                    });
                }
            }
            if goal {
                // A rule that a sort declares with the types of its columns is a relation too,
                // which its sort's providers answer.
                let relation = rule_goal_functor(kb, expr, pos)
                    .or_else(|| kb.declared_columns.contains_key(&functor).then_some(functor));
                if let Some(functor) = relation {
                    if committed {
                        st.late.push(LatePosition::RuleGoal {
                            functor,
                            goal: Rc::clone(occ),
                        });
                    } else {
                        let scope = st.goal_scope();
                        st.scoped.goals.push((scope, functor, Rc::clone(occ)));
                    }
                }
            }
            nested
        }
        None => {
            match expr {
                Expr::Ref(name) => {
                    constrain_constant_constructor(kb, *name, position, st)
                }
                // A tuple is of the tuple of its components' types, as its reflect twin is
                // ([`collection_literal_type`]): `?t <=> (1, 2)` makes `?t` an `(Int64, Int64)`.
                Expr::TupleLit { positional, named } => {
                    let mut nested = NestedPositions::new();
                    let mut component = |kb: &mut KnowledgeBase, index: usize, arg: &Rc<NodeOccurrence>, st: &mut ClauseConstraints| {
                        let name = kb.intern("element");
                        let fresh = kb.fresh_var(name);
                        let ty = Value::term(kb.alloc(Term::Var(Var::Global(fresh))));
                        if !constrain_arg(kb, arg, &ty, true, None, st) {
                            nested.push((index, ty.clone()));
                        }
                        ty
                    };
                    let pos: Vec<Value> =
                        positional.iter().enumerate().map(|(i, a)| component(kb, i, a, st)).collect();
                    let labelled: Vec<(Symbol, Value)> = named
                        .iter()
                        .enumerate()
                        .map(|(j, (label, a))| (*label, component(kb, positional.len() + j, a, st)))
                        .collect();
                    let ty = tuple_value_type(kb, pos, labelled);
                    if let Some(position) = position {
                        let mut trial = st.subst.clone();
                        if unify_types(kb, &mut trial, position, &ty) {
                            st.subst = trial;
                        }
                    }
                    return_nested = Some(nested);
                }
                Expr::DotApply { .. } => {
                    if let Some(position) = position.filter(|_| committed) {
                        st.late.push(LatePosition::DotResult {
                            dot: Rc::clone(occ),
                            position: position.clone(),
                            coerces,
                        });
                    }
                }
                expr if typed_as_a_body_is(expr) => {
                    if let Some(position) = position.filter(|_| committed) {
                        st.late.push(LatePosition::LambdaArg {
                            lambda: Rc::clone(occ),
                            position: position.clone(),
                            at: if at_operation {
                                LambdaAt::OperationParameter
                            } else if coerces && !matches!(expr, Expr::Lambda { .. }) {
                                LambdaAt::OptionValue
                            } else {
                                LambdaAt::Value
                            },
                        });
                    }
                }
                _ => {}
            }
            return_nested.take().unwrap_or_default()
        }
    };
    // Every other form adds no constraint of its own and is reached through the child
    // walk below.
    //
    // WI-819: `Expr::Let` no longer has a type-positional field. Its
    // annotation is an Expr-kind child of the PATTERN occurrence, and the
    // pattern arm at the top of this function already descends into it — so
    // a ground annotation's nested op/entity calls are constrained through
    // the SAME recursion, not a parallel term-collector call.
    // WI-318: Lambda / LambdaWithin params AND MatchBranch.pattern
    // are now Pattern-kind occurrences walked by `for_each_child`
    // below. Any nested TermId-typed children (e.g. a Var pattern's
    // type_ann Expr-kind occurrence) are reached via that recursion;
    // no explicit term-level call needed here.
    //
    // An application's children are its arguments, positional then named
    // (`for_each_child`), which is the order [`NestedPositions`] counts in.
    let mut children: SmallVec<[Rc<NodeOccurrence>; 8]> = SmallVec::new();
    for_each_child(expr, |c| children.push(Rc::clone(c)));
    let child_pos = child_body_positions(kb, expr, pos, children.len());
    let operation_call = is_operation_call(kb, occ);
    // A goal that is a relation's, an operation's that clauses define among them, is typed by
    // nothing past this walk, and nothing is wrapped in it.
    let relation_goal = goal
        && matches!(
            call_dispatch_shape(kb, occ, pos),
            None | Some(CallDispatch::Subgoal)
        );
    // A slot takes a `some(…)` around a payload where it is DECLARED an `Option`
    // ([`put_computed_payloads_in_some`]): a field declared `b: A` holds what `A` is, and `pr(a:
    // opt(1), b: txt(1))`, whose `a` makes it an `Option`, is refused at `b`; so is `b:
    // same(txt(1))`, over `same[A](a: A) -> A`, whose call is typed with no word of the field.
    // What a written `some(…)` holds stands in the slot around it ([`asked_at_option`]).
    let coercing_slots = !relation_goal
        && (operation_call
            || parts.is_some_and(|(functor, ..)| {
                kb.entity_field_types(functor).is_some() && !is_reflect_syntax(kb, functor)
            }));
    let held_at_option =
        coerces && crate::kb::load::is_written_option(kb, &Value::Node(Rc::clone(occ)));
    // 077 S3.5c — the scope a goal of a slot is read in, where the clause does not commit to it
    // ([`ScopedGoals`]): each branch of `|` its own, one for a negand's or a quantifier's slots,
    // and the scope around for a conjunction's. A goal whose commitment ends here without a
    // connective that scopes it (`SLDProof.of`'s) is a scope of its own.
    let scopes = if goal { goal_scopes(kb, expr) } else { GoalScopes::Around };
    let mut slots_scope: Option<usize> = None;
    let around = st.scope;
    for (index, (c, p)) in children.iter().zip(child_pos).enumerate() {
        let position = nested_position(&nested, index);
        let child_committed = match p {
            BodyPos::Goal(commit) | BodyPos::GoalTuple(commit) => {
                committed && commit == GoalCommit::Top
            }
            BodyPos::Value => committed,
            BodyPos::Untyped => false,
        };
        if matches!(p, BodyPos::Goal(_) | BodyPos::GoalTuple(_)) && !child_committed {
            st.scope = match (scopes, around) {
                (GoalScopes::EachBranch, _) => Some(st.open_scope()),
                (GoalScopes::One, _) | (GoalScopes::Around, None) => {
                    Some(*slots_scope.get_or_insert_with(|| st.open_scope()))
                }
                (GoalScopes::Around, Some(around)) => Some(around),
            };
        }
        st.lambda_at_operation = operation_call;
        st.at_coercing_slot = held_at_option
            || coercing_slots && position.is_some_and(|slot| is_option_type(kb, slot));
        collect_occurrence_type_constraints(kb, c, position, p, child_committed, st);
        st.lambda_at_operation = false;
        st.at_coercing_slot = false;
        st.scope = around;
    }
}

/// 077 S3.5c — how the goals in a connective's slots stand to the scope around it
/// ([`ScopedGoals`]), as the query typer reads them (`Scopes::read`, rule_goal_routes).
#[derive(Clone, Copy)]
pub(super) enum GoalScopes {
    /// Each branch of `|` is a scope of its own: two branches may type a variable apart.
    EachBranch,
    /// One scope for the connective's slots: a negand, a quantifier's binders and body, a
    /// discharge's binders, hypotheses and consequent.
    One,
    /// The goals stand where the connective does: a conjunction, `SLDProof.of`.
    Around,
}

/// The [`GoalScopes`] of the goal `expr`.
pub(super) fn goal_scopes(kb: &KnowledgeBase, expr: &Expr) -> GoalScopes {
    use crate::kb::resolve::BuiltinTag;
    let Some((functor, pos_args, _)) = expr_call_parts(expr) else {
        return GoalScopes::Around;
    };
    let arity = pos_args.len();
    if (kb.is_goal_connective(functor, arity) && !kb.is_goal_conjunction(functor, arity))
        || kb.builtin_of(functor) == Some(BuiltinTag::PushChoice)
    {
        GoalScopes::EachBranch
    } else if matches!(
        kb.builtin_of(functor),
        Some(BuiltinTag::Not | BuiltinTag::ForallIn | BuiltinTag::SomeIn | BuiltinTag::ForallImpl)
    ) {
        GoalScopes::One
    } else {
        GoalScopes::Around
    }
}

/// Is `arg` an operation's name written without parentheses — alone or as a member, an
/// argument-less application marked so, or a rule body's dotted chain
/// ([`dotted_operation_through`]) — at `position`, where it is the function value
/// ([`operation_name_is_function_value`])?
fn operation_name_as_function(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    arg: &Rc<NodeOccurrence>,
    position: &Value,
) -> bool {
    let Some(op) = operation_named_without_parentheses(kb, arg) else {
        return false;
    };
    let position = walk_type_deep_value(kb, subst, position);
    operation_name_is_function_value(kb, op, &position)
}

/// The operation `arg` names without parentheses — alone or as a member, an argument-less
/// application marked so, or a rule body's dotted chain ([`dotted_operation_through`]) — and
/// the function value an earlier typing of the clause made of a nullary one
/// ([`function_value_operation`]).
fn operation_named_without_parentheses(kb: &KnowledgeBase, arg: &Rc<NodeOccurrence>) -> Option<Symbol> {
    let op = match arg.as_expr() {
        Some(Expr::Apply {
            functor,
            pos_args,
            named_args,
            ..
        }) if arg.is_paren_less() && pos_args.is_empty() && named_args.is_empty() => *functor,
        Some(Expr::Ref(name)) => *name,
        Some(Expr::VarRef { .. }) => function_value_operation(arg)?,
        _ if arg.is_dot_chain() => dotted_operation_through(kb, arg)?.0,
        _ => return None,
    };
    kb.has_kind(op, crate::intern::SymbolKind::Operation).then_some(op)
}

/// 077 S3b.6b++ (decided with the user 2026-12-16, "Pass the function") — the nullary operation
/// `value` names without parentheses where it stands at `position` as its function value (§5.4): a
/// function type its result does not fit, as the clause has typed `position` so far. `None` where
/// `value` is that operation's call — at any other position, at one no type fixes yet among them,
/// as in an operation body — and for anything else. So `col0(seven)` passes `seven`'s function
/// value at `col0`'s `() -> Int64`, and `col3(seven)` its value at `Int64`. MEASURED before: the
/// first refused at load, "expected Int64, got () -> Int64", where §5.4 lifts the name.
fn nullary_function_value_at(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    value: &Rc<NodeOccurrence>,
    position: &Value,
) -> Option<Symbol> {
    // A NAME THAT IS NO CALL IS NOT LIFTED: a `Ref` is the name already — the query converter's
    // function value at an operation's function parameter (`load::query_function_value_arguments`,
    // WI-20261023-6Q43W), which the call applies, typed as the operation's function type — and a
    // reference marked as one is this typing's own. MEASURED (077 S3b.6b++, the gate): the query
    // `applyThunk(seven, ?r)` lifted its `Ref` again, and typing it gave the `Ref` back, so the
    // query was refused, "a typer fault"; `wi_6q43w_nullary_operation_name_test` and
    // `wi_4bxdw_dotted_operation_name_test` failed.
    if matches!(value.as_expr(), Some(Expr::Ref(_))) || function_value_operation(value).is_some() {
        return None;
    }
    let op = operation_named_without_parentheses(kb, value)?;
    // An operation with no body to run is no function value, as in an operation body
    // ([`operation_as_function_value`]): its name is its call, refused at the function type.
    if !operation_is_nullary(kb, op) || !op_has_runnable_body(kb, op) {
        return None;
    }
    let position = walk_type_deep_value(kb, subst, position);
    nullary_name_is_function_value(kb, op, &position).then_some(op)
}

/// `goals` with each value their typing settled (`settled`, [`SettledValue`]) in the place it was
/// written at.
///
/// A PAYLOAD GOES IN ITS `some(…)`, as it would be written there. The typing of the clause knows of
/// a slot what its other goals say: over `?b <=> bx(v: opt(1)), hb(b: ?b)`, that `?b` is a `Bx[E =
/// Option[T = String]]`, whose field holds options. The dispatch walk types one goal, and left
/// `opt(1)` as the field's own: the clause met no fact, with no message (MEASURED,
/// WI-20261227-0H77H).
///
/// A NAME IS ITS FUNCTION VALUE (077 S3b.6b++, decided with the user 2026-12-16, "Pass the
/// function"): typed at its position's type as an operation body types it there
/// ([`type_check_node`] in `env`, [`member_as_function`]), the reference marked as an operation's
/// function value with what it needs at that type — its dictionary, the labels of the position's
/// parameters, its type. The loader builds the name as its call; the resolver evaluates the
/// reference where it stands, to the function value (`evaluated_form`), as the operation body's
/// evaluator does, so `seven` passed at `() -> Int64` is the value `getThunk() = seven` returns.
/// With what was refused: what that typing refused, and a name it did not make a function value
/// of, or a value the goals do not hold, which is the typer's fault and is not dropped.
pub(super) fn goals_with_settled_values(
    kb: &mut KnowledgeBase,
    env: &TypingEnv,
    goals: &[Rc<NodeOccurrence>],
    settled: &[SettledValue],
) -> (Vec<Rc<NodeOccurrence>>, Vec<(TypeError, Option<crate::span::SourceId>)>) {
    let mut errors = Vec::new();
    let fault =
        |context: TypeErrorContext, at: &Rc<NodeOccurrence>, expected: &str, actual: String| {
            let error = TypeError::Other {
                site: TypeError::here(),
                span: Some(at.span.span),
                context,
                expected: expected.to_string(),
                actual,
            };
            (error, Some(at.span.source))
        };
    // One value for each place, which a copy of the typing may read twice.
    let mut values: Vec<(Rc<NodeOccurrence>, Put)> = Vec::new();
    for SettledValue {
        occ,
        reading,
        position,
    } in settled
    {
        if values.iter().any(|(from, _)| Rc::ptr_eq(from, occ)) {
            continue;
        }
        let op = match reading {
            SettledAs::Function(op) => op,
            SettledAs::OptionPayload => {
                values.push((Rc::clone(occ), Put::InSome));
                continue;
            }
        };
        let typed = match type_check_node(kb, env, occ, Some(position.clone())) {
            Ok(typed) => typed,
            Err(e) => {
                errors.push((e, Some(occ.span.source)));
                continue;
            }
        };
        if function_value_operation(&typed.node) != Some(*op) {
            let printed = crate::persistence::print::TermPrinter::new(kb).print_value(&Value::Node(Rc::clone(&typed.node)));
            errors.push(fault(
                TypeErrorContext::OperationAsFunctionValue { op_name: *op },
                occ,
                "the name typed at its position as the function value the clause's typing read it as",
                format!("`{printed}` (a typer fault)"),
            ));
            continue;
        }
        values.push((Rc::clone(occ), Put::Function(*op, typed.node)));
    }
    let mut found = vec![false; values.len()];
    let goals = goals
        .iter()
        .map(|g| with_values_put(kb, g, &values, &mut found, false))
        .collect();
    for ((from, value), _) in values.iter().zip(&found).filter(|(_, found)| !**found) {
        let (context, read_as) = match value {
            Put::Function(op, _) => (
                TypeErrorContext::OperationAsFunctionValue { op_name: *op },
                "its function value",
            ),
            Put::InSome => {
                let some = kb.resolve_symbol("anthill.prelude.Option.some");
                (
                    TypeErrorContext::OperationReturn {
                        op_name: some,
                        surface: None,
                    },
                    "a payload",
                )
            }
        };
        errors.push(fault(
            context,
            from,
            &format!("a value the clause's goals hold, which its typing read as {read_as}"),
            "a value the typing read where the goals hold none (a typer fault)".to_string(),
        ));
    }
    (goals, errors)
}

/// What [`goals_with_settled_values`] puts in the place of a value.
enum Put {
    /// The function value of this operation.
    Function(Symbol, Rc<NodeOccurrence>),
    /// What is written there, in a `some(…)`.
    InSome,
}

/// `node` with each of `values` it holds put in its place; `found` takes which it holds. A quote
/// holds code as written, and is met by the same code: a payload inside one (`quoted`) gets no
/// `some(…)`.
fn with_values_put(
    kb: &mut KnowledgeBase,
    node: &Rc<NodeOccurrence>,
    values: &[(Rc<NodeOccurrence>, Put)],
    found: &mut [bool],
    quoted: bool,
) -> Rc<NodeOccurrence> {
    let put = values.iter().position(|(from, _)| Rc::ptr_eq(from, node));
    if let Some(i) = put {
        found[i] = true;
        if let Put::Function(_, value) = &values[i].1 {
            return Rc::clone(value);
        }
    }
    let parts = node.as_expr().and_then(expr_call_parts);
    let within = quoted || parts.is_some_and(|(functor, ..)| kb.is_quote_functor(functor));
    let children = children_of(node);
    let rebuilt: Vec<Rc<NodeOccurrence>> = children
        .iter()
        .map(|c| with_values_put(kb, c, values, found, within))
        .collect();
    let unchanged = rebuilt.iter().zip(&children).all(|(a, b)| Rc::ptr_eq(a, b));
    let node = match unchanged {
        true => Rc::clone(node),
        false => crate::kb::simp_rewrite::reassemble(node, &rebuilt),
    };
    match put {
        Some(_) if !quoted => some_as_written(kb, &node),
        _ => node,
    }
}

/// 077 S3b.6b++ — where a nullary operation's name stands at `position` as its function value
/// ([`nullary_function_value_at`]), record it for the clause's body to hold that value
/// ([`goals_with_settled_values`]); whether it does.
fn lift_nullary_name(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    value: &Rc<NodeOccurrence>,
    position: &Value,
) -> bool {
    let Some(op) = nullary_function_value_at(kb, &st.subst, value, position) else {
        return false;
    };
    st.settled.push(SettledValue {
        occ: Rc::clone(value),
        reading: SettledAs::Function(op),
        position: position.clone(),
    });
    true
}

/// Whether `value` is a construction: a constructor's application, or a constructor that
/// takes no field written as its name.
fn constructs_a_value(kb: &KnowledgeBase, value: &Rc<NodeOccurrence>) -> bool {
    match value.as_expr() {
        Some(Expr::Apply { functor, .. }) => kb.is_entity_constructor(*functor),
        Some(Expr::Ref(name)) => kb.entity_field_types(*name).is_some_and(|fields| fields.is_empty()),
        _ => false,
    }
}

/// Is `value` an operation's call (no constructor's)?
fn is_operation_call(kb: &KnowledgeBase, value: &Rc<NodeOccurrence>) -> bool {
    matches!(value.as_expr(), Some(Expr::Apply { functor, .. })
        if kb.op_record(*functor).is_some() && !kb.is_entity_constructor(*functor))
}

/// 077 S3b.6b++ (decided with the user 2026-12-15, "Check at load") — the type of a fact's argument
/// `arg` of clause `rid` that names an operation with parameters without parentheses: its function
/// value (§5.4), read off the signature as in a rule body ([`operation_reference_type`]). `None`
/// for any other argument, and for an operation that is no function value.
pub(super) fn fact_function_value_type(kb: &mut KnowledgeBase, rid: RuleId, arg: TermId) -> Option<Value> {
    let op = match kb.get_term(arg) {
        Term::Ref(s) | Term::Ident(s) => *s,
        _ => return None,
    };
    if !kb.has_kind(op, crate::intern::SymbolKind::Operation) || operation_is_nullary(kb, op) {
        return None;
    }
    let span = kb.rule_head_span(rid)?;
    let occ = NodeOccurrence::new_expr(Expr::Ref(op), span, None);
    operation_reference_type(kb, op, &occ, None)
}

/// 077 S3b.6b++ (decided with the user 2026-12-15, "Check at load") — the type of the operation
/// `op`, named without parentheses at `occ`, as its function value (§5.4), as an operation body
/// types the reference ([`check_bare_ref`]): the operation's arrow over its own tuple
/// ([`operation_as_function_value`]), its ∀ instantiated, its declaring sort's parameters opened,
/// and, at a `position` that declares an arrow, re-expressed at it ([`callable_at_slot`], rule 6
/// of proposal 002). Read off the signature: the occurrence is not classified here, which the
/// dispatch walk does. `None` where the operation is no function value (no runnable body), or
/// its ∀ owes a constraint, which the dispatch walk reports.
pub(super) fn operation_reference_type(
    kb: &mut KnowledgeBase,
    op: Symbol,
    occ: &Rc<NodeOccurrence>,
    position: Option<&Value>,
) -> Option<Value> {
    let fn_ty = operation_as_function_value(kb, op, occ)?;
    let fn_ty = match instantiate_poly_type(kb, &fn_ty) {
        Some(inst) if inst.obligations.is_empty() => inst.ty,
        Some(_) => return None,
        None => fn_ty,
    };
    let fn_ty = open_declaring_sort_params(kb, op, &fn_ty, None, position).ok()?;
    let Some(slot) = position.filter(|p| arrow_parts(kb, *p).is_some()) else {
        return Some(fn_ty);
    };
    let mut at = Substitution::new();
    Some(match callable_at_slot(kb, &mut at, &fn_ty, CallableParams::of_operation(kb, op), slot) {
        CallableAtSlot::AtSlot { ty, .. } => walk_type_deep_value(kb, &at, &ty),
        CallableAtSlot::Waits | CallableAtSlot::Refused => fn_ty,
    })
}

/// Is `value` an operation named without parentheses that is no call — one with parameters,
/// whose name alone is its function value (§5.4), or the function value an earlier typing of the
/// clause made of a nullary one ([`function_value_operation`])? A nullary name is its call except
/// at a function type ([`nullary_function_value_at`]).
fn names_a_function_value(kb: &KnowledgeBase, value: &Rc<NodeOccurrence>) -> bool {
    named_function_value(kb, value).is_some()
}

/// The operation `value` names as its function value ([`names_a_function_value`]).
pub(super) fn named_function_value(kb: &KnowledgeBase, value: &Rc<NodeOccurrence>) -> Option<Symbol> {
    function_value_operation(value)
        .or_else(|| operation_named_without_parentheses(kb, value).filter(|op| !operation_is_nullary(kb, *op)))
}

/// Is there a function value in `value` — a lambda, or an operation's name that is no call
/// ([`names_a_function_value`]) — outside any lambda's body?
fn holds_a_function_value(kb: &KnowledgeBase, value: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![Rc::clone(value)];
    while let Some(o) = stack.pop() {
        if names_a_function_value(kb, &o) {
            return true;
        }
        match o.as_expr() {
            Some(Expr::Lambda { .. }) => return true,
            Some(expr) => for_each_child(expr, |c| stack.push(Rc::clone(c))),
            None => {}
        }
    }
    false
}

/// Is `expr` typed whole, as an operation's body types it: a lambda, an `if`, a `match`, a `let`?
/// Each is typed once the clause types what it reads ([`LatePosition::LambdaArg`]). MEASURED before
/// (2027-01-01) with the lambda alone: `ones(if true then 1 else 2)` held over `rule ones(?x: String)`.
fn typed_as_a_body_is(expr: &Expr) -> bool {
    matches!(expr, Expr::Lambda { .. } | Expr::If { .. } | Expr::Match { .. } | Expr::Let { .. })
}

/// Is there a lambda in `value`, outside any other lambda's body?
fn holds_a_lambda(value: &Rc<NodeOccurrence>) -> bool {
    let mut stack = vec![Rc::clone(value)];
    while let Some(o) = stack.pop() {
        match o.as_expr() {
            Some(Expr::Lambda { .. }) => return true,
            Some(expr) => for_each_child(expr, |c| stack.push(Rc::clone(c))),
            None => {}
        }
    }
    false
}

/// The callee and arguments of an application the clause walk reads, a woven call
/// (`apply_within`, its dictionary channel added where the clause's requirements are inferred)
/// as the call it was written as. A later load reads the stored clause, whose calls are woven:
/// read apart, the result column of `WeakOrd.compare(?x, ?y, ?c)` typed `?c` at the clause's
/// own load and nothing at a later one's citation.
pub(super) fn clause_call_parts(
    expr: &Expr,
) -> Option<(
    Symbol,
    &[Rc<NodeOccurrence>],
    &[(Symbol, Rc<NodeOccurrence>)],
)> {
    match expr {
        Expr::ApplyWithin {
            functor,
            args,
            named_args,
            ..
        } => Some((*functor, args, named_args)),
        _ => expr_call_parts(expr),
    }
}

/// What an operation call's own bracket and its receiver's bind its type parameters to, read
/// as the call's typing reads them ([`seed_op_type_args`]: a key by its name, a positional by
/// the next parameter no key took, the operation's own and then its sort's;
/// [`seed_receiver_type_args`]: `Show[T = List[T = Int64]].show(?x, ?t)` binds `show`'s sort's
/// `T`). Empty where the call writes neither, or one its typing refuses — which that typing
/// reports.
///
/// The receiver's too since 077 S3.4, where it binds a closed type: a goal over facts is held to
/// the types its clause fixes (§8.13), and `src(?x), Show[T = List[T = Int64]].show(?x, ?t)`
/// fixes `?x`'s. Read by the call's own typing and not here, `?x` was a column nothing typed:
/// the goal was refused, and `shown(5, ?t)` over `rule shown(?x, ?t) :- Show[T = List[T =
/// Int64]].show(?x, ?t)` loaded. A construction's too (`Bx[E = Option[T = String]].bx(v: opt(1))`,
/// WI-20261227-0H77H), as the type of a field is what says whether `opt(1)` is its payload. Read
/// with the goal's facts alone ([`settle_fact_goals`]), after `opt(1)` had fixed `E` to a `String`,
/// the goal was refused (MEASURED). A receiver entry that names a type parameter is left to the
/// call's own typing, as before: it is written in its sort's terms, not the clause's. MEASURED,
/// read here: `rule direct(?x: T, ?r) :- Conv[A = T, B = Bool].conv(?x, ?r)` in a sort over `T`
/// met the head's `T` with the sort's parameter itself, and was refused for fixing it.
fn call_bracket_instances(
    kb: &mut KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    expr: &Expr,
    functor: Symbol,
) -> Vec<(VarId, TermId)> {
    let Expr::Apply {
        type_args, recv_type, ..
    } = expr
    else {
        return Vec::new();
    };
    if type_args.is_empty() && recv_type.is_none() {
        return Vec::new();
    }
    let env = TypingEnv::empty();
    let mut seeded = Substitution::new();
    let (own_bracket, parent) = match lookup_operation_info_full(kb, functor) {
        Some(op) => (
            seed_op_type_args(kb, &mut seeded, &env, &op, occ, functor, None).map(drop),
            impl_parent_sort_of_op(kb, functor),
        ),
        None => {
            let sort = kb.sort_of_constructor(functor);
            if sort.is_none() {
                return Vec::new();
            }
            let read = seed_constructor_type_args(kb, &mut seeded, &env, occ, sort, functor, None);
            (read, sort)
        }
    };
    if own_bracket.is_err() {
        return Vec::new();
    }
    let by_the_call: HashSet<u32> = seeded.bindings.keys().map(|v| v.raw()).collect();
    if seed_receiver_type_args(kb, &mut seeded, &env, occ, parent, functor, None).is_err() {
        return Vec::new();
    }
    let bound: Vec<(VarId, Value)> = seeded
        .bindings
        .iter()
        .filter(|(v, val)| by_the_call.contains(&v.raw()) || type_is_ground(kb, val))
        .map(|(v, val)| (*v, val.clone()))
        .collect();
    // Each is a type the bracket writes, which has a term form.
    bound
        .into_iter()
        .map(|(v, val)| {
            let t = crate::kb::node_occurrence::value_to_term(kb, &val)
                .expect("a call's bracket binds a type, which has a term");
            (v, t)
        })
        .collect()
}

/// The relation a goal at `pos` is a goal on, read as the resolver reads it: an application
/// whose functor heads clauses and is neither a connective, an operation, an entity, a
/// builtin nor a sort — each of those is read by its own declaration.
pub(super) fn rule_goal_functor(kb: &KnowledgeBase, expr: &Expr, pos: BodyPos) -> Option<Symbol> {
    let Expr::Apply {
        functor, pos_args, ..
    } = expr
    else {
        return None;
    };
    let functor = *functor;
    let wrapper = matches!(pos, BodyPos::GoalTuple(_)) && kb.local_name_of(functor) == "tuple";
    if wrapper
        || !kb.goal_slot_readings(functor, pos_args.len()).is_empty()
        || lookup_operation_info_full(kb, functor).is_some()
        || kb.is_entity_constructor(functor)
        || kb.builtin_of(functor).is_some()
        || kb.has_kind(functor, crate::intern::SymbolKind::Sort)
    {
        return None;
    }
    kb.rules_by_functor_iter(functor).next().map(|_| functor)
}

/// The positions of one application whose argument is neither a literal nor a variable,
/// each with the declared type of the parameter or field it fills: the argument's index
/// among the application's arguments, positional then named, and that type at this
/// application's instantiation.
///
/// [`constrain_arg`] reads a literal and a variable against the declared type where the
/// application is read. Any other argument is a term of its own, read when its walker
/// reaches it, and it is handed the type here so that what it constructs meets the
/// position it stands in ([`constrain_application`]).
pub(super) type NestedPositions = SmallVec<[(usize, Value); 2]>;

/// The declared type [`NestedPositions`] holds for argument `index`, if any.
pub(super) fn nested_position(nested: &NestedPositions, index: usize) -> Option<&Value> {
    nested.iter().find(|(i, _)| *i == index).map(|(_, t)| t)
}

/// Constrain the op-arg (positional) / entity-field (named) argument positions of one
/// application — of a rule head's `Term::Fn` or a body occurrence alike: the op/entity
/// dispatch both walkers share ([`ConstrainedArg`]). Answers the positions left to the
/// arguments themselves ([`NestedPositions`]).
///
/// A CONSTRUCTOR'S APPLICATION IS OF ITS SORT, at the parameters this application's fields
/// are read at, and that type is unified with the declared type of the position the
/// application fills (`position`). In `?p <=> box(a: ?x, b: ?y)` the two sides of `<=>`
/// are one `T`, and `box` constructs `Box[T = t]` over fields typed `t`: so `?p` is
/// `Box[T = t]` and `?x` is `t`, one variable, which a citation's argument for `?p` then
/// binds for `?x` as well. Without it `?p` stayed the bare `T` of `<=>` and nothing said
/// that `?x` is at `Box`'s parameter, so a condition of the clause witnessed by `?x` could
/// not be met from the caller's own `requires`.
///
/// A disagreement is not recorded as a contradiction of the rule, for the reason
/// [`constrain_literal_arg`] gives: it is the enclosing call's argument error, and flagging
/// the rule would skip the check that reports it. A constructor that does not fit its
/// position pins nothing, the parameters it does share with the position included
/// ([`constrain_constructed`]).
///
/// The second half of the answer is an operation's result type at this application's
/// instantiation, for the walker to give to the slot the call fills.
pub(super) fn constrain_application<A: ConstrainedArg>(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    pos_args: &[A],
    named_args: &[(Symbol, A)],
    // What the call's own bracket binds its type parameters to (`f[T = Int64](…)`,
    // [`call_bracket_instances`]): each the type that parameter is instantiated at here.
    bracket: &[(VarId, TermId)],
    position: Option<&Value>,
    st: &mut ClauseConstraints,
) -> (NestedPositions, Option<CallResult>) {
    // WI-9C2PZ: ONE [`ParamInstantiation`] per application — see
    // [`instantiate_declared_type`].
    let mut inst = ParamInstantiation::new();
    let mut nested = NestedPositions::new();
    let mut result = None;
    if let Some(op) = lookup_operation_info_full(kb, functor) {
        for &(param, ty) in bracket {
            inst.insert(param.raw(), ty);
        }
        // The parameter a positional argument FILLS, not the one at its index: it ranks
        // among the parameters the labels left open ([`positional_param_indices`]). By
        // index, `pick(?l, k: 1)` over `(k: Int64, l: Leaf)` typed `?l` as `Int64`, and a
        // later `Desc.describe(?l, ?r)` was refused for a carrier the clause never had.
        let pos_params = positional_param_indices(kb, &op.params, pos_args.len(), named_args);
        // A labelled argument meets the parameter its label names.
        let labelled: Vec<Option<usize>> = named_args
            .iter()
            .map(|(label, _)| op.params.iter().position(|(p, _)| same_label(kb, *p, *label)))
            .collect();
        let slots = pos_args
            .iter()
            .zip(pos_params)
            .chain(named_args.iter().map(|(_, arg)| arg).zip(labelled));
        let mut params: Vec<(Symbol, ArgType)> = Vec::new();
        for (index, (arg, param)) in slots.enumerate() {
            // WI-341 Stage A: seed inference from the param type carrier-agnostically.
            if let Some((param_sym, param_type)) = param.and_then(|p| op.params.get(p)) {
                let (param_type, instantiated) =
                    instantiate_declared_type(kb, param_type, &mut inst);
                let arg_type = match (arg.var_key(kb), arg.literal(kb)) {
                    (Some(d), _) => ArgType::Var(d),
                    (None, Some(lit)) => ArgType::Of(literal_sort(kb, &lit)),
                    (None, None) => ArgType::Of(param_type.clone()),
                };
                params.push((*param_sym, arg_type));
                // A parameter the argument converts to — `Option[T]`, which a bare `T` is
                // wrapped into — says what the call takes, not what the variable is: it is
                // the call's placeholder, as a parameter of the callee's own type is.
                let placeholder = instantiated || is_option_type(kb, &param_type);
                // A demand is a parameter of a stated type: one of the callee's own type
                // parameters — a spec's carrier, dispatched by the value — takes any value.
                let demand = (!instantiated && !kb.is_equality_connective_functor(functor))
                    .then(|| Demand {
                        context: TypeErrorContext::OperationArgument {
                            op_name: functor,
                            param: *param_sym,
                        },
                        expected: param_type.clone(),
                        span: arg.span(),
                    });
                if !constrain_arg(kb, arg, &param_type, placeholder, demand, st) {
                    nested.push((index, param_type));
                }
            }
        }
        result = Some(CallResult {
            op: functor,
            ty: instantiate_declared_type(kb, &op.return_type, &mut inst).0,
            params,
        });
    } else if let Some(ty) =
        collection_literal_type(kb, functor, pos_args, named_args, &mut nested, st)
    {
        // A tuple, list or set literal, stored as the reflect entity that writes it, is of
        // the collection's type, which the entity's fields do not declare.
        if let Some(position) = position {
            let mut trial = st.subst.clone();
            if unify_types(kb, &mut trial, position, &ty) {
                st.subst = trial;
            }
        }
    } else if !st.checks_constructions && is_reflect_syntax(kb, functor) {
        // An equation's sides are stored as the reflect terms that write them (`?b.v` as a
        // `dot_apply`): syntax, whose fields say nothing of the variables in them.
    } else if let Some(field_types) = kb.entity_field_types(functor) {
        let field_types = field_types.to_vec();
        for &(param, ty) in bracket {
            inst.insert(param.raw(), ty);
        }
        // The position first, as an operation body reads an expected type into the
        // construction: its parameters are the fields' — `h(inner: w2(a: ?x, b: "s"))` over
        // `inner: W2[A = E, B = Int64]` checks `b` against `Int64`.
        // A type argument that the position leaves out is one unknown type for the
        // whole construction (proposal 077.1 §5): `hold([bag([true]), bag([3])])` over `entity
        // hold(bs: List[Bag])` is refused, as it is in an operation body
        // ([`hint_declares_the_element`]).
        if let Some(position) = position {
            let position = expand_sorts_where_it_stands(kb, position, SlotVar::Flexible);
            constrain_constructed(kb, functor, &position, &mut inst, &mut st.subst);
        }
        for (field_sym, field_type) in &field_types {
            if let Some(named) = named_args.iter().position(|(s, _)| s == field_sym) {
                // WI-341 Stage A: field type is a carrier-agnostic `Value` —
                // constrain directly, no re-grounding to a term.
                let (field_type, instantiated) =
                    instantiate_declared_type(kb, field_type, &mut inst);
                let arg = &named_args[named].1;
                if st.checks_constructions {
                    if let Some(misfit) = undeclared_name_at(kb, st, arg, &field_type) {
                        st.found.push(ClauseDisagreement {
                            span: arg.span().or(st.at),
                            context: TypeErrorContext::EntityField { entity: functor, field: *field_sym },
                            misfit,
                        });
                    } else if let Err(actual) = argument_fits_field(kb, arg, &field_type, st) {
                        let quoted = arg.type_value_text(kb);
                        let misfit =
                            Misfit::types_quoting(kb, &st.subst, &field_type, &actual, quoted);
                        st.found.push(ClauseDisagreement {
                            span: arg.span().or(st.at),
                            context: TypeErrorContext::EntityField {
                                entity: functor,
                                field: *field_sym,
                            },
                            misfit,
                        });
                    }
                }
                // 077 S3b.6b++ (decided with the user 2026-12-14) — a field at a type checked only
                // at load is a demand, as a column at one is ([`constrain_typer_only_at`]): no
                // goal tests the value there at run time, the sort's `check` holding of any value
                // at the field. At the type the position puts it at, whether the field writes it
                // (`box(m: Marker[T = Int64])`) or its sort's parameter (`boxT(m: Marker[T = T])`
                // at `BoxT[T = Int64]`, `box2(v: T)` at `Box2[T = Marker[T = Int64]]`). MEASURED
                // before, with the written field alone: the other two took a value of some type.
                let walked_field = walk_type_deep_value(kb, &st.subst, &field_type);
                let demand = typer_only_type(kb, &walked_field).then(|| Demand {
                    context: TypeErrorContext::EntityField {
                        entity: functor,
                        field: *field_sym,
                    },
                    expected: field_type.clone(),
                    span: arg.span().or(st.at),
                });
                // A variable there is held as at a column at the type ([`constrain_var_demanded`]),
                // and refused where its type meets no such field: `?x <=> stag(s: "a"), ?y <=>
                // box(v: ?x)` at `box(v: Marker[T = Int64])`, as `box(v: stag(s: "a"))` is
                // (`argument_fits_field` reads no variable). MEASURED before: it loaded.
                let handled = match (demand, arg.var_key(kb)) {
                    (Some(demand), Some(d)) => {
                        let mut trial = st.trial();
                        let (context, span) = (demand.context.clone(), demand.span);
                        if constrain_var_demanded(kb, &mut trial, d, &field_type, demand) {
                            st.commit(trial);
                        } else {
                            let actual = st.var_types.get(&d).cloned().unwrap_or_else(|| field_type.clone());
                            let actual = walk_type_deep_value(kb, &st.subst, &actual);
                            st.found.push(ClauseDisagreement {
                                span,
                                context,
                                misfit: Misfit::types(kb, &st.subst, &walked_field, &actual),
                            });
                        }
                        true
                    }
                    (demand, _) => constrain_arg(kb, arg, &field_type, instantiated, demand, st),
                };
                if !handled {
                    nested.push((pos_args.len() + named, field_type));
                }
            }
        }
        let declare_goals = sorts_declare_goals(kb);
        if st.checks_constructions {
            // The type of a value whose `check` the load runs is read here too (`written_values`).
            let sort = kb.sort_of_constructor(functor);
            if let Some(sort) = sort.filter(|s| declare_goals || writes_its_fill(kb, *s)) {
                let own = Value::term(own_application(kb, sort));
                let (own, _) = instantiate_declared_type(kb, &own, &mut inst);
                let fields = field_types
                    .iter()
                    .filter_map(|(_, ty)| match instantiate_declared_type(kb, ty, &mut inst) {
                        (ty, true) => Some(ty),
                        (_, false) => None,
                    })
                    .collect();
                // Where the construction is: its first argument that carries a place (an
                // occurrence's), else the clause's.
                let at = pos_args
                    .iter()
                    .chain(named_args.iter().map(|(_, a)| a))
                    .find_map(|a| a.span())
                    .or(st.at);
                st.instances.push(ConstructionInstance {
                    ctor: functor,
                    sort,
                    own,
                    fields,
                    at,
                });
            }
        }
        if let Some(sort) = kb.sort_of_constructor(functor) {
            // A positional argument writes the field at its place, in declared order.
            let written: Vec<Value> = field_types
                .iter()
                .enumerate()
                .filter(|(i, (field, _))| {
                    *i < pos_args.len() || named_args.iter().any(|(s, _)| s == field)
                })
                .map(|(_, (_, ty))| ty.clone())
                .collect();
            note_every_instance_slots(kb, sort, &written, &inst, st);
        }
    }
    (nested, result)
}

/// 060.1 §8.20 (WI-20261127-DAPCN S2) — the variables `inst` stands a construction of `sort` up
/// as, for each parameter of `sort` that no field the construction WRITES names (`written`,
/// their declared types), recorded in [`ClauseConstraints::every_instance`]. `ok(value: "s")`
/// writes `value: T` and so holds no `E`; `nil` writes nothing and holds no `T`. A parameter
/// the construction never stood up — nothing met its type with a position — has no variable to
/// record, and fixes nothing.
fn note_every_instance_slots(
    kb: &KnowledgeBase,
    sort: Symbol,
    written: &[Value],
    inst: &ParamInstantiation,
    st: &mut ClauseConstraints,
) {
    let named = std::cell::RefCell::new(HashSet::new());
    for ty in written {
        match ty {
            Value::Term { id, .. } => {
                term_any_subterm(kb, *id, &|t, _| {
                    if let Some(v) = denoted_type_param_var(kb, t) {
                        named.borrow_mut().insert(v.raw());
                    }
                    false
                });
            }
            _ => {
                let mut vars: Vec<VarId> = Vec::new();
                let mut seen = HashSet::new();
                crate::kb::node_occurrence::collect_value_type(kb, ty, &mut vars, &mut seen);
                named.borrow_mut().extend(vars.iter().map(|v| v.raw()));
            }
        }
    }
    let named = named.into_inner();
    for &param in kb.type_param_syms_of(sort) {
        let Some(canonical) = kb.canonical_type_param_var(param) else { continue };
        let Term::Var(Var::Global(canonical)) = kb.get_term(canonical) else { continue };
        if named.contains(&canonical.raw()) {
            continue;
        }
        let Some(&t) = inst.get(&canonical.raw()) else { continue };
        if let Term::Var(Var::Global(v)) = kb.get_term(t) {
            st.every_instance.push(*v);
        }
    }
}

/// Unify `position` with the sort `constructor` constructs, at the parameters `inst`
/// reads this application's fields at ([`constrain_application`]).
///
/// ON A COPY, kept only where the two unify. A unification that fails has bound what it
/// met before the disagreement: `holder(h: w2(a: ?x, b: "s"))` over `h: W2[A = E, B =
/// Int64]` agrees on `A` and then refuses `B`, and the agreement on `A` would tie `?x` to
/// `holder`'s `E` on the word of a term that is no `holder` field at all.
///
/// A sort one of whose declared parameters has no variable says nothing here. The loader
/// has refused it — a dotted `sort Inner.T = ?` in a secondary entry registers such a
/// parameter — and [`own_application`] asserts that every parameter has one.
fn constrain_constructed(
    kb: &mut KnowledgeBase,
    constructor: Symbol,
    position: &Value,
    inst: &mut ParamInstantiation,
    subst: &mut Substitution,
) {
    let Some(sort) = kb.sort_of_constructor(constructor) else {
        return;
    };
    let published = kb
        .type_param_syms_of(sort)
        .iter()
        .all(|&param| kb.canonical_type_param_var(param).is_some());
    if !published {
        return;
    }
    let own = Value::term(own_application(kb, sort));
    let (constructed, _) = instantiate_declared_type(kb, &own, inst);
    let mut trial = subst.clone();
    if unify_types(kb, &mut trial, position, &constructed) {
        *subst = trial;
        return;
    }
    // 060.1 §8.20 (WI-20261127-DAPCN S2) — AT A SORT WITH ABSTRACT VALUES, a construction is the
    // value of a provider (proposal 073 §2), and meets the position as an operation's argument
    // meets its parameter: as the spec its sort provides reads it, through the provision
    // ([`type_as_provided_spec`]). `intBag(n: 1)` at `Bag[E = ?e]`, under `IntBag`'s `provides
    // Bag[E = N]`, fixes `?e` at `N`, as `f3(intBag(n: 1))` over `f3[E](x: Bag[E = E]) -> List[T
    // = E]` is a `List[T = Int64]`. Unified alone, the two sorts met nowhere and the goal left
    // `E` open.
    let walked = walk_type_deep_value(kb, subst, position);
    let Some(spec) = abstract_carrier_of(kb, &walked) else {
        return;
    };
    let Some(provided) = type_as_provided_spec(kb, &constructed, spec) else {
        return;
    };
    let mut through = subst.clone();
    if unify_types(kb, &mut through, position, &provided) {
        *subst = through;
    }
}

/// A constructor that takes no field is written as its name, with no argument list to
/// apply: `red`, `none`. It is of its sort as an application is
/// ([`constrain_application`]), at parameters of its own. A constructor that has fields,
/// written as its name, is the function that constructs, and says nothing here.
pub(super) fn constrain_constant_constructor(
    kb: &mut KnowledgeBase,
    name: Symbol,
    position: Option<&Value>,
    st: &mut ClauseConstraints,
) {
    let Some(position) = position else { return };
    if kb.entity_field_types(name).is_some_and(|fields| fields.is_empty()) {
        let mut inst = ParamInstantiation::new();
        constrain_constructed(kb, name, position, &mut inst, &mut st.subst);
        // It writes no field, so it holds no parameter of its sort (060.1 §8.20).
        if let Some(sort) = kb.sort_of_constructor(name) {
            note_every_instance_slots(kb, sort, &[], &inst, st);
        }
    }
}

/// WI-9C2PZ — the LITERAL channel itself, one copy for both walkers so the gate that
/// scopes it cannot come to mean two things. Pins `expected_type` to the literal's own
/// sort, and a disagreement is a genuine contradiction in the rule.
///
/// `instantiated` is that gate: the literal is read ONLY into a parameter THIS application
/// just instantiated. That is scope, not caution — against a concrete parameter an
/// argument's type is the ordinary type-check's business, which this pre-pass has no
/// standing to re-decide (and could not, for anything but a literal); against an
/// instantiated one this pre-pass owns the only channel that says what the parameter is.
/// Ungated it would also start manufacturing refusals in reflect-shaped code, where a
/// `Bool` literal in a `Term` slot is ordinary.
fn constrain_literal_arg(
    kb: &mut KnowledgeBase,
    lit: &Literal,
    expected_type: &Value,
    instantiated: bool,
    subst: &mut Substitution,
) {
    if !instantiated {
        return;
    }
    // A DISAGREEMENT HERE IS NOT RECORDED as a rule-wide contradiction — see
    // [`constrain_vid`], whose table's second row is exactly this shape. `eq(?f, 0)`
    // beside `holder(f: Float)` is an argument error at the `eq` call, which the ordinary
    // call check reports at the literal's own span; flagging the rule would skip that
    // check and lose it. The failed unification simply pins nothing.
    let lit_type = literal_sort(kb, lit);
    unify_types(kb, subst, expected_type, &lit_type);
}

/// A goal at a spec's rule member with another number of arguments than its declaration has
/// (`rule check(?x, ?rest, ?open)`) meets no provider's rule: refused where it is written, as a goal
/// that no clause of its relation can match is.
fn refuse_other_arity(
    kb: &KnowledgeBase,
    occ: &Rc<NodeOccurrence>,
    functor: Symbol,
    written: usize,
    st: &mut ClauseConstraints,
) {
    if rule_member_spec(kb, functor).is_none() {
        return;
    }
    let Some(declared) = kb.predicate_declarations_of(functor).first().map(|d| d.arity) else {
        return;
    };
    if declared == written {
        return;
    }
    // `check` had one argument until proposal 077.1: what a goal that only tests writes.
    let is_check = kb.try_resolve_symbol(SORT_DOMAIN_CHECK) == Some(functor);
    let hint = match is_check {
        true => ": a goal that only tests a value is `SortDomain[…].check(?x, [], ?)`",
        false => "",
    };
    st.found.push(ClauseDisagreement {
        span: Some(occ.span),
        context: TypeErrorContext::rule(functor, RuleField::Body),
        misfit: Misfit::Said {
            expected: format!(
                "{declared} argument{}, as the declaration of `{}` has{hint}",
                if declared == 1 { "" } else { "s" },
                kb.qualified_name_of(functor),
            ),
            actual: format!("{written}"),
        },
    });
}

/// 077 S3b step 2 (user, 2026-12-10, "Yes, check narrows") — `SortDomain[T = X].check(?v)` at
/// a type with no variable holds only where `?v` is an `X`, so it narrows `?v` to `X`, as the
/// kernel's `domain(?v, X)` did while a program wrote it: over `fact holds(1)` and `fact
/// holds("a")`, `holds(?v), SortDomain[T = Int64].check(?v), ?r <=> U.ilen(?v)` passes an
/// `Int64`. Only a goal the clause commits to narrows; a branch or a negation tests for itself.
///
/// At the enclosing sort's parameter, `SortDomain[T = T].check(?x, [], ?)` in a rule of `sort Wrap[T]`,
/// it narrows `?x` to `T`, as `domain(?x, T)` did and as a head's bound `?x: T` types its column:
/// a citation then types the argument at the `T` it fixes (`Wrap[T = Bool].isT(5)` is refused at
/// the argument), and the goal reads the dictionary the citation passes there
/// (`block_members::lower_parameter_domain_goal`).
///
/// 077 S3b.6b++ — at a type checked only at load, `check` and `fill` alike hold the argument as
/// a column at the type holds it: `SortDomainFill[T = Marker[T = Int64]].fill(stag(s: "a"))` is
/// refused where `STag` requires `Marker[T = String]`.
fn constrain_check_test(
    kb: &mut KnowledgeBase,
    expr: &Expr,
    committed: bool,
    st: &mut ClauseConstraints,
) {
    // 077 S3b — a bare `SortDomain.check(?x, [], ?)` under the clause's one `SortDomain` requirement
    // reads the requirement's dictionary (kernel-language §5.3): a test at its type, as the
    // bracketed check at a parameter is. `rule goG[B](?t) :- SortDomain[T = B], vals(?t, ?x),
    // SortDomain.check(?x, [], ?), Wrap[T = B].el(?x)` proves `?x` at `B` ([`unproved_at_clause_param`]).
    if let Expr::Apply {
        recv_type: None,
        functor,
        pos_args,
        named_args,
        type_args,
    } = expr
    {
        let check = is_domain_check(kb, *functor) && pos_args.len() == CHECK_COLUMNS;
        // At a guard's parameter alone: a guard at a closed type gives the bare check nothing to
        // prove, and typing it there could meet a value of another type in the walk, where a
        // contradiction drops the clause's typing whole ([`constrain_vid`]).
        if let (Some(value), true, true, Some(ty)) = (
            pos_args.first().filter(|_| check),
            named_args.is_empty(),
            type_args.is_empty(),
            st.domain_guard.clone().filter(|ty| matches!(ty.head(kb), ViewHead::Var(Var::Global(_)))),
        ) {
            record_check_test(kb, *functor, value, ty, committed, st);
        }
        return;
    }
    let Expr::Apply {
        recv_type: Some(recv),
        functor,
        pos_args,
        named_args,
        type_args,
    } = expr
    else {
        return;
    };
    let ([value, lists @ ..], true, true) = (pos_args.as_slice(), named_args.is_empty(), type_args.is_empty())
    else {
        return;
    };
    // Proposal 077.1 — `SortDomain[…].check` or `SortDomainFill[…].fill`: each rule under the
    // spec that declares it.
    let Some(syms) = kb.sort_domain_member_syms() else {
        return;
    };
    let member = kb.canonical_sym(*functor);
    let written = recv.head(kb).functor_sym().map(|s| kb.canonical_sort_sym(s));
    let is = |of: crate::kb::fill_derive::DomainMember| {
        let (spec, own) = syms.of(of);
        member == kb.canonical_sym(own) && written == Some(kb.canonical_sort_sym(spec))
    };
    let is_check = is(crate::kb::fill_derive::DomainMember::Check);
    if !is_check && !is(crate::kb::fill_derive::DomainMember::Fill) {
        return;
    }
    // `check(?x, ?rest, ?open)`, `fill(?x)`: a goal of another length is refused where its
    // columns are read.
    if 1 + lists.len() != (if is_check { super::block_members::CHECK_COLUMNS } else { 1 }) {
        return;
    }
    let Some(mut ty) = recv.named_field(kb, "T").map(|t| t.to_value()) else { return };
    // 077 S3b — in a clause whose frame holds the parameter (a head column at it, `?a: A`), the
    // bracket reads the frame's slot: the parameter's canonical variable there ([`clause_type_frame`]).
    // MEASURED before (2026-12-19): `rule goA(?a: A, ?t) :- vals(?t, ?x), SortDomain[T =
    // A].check(?x, [], ?), …` read no test of `?x` here.
    if let ViewHead::Var(Var::DeBruijn(k)) = ty.head(kb) {
        if let Some(&v) = st.type_frame.get(k as usize) {
            ty = Value::term(kb.alloc(Term::Var(Var::Global(v))));
        }
    }
    // At the enclosing sort's parameter the bracket reads the parameter's canonical variable,
    // the type a head's bound `?x: T` gives its column; the citation fixes it (row 2).
    let at_parameter = matches!(
        ty.head(kb),
        ViewHead::Var(Var::Global(v)) if kb.type_param_of_canonical_var(v).is_some()
    );
    if is_check && !at_parameter && !super::rule_goal_routes::instance_is_concrete(kb, &ty) {
        return;
    }
    // 077 S3b.6b++ (decided with the user 2026-12-14) — at a type checked only at load, the
    // `check` and the `fill` hold of any value (`crate::kb::SearchAnswer::TyperOnly`): they
    // narrow nothing, and the argument is held as a column's at the type
    // ([`constrain_typer_only_at`]). A `fill` at any other type is typed as its call is.
    if !at_parameter && typer_only_type(kb, &ty) {
        let column = kb.intern(&crate::intern::positional_label(0));
        let context = TypeErrorContext::RuleColumn { relation: *functor, column };
        let demand = Demand {
            context: context.clone(),
            expected: ty.clone(),
            span: Some(value.span),
        };
        // In a scope too ("Refuse in scopes too"): read with the scope's typing.
        if !committed {
            let scope = st.goal_scope();
            st.scoped.typer_only_tests.push((scope, Rc::clone(value), ty, demand));
            return;
        }
        let mut trial = st.trial();
        if constrain_typer_only_at(kb, &mut trial, value, &ty, demand) {
            st.commit(trial);
        } else {
            let actual = argument_type(kb, st, value);
            let actual = walk_type_deep_value(kb, &st.subst, &actual);
            st.found.push(ClauseDisagreement {
                span: Some(value.span),
                context,
                misfit: Misfit::types(kb, &st.subst, &ty, &actual),
            });
        }
        return;
    }
    // 077 S3b.6b++ (decided with the user 2026-12-15, "Check at load") — an operation with
    // parameters named without parentheses there is its function value, met with the type as at a
    // column ([`LatePosition::LambdaArg`]): `SortDomain[T = (Int64) -> Int64].check(fs)`, `fs` a
    // `(String) -> Int64`, is refused at load. So is a nullary one at a function type its result
    // does not fit (decided with the user 2026-12-16, "Pass the function"):
    // `SortDomain[T = () -> Int64].check(seven)` holds. MEASURED before: it loaded and answered
    // nothing, the run time testing `seven`'s value ([`nullary_function_value_at`]).
    if committed && (names_a_function_value(kb, value) || lift_nullary_name(kb, st, value, &ty)) {
        st.late.push(LatePosition::LambdaArg {
            lambda: Rc::clone(value),
            position: ty,
            at: LambdaAt::Column {
                relation: *functor,
                column: kb.intern(&crate::intern::positional_label(0)),
            },
        });
        return;
    }
    if is_check {
        record_check_test(kb, *functor, value, ty, committed, st);
        return;
    }
    // A `fill` gives values of its type: `rule p(?x: Colour) :- SortDomainFill[Hue].fill(?x)` gives
    // `?x` no `Colour`. Not at a type with a type argument left out, which the value gives.
    if !super::sort_alias::leaves_an_argument_out(kb, &ty) {
        let column = kb.intern(&crate::intern::positional_label(0));
        let context = TypeErrorContext::RuleColumn { relation: *functor, column };
        // `List[A]` names a slot of the clause's frame, as a head's written type does.
        let expected = crate::kb::node_occurrence::open_value_type(kb, &ty, &st.type_frame.clone()).0;
        let demand = Demand { context, expected, span: Some(value.span) };
        if committed {
            st.late.push(LatePosition::CheckArg { value: Rc::clone(value), demand, tests: false });
        } else {
            let scope = st.goal_scope();
            st.scoped.fills.push((scope, Rc::clone(value), demand));
        }
    }
}

/// A `check`'s test of `value` at `ty` ([`constrain_check_test`]): the variable typed there and
/// read as tested ([`TestBy::Check`]); in a scope, the scope's own, read with its typing.
///
/// 077 S3b (decided with the user 2026-12-19, "A") — AT A TYPE PARAMETER OF THE CLAUSE, THE
/// CHECK'S VALUE IS OF THE PARAMETER, as a goal's column's is there: read where the goals' columns
/// are, with the parameter rigid ([`LatePosition::CheckArg`]), so a value the clause gives a type
/// of its own is refused ("expected A, got Tag"). At a closed type a check is a test of any value,
/// which holds of none of another type (`SortDomain[T = Int64].check("a")` has no answer), and is
/// typed here, as before. MEASURED before: typed here at the parameter's own variable, which the
/// body could bind, `rule go(?t) :- mixed(?t, ?x), SortDomain[T = A].check(?x, [], ?), colT(?x)` in
/// `sort Fwd[A]`, `colT` at `Tag`, loaded (and on e262e1a28), and `Fwd[A = Marker[T =
/// Int64]].go(?t)` answered `"tag"`: at a type with no domain a check holds of any value (6b++).
fn record_check_test(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    value: &Rc<NodeOccurrence>,
    ty: Value,
    committed: bool,
    st: &mut ClauseConstraints,
) {
    let demand = Demand {
        context: TypeErrorContext::RuleColumn {
            relation: functor,
            column: kb.intern(&crate::intern::positional_label(0)),
        },
        expected: ty,
        span: Some(value.span),
    };
    if !committed {
        let Some(d) = value.var_key(kb) else { return };
        let scope = st.goal_scope();
        st.scoped.checks.push((scope, d, demand));
        return;
    }
    // The type a check at a parameter is read at is the parameter's variable alone
    // ([`constrain_check_test`]: a type built of one is not lowered).
    if matches!(demand.expected.head(kb), ViewHead::Var(Var::Global(_))) {
        st.late.push(LatePosition::CheckArg {
            value: Rc::clone(value),
            demand,
            tests: true,
        });
        return;
    }
    let Some(d) = value.var_key(kb) else { return };
    constrain_vid(kb, d, &demand.expected, false, None, st);
    st.value_reads.push((d, ValueRead::Test { demand, by: TestBy::Check }));
}

/// `ty` with each parameter the clause holds rigid ([`settle_head_bounds`]) at its rigid, as a
/// goal's columns are read ([`in_the_clause_terms`]).
fn at_the_rigid_parameters(kb: &mut KnowledgeBase, rigids: &[(VarId, VarId)], ty: &Value) -> Value {
    let rigidify = rigid_parameters(kb, rigids);
    walk_type_deep_value(kb, &rigidify, ty)
}

/// A value that does not fit `expected`, at its own span: `expected` read through `at` (the
/// substitution the fit was tried on) against the type the rest of the clause, `st`, gives the
/// value — a goal's column, a check's parameter, a test at a type checked only at load.
fn value_misfit(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    value: &Rc<NodeOccurrence>,
    context: TypeErrorContext,
    at: &Substitution,
    expected: &Value,
) -> ClauseDisagreement {
    let actual = argument_type(kb, st, value);
    let actual = walk_type_deep_value(kb, &st.subst, &actual);
    ClauseDisagreement {
        span: Some(value.span),
        context,
        misfit: Misfit::types(kb, at, expected, &actual),
    }
}

/// The substitution that puts each parameter the clause holds rigid at its rigid.
pub(super) fn rigid_parameters(kb: &mut KnowledgeBase, rigids: &[(VarId, VarId)]) -> Substitution {
    let mut rigidify = Substitution::new();
    for &(rigid, param) in rigids {
        let term = kb.alloc(Term::Var(Var::Rigid(rigid)));
        rigidify.bind_term(kb, param, term);
    }
    rigidify
}

/// 077 S3b — the type of clause `rid`'s one `SortDomain` requirement (`rule goG[B](?t) :-
/// SortDomain[T = B], …`), in its typing's terms ([`clause_type_frame`]): what a bare
/// `SortDomain.check(?x, [], ?)` in its body tests (kernel-language §5.3, "reads the requirement's").
/// With no such requirement, the type parameter at which the clause's requirements hold
/// `SortDomain` in their chains ([`held_member_part`]), which is what the bare check reads there.
/// `None` with neither, or with two, which the bare check names neither of.
pub(super) fn clause_domain_guard(kb: &mut KnowledgeBase, rid: RuleId, frame: &[VarId]) -> Option<Value> {
    let spec = kb.try_resolve_symbol(SORT_DOMAIN_SPEC)?;
    let spec = kb.canonical_sort_sym(spec);
    let instances: Vec<TermId> = kb.rule_provider_requirements(rid).iter().map(|r| r.instance).collect();
    let at: Vec<TermId> = instances
        .into_iter()
        .filter(|&i| sort_functor_of_view(kb, &Value::term(i)).map(|s| kb.canonical_sort_sym(s)) == Some(spec))
        .collect();
    let instance = match at.as_slice() {
        [instance] => *instance,
        [] => {
            let site = Rc::clone(kb.rule_body_nodes(rid).first()?);
            let HeldMember::Part(slot, _) = held_member_part(kb, rid, spec, &site) else {
                return None;
            };
            let param = kb.alloc(Term::Var(Var::DeBruijn(slot)));
            return Some(Value::term(kb.term_from_debruijn(param, frame)));
        }
        _ => return None,
    };
    let opened = kb.term_from_debruijn(instance, frame);
    Value::term(opened).named_field(kb, "T").map(|t| t.to_value())
}

/// `found` with each place's disagreement of one kind once: a late position reads an
/// argument the walk read already.
pub(super) fn found_once(found: Vec<ClauseDisagreement>) -> Vec<ClauseDisagreement> {
    let mut once: Vec<ClauseDisagreement> = Vec::with_capacity(found.len());
    for d in found {
        if !once.iter().any(|o| {
            o.span == d.span
                && o.context.kind_tag() == d.context.kind_tag()
                && same_sort_goal_refusal(&o.misfit, &d.misfit)
        }) {
            once.push(d);
        }
    }
    once
}

/// Whether two misfits found at one place are one refusal: two constructions of a fact share
/// the fact's place, and refusals of two of them by the goals of two sorts, or at two
/// instances, are two (proposal 062). Every other misfit at one place is one.
fn same_sort_goal_refusal(a: &Misfit, b: &Misfit) -> bool {
    match (a, b) {
        (
            Misfit::SortGoal {
                error:
                    TypeError::SortGoalUnmet {
                        sort: sa,
                        goal: ga,
                        bindings: ba,
                        ..
                    },
            },
            Misfit::SortGoal {
                error:
                    TypeError::SortGoalUnmet {
                        sort: sb,
                        goal: gb,
                        bindings: bb,
                        ..
                    },
            },
        ) => (sa, ga, ba) == (sb, gb, bb),
        _ => true,
    }
}

/// Read the constructions a fact writes, as a clause's are read ([`argument_fits_field`]),
/// and answer what does not fit. A fact the loader made, which carries no place, is not read.
///
/// A fact of an entity has its own fields checked by the entity-fact check
/// ([`check_entity_facts`]), over the load's work list and with what it knows of the field;
/// what is read here is what that check does not — a construction inside an argument, and a
/// relation fact's arguments.
pub(super) fn check_fact_constructions(
    kb: &mut KnowledgeBase,
    rid: RuleId,
) -> Vec<ClauseDisagreement> {
    let (Some(at), Some(head)) = (kb.rule_head_span(rid), kb.fact_head_term(rid)) else {
        return Vec::new();
    };
    let mut st = ClauseConstraints::new();
    st.at = Some(at);
    if is_equation(kb, rid) {
        // Its sides are rewrite patterns, whose constructions are not read as data
        // ([`walk_clause`]); a call in them is held to its `Option` field as any head's is.
        st.checks_constructions = false;
        collect_term_type_constraints(kb, head, None, &mut st);
        let domain = kb.rule_domain(rid);
        judge_head_fields(kb, domain, &mut st);
        return found_once(st.found);
    }
    match kb.get_term(head).clone() {
        Term::Fn {
            functor,
            pos_args,
            named_args,
            ..
        } if is_construction_functor(kb, functor) => {
            st.checks_constructions = false;
            let (nested, _) =
                constrain_application(kb, functor, &pos_args, &named_args, &[], None, &mut st);
            st.checks_constructions = true;
            let args = pos_args.iter().chain(named_args.iter().map(|(_, arg)| arg));
            for (index, &arg) in args.enumerate() {
                let position = nested_position(&nested, index);
                let call = collect_term_type_constraints(kb, arg, position, &mut st);
                hold_head_field(kb, arg, position, call, false, &mut st);
            }
        }
        _ => {
            collect_term_type_constraints(kb, head, None, &mut st);
        }
    }
    judge_construction_instances(kb, &mut st);
    let domain = kb.rule_domain(rid);
    judge_head_fields(kb, domain, &mut st);
    found_once(st.found)
}

/// Proposal 062 — one construction of a clause, as [`construction_sort_goal_failure`] reads
/// it: its sort's application and its fields' declared types, each at the construction's
/// instantiation of the sort's parameters.
pub(super) struct ConstructionInstance {
    pub(super) ctor: Symbol,
    sort: Symbol,
    pub(super) own: Value,
    fields: Vec<Value>,
    pub(super) at: Option<crate::span::SourceSpan>,
}

/// Proposal 062 — what each of a clause's constructions makes
/// ([`ClauseConstraints::instances`]), read through the clause's typing, held to the goals of
/// its sorts; a failure is a finding of the clause.
pub(super) fn judge_construction_instances(kb: &mut KnowledgeBase, st: &mut ClauseConstraints) {
    let instances = std::mem::take(&mut st.instances);
    for c in &instances {
        if let Some((sort, failure)) =
            construction_sort_goal_failure(kb, c.sort, &c.own, &c.fields, &st.subst)
        {
            let error = sort_goal_unmet_error(kb, sort, &failure, c.at.map(|s| s.span));
            st.found.push(ClauseDisagreement {
                span: c.at,
                context: TypeErrorContext::Construction { ctor: c.ctor },
                misfit: Misfit::SortGoal { error },
            });
        }
    }
    st.instances = instances;
}

/// Whether `rid` is an equation — directional (`@[simp]`) or a guarded `lhs = rhs :- g`, its
/// head an application of an equality connective: a rewrite pattern, not data.
pub(super) fn is_equation(kb: &KnowledgeBase, rid: RuleId) -> bool {
    kb.is_directional_equation(rid)
        || kb
            .rule_head_value(rid)
            .head(kb)
            .functor_sym()
            .is_some_and(|f| kb.is_equality_connective_functor(f))
}

/// Whether `functor` is one of the reflect `Expr` forms a term writes syntax as.
pub(super) fn is_reflect_syntax(kb: &KnowledgeBase, functor: Symbol) -> bool {
    kb.sort_of_constructor(functor)
        .is_some_and(|s| kb.qualified_name_of(s) == "anthill.reflect.Expr")
}

/// Whether `functor` builds a value of an entity: a constructor, and not a type written as a
/// value — a sort's type face (`Item[]`), one of `TypeExtractor`'s forms.
pub(super) fn is_construction_functor(kb: &KnowledgeBase, functor: Symbol) -> bool {
    kb.entity_field_types(functor).is_some() && !is_type_form_functor(kb, functor)
}

/// Whether a construction's argument fits the field it fills, as an operation's argument is
/// checked against its parameter: a literal's sort and a construction's sort, with the
/// argument conversions ([`reflect_slot_admits`]: a `Term` field admits every value, a
/// `Symbol` field a name; an `Option[T]` field a bare `T`,
/// a field at a bare spec a value of a sort that provides it), and a type written as data,
/// which is a value of `Type` (proposal 055 §2): `wrap(inner: named(s: Box))` over `s:
/// String` is refused as the same construction in a rule body is. Any other argument — a
/// variable, a call, a collection literal — is met by its own position.
/// What refuses `arg`, a name that nothing declares, at the type `ty`: it is a value of no type
/// that a program writes, and nothing tests it there when a goal runs (proposal 060 §3). `None` at
/// `Symbol`, `Type` and `Term`, and at a type that nothing has fixed.
fn undeclared_name_at<A: ConstrainedArg>(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    arg: &A,
    ty: &Value,
) -> Option<Misfit> {
    let name = arg.undeclared_name(kb)?;
    let ty = walk_type_deep_value(kb, &st.subst, ty);
    if reflect_slot_admits(kb, &ty, true) || says_nothing_of_a_value(kb, &ty) || is_open_type_variable(kb, &ty) {
        return None;
    }
    Some(Misfit::Said {
        expected: type_display_name_value(kb, &ty),
        actual: undeclared_name_said(kb, name),
    })
}

pub(super) fn undeclared_name_said(kb: &KnowledgeBase, name: Symbol) -> String {
    format!("the name `{}`, which nothing declares here: declare or import it", kb.local_name_of(name))
}

fn argument_fits_field<A: ConstrainedArg>(
    kb: &mut KnowledgeBase,
    arg: &A,
    field: &Value,
    st: &ClauseConstraints,
) -> Result<(), Value> {
    // The field as the clause has bound it — a parameter the construction's position fixed
    // (`cons` at a `List[T = Sp]` slot) is that type, which the conversions and the provider
    // question below read: `L(xs: [red])` over `xs: List[T = Symbol]` fills `cons.head: T`.
    let field = &walk_type_deep_value(kb, &st.subst, field);
    if reflect_slot_admits(kb, field, arg.is_name(kb)) {
        return Ok(());
    }
    let actual = if arg.is_type_value(kb) {
        type_type_value(kb)
    } else if let Some(lit) = arg.literal(kb) {
        literal_sort(kb, &lit)
    } else if let Some(ctor) = arg.constructor(kb) {
        if kb.is_ordered_product_functor(ctor) || SeqLiteral::of_constructor(kb, ctor).is_some()
        {
            return Ok(());
        }
        let Some(sort) = kb.sort_of_constructor(ctor) else {
            return Ok(());
        };
        let published = kb
            .type_param_syms_of(sort)
            .iter()
            .all(|&param| kb.canonical_type_param_var(param).is_some());
        if !published {
            return Ok(());
        }
        let own = Value::term(own_application(kb, sort));
        instantiate_declared_type(kb, &own, &mut ParamInstantiation::new()).0
    } else {
        return Ok(());
    };
    if value_type_fits_field(kb, &st.subst, field, &actual) {
        Ok(())
    } else {
        Err(actual)
    }
}

/// Whether a value of type `actual` fits a field declared `field`, as an operation's argument
/// fits its parameter: by the relation an argument meets its slot by, a value of a sort that
/// provides the field's bare spec, and a bare `T` at an `Option[T]` field. One judge for a
/// field of a construction in a clause ([`argument_fits_field`]) and a fact's own field
/// holding a type (`sorts::check_type_value_against_field`).
pub(super) fn value_type_fits_field(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    field: &Value,
    actual: &Value,
) -> bool {
    // A field of the construction's own parameter reads what the clause has bound; one with
    // no variable in it needs nothing of the clause's substitution.
    let reads_subst = type_mentions_flex_var(kb, field);
    let scratch = || {
        if reads_subst {
            subst.clone()
        } else {
            Substitution::new()
        }
    };
    if unify_types(kb, &mut scratch(), field, actual)
        || types_compatible(kb, &mut scratch(), actual, field)
    {
        return true;
    }
    // A value of a sort that provides the field's bare spec, as at an operation's argument.
    if let (Some(actual_base), Some(spec)) = (
        type_base_sort_view(kb, actual),
        extract_sort_ref_sym(kb, field),
    ) {
        if sort_provides_admissibly(kb, actual_base, spec) {
            return true;
        }
    }
    if is_option_type(kb, field) && !is_option_type(kb, actual) {
        if let Some(element) = extract_type_param(kb, field, "T") {
            if unify_types(kb, &mut scratch(), &element, actual)
                || types_compatible(kb, &mut scratch(), actual, &element)
            {
                return true;
            }
        }
    }
    false
}

/// The type of a tuple, list or set literal — `functor` the reflect entity it is stored as —
/// from its elements: each element typed at a component of its own, a tuple's by its label, a
/// list's and a set's all at one element type; `None` for any other functor. An element that
/// is neither a literal nor a variable is given its component as its position (`nested`).
fn collection_literal_type<A: ConstrainedArg>(
    kb: &mut KnowledgeBase,
    functor: Symbol,
    pos_args: &[A],
    named_args: &[(Symbol, A)],
    nested: &mut NestedPositions,
    st: &mut ClauseConstraints,
) -> Option<Value> {
    let component = |kb: &mut KnowledgeBase| {
        let name = kb.intern("element");
        let fresh = kb.fresh_var(name);
        Value::term(kb.alloc(Term::Var(Var::Global(fresh))))
    };
    let mut meet = |kb: &mut KnowledgeBase, index: usize, arg: &A, ty: &Value, st: &mut _| {
        if !constrain_arg(kb, arg, ty, true, None, st) {
            nested.push((index, ty.clone()));
        }
    };
    if kb.is_ordered_product_functor(functor) {
        let mut pos = Vec::with_capacity(pos_args.len());
        for (i, arg) in pos_args.iter().enumerate() {
            let ty = component(kb);
            meet(kb, i, arg, &ty, st);
            pos.push(ty);
        }
        let mut named = Vec::with_capacity(named_args.len());
        for (j, (label, arg)) in named_args.iter().enumerate() {
            let ty = component(kb);
            meet(kb, pos_args.len() + j, arg, &ty, st);
            named.push((*label, ty));
        }
        return Some(tuple_value_type(kb, pos, named));
    }
    let kind = SeqLiteral::of_constructor(kb, functor)?;
    let element = component(kb);
    for (i, arg) in pos_args.iter().enumerate() {
        meet(kb, i, arg, &element, st);
    }
    // An empty literal holds no element: it is a collection of every element type, as `nil`
    // is (060.1 §8.20, [`ClauseConstraints::every_instance`]).
    if pos_args.is_empty() {
        if let Some(v) = resolved_var(kb, &element) {
            st.every_instance.push(v);
        }
    }
    let span = crate::span::SourceSpan::new(crate::span::SourceId::from_raw(0), 0, 0);
    Some(seq_literal_type(kb, kind, element, span, None))
}

/// Whether a position typed `ty` says nothing of the value that fills it: `Term`, which
/// every value converts to, as an operation's argument does at a parameter of that type.
pub(super) fn says_nothing_of_a_value(kb: &KnowledgeBase, ty: &Value) -> bool {
    is_reflect_term_type(kb, ty)
}

/// Whether `expr` is a type written as a term whose interior is no data: an application of
/// one of `TypeExtractor`'s structural forms, or a sort's type face (`Box[…]` written as a
/// value). An arrow is not one: what it holds is data ([`rule_body_type_term`]).
pub(super) fn type_written_as_term(kb: &KnowledgeBase, expr: &Expr) -> bool {
    let (Expr::Apply { functor, .. } | Expr::Ref(functor)) = expr else {
        return false;
    };
    is_type_form_functor(kb, *functor)
}

/// Whether `functor` writes a type as a value: a sort's type face (`Item[]`), or one of
/// `TypeExtractor`'s structural forms.
fn is_type_form_functor(kb: &KnowledgeBase, functor: Symbol) -> bool {
    functor.is_type_face() || is_structural_type_form(kb, functor)
}

/// Whether `functor` is one of `TypeExtractor`'s structural type forms — a rigid projection,
/// an arrow, a tuple — which apply no sort.
pub(crate) fn is_structural_type_form(kb: &KnowledgeBase, functor: Symbol) -> bool {
    kb.sort_of_constructor(functor)
        .is_some_and(|s| kb.qualified_name_of(s) == "anthill.prelude.TypeExtractor")
}

/// What [`settle_late_positions`] settles: a stored clause, or the goals of a query, which
/// is typed where it is read as a rule body is (proposal 073 §6.2) — a clause with no head,
/// so no bound and no relation of its own, its variables the query's (global), read in the
/// scope `domain`.
///
/// WI-20260923-DK0QJ — a query's late positions went unread: `Driver.flat(0, ?s),
/// MySet.contains(?s, x, ?r)` left `?s` at what `contains`' parameter says, `MySet[T = …, O =
/// ?]`, because `flat`'s result column is a [`LatePosition::ResultColumn`]; so the call's `O`
/// was inferred by the ladder (058 §3.4) and the most specific rival of the `Flat` the set was
/// built with answered, where the same goals in a rule body answer by `Flat`.
#[derive(Clone, Copy)]
pub(super) enum ClauseSite<'a> {
    Rule { rid: RuleId, head: TermId },
    /// A query's goals; `refuse` where the query is held to §9 item 2 here — the query's own
    /// typing, not the typed variables' check, which reads the same goals again
    /// (`refuse_misfitting_typed_variables`) — so its goals are read at their columns.
    /// `constraint` where the query is a quantified constraint's goals (077 S3.5c).
    Query {
        domain: Symbol,
        goals: &'a [Rc<NodeOccurrence>],
        refuse: bool,
        constraint: Option<ConstraintSite<'a>>,
    },
}

/// 077 S3.5c — the quantified constraint a query's goals are (`rule_goal_routes::route_goals`):
/// its label, where it is written, the scope it is written in, and its variables' written
/// types, each its bound as a rule head's is (kernel-language §6.2).
#[derive(Clone, Copy)]
pub(crate) struct ConstraintSite<'a> {
    pub(crate) label: Symbol,
    pub(crate) site: crate::span::SourceSpan,
    pub(crate) domain: Symbol,
    pub(crate) bounds: &'a [(VarId, Value)],
}

impl ClauseSite<'_> {
    /// The scope the clause's types are read in.
    pub(super) fn domain(self, kb: &KnowledgeBase) -> Symbol {
        match self {
            Self::Rule { rid, .. } => kb.rule_domain(rid),
            Self::Query { domain, .. } => domain,
        }
    }

    /// The relation the clause defines, whose own goals read no columns
    /// ([`rule_goal_columns_at`]): none for a query.
    fn own(self, kb: &KnowledgeBase) -> Option<Symbol> {
        match self {
            Self::Rule { head, .. } => kb.head_functor(head),
            Self::Query { .. } => None,
        }
    }

    /// The name a parameter the clause's body fixes is reported under ([`reported_owner`]).
    fn parameter_owner(self, kb: &mut KnowledgeBase) -> Option<Symbol> {
        let own = self.own(kb);
        match self {
            Self::Rule { rid, .. } => reported_owner(kb, rid, own),
            Self::Query { .. } => own,
        }
    }

    /// The name a disagreement in the clause's body is reported under.
    pub(super) fn name(self, kb: &mut KnowledgeBase) -> Symbol {
        match self {
            Self::Rule { rid, .. } => kb.head_functor(kb.rule_head(rid)).unwrap_or_else(|| kb.intern("clause")),
            Self::Query {
                constraint: Some(constraint),
                ..
            } => constraint.label,
            Self::Query { constraint: None, .. } => kb.intern("query"),
        }
    }

    /// The clause's body goals.
    pub(super) fn body(self, kb: &KnowledgeBase) -> Vec<Rc<NodeOccurrence>> {
        match self {
            Self::Rule { rid, .. } => kb.rule_body_nodes(rid).to_vec(),
            Self::Query { goals, .. } => goals.to_vec(),
        }
    }
}

/// Read the positions of a clause the walk left for after it ([`LatePosition`]): the head's
/// written bounds first, then the rest in the order they were written, and a dot last, once
/// what types its receiver has been read. Each on a trial copy, kept where it fits and
/// recorded as a [`ClauseDisagreement`] where it does not. Answers the rigids the bounds
/// were read at, which the caller lets vary again once the clause is typed
/// ([`unrigidify_clause_types`]).
///
/// THE ENCLOSING SORT'S PARAMETER A BOUND NAMES IS RIGID HERE, as it is in an operation
/// body: the clause holds at every instance, so its body may not fix the parameter. Read as
/// an ordinary variable, `rule pr(?x: Self) :- ?x <=> b3(v: 5)` in `sort Box3[T]` bound `T`
/// to `Int64`, and every type that names `T` in the clause read `Int64` with it. A query
/// has no head, so no bound and no rigid.
pub(super) fn settle_late_positions(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &mut ClauseConstraints,
    disagreements: &mut Vec<ClauseDisagreement>,
) -> Vec<(VarId, VarId)> {
    let own = site.own(kb);
    let domain = site.domain(kb);
    let frame = clause_type_frame(kb, site);
    let rigids = match site {
        ClauseSite::Rule { rid, .. } => {
            let span = kb.rule_head_span(rid);
            settle_head_bounds(kb, rid, own, st, disagreements, span, &frame)
        }
        ClauseSite::Query {
            constraint: Some(constraint),
            ..
        } => {
            settle_constraint_bounds(kb, constraint, st, disagreements);
            Vec::new()
        }
        ClauseSite::Query { constraint: None, .. } => Vec::new(),
    };
    // What can be read only once something else is: a dot, whose receiver must be typed,
    // and a result whose type is computed from its operands (`field_access`'s `FieldOf`,
    // the field's type once the receiver's is known).
    let mut waiting: Vec<LatePosition> = Vec::new();
    let mut constructed: Vec<LatePosition> = Vec::new();
    // The result of each call a `<=>` makes a variable of ([`LatePosition::CalledValue`]), all
    // registered by the walk.
    let called: Vec<Rc<NodeOccurrence>> = st
        .late
        .iter()
        .filter_map(|late| match late {
            LatePosition::CalledValue { call, .. } | LatePosition::CalledPattern { call, .. } => {
                Some(Rc::clone(call))
            }
            _ => None,
        })
        .collect();
    let mut call_results: Vec<(Rc<NodeOccurrence>, CallResult, crate::span::SourceSpan)> = Vec::new();
    // A `<=>` / `===` goal's sides, compared after everything else ([`settle_equality_sides`]).
    let mut equality_sides: Vec<LatePosition> = Vec::new();
    // 060.1 §9 item 2 (S2) — each goal on a relation with the columns it was read at, and a
    // query's goals, read at their columns once the query is typed
    // ([`refuse_unfixed_relation_goals`]).
    let mut cited: Vec<CitedGoal> = Vec::new();
    let mut query_goals: Vec<(Symbol, Rc<NodeOccurrence>)> = Vec::new();
    // Goals on another relation of the clause's own cycle, which read nothing while the cycle's
    // columns are read, and are held to §9 once they are ([`refuse_unfixed_cycle_goals`]).
    let mut cycle_goals: Vec<(Symbol, Rc<NodeOccurrence>)> = Vec::new();
    while !st.late.is_empty() {
        for late in std::mem::take(&mut st.late) {
            if let LatePosition::CallResult { result, at, call, .. } = &late {
                if called.iter().any(|c| Rc::ptr_eq(c, call)) {
                    call_results.push((Rc::clone(call), result.clone(), *at));
                }
            }
            if let LatePosition::RuleGoal { functor, goal } = &late {
                // A query reads a relation's columns as the load stamped them
                // (`stamped_column_type`, rule_goal_routes), and that reader is the one its
                // typed variables are held to; this one would be a second reader of the same
                // column, and the two differ — `held`'s column, `rule held(?o) :- ?o <=>
                // some(3)`, is `Option[T = Int64]` here and leaves `T` open as stamped
                // (wi_cbrd2_typed_query_variable_test, measured when this was settled for a
                // query too).
                let ClauseSite::Rule { .. } = site else {
                    query_goals.push((*functor, Rc::clone(goal)));
                    continue;
                };
                if own.is_some_and(|f| same_rule_goal_cycle(kb, f, *functor)) {
                    note_unread_goal(kb, st, goal);
                    cycle_goals.push((*functor, Rc::clone(goal)));
                    continue;
                }
                let Some(GoalColumns {
                    columns,
                    unwritten_params,
                    declared,
                }) = rule_goal_columns_at(kb, own, *functor, goal, st.columns_of)
                else {
                    note_unread_goal(kb, st, goal);
                    continue;
                };
                let columns = in_the_clause_terms(kb, &frame, &rigids, columns);
                let mut trial = st.trial();
                match constrain_goal_at_columns(kb, &mut trial, *functor, goal, &columns) {
                    Ok(()) => {
                        st.commit(trial);
                        cited.push(CitedGoal {
                            functor: *functor,
                            goal: Rc::clone(goal),
                            columns,
                            at_the_clause_instance: at_the_clause_instance(kb, site, *functor, unwritten_params),
                            declared,
                        });
                        // 077 S3.5e — and at what its callee's guards say there.
                        let committed = cited.last().expect("pushed above");
                        disagreements.extend(
                            meet_guard_elements(kb, st, std::slice::from_ref(committed)),
                        );
                    }
                    Err((label, arg, column)) => {
                        if let Some(d) = arg.var_key(kb) {
                            st.value_reads.push((d, ValueRead::Misfit));
                        }
                        let fixed = fits_once_parameters_vary(kb, st, &rigids, |kb, varying| {
                            constrain_goal_at_columns(kb, varying, *functor, goal, &columns)
                                .is_ok()
                        });
                        let span = Some(arg.span);
                        disagreements.push(match fixed {
                            Some(fixed) => {
                                let owner = site.parameter_owner(kb);
                                fixed.disagreement(kb, owner, span)
                            }
                            // The column as the goal's other arguments left it, against what
                            // the rest of the clause gives the argument.
                            None => value_misfit(
                                kb,
                                st,
                                &arg,
                                TypeErrorContext::RuleColumn {
                                    relation: *functor,
                                    column: label,
                                },
                                &trial.subst,
                                &column,
                            ),
                        });
                    }
                }
                continue;
            }
            // A check at a type parameter of the clause ([`record_check_test`]): its value at the
            // rigid parameter, refused where it does not fit, as at a goal's column.
            if let LatePosition::CheckArg { value, demand, tests } = &late {
                let ty = at_the_rigid_parameters(kb, &rigids, &demand.expected);
                let mut trial = st.trial();
                if constrain_occurrence_at(kb, &mut trial, value, &ty) {
                    if let Some(d) = value.var_key(kb).filter(|_| *tests) {
                        let demand = Demand {
                            expected: ty,
                            ..demand.clone()
                        };
                        trial.value_reads.push((d, ValueRead::Test { demand, by: TestBy::Check }));
                    }
                    st.commit(trial);
                } else {
                    if let Some(d) = value.var_key(kb) {
                        st.value_reads.push((d, ValueRead::Misfit));
                    }
                    let subst = st.subst.clone();
                    disagreements.push(value_misfit(kb, st, value, demand.context.clone(), &subst, &ty));
                }
                continue;
            }
            if let LatePosition::EqualitySides { .. } = &late {
                // Compared in a RELATIONAL clause only: an equation or a guarded law
                // (`isEmpty(?xs) = true :- ?xs === nil`, whose `?xs` is at a spec operation's
                // parameter) is a premise a proof from Γ takes, with no column a call is checked
                // at. A query's goals are held to what a relational body's are, a quantified
                // constraint's among them (077 S3.5c item 6, kernel-language §5.3, §6.2); not
                // the typed variables' check, which reads the same goals again and refuses
                // nothing.
                match site {
                    ClauseSite::Rule { rid, .. } if !kb.has_equational_head(rid) => equality_sides.push(late),
                    ClauseSite::Query { refuse: true, .. } => equality_sides.push(late),
                    _ => {}
                }
                continue;
            }
            let computed = match &late {
                // A call holding a lambda is typed whole once the clause types what the
                // lambda's body reads (`Error.reify(lambda () -> loadBad())`'s error type is the
                // lambda's row), as an operation body's call is — written as a value, or as a
                // goal with its result column (060.1 §8.21).
                LatePosition::CallResult { call, .. } if holds_a_lambda(call) => true,
                LatePosition::ResultColumn { goal, .. } if holds_a_lambda(goal) => true,
                LatePosition::CallResult { result, .. }
                | LatePosition::ResultColumn { result, .. } => {
                    value_contains_projection(kb, &result.ty)
                        || return_reducible_ctors(kb, &result.ty).iter().any(|f| *f)
                }
                LatePosition::DotResult { .. }
                | LatePosition::LambdaValue { .. }
                | LatePosition::LambdaArg { .. }
                | LatePosition::Element { .. } => true,
                LatePosition::RuleGoal { .. } => false,
                LatePosition::EqualitySides { .. } | LatePosition::CheckArg { .. } => {
                    unreachable!("set aside above")
                }
                LatePosition::ConstructedValue { .. }
                | LatePosition::CalledValue { .. }
                | LatePosition::CalledPattern { .. } => {
                    constructed.push(late);
                    continue;
                }
            };
            if computed
                || !matches!(
                    settle_typed_position(kb, site, st, &late, &rigids, false, disagreements),
                    Settling::Read
                )
            {
                waiting.push(late);
            }
        }
    }
    // Each round reads what the last one made readable.
    settle_in_rounds(kb, site, st, waiting, &rigids, disagreements);
    // Proposal 073 §1 — the patterns and variables a call at a carrier the clause knows is
    // matched against ([`carriers_member_result`]): a `<=>`'s other side, and the
    // constructions a variable that took such a result is matched against (`?o <=>
    // Stream.splitFirst(vs), ?o <=> some(pair(fst: ?, snd: ?r))`). Not the goal form's result
    // column (`Stream.splitFirst(vs, ?o)`): the call's check types the column, and what it is
    // matched against, at the operation's declared return.
    enum AtCarrier {
        Pattern(Rc<NodeOccurrence>),
        Var(u32),
    }
    let call_result_of = |call: &Rc<NodeOccurrence>| {
        call_results
            .iter()
            .find(|(c, ..)| Rc::ptr_eq(c, call))
            .map(|(_, result, at)| (result.clone(), *at))
    };
    let mut at_carrier: Vec<(CallResult, crate::span::SourceSpan, AtCarrier)> = Vec::new();
    let mut matched: Vec<(Rc<NodeOccurrence>, u32)> = Vec::new();
    for late in constructed {
        match late {
            LatePosition::ConstructedValue { construction, var } => {
                matched.push((Rc::clone(&construction), var));
                narrow_to_construction(kb, st, &construction, var)
            }
            LatePosition::CalledValue { call, var } => {
                if let Some((result, at)) = call_result_of(&call) {
                    at_carrier.push((result, at, AtCarrier::Var(var)));
                }
                let Some(existing) = st.var_types.get(&var).cloned() else { continue };
                let Some((_, result, at)) = call_results.iter().find(|(c, ..)| Rc::ptr_eq(c, &call))
                else {
                    continue;
                };
                let Some(ty) = computed_result_type(kb, domain, st, result, *at) else { continue };
                let ty = walk_type_deep_value(kb, &st.subst, &ty);
                let existing = walk_type_deep_value(kb, &st.subst, &existing);
                if unify_types(kb, &mut st.subst.clone(), &existing, &ty) {
                    if let Some(written) = with_written_bindings(kb, &existing, &ty) {
                        st.var_types.insert(var, written);
                    }
                }
            }
            LatePosition::CalledPattern { call, pattern } => {
                if let Some((result, at)) = call_result_of(&call) {
                    at_carrier.push((result, at, AtCarrier::Pattern(pattern)));
                }
            }
            _ => {}
        }
    }
    // Read until nothing more is narrowed: a step's receiver is the last step's result, in
    // whatever order the clause writes the steps. A round narrows a variable from the abstract
    // sort to a carrier, or gives a variable the member's result, each once, so the rounds end.
    let mut members: HashMap<u32, Value> = HashMap::new();
    loop {
        let mut narrowed = false;
        for (result, at, site) in &at_carrier {
            let Some(member) = carriers_member_result(kb, st, result) else { continue };
            let Some(ty) = computed_result_type(kb, domain, st, &member, *at) else { continue };
            let ty = walk_type_deep_value(kb, &st.subst, &ty);
            narrowed |= match site {
                AtCarrier::Pattern(pattern) => narrow_pattern_at(kb, st, pattern, &ty),
                AtCarrier::Var(var) => {
                    let first = !members.contains_key(var);
                    members.entry(*var).or_insert_with(|| ty.clone());
                    narrow_var_at(kb, st, *var, &ty) | first
                }
            };
        }
        for (construction, var) in &matched {
            if let Some(ty) = members.get(var).cloned() {
                narrowed |= narrow_pattern_at(kb, st, construction, &ty);
            }
        }
        if !narrowed {
            break;
        }
    }
    demands_on_some_type(kb, site, st, &rigids);
    settle_equality_sides(kb, st, equality_sides, disagreements);
    match site {
        ClauseSite::Rule { .. } => {
            // 077 S3.5e — a carrier the clause fixed after its goal was read.
            disagreements.extend(meet_guard_elements(kb, st, &cited));
            refuse_unfixed_relation_goals(kb, site, st, &cited, disagreements);
            let mut settled = Vec::new();
            let (cycle_column_types, cycle_chosen) = refuse_unfixed_cycle_goals(
                kb,
                site,
                st,
                cycle_goals,
                &frame,
                &rigids,
                disagreements,
                &mut settled,
            );
            // 077 S3.4 — and its goals over facts, at the types the clause fixes.
            settle_fact_goals(kb, site, st, &frame, &rigids, true, disagreements);
            st.at_own =
                cited.iter().flat_map(|c| copies_of_own_params(kb, c.functor, &c.at_the_clause_instance)).collect();
            // 077 S3.5b — and the types each goal it commits to puts its columns at.
            let mut column_types = settle_goal_column_types(kb, site, st, &cited, &rigids);
            // Proposal 060 §4 — and which rules of its relation each goal calls.
            let chosen = choose_rules_of_goals(kb, site, st, &cited, &frame, &rigids, disagreements);
            st.fact_keys.extend(chosen);
            st.fact_keys.extend(cycle_chosen);
            column_types.extend(cycle_column_types);
            // 077 S3.5d — each with whether the refusals above, or the walk's, are about it.
            mark_refused_goals(&mut column_types, disagreements, &st.found);
            // 077 S3.5c — and the goals it does not commit to, each in its scope.
            let scoped = std::mem::take(&mut st.scoped);
            let (keys, scoped_columns, leaf_types) = settle_scoped_goals(
                kb,
                site,
                st,
                scoped,
                &frame,
                &rigids,
                disagreements,
                &mut settled,
            );
            st.fact_keys.extend(keys);
            column_types.extend(scoped_columns);
            st.column_types = column_types;
            st.leaf_types = leaf_types;
            st.settled.extend(settled);
        }
        // The typed variables' check: the query's own typing read the columns.
        ClauseSite::Query { refuse: false, .. } => {}
        ClauseSite::Query { goals, refuse: true, .. } => {
            // A query's goals are read at their columns on a copy of its typing, which reads its
            // variables at the columns the load stamped (above); what the copy's goals hold — a
            // lambda, a call — is typed there too, as a clause's is.
            let mut copy = st.trial();
            copy.fact_goals = std::mem::take(&mut st.fact_goals);
            seed_typed_query_variables(kb, goals, &mut copy);
            for (functor, goal) in query_goals {
                let Some(GoalColumns {
                    columns,
                    declared,
                    ..
                }) = rule_goal_columns_at(kb, own, functor, &goal, st.columns_of)
                else {
                    continue;
                };
                let mut trial = copy.trial();
                match constrain_goal_at_columns(kb, &mut trial, functor, &goal, &columns) {
                    Ok(()) => {
                        copy.commit(trial);
                        cited.push(CitedGoal {
                            functor,
                            goal,
                            columns,
                            at_the_clause_instance: Vec::new(),
                            declared,
                        });
                    }
                    // 077 S3.5c item 6 — a query's goal is held to its relation's columns as a
                    // rule body's goal is, a quantified constraint's among them (kernel-language
                    // §5.3, §6.2): an argument that does not fit is refused, in the words a
                    // rule's misfit gets.
                    Err((label, arg, column)) => {
                        if let Some(d) = arg.var_key(kb) {
                            copy.value_reads.push((d, ValueRead::Misfit));
                        }
                        disagreements.push(value_misfit(
                            kb,
                            &copy,
                            &arg,
                            TypeErrorContext::RuleColumn {
                                relation: functor,
                                column: label,
                            },
                            &trial.subst,
                            &column,
                        ));
                    }
                }
            }
            let misfits = settle_copied_positions(kb, site, &mut copy, &rigids);
            disagreements.extend(misfits);
            // 077 S3b.6b++ — a value of some type at a part checked only at load, as a rule
            // body's is refused ([`demands_on_some_type`]): the query's goals are read here, past
            // that reading.
            disagreements.extend(typer_only_at_some_type(kb, site, &copy, &rigids).into_iter().map(|(_, misfit)| misfit));
            // 077 S3.5e — at what each callee's guards say there.
            disagreements.extend(meet_guard_elements(kb, &mut copy, &cited));
            refuse_unfixed_relation_goals(kb, site, &copy, &cited, disagreements);
            // 077 S3.4 — a query's goals over facts too (§8.15): `holder(h: ?x)` at the prompt fixes
            // no type, and is refused as a rule body's goal is.
            settle_fact_goals(kb, site, &mut copy, &frame, &rigids, true, disagreements);
            // 077 S3.5c item 6 — WHAT AN ARGUMENT'S COLUMN FINDS IN IT, as a rule's goal reports
            // it: meeting a compound argument with its column walks it again at that type
            // ([`constrain_occurrence_at`]), and a field it misfits there, or a construction the
            // column's instance leaves unmet, is found on the copy. A rule's goal is read on the
            // clause's own typing, which reports both, judging its constructions after its
            // goals over facts ([`finish_clause_typing`]); so is the copy. MEASURED before:
            // `optInt(some("s"))` over `rule optInt(?x: Option[T = Int64]) :- true` answered
            // nothing, where its clause twin was refused, "type mismatch in some.value
            // (entity-field): expected Int64, got String". What the walk found already is found
            // again here, once ([`found_once`]).
            judge_construction_instances(kb, &mut copy);
            disagreements.extend(std::mem::take(&mut copy.found));
            st.fact_keys = std::mem::take(&mut copy.fact_keys);
            st.column_types = settle_goal_column_types(kb, site, &copy, &cited, &rigids);
            let chosen = choose_rules_of_goals(kb, site, &copy, &cited, &frame, &rigids, disagreements);
            st.fact_keys.extend(chosen);
            // 077 S3.5c — and the goals it does not commit to, each in its scope, around the
            // copy its own goals were read on.
            let scoped = std::mem::take(&mut st.scoped);
            let mut settled = copy.settled_values(kb);
            let (keys, scoped_columns, leaf_types) = settle_scoped_goals(
                kb,
                site,
                &copy,
                scoped,
                &frame,
                &rigids,
                disagreements,
                &mut settled,
            );
            st.fact_keys.extend(keys);
            st.column_types.extend(scoped_columns);
            st.leaf_types = types_at_leaves(kb, &copy, cited.iter().map(|c| &c.goal));
            st.leaf_types.extend(leaf_types);
            st.settled.extend(settled);
        }
    }
    rigids
}

/// 077 S3.5c (060.1 §8.24 (i)) — A GOAL THE CLAUSE DOES NOT COMMIT TO TAKES THE WHOLE'S TYPING: one
/// under a negation, in a branch of `|`, in a quantifier's body, in a discharge ([`ScopedGoals`]).
/// Each scope is read on a copy of the typing around it — `typing`, the clause's once its own goals
/// are read, or the enclosing scope's — with its goals met with their columns there, so what one
/// branch says of a variable says nothing of another's, nor of the clause's. The fact keys and the
/// column types of its goals are read on that copy, as the clause's own goals' are, and written on
/// the goals for the routing ([`stamp_fact_goal_keys`], [`stamp_goal_column_types`]).
///
/// NOTHING IS REFUSED HERE, as nothing was before: §9 holds a goal the clause commits to. A goal
/// in a scope whose type nothing fixes selects its facts at every type, and its column passes
/// nothing. An argument that does not fit its column fixes nothing there: the goal is read at the
/// columns the rest of it leaves.
///
/// EXCEPT AT A TYPE CHECKED ONLY AT LOAD (077 S3b.6b++, decided with the user 2026-12-14,
/// "Refuse in scopes too"): a column there is tested by nothing when the goal runs
/// ([`typer_only_type`]), so the goal does not fail on a value of another type, and the reason
/// to load it is gone. Its misfit is refused, as outside a scope: `not(col(stag(s: "a")))` at
/// `Marker[T = Int64]`. So is a variable a column of some type gives a value that only such a
/// column types, or that reaches such a type where no test narrows it ([`typer_only_at_some_type`]):
/// `vals(?t, ?x), not(col(?x))`. MEASURED before:
/// both loaded, and the `not` held of nothing.
///
/// Not while the clause's own relation's columns are being read: that reading writes nothing on
/// the goals ([`refuse_unfixed_cycle_goals`]). A goal on the clause's own cycle is read at its
/// relation's columns, as there.
fn settle_scoped_goals(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    typing: &ClauseConstraints,
    scoped: ScopedGoals,
    frame: &[VarId],
    rigids: &[(VarId, VarId)],
    disagreements: &mut Vec<ClauseDisagreement>,
    // 077 S3b.6b++ — where each scope's nullary names read as their function values go
    // ([`ClauseConstraints::settled_values`]).
    settled: &mut Vec<SettledValue>,
) -> (Vec<FactGoalKey>, Vec<GoalColumnTypes>, LeafTypes) {
    let own = site.own(kb);
    if scoped.scopes.is_empty() || own.is_some_and(|f| kb.rule_goal_columns_in_flight.borrow().contains(&f)) {
        return (Vec::new(), Vec::new(), Vec::new());
    }
    let mut leaf_types: LeafTypes = Vec::new();
    let ScopedGoals {
        scopes,
        goals,
        fact_goals,
        typer_only_tests,
        fills,
        checks,
    } = scoped;
    let mut keys: Vec<FactGoalKey> = Vec::new();
    let mut column_types: Vec<GoalColumnTypes> = Vec::new();
    let mut read: Vec<ClauseConstraints> = Vec::with_capacity(scopes.len());
    for (n, around) in scopes.iter().enumerate() {
        let mut scope = match around {
            Some(around) => read[*around].trial(),
            None => typing.trial(),
        };
        let mut cited: Vec<CitedGoal> = Vec::new();
        // What the scope refuses, as against what the typing around it refused.
        let refused_around: HashSet<u32> =
            typer_only_at_some_type(kb, site, &scope, rigids).into_iter().map(|(d, _)| d).collect();
        // The goals with an argument that is no value of its column's type.
        let mut misfits: Vec<Rc<NodeOccurrence>> = Vec::new();
        for (_, functor, goal) in goals.iter().filter(|(s, ..)| *s == n) {
            let Some(GoalColumns {
                columns,
                unwritten_params,
                declared,
            }) = rule_goal_columns_at_goal(kb, *functor, goal, typing.columns_of)
            else {
                continue;
            };
            let columns = in_the_clause_terms(kb, frame, rigids, columns);
            let mut trial = scope.trial();
            let found = trial.found.len();
            let fits = constrain_goal_at_columns(kb, &mut trial, *functor, goal, &columns);
            if fits.is_err() || trial.found.len() > found {
                misfits.push(Rc::clone(goal));
            }
            match fits {
                Ok(()) => scope.commit(trial),
                // AN ARGUMENT THAT DOES NOT FIT ITS COLUMN FIXES NOTHING: the goal is at the types
                // its columns are at as the rest of it leaves them — its receiver bracket, its other
                // arguments —, each column met alone. A branch may hold such a goal by design: it
                // fails when it runs (`not(Wrap[T = Int64].el("a"))` holds).
                Err(_) => {
                    for one in &columns {
                        let mut trial = scope.trial();
                        match constrain_goal_at_columns(kb, &mut trial, *functor, goal, std::slice::from_ref(one)) {
                            Ok(()) => scope.commit(trial),
                            // 077 S3b.6b++ — but at a type checked only at load, refused (above).
                            Err((label, arg, column)) => {
                                let walked = walk_type_deep_value(kb, &trial.subst, &column);
                                if typer_only_type(kb, &walked) {
                                    if let Some(d) = arg.var_key(kb) {
                                        scope.value_reads.push((d, ValueRead::Misfit));
                                    }
                                    disagreements.push(value_misfit(
                                        kb,
                                        &scope,
                                        &arg,
                                        TypeErrorContext::RuleColumn {
                                            relation: *functor,
                                            column: label,
                                        },
                                        &trial.subst,
                                        &column,
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            cited.push(CitedGoal {
                functor: *functor,
                goal: Rc::clone(goal),
                columns,
                at_the_clause_instance: at_the_clause_instance(kb, site, *functor, unwritten_params),
                declared,
            });
        }
        // 077 S3.5d — what the scope's goals hold that is typed late — a call's result, a dot's,
        // a lambda's — is read on the scope, as on a query's copy ([`settle_copied_positions`]).
        // Left unread, `not(genHas(a(), "b"))` put `genHas`'s `M` at nothing, where the
        // committed `genHas(a(), "b")` puts it at `a()`'s `Assoc`. What does not fit is dropped,
        // as below: S3.5c decided that NOTHING IS REFUSED IN A SCOPE (design doc, "S3.5c — built",
        // item 3): a scope's goal is read on a copy of the typing around it. Refusing its misfit
        // here would refuse what S3.5c loads.
        drop(settle_copied_positions(kb, site, &mut scope, rigids));
        // Such an argument of another type is no value of its column's type, as one that the goal's own
        // reading refuses is: no rule whose head writes a type applies to the goal (060 §4, case 2).
        // MEASURED before (2027-01-01): `not(ones(five()))` failed over `rule ones(?x: String)` and
        // `five() -> Int64`, where `not(ones(1))` held.
        for c in &cited {
            let mut trial = scope.trial();
            let fits = constrain_goal_at_columns(kb, &mut trial, c.functor, &c.goal, &c.columns).is_ok();
            if fits && !trial.late.is_empty() && !settle_copied_positions(kb, site, &mut trial, rigids).is_empty() {
                misfits.push(Rc::clone(&c.goal));
            }
        }
        // 077 S3b.6b++ — the scope's `check` and `fill` at a type checked only at load, held as
        // a column at the type is ([`constrain_typer_only_at`]).
        for (_, value, ty, demand) in typer_only_tests.iter().filter(|(s, ..)| *s == n) {
            let mut trial = scope.trial();
            if constrain_typer_only_at(kb, &mut trial, value, ty, demand.clone()) {
                scope.commit(trial);
            } else {
                let subst = scope.subst.clone();
                disagreements.push(value_misfit(kb, &scope, value, demand.context.clone(), &subst, ty));
            }
        }
        // A side of `|` whose `fill` would give its variable a value of another type is refused, for
        // nothing tests the value: no rule is chosen for a `fill` by the type of its argument.
        for (_, value, demand) in fills.iter().filter(|(s, ..)| *s == n) {
            let ty = at_the_rigid_parameters(kb, rigids, &demand.expected);
            let mut trial = scope.trial();
            if constrain_occurrence_at(kb, &mut trial, value, &ty) {
                scope.commit(trial);
            } else {
                let subst = scope.subst.clone();
                disagreements.push(value_misfit(kb, &scope, value, demand.context.clone(), &subst, &ty));
            }
        }
        // A scope's check, at the clause's rigid parameters as in the body
        // ([`LatePosition::CheckArg`]); a value that does not fit fixes nothing, as at a goal's
        // column (above): the check fails when it runs.
        for (_, d, demand) in checks.iter().filter(|(s, ..)| *s == n) {
            let ty = at_the_rigid_parameters(kb, rigids, &demand.expected);
            let mut trial = scope.trial();
            if constrain_var_at(kb, &mut trial, *d, &ty) {
                let demand = Demand {
                    expected: ty,
                    ..demand.clone()
                };
                trial.value_reads.push((*d, ValueRead::Test { demand, by: TestBy::Check }));
                scope.commit(trial);
            }
        }
        let found = typer_only_at_some_type(kb, site, &scope, rigids);
        disagreements.extend(found.into_iter().filter(|(d, _)| !refused_around.contains(d)).map(|(_, misfit)| misfit));
        // 077 S3.5e — at what each callee's guards say there; what does not meet is dropped, as
        // above.
        drop(meet_guard_elements(kb, &mut scope, &cited));
        scope.fact_goals = fact_goals
            .iter()
            .filter(|(s, _)| *s == n)
            .map(|(_, g)| g.clone())
            .collect();
        // Nothing is refused here (above): what the reading would refuse is dropped.
        let mut unreported: Vec<ClauseDisagreement> = Vec::new();
        settle_fact_goals(kb, site, &mut scope, frame, rigids, false, &mut unreported);
        keys.append(&mut scope.fact_keys);
        // Proposal 060 §4 — a goal in a scope says which rules it calls, as any goal does.
        let chosen = choose_rules_of_goals(kb, site, &scope, &cited, frame, rigids, disagreements);
        let none = no_rule_of_goals(kb, &cited, &misfits, &chosen);
        keys.extend(chosen.into_iter().chain(none));
        let back = in_the_clause_variables(kb, typing, &scope);
        let of_scope = types_at_leaves(kb, &scope, cited.iter().map(|c| &c.goal));
        let copies: Vec<(VarId, VarId)> =
            cited.iter().flat_map(|c| copies_of_own_params(kb, c.functor, &c.at_the_clause_instance)).collect();
        let own = open_copies_at_own(kb, &scope.subst, &copies);
        leaf_types.extend(of_scope.into_iter().map(|(leaf, ty)| {
            let ty = walk_type_deep_value(kb, &own, &ty);
            (leaf, walk_type_deep_value(kb, &back, &ty))
        }));
        for mut written in settle_goal_column_types(kb, site, &scope, &cited, rigids) {
            if !back.is_empty() {
                let renamed = walk_type_deep_value(kb, &back, &Value::term(written.columns));
                written.columns = crate::kb::node_occurrence::value_to_term(kb, &renamed)
                    .expect("a goal's column types are a term, and renaming a variable keeps it one");
            }
            column_types.push(written);
        }
        settled.extend(scope.settled_values(kb));
        read.push(scope);
    }
    (keys, column_types, leaf_types)
}

/// Each variable of `goals` at the type `typing` gives it, by its node.
pub(super) type LeafTypes = Vec<(Rc<NodeOccurrence>, Value)>;

fn types_at_leaves<'a>(
    kb: &mut KnowledgeBase,
    typing: &ClauseConstraints,
    goals: impl Iterator<Item = &'a Rc<NodeOccurrence>>,
) -> LeafTypes {
    let mut leaves: Vec<(u32, Rc<NodeOccurrence>)> = Vec::new();
    for goal in goals {
        for_each_var_leaf(goal, &mut |_, leaf| leaves.extend(leaf.var_key(kb).map(|d| (d, Rc::clone(leaf)))));
    }
    leaves
        .into_iter()
        .filter_map(|(d, leaf)| {
            let ty = typing.var_types.get(&d)?.clone();
            Some((leaf, walk_type_deep_value(kb, &typing.subst, &ty)))
        })
        .collect()
}

/// 077 S3.5d — A SCOPE'S COLUMN TYPES NAME THE CLAUSE'S OWN VARIABLES. A scope is read on a copy
/// of the clause's typing ([`settle_scoped_goals`]), and meeting a goal's columns there may bind
/// a flexible type variable of the clause to a fresh one of the goal's: `memU`'s `?e`, met in a
/// branch with its own recursion's columns, came out as the recursion's copy of it. The routing
/// knows a variable of the caller's only by the stamps the clause's typing wrote
/// ([`caller_slot_at`]), so the recursion was routed nothing, where the same goal committed
/// passes the clause's read. The answer maps each such fresh variable back to the clause's: for
/// each free variable of the clause's typing (`typing`, the clause's committed one) that the
/// scope's reading leaves at another free variable, no variable of the clause's itself, that
/// variable is read as the clause's. A variable the scope fixes, or meets with another of the
/// clause's, is left as the scope has it.
fn in_the_clause_variables(
    kb: &mut KnowledgeBase,
    typing: &ClauseConstraints,
    scope: &ClauseConstraints,
) -> Substitution {
    let mut held: Vec<VarId> = Vec::new();
    let mut seen_held: HashSet<u32> = HashSet::new();
    let types: Vec<Value> = typing.var_types.values().cloned().collect();
    for ty in types {
        let ty = walk_type_deep_value(kb, &typing.subst, &ty);
        crate::kb::node_occurrence::collect_value_type(kb, &ty, &mut held, &mut seen_held);
    }
    let mut back = Substitution::new();
    let mut renamed: HashSet<u32> = HashSet::new();
    for &v in &held {
        let at = walk_type_deep_value(kb, &scope.subst, &Value::Var(Var::Global(v)));
        let ViewHead::Var(Var::Global(w)) = at.head(kb) else {
            continue;
        };
        if w == v || seen_held.contains(&w.raw()) || !renamed.insert(w.raw()) {
            continue;
        }
        let clause_var = kb.alloc(Term::Var(Var::Global(v)));
        back.bind_term(kb, w, clause_var);
    }
    back
}

/// 060.1 §8.15 — A QUERY'S TYPED VARIABLE FIXES THE COLUMNS IT IS AT, as a typed argument does
/// (`tagV(?x: Wrap[T = Int64])`): its type is read into `copy`, the typing its goals are held to
/// §9 on ([`refuse_unfixed_relation_goals`]), and nowhere else — the map the query's variables
/// are stamped from is the goals' types alone, which [`refuse_misfitting_typed_variables`] holds
/// the written type to. A variable typed at the query's top level only: one typed in a negand or
/// a branch of `|` is typed there alone, and a goal there is no goal the query commits to.
fn seed_typed_query_variables(kb: &mut KnowledgeBase, goals: &[Rc<NodeOccurrence>], copy: &mut ClauseConstraints) {
    let mut top_level = Vec::new();
    for goal in goals {
        conjuncts(kb, goal, &mut top_level);
    }
    for goal in &top_level {
        let Some((var, bound, _)) = typed_query_variable_of(kb, goal) else {
            continue;
        };
        let bound = open_type_placeholders(kb, &bound);
        let mut trial = copy.trial();
        if constrain_var_at(kb, &mut trial, var.raw(), &bound) {
            copy.commit(trial);
        }
    }
}

/// The clause's variables, by De Bruijn slot, as its typing reads a type that names them — a
/// head's bound, a goal's receiver bracket: the enclosing sort's parameter its own canonical
/// variable, any other fresh for this typing. Empty for a query, whose variables are no frame.
pub(super) fn clause_type_frame(kb: &mut KnowledgeBase, site: ClauseSite<'_>) -> Vec<VarId> {
    let ClauseSite::Rule { rid, head } = site else {
        return Vec::new();
    };
    let globals: Vec<VarId> = kb.rule_globals(rid).to_vec();
    let mut frame: Vec<VarId> = globals
        .iter()
        .rev()
        .map(|&v| {
            if kb.is_canonical_type_param_var(v) {
                v
            } else {
                kb.fresh_var(v.name())
            }
        })
        .collect();
    // 060.1 §9 item 2 — a type parameter the clause declares is at its relation's one variable
    // for it ([`relation_type_param_var`]), in every clause: the relation's columns then hold it
    // as one variable, which a goal's bracket binds.
    if let Some(relation) = kb.head_functor(head) {
        for (name, d) in kb.rule_type_params(rid).to_vec() {
            if let (Some(var), Some(slot)) = (relation_type_param_var(kb, relation, name), frame.get_mut(d as usize)) {
                *slot = var;
            }
        }
    }
    frame
}

/// 060.1 §9 item 3 — THE VARIABLES OF A RULE HEAD'S BOUNDS ARE QUANTIFIED: the clause holds at
/// every type they stand for, so its body may not fix one, as it may not fix a type parameter
/// the clause declares (item 2). Each by its De Bruijn slot, with the spelling a message names
/// it by: a written `?t` as written; a slot left unwritten, or written `?` at a sort's
/// parameter, by the way to it from its column through sorts' parameters — `x.T` at the top
/// level of column `x`'s type, `x.T.T` below that — and `?T` where the way passes anything else
/// ([`MintedParam::RuleSlot`]).
///
/// Not a `?` written anywhere else — the column's whole type, a tuple's component —, which
/// writes no type, as an operation's `x: ?` writes none ([`MintedParam::RuleOpen`]). Not a head
/// column's variable, which is a value; not an enclosing sort's parameter or a type parameter
/// the clause declares, rigid already; not a refused annotation's stand-in
/// ([`MintedParam::Refused`]), nor an introducer WI-582 refused on an equation or a `===` law
/// ([`KnowledgeBase::is_refused_introducer`]): that refusal is the clause's one report. One a
/// guard names is quantified too — its carrier, or a type its spec's members are at
/// (`Tagger[C = A, Out = ?e]`'s `?e`): the guard's requirement fixes it at each citation, and the
/// body holds at whatever it fixes, as an operation's body holds at the type parameter its
/// `requires` names (user, 2026-12-05).
///
/// AN EQUATION'S AND A `===` HEAD'S TOO, in its condition, where the variable the bound types
/// holds a value the caller passes (user, 2026-12-05: "if it is variable, which hold type of value
/// from caller, than yes, it should be the same as type-parameter"). The caller passes an
/// equation's left side, the call it rewrites, and both sides of a `===` or `!==` head, the goal
/// it answers. Over `rule nz(?b) :- neq(?b, 0)`, `rule mul_div: div(mul(?a, ?b: ?t), ?b) = ?a :-
/// EuclideanDomain[T = ?t], nz(?b)` is refused, as `div[A](mul(?a, ?b: A), ?b) = …` is; it
/// loaded, and held at `Int64` alone. A variable only on an equation's right side is its
/// condition's: its bound's variables are not quantified, and the condition may fix them.
///
/// None of a constraint's goals clause, which nothing cites: its variables' written types check
/// what its goals find.
fn quantified_bound_vars(kb: &mut KnowledgeBase, rid: RuleId) -> HashMap<u32, String> {
    let mut out = HashMap::new();
    if kb.rule_clause_kind(rid) != crate::kb::ClauseKind::Rule {
        return out;
    }
    let bounds = kb.rule_type_bounds(rid).to_vec();
    if bounds.is_empty() {
        return out;
    }
    let head = kb.rule_head_value(rid).clone();
    let head = crate::kb::node_occurrence::value_to_term(kb, &head).expect("a bounded rule's head has a term");
    let columns = debruijn_vars(kb, head);
    let from_caller: Vec<u32> = if is_equation(kb, rid) {
        let Term::Fn { pos_args, .. } = kb.get_term(head) else {
            unreachable!("an equation's head holds its two sides")
        };
        debruijn_vars(kb, pos_args[0])
    } else {
        columns.clone()
    };
    let mut in_bounds: Vec<u32> = Vec::new();
    for (typed, bound) in &bounds {
        if !from_caller.contains(typed) {
            continue;
        }
        let t = crate::kb::node_occurrence::value_to_term(kb, bound)
            .expect("a rule head's bound is a type, which has a term");
        add_debruijn_vars(kb, t, &mut in_bounds);
    }
    let declared: Vec<u32> = kb.rule_type_params(rid).iter().map(|&(_, d)| d).collect();
    let globals = kb.rule_globals(rid);
    for d in in_bounds {
        let Some(v) = globals.len().checked_sub(1 + d as usize).map(|p| globals[p]) else {
            continue;
        };
        if columns.contains(&d)
            || declared.contains(&d)
            || kb.is_canonical_type_param_var(v)
            || kb.is_refused_introducer(v)
        {
            continue;
        }
        let short = |slot: Symbol| short_name_of(kb.local_name_of(slot)).to_owned();
        let spelling = match kb.minted_param(v.name()) {
            None => format!("?{}", kb.local_name_of(v.name())),
            Some(MintedParam::RuleSlot { path: Some(path), slot }) => {
                format!("{}.{}", kb.local_name_of(path), short(slot))
            }
            Some(MintedParam::RuleSlot { path: None, slot }) => format!("?{}", short(slot)),
            // A `?` at no sort's parameter, a refused annotation's stand-in, and a name minted
            // for another reading.
            Some(_) => continue,
        };
        out.insert(d, spelling);
    }
    out
}

/// Whether `rid`'s head is of the equality family: an equation (`<=>`, a guarded `=`) or a
/// `===` / `!==` head.
fn has_equality_family_head(kb: &mut KnowledgeBase, rid: RuleId) -> bool {
    is_equation(kb, rid)
        || kb
            .rule_head_value(rid)
            .head(kb)
            .functor_sym()
            .is_some_and(|f| kb.is_equality_family_connective(f))
}

/// The name a refusal of clause `rid`'s head types is reported under — a type parameter its body
/// fixes, a bound that does not fit: `own`, its relation's, and for an equation or a `===` head
/// its subject, the operation its left side applies (`div.A` for `rule mul_div: div[A](…) = ?a :-
/// …`, `div.b` where `?b`'s bound does not fit). The head's functor is the connective (`eq.A`),
/// which names nothing the author wrote. A left side that applies nothing (`?x === ?y`) keeps
/// `own`. A refusal in the body names the clause as before ([`ClauseSite::name`]).
pub(super) fn reported_owner(kb: &mut KnowledgeBase, rid: RuleId, own: Option<Symbol>) -> Option<Symbol> {
    if has_equality_family_head(kb, rid) {
        crate::kb::simp_rewrite::stored_lhs_functor(kb, rid).or(own)
    } else {
        own
    }
}

/// `columns`, a goal's, as the clause holds what a receiver bracket wrote there in its own terms
/// (`Box[T = T].held(?b)`): a variable of the clause the bracket names is read through its
/// `frame` — the enclosing sort's parameter, which the body stores as the clause's variable, is
/// its own canonical variable —, and that parameter at the rigid the clause's head bounds read it
/// at (`rigids`, [`settle_head_bounds`]): it is one type in the clause, its own, and met as its
/// variable a bound's rigid took it for a parameter the body fixes ("expected `T`, got `?`").
fn in_the_clause_terms(
    kb: &mut KnowledgeBase,
    frame: &[VarId],
    rigids: &[(VarId, VarId)],
    columns: Vec<(SlotKey, ColumnType)>,
) -> Vec<(SlotKey, ColumnType)> {
    let rigidify = rigid_parameters(kb, rigids);
    let read = |kb: &mut KnowledgeBase, ty: &Value| {
        let opened = if frame.is_empty() {
            ty.clone()
        } else {
            crate::kb::node_occurrence::open_value_type(kb, ty, frame).0
        };
        walk_type_deep_value(kb, &rigidify, &opened)
    };
    columns
        .into_iter()
        .map(|(slot, ty)| {
            let ty = match ty {
                ColumnType::Of(ty) => ColumnType::Of(read(kb, &ty)),
                ColumnType::Some => ColumnType::Some,
            };
            (slot, ty)
        })
        .collect()
}

/// The parameters `unwritten` of a goal on `functor` that stand at the citing clause's own
/// instance: those of a relation of the clause's own sort, or of a sort its sort is declared in,
/// as an operation's sibling call stands at its caller's ([`place_sibling_call_at_callers_instance`]).
/// `held(?b)` in `sort Box[T]` is `held` at the clause's `T`. None for another goal, nor a
/// query's.
pub(super) fn at_the_clause_instance(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    functor: Symbol,
    unwritten: Vec<VarId>,
) -> Vec<VarId> {
    let ClauseSite::Rule { rid, .. } = site else {
        return Vec::new();
    };
    let Some(owner) = impl_parent_sort_of_op(kb, functor) else {
        return Vec::new();
    };
    let mut sort = Some(kb.rule_domain(rid)).filter(|d| kb.has_kind(*d, crate::intern::SymbolKind::Sort));
    while let Some(s) = sort {
        if same_sort_canonical(kb, s, owner) {
            return unwritten;
        }
        sort = impl_parent_sort_of_op(kb, s);
    }
    Vec::new()
}

/// Of `copies`, a goal's on `functor` that stand at the clause's instance
/// ([`at_the_clause_instance`]), each with the parameter of the relation's sort it is a copy of:
/// `?w` of `rule counted(1) :- dom(?w)` in `sort Pair[T]`, over `rule dom(?w: Wrap[T])`, is a
/// `Wrap[T]` at the `T` of `counted`.
fn copies_of_own_params(kb: &mut KnowledgeBase, functor: Symbol, copies: &[VarId]) -> Vec<(VarId, VarId)> {
    let Some(owner) = impl_parent_sort_of_op(kb, functor).filter(|_| !copies.is_empty()) else {
        return Vec::new();
    };
    let params: Vec<(Symbol, VarId)> = sort_type_params_as_pairs(kb, owner)
        .iter()
        .filter_map(|(param, var)| match kb.get_term(*var) {
            Term::Var(Var::Global(canonical)) => Some((*param, *canonical)),
            _ => None,
        })
        .collect();
    copies
        .iter()
        .filter_map(|copy| {
            let (_, own) = params.iter().find(|(param, own)| own.name() == copy.name() || *param == copy.name())?;
            Some((*copy, *own))
        })
        .collect()
}

/// `at_own` as `subst` leaves its variables: each that is open, at its parameter.
pub(super) fn open_copies_at_own(kb: &mut KnowledgeBase, subst: &Substitution, at_own: &[(VarId, VarId)]) -> Substitution {
    let mut open = Substitution::new();
    for (copy, own) in at_own {
        if let ViewHead::Var(Var::Global(v)) = walk_type_deep_value(kb, subst, &Value::Var(Var::Global(*copy))).head(kb) {
            if v != *own && open.resolve_as_value(v).is_none() && !kb.is_canonical_type_param_var(v) {
                open.bind_value(kb, v, Value::Var(Var::Global(*own)));
            }
        }
    }
    open
}

/// 060.1 §9 item 2 — A GOAL ON ANOTHER RELATION OF THE CLAUSE'S OWN CYCLE is held to what any goal
/// is, once the cycle's columns are read: while they are, such a goal reads nothing
/// ([`rule_goal_columns_at`]), and its relation's columns are those each clause reads with the
/// cycle's goals reading nothing ([`same_rule_goal_cycle`]) — what a goal from outside the cycle
/// reads. Read on a copy of the clause's typing, as a query's goals are: the clause's types stay
/// as the cycle's reading made them. Not while the clause's own relation's columns are being read,
/// whose reading reports nothing.
///
/// The types each goal the copy cites puts its columns at (077 S3.5b, [`settle_goal_column_types`]),
/// read on the copy as the goals are.
fn refuse_unfixed_cycle_goals(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    cycle_goals: Vec<(Symbol, Rc<NodeOccurrence>)>,
    frame: &[VarId],
    rigids: &[(VarId, VarId)],
    disagreements: &mut Vec<ClauseDisagreement>,
    // 077 S3b.6b++ — where the copy's nullary names read as their function values go
    // ([`ClauseConstraints::settled_values`]).
    settled: &mut Vec<SettledValue>,
) -> (Vec<GoalColumnTypes>, Vec<FactGoalKey>) {
    let own = site.own(kb);
    if cycle_goals.is_empty() || own.is_some_and(|f| kb.rule_goal_columns_in_flight.borrow().contains(&f)) {
        return (Vec::new(), Vec::new());
    }
    let mut copy = st.trial();
    let mut cited: Vec<CitedGoal> = Vec::new();
    for (functor, goal) in cycle_goals {
        let Some(GoalColumns {
            columns,
            unwritten_params,
            declared,
        }) = rule_goal_columns_at_goal(kb, functor, &goal, st.columns_of)
        else {
            continue;
        };
        let columns = in_the_clause_terms(kb, frame, rigids, columns);
        let mut trial = copy.trial();
        match constrain_goal_at_columns(kb, &mut trial, functor, &goal, &columns) {
            Ok(()) => {
                copy.commit(trial);
                cited.push(CitedGoal {
                    functor,
                    goal,
                    columns,
                    at_the_clause_instance: at_the_clause_instance(kb, site, functor, unwritten_params),
                    declared,
                });
            }
            // A goal of the clause's own cycle is held to its columns as any goal is, once they
            // are read: the misfit reported as the main pass reports one. MEASURED before this
            // was reported: dropped, so a body fixed its rule's rigid type parameter through a
            // goal of its cycle (`ping[T](?x: Wrap[T = T]) :- pongS(?x)`, `pongS` at `String` and
            // calling `ping` back) and loaded, as `ping(?x: Wrap[T = Int64])` beside the same
            // `pongS` loaded before §9, where either clause without the cycle is refused.
            Err((label, arg, column)) => {
                let fixed = fits_once_parameters_vary(kb, &copy, rigids, |kb, varying| {
                    constrain_goal_at_columns(kb, varying, functor, &goal, &columns).is_ok()
                });
                let span = Some(arg.span);
                disagreements.push(match fixed {
                    Some(fixed) => {
                        let owner = site.parameter_owner(kb);
                        fixed.disagreement(kb, owner, span)
                    }
                    None => value_misfit(
                        kb,
                        &copy,
                        &arg,
                        TypeErrorContext::RuleColumn {
                            relation: functor,
                            column: label,
                        },
                        &trial.subst,
                        &column,
                    ),
                });
            }
        }
    }
    // What a cycle goal's late positions do not fit — a lambda its column does not take — is
    // the clause's misfit, as the main pass's is for any other goal. MEASURED before this was
    // reported: `viaA(?r) :- ceA(lambda () -> "x", ?r)` over a cycle whose goal hands
    // `lambda () -> 1` to a `-> String` operation loaded and answered `?r = 1`.
    let mut misfits = settle_copied_positions(kb, site, &mut copy, rigids);
    misfits.retain(|d| matches!(d.context, TypeErrorContext::RuleColumn { .. }));
    disagreements.extend(misfits);
    // 077 S3.5e — at what each callee's guards say there.
    disagreements.extend(meet_guard_elements(kb, &mut copy, &cited));
    refuse_unfixed_relation_goals(kb, site, &copy, &cited, disagreements);
    let chosen = choose_rules_of_goals(kb, site, &copy, &cited, frame, rigids, disagreements);
    settled.extend(copy.settled_values(kb));
    (settle_goal_column_types(kb, site, &copy, &cited, rigids), chosen)
}

/// The positions [`constrain_goal_at_columns`] left on `st` — a call's result, a dot's, a
/// lambda's, in a goal's argument — read as [`settle_late_positions`] reads them, on a copy of a
/// query's typing or of a clause's ([`refuse_unfixed_relation_goals`]). Answers what does not
/// fit: a lambda a relation's column does not take, a call's result its place does not take.
///
/// A query keeps every misfit, as a rule body's goal reports it (077 S3.5c item 6: a query is
/// typed as a rule body is). MEASURED before: `intList([idS("a")])` over `rule intList(?x:
/// List[T = Int64]) :- true` answered nothing, where its clause twin was refused, "type mismatch
/// in idS.return (op-return): expected String, got Int64"; only a column's misfit was kept, as
/// a query's late positions said nothing before §9. A cycle goal's copy keeps its column misfits
/// alone ([`refuse_unfixed_cycle_goals`]).
pub(super) fn settle_copied_positions(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &mut ClauseConstraints,
    rigids: &[(VarId, VarId)],
) -> Vec<ClauseDisagreement> {
    let waiting: Vec<LatePosition> = std::mem::take(&mut st.late)
        .into_iter()
        .filter(|late| {
            matches!(
                late,
                LatePosition::CallResult { .. }
                    | LatePosition::ResultColumn { .. }
                    | LatePosition::DotResult { .. }
                    | LatePosition::LambdaArg { .. }
                    | LatePosition::LambdaValue { .. }
                    | LatePosition::Element { .. }
            )
        })
        .collect();
    let mut found = Vec::new();
    settle_in_rounds(kb, site, st, waiting, rigids, &mut found);
    found
}

/// Read `waiting` in rounds, each reading what the last one made readable
/// ([`settle_typed_position`]), until a round reads nothing; then once more, as the last round,
/// and on again from what that made readable. In that last round an option at an `Option[T = E]`
/// slot whose `E` nothing has fixed is read after the rest, and the deepest in options first:
/// only it can say that the slot holds options. `bk(v: opt(1), w: optopt(1))`, both an `Option[T =
/// E]`, was refused at `w`, `v` read first having fixed `E` to a `String` (MEASURED,
/// WI-20261227-0H77H).
fn settle_in_rounds(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &mut ClauseConstraints,
    waiting: Vec<LatePosition>,
    rigids: &[(VarId, VarId)],
    disagreements: &mut Vec<ClauseDisagreement>,
) {
    let mut waiting: Vec<_> = waiting
        .into_iter()
        .map(|late| (Settling::Waits, late))
        .collect();
    loop {
        loop {
            let before = waiting.len();
            for (_, late) in std::mem::take(&mut waiting) {
                match settle_typed_position(kb, site, st, &late, rigids, false, disagreements) {
                    Settling::Read => {}
                    waits => waiting.push((waits, late)),
                }
            }
            if waiting.is_empty() || waiting.len() == before {
                break;
            }
        }
        let before = waiting.len();
        waiting.sort_by_key(|(waits, _)| match waits {
            Settling::WaitsAsOption(depth) => (true, std::cmp::Reverse(*depth)),
            _ => (false, std::cmp::Reverse(0)),
        });
        for (_, late) in std::mem::take(&mut waiting) {
            match settle_typed_position(kb, site, st, &late, rigids, true, disagreements) {
                Settling::Read => {}
                waits => waiting.push((waits, late)),
            }
        }
        if waiting.is_empty() || waiting.len() == before {
            return;
        }
    }
}

/// [`LatePosition::ConstructedValue`]: `var` is of `construction`'s type where its other
/// positions are at a type that one conforms to and does not unify with — a spec its sort
/// provides. Where the two unify, or neither fits the other, the walk has said all there is,
/// and the call that holds a misfit reports it.
fn narrow_to_construction(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    construction: &Rc<NodeOccurrence>,
    var: u32,
) {
    let Some(existing) = st.var_types.get(&var).cloned() else {
        return;
    };
    let ty = argument_type(kb, st, construction);
    if !instance_is_concrete(kb, &ty) {
        return;
    }
    let existing = walk_type_deep_value(kb, &st.subst, &existing);
    if unify_types(kb, &mut st.subst.clone(), &existing, &ty) {
        // What the construction writes and the variable's other positions leave unwritten
        // (`?b <=> box(v: red())` handed to a column `Box`) is the variable's, as for a call
        // ([`with_written_bindings`]).
        if let Some(written) = with_written_bindings(kb, &existing, &ty) {
            st.var_types.insert(var, written);
        }
        return;
    }
    let context = TypeErrorContext::rule(kb.intern("clause"), RuleField::Body);
    let conforms = matches!(
        validate_arg_against_param(kb, &mut st.subst.clone(), &ty, &existing, None, context, None),
        ArgValidation::Ok
    );
    if conforms {
        st.param_backed.remove(&var);
        st.var_types.insert(var, ty);
    }
}

/// Proposal 073 §2 — does a value of type `ty` fit a slot of type `position` that is a sort
/// with abstract values, as a provider's value does: `Mk.mkCar()`, a `Car`, at a column of `Sp`
/// is an `Sp` there, as it is at an operation's parameter of that type.
pub(super) fn provides_the_slot(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    ty: &Value,
    position: &Value,
) -> bool {
    let position = walk_type_deep_value(kb, subst, position);
    if abstract_carrier_of(kb, &position).is_none() {
        return false;
    }
    let context = TypeErrorContext::rule(kb.intern("clause"), RuleField::Body);
    matches!(
        validate_arg_against_param(kb, &mut subst.clone(), ty, &position, None, context, None),
        ArgValidation::Ok
    )
}

/// What [`settle_typed_position`] made of a late position.
enum Settling {
    Read,
    /// Its type cannot be read yet.
    Waits,
    /// Its value may be its `Option` slot's own or the payload, as the clause has yet to say; an
    /// option of this depth ([`option_depth`]), 0 where its type is open.
    WaitsAsOption(usize),
}

/// Read one late position that types a slot by a type ([`LatePosition::CallResult`],
/// [`LatePosition::ResultColumn`], [`LatePosition::DotResult`]), or say that it waits where that
/// type cannot be read yet ([`settle_late_positions`]). `last` is the round after the others
/// stopped reading anything, where what waits on something no round types reads what it can
/// without it.
fn settle_typed_position(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &mut ClauseConstraints,
    late: &LatePosition,
    rigids: &[(VarId, VarId)],
    last: bool,
    disagreements: &mut Vec<ClauseDisagreement>,
) -> Settling {
    let coerces = matches!(
        late,
        LatePosition::CallResult { coerces: true, .. }
            | LatePosition::DotResult { coerces: true, .. }
    );
    let (slot, ty, context, at) = match late {
        LatePosition::CallResult {
            position,
            coerces: _,
            result,
            at,
            call,
        } => {
            let ty = if holds_a_lambda(call) {
                // Typed whole, at what the slot says of a payload the call is given.
                let slot = walk_type_deep_value(kb, &st.subst, position);
                let expected = option_payload_hint(kb, call, &slot);
                type_in_the_clause(kb, site.domain(kb), st, call, expected)
            } else {
                computed_result_type(kb, site.domain(kb), st, result, *at)
            };
            let Some(ty) = ty else {
                return Settling::Waits;
            };
            let context = TypeErrorContext::OperationReturn {
                op_name: result.op,
                surface: None,
            };
            (SlotOf::Type(position), ty, context, *at)
        }
        LatePosition::ResultColumn { arg, result, goal } => {
            // 060.1 §8.21 (WI-20261127-DAPCN S2) — a call holding a lambda is typed whole, as an
            // operation body types it: `Error.reify(lambda () -> KB.loaded(…), ?r)` is a
            // `Result[T = KB, E = LoadFailed]`, its error type the join of what the body raises.
            // Read at its declared result alone it was a `Result[T = ?X, E = ?T1]`, and a goal
            // `loads(?r)` with a `?r` of its own left both open. A call the operation typer does
            // not type whole — it refuses it, where the dispatch walk reports that — is read at
            // its declared result, as before.
            // A whole typing holding an unknown of its own — the open component of a joined error,
            // `(a: ?)` — is no type of the clause's ([`opened_for_the_clause`]), and the call is
            // read at its declared result.
            //
            // NOT TYPED WHOLE YET IS NOT "NOT TYPED WHOLE": the call may read a receiver the
            // clause types in a later round (`Error.reify(lambda () -> mayBoom(?p.v), ?r)`
            // written before `?p <=> ?w.inner`), so it waits for it as a call's result does
            // ([`LatePosition::CallResult`]), and is read at its declared result in the last
            // round alone. Read there at once, the clause's signature depended on the order of
            // its goals — the call before the dot left `Result`'s `E` open, and was refused.
            let lambda = holds_a_lambda(goal);
            let whole = lambda
                .then(|| call_of_goal(goal))
                .flatten()
                .and_then(|call| dot_value_type(kb, site.domain(kb), st, &call))
                .and_then(|ty| opened_for_the_clause(kb, &ty, rigids));
            let ty = match whole {
                Some(ty) => ty,
                None if lambda && !last => return Settling::Waits,
                None => match computed_result_type(kb, site.domain(kb), st, result, arg.span) {
                    Some(ty) => ty,
                    None => return Settling::Waits,
                },
            };
            let context = TypeErrorContext::OperationReturn {
                op_name: result.op,
                surface: None,
            };
            (SlotOf::Arg(arg), ty, context, arg.span)
        }
        LatePosition::LambdaArg { lambda, position, at } => {
            // An operation named without parentheses is typed off its signature at the
            // position ([`operation_reference_type`]).
            let ty = match operation_named_without_parentheses(kb, lambda) {
                Some(op) => {
                    let position = walk_type_deep_value(kb, &st.subst, position);
                    operation_reference_type(kb, op, lambda, Some(&position))
                }
                None => lambda_value_type(kb, site.domain(kb), st, lambda),
            };
            let Some(ty) = ty else {
                return Settling::Waits;
            };
            let payload = match at {
                LambdaAt::OptionValue => some_payload_slot(kb, &st.subst, position, &ty),
                _ => None,
            };
            let position = payload.as_ref().unwrap_or(position);
            // A lambda whose type holds an unknown of the operation typer's own says nothing here
            // ([`opened_for_the_clause`]).
            if let Some(ty) = opened_for_the_clause(kb, &ty, rigids) {
                let name = site.name(kb);
                settle_lambda_arg(kb, st, lambda, position, &ty, *at, name, disagreements);
            }
            return Settling::Read;
        }
        LatePosition::LambdaValue { lambda, other } => {
            // A side that is an operation's name is typed off its signature
            // ([`operation_reference_type`]); one that holds one, by the operation typer, which
            // lifts it at the position it fills there.
            let got = match operation_named_without_parentheses(kb, lambda) {
                Some(op) => operation_reference_type(kb, op, lambda, None),
                None => dot_value_type(kb, site.domain(kb), st, lambda),
            };
            let Some(ty) = got else {
                return Settling::Waits;
            };
            let context = TypeErrorContext::rule(site.name(kb), RuleField::Body);
            (SlotOf::Arg(other), ty, context, lambda.span)
        }
        LatePosition::DotResult {
            dot,
            position,
            coerces: _,
        } => {
            let Some(ty) = dot_value_type(kb, site.domain(kb), st, dot) else {
                return Settling::Waits;
            };
            let Some(Expr::DotApply { name, .. }) = dot.as_expr() else {
                unreachable!("a dot's value is read off a dot");
            };
            let context = TypeErrorContext::DotProjection { member: *name };
            (SlotOf::Type(position), ty, context, dot.span)
        }
        LatePosition::Element { binder, collection } => {
            let of = argument_type(kb, st, collection);
            let Some(ty) = quantified_element_type(kb, &of) else {
                return Settling::Waits;
            };
            let context = TypeErrorContext::rule(site.name(kb), RuleField::Body);
            (SlotOf::Arg(binder), ty, context, binder.span)
        }
        LatePosition::RuleGoal { .. } => unreachable!("a rule goal is read by its columns"),
        LatePosition::CheckArg { .. } => unreachable!("a check's value is read at its parameter"),
        LatePosition::EqualitySides { .. } => {
            unreachable!("a `<=>` / `===` goal's sides are read after every other position")
        }
        LatePosition::ConstructedValue { .. }
        | LatePosition::CalledValue { .. }
        | LatePosition::CalledPattern { .. } => {
            unreachable!("a variable's value is read after every other position")
        }
    };
    // WI-20261227-0H77H — a value that is the payload of its `Option[T]` slot
    // ([`some_payload_slot`]) meets it at `T` (kernel-language §4.4), as an operation body's
    // argument does; the dispatch walk writes the `some(…)` ([`dispatch_calls_in_occ`]). One that
    // does not fit is reported against the slot as declared, and so is one at a relation's column,
    // where nothing is wrapped: `noted(txt(1))` over `rule noted(?o: Option[T = String])` is
    // refused, as `noted("x")` is. MEASURED before: the
    // goal `item(txt(1), id: 1)` over `note: Option[T = String]` was refused, "expected String,
    // got Option[T = String]", where `item(id: ?i, note: txt(1))` in an operation body is
    // `some(txt(1))`.
    //
    // ONE WHOSE TYPE IS STILL OPEN WAITS for what the clause says of it later, of the calls it
    // holds first of all: met at once, `same(txt(1))` was the slot's `Option`, and `txt(1)` in it
    // was refused for giving a `String`. Left open to the end it is the slot's, as a variable is.
    // But a call that can give no `Option` ([`payload_of_no_option`]) is the payload now.
    let payload = match slot {
        SlotOf::Type(position) if coerces => {
            let undecided = payload_is_undecided(kb, &st.subst, position, &ty);
            let no_option = match late {
                LatePosition::CallResult { call, .. } if undecided => {
                    payload_of_no_option(kb, &st.subst, position, call)
                }
                _ => None,
            };
            let waits = undecided || slot_may_hold_options(kb, &st.subst, position, &ty);
            if no_option.is_none() && !last && waits {
                return Settling::WaitsAsOption(option_depth(kb, &st.subst, &ty));
            }
            no_option.or_else(|| some_payload_slot(kb, &st.subst, position, &ty))
        }
        _ => None,
    };
    let written = slot;
    let slot = match &payload {
        Some(payload) => SlotOf::Type(payload),
        None => written,
    };
    let mut trial = st.trial();
    let fits = match slot {
        SlotOf::Type(position) if says_nothing_of_a_value(kb, position) => true,
        SlotOf::Type(position) => {
            let mut attempt = trial.subst.clone();
            if unify_types(kb, &mut attempt, position, &ty) {
                trial.subst = attempt;
                true
            } else {
                provides_the_slot(kb, &trial.subst, &ty, position)
            }
        }
        SlotOf::Arg(arg) => constrain_occurrence_at(kb, &mut trial, arg, &ty),
    };
    if fits {
        st.commit(trial);
        let value = match late {
            LatePosition::CallResult { call: value, .. }
            | LatePosition::DotResult { dot: value, .. } => Some(value),
            _ => None,
        };
        if let (Some(position), Some(value)) = (&payload, value) {
            st.settled.push(SettledValue {
                occ: Rc::clone(value),
                reading: SettledAs::OptionPayload,
                position: position.clone(),
            });
        }
    } else {
        let fixed = fits_once_parameters_vary(kb, st, rigids, |kb, varying| match slot {
            SlotOf::Type(position) => {
                let position = unrigidify_clause_types(kb, rigids, position);
                let ty = unrigidify_clause_types(kb, rigids, &ty);
                unify_types(kb, &mut varying.subst, &position, &ty)
            }
            SlotOf::Arg(arg) => {
                let ty = unrigidify_clause_types(kb, rigids, &ty);
                constrain_occurrence_at(kb, varying, arg, &ty)
            }
        });
        disagreements.push(match fixed {
            Some(fixed) => {
                let owner = site.parameter_owner(kb);
                fixed.disagreement(kb, owner, Some(at))
            }
            None => {
                // The call's result, or the dot's value, against what the clause says of the
                // slot it fills — its declared type, or the argument the result is — as an
                // operation's return is read against what its body gives.
                let has = match written {
                    SlotOf::Type(position) => position.clone(),
                    SlotOf::Arg(arg) => argument_type(kb, st, arg),
                };
                ClauseDisagreement {
                    span: Some(at),
                    context,
                    misfit: Misfit::types(kb, &st.subst, &ty, &has),
                }
            }
        });
    }
    Settling::Read
}

/// `ty`, a type the operation typer gave a call or a lambda of the clause ([`dot_value_type`]),
/// as the clause can hold it: each placeholder that typing left for an unknown (the result of
/// `[]`'s element, any type) a fresh variable of the clause's. `None` where the typing holds an
/// unknown of its own — a skolem it minted, the open component of a joined error (`Result[E =
/// (a: ?), …]` of a body raising `(a: Int64, b: String)` or `(a: String)`): no variable of the
/// clause stands for it, a later typing of the same call mints another, and held as written the
/// clause was refused for two unknowns it never wrote. The clause's own rigids, its sort's
/// parameters (`rigids`), are its own.
fn opened_for_the_clause(kb: &mut KnowledgeBase, ty: &Value, rigids: &[(VarId, VarId)]) -> Option<Value> {
    let foreign = std::cell::Cell::new(false);
    let mark = |kb: &mut KnowledgeBase, v: &Value| -> Option<Value> {
        if let ViewHead::Var(Var::Rigid(r)) = v.head(kb) {
            if !rigids.iter().any(|(own, _)| *own == r) {
                foreign.set(true);
            }
        }
        None
    };
    rewrite_type_leaves(kb, ty, &mark);
    (!foreign.get()).then(|| open_type_placeholders(kb, ty))
}

/// The call a goal `f(a₁…aₙ, ?r)` writes, its result column dropped: `f(a₁…aₙ)`, as the dispatch
/// walk reads it (`rewritten_functional_goal`). `None` for a goal that is no positional
/// application.
fn call_of_goal(goal: &Rc<NodeOccurrence>) -> Option<Rc<NodeOccurrence>> {
    let Some(Expr::Apply {
        functor,
        pos_args,
        named_args,
        type_args,
        recv_type,
    }) = goal.as_expr()
    else {
        return None;
    };
    let (_, args) = pos_args.split_last()?;
    Some(goal.rebuilt_expr(Expr::Apply {
        functor: *functor,
        pos_args: args.to_vec(),
        named_args: named_args.clone(),
        type_args: type_args.clone(),
        recv_type: recv_type.clone(),
    }))
}

/// [`LatePosition::LambdaArg`]: `lambda`, of type `ty` as its body types it, met with the
/// `position` it is written at, part by part: its parameters, its result, and — but at an
/// operation's parameter — its row. The position is read as the clause has typed it so far: a
/// collection's element is a variable the goal's column has given its type, and a position
/// still a variable takes the lambda's.
///
/// BY CONFORMANCE, AS AN OPERATION'S ARGUMENT IS CHECKED (060.1 §8.20): the lambda's result
/// fixes the position's where the two unify, and otherwise need only be at a type the position's
/// conforms to (a `List` where a `Stream` is taken); its row is a subset of the position's
/// ([`subtype_effect_rows`]), the position's open tail taking what the lambda raises beyond the
/// labels it lists — none, for a body that performs nothing (060.1 §8.19). `cc(lambda () -> "x",
/// ?r)` over `cc`'s `() -> String @ ?Rho` fixes `Rho` to the empty row; at `() -> String @
/// {Error}` a pure lambda fits, as it fits the operation `cc` calls. Unified, the two were
/// refused — "expected `() -> String @ {Error}`, got `() -> String @ {}`" — where the operation
/// took the lambda.
///
/// A LAMBDA THAT DOES NOT FIT A COLUMN is refused there, as any argument of the goal is
/// ([`constrain_goal_at_columns`]). At a construction's field or a collection's element it is
/// the construction's to judge, and says nothing here.
///
/// AT AN OPERATION'S PARAMETER the row is not read: `Error.reify(lambda () -> KB.loaded(…),
/// ?r)`'s `X` is `KB` (060.1 §8.21), and what the row says of the parameter's `{Error[T1], Rho}`
/// is the call's to read — `T1` is the join of what the body raises, which a meeting of the two
/// rows would take for the first error it met. A lambda that does not fit is the call's check to
/// refuse.
///
/// WHAT THE BODY LEAVES UNKNOWN SAYS NOTHING: a placeholder the operation typer gives an
/// unknown, and a result of `Nothing` — a body that never returns (`lambda () ->
/// Error.raise(?p)`) is at every result type, as `Nothing` is below each, and fixing the
/// position's result to it read `Result[T = Nothing, …]` where the run time checks a value.
fn settle_lambda_arg(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    lambda: &Rc<NodeOccurrence>,
    position: &Value,
    ty: &Value,
    at: LambdaAt,
    // The clause's name, for a misfit at a field or an element.
    name: Symbol,
    disagreements: &mut Vec<ClauseDisagreement>,
) {
    let position = walk_type_deep_value(kb, &st.subst, position);
    if resolved_var(kb, &position).is_some() {
        // A position nothing has typed yet is the lambda's.
        let mut trial = st.trial();
        if unify_types(kb, &mut trial.subst, &position, ty) {
            st.commit(trial);
        }
        return;
    }
    let mut parts = st.trial();
    let fits = match function_parts_at_one_binders(kb, &position, ty) {
        Some(((position_params, position_result, position_row), (params, result, row))) => {
            let returns = !matches!(type_head(kb, &result), TypeHead::Nothing);
            let mut fits = match (&position_params, &params) {
                (Some(p), Some(q)) => unify_arrow_params(kb, &mut parts.subst, p, q),
                _ => true,
            };
            if fits && returns {
                let mut exact = parts.subst.clone();
                fits = if unify_types(kb, &mut exact, &position_result, &result) {
                    parts.subst = exact;
                    true
                } else {
                    types_compatible(kb, &mut parts.subst, &result, &position_result)
                };
            }
            if let (false, Some(p), Some(q)) = (matches!(at, LambdaAt::OperationParameter), position_row, row) {
                let p = callable_row(kb, &position, p);
                let q = callable_row(kb, ty, q);
                fits = fits && subtype_effect_rows(kb, &mut parts.subst, &q, &p);
            }
            fits
        }
        // A function value at a position that is no function type is met with it as any value of
        // its type is (077 S3b.6b++, decided with the user 2026-12-15, "Check at load"):
        // `col3(fi)` and `col3(lambda (x: Int64) -> x)` at `Int64` are refused, where the run time
        // answers nothing. MEASURED before: each loaded, at 6b+ too (the lambda's found by the
        // step's review).
        None => types_compatible(kb, &mut parts.subst, ty, &position),
    };
    if fits {
        st.commit(parts);
    } else if let LambdaAt::Column { relation, column } = at {
        disagreements.push(ClauseDisagreement {
            span: Some(lambda.span),
            context: TypeErrorContext::RuleColumn { relation, column },
            misfit: Misfit::types(kb, &st.subst, &position, ty),
        });
    } else if let LambdaAt::Value | LambdaAt::OptionValue = at {
        // A lambda too (`colL([lambda (x: String) -> 2])` at `List[T = (Int64) -> Int64]`): found
        // by 077 S3b.6b++'s measurements (2026-12-15), where the misfit of a lambda at a field or
        // an element was dropped and the clause loaded, at 6b+ too.
        disagreements.push(ClauseDisagreement {
            span: Some(lambda.span),
            context: TypeErrorContext::Rule { name, field: RuleField::Body },
            misfit: Misfit::types(kb, &st.subst, &position, ty),
        });
    }
}

/// Record a goal's variable arguments when the goal reads nothing — each one's type, or the
/// variable where nothing types it: what such a variable says of a column is what the
/// relation's other clauses say.
fn note_unread_goal(kb: &KnowledgeBase, st: &mut ClauseConstraints, goal: &Rc<NodeOccurrence>) {
    let Some(Expr::Apply {
        pos_args,
        named_args,
        ..
    }) = goal.as_expr()
    else {
        return;
    };
    for arg in pos_args.iter().chain(named_args.iter().map(|(_, a)| a)) {
        let Some(d) = arg.var_key(kb) else {
            continue;
        };
        match st.var_types.get(&d) {
            Some(ty) => st.unread.push(ty.clone()),
            None => {
                st.unread_vars.insert(d);
            }
        }
    }
}

/// Whether a late position that did not fit does once the enclosing sort's parameters the
/// head's bounds name are let vary: then the body fixes the parameter, which is a class of
/// its own. On a copy.
fn fits_once_parameters_vary(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    rigids: &[(VarId, VarId)],
    fits: impl FnOnce(&mut KnowledgeBase, &mut ClauseConstraints) -> bool,
) -> Option<FixedParameter> {
    if rigids.is_empty() {
        return None;
    }
    let mut varying = st.trial();
    let vars: Vec<u32> = varying.var_types.keys().copied().collect();
    for d in vars {
        let ty = walk_type_deep_value(kb, &varying.subst, &varying.var_types[&d]);
        let ty = unrigidify_clause_types(kb, rigids, &ty);
        varying.var_types.insert(d, ty);
    }
    if !fits(kb, &mut varying) {
        return None;
    }
    parameter_fixed(kb, &varying.subst, rigids)
}

/// An enclosing sort's parameter a clause's body fixes, and what it fixes it to
/// ([`fits_once_parameters_vary`]).
struct FixedParameter {
    param: VarId,
    /// What the clause's messages call it: its rigid's name, the spelling of a variable its
    /// bounds quantify (060.1 §9 item 3).
    name: Symbol,
    to: Value,
}

impl FixedParameter {
    /// The load error: the parameter, rigid in the clause, against what the body makes it — an
    /// enclosing sort's, or a type parameter the clause's relation `own` declares (060.1 §9 item 2).
    fn disagreement(
        &self,
        kb: &mut KnowledgeBase,
        own: Option<Symbol>,
        span: Option<crate::span::SourceSpan>,
    ) -> ClauseDisagreement {
        let (context, param_sym) = match kb.type_param_of_canonical_var(self.param) {
            Some(param_sym) => {
                let sort = impl_parent_of_op(kb, param_sym).expect("a sort's parameter has its sort");
                (TypeErrorContext::SortParameter { sort, param: param_sym }, param_sym)
            }
            None => {
                let param_sym = self.name;
                let rule = own.expect(
                    "a rigid that is no sort's parameter is a type parameter its rule declares, or a \
                     variable its head's bounds quantify",
                );
                (TypeErrorContext::RuleTypeParameter { rule, param: param_sym }, param_sym)
            }
        };
        // The parameter by its name: the clause holds at every instance, so it is no type
        // the body may make.
        let param = Value::term(kb.make_name_term_from_sym(param_sym));
        ClauseDisagreement {
            span,
            context,
            misfit: Misfit::Types {
                expected: param,
                actual: parameters_named(kb, &self.to),
                quoted: None,
            },
        }
    }
}

/// The first of the parameters `rigids` stands for that `subst` binds to something other
/// than itself.
fn parameter_fixed(
    kb: &mut KnowledgeBase,
    subst: &Substitution,
    rigids: &[(VarId, VarId)],
) -> Option<FixedParameter> {
    for &(rigid, param) in rigids {
        let id = kb.alloc(Term::Var(Var::Global(param)));
        let to = walk_type_deep_value(kb, subst, &Value::term(id));
        if !matches!(&to, Value::Term { id: t, .. } if *t == id) {
            // What the clause's other positions hold rigid is that parameter too, named so.
            let to = unrigidify_clause_types(kb, rigids, &to);
            let to = rule_parameters_named(kb, rigids, &to);
            return Some(FixedParameter {
                param,
                name: rigid.name(),
                to,
            });
        }
    }
    None
}

/// The type the clause gives `arg`, as a position reads it — a variable's, a literal's sort,
/// a construction's — by typing it at a fresh variable on a copy.
pub(super) fn argument_type(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    arg: &Rc<NodeOccurrence>,
) -> Value {
    let name = kb.intern("t");
    let fresh = kb.fresh_var(name);
    let fresh = Value::term(kb.alloc(Term::Var(Var::Global(fresh))));
    let mut trial = st.trial();
    constrain_occurrence_at(kb, &mut trial, arg, &fresh);
    let found = walk_type_deep_value(kb, &trial.subst, &fresh);
    // A call whose result type leaves a type argument out is of its result type, and says no more.
    let called = arg.as_expr().and_then(clause_call_parts).map(|(functor, ..)| functor);
    match called.and_then(|op| crate::kb::op_info::lookup_operation_info(kb, op)) {
        Some(op) if is_open_type_variable(kb, &found) => {
            let result = op.return_type.clone();
            if sort_alias::leaves_an_argument_out(kb, &result) { result } else { found }
        }
        _ => found,
    }
}

/// [`argument_type`] for the reader that asks what a value is proven to be: a call whose type the
/// clause's other positions disagree with, `mk()` in `?v <=> mk(), isShape(?v)` over `operation mk() ->
/// Circle`, is of its declared result.
pub(super) fn proven_argument_type(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    arg: &Rc<NodeOccurrence>,
) -> Value {
    let found = argument_type(kb, st, arg);
    let called = arg.as_expr().and_then(clause_call_parts).map(|(functor, ..)| functor);
    match called.and_then(|op| crate::kb::op_info::lookup_operation_info(kb, op)) {
        Some(op) if is_open_type_variable(kb, &found) => {
            let result = op.return_type.clone();
            let closed = type_vars_of(kb, &result).is_empty() && !value_contains_projection(kb, &result);
            if closed { result } else { found }
        }
        _ => found,
    }
}

/// WI-20261124-YFD7F S0 — each committed `<=>`, `===` or `!==` goal of a relational clause
/// whose two sides the clause types so that they neither unify nor conform to each other is
/// refused, at the second side, as the call check refuses `=`'s and `!=`'s: `type mismatch in
/// unify.b (op-arg): expected List[T = Int64], got String` for `?l <=> cons(head: ?, tail:
/// ?t), ?t <=> "x"` under `?l: List[T = Int64]`.
///
/// READ LAST, after every other position, because a side's type may come from a position
/// written after the goal. A side the clause leaves untyped — a type variable — or types
/// `Term`, which every value converts to, says nothing and is not compared. The comparison
/// UNIFIES on a copy (`List[T = ?a]` and `List[T = ?b]` are one list type) or CONFORMS in
/// either direction (a side at a type its other side's sort refines).
///
/// WRITTEN FIRST, `?t <=> "x", ?l <=> cons(head: ?, tail: ?t)`: the literal's sort reached `?t`
/// as the goal's `T`, a placeholder, before the list field did, and the field — a placeholder
/// too, at the construction's own instantiation — disagreed and was dropped
/// ([`ClauseConstraints::placeholder_clashes`]). So a variable side that agrees with the other
/// side is also held to what was dropped for it: a dropped type the other side's does not fit,
/// beside one it does, is the mismatch. The same through a variable, `?t <=> ?s, ?s <=> "x"`.
///
/// NOT COMPARED: a side whose variable a `|` branch, a negation or a quantifier's body also
/// types ([`ClauseConstraints::uncommitted_vars`]). The walk records such a goal's positions in
/// the clause's one map, so `((?l <=> cons(head: ?, tail: ?m)) | (?m <=> 3)), ?m <=> 3` read
/// `?m` as the first branch's list and refused a clause that answers.
///
/// WHY IT IS OWED: approach (a) of YFD7F passes `__trusted` for an argument the typer has
/// established, and the callee then skips its check. That is sound only where a variable the
/// clause has at `T` holds nothing else, which a mistyped `<=>` broke.
fn settle_equality_sides(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    sides: Vec<LatePosition>,
    disagreements: &mut Vec<ClauseDisagreement>,
) {
    let fits = |kb: &mut KnowledgeBase, st: &ClauseConstraints, x: &Value, y: &Value| {
        ({
            let mut trial = st.subst.clone();
            unify_types(kb, &mut trial, x, y)
        }) || ({
            let mut trial = st.subst.clone();
            types_compatible(kb, &mut trial, y, x)
        }) || ({
            let mut trial = st.subst.clone();
            types_compatible(kb, &mut trial, x, y)
        })
    };
    let says_nothing = |kb: &KnowledgeBase, ty: &Value| {
        matches!(ty.head(kb), ViewHead::Var(_)) || says_nothing_of_a_value(kb, ty)
    };
    for late in sides {
        let LatePosition::EqualitySides { functor, a, b } = late else {
            unreachable!("only a `<=>` / `===` / `!==` goal's sides are set aside for the end")
        };
        // A side whose variable a goal the clause does not commit to also typed says what some
        // branch says ([`ClauseConstraints::uncommitted_vars`]).
        if [&a, &b]
            .iter()
            .any(|side| side.var_key(kb).is_some_and(|d| st.uncommitted_vars.contains(&d)))
        {
            continue;
        }
        let ta = argument_type(kb, st, &a);
        let tb = argument_type(kb, st, &b);
        if says_nothing(kb, &ta) || says_nothing(kb, &tb) {
            continue;
        }
        // The two sides, or — where they agree — what the walk dropped for a variable side,
        // against the other side's type.
        let mismatch = if !fits(kb, st, &ta, &tb) {
            Some((ta, tb))
        } else {
            let var_sides: Vec<(u32, Value)> = [(a.var_key(kb), &tb), (b.var_key(kb), &ta)]
                .into_iter()
                .filter_map(|(d, other)| d.map(|d| (d, other.clone())))
                .collect();
            var_sides.into_iter().find_map(|(d, other)| {
                st.placeholder_clashes
                    .iter()
                    .filter(|(v, _, _)| *v == d)
                    .find_map(|(_, x, y)| {
                        let (x, y) = (
                            walk_type_deep_value(kb, &st.subst, x),
                            walk_type_deep_value(kb, &st.subst, y),
                        );
                        match (fits(kb, st, &x, &other), fits(kb, st, &y, &other)) {
                            (true, false) if !says_nothing(kb, &y) => Some(y),
                            (false, true) if !says_nothing(kb, &x) => Some(x),
                            _ => None,
                        }
                    })
                    .map(|dropped| (dropped, other))
            })
        };
        if let Some((expected, actual)) = mismatch {
            let param = kb.intern("b");
            disagreements.push(ClauseDisagreement {
                span: Some(b.span),
                context: TypeErrorContext::OperationArgument {
                    op_name: functor,
                    param,
                },
                misfit: Misfit::types(kb, &st.subst, &expected, &actual),
            });
        }
    }
}

/// The source name of a clause's variable `d`, a De Bruijn index into its frame.
pub(super) fn clause_var_name(kb: &KnowledgeBase, rid: RuleId, d: u32) -> Symbol {
    let globals = kb.rule_globals(rid);
    globals
        .get(globals.len().wrapping_sub(1).wrapping_sub(d as usize))
        .unwrap_or_else(|| panic!("a clause's variable {d} is in its frame of {}", globals.len()))
        .name()
}

/// The source name of the variable `arg` is: a clause's, by its frame, or one a binder in the
/// body names.
pub(super) fn occurrence_var_name(kb: &KnowledgeBase, site: ClauseSite<'_>, arg: &Rc<NodeOccurrence>) -> Symbol {
    match arg.as_expr() {
        Some(Expr::Var(Var::DeBruijn(d))) => match site {
            ClauseSite::Rule { rid, .. } => clause_var_name(kb, rid, *d),
            ClauseSite::Query { .. } => unreachable!("a query's variables are its own, never a clause's frame"),
        },
        Some(Expr::Var(Var::Global(v))) => v.name(),
        _ => unreachable!("a demand is read off a variable"),
    }
}

/// What a late position's type is given to: a slot's declared type, or an argument.
#[derive(Clone, Copy)]
enum SlotOf<'a> {
    Type(&'a Value),
    Arg(&'a Rc<NodeOccurrence>),
}

/// A call's result type as the call computes it: a type constructor its signature writes
/// (`field_access`'s `FieldOf[T = R, Name = Name]`) reduced at what the clause has given its
/// operands, as an operation body reduces it at the call's return. `None` while an operand
/// is not known yet, or where the reduction refuses — the dispatch walk reports that.
pub(super) fn computed_result_type(
    kb: &mut KnowledgeBase,
    domain: Symbol,
    st: &ClauseConstraints,
    result: &CallResult,
    at: crate::span::SourceSpan,
) -> Option<Value> {
    let ctx = TypeErrorContext::rule(domain, RuleField::Body);
    // A PROJECTION ON A PARAMETER (`s.T`) is read off the type the argument there has, as
    // the call reads it; read as a type of its own it made `head(cons(7, nil)) = ?r`'s `?r`
    // an `s.T`, and the `eq` beside it was refused.
    let mut ty = result.ty.clone();
    if value_contains_projection(kb, &ty) {
        let mut args: HashMap<Symbol, Value> = HashMap::with_capacity(result.params.len());
        for (param, arg) in &result.params {
            let ty = match arg {
                ArgType::Var(d) => match st.var_types.get(d) {
                    Some(ty) => ty.clone(),
                    None => continue,
                },
                ArgType::Of(ty) => ty.clone(),
            };
            args.insert(*param, walk_type_deep_value(kb, &st.subst, &ty));
        }
        ty = eliminate_type_projections(kb, &ty, &args, Receivers::Call(None), None, &ctx, None).ok()?;
        if value_contains_projection(kb, &ty) {
            return None;
        }
    }
    let mut flags = return_reducible_ctors(kb, &ty);
    if !flags.iter().any(|f| *f) {
        return Some(ty);
    }
    let mut reduced = walk_type_deep_value(kb, &st.subst, &ty);
    let site = CtorReduceSite {
        sp: at,
        span: Some(at.span),
        scope: kb.symbols.scope_id(domain),
    };
    for _ in 0..TYPE_CTORS.len() * 4 {
        for (cfg, wrote) in TYPE_CTORS.iter().zip(flags.iter()) {
            if *wrote {
                reduced = reduce_type_ctor(kb, &reduced, &ctx, &site, cfg).ok()?;
            }
        }
        let next = return_reducible_ctors(kb, &reduced);
        if !next.iter().any(|f| *f) {
            return Some(reduced);
        }
        if next == flags {
            return None;
        }
        flags = next;
    }
    None
}

/// Proposal 073 §1 — the variables of `pattern`, a construction a call's result is matched
/// against, at the type `ty` the carrier's member gives that result ([`carriers_member_result`]):
/// a variable the clause types at a sort with abstract values alone — a parameter of the call
/// that takes it next, `Stream.splitFirst(?r1)`'s `s: Self` — is of the carrier's type there,
/// which provides the sort, as [`narrow_to_construction`] narrows a variable to what it is built
/// as. A field the constructor's sort does not type by its parameters, or a variable typed
/// otherwise, is left as the clause typed it. Whether a variable was narrowed.
fn narrow_pattern_at(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    pattern: &Rc<NodeOccurrence>,
    ty: &Value,
) -> bool {
    if let Some(var) = pattern.var_key(kb) {
        return narrow_var_at(kb, st, var, ty);
    }
    let Some(Expr::Apply { functor, pos_args, named_args, .. }) = pattern.as_expr() else {
        return false;
    };
    let (Some(sort), Some(fields)) =
        (kb.sort_of_constructor(*functor), kb.entity_field_types(*functor).map(<[_]>::to_vec))
    else {
        return false;
    };
    let Some((_, args)) = parametric_view_parts(kb, ty) else { return false };
    let positional = pos_args.iter().zip(fields.iter().map(|(_, fty)| fty));
    let labelled = named_args.iter().filter_map(|(label, arg)| {
        let (_, fty) = fields.iter().find(|(f, _)| same_label(kb, *f, *label))?;
        Some((arg, fty))
    });
    let at: Vec<(Rc<NodeOccurrence>, Value)> = positional
        .chain(labelled)
        .filter_map(|(arg, fty)| Some((Rc::clone(arg), field_type_at(kb, sort, fty, ty, &args)?)))
        .collect();
    let mut narrowed = false;
    for (arg, field_ty) in at {
        narrowed |= narrow_pattern_at(kb, st, &arg, &field_ty);
    }
    narrowed
}

/// [`narrow_pattern_at`] for one variable: of `ty`, a carrier's type, where the clause types it
/// at a sort with abstract values `ty` provides. Whether it was.
fn narrow_var_at(kb: &mut KnowledgeBase, st: &mut ClauseConstraints, var: u32, ty: &Value) -> bool {
    let Some(existing) = st.var_types.get(&var).cloned() else { return false };
    let existing = walk_type_deep_value(kb, &st.subst, &existing);
    if abstract_carrier_of(kb, &existing).is_none() || abstract_carrier_of(kb, ty).is_some() {
        return false;
    }
    if !provides_the_slot(kb, &st.subst, ty, &existing) {
        return false;
    }
    st.param_backed.remove(&var);
    st.var_types.insert(var, ty.clone());
    true
}

/// Proposal 073 §1, kernel-language §5.3 (WI-20261105-CBRD2; the user, 2026-11-20) — `result`,
/// a call of an operation of a sort with abstract values, read as the member its receiver's
/// carrier answers it with, where the clause types the receiver at a concrete carrier whose own
/// member that is: a call at a type the program knows is decided by that type, and its result
/// is of the member's type. `Stream.splitFirst(vs)` at `vs:
/// List[T = Bit]` is `List.splitFirst`'s, whose tail is a `List[T = Bit]`, not the `Stream`
/// the spec writes, so the next `Stream.splitFirst(?r1)` is paired at load as the first is. The
/// parameters are renamed to the member's, which its projections (`xs.T`) name.
///
/// `None` where the spec's result stands: a receiver at the abstract sort itself or at a type
/// the clause leaves open (its carrier is whatever built the value, which holds an instance), a
/// sort's parameter, or a carrier the sort's default body answers for (that body's result is
/// the spec's).
fn carriers_member_result(
    kb: &mut KnowledgeBase,
    st: &ClauseConstraints,
    result: &CallResult,
) -> Option<CallResult> {
    let spec_sort = impl_parent_sort_of_op(kb, result.op)?;
    if !is_abstract_carrier_sort(kb, spec_sort) {
        return None;
    }
    let spec = crate::kb::op_info::lookup_operation_info(kb, result.op)?;
    let spec_params: Vec<Symbol> = spec.params.iter().map(|(p, _)| *p).collect();
    let receiver = spec_params[self_receiver_param_index(kb, &spec.params, spec_sort)?];
    let receiver_ty = match &result.params.iter().find(|(p, _)| *p == receiver)?.1 {
        ArgType::Var(d) => st.var_types.get(d)?.clone(),
        ArgType::Of(ty) => ty.clone(),
    };
    let receiver_ty = walk_type_deep_value(kb, &st.subst, &receiver_ty);
    if abstract_carrier_of(kb, &receiver_ty).is_some() {
        return None;
    }
    let head = sort_functor_of_view(kb, &receiver_ty)?;
    if is_sort_param_symbol(kb, head) {
        return None;
    }
    let carrier = kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head));
    let member = resolve_op_target(kb, carrier, result.op).ok()?;
    if member == result.op
        || impl_parent_sort_of_op(kb, member).is_some_and(|s| is_abstract_carrier_sort(kb, s))
    {
        return None;
    }
    let own = lookup_operation_info_full(kb, member)?;
    // A member that takes another number of parameters is refused where the provision is
    // checked (`IncompatibleMemberSignature`); it gives no result to read here.
    if own.params.len() != spec_params.len() {
        return None;
    }
    let own_params: Vec<Symbol> = own.params.iter().map(|(p, _)| *p).collect();
    let own_return = own.return_type.clone();
    let params = result
        .params
        .iter()
        .map(|(p, arg)| {
            let at = spec_params.iter().position(|q| q == p).expect("a parameter of the call's operation");
            (own_params[at], arg.clone())
        })
        .collect();
    Some(CallResult {
        op: member,
        ty: instantiate_declared_type(kb, &own_return, &mut ParamInstantiation::new()).0,
        params,
    })
}

/// The head's written bounds, each opened per collection — a variable the bound writes is
/// fresh, as a citation opens it — with the enclosing sort's parameters it names made rigid,
/// and unified with what the body says of its variable. Answers the `(rigid, parameter)`
/// pairs: those, and every other type parameter the clause holds ([`unnamed_clause_params`]).
fn settle_head_bounds(
    kb: &mut KnowledgeBase,
    rid: RuleId,
    own: Option<Symbol>,
    st: &mut ClauseConstraints,
    disagreements: &mut Vec<ClauseDisagreement>,
    span: Option<crate::span::SourceSpan>,
    frame: &[VarId],
) -> Vec<(VarId, VarId)> {
    let mut stored = kb.rule_type_bounds(rid).to_vec();
    // The value of `rule fill(?x) :- …` has the type of its sort, which its declaration does not write.
    stored.extend(unproved_values::value_of_fill_rule(kb, rid));
    // 060.1 §9 item 2 — a type parameter the clause declares is rigid in the body as the
    // enclosing sort's parameter is: the clause holds at every instance of it, so its body may not
    // fix it (`rule pinned[T](?x: Wrap[T = T]) :- ?x <=> wrap(v: 5)`, "expected T, got Int64").
    // A guarded one too, as an operation's type parameter is rigid under its `requires`: a rule is
    // held to what an operation is held to (user, 2026-12-05). `rule pinG[A](?x: A) :- Show[A],
    // ints(?x)` loaded with `A` pinned to `Int64` by its body, where `operation sh5[A](x: A) ->
    // Int64 requires Show[T = A] = lenL(x)` is refused. An equation's too, in its condition, and a
    // `===` head's (user, 2026-12-05): `rule mul_div: div[A](mul(?a, ?b: A), ?b) = ?a :- …,
    // nz(?b)` over `rule nz(?b) :- neq(?b, 0)` loaded with `A` solved to `Int64`, so it held at
    // `Int64` alone. Not a constraint's goals clause's: nothing cites it, and its variables'
    // written types check what its goals find.
    let guarded_rigid = kb.rule_clause_kind(rid) == crate::kb::ClauseKind::Rule;
    let declared: Vec<VarId> = kb
        .rule_type_params(rid)
        .to_vec()
        .into_iter()
        .filter(|&(_, d)| guarded_rigid || !type_param_is_guarded(kb, rid, d))
        .filter_map(|(_, d)| frame.get(d as usize).copied())
        .collect();
    // 060.1 §9 item 3 — and so is a variable of the bounds the clause quantifies
    // ([`quantified_bound_vars`]), its rigid named as its slot is spelled, which is how the
    // clause's own refusals name it (`x.T`, `?t`). The frame keeps the stored names, so the
    // types the typing hands a citation read as before.
    let mut quantified: Vec<(VarId, Symbol)> = Vec::new();
    for (d, spelling) in quantified_bound_vars(kb, rid) {
        if let Some(&v) = frame.get(d as usize) {
            let name = kb.rule_spelled_name(&spelling);
            quantified.push((v, name));
        }
    }
    let mut rigidify = Substitution::new();
    let mut rigids: Vec<(VarId, VarId)> = Vec::new();
    // A pattern at a column whose type the provision gives ([`walk_clause`]) is at the parameters of
    // the provider's sort, which the clause holds as a written bound's: `rule fill(lbox(?v)) :-
    // ints(?v)` in `sort LBox[E]` gives no `LBox[E]`.
    let held: Vec<VarId> = match unproved_values::columns_by_provision(kb, rid) {
        Some((provider, _)) if !unproved_values::vars_of_provided_patterns(kb, rid).is_empty() => {
            kb.type_param_syms_of(provider).iter().filter_map(|&p| type_param_global_var(kb, p)).collect()
        }
        _ => Vec::new(),
    };
    for v in held {
        let r = kb.fresh_var(v.name());
        let rigid = Value::term(kb.alloc(Term::Var(Var::Rigid(r))));
        let mut trial = st.trial();
        if unify_types(kb, &mut trial.subst, &Value::Var(Var::Global(v)), &rigid) {
            st.commit(trial);
        } else {
            disagreements.push(ClauseDisagreement {
                span,
                context: TypeErrorContext::rule(own.unwrap_or_else(|| kb.rule_domain(rid)), RuleField::Head),
                misfit: Misfit::types(kb, &st.subst, &rigid, &Value::Var(Var::Global(v))),
            });
        }
        rigidify.bind_value(kb, v, rigid);
        rigids.push((r, v));
    }
    for (d, bound) in stored {
        // A bound naming a sort the loader could not resolve is reported once and read as
        // unwritten, as an annotation is; one at a spec over its parameter is refused where
        // it is written (`check_rule_sort_uses`); one at `Term` admits every value.
        if says_nothing_of_a_value(kb, &bound)
            || type_mentions_unresolved_name(kb, &bound)
            || parameter_spec_written_as_type(kb, &bound).is_some()
        {
            continue;
        }
        let opened = crate::kb::node_occurrence::open_value_type(kb, &bound, frame).0;
        let opened = parameters_by_their_variable(kb, &opened);
        let mut vars: Vec<VarId> = Vec::new();
        let mut seen = HashSet::new();
        crate::kb::node_occurrence::collect_value_type(kb, &opened, &mut vars, &mut seen);
        for v in vars {
            let spelled = quantified.iter().find(|(q, _)| q.raw() == v.raw()).map(|&(_, name)| name);
            let parameter = kb.is_canonical_type_param_var(v)
                || declared.iter().any(|d| d.raw() == v.raw())
                || spelled.is_some();
            if parameter && !rigids.iter().any(|(_, p)| *p == v) {
                let r = kb.fresh_var(spelled.unwrap_or(v.name()));
                let rigid = kb.alloc(Term::Var(Var::Rigid(r)));
                rigidify.bind_term(kb, v, rigid);
                rigids.push((r, v));
            }
        }
        let rigid_bound = walk_type_deep_value(kb, &rigidify, &opened);
        let mut trial = st.trial();
        // 077 S3b.6b++ (decided with the user 2026-12-14) — a bound at a type checked only at
        // load is a demand on what the body gives its variable: no goal tests the value at run
        // time, so `rule q(?t, ?x: Marker[T = Int64]) :-
        // vals(?t, ?x)` is refused where `vals` gives `?x` no type ([`constrain_var_demanded`]).
        let fits = if typer_only_type(kb, &rigid_bound) {
            let demand = Demand {
                context: TypeErrorContext::RuleBound {
                    rule: reported_owner(kb, rid, own).unwrap_or_else(|| kb.rule_domain(rid)),
                    var: clause_var_name(kb, rid, d),
                },
                expected: rigid_bound.clone(),
                span,
            };
            constrain_var_demanded(kb, &mut trial, d, &rigid_bound, demand)
        } else {
            let fits = constrain_var_at(kb, &mut trial, d, &rigid_bound);
            trial.value_reads.push((
                d,
                ValueRead::Test {
                    demand: Demand {
                        context: TypeErrorContext::RuleBound {
                            rule: reported_owner(kb, rid, own).unwrap_or_else(|| kb.rule_domain(rid)),
                            var: clause_var_name(kb, rid, d),
                        },
                        expected: rigid_bound.clone(),
                        span,
                    },
                    by: TestBy::HeadBound,
                },
            ));
            fits
        };
        if fits {
            st.commit(trial);
            continue;
        }
        // Where the bound fits once its parameters vary, it is the parameter the body fixes.
        let mut varying = st.trial();
        let fixed = if constrain_var_at(kb, &mut varying, d, &opened) {
            parameter_fixed(kb, &varying.subst, &rigids)
        } else {
            None
        };
        let owner = reported_owner(kb, rid, own);
        disagreements.push(match fixed {
            Some(fixed) => fixed.disagreement(kb, owner, span),
            None => {
                let has = st
                    .var_types
                    .get(&d)
                    .cloned()
                    .expect("a bound that does not fit meets a type the body gave");
                ClauseDisagreement {
                    span,
                    context: TypeErrorContext::RuleBound {
                        rule: owner.unwrap_or_else(|| kb.rule_domain(rid)),
                        var: clause_var_name(kb, rid, d),
                    },
                    misfit: Misfit::types(kb, &st.subst, &opened, &has),
                }
            }
        });
    }
    // 077 S3b (`spec/one`, `d29`) — a parameter no bound names is rigid too: the clause holds at
    // every instance of it all the same, each citation fixing it by its bracket. Read as an
    // ordinary variable, `rule go(?t) :- opts(?t, ?x), Wrap[T = A].el(?x)` in `sort Fwd[A]`, over
    // `fact opts("o", some(value: 1))`, bound `A` to `Option[T = Int64]`, and every citation
    // answered `"o"` at that type, `Fwd[A = Int64].go(?t)` too; with a column at `A` the same body
    // was refused, "expected A, got Option[T = Int64]", as it is now.
    for v in unnamed_clause_params(kb, rid, &declared) {
        if !rigids.iter().any(|(_, p)| *p == v) {
            let r = kb.fresh_var(v.name());
            rigids.push((r, v));
        }
    }
    rigids
}

/// The type parameters clause `rid` holds whatever its bounds name: each parameter of the sort
/// it is written in and of the sorts that sort is declared in, by its canonical variable, and
/// `declared`, the ones its head introduces that [`settle_head_bounds`] holds rigid.
fn unnamed_clause_params(kb: &KnowledgeBase, rid: RuleId, declared: &[VarId]) -> Vec<VarId> {
    let mut params: Vec<VarId> = declared.to_vec();
    let mut at = Some(kb.rule_domain(rid)).filter(|s| kb.has_kind(*s, crate::intern::SymbolKind::Sort));
    while let Some(sort) = at {
        for &param in kb.type_param_syms_of(sort) {
            if let Some(v) = type_param_global_var(kb, param) {
                if !params.contains(&v) {
                    params.push(v);
                }
            }
        }
        at = impl_parent_sort_of_op(kb, sort);
    }
    params
}

/// 077 S3.5c — a constraint's variables' written types (`?a: T`), each its bound as a rule
/// head's is (kernel-language §6.2), read as [`settle_head_bounds`] reads a head's: on a trial,
/// kept where it fits, a disagreement naming the variable where it does not. The constraint's
/// goals are a query: no frame, and no parameter its body could fix, so nothing is rigid.
fn settle_constraint_bounds(
    kb: &mut KnowledgeBase,
    constraint: ConstraintSite<'_>,
    st: &mut ClauseConstraints,
    disagreements: &mut Vec<ClauseDisagreement>,
) {
    for (var, bound) in constraint.bounds {
        // As at a head: a bound naming a sort the loader could not resolve was reported where
        // it is written, one at a spec over its parameter is refused there, and one at `Term`
        // admits every value.
        if says_nothing_of_a_value(kb, bound)
            || type_mentions_unresolved_name(kb, bound)
            || parameter_spec_written_as_type(kb, bound).is_some()
        {
            continue;
        }
        let bound = parameters_by_their_variable(kb, bound);
        let mut trial = st.trial();
        if constrain_var_at(kb, &mut trial, var.raw(), &bound) {
            st.commit(trial);
            continue;
        }
        let has = st
            .var_types
            .get(&var.raw())
            .cloned()
            .expect("a bound that does not fit meets a type the goals gave");
        disagreements.push(ClauseDisagreement {
            span: Some(constraint.site),
            context: TypeErrorContext::RuleBound {
                rule: constraint.label,
                var: var.name(),
            },
            misfit: Misfit::types(kb, &st.subst, &bound, &has),
        });
    }
}

/// `ty` with each sort's parameter written by its name (`Wrap[T = T]` in a sort nested in the
/// one that declares `T`) read as the parameter's variable, as a bound that writes the
/// variable is read.
fn parameters_by_their_variable(kb: &mut KnowledgeBase, ty: &Value) -> Value {
    let leaf = |kb: &mut KnowledgeBase, v: &Value| -> Option<Value> {
        let ViewHead::Functor {
            functor: name,
            pos_arity: 0,
            named_arity: 0,
        } = v.head(kb)
        else {
            return None;
        };
        kb.canonical_type_param_var(name).map(Value::term)
    };
    rewrite_type_leaves(kb, ty, &leaf).unwrap_or_else(|| ty.clone())
}

/// Every rigid of `rigids` in `ty` read as the parameter it stands for again
/// ([`settle_late_positions`]).
pub(super) fn unrigidify_clause_types(
    kb: &mut KnowledgeBase,
    rigids: &[(VarId, VarId)],
    ty: &Value,
) -> Value {
    if rigids.is_empty() {
        return ty.clone();
    }
    let leaf = |kb: &mut KnowledgeBase, v: &Value| -> Option<Value> {
        let r = match v {
            Value::Term { id, .. } => match kb.get_term(*id) {
                Term::Var(Var::Rigid(r)) => *r,
                _ => return None,
            },
            Value::Var(Var::Rigid(r)) => *r,
            _ => return None,
        };
        let (_, param) = rigids.iter().find(|(rigid, _)| *rigid == r)?;
        Some(Value::term(kb.alloc(Term::Var(Var::Global(*param)))))
    };
    rewrite_type_leaves(kb, ty, &leaf).unwrap_or_else(|| ty.clone())
}

/// Type variable `d` at `ty`, as a declared position does ([`constrain_vid`]): recorded where
/// nothing was, unified where something was, and taking over from a call's placeholder.
///
/// A PLACEHOLDER THE TYPE CONFORMS TO is taken over where the two do not unify: `?l: List[T =
/// Int64]` passed to `head(s: Self)` of `Stream` is a `List`, though the placeholder `Stream[T
/// = t, E = e]` does not unify with it. Any other is what the clause says the variable is, and
/// the type does not fit: `?x <=> b3(v: 5)` makes the `T` of `<=>` a `Box3[T = Int64]`, which a
/// bound `Box3[T = T]` is not, and `gt(?x, 1)` pins `?x` at the literal's `Int64`, which a goal
/// on `fact tag("a")` is not.
pub(super) fn constrain_var_at(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    d: u32,
    ty: &Value,
) -> bool {
    let Some(existing) = st.var_types.get(&d).cloned() else {
        st.var_types.insert(d, ty.clone());
        return true;
    };
    let mut trial = st.subst.clone();
    if unify_types(kb, &mut trial, &existing, ty) {
        st.subst = trial;
        st.demand_only.remove(&d);
        if st.param_backed.remove(&d) {
            st.var_types.insert(d, ty.clone());
        } else {
            // A binding this position writes and the recorded type leaves unwritten.
            let existing = walk_type_deep_value(kb, &st.subst, &existing);
            if let Some(written) = with_written_bindings(kb, &existing, ty) {
                st.var_types.insert(d, written);
            }
        }
        return true;
    }
    if !st.param_backed.contains(&d) {
        return false;
    }
    let placeholder = walk_type_deep_value(kb, &st.subst, &existing);
    // A parameter the clause holds rigid is of no particular sort: it meets a placeholder of
    // one only by the some-coercion. The question below answers `Ok` for a pair it cannot
    // decide — `List[T = e]` with `e` open against `C` — which is no answer here.
    if matches!(ty.head(kb), ViewHead::Var(Var::Rigid(_))) && !is_option_type(kb, &placeholder) {
        return false;
    }
    // The question an operation body's argument is asked of its parameter, which admits a
    // carrier that provides the spec a parameter is written at.
    let context = TypeErrorContext::rule(kb.intern("clause"), RuleField::Body);
    let conforms = matches!(
        validate_arg_against_param(
            kb,
            &mut st.subst.clone(),
            ty,
            &placeholder,
            None,
            context,
            None,
        ),
        ArgValidation::Ok | ArgValidation::WrapSome { .. }
    );
    if conforms {
        // A bare value meets an `Option[X]` placeholder as its element (the some-coercion), so
        // `X` is the value's type — a parameter of the callee's own type the call's other
        // arguments read.
        if is_option_type(kb, &placeholder) && !is_option_type(kb, ty) {
            if let Some(element) = extract_type_param(kb, &placeholder, "T") {
                let mut trial = st.subst.clone();
                if unify_types(kb, &mut trial, &element, ty) {
                    st.subst = trial;
                }
            }
        }
        st.param_backed.remove(&d);
        st.var_types.insert(d, ty.clone());
    }
    conforms
}

/// Type the argument `arg` at `ty`: a variable as a declared position, a literal at its own
/// sort, anything else walked as a term that fills a slot of that type.
pub(super) fn constrain_occurrence_at(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    arg: &Rc<NodeOccurrence>,
    ty: &Value,
) -> bool {
    if reflect_slot_admits(kb, ty, arg.is_name(kb)) {
        return true;
    }
    if let Some(lit) = arg.literal(kb) {
        let lit_type = literal_sort(kb, &lit);
        return unify_types(kb, &mut st.subst, ty, &lit_type);
    }
    if let Some(d) = arg.var_key(kb) {
        return constrain_var_at(kb, st, d, ty);
    }
    collect_occurrence_type_constraints(kb, arg, Some(ty), BodyPos::Value, true, st);
    !st.subst.contradiction
}

/// Is the construction `arg` a value of `ty`, its column's type, as a literal written there is asked
/// ([`constrain_occurrence_at`])? Its own sort is the column's, or a narrower one, or provides it.
/// The walk over a construction leaves the two apart where they do not meet
/// ([`constrain_constructed`]), and nothing tests the value when the goal runs (proposal 060 §3):
/// `a4(other())` over `rule a4(?x: Leaf) :- true`. `true` for any other argument.
fn construction_fits(kb: &mut KnowledgeBase, st: &ClauseConstraints, arg: &Rc<NodeOccurrence>, ty: &Value) -> bool {
    let walked = walk_type_deep_value(kb, &st.subst, ty);
    if !says_nothing_of_a_value(kb, &walked) && unproved_values::holds_a_result_left_open(kb, arg, &walked) {
        return false;
    }
    let name = arg.is_name(kb);
    let tuple = matches!(arg.as_expr(), Some(Expr::TupleLit { .. }));
    if !(tuple || constructs_a_value(kb, arg)) || reflect_slot_admits(kb, ty, name) || arg.as_expr().is_some_and(|e| is_quoted_call(kb, e)) {
        return true;
    }
    if says_nothing_of_a_value(kb, &walked) || is_open_type_variable(kb, &walked) {
        return true;
    }
    let actual = argument_type(kb, st, arg);
    is_open_type_variable(kb, &actual)
        || meets_typer_only(kb, &mut st.subst.clone(), &actual, &walked)
        || types_compatible(kb, &mut st.subst.clone(), &actual, &walked)
}

/// Each argument of the rule goal `goal` on `relation` at the column of its slot; where one
/// does not fit, the column's label, the argument and the column's type.
fn constrain_goal_at_columns(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    relation: Symbol,
    goal: &Rc<NodeOccurrence>,
    columns: &[(SlotKey, ColumnType)],
) -> Result<(), (Symbol, Rc<NodeOccurrence>, Value)> {
    let Some(Expr::Apply {
        pos_args,
        named_args,
        ..
    }) = goal.as_expr()
    else {
        return Ok(());
    };
    let slots = pos_args
        .iter()
        .enumerate()
        .map(|(i, a)| (SlotKey::Pos(i), a))
        .chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), a)));
    for (slot, arg) in slots {
        let Some((_, column)) = columns.iter().find(|(s, _)| *s == slot) else {
            continue;
        };
        let label = match slot {
            SlotKey::Pos(i) => kb.intern(&crate::intern::positional_label(i)),
            SlotKey::Named(k) => k,
        };
        let ty = match column {
            ColumnType::Of(ty) => ty,
            ColumnType::Some => {
                meet_some_type(st, arg, (relation, label));
                continue;
            }
        };
        // A column of occurrences quotes the argument written there, as a `Term` position
        // does: `synth_int(42, ?n)` over `synth_int(?e, 1) :- occurrence_term(?e, …)` reads
        // `42`'s occurrence.
        if is_occurrence_type(kb, ty) {
            continue;
        }
        // A lambda is typed by its body once the clause types what the body reads
        // ([`LatePosition::LambdaArg`]), and refused at the column where it does not fit.
        // So is an operation with parameters named without parentheses, its function value
        // (§5.4), typed as an operation body types the reference (077 S3b.6b++, decided with the
        // user 2026-12-15, "Check at load"). So is a nullary one at a function type its result
        // does not fit (decided with the user 2026-12-16, "Pass the function"): at `() -> Int64`,
        // `col0(seven)` passes the function, where it was refused at load
        // ([`nullary_function_value_at`]).
        if arg.as_expr().is_some_and(typed_as_a_body_is)
            || names_a_function_value(kb, arg)
            || lift_nullary_name(kb, st, arg, ty)
        {
            st.late.push(LatePosition::LambdaArg {
                lambda: Rc::clone(arg),
                position: ty.clone(),
                at: LambdaAt::Column {
                    relation,
                    column: label,
                },
            });
            continue;
        }
        // 077 S3b.6b++ (decided with the user 2026-12-14) — at a type checked only at load,
        // the column is a demand ([`constrain_typer_only_at`]).
        let walked = walk_type_deep_value(kb, &st.subst, ty);
        if typer_only_type(kb, &walked) {
            let demand = Demand {
                context: TypeErrorContext::RuleColumn { relation, column: label },
                expected: ty.clone(),
                span: Some(arg.span),
            };
            if !constrain_typer_only_at(kb, st, arg, ty, demand) {
                return Err((label, Rc::clone(arg), ty.clone()));
            }
            continue;
        }
        if column_is_written(kb, relation, slot) {
            if let Some(misfit) = undeclared_name_at(kb, st, arg, ty) {
                let context = TypeErrorContext::RuleColumn { relation, column: label };
                st.found.push(ClauseDisagreement { span: Some(arg.span), context, misfit });
                continue;
            }
        }
        let found = st.found.len();
        if !constrain_occurrence_at(kb, st, arg, ty)
            // A field that does not fit is found already, and says more than the column would.
            || (st.found.len() == found && column_is_written(kb, relation, slot) && !construction_fits(kb, st, arg, ty))
        {
            return Err((label, Rc::clone(arg), ty.clone()));
        }
        // 077 S3b.6b++ — a column at a type tests the value there, a parameter of the clause's
        // sort among them (`Wrap[T = A].el(?x)`), at what a citation fixes; one at a variable
        // nothing fixed yet (`rule anyRel(?x) :- true`) or at `Term` reads nothing of it.
        if let Some(d) = arg.var_key(kb) {
            if !is_open_type_variable(kb, &walked) && !says_nothing_of_a_value(kb, &walked) {
                st.value_reads.push((
                    d,
                    ValueRead::Test {
                        demand: Demand {
                            context: TypeErrorContext::RuleColumn { relation, column: label },
                            expected: ty.clone(),
                            span: Some(arg.span),
                        },
                        by: TestBy::Column,
                    },
                ));
            }
        }
    }
    Ok(())
}

/// Proposal 077 S3b.6b++ (decided with the user 2026-12-14: "No, typer only", "Refuse at load")
/// — ONLY THE LOAD CHECKS A VALUE AT A SORT WITH NO CONSTRUCTORS ON WHICH NO OPERATION IS
/// DECLARED ([`typer_only_type`]: `Base`, `Marker[T = Int64]`). Nothing tests the value at run
/// time, so the position is held as a call's parameter of a stated type is:
///
/// - a value whose sort does not require the type, at its parameters, or provide it, is refused:
///   `col(stag("a"))` at `Marker[T = Int64]`, where `STag requires Marker[T = String]`. A
///   construction met any position before and was left to the run-time test
///   ([`constrain_constructed`] answers nothing where the sorts differ).
/// - a variable is a DEMAND ([`constrain_var_demanded`]): one only a column of some type gives a
///   value (`vals(?t, ?x), col(?x)` over facts that hold a `Tag`, an `STag` and an `Int64`) is
///   refused ([`demands_on_some_type`]); one a test types, before or after, is the test's.
/// - a literal and a call are held so too. One whose sort provides the type (`1` at `Marker[T =
///   Int64]` under `Int64 provides Marker[T = Int64]`, WI-20261113-2KSAA) keeps its own type, as a
///   construction keeps its sort: typed at the position's, the literal was refused, "expected
///   Marker[T = Int64], got Int64", and the call's result was asked to be a `Marker` (MEASURED).
fn constrain_typer_only_at(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    arg: &Rc<NodeOccurrence>,
    ty: &Value,
    demand: Demand,
) -> bool {
    if let Some(d) = arg.var_key(kb) {
        return constrain_var_demanded(kb, st, d, ty, demand);
    }
    let actual = argument_type(kb, st, arg);
    if !meets_typer_only(kb, &mut st.subst.clone(), &actual, ty) {
        return false;
    }
    let mut same = st.subst.clone();
    let at = if unify_types(kb, &mut same, &actual, ty) && !same.is_contradiction() {
        ty.clone()
    } else {
        actual
    };
    constrain_occurrence_at(kb, st, arg, &at)
}

/// 077 S3b.6b++ — the variable `?d` at `ty`, a type checked only at load, as a DEMAND: nothing
/// tests its value at run time, so a variable no test types is held to what gives it a value
/// ([`demands_on_some_type`]); a test after takes it ([`constrain_var_at`]).
///
/// A variable a position typed already keeps its type: the position asks that the type meets `ty`
/// and NARROWS NOTHING, so `?x <=> boom(why: "b"), SortDomainFill[T = Base].fill(?x)` keeps `?x` a
/// `Boom`. Only the type variables the meet fixes are kept. MEASURED before: the `fill` made `?x`
/// a `Base`, as a stated position takes over from the placeholder `<=>` typed it at, and a later
/// load refused the clause against the column step 5 had inferred at `Boom` ("expected Boom, got
/// Base", `wi_dapcn_s35d`'s later provision).
///
/// A variable whose sort provides the type meets it ([`meets_typer_only`]): `?x <=> 1` under
/// `Int64 provides Marker[T = Int64]`. MEASURED before: the head bound `?x: Marker[T = Int64]` and
/// the column there refused it, "expected Marker[T = Int64], got Int64".
fn constrain_var_demanded(kb: &mut KnowledgeBase, st: &mut ClauseConstraints, d: u32, ty: &Value, demand: Demand) -> bool {
    st.value_reads.push((d, ValueRead::TyperOnly(demand.clone())));
    // Typed only at a type variable nothing fixed — the placeholder `box2(v: T)`'s field gave it
    // before its position fixed `T` — it is as untyped: nothing says what its value is.
    let known = st.var_types.get(&d).cloned().and_then(|t| {
        let t = walk_type_deep_value(kb, &st.subst, &t);
        (!matches!(t.head(kb), ViewHead::Var(_))).then_some(t)
    });
    if let Some(own) = known {
        let mut trial = st.trial();
        if constrain_var_at(kb, &mut trial, d, ty) {
            st.subst = trial.subst;
            return true;
        }
        let mut through = st.subst.clone();
        if !meets_typer_only(kb, &mut through, &own, ty) {
            return false;
        }
        st.subst = through;
        return true;
    }
    if !constrain_var_at(kb, st, d, ty) {
        return false;
    }
    st.demand_only.insert(d, demand);
    true
}

/// 077 S3b.6b++ — does a value of type `actual` fit `ty`, a type checked only at load: its sort
/// requires it at its parameters (`Tag requires Marker[T = Int64]`), or provides it
/// ([`type_as_provided_spec`]), as a construction meets its position ([`constrain_constructed`])?
/// On `subst`, kept where it fits.
///
/// A sort checked only at load has its providers' values too, as a sort with abstract values has
/// (WI-20261113-2KSAA, decided with the user 2026-11-14): under `Int64 provides Marker[T = Int64]`,
/// `1` is a `Marker[T = Int64]`. MEASURED before: the provision was read at a sort with abstract
/// values alone, which `Marker`, declaring no operation, is not, and `1` was refused there.
fn meets_typer_only(kb: &mut KnowledgeBase, subst: &mut Substitution, actual: &Value, ty: &Value) -> bool {
    let mut trial = subst.clone();
    if unify_types(kb, &mut trial, actual, ty) && !trial.is_contradiction() {
        *subst = trial;
        return true;
    }
    let walked = walk_type_deep_value(kb, subst, ty);
    let typer_only_sort = typer_only_type(kb, &walked)
        .then(|| sort_functor_of_view(kb, &walked))
        .flatten()
        .map(|head| kb.canonical_sort_sym(kb.type_arg_owner(head).unwrap_or(head)));
    let Some(spec) = typer_only_sort.or_else(|| abstract_carrier_of(kb, &walked)) else {
        return false;
    };
    let Some(provided) = type_as_provided_spec(kb, actual, spec) else {
        return false;
    };
    let mut through = subst.clone();
    if unify_types(kb, &mut through, ty, &provided) && !through.is_contradiction() {
        *subst = through;
        return true;
    }
    false
}

/// 077 S3.5e (060.1 §9; question 9 (a) of the design doc, decided 2026-12-09) — A GOAL'S COLUMNS
/// ARE AT WHAT ITS CALLEE'S GUARDS SAY THERE. A guard names the other parameters of its spec with
/// variables of its clause (`outs[A](?x: A, ?o: List[T = ?e]) :- Tagger[C = A, Out = ?e]`). Where
/// a goal puts the guard's carrier at a concrete type, that type's provision of the spec says
/// each of them, and the goal's columns are at what it says: `outs(it(n: 1), ?o)` puts `?o` at
/// `List[T = Int64]`, `IT`'s `Out`, and so passes `Int64`'s `SortDomain` for `?e`. An operation's
/// call reads its `requires` so (WI-20260829-70XVH, [`bind_op_type_params_from_op_requires`]).
/// Before, nothing fixed `?e`: the query's column was left open, and the fill of `?o` read its
/// bound with `?e` open.
///
/// Each clause of the goal's relation is read on its own. Its typed head variables' bounds are met
/// with the goal's columns as the typing `st` leaves them, as the routing meets them with the
/// goal's stamp (`stamped_param_at`); a clause whose bounds do not meet them says nothing. Each of
/// its guards whose carrier that fixes at a concrete type is read at its provision there
/// ([`spec_instance_at_receiver`]), and each typed column is met with the goal's at what the
/// provisions say. What does not meet the typing is answered as the column's misfit: what the
/// guard says there, against what the goal has. Called where a goal is committed and again once
/// the clause's other positions are read, for a carrier fixed later; the second reading finds
/// again what the first found, which [`found_once`] keeps once.
fn meet_guard_elements(
    kb: &mut KnowledgeBase,
    st: &mut ClauseConstraints,
    cited: &[CitedGoal],
) -> Vec<ClauseDisagreement> {
    let mut misfits = Vec::new();
    let name = kb.intern("guard_element");
    for CitedGoal { functor, goal, columns, .. } in cited {
        let Some(Expr::Apply { pos_args, named_args, .. }) = goal.as_expr() else {
            continue;
        };
        let clauses: Vec<RuleId> = kb.rules_by_functor_iter(*functor).collect();
        for crid in clauses {
            let requirements = kb.rule_provider_requirements(crid).to_vec();
            if requirements.is_empty() {
                continue;
            }
            let fresh = kb.fresh_rule_frame(crid, name);
            let slots = rule_head_var_slots(kb, crid);
            // The clause's typed head columns, opened, each beside the goal's column there.
            let mut pins = Substitution::new();
            let mut typed: Vec<(SlotKey, Value)> = Vec::new();
            let mut meets = true;
            for (column, bound) in kb.rule_type_bounds(crid).to_vec() {
                let Some(&(key, _, _)) = slots.iter().find(|(_, _, d)| *d == column) else {
                    continue;
                };
                let Some((_, ColumnType::Of(at))) = columns.iter().find(|(s, _)| *s == key) else {
                    continue;
                };
                let at = walk_type_deep_value(kb, &st.subst, at);
                let (opened, _) = crate::kb::node_occurrence::open_value_type(kb, &bound, &fresh);
                if !pin_type_vars(kb, &mut pins, &at, &opened) {
                    meets = false;
                    break;
                }
                typed.push((key, opened));
            }
            if !meets || typed.is_empty() {
                continue;
            }
            // What each guard's provision says of the clause's variables.
            let mut said = Substitution::new();
            for requirement in requirements {
                let Some(spec) = sort_functor_of_view(kb, &Value::term(requirement.instance)) else {
                    continue;
                };
                let Some(carrier_pvid) = clause_carrier_param(kb, spec).and_then(|p| type_param_vid_in_sort(kb, spec, p))
                else {
                    continue;
                };
                let Some(&carrier) = fresh.get(requirement.carrier as usize) else {
                    continue;
                };
                let carrier_at = walk_type_deep_value(kb, &pins, &Value::Var(Var::Global(carrier)));
                if !instance_is_concrete(kb, &carrier_at) {
                    continue;
                }
                let Some(provision) = spec_instance_at_receiver(kb, spec, carrier_pvid, &carrier_at) else {
                    continue;
                };
                let Term::Fn { named_args: bindings, .. } = kb.get_term(requirement.instance).clone() else {
                    continue;
                };
                for (param, element) in bindings.iter() {
                    let Some(pvid) = type_param_vid_in_sort(kb, spec, *param).filter(|p| *p != carrier_pvid) else {
                        continue;
                    };
                    let Some(provided) = provision.resolve_as_value(pvid).cloned() else {
                        continue;
                    };
                    let provided = resolve_type_deep_value(kb, &provision, &provided);
                    if !type_is_determined(kb, &provided) {
                        continue;
                    }
                    let (element, _) = crate::kb::node_occurrence::open_value_type(kb, &Value::term(*element), &fresh);
                    let mut trial = said.clone();
                    if pin_type_vars(kb, &mut trial, &provided, &element) {
                        said = trial;
                    }
                }
            }
            if said.is_empty() {
                continue;
            }
            for (key, opened) in typed {
                let speaks = kb.mentions_var(&opened, &|v| {
                    matches!(v, Var::Global(g) if said.resolve_as_value(g).is_some())
                });
                if !speaks {
                    continue;
                }
                let Some((_, ColumnType::Of(at))) = columns.iter().find(|(s, _)| *s == key) else {
                    continue;
                };
                let at = walk_type_deep_value(kb, &st.subst, at);
                let as_said = walk_type_deep_value(kb, &said, &opened);
                let as_said = walk_type_deep_value(kb, &pins, &as_said);
                let mut trial = st.trial();
                if unify_types(kb, &mut trial.subst, &at, &as_said) && !trial.subst.contradiction {
                    st.commit(trial);
                    continue;
                }
                let arg = match key {
                    SlotKey::Pos(i) => pos_args.get(i),
                    SlotKey::Named(k) => named_args
                        .iter()
                        .find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(k))
                        .map(|(_, a)| a),
                };
                let label = match key {
                    SlotKey::Pos(i) => kb.intern(&positional_label(i)),
                    SlotKey::Named(k) => k,
                };
                misfits.push(ClauseDisagreement {
                    span: arg.map(|a| a.span),
                    context: TypeErrorContext::RuleColumn {
                        relation: *functor,
                        column: label,
                    },
                    misfit: Misfit::types(kb, &st.subst, &as_said, &at),
                });
            }
        }
    }
    misfits
}

/// An argument at a column of some type ([`ColumnType::Some`]): a filter, which types nothing,
/// read once every other position of the clause is ([`demands_on_some_type`]).
fn meet_some_type(st: &mut ClauseConstraints, arg: &Rc<NodeOccurrence>, column: (Symbol, Symbol)) {
    st.some_args.push(SomeTypeArg {
        arg: Rc::clone(arg),
        column,
    });
}

/// The demands on a value a column of some type gives: a variable there that only a demand
/// types is refused at the demand ([`Misfit::SomeType`]), and one nothing types is the
/// column's — a dot on it is refused too. A variable a test or any other position types is
/// read at that type, unless the type has a part checked only at load that no test narrowed
/// it to ([`judge_some_type_value`]).
///
/// The arguments stay on the typing: a scope reads them again on its own
/// ([`typer_only_at_some_type`]).
fn demands_on_some_type(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &mut ClauseConstraints,
    rigids: &[(VarId, VarId)],
) {
    let mut read: HashSet<u32> = HashSet::new();
    for SomeTypeArg { arg, column } in st.some_args.clone() {
        let Some(d) = arg.var_key(kb) else { continue };
        if let Some(demand) = st.demand_only.get(&d).cloned() {
            // The demanded type as the clause leaves it: a field's, at what its position fixed
            // (`box2(v: T)` at `Box2[T = Marker[T = Int64]]`).
            let expected = walk_type_deep_value(kb, &st.subst, &demand.expected);
            st.found.push(ClauseDisagreement {
                span: demand.span.or(Some(arg.span)),
                context: demand.context.clone(),
                misfit: Misfit::SomeType {
                    expected: Some(expected),
                    var: occurrence_var_name(kb, site, &arg),
                    column,
                },
            });
        } else if !st.var_types.contains_key(&d) {
            st.some_typed.insert(d, column);
        } else if read.insert(d) {
            match judge_some_type_value(kb, site, st, rigids, d, &arg, column) {
                SomeTypeVerdict::Narrowed => {}
                SomeTypeVerdict::Refused(misfit) => st.found.push(misfit),
            }
        }
    }
    if st.some_typed.is_empty() {
        return;
    }
    fn walk(kb: &KnowledgeBase, site: ClauseSite<'_>, occ: &Rc<NodeOccurrence>, st: &mut ClauseConstraints) {
        let Some(expr) = occ.as_expr() else { return };
        if let Expr::DotApply { receiver, name, .. } = expr {
            if let Some(d) = receiver.var_key(kb) {
                if let Some(&column) = st.some_typed.get(&d) {
                    if !st.var_types.contains_key(&d) {
                        st.found.push(ClauseDisagreement {
                            span: Some(occ.span),
                            context: TypeErrorContext::DotProjection { member: *name },
                            misfit: Misfit::SomeType {
                                expected: None,
                                var: occurrence_var_name(kb, site, receiver),
                                column,
                            },
                        });
                    }
                }
            }
        }
        for_each_child(expr, |c| walk(kb, site, c, st));
    }
    for node in site.body(kb) {
        walk(kb, site, &node, st);
    }
}

/// What a refusal of a value with no proof says to write (proposal 060 §3).
pub(super) fn narrow_and_pass(var: &str, ty: &str) -> String {
    let new = if var == "y" { "z" } else { "y" };
    format!("narrow it: `SortDomain[{ty}].narrowAndFill(?{var}, ?{new})`, and pass `?{new}`")
}

/// What [`Misfit::Unproved`] advises a clause to write ([`unproved_at_clause_param`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ProofToWrite {
    /// A `narrow` goal at `A`, its sort's parameter, or the head's `?x: A`.
    Check,
    /// The same under the clause's `SortDomain` guard at the parameter.
    GuardCheck,
    /// The head's `?x: τ` alone: a check at `τ` is not lowered.
    HeadBound,
}

/// What [`judge_some_type_value`] finds of a variable of some type.
pub(super) enum SomeTypeVerdict {
    /// A test reads its value at a type with no part checked only at load, or nothing needs it
    /// read.
    Narrowed,
    /// Refused here.
    Refused(ClauseDisagreement),
}

/// 077 S3b.6b++ (decided with the user 2026-12-14, "Yes, in 6b++") — A VALUE OF SOME TYPE AT A
/// PART CHECKED ONLY AT LOAD NEEDS A TEST THAT READS IT. `?d` is a variable a column of some
/// type gives a value (`arg`, at `column`). The clause leaves it at a type with a part at a sort
/// checked only at load ([`typer_only_part`]), and no test at a type with no such part narrowed
/// it ([`ValueRead`]). So nothing, at load or at run time, says what its value is there. Refused
/// at the first test that read it short of the part, else at the first position at such a type,
/// else at the column.
///
/// Such a value reaches the part where no demand sees it:
/// - through a position that only passes it on — `?y <=> ?x, col(?y)`, a column at a variable
///   (`rule anyRel(?x) :- true`), a generic operation's parameter (`?y <=> idM(?x)`) —, which
///   takes a demand off as a test does ([`constrain_vid`]);
/// - at a test at a type whose argument is such a sort: `colL(?x)` at `List[T = Marker[T =
///   Int64]]` reads that the value is a list, and each element with `Marker`'s `check`.
///
/// MEASURED before, over `vals` holding a `Tag`, an `STag` and an `Int64`: each loaded and
/// answered all three (for the second, over a relation holding a list of `STag` and an `Int64`,
/// the list). At 6b+ the run time's whole-type test answered the `Tag` alone (nothing, for the
/// second).
///
/// AT A PARAMETER OF THE CLAUSE'S SORT a test reads the value with the `SortDomain` a citation
/// passes, which the clause requires; a type with a part checked only at load provides none, so a
/// citation at one is refused where it is routed (proposal 077.1 §4).
fn judge_some_type_value(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    rigids: &[(VarId, VarId)],
    d: u32,
    arg: &Rc<NodeOccurrence>,
    column: (Symbol, Symbol),
) -> SomeTypeVerdict {
    let Some(ty) = st.var_types.get(&d) else {
        return SomeTypeVerdict::Narrowed;
    };
    let ty = walk_type_deep_value(kb, &st.subst, ty);
    if st.value_reads.iter().any(|(v, read)| *v == d && matches!(read, ValueRead::Misfit)) {
        return SomeTypeVerdict::Narrowed;
    }
    if let Some(refused) = unproved_at_clause_param(kb, site, st, rigids, d, arg, column, &ty) {
        return SomeTypeVerdict::Refused(refused);
    }
    let mut short: Option<&Demand> = None;
    let mut typer_only: Option<&Demand> = None;
    for (_, read) in st.value_reads.iter().filter(|(v, _)| *v == d) {
        let (tested, at) = match read {
            ValueRead::Test { demand, .. } => (walk_type_deep_value(kb, &st.subst, &demand.expected), Some(demand)),
            ValueRead::Side(other) => {
                let t = argument_type(kb, st, other);
                (walk_type_deep_value(kb, &st.subst, &t), None)
            }
            ValueRead::TyperOnly(demand) => {
                typer_only.get_or_insert(demand);
                continue;
            }
            // The value's other name: its type is the value's own, read below.
            ValueRead::Alias(_) | ValueRead::Misfit => continue,
        };
        if typer_only_part(kb, &tested).is_none() {
            return SomeTypeVerdict::Narrowed;
        }
        short = short.or(at);
    }
    if typer_only_part(kb, &ty).is_none() {
        return SomeTypeVerdict::Narrowed;
    }
    let (span, context, expected) = match short.or(typer_only) {
        Some(demand) => (
            demand.span.or(Some(arg.span)),
            demand.context.clone(),
            walk_type_deep_value(kb, &st.subst, &demand.expected),
        ),
        None => (
            Some(arg.span),
            TypeErrorContext::RuleColumn {
                relation: column.0,
                column: column.1,
            },
            ty,
        ),
    };
    SomeTypeVerdict::Refused(ClauseDisagreement {
        span,
        context,
        misfit: Misfit::SomeType {
            expected: Some(expected),
            var: occurrence_var_name(kb, site, arg),
            column,
        },
    })
}

/// 077 S3b (decided with the user 2026-12-19, "Refuse go2 too": "we have no proof that x:A") — A
/// VALUE OF SOME TYPE AT A TYPE PARAMETER OF THE CLAUSE NEEDS A PROOF THE CLAUSE WRITES. `?d` is a
/// variable a column of some type gives a value, and the clause leaves it at `ty`, a type that
/// names a parameter it holds rigid ([`settle_head_bounds`]): its sort's (`A` of `sort Fwd[A]`) or
/// its head's (`B` of `rule goB[B](…)`). A goal's column there is the callee's test, which the
/// dictionary a citation passes answers when the clause runs; at load it proves nothing. So the
/// value is refused unless the clause reads it at the parameter itself: `SortDomain[T =
/// A].check(?x, [], ?)` ([`TestBy::Check`]) or a bound of its own head (`?x: A`, [`TestBy::HeadBound`]).
/// Refused at the first goal's column that reads it there, else at the column of some type. A
/// variable `<=>` makes the value's is its name too: `vals(?t, ?x), ?y <=> ?x, SortDomain[T =
/// A].check(?y)` proves it. A test at a type that names no parameter (`colT(?x)` at `Tag`) types
/// the value as before, and a column at `A` beside it is the unification's mismatch, not this.
///
/// Over `fact vals("v", 1)` and `fact vals("s", "a")`, in `sort Fwd[A]`, `rule go2(?t) :- vals(?t,
/// ?x), Wrap[T = A].el(?x)` is refused; with `SortDomain[T = A].check(?x, [], ?)` among its goals, or
/// written `rule go2(?x: A, ?t) :- …`, it loads. MEASURED before: it loaded, and `Fwd[A =
/// Int64].go2(?t)` answered `"v"`, `el`'s column testing the value with the citation's
/// `SortDomain` (077 S3b.6b++). A column of a type the clause does not hold (`colT(?x)` at `Tag`)
/// narrows the value as before.
#[allow(clippy::too_many_arguments)]
fn unproved_at_clause_param(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    rigids: &[(VarId, VarId)],
    d: u32,
    arg: &Rc<NodeOccurrence>,
    column: (Symbol, Symbol),
    ty: &Value,
) -> Option<ClauseDisagreement> {
    clause_params_in(kb, rigids, ty).first()?;
    // The value's names: `?d`, and each variable a `<=>` makes it ([`ValueRead::Alias`]).
    let mut names: Vec<u32> = vec![d];
    let mut at = 0;
    while let Some(&v) = names.get(at) {
        at += 1;
        for (_, read) in st.value_reads.iter().filter(|(w, _)| *w == v) {
            if let ValueRead::Alias(e) = read {
                if !names.contains(e) {
                    names.push(*e);
                }
            }
        }
    }
    let mut at_column: Option<(Demand, Value)> = None;
    for (_, read) in st.value_reads.iter().filter(|(v, _)| names.contains(v)) {
        let (tested, test) = match read {
            ValueRead::Test { demand, by } => (walk_type_deep_value(kb, &st.subst, &demand.expected), Some((demand, *by))),
            ValueRead::Side(other) => {
                let t = argument_type(kb, st, other);
                (walk_type_deep_value(kb, &st.subst, &t), None)
            }
            ValueRead::TyperOnly(_) | ValueRead::Alias(_) | ValueRead::Misfit => continue,
        };
        // A test at a type that names no parameter of the clause (`colT(?x)` at `Tag`, `?x <=>
        // 5`) types the value there: a column at the parameter is then a mismatch the clause's
        // unification reports ("expected A, got Tag"), one refusal for the one fault.
        if clause_params_in(kb, rigids, &tested).is_empty() {
            return None;
        }
        // A check and a head's bound are read at the rigid parameter ([`record_check_test`],
        // [`settle_head_bounds`]): one at another parameter than the column's is the unification's
        // mismatch, and marks the value ([`ValueRead::Misfit`]).
        match test {
            Some((_, TestBy::Check | TestBy::HeadBound)) => return None,
            Some((demand, TestBy::Column)) => {
                at_column.get_or_insert((demand.clone(), tested));
            }
            None => {}
        }
    }
    let (span, context, expected) = match at_column {
        Some((demand, tested)) => (demand.span.or(Some(arg.span)), demand.context, tested),
        None => (
            Some(arg.span),
            TypeErrorContext::RuleColumn {
                relation: column.0,
                column: column.1,
            },
            ty.clone(),
        ),
    };
    // A check is read at a parameter itself alone: its sort's, through a bracket
    // (`block_members::lower_parameter_domain_goal`), or the one the clause's `SortDomain` guard
    // is at, bare ([`clause_domain_guard`]); not at a type built of it.
    let param = match expected.head(kb) {
        ViewHead::Var(_) => clause_params_in(kb, rigids, &expected).first().map(|&(_, param)| param),
        _ => None,
    };
    let guarded = |kb: &KnowledgeBase, param: VarId| {
        st.domain_guard
            .as_ref()
            .is_some_and(|guard| matches!(guard.head(kb), ViewHead::Var(Var::Global(g)) if g == param))
    };
    let proof = match param {
        Some(param) if guarded(kb, param) => ProofToWrite::GuardCheck,
        Some(param) if kb.is_canonical_type_param_var(param) => ProofToWrite::Check,
        _ => ProofToWrite::HeadBound,
    };
    Some(ClauseDisagreement {
        span,
        context,
        misfit: Misfit::Unproved {
            expected,
            proof,
            var: occurrence_var_name(kb, site, arg),
            column,
        },
    })
}

/// The type parameters of a clause `ty` names: each `(rigid, parameter)` of `rigids`
/// ([`settle_head_bounds`]) whose rigid or variable it holds, once each, in the order met.
pub(super) fn clause_params_in(kb: &KnowledgeBase, rigids: &[(VarId, VarId)], ty: &Value) -> Vec<(VarId, VarId)> {
    let mut out: Vec<(VarId, VarId)> = Vec::new();
    params_in_type(kb, ty, TestDepth::Value, &mut |_, var, _| {
        let pair = match var {
            Var::Rigid(r) => rigids.iter().find(|(x, _)| x.raw() == r.raw()),
            Var::Global(g) => rigids.iter().find(|(_, p)| p.raw() == g.raw()),
            _ => None,
        };
        if let Some(&pair) = pair {
            if !out.iter().any(|(x, _)| x.raw() == pair.0.raw()) {
                out.push(pair);
            }
        }
    });
    out
}

/// 077 S3b.6b++ — each variable `ty` holds where a test at `ty`, read at `depth`, reads a value's
/// part, with the depth it reads it at: through a type argument, a tuple's field, a function
/// type's part and an effect's, as [`typer_only_part_at`] walks a type.
pub(super) fn params_in_type(
    kb: &KnowledgeBase,
    ty: &Value,
    depth: TestDepth,
    found: &mut dyn FnMut(&KnowledgeBase, Var, TestDepth),
) {
    if let ViewHead::Var(var) = ty.head(kb) {
        found(kb, var, depth);
        return;
    }
    match extract_type(kb, ty) {
        TypeExtractor::Parameterized { base, bindings } => {
            let depth = depth.inside(kb, base);
            for (_, v) in &bindings {
                params_in_type(kb, v, depth, found);
            }
        }
        TypeExtractor::NamedTuple(fields) => {
            for (_, v) in &fields {
                params_in_type(kb, v, depth, found);
            }
        }
        TypeExtractor::Arrow { param, result, effects, .. } => {
            for v in [param, result, effects] {
                params_in_type(kb, &v, TestDepth::WholeType, found);
            }
        }
        TypeExtractor::EffectsRows(row) => params_in_type(kb, &row, depth, found),
        _ => {}
    }
}

/// A variable no position has fixed, at which a column reads nothing of its value: not a
/// parameter of a sort, which a citation fixes, nor the rigid a head's bound reads one at.
fn is_open_type_variable(kb: &KnowledgeBase, ty: &Value) -> bool {
    match ty.head(kb) {
        ViewHead::Var(Var::Global(g)) => kb.type_param_of_canonical_var(g).is_none(),
        ViewHead::Var(Var::Rigid(_)) => false,
        ViewHead::Var(_) => true,
        _ => false,
    }
}

/// 077 S3b.6b++ (decided with the user 2026-12-14, "Refuse in scopes too", "Yes, in 6b++") — what
/// [`demands_on_some_type`] refuses at a part checked only at load, read on a typing it does not
/// read: a scope's ([`settle_scoped_goals`]) and a query's copy. Each variable a column of some
/// type gives a value — the typing's own goals over facts (`some_args`), or the clause's, which
/// nothing typed (`some_typed`) —, with its refusal: one only a demand types, at a demand at such a
/// type; one other positions type, where no test narrows it short of the part
/// ([`judge_some_type_value`]). Every other demand in a scope says nothing (S3.5c).
fn typer_only_at_some_type(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    rigids: &[(VarId, VarId)],
) -> Vec<(u32, ClauseDisagreement)> {
    let mut found: Vec<(u32, ClauseDisagreement)> = Vec::new();
    let mut read: HashSet<u32> = HashSet::new();
    let mut some: Vec<(u32, Rc<NodeOccurrence>, (Symbol, Symbol))> = Vec::new();
    for SomeTypeArg { arg, column } in &st.some_args {
        if let Some(d) = arg.var_key(kb) {
            some.push((d, Rc::clone(arg), *column));
        }
    }
    let mut typed: Vec<(u32, (Symbol, Symbol))> = st.some_typed.iter().map(|(d, c)| (*d, *c)).collect();
    typed.sort_by_key(|(d, _)| *d);
    for (d, column) in typed {
        if some.iter().any(|(v, ..)| *v == d) {
            continue;
        }
        let arg = site
            .body(kb)
            .iter()
            .find_map(|node| var_occurrence_in(kb, node, d))
            .expect("a variable of some type is one the clause writes");
        some.push((d, arg, column));
    }
    for (d, arg, column) in some {
        if !read.insert(d) {
            continue;
        }
        if let Some(demand) = st.demand_only.get(&d) {
            let expected = walk_type_deep_value(kb, &st.subst, &demand.expected);
            if !typer_only_type(kb, &expected) && typer_only_part(kb, &expected).is_none() {
                continue;
            }
            found.push((
                d,
                ClauseDisagreement {
                    span: demand.span.or(Some(arg.span)),
                    context: demand.context.clone(),
                    misfit: Misfit::SomeType {
                        expected: Some(expected),
                        var: occurrence_var_name(kb, site, &arg),
                        column,
                    },
                },
            ));
        } else {
            match judge_some_type_value(kb, site, st, rigids, d, &arg, column) {
                SomeTypeVerdict::Narrowed => {}
                SomeTypeVerdict::Refused(misfit) => found.push((d, misfit)),
            }
        }
    }
    found
}

/// The first occurrence in `occ` of the variable `d` ([`ConstrainedArg::var_key`]).
pub(super) fn var_occurrence_in(kb: &KnowledgeBase, occ: &Rc<NodeOccurrence>, d: u32) -> Option<Rc<NodeOccurrence>> {
    if occ.var_key(kb) == Some(d) {
        return Some(Rc::clone(occ));
    }
    let expr = occ.as_expr()?;
    let mut hit = None;
    for_each_child(expr, |c| {
        if hit.is_none() {
            hit = var_occurrence_in(kb, c, d);
        }
    });
    hit
}

/// The columns the goal `goal` on `functor` reads from a clause of `own`: nothing for a goal on
/// another relation of its cycle, and the callee's, opened fresh at the goal's receiver bracket
/// (`Box[T = Int64].twin(…)`, [`rule_goal_columns_at_goal`]), for any other. A goal on its own
/// relation reads its columns as one type: while they are being read the goal reads nothing, and
/// each clause's column is the relation's.
fn rule_goal_columns_at(
    kb: &mut KnowledgeBase,
    own: Option<Symbol>,
    functor: Symbol,
    goal: &Rc<NodeOccurrence>,
    of: ColumnsOf,
) -> Option<GoalColumns> {
    if own.is_some_and(|f| same_rule_goal_cycle(kb, f, functor)) {
        return None;
    }
    rule_goal_columns_at_goal(kb, functor, goal, of)
}

/// A goal on a relation, with the columns the clause read it at ([`refuse_unfixed_relation_goals`])
/// and the goal's copies of its relation's sort parameters that stand at the clause's own instance
/// ([`at_the_clause_instance`]).
pub(super) struct CitedGoal {
    pub(super) functor: Symbol,
    pub(super) goal: Rc<NodeOccurrence>,
    pub(super) columns: Vec<(SlotKey, ColumnType)>,
    at_the_clause_instance: Vec<VarId>,
    /// The goal's copy of each type parameter its relation declares ([`GoalColumns::declared`]).
    declared: Vec<(Symbol, VarId, bool)>,
}

/// 060.1 §9 item 2 (WI-20261127-DAPCN S2) — A GOAL FIXES THE TYPES OF THE RELATION IT CITES, as
/// an operation's call fixes its type parameters ("same inference process as with operation",
/// §8.20). A variable of a column's type — the `?t` a head's bound writes (`tagV(?x: Wrap[T =
/// ?t])`), a slot it leaves unwritten, an open slot of an inferred column (`loads(?r)`'s `E` in
/// `Result[T = KB, E = ?]`, §8.21) — is fixed where the clause, once typed, holds it at a type:
/// through the goal's arguments, its receiver bracket, another of its goals, or a construction
/// that is a value at every instance of the slot (`n2(ok(value: "s"))`, §8.20,
/// [`ClauseConstraints::every_instance`]) — written at the goal or made a variable's value by a
/// `<=>` (`?l <=> [], lst(?l)`). One the clause's head reaches is the clause's own citation's to
/// fix ([`head_reached`]). The citing clause's own sort parameters are its own: one the goal's
/// bracket names (`Box[T = T].held(?b)` in `sort Box`), and those a goal on a relation of the
/// clause's sort leaves unwritten, which stand at the clause's instance
/// ([`at_the_clause_instance`]). Any other is a type nothing at the goal fixes: no type is read
/// off a value when the clause runs (§9, 077 S3.5e), so the goal is refused at load, naming the
/// column and the slot left open ([`open_slot_named`]).
///
/// A GOAL ALREADY REFUSED for what an argument writes — an argument, a call's result, a lambda
/// that does not fit its column — is not refused again for what that leaves open.
///
/// NOT HERE, each by a decision of §9's: a goal over a relation whose clauses are all facts
/// (§8.22 — such a relation has its type parameter only from S3); a column whose whole type is a
/// variable (no clause types it, and no check reads it); a sort's named requirement slot (`O` of
/// `Ranked[T = Int64, O = ?]`), which a citation fills only by writing it and is refused for
/// where it does not (§8.2); in a relation a guard bounds a parameter of, any variable but its
/// parameters no guard bounds — the requirement's routing reads such a goal, and a column's type
/// may reach the guarded parameter through its spec alone; and a goal under a negation or in a
/// branch of `|`, which the clause does not commit to and types for itself alone.
fn refuse_unfixed_relation_goals(
    kb: &mut KnowledgeBase,
    site: ClauseSite<'_>,
    st: &ClauseConstraints,
    cited: &[CitedGoal],
    disagreements: &mut Vec<ClauseDisagreement>,
) {
    if cited.is_empty() {
        return;
    }
    let reached = head_reached(kb, site, st);
    let every = every_instance_vars(kb, site, st);
    // The variables a `<=>` makes the value of something other than a variable (`?l` of `?l <=>
    // []`): an argument that is one fixes the column it is at, and is named after a free one.
    let defined = defined_by_a_value(kb, site);
    for CitedGoal {
        functor,
        goal,
        columns,
        at_the_clause_instance,
        declared,
    } in cited
    {
        if relation_of_facts(kb, *functor) {
            continue;
        }
        // A bracket on a relation that declares no type parameter is refused where it is
        // written (`refuse_unread_brackets`), once: the column it fails to fix is that refusal's.
        // MEASURED before this: `tagV[T = Int64](?x)` was refused twice, here as fixing nothing.
        if call_type_args_of(goal).is_some() && !relation_declares_type_params(kb, *functor) {
            continue;
        }
        let extent = occurrence_extent(goal);
        let refused_already = disagreements
            .iter()
            .chain(st.found.iter())
            .any(|d| d.span.zip(extent).is_some_and(|(s, e)| span_within(s, e)));
        if refused_already {
            continue;
        }
        let placed: Vec<VarId> = at_the_clause_instance
            .iter()
            .filter_map(|v| walked_var(kb, &st.subst, *v))
            .collect();
        // Each declared type parameter where it walks to a variable still, by name. In a relation a
        // guard bounds a parameter of, the requirement's routing reads its goals — a column's type
        // may reach the parameter through the guard's spec alone (`rule keep[A](?x: A) :- src(?x),
        // Show[A]`) — and only its parameters no guard bounds are held here (060.1 §1, §8.10).
        let cited_declared = declared;
        let declared: Vec<(Symbol, VarId, bool)> = declared
            .iter()
            .filter_map(|(name, copy, guarded)| Some((*name, walked_var(kb, &st.subst, *copy)?, *guarded)))
            .collect();
        let routed = relation_type_params(kb, *functor).iter().any(|(_, _, guarded)| *guarded);
        let mut open: Vec<(SlotKey, Value, Vec<VarId>)> = Vec::new();
        for (slot, column) in columns {
            let ColumnType::Of(ty) = column else { continue };
            // A column whose whole type is a variable no clause types says nothing; one whose
            // whole type is a parameter the relation declares (`rule g[A](?a: A, …)`) is typed,
            // at the parameter, and held as any column is.
            let unguarded_parameter = |v: VarId| {
                cited_declared
                    .iter()
                    .any(|(_, copy, guarded)| !*guarded && copy.raw() == v.raw())
            };
            if resolved_var(kb, ty).is_some_and(|v| !unguarded_parameter(v)) {
                continue;
            }
            let walked = walk_type_deep_value(kb, &st.subst, ty);
            let mut vars: Vec<VarId> = Vec::new();
            type_vars_outside_requirement_slots(kb, &walked, &mut vars, &mut HashSet::new());
            let among = |set: &[VarId], v: &VarId| set.iter().any(|x| x.raw() == v.raw());
            let unfixed: Vec<VarId> = vars
                .into_iter()
                .filter(|v| {
                    !among(&reached, v)
                        && !among(&every, v)
                        && !among(&placed, v)
                        && !kb.is_canonical_type_param_var(*v)
                        && (!routed || declared.iter().any(|(_, d, guarded)| !*guarded && d.raw() == v.raw()))
                        // A parameter the goal's bracket names and does not read is refused where
                        // the goal is routed; held here too, one bracket was refused twice, the
                        // second time telling the author to write the bracket they wrote.
                        && !declared.iter().any(|(_, d, guarded)| *guarded && d.raw() == v.raw())
                })
                .collect();
            if !unfixed.is_empty() {
                open.push((*slot, walked, unfixed));
            }
        }
        // The column named is one a free variable of the clause carries the open type into,
        // before one whose argument is a value — written, or a variable a `<=>` makes one —
        // which fixes the column it is at (§8.20) and nothing more, as an operation body's
        // citation names a free column ([`refuse_unfixed_citation`]). MEASURED before this:
        // `?x <=> wrap(v: []), pairW(?x, ?y)` named `pairW`'s `_1`, "not its arguments".
        let free_argument = |kb: &KnowledgeBase, slot: &SlotKey| {
            let Some((_, pos_args, named_args)) = goal.as_expr().and_then(expr_call_parts) else {
                return false;
            };
            let arg = match slot {
                SlotKey::Pos(i) => pos_args.get(*i),
                SlotKey::Named(k) => named_args
                    .iter()
                    .find(|(n, _)| kb.local_name_of(*n) == kb.local_name_of(*k))
                    .map(|(_, a)| a),
            };
            arg.and_then(|a| a.var_key(kb)).is_some_and(|d| !defined.contains(&d))
        };
        let chosen = open.iter().position(|(slot, _, _)| free_argument(kb, slot)).unwrap_or(0);
        if open.is_empty() {
            continue;
        }
        let (slot, ty, unfixed) = open.swap_remove(chosen);
        let column = match slot {
            SlotKey::Pos(i) => kb.intern(&crate::intern::positional_label(i)),
            SlotKey::Named(k) => k,
        };
        let named = open_slot_named(kb, &ty, &unfixed);
        let parameter = declared
            .iter()
            .find(|(_, d, _)| unfixed.iter().any(|v| v.raw() == d.raw()))
            .map(|(name, _, _)| *name);
        disagreements.push(ClauseDisagreement {
            span: Some(goal.span),
            context: TypeErrorContext::RuleColumn {
                relation: *functor,
                column,
            },
            misfit: Misfit::Unfixed {
                ty,
                slot: named,
                parameter,
            },
        });
    }
}

/// The variable `v` walks to in `subst`, where it walks to one.
pub(super) fn walked_var(kb: &mut KnowledgeBase, subst: &Substitution, v: VarId) -> Option<VarId> {
    let at = Value::term(kb.alloc(Term::Var(Var::Global(v))));
    let walked = walk_type_deep_value(kb, subst, &at);
    resolved_var(kb, &walked)
}

/// Is `inner` written within `outer`?
pub(super) fn span_within(inner: crate::span::SourceSpan, outer: crate::span::SourceSpan) -> bool {
    inner.source == outer.source && outer.span.start <= inner.span.start && inner.span.end <= outer.span.end
}

/// Where `occ` is written: its own span, or — for a node built off the source, as a query's goal
/// is, whose span is empty — the extent of what it holds that has one. `None` where nothing does.
pub(super) fn occurrence_extent(occ: &Rc<NodeOccurrence>) -> Option<crate::span::SourceSpan> {
    if occ.span.span.end > occ.span.span.start {
        return Some(occ.span);
    }
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
    if let Some(expr) = occ.as_expr() {
        for_each_child(expr, |c| children.push(Rc::clone(c)));
    }
    children
        .iter()
        .filter_map(occurrence_extent)
        .reduce(|a, b| {
            if a.source != b.source {
                return a;
            }
            crate::span::SourceSpan::new(a.source, a.span.start.min(b.span.start), a.span.end.max(b.span.end))
        })
}

/// The variables of the types the clause's head reaches, which the clause's own citation fixes
/// ([`refuse_unfixed_relation_goals`]): those of a head column the relation's columns give a type.
/// Not those of a column of SOME TYPE — the column of a relation whose clauses give it types with
/// no join (`mix(?x) :- tagV(?x)` beside `mix(?x) :- ?x <=> 5`) —, which a citation reads no type
/// at and so fixes nothing of; nor any of a head no goal cites — an entity's constructor, whose
/// rule clause a goal reads as the entity's construction. Read off the relation's columns where
/// they are read: while they are, the clause's reading reports nothing, and every head column
/// counts.
fn head_reached(kb: &mut KnowledgeBase, site: ClauseSite<'_>, st: &ClauseConstraints) -> Vec<VarId> {
    let ClauseSite::Rule { head, .. } = site else {
        return Vec::new();
    };
    let own = kb.head_functor(head);
    if own.is_some_and(|f| kb.is_entity_constructor(f)) {
        return Vec::new();
    }
    let reading = own.is_some_and(|f| kb.rule_goal_columns_in_flight.borrow().contains(&f));
    let own_columns = own.filter(|_| !reading).and_then(|f| rule_goal_columns_unopened(kb, f, st.columns_of));
    let slots: Vec<(SlotKey, TermId)> = match kb.get_term(head) {
        Term::Fn {
            pos_args,
            named_args,
            ..
        } => pos_args
            .iter()
            .enumerate()
            .map(|(i, a)| (SlotKey::Pos(i), *a))
            .chain(named_args.iter().map(|(k, a)| (SlotKey::Named(*k), *a)))
            .collect(),
        _ => Vec::new(),
    };
    let mut reached: Vec<VarId> = Vec::new();
    let mut seen = HashSet::new();
    for (slot, arg) in slots {
        let some_type = own_columns.as_ref().is_some_and(|columns| {
            columns
                .iter()
                .any(|(s, c)| *s == slot && matches!(c, ColumnType::Some))
        });
        if some_type {
            continue;
        }
        let mut keys: Vec<u32> = Vec::new();
        head_var_keys(kb, arg, &mut keys);
        for d in keys {
            if let Some(ty) = st.var_types.get(&d) {
                let ty = walk_type_deep_value(kb, &st.subst, ty);
                crate::kb::node_occurrence::collect_value_type(kb, &ty, &mut reached, &mut seen);
            }
        }
    }
    reached
}

/// The clause's variables a committed `<=>` makes the value of something other than a variable —
/// `?l` of `?l <=> []` — and, through a `<=>` between two variables, those one such is
/// ([`refuse_unfixed_relation_goals`]'s `held`). A goal under a negation or in a branch of `|` is
/// not the clause's, and makes none.
pub(super) fn defined_by_a_value(kb: &mut KnowledgeBase, site: ClauseSite<'_>) -> HashSet<u32> {
    let mut goals: Vec<Rc<NodeOccurrence>> = Vec::new();
    for g in site.body(kb) {
        conjuncts(kb, &g, &mut goals);
    }
    let mut defined: HashSet<u32> = HashSet::new();
    let mut aliases: Vec<(u32, u32)> = Vec::new();
    for g in &goals {
        let Some((functor, pos_args, named_args)) = g.as_expr().and_then(expr_call_parts) else {
            continue;
        };
        let unify = matches!(kb.builtin_of(functor), Some(crate::kb::resolve::BuiltinTag::Unify));
        let [a, b] = pos_args else { continue };
        if !unify || !named_args.is_empty() {
            continue;
        }
        match (a.var_key(kb), b.var_key(kb)) {
            (Some(x), Some(y)) => aliases.push((x, y)),
            (Some(x), None) | (None, Some(x)) => {
                defined.insert(x);
            }
            (None, None) => {}
        }
    }
    loop {
        let before = defined.len();
        for &(x, y) in &aliases {
            if defined.contains(&x) || defined.contains(&y) {
                defined.insert(x);
                defined.insert(y);
            }
        }
        if defined.len() == before {
            return defined;
        }
    }
}

/// The De Bruijn slots of the variables the head term `head` holds, at any depth.
pub(super) fn head_var_keys(kb: &KnowledgeBase, head: TermId, out: &mut Vec<u32>) {
    match kb.get_term(head) {
        Term::Var(Var::DeBruijn(d)) => out.push(*d),
        Term::Fn { pos_args, named_args, .. } => {
            let args: Vec<TermId> = pos_args.iter().copied().chain(named_args.iter().map(|(_, a)| *a)).collect();
            for a in args {
                head_var_keys(kb, a, out);
            }
        }
        _ => {}
    }
}

/// Whether every clause of `functor` is a FACT — no body and no type its head writes — a
/// relation of facts, whose goals §9 leaves to S3 (060.1 §8.22): its columns are the types its
/// values have, which S3 makes its type parameters. A clause whose head writes a type
/// (`rule n2(?r: Result[T = String, E = ?e]) :- true`, its body folded away) declares its
/// columns, as a rule does.
///
/// The clauses are the name's as a citation reads them, a rule's label first
/// ([`KnowledgeBase::clause_ids_of`]): read by head functor alone, a label named no clause, and a
/// citation by it (`tagL.takeN(5)` over `rule tagL: tagV(…) :- …`) passed for one of facts. A
/// name with no clause is no relation of facts.
pub(super) fn relation_of_facts(kb: &KnowledgeBase, functor: Symbol) -> bool {
    let clauses = kb.clause_ids_of(functor);
    !clauses.is_empty()
        && clauses.iter().all(|&rid| {
            kb.rule_body_nodes(rid).is_empty()
                && kb.rule_type_bounds(rid).is_empty()
                && kb.rule_type_params(rid).is_empty()
        })
}

/// The variables of `ty` but for those only a sort's named requirement slot holds (`O` of
/// `Ranked[T = Int64, O = ?o]`): a citation fills such a slot only by writing it, and is refused
/// where it does not (060.1 §8.2).
pub(super) fn type_vars_outside_requirement_slots(
    kb: &mut KnowledgeBase,
    ty: &Value,
    out: &mut Vec<VarId>,
    seen: &mut HashSet<u32>,
) {
    match extract_type(kb, ty) {
        TypeExtractor::Parameterized { base, bindings } => {
            let slots: Vec<String> = kb
                .named_requirement_slots(kb.canonical_sort_sym(base))
                .iter()
                .map(|s| kb.local_name_of(s.binder).to_string())
                .collect();
            for (key, arg) in bindings {
                let short = short_name_of(kb.local_name_of(key)).to_owned();
                if slots.iter().any(|s| *s == short) {
                    continue;
                }
                type_vars_outside_requirement_slots(kb, &arg, out, seen);
            }
        }
        _ => crate::kb::node_occurrence::collect_value_type(kb, ty, out, seen),
    }
}

/// The type of the dot `dot`, or of a lambda, typed as the dispatch walk types it, at the types
/// the clause has given its variables so far; `None` where it does not type — a receiver the
/// clause has not typed yet, or a refused one, which the dispatch walk reports.
pub(super) fn dot_value_type(
    kb: &mut KnowledgeBase,
    domain: Symbol,
    st: &ClauseConstraints,
    dot: &Rc<NodeOccurrence>,
) -> Option<Value> {
    type_in_the_clause(kb, domain, st, dot, None)
}

/// [`dot_value_type`] of a value that is typed as an operation's body is ([`typed_as_a_body_is`]). An
/// `if`, a `match` and a `let` are typed on a copy: typing a call writes on it how it is dispatched,
/// and the pass that types the rule's body does that, after a call that writes its own type argument
/// is told from one that reads the clause's requirement (`collect_covered_calls`). MEASURED on the
/// node itself: `?c <=> (let d = WeakOrd.compare[WeakOrd = DescMoney](?a, ?b)  d)` read the clause's.
fn lambda_value_type(
    kb: &mut KnowledgeBase,
    domain: Symbol,
    st: &ClauseConstraints,
    value: &Rc<NodeOccurrence>,
) -> Option<Value> {
    if matches!(value.as_expr(), Some(Expr::Lambda { .. })) {
        return dot_value_type(kb, domain, st, value);
    }
    dot_value_type(kb, domain, st, &copy_of_nodes(value))
}

/// `value` in nodes of its own.
fn copy_of_nodes(value: &Rc<NodeOccurrence>) -> Rc<NodeOccurrence> {
    let Some(expr) = value.as_expr() else {
        return Rc::clone(value);
    };
    let mut children: Vec<Rc<NodeOccurrence>> = Vec::new();
    for_each_child(expr, |c| children.push(copy_of_nodes(c)));
    if children.is_empty() {
        return value.rebuilt_expr(expr.clone());
    }
    crate::kb::simp_rewrite::reassemble(value, &children)
}

/// [`dot_value_type`] of `value`, which stands where one of type `expected` does.
fn type_in_the_clause(
    kb: &mut KnowledgeBase,
    domain: Symbol,
    st: &ClauseConstraints,
    value: &Rc<NodeOccurrence>,
    expected: Option<Value>,
) -> Option<Value> {
    let env = clause_typing_env(kb, domain, st);
    type_check_node_at(kb, &env, value, expected, NodePos::Value)
        .ok()
        .map(|r| r.ty)
}

/// The environment a value of a clause is typed in, at the types the clause has given its
/// variables so far.
pub(super) fn clause_typing_env(
    kb: &mut KnowledgeBase,
    domain: Symbol,
    st: &ClauseConstraints,
) -> TypingEnv {
    let mut types: HashMap<u32, Value> = HashMap::with_capacity(st.var_types.len());
    for (d, ty) in &st.var_types {
        types.insert(*d, walk_type_deep_value(kb, &st.subst, ty));
    }
    let mut env = TypingEnv::empty();
    env.set_debruijn_types(Rc::new(types));
    env.set_rule_scope(domain);
    env.mark_rule_body_dispatch();
    // A dot is a call, typed as the dispatch walk types one.
    env.as_fragment().unwrap_or(env)
}
