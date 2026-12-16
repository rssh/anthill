# The operation-call model

## Status

**The one design for how a call reaches its implementation and its dictionaries**, in an
operation body and in a rule body. Sections 1–15 describe the code as it runs (re-read against
it on 2026-12-16). **The direction is decided and not built** (the user, 2026-12-16): a dictionary
contains its operations, so that no method call queries for its member at run time (§16.2). Where
§1–§15 describe the shape that direction replaces, they say so. Section 17 lists what this document
used to say and what replaced it.

**Merged 2026-12-16.** `requirement-channel.md` (the rule-body side) was merged into this document
and is now a stub that maps its old section numbers to the ones here. The two were split by a
representation difference: eval held a dictionary as an arena handle and the resolver held a term.
WI-1045 removed that difference, and the split outlived it. Older documents and code comments cite
`requirement-channel.md §N`; the stub resolves them.

**Owns:** the dictionary's representation (§2); the staging invariant (§3); how a body reads its
requirements (§4); which member a dispatch runs (§5); how the typer classifies a call and the
insertion pass rewrites it (§6); instance resolution's interface (§7); requirements in rule bodies
(§8); the eval↔SLD crossings (§9); closures and functional values (§10).

**Does not own:** which provider a call gets, and which implementation of the provider answers.
Those are language meaning: `docs/kernel-language.md` §8.7, with proposals
[058](../proposals/058-modular-instances.md) (modular instances, the default rung) and
[078](../proposals/078-conditional-default-providers.md) (conditions before ranking, preferred
providers). Nor the surface of rule-body requirements, which is proposal
[060](../proposals/060-clause-level-requirements-and-typed-heads.md) /
[060.1](../proposals/060.1-written-rule-requirements.md).

**Companions:** `operation-call-model-examples.md` (worked scenarios — written for the retired
arena representation; read `construct_requirement(I, [subs])` there as `Dictionary(subs…,
impl: I)`), `supplier-question-map.md` (the supplier matrix), `spec-carrier-set.md` (the sort and
operation carrier), `068-implementation.md` / `060-implementation.md` (the rule-body weave as
built), `operation-call-model-brainstorm.md` (the original exploration).

---

## 1. The model in one paragraph

An operation declared in a sort with `requires X`, or with a `requires` of its own, is a function
over the dictionaries of those requirements. They are materialized by **parameter insertion**
(Scala `using`, GHC dictionary passing): the typer gives each operation named requirement
parameters, and every call supplies them through a requirements channel. A dictionary is an
ordinary first-order value naming its provider and holding the dictionaries of that provider's own
conditions (§2). A call to a spec operation through a dictionary runs the member the provider
supplies for that operation at the dictionary's application (§5). Selection happens while typing;
run time reads what the typer chose (§3). A rule declares its requirements as an operation does,
and each citation passes them; in its body they are logic variables (§8).

---

## 2. The dictionary

### 2.1 One value, three carriers

> **A dictionary is an impl symbol and its sub-dictionaries — an ordinary first-order value.**

```
Dictionary(sub₀ … subₙ₋₁, impl: P, at: SortView(Spec, K: V, …), labels: …)
```

- `impl: P` — the provider the instance resolved to.
- `subᵢ` — positional sub-dictionaries, one per slot of the layout (§2.3).
- `at` — the application the dictionary is for (`typing::dictionary_application_view`): the spec
  view of its ground bindings, `SortView(Spec, K: V, …)`, where `P` provides the spec at more than
  one application (WI-20261122-CXR5B), and only where those bindings are ground; and for a value's
  one-value provider, the value itself, a `Denoted` type (proposal 077 S3b.6b++,
  `relation::one_value_provider_term`).
- `labels` — a tuple's `TypeValue`, `Fillable` or `PartialEq` dictionary holds its components'
  labels (WI-20261116-411A7).

`at` and `labels` are declared accessors of the sort (`anthill.realization.runtime.Dictionary`),
set only where the instance needs them, and part of the identity. There is no closure, host handle
or second store in it.

**Today a dictionary holds no operations.** Which member a call through it runs is resolved at
every dispatch, from `impl` and `at` (§5) — a query during the evaluation of each method. The decided
direction is that it holds them, keyed by spec operation, resolved once where it is built (§16.2).

The one shape rides three carriers: a term (`TermId`, hash-consed in the KB), a value
(`Value::Entity`, in eval) and an occurrence (`Expr::Dictionary`, in the IR). All three present one
functor, one key set and one child list through `TermView`, and every reader goes through the view
or through `eval::dictionary::Dictionary::from_view`. The IR construction node *is* the
dictionary's constructor. σ, `eval::Frame::requirements`, `Closure::requirements`, `Value::OpRef`'s
`dict` and the reflect `Dictionary` face all hold the same value
(`eval::dictionary::Dictionary`, a validated wrapper whose `as_value` is the identity).

Three consequences, and they are the reason for the shape:

- **Matchable is not a property to add.** It unifies, fingerprints and indexes in the
  discrimination tree because a symbol tree is all it is.
- **No new carrier.** σ binds variables to values, so a logic variable can be bound to a
  dictionary.
- **No conversion at a crossing** (§9). Three walks build it from a resolved tree, each on its
  carrier — the typer's value walk (`typing::dictionary_of_tree`, `Dictionary::build_at`), eval's
  (`dictionary_of_tree_in`, which also forwards a `FromScope` node from the frame) and the term
  emission (`emit_tree_as_projection`) — and a change to the shape lands in all three.

**Storage is a separate decision.** "One representation" is about shape and identity — one
functor, one key set, one comparison — not about which store holds it. A dictionary is built fresh
and not interned: a conditional provision composes over type arguments, so the distinct
dictionaries follow the types that occur.

### 2.2 Identity, immutability, no partial dictionary

A dictionary has one identity, its content. It stays valid in σ after the interpreter that built it
is dropped, and two dictionaries compare by their keys and ordered children wherever they were
built. It is immutable.

**It is acyclic, and that is a policy, not luck.** No dictionary holds itself. A member recursing
on its own operation calls the member directly, forwarding its frame's requirements
(`apply_within(EqList.eq, …, [var_ref(__req_…)])`); a default body that dispatches a sibling reads
the dictionary it was entered with as `__req_self` and passes it on. So each sub-dictionary points
only at dictionaries built before it, and mutual recursion between defaults passes a dictionary
forward rather than storing it.

After typing there is **no partial dictionary**. Narrowing is done by one-way match at typing
(§8.3), and a fetch whose carried type is unreadable delays *before* composition starts, so what σ
holds is always ground.

### 2.3 The layout of the sub-dictionaries (WI-857)

A dictionary for spec `S` supplied by provider `P` bundles its sub-dictionaries in one order:

```
subs = [ S's own direct `requires` … ] ++ [ P's chain under the provision … ]
```

The **spec half** is `S`'s contract: what `requirement_at_sort(d, k)` indexes, and what a body
owned by `S` reads when a dispatch lands on the spec's own operation (its default). The **provider
half** is `P`'s evidence under the provision (`provider_dispatch_chain`): its own `requires`, the
provision's conditions, and then the `requires` of the members of a third sort the provision binds,
each at the slots `provider_dispatch_layout` records for it. `P == S` contributes one list, not
two — the shape of a parent-bundle dictionary (`build_concrete_dispatch_dict`), whose functor is the
callee's parent sort. A frame gets exactly the half owned by the operation it enters
(`impl_parent_of_op(target)`). `kb::typing::dict_layout` is the one owner.

*Why stated so plainly:* this document once said "one per impl's `requires`" in its pseudo-code
and indexed the spec's in its example, and the code split the same way. A carrier-keyed provision
whose provider declares no `requires` then built an arity-0 dictionary, and every spec with a
non-empty chain died at eval.

### 2.4 Locality

When provider `W`'s dictionary is built, a sub-goal that `W` itself provides resolves to `W`'s own
provision before any global search. Two coexisting `PartialOrd` + `Ord` bundles would otherwise tie
on `PartialOrd[C]`. The rule keys on the selected provider, never on caller scope, so it does not
make a program's meaning depend on its imports.

### 2.5 Absence: the marker

A dictionary can stand for an absence: no sub-dictionaries, over a marker functor minted for that
absence (`absence_marker_sym`), the reason kept in a KB side table keyed by the marker
(`KnowledgeBase::absence_records`, WI-865) rather than on the value — extra keys would break §2.1.
Every dispatching read refuses a marker (`marker_refusal`), naming why; `Dictionary.impl` returns it,
as an inspection.

Markers are made only where an absence is a run-time fact: a slot a value-only route recorded
absent (`BridgeSlot::Absent`, `dictionary_of_absence`), a host entry stand-in (`AbsenceRecord::StandIn`),
and a typed column's parameter at every instance (`every_instance_absence`, proposal 077 S3.3). A
requirement that does not resolve **at load** is refused at load (WI-20260925-4ZZKZ); it no longer
becomes a marker slot.

### 2.6 The reflect faces

| face | reads |
|---|---|
| `Dictionary.impl(d)` | the provider (a marker included) |
| `Dictionary.sub(d, i)`, `arity(d)` | the sub-dictionaries |
| `Dictionary.at(d)` | the application, `none` where it carries none |
| `Dictionary.resolveOp(d, Spec.op)` | the member a dispatch of `Spec.op` through `d` enters (§5), as an `OpRef` over `d` |
| `Dictionary.ops(d)` | every row of the **provider's** short-name table (§5.4), each resolved as `resolveOp` resolves it |

`ops` lists the provider's whole table — another spec's members, operations of no spec — not the
operations of the spec `d` is for, which the value does not record. §15 and §16 say what would fix
it.

---

## 3. Run time performs no typing

**After the typing pass, run time performs no typing operations** — no inference, no type
unification, no instance selection. Selection happens in the typing pass, and load routes every requirement to where it is
read (§6, §8). The run-time kernel is a few operations over already-resolved dictionaries:

| op | what it does |
|---|---|
| **bind** | put a dictionary a citation passes in σ (§8.2) |
| **copy** | the crossings (§9): install a σ value into `frame.requirements`, or hand an operation's dictionaries to the rule it cites |
| **project** | `sub(d, i)` |
| **check** | unify a passed dictionary against the clause's local row (§8.3) |
| **fetch**, **compose** | where a dictionary is still found from a value's **carried type** (`value_type_term`) — the SLD→eval bridge deriving a callee's chain at its argument types, a value-directed dispatch (WI-282) — select from the load-built provision tables, and compose a conditional provision's sub-dictionaries the same way. Proposal 060.1 §9 withdraws reading types off values in stages. |

Consequences:

- **The spec term is a typing-time object.** Run time executes a compiled dispatch record, never
  `Eq[T]`. Whether the carried type is *readable* is the operative condition, not whether `X` is
  ground.
- **A run-time `provides` tie is unreachable, not refused.** Overlap between provider heads is
  decided at load; two table entries for one carried type at run time is a loud defect. Two
  *suppliers* of one operation at one provider (its own member and its provision's binding) are not
  a `provides` overlap: they are refused where the dictionary is built (§5.3).
- **No run-time search over `provides`**: a table fetch cannot truncate.
- **A path projection is not a counterexample.** `requires Desc[T = x.E]` looks like typing at run
  time, but `x.E` names a member of the argument's carried type; projecting it is the fetch row one
  step further in.

One grandfathered exception: `resolve_bridge_requirements` runs `unify_types` when the SLD→eval
bridge derives a callee's chain at the argument types (§15, item 1).

---

## 4. How a body reads its requirements

### 4.1 Named requirement parameters

Requirement parameters are **named variables**, like value parameters. The typer synthesizes them
(`synth_req_names_of`, `synth_op_req_names_of`) and a body reads them by `var_ref(<name>)`:

1. `__req_self` — the dictionary the body is running under (the dispatching dictionary). "Self" is a
   naming convention only.
2. one name per slot of the operation's sort's `requires` chain, bound to the matching
   sub-dictionary of the dispatching dictionary;
3. one name per slot of the **operation's own** `requires` (`operation f[A](…) requires Desc[T = A]`),
   built at the call site (`build_op_scoped_dicts`) and carried on the call's `op_dicts` stamp.

A name, unlike a positional slot, is captured by a closure like any free variable — the reason
names were chosen over slots (§17).

### 4.2 The frame

```rust
struct Frame {
    op, expr, locals,
    requirements: SmallVec<[(Symbol, Dictionary); 2]>,   // requirement params by name
    …
}
```

An `apply_within` evaluates its requirements, then its arguments (the interpreter's await states
for an application hold both), resolves the member where the operation is a spec's (§5), and enters
it. At frame entry the dispatching dictionary is expanded into the callee's names
(`Interpreter::expand_dispatching_dict`): `__req_self` bound to it, and each chain name bound to the
sub-dictionary §2.3's layout gives the entered operation. A plain `apply` installs an empty
channel, so a body's `var_ref(__req_*)` read there fails loudly ("unbound in requirement position")
rather than silently.

### 4.3 Projection

Sub-dictionaries are positional and nameless (a provider's `requires` have no source names). The IR
has one projection primitive, `requirement_at_sort(d, k)` — the reflect `Dictionary.sub` — used at
call sites that pass a sub-dictionary of a dictionary in scope, and in constructions. A body's own
reads are `var_ref`s, the expansion having already named them.

### 4.4 Type arguments

A call's type arguments (`foo[T = Int64](…)`, proposal
[042](../proposals/042-explicit-type-parameters-on-operations.md)) ride the call's
`Expr::Apply.type_args` channel and are the typer's: it fixes them and builds the dictionaries they
determine. `frame.requirements` holds dictionaries only; no type argument is an entry of it.

---

## 5. Which member a dispatch runs

**Today this is answered at every dispatch**; the decided direction moves it to where the dictionary
is built, so a dispatch reads it (§16.2).

### 5.1 The question is §8.7's

A spec operation called through a dictionary over provider `P` runs **what `P` supplies for it**:
`P`'s own member, a provision's operation binding (`provides Desc[T = Leaf, describe = other]`), a
witness sort's member, or — where none is written — the spec's default body. Two suppliers are a
tie. This is `docs/kernel-language.md` §8.7's answer, the same one a call by name gets;
`supplier-question-map.md` is the matrix of 112 programs that holds the two routes to it.

### 5.2 One resolution, at the dictionary's application

The suppliers are found by the **spec operation's symbol**, never its short name, and at the
application the dictionary is for: a provider that provides one spec at two applications may supply
an operation apart at them (`W provides Tag[T = Foo, tag = tagFoo]` beside `Tag[T = Bar]`).

`typing::resolve_op_target_at(kb, provider, spec_op, application)` is the one resolution. Every
reader asks it at the application the dictionary carries (WI-20261025-MS797):

| reader | asks through |
|---|---|
| eval's dispatch (`Interpreter::dispatch_via_sort_ops_table`) and the reflect `resolveOp` / `ops` | `typing::resolve_dictionary_op(kb, dict, op)` — the dictionary's `at` |
| the SLD crossing (`dictionary_dispatch_target`) and the resolver's bridge for a call the typer classified with a dictionary (`classified_entry`) | `KnowledgeBase::member_through`, which reads the dictionary and asks `resolve_dictionary_op` |
| the typer, which has the resolved tree and not yet the value (`defaulted_call_target`, the dispatch arm's `through_spec_op`) | `typing::resolve_op_through_tree` — at `dictionary_application_view(tree)`, the `at` the built dictionary will carry |

A dictionary the reader cannot read as one (a deferred fact-term path) is resolved at its `impl`
alone, which is all that is read of it.

**One reader still asks the provider alone**: `CallClass::sibling_through_dictionary`, which the
resolver's reading of `neq` as `not(eq)` uses to find `eq` through the dictionary a `neq` call was
entered with (`neq_as_not_eq`). For a provider supplying `eq` apart at two applications it answers
`Refused` where eval answers at `at` (§15).

### 5.3 Where a refusal is raised

- **At load, where the dictionary is built.** A provider in the instance that supplies an operation
  twice is refused at the call that builds the dictionary — an operation's call
  (WI-20261025-7K84M, `instance_supplier_tie` through `build_dep_projection`) and a rule goal's
  clause dictionary (WI-20261025-MS797, `rule_goal_routes::fetch_at_goal`). It is refused whichever
  operation the callee dispatches: the dictionary answers every operation of its spec, and no
  default chooses between two texts of one provider (WI-861; decided with the user 2026-10-25).
- **At the call by name**, the same pair is refused where the typer meets it (WI-1012,
  `supplier_tie_error`).
- **At run time**, what is left: a dictionary that carries no `at` where the provider supplies
  apart (a binding that is no ground type), or one fetched when a clause runs. Eval raises
  (`EvalError::UndeterminedDictionaryDispatch`, `AmbiguousSpecOpDispatch`). The SLD crossing has no
  error channel: it leaves the call unreduced, and the clause reaches no definite answer.

### 5.4 The short-name table, and what is left of it

`SortOpsTable.by_impl` maps a provider to `short name → operation`. It was designed as the dispatch
rule (`sort_ops_table[dict.impl][op_short]`) and is **no longer one** (§17): one short name holds
one row, so a provider of two specs that both have `name` has room for one; and the member depends on
the spec operation and the application, not on the name. It is still widely read
(`sort_ops_lookup`, `sort_ops_for_impl`): by the supplier walk itself (the provider's own member is
looked up by short name, `carrier_own_op`), the typer's dispatch match, `instance_supplier_tie`,
`spec_op_backed_by`, `Dictionary.ops`' enumeration, and several load checks.

The same struct holds a second map, `eq_dispatch` (value-head functor → the carrier's `eq`), built at
load (`load::build_eq_dispatch_index`). Its run-time readers by a value's head went with
WI-20261105-CBRD2 part 5r; it is still read as the predicate `is_eq_dispatch_target` ("is this
operation some carrier's `eq`?"), by the typer's and load's checks and by the resolver
(`body_less_bool_relation`).

---

## 6. Classifying a call, and the insertion pass

### 6.1 Two passes

| pass | input | output |
|---|---|---|
| **typer** | a parsed body (spec operations by name) | a typed body + a classification stamped on each call (`CallClass`) + per-operation requirement metadata |
| **requirement insertion** (`req_insertion::run`) | typed body + classifications | `apply_within` with its requirements channel filled, `var_ref`s to requirement parameters, projections, constructions |

They are kept apart so that generated code can be emitted in spec-operation form and elaborated by
the same pass, an alternative elaboration (another codegen target) can replace insertion without
touching the typer, and the typed-but-unelaborated body stays a readable IR. External tools read the
classifications directly (`node_occurrence::visit_classifications`).

### 6.2 The classes

| `CallClass` | the call | what insertion emits |
|---|---|---|
| `PinNow` | a spec operation pinned to a member whose sort has no `requires` | a plain `apply` of the member |
| `ConcreteApplyWithin` | pinned to a member whose sort has `requires`, or a direct call of such an operation | `apply_within(member, args, [the dictionary built from the resolved tree])` |
| `DeferToRequirement` | the instance is a requirement in scope (an open type parameter, or reached through `requires`) | `apply_within(spec op, args, [var_ref / projection of that slot])`; eval resolves the member (§5) |
| `DeferToDictionary` | a call dispatched through a dictionary expression evaluated where it runs: a spec default body's call of a sibling (`var_ref(__req_self)`, the dictionary the default was entered with), or a call in a lambda body at the type of its unannotated parameter (`__ctx_…`, §10.1) | `apply_within(spec op, args, [that expression])` |
| `OnInstance` | a call on a value of an abstract type (proposal 073 §2) | the member the value's own dictionary names (`dispatch_on_instance`) |
| `EtaOpRef` | a bare operation reference used as a function value | an `OpRef` minted with its dictionary (§10.2) |
| `UnresolvedSpecOp` | no candidate, a spec parameter left abstract | the refusal `MissingRequiresForSpecOp` |

A spec-op call's dispatching dictionary is `requirements[0]`; an operation's own `requires`
(§4.1, item 3) ride beside it on the `op_dicts` stamp. In a rule body the same classes are decided
once per call (§8.5), and a call a declared requirement covers is woven (§8.2).

### 6.3 Coverage

Bodies can call operations of other sorts that have requirements of their own, so a body's needs are
found by walking it. Every requirement a body's calls need must be covered — by the enclosing sort's
or operation's `requires`, by a requirement the clause declares, or by construction at a concrete
instance — or the call is refused at load (§14). Inference of `requires` from bodies (GHC's
signature inference) is not done: `requires` stays written, and the walk validates it.

### 6.4 Why a separate channel, not leading arguments

Requirements are not folded into `args` (Scala/Lean/GHC style) because a separate channel lets
re-derivation and debugging operate on requirements without repartitioning arguments, lets each
codegen target render it in its own idiom, and keeps "this is a requirement" visible to reflection.
Bodies read requirements by `var_ref`, so generic bodies still hash-cons across instantiations;
concrete call sites differ by the dictionary they carry, as any IR with embedded constants does. A
side table keyed by `TermId` was rejected: hash-consing merges identical calls in different
requirement scopes.

---

## 7. Resolution

### 7.1 Interface

```
resolve(goal: SortGoal, scope: ResolutionScope) -> ResolutionResult

ResolutionResult  = Resolved(ResolvedRequiresNode) | NoMatch | Ambiguous | Undecided | Cyclic
ResolvedRequiresNode
                  = Leaf        { impl_sort, spec_sort, bindings }
                  | Conditional { impl_sort, spec_sort, bindings, sub_resolutions }
                  | FromScope   { scope_index, … }      // a requirement already in scope
```

A goal is first matched against the requirements in scope (a `FromScope` node is forwarded, not
built). Otherwise it is matched against the provisions (`collect_provides_candidates`), with a
condition of the provision (`provides X[…] :- goals`, as `SortedSet`'s `provides Set[T = T] :- O: Ord[T]`)
resolved as a sub-goal. The resolved tree is what §2's dictionary is built from and what §8's fetch
composes.

### 7.2 Which provider

When several provisions match, which one answers is language meaning, not this document's:
`docs/kernel-language.md` §8.7 — conditions before ranking (078 S0), the default rung (058),
preferred providers (078 S1), a bracket naming a provider (`f[Spec = W](…)`, 058 §3.3). An unbroken
tie is a load error naming the candidates.

### 7.3 Termination and diagnostics

A conditional provision can recurse (`Eq[F[T]] :- Eq[F[T]]`). Resolution keeps a stack of
in-progress goals and answers `Cyclic` on a repeat — conservative, like Haskell without
`UndecidableInstances`. Each failure is reported at the call or requirement that introduced it:
`NoMatch` ("no impl provides …; declare `provides …` on the carrier or a witness sort, or add
`requires …` in scope"), `Ambiguous` naming the candidates, `Cyclic` naming the path, `Undecided`
where nothing is absent and nothing decided.

---

## 8. Calls in rule bodies: a rule declares its requirements

> **A rule takes a dictionary only where it declares one, as an operation takes one only where it
> writes `requires`** (proposal [060.1](../proposals/060.1-written-rule-requirements.md), decided
> with the user 2026-11-04; kernel-language §5.3). A dictionary in a rule body is a logic variable,
> bound in σ.

### 8.1 Declaring

A rule declares a requirement with a type parameter on the head's introducer and a guard naming the
spec at it:

```anthill
rule cmp[A](?a: A, ?b: A, ?c) :- WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)
rule cmp2[A](?a: A, ?b: A, ?c) :- require WeakOrd[T = A], WeakOrd.compare(?a, ?b, ?c)
rule cmp3[A](?a: A, ?b: A, ?c) :- require up: WeakOrd[T = A], up.compare(?a, ?b, ?c)
```

The keyword form is the same guard; the named form is called through (`up.compare`) and bound by a
citation's bracket (`cmp3[up = Descending](1, 5, ?c)`). Several requirements at one parameter read
as an operation's `requires` lines: unnamed ones of one instance beside a named one are that one, two
names are two dictionaries. A declared requirement holds its spec's `requires` chain, as an
operation's does. A rule of a sort holds the requirements its sort states, at the sort's own
parameters.

**Nothing is inferred.** A requirement a body call or goal needs is found **at load by one search**,
as for an operation call: in the requirements the clause declares (directly, or through a conditional
`provides` built from them) and in the program's provisions. At a concrete instance it is built from
the provisions and nothing is declared for it (`rule ints(?c) :- cmp(1, 2, ?c)` answers through
`Int64`'s `WeakOrd`). Where the search finds nothing, the clause is refused at load, naming the
introducer and guard to write. `SortDomain` is the one exception: a rule takes it with no line
written (proposal 077 S3b.6b+).

**Removed** (060.1 §5): `require[X]`, `?d = require[X]` and the check-only `requires(X)` as rule-body
goals, and the kernel's dictionary read written by its name (`LoadError::WrittenFindDictionary`).
Each is a load error naming the forms above. The inference of a rule body's requirements from its
calls (WI-20260925-P7VP4) is withdrawn with them.

### 8.2 Passing: a citation supplies what the rule declares

A declared requirement is a column the clause takes: the typer installs a read of it
(`install_rule_provider_dictionaries`), and **each citation fills it**.

- **A rule-body goal** passes its callee's requirements through the citation marker
  `__within_requirements(goal, callee, ?f)` (WI-20261102-ATVC1, `route_rule_goal_requirements`), one
  slot per position of the callee's layout: the requirement the clause declares at the goal's
  instance, or one its sort states; on a goal of the clause's own relation at its own column types,
  what the clause took, handed on down the recursion; or a dictionary built at load where the goal's
  bracket or arguments fix the instance (`Wrap[T = Int64].el(?x)`, `cmp(1, 2, ?c)`). Nothing else:
  the callee never sees its caller's dictionaries implicitly ("replace, not inherit").
- **An operation body's citation** of a rule passes its own `requires`, or a dictionary built at load.
- **A citation fixes the clause's declared type parameters** at the citing call's instantiation, as an
  operation call's are, by its bracket, its arguments' types or the expected type; a dictionary it
  passes is the requirement's, whatever the value's own type.
- **A requirement no caller passes, or at a type no head column reaches, is refused at load** (proposal
  073 §6.2): a query `keep(?x, ?r)` over `rule keep[A](?x: A, ?r) :- …` is refused, `keep(1, ?r)`
  passes `Int64`'s instance. A query is typed where it is read, as a rule body's goal is, and its
  bracket binds what the relation declares.

A body call covered by a declared requirement carries its dictionary variable in its requirements
channel (`Expr::ApplyWithin`, the call **woven**). `TermView` reads a woven call through its reflect
twin's head, `anthill.reflect.Expr.apply_within` (WI-20260910-FDPJ8), and `is_unreduced_op_call`
counts a surviving `ApplyWithin` as unreduced. Where the typer pinned a call, it carries the
dictionary it built (`ConcreteApplyWithin`), and no read is installed for it.

### 8.3 At run time — determined, never chosen

Load decides where each requirement comes from; run time reads it (060.1 §4). The read is a
**function, never a generator** (058 §3.10): the instance was selected at typing by **one-way match**
— only provider variables may bind; a match that would instantiate a query variable is no match.

**Check (WI-860): two derivations of one relation must agree.** A dictionary a citation passes is
checked against the clause's local row where that row is unique; disagreement is a loud error. A
passed dictionary decides only where the local derivation cannot (`Unresolvable` / `Ambiguous`,
WI-855 — a provider named in a bracket upstream).

Each element a guard writes selects the instance (`Sp[C = A, P = Int64]` reads the provision at
`P = Int64`); an element left unwritten or written as a variable does not discriminate. A guard at a
spec with a carrier at two parameters names both, and its read waits until each is known.

### 8.4 The clause environment a condition is routed in (decided 2026-10-21)

A condition is routed at a citation by the type of its witness. Decided with the user on
WI-20261013-GGXCX, built by WI-20261013-WF14Z (`068-implementation.md` §6.2):

- **A clause is typed as a whole**, as an operation body is: one substitution over its variables,
  in any order of its goals, from every position that declares a type.
- **The enclosing sort's parameters, a named requirement's slot included, are variables of the
  clause that a citation fixes, and rigid in its body.** In
  `sort Box { sort T = ?; requires O: WeakOrd[T]; entity box(a: T, b: T) }`,
  `rule order(?p, ?c) :- ?p <=> box(a: ?x, b: ?y), WeakOrd.compare(?x, ?y, ?c)` types `?p` at
  `Box[T = t, O = o]` and its condition at `WeakOrd[T = t]`, which `o` answers. A body that fixes
  `T` is refused.
- **A rule's declared type parameter is rigid in its body**, and a guard's variables are quantified
  (060.1 §9, built through its S3; 077 S3.4).

### 8.5 One classification per call (decided 2026-10-31)

Every rule-body call that owes a dictionary has **one** class, read by the typer's refusal, its pin
and the weave, wherever the call is written (decided with the user on WI-20261013-RYDNV):

| class | when | what happens |
|---|---|---|
| pinned | every element of the instance is concrete | selected at load and stamped (`op_dicts`); not woven; no provider is a load error |
| supplied | an element is a type parameter of the clause, and a requirement the clause declares (or its sort states) answers it | woven; each citation fills it (§8.2) |
| refused | an element is open and nothing declared answers it | load error, naming the introducer and guard to write |
| value-directed | the callee is unknown at load (a dot on a receiver no position types, WI-282) | no read; dispatched by the value |

**The instance a call does not fix is held to the provisions with its open parameters rigid**
(decided 2026-10-31): a provision answers only where the requested instance conforms to it for every
type an open parameter could be. One provider does not pin a parameter the call leaves open: it is no
evidence, and a provider a later load adds would turn the call into a refusal.

Proposal 060.1 §9 withdraws reading a type off a value in stages (S1–S5; "nothing read off a value",
S4, is not built): what is still read off a value at run time is listed there.

### 8.6 Non-goals

- The dictionary is **not a head argument** — that changes arity and indexing and breaks a rule
  cited as a relation (proposal 052). It is a column only the citation marker fills.
- **No selection** at a rule-body requirement beyond what a citation's bracket names (058 §3.3).

---

## 9. The crossings

- **SLD→eval** (`bridge_op_to_eval` → `call_op_bridged`). Where the clause holds a dictionary for
  the callee's requirement, its σ value is installed into the callee's `frame.requirements`; a call
  the typer classified enters with the dictionary on its stamp (`classified_entry`); otherwise the
  bridge derives the chain at the argument types (`resolve_bridge_requirements`, the §3 exception).
  A dictionary dispatched through at the crossing selects its member as eval would (§5.2), and the
  member's own chain is the dictionary's subtree, carried one hop further (`WovenDispatch`,
  WI-20260909-NAR1X).
- **eval→SLD**: an operation body's citation of a rule passes the dictionaries load routed to it —
  its own `requires`, or ones built at load — through the citation marker at the citation's root
  goal (§8.2; 060.1 §4).

A dictionary is immutable and lives in σ, so under `Branch` / `Suspension` (proposal 027.2) each
branch's σ has its own dictionaries for free, with no undo registration.

---

## 10. Closures and functional values

A functional value — a value of an arrow type `(A) -> R` / `Function[A, R]` — has two carriers. The
language treats them as interchangeable at an arrow type (WI-784): `List.map(xs, inc)` and
`List.map(xs, lambda x -> x + 1)`.

### 10.1 `Closure` — a lambda

```rust
struct Closure {
    param_pattern: Rc<NodeOccurrence>,
    body:          Rc<NodeOccurrence>,
    env:           SmallVec<[(Symbol, Value); 4]>,          // captured values
    requirements:  SmallVec<[(Symbol, Dictionary); 1]>,     // requirement scope at creation
    written_in:    Option<Symbol>,                         // the operation whose body wrote it
    …
}
```

A closure runs in the requirement scope where it was **created**, not where it is invoked: entering
it sets `frame.requirements = closure.requirements`. This is the one exception to "the callee's
requirements come from the call's channel", and it is what lexical scoping requires.

The one thing an application hands a closure is the lambda's **own** requirement: the context of
its inferred ∀ (kernel-language §4.4), what a call in its body needs at the type of an unannotated
parameter. Those dictionaries are built at the application's types, keyed by the lambda's slot names
(`__ctx_…`), and added to `closure.requirements` — a handed dictionary in place of a captured one
under the same name. In a typed body they ride the application's `closure_dicts` stamp (chosen once
the walk has solved the use's type). A reference handed on unapplied is typed into
`lambda y -> f(y)` carrying them. A lambda written in a rule is proved by the resolver and reaches
eval as an occurrence, made a closure where it is applied.

A closure lives in an arena behind a handle and is **opaque** to `TermView` (`ViewHead::Opaque`): it
does not unify or index structurally, and its identity is its slot.

### 10.2 `OpRef` — an operation as a value

`Value::OpRef { op, dict, named, spread_labels, op_reqs }`: a top-level operation named in value
position (WI-275), with the dictionary it needs captured **at mint**, in the eta site's frame
(WI-420) — an eta'd reference escapes to a foreign frame, so it cannot inherit. `named` is the
operation the call named where `op` is the member it resolved to (`Dictionary.resolveOp` sets it, so
the layout is read against the right spec, WI-857). `spread_labels` are the labels of the tuple slot
it was lifted into (WI-1087; rule 6 of proposal 002). `OpRef` is **structural**: `TermView` gives it a
head and declared keys (`opref_shape`), and it unifies, indexes and dedups as a fact.

---

## 11. Effects and requirements

1. **Spec / member compatibility**: a member's effects are within the spec operation's row,
   checked where the member is declared.
2. **A call dispatched through a requirement** (`DeferToRequirement`) contributes the spec
   operation's row: the typer does not know which member runs, so it takes the upper bound.
3. **A pinned call** contributes the member's own effects (`effects_of_pinned_call`, WI-365) — a pure
   consumer of an effectful override is refused — including a binding reached through the subtype
   relation (WI-20261025-ZAWX9).
4. **A default body** is typed once against the spec's row for the spec operations it calls; a
   provider inheriting it pays that row.

---

## 12. The host boundary

The model assumes every body runs in a frame whose `requirements` a caller's `apply_within` filled.
The outermost call comes from the host, and the **typed host call** stands in for that caller.

### 12.1 A host call is typed → `Interpreter::call(qname, &[HostValue])`

A host call is typed as the same call written in an operation body (proposal 074 §1.4):
`op(x1, …, xn)`, each `xi` a local at the type the host holds its argument at, typed where an
operation body is (the enclosing operation is the host's, `anthill.host.call`, which requires
nothing). The typer fixes the call's type parameters and builds its dictionaries, the parent sort's
same-sort chain included (`sort Main { requires anthill.cli.Main; … }`), and the typed call runs with
each `xi` bound to its value. Nothing in it is chosen by a value.

A `HostValue` is a value with the type it is held at. `HostValue::typed(value, ty)` states the type;
what `call` returns is one, at the type the typer gave the call; `HostValue::from(value)` (and
`HostValue::all(&values)`) is a value at the type it reads as (`interp.host_value(v)` computes it): a
scalar at its sort, a construction at its sort with the arguments its fields fix, a name at `Symbol`
(at `Type` where the parameter takes one), a run-time handle at its reflect sort (`KB`, `FactRef`,
`Substitution`, `OpRef` where the parameter takes one), a function value at its operation's arrow. A
value whose type says more than its value — an existential's slot, an opaque sort's carrier, a label
in a type parameter — is passed as the call that made it returned it, or at a type the host states:

```rust
let set = interp.call("pkg.Driver.mkByLength", &[])?;              // at MySet[T = String, O = ByLength]
let aa = Value::Str("aa".into()).into();                            // at String
interp.call("pkg.Bulk.has", &[set, aa])?;                           // reads s.O = ByLength
```

A call's bracket is written as a body writes it, each entry a key or a position with a type the
host holds, and read by the typer as there:

```rust
let through = /* the type NonMonotonicStore */;
interp.call_bracketed("anthill.persistence.Store.persist", &[(Some("Store"), through)], &[s, f, m])?; // Store.persist[Store = NonMonotonicStore](s, f, m)
interp.call_bracketed("pkg.zeroOf", &[(Some("X"), int64)], &[])?;                                   // zeroOf[X = Int64]()
```

`call` is the call with no bracket. A host function no operation declares has nothing a bracket
binds, and a call with one is refused.

Handed over bare, the set is at `MySet[T = String]`, `O` open, and `has` is refused naming `O`: the
value was built with a provider the call cannot read (kernel-language §5.2, the existential return).
A result typed at a spec is the instance a body holds; `interp.carried(v)` opens it to its carrier's
value.

What the typer refuses about the call, and a requirement it parks for the report after every body is
typed, is refused before anything runs (`EvalError::HostCallRefused`), in the sentence the same
call's load error has in a body: `zeroOf()` over `zeroOf[X]() -> X requires Additive[T = X]` names
`X`, `add2(7, 2, 3)` over `add2(x: Additive, …)` names `add2.x`. An operation with no declared
signature (a host function registered by key) has nothing to type and is called with the values.

### 12.2 A parent sort's requirement at its own parameter

When the parent sort declares `requires X[…]` at a type parameter of its own (`sort Main { sort
State = ?; requires WorkItemStore[State]; … }`), the arguments' types fix it, as for the same call in
a body. The host hands the store's cell at `Cell[V = WIS]`, the type
`FileBasedWorkitemStore.open` answers the state at, which fixes `State = WIS`, and
`WorkItemStore[State = WIS]` is built from `FileBasedWorkitemStore`'s provision:

```rust
let wis = interp.call("anthill.todo.store.FileBasedWorkitemStore.open", &[store.into()])?; // at WIS
let cell_ty = /* Cell[V = <wis.ty()>] */;
let cell = HostValue::typed(Value::Cell(interp.alloc_cell(wis.value)), cell_ty);
interp.call("anthill.todo.Main.main", &[args.into(), cell, agent.into()])?;
```

A cell handed bare leaves `State` open, and the call is refused naming the `WorkItemStore` it owes. A
host hands an operation no dictionary by hand. `Interpreter::alloc_dictionary_unchecked` builds a
dictionary value for fixtures that drive the value carrier (a projection reading slot `k`,
`Dictionary.impl` reading a symbol back); it is no way to pass one. A host's pre-call question for a
bracket `[Spec = W]` is `typing::dictionary_at_selection` (WI-20261127-3R78F).

---

## 13. Codegen

Each target renders the requirements channel in its idiom — Rust an explicit parameter or
monomorphization where the type is ground, Scala `using`, C++ an extra parameter, a dynamic target a
positional argument. The KB stays canonical (one body per spec operation); each codegen pass
chooses its surface.

---

## 14. Invariants

1. **No silent dispatch.** Every spec-operation call is pinned, dispatched through a requirement in
   scope, dispatched on an instance, or refused at load with a diagnostic.
2. **Selection is static.** Every instance is selected at typing; run time fetches, composes and
   checks (§3).
3. **One answer to which member runs**, at the dictionary's application, for every reader (§5.2) —
   one reader does not hold to it yet (§15 item 2).
4. **Two suppliers are refused where the dictionary is built** (§5.3), not resolved by a default.
5. **Coverage.** A body's requirements are covered by its sort's or operation's `requires`, the
   clause's requirements, or construction at a concrete instance (§6.3).
6. **Requirements resolve by global symbol**, not by namespace: `requires X` is a constraint, not a
   name reference, and needs no import.
7. **A closure runs in its creation scope** (§10.1), plus the dictionaries of its own inferred ∀
   handed by the application.

---

## 15. Open

1. **The bridge's dispatch-time `unify_types`** (`resolve_bridge_requirements`, §3's exception).
   WI-20260909-S8CBV closed its projection half — a `requires Desc[T = x.E]` is δ-grounded against
   the argument before σ. Open is **forwarding**: where the receiver is the caller's own abstract
   parameter, the dictionary can come only from the caller's slot, which needs the callee's neutral
   re-keyed to the caller's argument; until then a caller that repeats the requirement supplies it
   and one that does not is refused at load (`build_op_scoped_dicts`' `caller_covers` gate).
2. **`CallClass::sibling_through_dictionary` asks the provider alone** (§5.2): the resolver's `neq`
   read as `not(eq)` finds `eq` through `resolve_op_target_checked(provider, eq)`, not at the
   application the dictionary is for, so a provider supplying `eq` apart at two applications is
   `Refused` there where eval answers.
3. **`Dictionary.ops` lists the provider's whole table**, not the operations of the dictionary's
   spec (§2.6). The value does not record its spec; §16.2 would.

---

## 16. Redesign — direction decided, not built

**Status: the direction of §16.2 decided by the user 2026-12-16; not built, not filed.** Nothing in
this section describes the code.

### 16.1 The problem: four structures for one question

"Which code runs, with which environment" is answered by four structures:

| structure | holds | observable |
|---|---|---|
| the dictionary value (§2) | which provider, its sub-evidence, `at` | a term |
| `SortOpsTable` (§5.4) | provider → short name → operation | a Rust map, keyed wrong |
| the supplier walk (§5.2) | own member / binding / witness / default, per application | recomputed at every dispatch, invisible |
| `OpRef` and `Closure` (§10) | code + environment | `OpRef` a term, `Closure` opaque |

Each arrived through its own ticket. The run time is observable only in part: which member a
dispatch will run is computed, not stored anywhere a query can read.

A dictionary is a **defunctionalized closure** — `impl` is the label, the sub-dictionaries are the
captured environment, and the method table is defunctionalization's `apply`, which today runs at every
call. The members are ground operation symbols, so nothing forces them out of the value: putting them
in it removes the `apply` from run time.

### 16.2 The dictionary contains its operations

**Direction (user, 2026-12-16):** a dictionary that does not contain its operations makes every
method call a query at run time. That is what runs today: each dispatch through a dictionary walks
the provider's suppliers (§5.2); measured, the walk made a defaulted dispatch about 1.3 µs slower and a
body-less one about 0.85 µs slower (`resolve_op_target`'s cost note). It also contradicts §3: run time performs no
selection, yet it selects a member at every call.

So a dictionary holds its members, keyed by the spec operation's symbol, resolved once where it is
built:

```
Dictionary(sub₀ … subₙ₋₁, impl: WT, ops: {Tag.tag: WT.tagFoo, Tag.sibling: WT.siblingFoo})
```

- A member is an **operation symbol**, ground like `impl` — not a closure and not an `OpRef` (an
  `OpRef` over the dictionary itself would be a cycle). The dictionary is its members' common
  environment, as it is the frame's `__req_self` today.
- **Dispatch is a field read.** `resolveOp` reads one entry, and `ops` reads all of them, exactly the
  spec's operations (fixes §15 item 3). The keys say which spec the dictionary is for.
- **`at` has nothing left to do at dispatch**: the application is read once, at construction, where
  the tree has it. The three readers of §5.2, and §15 item 2's fourth one, become one read.
- **Refusals move to construction**, where 7K84M already resolves every bound operation to find ties
  (`instance_supplier_tie`) and today discards the answers. A tie or a gap is a load error where the
  dictionary is built.
- **Printing a dictionary shows what will run**, which is the observability this section is for.

**Load order is the constraint to solve.** What a provider supplies depends on bodies and host
mappings a load is still setting while its typer builds dictionaries (the reason the walk is per call
today, `resolve_op_target`'s cost note). The members must be resolved after those are set — the
typer's term emission would emit the members once they are, or a pass would fill them before the
first dictionary is read.

**Cost**: every dictionary value carries its spec's table. Dictionaries of one instance are equal, and
a term carrier hash-conses them; a value built at run time (a fetch) builds its table once per fetch.

### 16.3 Rejected: the methods as a relation beside the dictionary

`supplies(P, Spec.op, Member)` facts in the KB, with the dictionary naming its provision row (`P`)
instead of `impl` + `at`. Observable through `anthill query`, and small values. Rejected because it
keeps a lookup at every method call — an indexed one, but a query during the evaluation of each
method, which is what 16.2 removes.

### 16.4 One callable value

Lift each lambda to an anonymous operation with a minted symbol (its defunctionalization label).
A closure is then `(op, env, dict)` — the shape `OpRef` already has — with `env` as named fields, and
`OpRef` and `Closure` merge into one structural value. A captured `Cell` or `Stream` stays an opaque
leaf inside an otherwise observable closure. What a closure needs for structural equality — the body
up to renaming of bound variables, or comparison by the lambda's site — the minted symbol gives.

### 16.5 What is hard

- **Every producer and comparison of a dictionary moves together**: the three walks of §2.1 (the
  typer's term emission, the value walk, eval's), the run-time fetch, the Hash/Eq bridges, the reflect
  faces, `from_view` / `from_value` (§2.1 is one representation; `ops` becomes a declared key).
- **The members of the provider half**: a member entered through the dictionary reads its own chain
  from the sub-dictionaries (§2.3); the table names the member, and the layout is unchanged.
- **Load order** (16.2).
- **Lambda lifting** must keep a closure's lexical requirements (§10.1) and `spread_labels`.
- **Scaland** follows the representation.

---

## 17. Superseded — what this document said, and what replaced it

| it said | replaced by |
|---|---|
| a dictionary is `Value::Requirement(RequirementHandle)`, a refcounted `RequirementSlot { functor, requirements }` in a per-interpreter `RequirementArena`, identity `(arena, raw)`; built by `construct_requirement(impl, [subs])` | WI-1045: the ordinary value `Dictionary(subs…, impl: S)` (§2.1); the construction node is the dictionary's constructor |
| the conceptual `ResolvedSortNode` = `RequiresNode` (typer) = `RequirementSlot` (runtime) | the resolved tree `ResolvedRequiresNode` (§7.1) and the dictionary value built from it (§2.1) |
| `const_requirement(symbol)`, a load-time-constant dictionary | never built |
| **"the dispatch rule"**: `impl = sort_ops_table[dict.sort][fn.op_short]` | the supplier walk by spec-operation symbol at the dictionary's application, one resolution for every reader (§5.2; WI-20261025-ZAWX9, -7K84M, WI-20261122-CXR5B, WI-20261025-MS797) |
| a call's requirements channel has exactly one entry; per-operation `requires` are future | an operation's own `requires` exist (§4.1 item 3, the `op_dicts` stamp); rule-body woven calls carry their slots (§8.4) |
| proposal 042's operation type arguments are entries of `frame.requirements` after the sort's | `frame.requirements` holds dictionaries only; type arguments are the typer's (§4.4) |
| conditional instances exist only as a witness sort carrying the condition on its `requires`; a rule-bodied provision is not supported | provisions with conditions, `provides X[…] :- goals` (§7.1) |
| coherence: priority annotations (future), then specificity, then ambiguity | kernel-language §8.7: conditions before ranking, the default rung, preferred providers (§7.2) |
| a slot with no provider is recorded as a marker and refused at its read | at load such a requirement is refused (WI-20260925-4ZZKZ); a marker is a run-time absence only (§2.5) |
| `dyn Spec` is out of scope | proposals 073/074: a value of an abstract type is an instance, `Instance(dict, value)`, dispatched by `OnInstance` (§6.2) |
| explicit instantiation syntax is out of scope | a bracket naming a provider, `f[Spec = W](…)` (058 §3.3) |
| invariant: a closure call's requirements slot must be empty | the application hands the lambda its own requirement (§10.1, `closure_dicts`) |
| the body reads its requirements positionally, `requirement_at_current(slot)` (the positional model, WI-218–236), and the roadmap to migrate | WI-237: named requirement parameters (§4.1); the migration is done |
| *(requirement-channel.md)* σ holds a term while eval holds a handle, with a conversion at the crossing | WI-1045: one value on both sides (§2.1, §9) |
| *(requirement-channel.md)* a partial dictionary (`Eq[Pair[Int64, ?B]]`) needs the term representation | there is no partial dictionary after typing (§2.2); the term is right for §2.1's reasons |
| *(requirement-channel.md)* `require[X]`, `?d = require[X]` and `requires(X)` bring a dictionary into a clause; the typer infers a rule body's requirements from its calls (WI-20260925-P7VP4) and weaves a `find_dictionary` goal before each call; anchors, wildcards and the written bracket compile that goal | proposal 060.1 (WI-20261104-J9SSG): a rule declares its requirements — an introducer and a guard, `require`, `require s:` — and nothing is inferred; a citation passes them (§8.1, §8.2) |
| *(requirement-channel.md)* a rule goal passes its callee nothing; rule→rule inheritance is absent | WI-20261102-ATVC1 and 060.1: a goal passes the requirement its clause declares, or one built at load, through the citation marker `__within_requirements` (§8.2) |
| *(requirement-channel.md)* a woven call is `ViewHead::Opaque` in `TermView` | WI-20260910-FDPJ8: it reads through its reflect twin's head, `anthill.reflect.Expr.apply_within` (§8.2) |
| *(requirement-channel.md)* the eval→SLD handoff (`prove_rule_predicate` has no dictionary parameter) is open | a citation from an operation passes what load routed (060.1 §4; §9) |
| *(requirement-channel.md)* open: attribution of two `require`s by projection root; transitive and inherited witnesses not woven | withdrawn with `require[X]` and the inference (060.1 §5): a requirement is declared, and two of one spec are told apart by name (§8.1) |
| *(requirement-channel.md)* a requirement no caller passes is fetched from the carried type when its goal runs, and waits while the value is unbound | proposal 073 §6.2: it is refused at load (§8.2) |

The text as it stood before the 2026-12-16 merge is in git history:
`git show 9e3dd64d0:docs/design/operation-call-model.md`.

### 17.1 Old section titles

Code comments and other documents cite this document by its former section titles. They map as
follows:

| former title | now |
|---|---|
| "Two models" / "Names model" / "Legacy: the positional model" / "Implementation roadmap" | §4.1; the positional model and its roadmap, §17 |
| "Decision in one paragraph" | §1 |
| "One concept: `ResolvedSortNode`", "Glossary" | §7.1, §2.1; §17 |
| "The IR", "Call rewrite cases", "Dispatch site", "Channel cardinality (v0)" | §6.2 |
| "How bodies refer to requirements" | §4.1 |
| "The one primitive: `requirement_at_sort`" / "Two primitives" | §4.3 |
| "Operation type arguments (proposal 042)" | §4.4; §17 |
| "Construction site", "Requirement values carry their own requirements", "Why no substitution field" | §2.1, §2.3; §17 |
| "Eval handling … apply_within dispatch" / "Dispatch rule", "Putting it together", "Sort symbols carry their own operations table" | §4.2, §5; the table, §5.4 |
| "Why separate slots", "A note on hash-consing", "Side-table alternative (rejected)" | §6.4 |
| "Compile-time representation", "Body walking is necessary", "Op.requirements computation", "Defer-to-requirement detection", "Sort-level requirements", "Impls have their own requires" | §6.2, §6.3 |
| "No-cycles policy" | §2.2 |
| "Two different things to distinguish", "Resolution", "Coherence", "Termination", "Error reporting" | §7; §17 |
| "Runtime is unaffected" | §3 |
| "Pass structure: typer first, requirement-insertion separate" | §6.1 |
| "Effects and requirements" | §11 |
| "Runtime: frame, requirement value, closure", "Eval mechanics: AwaitState", "Closure invocation", "Closures carry their own requirements" | §4.2, §10.1 |
| "Host-to-entry-op boundary" | §12 |
| "Codegen" | §13 |
| "Soundness invariants", "Invariants and rejection rules" | §14 |
| "Out of scope" | §17 |

## References

- `docs/kernel-language.md` §8.7 (which provider, which implementation), §4.4 (a lambda's inferred ∀),
  §5.2 (existential returns), §5.4 (call forms).
- Proposals 058 (modular instances), 060 / 060.1 (rule-body requirements), 073 / 074 (abstract values,
  the instance is a dictionary), 077 (domain provisions), 078 (conditional defaults).
- `operation-call-model-examples.md`, `supplier-question-map.md`, `spec-carrier-set.md`,
  `058-implementation.md`, `060-implementation.md`, `068-implementation.md`,
  `op-to-rule-requirement-channel.md`, `requirement-dictionaries.md` (WI-577's runtime sorts),
  `operation-call-model-brainstorm.md`.
