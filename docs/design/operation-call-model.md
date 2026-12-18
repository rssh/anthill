# The operation-call model

## Status

**The design for how a call reaches its implementation and its dictionaries**, in an operation body
and in a rule body. Every section states the design — what the code is to do. Where the code does
not do it yet, a note marked **Not built** says what the code does today and which ticket builds the
rest; when it is built, the note is deleted and the text around it stays. The table lists every such
note. Re-read against the code on 2026-12-18.

### Not built

| the design | the code today | where | ticket |
|---|---|---|---|
| no short-name table: a sort's operation by name is read from its scope, a provider inherits nothing by name, equality has its own index | `SortOpsTable` maps a provider's short names to operations, one row per name, and holds the equality index and the walk's records | §5.4 | WI-20261216-70TBJ |
| no type is read off a value at run time: every dictionary is passed, or built at load | a value's carried type is still read in places — the SLD→eval bridge deriving a callee's chain at its argument types, a value-directed dispatch | §1.2, §3, §6.2, §8.5 | WI-20261127-DAPCN (proposal 060.1 §9, stage S4) |

The decisions behind the design are recorded in §16; what this document used to say, and what
replaced it, in §17.

**Merged 2026-12-16.** `requirement-channel.md` (the rule-body side) was merged into this document
and is now a stub that maps its old section numbers to the ones here. The two were split by a
representation difference: eval held a dictionary as an arena handle and the resolver held a term.
WI-1045 removed that difference, and the split outlived it. Older documents and code comments cite
`requirement-channel.md §N`; the stub resolves them.

**Owns:** how a call is performed, step by step (§1.2); the dictionary's representation (§2); the staging invariant (§3); how a body reads its
requirements (§4); which implementation a dispatch runs (§5); how the typer classifies a call and the
insertion pass rewrites it (§6); resolution's interface — which provider answers a substituted sort (§7); requirements in rule bodies
(§8); the eval↔SLD crossings (§9); closures and functional values (§10).

**Does not own:** which provider a call gets, and which implementation of the provider answers.
Those are language meaning: `docs/kernel-language.md` §8.7, with proposals
[058](../proposals/058-modular-instances.md) (modular instances, the default rung) and
[078](../proposals/078-conditional-default-providers.md) (conditions before ranking, preferred
providers). Nor the surface of rule-body requirements, which is proposal
[060](../proposals/060-clause-level-requirements-and-typed-heads.md) /
[060.1](../proposals/060.1-written-rule-requirements.md).

**Companions:** `operation-call-model-examples.md` (worked examples — programs that run, with the
classes and dictionaries the typer stamps; they show the code as it runs), `supplier-question-map.md` (the supplier matrix), `spec-carrier-set.md` (the sort and
operation carrier), `068-implementation.md` / `060-implementation.md` (the rule-body weave as
built), `operation-call-model-brainstorm.md` (the original exploration).

---

## Terms

Used in this document as `docs/kernel-language.md` uses them.

- **Spec** — a sort that declares operations for others to supply: `sort Desc { sort T = ?; operation
  describe(x: T) -> Int64 }`. A **spec operation** is one of them, `Desc.describe`.
- **Provider** — a sort that provides a spec, by a **provision**: `sort Leaf { provides Desc[T = Leaf]
  … }`. The provider is the carrier itself (`Leaf`) or a **witness** sort providing the spec for
  another one.
- **Substituted sort** — a spec with its parameters substituted: `Tag[T = Foo]`. A provision provides
  one — `provides Tag[T = Foo]` provides `Tag` for `Foo` — and one provider may write several
  provisions of one spec, one per substituted sort:

  ```anthill
  sort WT
    provides Tag[T = Foo, tag = WT.tagFoo]    -- the substituted sort Tag[T = Foo]
    provides Tag[T = Bar, tag = WT.tagBar]    -- the substituted sort Tag[T = Bar]
  end
  ```

  (The user's term, 2026-11-22, with **sort carrier** — the type-vars that say where a provision is
  — and **operation carrier** — the type-vars an operation's signature mentions; `spec-carrier-set.md`.
  Not "application", which is applying an operation to arguments, nor "instance", which reads as a
  value of a sort.)
- **Member** — anything a sort declares in its own body: an operation, an entity, a nested sort. The
  members that matter here are operations: `Leaf.describe` is a member of `Leaf`.
- **Implementation** of a spec operation at a provider — the operation that runs a call of the spec
  operation there (kernel-language §8.7). It is one of: the provider's own member of that name
  (`Leaf.describe`); an operation a provision binds to it (`provides Desc[T = Leaf, describe =
  other]` → `other`); a witness sort's member; or, where none is written, the spec operation itself,
  its **default** body. Two of them at one provider are a tie.
- **Dictionary** — the value a call carries to say which provider answers a requirement (§2).
- **Construction** — a description of how to build a dictionary. It is made where a requirement is
  resolved, and followed later, and following it chooses nothing. Its nodes are of two kinds:
  - *a provider with its children*: "a dictionary over `P`, whose sub-dictionaries are built by
    these constructions";
  - *a slot of the dictionary at hand*: "sub-dictionary `k` of `d`, then down this projection".

  In the code a construction is a resolved tree (`ResolvedRequiresNode`: `Leaf` and `Conditional`
  are the first kind, `FromScope` the second). The insertion pass writes one into a body as an
  expression, with `var_ref`s for the second kind (§6.1).
- **A dictionary's operations** — the entries of its `ops` (§2.1): each operation of its spec, with
  the operation's implementation at the dictionary's provider.
- **Dispatch** — a call of a spec operation through a dictionary: it runs the implementation the
  dictionary holds for that operation (§5).

---

## 1. The model

### 1.1 In one paragraph

An operation declared in a sort with `requires X`, or with a `requires` of its own, is a function
over the dictionaries of those requirements. They are materialized by **parameter insertion**
(Scala `using`, GHC dictionary passing): the typer gives each operation named requirement
parameters, and every call supplies them through a requirements channel. A dictionary is an
ordinary first-order value naming its provider, holding the dictionaries of that provider's own
conditions, and naming the implementation of each operation of its spec, resolved where the
dictionary is built (§2). A call to a spec operation through a dictionary runs that implementation (§5). Selection happens while typing;
run time reads what the typer chose (§3). A rule declares its requirements as an operation does,
and each citation passes them; in its body they are logic variables (§8).

### 1.2 How a call is performed

This section follows one call from an operation body to its value. By the time it runs, the call has
been typed and classified (§6.2), and the insertion pass has written what the call needs (§6.1). So
the call is in one of four forms:

| form | what it calls | example |
|---|---|---|
| `apply(f, args)` | an operation `f` that needs no dictionary | `inc(x)` |
| `apply_within(f, args, [d])` | `f` with the dictionary `d`. Either `f` is the implementation itself (the typer pinned it), or `f` is a spec operation to be dispatched through `d` | `Desc.describe(x)` in a body that `requires Desc[T = A]` |
| a call on an instance | a spec operation, on a value of an abstract type (proposal 073 §2) | `s.headOption()` for `s: Stream[T = Int64]` |
| a call of a function value | a local that holds a closure or an `OpRef` (§10) | `f(x)` for `f: (Int64) -> Int64` |

The interpreter performs the call in five steps.

**1. Evaluate the dictionary, then the arguments.** The dictionary expression is evaluated first,
then the arguments from left to right. A dictionary expression is one of three things: a requirement
parameter (`var_ref(__req_…)`), a projection of one (§4.3), or a dictionary the insertion pass
constructs from a resolved tree (§2.1). None of them chooses anything.

**2. Find the operation to run.** Each form names it:

- `apply(f, …)`, and `apply_within(f, …)` where `f` is an implementation: the operation is `f`.
- `apply_within(Spec.op, …, [d])`: the implementation that `d` holds for `Spec.op`, read from `d`'s
  `ops` (§5).
- A call on an instance: the implementation held by the instance's own dictionary.
- A call of a function value: for a closure, its lambda (§10.1). For an `OpRef`, the operation it
  names, read through the dictionary it captured (§10.2).

Nothing in this step looks at an argument's value.

**3. Give the callee its requirements.** The callee's frame binds its requirement parameters by name
(§4.1). **A `requires` on an operation is a condition of that operation, and every call of it meets
it** (kernel-language §8.7), whether the call names the operation or reaches it through a dictionary.
The typer fills the requirements from three sources, each decided on its own (§6.2):

- **The frame of the callee's sort.** Where the call enters through a dictionary `d`, `__req_self` is
  bound to `d`, and each name in the chain of the callee's sort to the sub-dictionary of `d` that
  §2.3's layout gives the operation being entered. A call into the caller's own sort, at the
  instance the caller runs at, takes the caller's requirements instead (`CalleeFrame::Inherited`).
  A plain `apply` passes no frame: its callee's sort has no `requires`, and the callee is no default
  body (a default body reads the dictionary it is entered with, to dispatch its siblings).
- **The operation's own `requires`.** The call fills them, at its types or from the caller's own
  `requires`, and they ride on its `op_dicts` stamp. A spec operation's default body is that
  operation's body, so its `requires` are the operation's, and a call that reaches it through a
  dictionary fills them too: `viaShow[A](a: A) requires Show[T = A] = Show.show(a)`, over
  `show(x: T) -> String requires Pretty[T] = Pretty.pretty(x)`, must also declare `requires
  Pretty[T = A]`, and is a load error until it does. An override has its parent's `requires` and
  adds none.
- **What a provision brings.** A member of another sort that a provision binds brings that sort's
  `requires`, resolved at the provision's types; they are in the dictionary's provider half (§2.3).
  Where that sort is a spec with an operation that has no body, the member is an operation of the
  spec, and what it brings is the spec itself at those types: `Leaf provides Rel[T = Leaf, rel =
  Cmp.above]` carries `Cmp[T = Leaf]`, and `Cmp.above` is entered through it. Where the provider
  itself is such a spec (`Cmp provides Rel[T = T, rel = Cmp.above]`), the provision holds only where
  the spec does (kernel-language §5.1): it carries the condition `Cmp[T]`, its dictionary at `Pt`
  holds `Pt`'s `Cmp`, and `Cmp.above` runs on that one — `Pt`'s own `above` where `Pt` writes one
  (WI-20261217-R4G9V). A caller that holds `Cmp[A]` holds `Rel[A]` so: its call of a `Rel`
  operation builds `Rel`'s dictionary from that provision, its condition answered by the
  caller's `Cmp[A]` — in an operation body and in a rule body alike. `WeakOrd provides
  PartialOrd` is the standard library's one: a caller holding `WeakOrd[A]` or `Ord[A]` calls
  `PartialOrd.gt` so.

A closure gets the requirements it captured where it was made, plus its own context (§10.1).

**4. Run what the operation's record holds.** The interpreter reads the operation's record by its
symbol (`op_records`, §2.1). The record holds one of three things:

- **A body.** The call's frame becomes the callee's frame, with the parameters bound to the argument
  values and the requirements from step 3. The body's value is the call's value. Because the frame
  is replaced rather than stacked, a call in tail position uses no extra stack.
- **A host function.** This is a builtin, or the function an `operation_map` binds to the operation.
  It is called with the argument values. A builtin that dispatches further reads the dictionary it
  was entered with.
- **Clauses.** Only a carrier's `eq` may be written as clauses (WI-20261011-CR6GD). The resolver
  proves them over the argument values, through the eval→SLD crossing (§9).

An equality call on two identical operands answers `true` without entering its member where the law
`eq_refl` applies at that call (kernel-language §8.3). That is decided per call, not per member
(§5.4): from the member's law classification, and for a derived member from the dictionary it is
entered with.

An operation whose record holds no body, host function or clauses has no implementation. The load refuses the calls
that would reach one: a provision that leaves a spec operation without an implementation (§5.4), a
call of an operation defined by clauses (WI-20261011-CR6GD), and an operation declared
host-implemented whose host function is missing (WI-20260922-BRT4Y). If a call reaches one anyway,
the interpreter raises `OperationBodyMissing` (`unrunnable_target_error`).

**5. Deliver the value.** The value goes to the frame waiting for it, at the argument or expression
where the call was written. An effect's operations — a raise, `Error.reify`'s boundary — are not
entered this way: they go to their handlers. That routing belongs to the effect system (proposals
047 and 027.4), not to this document.

**From a rule body, and from the host.** A rule body calls an operation through the SLD→eval
crossing (§9). The resolver hands over the operation, the argument values from σ, and the
dictionaries σ holds for the call; steps 2 to 5 then run as for a body's call. A host call (§12) is
typed as a body's call is, and it runs with the dictionaries the typer built for it.

> **Not built** (WI-20261127-DAPCN, proposal 060.1 §9 stage S4): step 2 looks at argument values for
> one kind of call: a call with no typed caller. That is the resolver's own bridged call, a query's
> compound expression, or a lambda written in a rule (`Frame::untyped`, `Interpreter::untyped_caller`).
> For such a call, the implementation is still found from the argument values
> (`resolve_carrier_override_by_value`, `resolve_spec_op_target_by_value`). A receiver-less sibling
> is resolved through whatever dictionary the frame holds (`spec_instance_for_sibling_call`,
> `dictionary_resolved_sibling`, WI-20260921-R10KC). A dispatch found so can meet a refusal at run
> time, raised by eval as `AmbiguousSpecOpDispatch`.

---

## 2. The dictionary

### 2.1 What a dictionary is

> **A dictionary is a provider, its sub-dictionaries and its operations — each operation of its spec
> with its implementation — an ordinary first-order value.**

```
Dictionary(sub₀ … subₙ₋₁, impl: P, ops: {Spec.op: Implementation, …}, at: …, labels: …)
```

- `impl: P` — the provider the substituted sort resolved to.
- `subᵢ` — positional sub-dictionaries, one per slot of the layout (§2.3).
- `ops` — the dictionary's **operations**: one entry per operation of the spec, keyed by the spec
  operation's symbol, holding the `Symbol` of its implementation at `P` (§5, and below). Held as a
  `Symbol`, not as an `OpRef`: the dictionary is the environment its implementations run in
  (`__req_self` when one runs), and an `OpRef` over the dictionary would be a cycle. The keys say which
  spec the dictionary is for. **And one per operation of each spec the spec provides at the same
  types** (decided with the user 2026-12-18, "spec + provided"): a dictionary of a sort with abstract
  values holds its family's (proposal 073 §2: `List`'s `Stream` instance used as `Iterable`'s
  dictionary), and a dictionary of `S` holds the operations of each spec a provision conditioned on
  `S` provides (`WeakOrd provides PartialOrd[…] :- WeakOrd[T]`: `Int64`'s `WeakOrd` holds
  `PartialOrd.gt`). A provider of two specs it provides independently keeps them apart:
  `Dictionary.instance[Tag[T = Foo], Tag = WT]()` holds `Tag`'s operations only, never `WT`'s
  others. Written only where there is at least one entry; the empty key is no key.
- `at` — which of its provider's substituted sorts the dictionary is for, written only where the
  provider provides the spec at more than one (Terms: `WT` at `Tag[T = Foo]` and at `Tag[T = Bar]`). Both
  dictionaries have `impl: WT`; `at` tells them apart — `Dictionary(impl: WT, at: SortView(Tag, T:
  Foo))` is `WT`'s `Tag` for `Foo` — so `Tag.tag` runs `tagFoo` through the one and `tagBar` through
  the other (WI-20261122-CXR5B, `typing::dictionary_application_view`; written only where the
  substituted sort is ground). For a value's one-value provider (proposal 077 S3b.6b++), `at`
  holds that value, a `Denoted` type (`relation::one_value_provider_term`). The implementations are
  resolved at the substituted sort `at` names.
- `labels` — only in a dictionary of a **tuple type**. A named tuple has no sort declaring its
  components, so its dictionary of `TypeValue`, `Fillable` or `PartialEq` is built over the provider
  `NamedTuple` from one sub-dictionary per component, and `labels` names the component of each, in
  order (WI-20261116-411A7): `(a: Int64, b: String)`'s `PartialEq` is
  `Dictionary(Dictionary(impl: Int64), Dictionary(impl: String), impl: NamedTuple, labels: (a, b))`.
  Without `labels`, `(a: Int64, b: String)` and `(b: Int64, a: String)` would have one dictionary.

**An entry of `ops` holds a `Symbol`, and a dispatch through it is a call of that implementation by
name.** The implementation is an operation; the entry holds the symbol it is named by, as `impl` holds
the provider's. A `Symbol` is an interned name (the `SymbolTable` maps names to symbols and holds
nothing else). The dispatch does what every call of a named operation does — `foo(x)` holds `foo`'s symbol
too: it reads the operation's record under the symbol (`op_records`, one hash-map read, no search) —
its body (`KnowledgeBase::op_body_node`), or the host function registered for it (`host_fns`) — and
enters it with the dictionary as its environment: `__req_self` bound to the dictionary, and its requirements to
the sub-dictionaries §2.3's layout gives it (§4.2). Where the implementation is the default, the
symbol is the spec operation's own, and its default body runs, entered so. Outside the dictionary,
`Dictionary.resolveOp` hands out the pair, `OpRef { op: <the symbol>, dict: <the dictionary> }`.

*Two lookups, one of them at creation.* **Which** implementation an entry holds — the choice among
own member, binding, witness member and default, at the substituted sort — is made once, where the
dictionary is built (§5.2). **Where its code is** is found at the call, by the symbol, as for any call by
name: no selection, so a call through a dictionary costs what a direct call costs. (Making every call
skip even the map read — operations indexed densely, or a call node caching its callee — is an
optimization of all calls, not of dictionaries; generated C++ and Rust call the function directly.) The body is not copied into the dictionary: a dictionary stays a ground term that compares
as data; the body is not final when the dictionary is built (dictionaries are built while typing, and
the insertion pass rewrites bodies after it, §6.1); and a host implementation has no body to copy.

The stdlib sort `anthill.realization.runtime.Dictionary` declares each key, with an operation that
reads it (`Dictionary.impl`, `Dictionary.labels`, `Dictionary.at`, `Dictionary.ops`; §2.6), so the key set is fixed by
that declaration. `at` and `labels` are written only where needed, and take part in
equality.

A dictionary is an ordinary term: no closure and no host handle is inside one. So a dictionary
unifies, indexes and binds a logic variable as any term does, and passes between the resolver and eval
unchanged (§9). A dictionary is held in σ, in `eval::Frame::requirements`, in `Closure::requirements`
and in `Value::OpRef`'s `dict`.

`at` stays a key beside `ops`: it is what the implementations were resolved at, `Dictionary.at`
reads it, and a dictionary at one substituted sort is still told apart from one at another by it
where their implementations agree.

Three functions build a dictionary from a resolved tree — the typer's (`typing::dictionary_of_tree`,
`Dictionary::build_at`), eval's (`Interpreter::build_dictionary_at`, beside `port_resolved_tree`,
which also forwards a `FromScope` node from the frame) and the term emission
(`emit_tree_as_projection`) — so a change to its shape lands in all three. Each takes its `ops` from
one function, `typing::dictionary_operations(kb, provider, spec, at)`, which is where §5.2's
resolution runs.

### 2.2 Identity, immutability, no partial dictionary

A dictionary has one identity, its content. A dictionary stays valid in σ after the interpreter that
built it is dropped, and two dictionaries compare by their keys and ordered children wherever they
were built. A dictionary is immutable.

**A dictionary is acyclic, and that is a policy, not luck.** No dictionary holds itself. An
implementation recursing on its own operation calls itself directly, forwarding its frame's requirements
(`apply_within(EqList.eq, …, [var_ref(__req_…)])`); a default body that dispatches a sibling reads
the dictionary it was entered with as `__req_self` and passes it on. So each sub-dictionary points
only at dictionaries built before it, and mutual recursion between defaults passes a dictionary
forward rather than storing it.

After typing there is **no partial dictionary**. Narrowing is done by one-way match at typing
(§8.3), and every dictionary is built from a resolved tree, so what σ holds is always ground.

### 2.3 The layout of the sub-dictionaries (WI-857)

A dictionary for spec `S` supplied by provider `P` bundles its sub-dictionaries in one order:

```
subs = [ S's own direct `requires` … ] ++ [ P's chain under the provision … ]
```

The **spec half** is `S`'s contract: what `requirement_at_sort(d, k)` indexes, and what a body
owned by `S` reads when a dispatch lands on the spec's own operation (its default). The **provider
half** is `P`'s evidence under the provision (`provider_dispatch_chain`): its own `requires`, the
provision's conditions, and then the `requires` of the members of a third sort the provision
binds, each at the slots `provider_dispatch_layout` records for it — for a member that is an
operation of a spec, the one slot holding that spec at the provision's types
(`BoundMemberFrame::Instance`). Where the provider is a spec whose provision is conditioned on
itself (kernel-language §5.1), the condition's slot holds the carrier's own instance of it, and the
provider's operations are entered through it (`DictLayout::provider_instance_slot`,
`Interpreter::through_provider_instance`). `P == S` contributes one list, not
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

### 2.5 No absent dictionary

A dictionary always names a provider that provides its substituted sort. Where none can be built,
the program is refused there, naming the requirement and why: at load where the typer types the
call or the citation (a requirement that does not resolve at load already is, WI-20260925-4ZZKZ),
and at run time where a dictionary is built from values, before the body is entered. No dictionary
stands for an absence, so no read of one has an absence to refuse, and `Dictionary.impl` always
returns a provider (the user, 2026-12-16).

### 2.6 The reflect faces

| face | reads |
|---|---|
| `Dictionary.impl(d)` | the provider |
| `Dictionary.sub(d, i)`, `arity(d)` | the sub-dictionaries |
| `Dictionary.labels(d)` | a tuple dictionary's component labels, `none` for any other |
| `Dictionary.at(d)` | the substituted sort, `none` where `d` carries none |
| `Dictionary.ops(d)` | `d`'s operations as data: the key `ops` read, `List[T = (op: Symbol, implementation: Symbol)]`, one per operation it holds (§2.1) |
| `Dictionary.resolveOp(d, Spec.op)` | the callable: the implementation `d` holds for `Spec.op` (§5), as an `OpRef` over `d` |

---

## 3. Run time performs no typing

**After the typing pass, run time performs no typing operations** — no inference, no type
unification, no selection of a provider — **and reads no type off a value**. Selection happens in the
typing pass, and load routes every requirement to where it is read (§6, §8): every dictionary is
passed by a caller, or built at load. The run-time kernel is a few operations over already-resolved
dictionaries:

| op | what it does |
|---|---|
| **read** | the implementation a dispatch runs, from the dictionary's `ops` (§5) |
| **bind** | put a dictionary a citation passes in σ (§8.2) |
| **copy** | the crossings (§9): install a σ value into `frame.requirements`, or hand an operation's dictionaries to the rule it cites |
| **project** | `sub(d, i)` |
| **check** | unify a passed dictionary against the clause's local row (§8.3) |

> **Not built** (WI-20261127-DAPCN, proposal 060.1 §9 stage S4, "nothing read off a value"): a
> dictionary is still found from a value's **carried type** (`value_type_term`) in places — the
> SLD→eval bridge deriving a callee's chain at its argument types, a value-directed dispatch (WI-282)
> — by a **fetch** that selects from the load-built provision tables and **composes** a conditional
> provision's sub-dictionaries the same way; S4 lists the readers and decides each.

Consequences:

- **The spec term is a typing-time object.** Run time handles dictionaries, never `Eq[T]`.
- **A run-time `provides` tie is unreachable, not refused.** Overlap between provider heads is
  decided at load. Two *suppliers* of one operation at one provider (its own member and its
  provision's binding) are not a `provides` overlap: they are refused where the dictionary is built
  (§5.3).
- **No run-time search over `provides`.**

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
   filled by every call of the operation (`build_op_scoped_dicts`, carried on the call's `op_dicts`
   stamp), a call that reaches it through a dictionary included (§1.2, step 3).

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
for an application hold both), resolves the implementation where the operation is a spec's (§5), and enters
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

## 5. Which implementation a dispatch runs

### 5.1 The question is §8.7's

A spec operation called through a dictionary over provider `P` runs **its implementation at `P`**
(Terms): `P`'s own member, a provision's operation binding (`provides Desc[T = Leaf, describe =
other]`), a witness sort's member, or — where none is written — the spec's default body. Two
implementations at one provider are a tie. This is `docs/kernel-language.md` §8.7's answer, the same one a call by name gets;
`supplier-question-map.md` is the matrix of 112 programs that holds the two routes to it.

### 5.2 Resolved once, where the dictionary is built

The suppliers are found by the **spec operation's symbol**, never its short name, and at the
substituted sort the dictionary is for: a provider that provides one spec at two substituted sorts may
supply an operation apart at them (`W provides Tag[T = Foo, tag = tagFoo]` beside `Tag[T = Bar]`).

`typing::resolve_op_target_at(kb, provider, spec_op, application)` is the one resolution. It runs
**where a dictionary is built** — in each of §2.1's builders, through
`typing::dictionary_operations`, which holds its answers per provider and substituted sort for the
load (`kb.dictionary_ops_cache`, forgotten where a provision is filed) — once for each operation the
dictionary holds (§2.1), and its answers are the dictionary's `ops`. **Every dispatch reads the
implementation there** (`typing::dictionary_implementation`): eval's dispatch, the SLD crossing
(`dictionary_dispatch_target`, through `KnowledgeBase::member_through`), the resolver's bridge for a
call the typer classified with a dictionary (`classified_entry`), the typer where it pins a call
through a dictionary (`resolve_op_through_tree`, at the tree's nodes), the resolver's reading of
`neq` as `not(eq)` (`CallClass::sibling_through_dictionary`), and `resolveOp` / `ops`. Nothing
resolves an implementation at run time (§3): `typing::supplier_walks_by_this_thread` counts the
walks, and a run of dispatches through built dictionaries adds none
(`wi_p0r3n_dictionary_holds_its_operations_test`).

**An entry is read again in an instance the dictionary carries** (`typing::dispatch_entry`). A
dictionary's entry for an operation a provider passes over — the spec's default, where the provider
reaches the spec only through another spec's provision — is read again in the dictionary of that
other spec the provider half holds (`DictLayout::provider_instance_slot`, `BoundMemberFrame::Instance`),
whose entries were chosen where it was built, at the type the outer dictionary is for. So a type's
own member under a spec's provision runs in every route (kernel-language §5.1): `Pt`'s own `above`
under `Cmp provides Rel[T = T, rel = Cmp.above]`, through `Rel`, through `Cmp`, in a lambda and in a
rule body alike; and `Pw`'s own `gt` beside the `PartialOrd` it has only through `WeakOrd`. Before
WI-20261216-P0R3N such a member was refused at load, since the readers chose apart.

**The typer builds the dictionary, and resolves its implementations then.** A dictionary is made
when the typer types a call: resolving the call's requirement gives the provider, the substituted
sort (`at`) and the sub-dictionaries, and the dictionary is stamped on the call; the insertion pass
writes it into the call's requirement slot (§6). What the choice of an implementation reads is
declarations, and the load computes all of them before the typer runs (`load_phase_inner`): the
provisions with their bindings, the derived ones (`derive_forwarded_provisions`, the derived `eq`
members), the sort-operations table, which of a provider's own members supply nothing
(`record_members_that_supply_nothing`) and the host mappings (`build_host_op_mappings`). No typed body
is read, so the order bodies are typed in does not matter. A later load may not change who answers
at an earlier load's types (kernel-language §8.3), so a sealed load's dictionaries stay right.

One pass asserts provisions after the typer, `eq_derive::run` (the derived `NonEq` of a composite
reaching a `Float`). It changes no implementation a dictionary built while typing holds: a build with
debug assertions records every choice the load made before it and compares them after
(`typing::assert_dictionary_operations_unchanged`, in `load_phase_inner`).

### 5.3 Where a refusal is raised

- **Where the dictionary is built.** A provider in the dictionary's tree that supplies an operation twice is
  refused at the call that builds the dictionary — an operation's call (WI-20261025-7K84M,
  `instance_supplier_tie` through `build_dep_projection`) and a rule goal's clause dictionary
  (WI-20261025-MS797, `rule_goal_routes::fetch_at_goal`). It is refused whichever operation the
  callee dispatches: the dictionary answers every operation of its spec, and no default chooses
  between two texts of one provider (WI-861; decided with the user 2026-10-25).
- **At the call by name**, the same pair is refused where the typer meets it (WI-1012,
  `supplier_tie_error`).

- **Where a dictionary is built at run time** — a fetch from values on §3's grandfathered routes —
  the same refusal is raised there, before any body is entered (`EvalError::DictionaryRefused`);
  the SLD crossing reports it as the goal's error. A dispatch through a built dictionary reads an
  entry, and has nothing to refuse.

### 5.4 No short-name table

**Nothing maps a short name to an operation.** An operation's *short name* is the last segment of
its qualified name: `describe` is the short name of `Desc.describe`. The implementation of a spec
operation at a provider is found by the spec operation's symbol, at the substituted sort (§5.2), and
the dictionary holds it in `ops` (§2.1). Only one step of §8.7's rule goes by the short name: the
provider's own member of a spec operation is the operation the provider declares under the spec
operation's short name. The symbol table already holds that name in the provider's scope, as it
holds every name a sort declares, so the supplier walk reads it there. No second map copies it.

**An own member that is another operation is passed over.** A provider can declare an operation
under a spec operation's short name that does not fit the spec operation at that provider:
`P.eq(a: Int64, b: Int64)`, where `P` provides `PartialEq[T = Foo]`. That member is a different
operation that happens to have the same name. The load records each such member before the typer runs
(`record_members_that_supply_nothing`), per provider and per witness provision, and the walk passes
it over. These records are an input of the walk and are kept with it.

**A provider inherits nothing by name.** Where a provider writes no implementation of a spec
operation, the spec's default answers (§5.1): a default body, or the builtin or host function the
spec operation has itself. Where the spec has no default either, the provision is refused at load
(`check_provider_operations`). An operation of another spec the provider provides is never the answer, even under the same
short name: two specs that each declare `find` declare two operations.

**Equality is kept in an index of its own.** A carrier's `eq` is the implementation of
`PartialEq.eq` at the carrier. The law `eq_refl` lets an equality call on identical operands answer
`true` without entering that implementation (kernel-language §8.3). Whether it may is decided **per
call**, not per implementation. Each `eq` member has a law classification (`EqLaw`):

- **always**;
- **only at an equality call at one of its carriers**: a member with type parameters of its own,
  which is called at other types too, where `Eq` says nothing;
- **by its fields**: a derived member, lawful where the dictionary it is entered with is
  (`dictionary_is_lawful`);
- **never**.

The call's class and the dictionary it is entered with decide the rest (`eq_call_law`,
`Interpreter::equal_by_the_law_at`). Neither the implementation's symbol nor an operand's value
decides it alone. The load keeps the per-carrier and per-member facts in an equality index: each
carrier's `eq` (`carrier_eq_member`), each member's classification (`eq_law_of_member`), and the
carriers that provide `Eq`. "Is this operation some carrier's `eq`?" is asked of that index. No value's head is mapped to an `eq`: a typed comparison carries its
implementation, and a comparison no type reached is an error (WI-20261105-CBRD2).

> **Not built** (WI-20261216-70TBJ): one struct, `SortOpsTable`, holds all of this today.
>
> Its first map, `by_impl`, is `provider → short name → operation`. `load::build_sort_ops_table`
> builds it in two passes:
>
> 1. each sort's own operations, read from the sort's `SortInfo` fact;
> 2. for each provision, every operation of the spec that the provider does not declare itself.
>
> One short name holds one row, so a provider of two specs that both declare `find` keeps one of the
> two (WI-20260825-EBMG8). Pass 2 also copies a `where`-block member, which is an operation of the
> sort that writes the block, onto every provider of that sort (WI-20261020-85BMG). The map was
> designed as the dispatch rule (§17). Its readers, and what each reads in the design:
>
> | reader | reads in the map | in the design, reads |
> |---|---|---|
> | the walk's own member (`member_declared_under`, under `carrier_own_op` and `witness_own_op`); `record_members_that_supply_nothing` | the provider's own row (pass 1) | the provider's scope |
> | a spec's operation named by a short name: a provision binding's key (`instance_supplier_tie`), the typer's dispatch arm (`resolve_at_goal`), the host-mapping tags (`load::derive_carrier_builtin_tags`), the interpreter's `PartialEq.eq` | the spec's own row (pass 1) | the spec's scope |
> | the walk where it finds no supplier (`inherited` in `resolve_op_target_at`) | the provider's row, which can be another spec's operation (pass 2) | the spec's default, or the refusal |
> | the typer's dispatch arm: a provider with no row for the short name is no match (`resolve_at_goal`) | pass 2: the row exists when the provider provides a spec that declares the name, a derived provision included (the delta rebuild in `load_phase_inner`) | the walk: no implementation, a refusal |
> | the provision check's candidates (`provision::op_backed`) | the provider's row | the walk |
>
> The rest of the struct:
>
> - `eq_dispatch` maps a value-head functor to the carrier's `eq` (`load::build_eq_dispatch_index`).
>   It has had no run-time reader since WI-20261105-CBRD2 part 5r. It is still read through its
>   values as `is_eq_dispatch_target`, by the typer's and the load's checks and by the resolver
>   (`body_less_bool_relation`). Read that way, it misses a carrier with no constructor (`Function`)
>   and a host-mapped `eq`, both of which `carrier_eq_member` has.
> - `eq_members`, `carrier_eq_member` and `eq_carriers` are the equality index above.
> - `supplies_nothing` and `witness_supplies_nothing` are the walk's records above.
>
> Where the map's row differs from the design's answer, moving a reader changes what it answers:
> another spec's operation where the walk falls back, a pass-2 row for a provider the walk refuses,
> and `is_eq_dispatch_target` answering for the carriers it misses. The ticket measures each.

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

Classifying a call makes three decisions, each on its own:

1. **The target**: the operation the call runs. It is pinned at load (an implementation, or an
   operation called by name), or dispatched through a dictionary.
2. **The frame of the callee's sort** (`CalleeFrame`). It is the caller's own frame
   (`Inherited`: a call into the caller's sort at the instance the caller runs at), a dictionary the
   typer built (`Dict`), or none. The callee needs one where its sort has `requires`, where it reads
   the instance it is entered at (a default body dispatching its siblings through `__req_self`), or
   where it is a tuple's member (which reads its components' dictionaries off the tuple's).
3. **The operation's own requirements**: the `op_dicts` stamp, on every call of an operation with a
   `requires` of its own (§4.1, item 3).

The classes are combinations of these:

| `CallClass` | the call | what insertion emits |
|---|---|---|
| `PinNow` | pinned to an implementation that needs no frame and has no `requires` of its own | a plain `apply` of the implementation |
| `ConcreteApplyWithin` | pinned to an implementation that needs a frame or has `requires` of its own, or a direct call of such an operation | `apply_within(implementation, args, [the frame])`: the dictionary the typer built, or the caller's requirements forwarded where the frame is the caller's; the `op_dicts` ride on the call |
| `DeferToRequirement` | the substituted sort is a requirement in scope (an open type parameter, or reached through `requires`) | `apply_within(spec op, args, [var_ref / projection of that slot])`; the call runs the implementation that slot's dictionary holds (§5) |
| `DeferToDictionary` | a call dispatched through a dictionary expression evaluated where it runs: a spec default body's call of a sibling (`var_ref(__req_self)`, the dictionary the default was entered with), or a call in a lambda body at the type of its unannotated parameter (`__ctx_…`, §10.1) | `apply_within(spec op, args, [that expression])` |
| `OnInstance` | a call on a value of an abstract type (proposal 073 §2) | the implementation the value's own dictionary names (`dispatch_on_instance`) |
| `EtaOpRef` | a bare operation reference used as a function value | an `OpRef` minted with its dictionary (§10.2) |
| `UnresolvedSpecOp` | no candidate, a spec parameter left abstract | the refusal `MissingRequiresForSpecOp` |

A spec-op call's dispatching dictionary is `requirements[0]`; an operation's own `requires`
(§4.1, item 3) ride beside it on the `op_dicts` stamp. In a rule body the same classes are decided
once per call (§8.5), and a call a declared requirement covers is woven (§8.2).

> **Not built** (WI-20261127-DAPCN, proposal 060.1 §9 stage S4): a third frame, `CalleeFrame::Absent`.
> It is a pinned call that hands its callee neither a dictionary the typer built nor the caller's
> frame. Where the callee's sort has `requires`, a slot of it that the callee reads is resolved from
> the argument values where a value can direct it, and raises otherwise. In the design, such a call
> has a `Dict` built at load, or it is refused there.

### 6.3 Coverage

Bodies can call operations of other sorts that have requirements of their own, so a body's needs are
found by walking it. Every requirement a body's calls need must be covered — by the enclosing sort's
or operation's `requires`, by a requirement the clause declares, or by construction at a concrete
substituted sort — or the call is refused at load (§14). Inference of `requires` from bodies (GHC's
signature inference) is not done: `requires` stays written, and the walk validates it.

### 6.4 Why a separate channel, not leading arguments

A call's requirements are not folded into its `args`, as Scala, Lean and GHC fold them. A separate
channel:

- lets re-derivation and debugging work on the requirements without repartitioning the arguments;
- lets each codegen target render the requirements in its own idiom;
- keeps "this is a requirement" visible to reflection.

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
resolved as a sub-goal. The resolved tree is what §2's dictionary is built from.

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
as an operation's `requires` lines: unnamed ones of one substituted sort beside a named one are that one, two
names are two dictionaries. A declared requirement holds its spec's `requires` chain, as an
operation's does. A rule of a sort holds the requirements its sort states, at the sort's own
parameters.

**Nothing is inferred.** A requirement a body call or goal needs is found **at load by one search**,
as for an operation call: in the requirements the clause declares (directly, or through a conditional
`provides` built from them) and in the program's provisions. At a concrete substituted sort it is built from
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
  substituted sort, or one its sort states; on a goal of the clause's own relation at its own column types,
  what the clause took, handed on down the recursion; or a dictionary built at load where the goal's
  bracket or arguments fix the substituted sort (`Wrap[T = Int64].el(?x)`, `cmp(1, 2, ?c)`). Nothing else:
  the callee never sees its caller's dictionaries implicitly ("replace, not inherit").
- **An operation body's citation** of a rule passes its own `requires`, or a dictionary built at load.
- **A citation fixes the clause's declared type parameters** at the citing call's instantiation, as an
  operation call's are, by its bracket, its arguments' types or the expected type; a dictionary it
  passes is the requirement's, whatever the value's own type.
- **A requirement no caller passes, or at a type no head column reaches, is refused at load** (proposal
  073 §6.2): a query `keep(?x, ?r)` over `rule keep[A](?x: A, ?r) :- …` is refused, `keep(1, ?r)`
  passes the dictionary of `Int64`'s provision. A query is typed where it is read, as a rule body's goal is, and its
  bracket binds what the relation declares.

A body call covered by a declared requirement carries its dictionary variable in its requirements
channel (`Expr::ApplyWithin`, the call **woven**). `TermView` reads a woven call through its reflect
twin's head, `anthill.reflect.Expr.apply_within` (WI-20260910-FDPJ8), and `is_unreduced_op_call`
counts a surviving `ApplyWithin` as unreduced. Where the typer pinned a call, it carries the
dictionary it built (`ConcreteApplyWithin`), and no read is installed for it.

**A woven call meets its operation's own `requires` too** (§1.2 step 3, kernel-language §8.7). Its
requirements channel holds the dictionary it is dispatched through first, then one condition of the
clause for each of the callee's own `requires`, in its chain order
(`own_conditions_of_dispatched_call`, in both weaves: `install_rule_provider_dictionaries` for a
call a guard covers, `infer_rule_body_requirements` for one the clause's sort or a provision built
from the guards answers). Each is found as the call's dictionary is: a guard the clause declares at
the type, a dictionary a provision builds from the guards or from the sort's requirements, the
sort's requirement at its parameter — a parameter no column carries is put in the clause's frame,
where the citation fixes it by its bracket — or, at a concrete type, the dictionary the provisions
build there now. The type each is at is read off the typer's record of the call
(`NodeOccurrence::call_requirements`), at what the sort's requirement of the dispatched spec writes
(`Pc2.both()` under `requires Pc2[C = C, Element = E]` owes `Unit[T = E]`) and at the types the
clause gives the call's arguments. Where none meets one, the clause is refused, naming it. The SLD
crossing waits while one is unbound, as for the dictionary, and the bridge places each at the slot
of the member the dispatch enters (`Interpreter::call_op_bridged_dispatched`); under a form the
evaluator runs whole, `start_apply_within` places them the same way.

### 8.3 At run time — determined, never chosen

Load decides where each requirement comes from; run time reads it (060.1 §4). The read is a
**function, never a generator** (058 §3.10): the provider was selected at typing by **one-way match**
— only provider variables may bind; a match that would instantiate a query variable is no match.

**Check (WI-860): two derivations of one relation must agree.** A dictionary a citation passes is
checked against the clause's local row where that row is unique; disagreement is a loud error. A
passed dictionary decides only where the local derivation cannot (`Unresolvable` / `Ambiguous`,
WI-855 — a provider named in a bracket upstream).

Each element a guard writes selects the provision (`Sp[C = A, P = Int64]` reads the provision at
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
| pinned | every element of the substituted sort is concrete | selected at load and stamped (`op_dicts`); not woven; no provider is a load error |
| supplied | an element is a type parameter of the clause, and a requirement the clause declares (or its sort states) answers it | woven; each citation fills it (§8.2) |
| refused | an element is open and nothing declared answers it | load error, naming the introducer and guard to write |
| value-directed | the callee is unknown at load (a dot on a receiver no position types, WI-282) | no read; dispatched by the value |

**The substituted sort a call does not fix is held to the provisions with its open parameters rigid**
(decided 2026-10-31): a provision answers only where the requested substituted sort conforms to it for every
type an open parameter could be. One provider does not pin a parameter the call leaves open: it is no
evidence, and a provider a later load adds would turn the call into a refusal.

> **Not built** (WI-20261127-DAPCN, stage S4): the value-directed class reads the callee off a
> value at run time; proposal 060.1 §9 withdraws reading a type off a value, and S4 decides this class
> with the rest.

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
  A dictionary dispatched through at the crossing selects its implementation as eval would (§5.2),
  and the implementation's own chain is the dictionary's subtree, carried one hop further (`WovenDispatch`,
  WI-20260909-NAR1X).
- **eval→SLD**: an operation body's citation of a rule passes the dictionaries load routed to it —
  its own `requires`, or ones built at load — through the citation marker at the citation's root
  goal (§8.2; 060.1 §4).

A dictionary is immutable and lives in σ, so under `Branch` / `Suspension` (proposal 027.2) each
branch's σ has its own dictionaries for free, with no undo registration.

---

## 10. Closures and functional values

A functional value — a value of an arrow type `(A) -> R` / `Function[A, R]` — has two representations. The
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
operation the call named where `op` is the implementation it resolved to (`Dictionary.resolveOp` sets it, so
the layout is read against the right spec, WI-857). `spread_labels` are the labels of the tuple slot
it was lifted into (WI-1087; rule 6 of proposal 002). `OpRef` is **structural**: `TermView` gives it a
head and declared keys (`opref_shape`), and it unifies, indexes and dedups as a fact.

---

## 11. Effects and requirements

1. **Spec / implementation compatibility**: an implementation's effects are within the spec
   operation's row, checked where the implementation is declared.
2. **A call dispatched through a requirement** (`DeferToRequirement`) contributes the spec
   operation's row: the typer does not know which implementation runs, so it takes the upper bound.
3. **A pinned call** contributes the implementation's own effects (`effects_of_pinned_call`, WI-365) — a pure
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
2. **Selection is static.** Every provider, and every implementation a dispatch runs, is selected before
   run time; run time reads, binds, projects and checks (§3).
3. **One answer to which implementation runs**: the dictionary's own entry, read by every dispatch (§5.2).
4. **Two suppliers are refused where the dictionary is built** (§5.3), not resolved by a default.
5. **Coverage.** A body's requirements are covered by its sort's or operation's `requires`, the
   clause's requirements, or construction at a concrete substituted sort (§6.3).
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
2. **One callable value — proposed, not decided.** Lift each lambda to an anonymous operation with a
   minted symbol; a closure is then `(op, env, dict)`, the shape `OpRef` already has, with `env` as
   named fields, and `OpRef` and `Closure` (§10) merge into one structural value. A captured `Cell`
   or `Stream` stays an opaque leaf inside an otherwise observable closure; the minted symbol gives
   structural equality up to renaming of the body's bound variables. Lifting must keep a closure's
   lexical requirements (§10.1) and `spread_labels`.

---

## 16. Decisions

### 16.1 A dictionary contains its operations (the user, 2026-12-16)

> "If dictionary does not contain operations, then we will make a query for selecting methods during
> evaluation of each method."

That was the code: each dispatch through a dictionary walked the provider's suppliers (§5.2's note),
a selection at run time against §3, and four readers asked it — the drift WI-20261025-MS797 was about.
"Which code runs, with which environment" was answered by four structures: the dictionary value, the
short-name table (§5.4), the supplier walk, and `OpRef` / `Closure` (§10). A dictionary is a
**defunctionalized closure** — `impl` the label, the sub-dictionaries the captured environment, the
method table defunctionalization's `apply` — and its implementations are ground operation symbols, so nothing
forces them out of the value: in it, the `apply` leaves run time, and printing a dictionary shows what
will run. The cost: every dictionary value carries its spec's table, and a run-time fetch builds its table
once per fetch. Identity is unchanged (§2.2): two dictionaries are equal exactly when their whole
contents are — provider, sub-dictionaries, `at`, `labels` and operations. One substituted sort can
have several dictionaries: `WeakOrd[T = Int64]` selected as `Ascending` and as `Descending` are two
(058 §3.3), and one provider can carry different sub-dictionaries. The operations follow from the
provider and `at`, so adding them makes no two dictionaries equal that were not before, and makes
none unequal. Interning or caching dictionaries must keep that identity. Built by WI-20261216-P0R3N.

### 16.1a Which operations a dictionary holds: its spec's and those it provides (the user, 2026-12-18)

"Spec + provided": a dictionary of `S` holds `S`'s operations and those of each spec `S` provides at
the same types — a sort with abstract values' family (073 §2), and a provision conditioned on `S`
(`WeakOrd provides PartialOrd[…] :- WeakOrd[T]`). A provider that provides `Tag` and `X`
independently keeps them apart: its `Tag` dictionary lists `Tag`'s operations only. The alternative,
the spec's operations alone, would leave `PartialOrd.gt` through a `WeakOrd` dictionary no entry
to read, which the readers would then walk for — the run-time selection §16.1 removes.

### 16.1b A `requires` on an operation is every call's to meet (the user, 2026-12-17)

A spec operation's default body is that operation's body, and its `requires` are the operation's:
a call that reaches it through a dictionary meets them, as a call that names it does (§1.2 step 3;
kernel-language §8.7). WI-20260909-SM910 had exempted such a call, the provision taking the body owing
them and the interpreter resolving them where it entered the body (`push_spec_body_slots`). Removed
by WI-20261216-P0R3N, for operation bodies and rule bodies alike: a rule body's call dispatched
through its clause's dictionary carries the clause's conditions for the callee's own `requires`
after that dictionary (`own_conditions_of_dispatched_call`, §8), and the bridge places them
(`Interpreter::call_op_bridged_dispatched`).

### 16.2 Rejected: the methods as a relation beside the dictionary

`supplies(P, Spec.op, Implementation)` facts in the KB, with the dictionary naming its provision row.
Observable through `anthill query`, and small values. Rejected (the user, 2026-12-16): it keeps a
lookup at every method call — an indexed one, but a query during the evaluation of each method.

### 16.3 Rejected: a dictionary that names its provision

`Dictionary(subs…, provision: P)` in place of `impl` + `at`, since what a dictionary runs is a
function of the provision row it was built from. Proposed the same day, before 16.1, and subsumed by
it: with its implementations in it, which provision built a dictionary is not read at a dispatch.

---

### 16.4 A `requires` on an operation is a condition every call meets (the user, 2026-12-17)

A spec operation's default body is that operation's body, and its `requires` are the operation's: a
call that reaches it through a dictionary meets them as a direct call does, from its own types or its
caller's `requires`, and is a load error where it cannot. `viaShow[A] requires Show[T = A]` calling
`Show.show`, declared `requires Pretty[T]`, must declare `requires Pretty[T = A]`. An override has
its parent's `requires` and adds none. This removes WI-20260909-SM910's exemption, under which such a
call filled nothing and the default's `requires` were resolved elsewhere — and with it the question
where they travel: they travel with the call, as any operation's own `requires` do.

Considered and dropped on the way (2026-12-16/17): resolving a default's `requires` where the
dictionary is built and carrying them in it (a dictionary would contain itself where two specs
require each other, `Show` and `Pretty`), a construction beside the implementation's symbol in
`ops` (an entry of `ops` stays two symbols; a dictionary declares no data records), and a load-time
record keyed by provider, substituted sort and operation.

## 17. Superseded — what this document said, and what replaced it

| it said | replaced by |
|---|---|
| a dictionary is `Value::Requirement(RequirementHandle)`, a refcounted `RequirementSlot { functor, requirements }` in a per-interpreter `RequirementArena`, identity `(arena, raw)`; built by `construct_requirement(impl, [subs])` | WI-1045: the ordinary value `Dictionary(subs…, impl: S)` (§2.1); the construction node is the dictionary's constructor |
| the conceptual `ResolvedSortNode` = `RequiresNode` (typer) = `RequirementSlot` (runtime) | the resolved tree `ResolvedRequiresNode` (§7.1) and the dictionary value built from it (§2.1) |
| `const_requirement(symbol)`, a load-time-constant dictionary | never built |
| **"the dispatch rule"**: `impl = sort_ops_table[dict.sort][fn.op_short]` | the supplier walk by spec-operation symbol at the dictionary's substituted sort, one resolution for every reader (§5.2; WI-20261025-ZAWX9, -7K84M, WI-20261122-CXR5B, WI-20261025-MS797) |
| a call's requirements channel has exactly one entry; per-operation `requires` are future | an operation's own `requires` exist (§4.1 item 3, the `op_dicts` stamp); rule-body woven calls carry their slots (§8.4) |
| proposal 042's operation type arguments are entries of `frame.requirements` after the sort's | `frame.requirements` holds dictionaries only; type arguments are the typer's (§4.4) |
| conditional instances exist only as a witness sort carrying the condition on its `requires`; a rule-bodied provision is not supported | provisions with conditions, `provides X[…] :- goals` (§7.1) |
| coherence: priority annotations (future), then specificity, then ambiguity | kernel-language §8.7: conditions before ranking, the default rung, preferred providers (§7.2) |
| a slot with no provider is recorded as a marker and refused at its read | no dictionary stands for an absence: at load such a requirement is refused (WI-20260925-4ZZKZ), and at run time a call its argument values build no dictionary for is refused before its frame is entered (§2.5, WI-20261216-N0XG2) |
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
| "Decision in one paragraph" | §1.1 |
| "One concept: `ResolvedSortNode`", "Glossary" | §7.1, §2.1; §17 |
| "The IR", "Call rewrite cases", "Dispatch site", "Channel cardinality (v0)" | §6.2 |
| "How bodies refer to requirements" | §4.1 |
| "The one primitive: `requirement_at_sort`" / "Two primitives" | §4.3 |
| "Operation type arguments (proposal 042)" | §4.4; §17 |
| "Construction site", "Requirement values carry their own requirements", "Why no substitution field" | §2.1, §2.3; §17 |
| "Eval handling … apply_within dispatch" / "Dispatch rule", "Putting it together", "Sort symbols carry their own operations table" | §4.2, §5; the table, §5.4 |
| "Why separate slots" | §6.4 |
| "A note on hash-consing", "Side-table alternative (rejected)" | removed: how terms are stored is not this document's subject, and an operation body is no longer a hash-consed term (WI-242) |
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
