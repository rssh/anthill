# Path-dependent types in Anthill

## Status: design (started 2026-06-05)

Driven by the `DataProvider` use-case — a generic provider held in a wrapper. This
is the parked **WI-376 "abstract-receiver stays-poly"** question, generalized: a
projection `p.M` where `p` is an *expression* is a **path-dependent type**.

This doc starts from **one fully-worked example that needs no new term
representation**, answers the representation question it raises, states the two
rules that form the model's spine, and marks what the harder cases add.

> **Divergence from Scala (the headline).** Anthill identifies a projection `p.M` by
> **unifying the receiver expression `p`** (up to the substitution), not by the
> **syntactic path** (Scala). `let y = z` makes `y.M ≡ z.M`; Scala rejects it. Falls
> out of "types are terms; receivers are expressions, compared by unification."

**Framing — two mechanisms, both over _expression types_** (types that embed an
expression). Anthill *already has* unification of such types: a type may embed an
expression occurrence (a denoted occurrence, and now an `ExprCarried` receiver), and
the typer unifies them carrier-agnostically. The spine (§3) is two uses of it:

- **identity** — *unify the expression types* (so `y.T ≡ z.T` exactly when `y` and `z`
  unify);
- **grounding** — *track an expression's type through control flow* (so
  `type(s.provider)` refines to `SubscriberStore` where the construction is visible).

**Related work — Scala 3 experimental modularity**
([modularity](https://scala-lang.org/api/3.8.4/docs/experimental/modularity.html)),
the closest existing mechanism, fixes the contrast. Scala's `tracked` parameters keep
an expression's precise **type** in the instance type — the **grounding** axis (the
route for the plain-field case, §5) — but leave identity **nominal over the path**
(even tracked, `val y = z` keeps `y.T ≠ z.T`). Anthill instead **unifies the
expressions** themselves (the receiver occurrence, against the substitution — a
compile-time term, *not* the runtime `Value`), so identity follows for free. One-line
contrast: **Scala tracks the expression's type (grounding only); Anthill also unifies
the expression (grounding + identity).**

## 1. The one working example

```anthill
sort DataProvider
  sort K = ?
  operation hasKey(k: K) -> Boolean

sort SubscriberStore                       -- a concrete provider
  provides DataProvider[K = String]
  entity subscriberStore

sort State                                 -- a wrapper that CARRIES the provider type P
  sort P = ?
  requires DataProvider[P]                 -- P provides DataProvider ⟹ abstract P has member K + hasKey
  entity state(provider: P)

operation check(s: State, k: s.provider.K) -> Boolean
  = s.provider.hasKey(k)
```

**In `check`'s body** `s : State` has `P` abstract, so `s.provider.K` is **rigid** —
a type keyed by the path `s.provider` plus member `K`. The body type-checks by
*path identity*: `k : s.provider.K` is exactly the `K` that `s.provider.hasKey`
expects. The bound `requires DataProvider[P]` is **load-bearing for the abstract
body**: it is the dual of `SubscriberStore`'s `provides` (line above) — it gives an
abstract `P` its *declared interface* (`K`, `hasKey`), so `s.provider.K` is a
well-formed rigid neutral rather than "no member `K`". (`requires Spec[X]` names the
**carrier** `X`, the dual of `X provides Spec[…]`; the spec's own param `K` stays
abstract, projected as `P.K` — the type-receiver spelling, §5.3 / WI-428.) Without it `P`
is an unconstrained `sort P = ?` and the
abstract projection is ill-formed — the concrete call below needs no bound because there
`P` is instantiated to a provider.

**At a concrete call** the path grounds:

```anthill
check(state(provider = subscriberStore), "abc")   -- ✓  k : s.provider.K = String
check(state(provider = subscriberStore), 42)        -- ✗  42 : Int64 ≠ String
```

The trace — each step is existing or near-existing machinery:

1. **Construction infers `P`.** `state(provider = subscriberStore)` with
   `subscriberStore : SubscriberStore` ⟹ the occurrence's type is
   `State[P = SubscriberStore]`. *(Bidirectional inference on the constructor path —
   **WI-384**.)*
2. **Field access reads `P` back.** For a receiver of type `State[P = SubscriberStore]`,
   `s.provider` has the field's declared type `P` with `P = SubscriberStore`
   substituted from the receiver's type-args ⟹ `s.provider : SubscriberStore`.
   *(Field type through type-args — the same substitution `build_pattern_subst`
   already does for pattern field types.)*
3. **Project the member.** `s.provider.K` = the `K` member of `SubscriberStore`
   = `String` (it provides `DataProvider[K = String]`). *(The projection eliminator —
   **WI-376 / WI-397**.)*

## 2. The representation question (the one you raised)

> *Can't represent typed terms — or do we add an optional type to the expression?*

Anthill **already has the second**, and for the parametric wrapper it is enough. The
model separates:

- the **term** — hash-consed, structural, **untyped** (`state(provider = subscriberStore)`
  as pure structure);
- the **occurrence** — the expression node, which **carries a type slot** (the
  inferred type of *that* occurrence).

Path-dependent typing rides the occurrence's type slot; **no new kind of term**:

- at the **construction** occurrence, the slot holds `State[P = SubscriberStore]`
  (`P` inferred from the argument — WI-384);
- at the **`s.provider`** field-access occurrence, its type is read *from the receiver
  occurrence's type* by substituting `P` — i.e. `type(s.provider) = field-of(type(s))`.
  That is your *"field access from type."*

So the grounding rule `type(C(f = e).f) = type(e)` is realized as: the constructor
binds `P := type(e)` into the occurrence's type, and field access reads it back. **No
value reduction, no refinement type, no new term kind** — the existing
untyped-term / typed-occurrence split already carries it, *for the parametric
wrapper*. (The plain-field wrapper is where more is genuinely needed — §5.)

This is also the right *altitude*: it is type inference (a reduction in the **type**
term, `type(provider(s)) → type(ss)`), never value evaluation — `s.provider` the
expression does **not** reduce to `ss`.

## 3. The two rules (the spine)

1. **Grounding — track the expression's type through control flow.** `type(p.M)` =
   the `M`-member of `type(p)`, where `type(p)` is the receiver expression's type *as
   tracked at that program point* (flow-typing): a visible construction refines it
   (`type(C(f = e).f) = type(e)`), a declared parametric type carries it (`P`), and
   behind an abstraction boundary it is just the declared type. Concrete when
   `type(p)` pins `M`; **rigid** (keyed by `p` + `M`) otherwise — grounding reaches
   exactly as far as the tracked type carries information.
2. **Identity — σ-equality of the receivers.** A path type embeds its receiver: `y.T`
   is `ExprCarried(y, T)`. To decide whether `p.M` and `q.M` are the same type, the
   typer checks whether the receivers `p` and `q` are **σ-equal** — *the same term once
   the current substitution σ is applied*: resolve each through σ (following the
   `let`/unification aliases σ records) and compare structurally. It is a **check, not
   a binding** — never "could they be *made* equal" (that is unification, and it would
   be the unsound non-injective decomposition), only "are they *already* equal under
   σ". `let y = z` records `y ↦ z`, so `y` and `z` are σ-equal, so `y.T ≡ z.T` and
   `Cell[y.T]`, `Cell[z.T]` interchange; two distinct receivers stay distinct. Note the
   receivers are *values* (`s`, `s.provider`), not types — so this bottoms out in
   ordinary term-equality one level below the type-equality it defines (no circularity)
   and is purely compile-time (never the runtime `Value`). σ-equality sits **stronger
   than syntactic-path equality** (Scala, where `let y = z` leaves `y.T ≠ z.T`) and
   **weaker than semantic equality / unifiability**. Decidable; soundness is separate
   (immutable `let` ⟹ the aliased values are one runtime value). *(The flexible case —
   a receiver still a variable, so σ can't yet decide — suspends rather than guesses a
   binding; §4.)*

These are complementary, not competing: rule 1 says *what type* a projection
resolves to; rule 2 says *when two (rigid) projections are the same type*.

## 4. Equality is definitional conversion; constraints solve by delay

Path-type **equality** is not ML's nominal `sharing` — it is the **definitional
conversion** of a dependent type theory, restricted to three reductions and closed
under congruence:

- **ζ** (receiver) — `p.M ≡ q.M` when the receivers `p`, `q` are **σ-equal** (the same
  term once the substitution is applied — a non-binding check; `let y = z` ⟹
  `y.M ≡ z.M`);
- **δ** (manifest) — `p.M ⟶ τ` when `type(p)` makes `M` manifest (grounding, §3);
- **η** (`.Self`) — `p.Self ⟶ type(p)`, reifying the receiver's whole type.

The three are confluent (δ and η act on different members; ζ is orthogonal) and
terminate on finite type structure (recursive providers need the usual cycle guard).
A *rigid* `p.M` is a **neutral** — a projection stuck on a variable receiver — and two
neutrals are equal only structurally, never by inverting the projection.

**Projection heads are non-injective — the one soundness rule.** `peek(a).T` and
`peek(b).T` can both be `Int64` without `a = b`, so the unifier must **not** decompose
`p.M =?= q.M` into `p =?= q`. `ExprCarried` is an **opaque head** in unification:
δ-ground both sides and unify the results; if both stay neutral, **check σ-equality of
the receivers** — the **α-equality routine modulo the substitution's equivalence
classes**: compare structurally, two terms equal at a variable iff they are in the
**same class**, with α-renaming at binders. The routine **accepts the set of classes**
(σ as a union-find): a substitution `x ↦ y` (from `let x = y`, or a unification) puts
`x`, `y` in one class, so comparing `x.T` and `y.T` succeeds — `y.T ≡ z.T` for
`let y = z`, while two distinct receivers stay distinct, never forced equal by a
guessed binding (a *check*, never a *binding*). One routine serves both this receiver
check and α-equivalence of binders (arrow / dependent types — the deferred `Positioned`
reading). This is
a **custom unification rule at that head** (**WI-400**) — and it is the whole of what
keeps the equality sound. **In the Rust typer it is an arm of `unify_types`** (the
typer's own type-unifier — `unify_types` / `unify_view_structural` in `kb/typing.rs`,
*distinct* from the discrimination tree): a σ-equality check over the typer's
`Substitution` — resolve both receivers through σ, compare structurally, α-rename at
binders. ML never meets this — it only *checks* declared sharing, never *infers*
abstract-type equality; DTT meets it and answers the same way (neutrals are opaque).

> **Rust now, anthill later — why WI-400 does not depend on WI-370.** Today the typer is
> **Rust** (`kb/typing.rs`), with its own type-unifier `unify_types`, *separate from* the
> discrimination tree (which is the unifier only for *fact resolution* / SLD). So
> σ-equality is a Rust routine at the `ExprCarried` arm of `unify_types`, over the typer's
> substitution — no trie machinery. **WI-370** — custom unification *at a
> discrimination-tree node* — is the realization of the same idea in the *self-hosted*
> typer, where typing is re-expressed as anthill rules run by the SLD resolver
> (**WI-010**) and checked equal to the Rust typer (**WI-079**). That track is necessarily
> **downstream** of a working bootstrapped typer — the anthill typer cannot be landed
> before there is a typer to check its rules — so WI-370 sits *after* WI-400, never before
> it. WI-370 therefore leaves the `typing` build set for the self-hosting /
> everything-is-facts track (with its driver **WI-371**, the op-body-as-fact collapse).

**Inference = collect constraints, defer maximally, solve at the end** (the 011 view;
the resolver already is a constraint solver with delay/wake). A flexible
projection-equality `?p.M =?= ?q.M` arises only where a receiver is a logic variable —
i.e. in **rule bodies**, never in operation signatures — and is an ordinary delayable
goal: it suspends and wakes when its receivers bind, like every other goal over
unbound vars. **Delay, never reject.** Rejecting outside the pattern fragment would
make rule typing order-sensitive (a well-typed rule fails by atom order) and would
contradict the resolver's own delay discipline.

**The soundness invariant** is the repo's *loud error over silent skip*, lifted to
constraints: **every deferred constraint ends confirmed, refuted, or surfaced as a
residual obligation — never silently accepted or dropped.** Two implementation
obligations follow:

1. **Wake-registration** — a deferred `?p.M =?= ?q.M` is registered on its receiver
   vars, so grounding (`?p := P1`, `?q := P2`) re-checks it (`String =?= Int64` → fail).
   The resolver's delay/rotation already does this; the duty is not to let the goal
   fall off.
2. **Set-level final solve** — a residual `?a.K =?= ?b.K ∧ ?a ≠ ?b` is pairwise-fine
   but globally unsatisfiable unless two *distinct* providers share a `K` (a
   KB-existence question). Decidable over a finite KB — but only if the final solve is
   over the *set*, not per-constraint.

With that invariant the feared case — *unsatisfiable but uncaught* — cannot produce an
unsound **accept**: an undischarged residual becomes a reported obligation, not a
silent pass. The cost falls the other way (over-flagging a satisfiable residual —
incompleteness), which 011 reframes as a work-item.

**Residual accounting = 011's three levels**, read off the final set:

| final residual | typedness | guarantee |
|---|---|---|
| refuted | **ill-typed** (`¬∃` binding) | reject |
| free vars remain | **well-typed**, with obligations | sound only as "∃ a binding," not runtime safety |
| empty | **universally typed / ground** | the level realization / codegen requires |

So equality is conversion (ζ/δ/η over non-injective heads), inference is delay with
no-silent-drop, and "typed" is a three-level residual reading — the projection corner
is just the general typing architecture made concrete.

> **WI-403 refines the third row (§5.2).** An *interface-rooted* rigid residual is
> realizable without being ground: it lowers to a **host generic**, and each **concrete
> instantiation** grounds it (the caller's δ when its receiver is concrete; an
> abstract-context call propagates the neutral to its *own* interface —
> abstract-stays-poly, WI-376) — "ground" is required per instantiation, not at the
> definition. The middle row's existential reading ("∃ a binding") becomes the host's
> universal parameter exactly when the residual roots at the operation interface;
> a hidden-local root stays unrealizable (and §5 makes it unformable).

## 4.1 Realizing σ-equality on the Rust typer (WI-400) — eager let-alias + structural ζ

*(Added 2026-06-09, after **WI-399** landed the let-site elimination chokepoint and
the env-free `unify_types` boundary. Decision: **eager let-alias**, not σ-tracked
receiver vars.)*

§3–4 speak of "σ as a union-find: resolve each receiver through σ, following the
`let`/unification aliases σ records." **On the current Rust substrate that structure
does not exist.** The type substitution `Substitution.bindings` is `VarId → Value`
(logic-var bindings, plus the `lacks` row side-table); a `let y = z` is recorded in the
**typing env** as `y → type(z)` — the *type*, not the receiver alias `y ≡ z`. Nothing
maps a value-receiver name to its alias. So "resolve receivers through σ" has nothing to
read, and a union-find read *inside* `unify_types` would re-introduce the receiver
context that WI-399 deliberately kept **out** of the env-free unifier. WI-400 is
therefore realized as **eager let-alias canonicalization at the (env-bearing) site +
plain structural ζ in `unify_types`**:

**δ at the sites; ζ in `unify_types`.** δ-grounding (project the manifest member off the
receiver's *known* type) needs `type(receiver)`, which lives only in the env — so it
runs at the elimination **sites** that hold the env (operation call:
`check_apply_iter` / `param_to_arg_type`; let annotation: `visit_type` /
`var_bindings` — **WI-399's eager elimination *is* δ**). `unify_types` has no env, so
what reaches it is **already a neutral** (δ could not ground it at the site). Its WI-400
arm is therefore **purely ζ**: a structural equality of two neutral `ExprCarried` heads
— and it **replaces the WI-399 safety-net guard** (the `return false` on an `ExprCarried`
head) at that exact line. The "δ-ground both, then if-neutral check σ" of §4 is thus
**split across the two layers**, not one call.

**The operation-*body* site is WI-400's PRIMARY site (correction, 2026-06-09 — probes
BIDIR-3 / 3b).** δ runs not only at the call and `let` sites but at
**`check_operation_bodies`**, where each parameter is bound into the body env with its
*declared* type. A projection param type (`k: s.cell.T`) must be **δ-grounded against the
receiver param's declared type when manifest** (`s: Wrapper[P = Inner[T = String]]` ⟹
`k : String`) and **neutral-formed when abstract** (`s: State`, `P` open ⟹
`k : ⟨s.provider⟩.K`), *before* the body is checked. This site is currently **unwired** —
a manifest `k: s.cell.T` in a body stays the raw neutral `?.T` and the body fails
(`expected String, got ?.T`), and the §1 motivating example
(`check(s: State, k: s.provider.K) = s.provider.hasKey(k)`) *is* a body-check. So
**WI-400's primary work is the body-binding site**, not the `unify_types` ζ arm — the ζ
arm is *downstream*, the equality check between two neutrals the body-site produces. (At
the body site the receiver's type is the *declared* param type — fixed, **no**
bidirectional inference — so eager δ-ground / neutral-form there is sound and complete;
deferral remains only the flexible rule-body case.)

**Receiver aliasing is canonicalized eagerly at the `let`.** When `let y = <stable
receiver path>` binds `y` to a variable / field-access chain (`let y = z`,
`let y = s.provider`), the site records that `y`'s **receiver canonicalizes** to that
path (a receiver-alias entry in the env, alongside the type binding). Projection
**formation** (still at the env-bearing site) resolves a receiver through this map before
building the `ExprCarried`, so `y.M` and `z.M` both carry the **same canonical receiver
`z`** → the structural ζ in `unify_types` succeeds with no alias lookup of its own. That
is the "eager" in eager-let-alias: the alias is applied where the env is, so the neutral
that flows into the type is already canonical and `unify_types` stays env-free (the
WI-399 invariant). The §4 **union-find-over-σ generality is the deferred flexible /
rule-body case** — aliases introduced by *unification* (two receiver vars unified during
rule-body inference), which arise only where receivers are logic variables; there the
resolver's delay/wake supplies the equivalence dynamically, under no-silent-drop. The
base scope (operation signatures + immutable `let`) needs no union-find.

Only a **stable** path aliases: `let y = z` / `let y = s.f` canonicalize (immutable
`let` ⟹ the aliased names are one runtime value — §3's soundness note); `let y = f()`
does **not** — `y` is its own neutral receiver (`y.M` keyed by `y`), exactly as a fresh
abstract value should be.

**Two substrate changes WI-400 makes (base scope):**

1. **Abstract receiver → neutral, not error.** Today `project_type_member` raises a loud
   *"abstract-receiver projection is not yet supported"* when the receiver's member is
   not manifest. WI-400 replaces that with **returning the rigid neutral
   `ExprCarried(canonical-receiver, M)`** — this *is* the parked **WI-376
   abstract-stays-poly**, which WI-400 therefore **co-delivers** (it is the precondition
   for any neutral to exist for ζ to compare). The §1 working example needs *only* this
   plus structural ζ of **syntactically identical** receivers (`Ref(s).provider` appears
   identically in `k`'s type and the `hasKey` call) — **no alias map at all**; the
   let-alias canonicalization is the *increment* that buys the Scala divergence
   (`let y = z ⟹ y.T ≡ z.T`).
2. **A receiver-alias map on the env** (`Symbol → canonical receiver path`), populated at
   stable `let`, read at projection formation. New state, but env-local and scoped like
   `var_bindings`.

**Binder-free base scope.** Receivers here are first-order value paths (`s.f.g`) — no
binders — so the ζ check is a binderless structural compare. The "one routine, also
α-equivalence of binders (arrow / dependent types)" of §4 is the **deferred**
`Positioned` / arrow reading; the base WI-400 routine does not build α-renaming.

#### Increment C DELIVERED (2026-06-09) — eager let-alias (`let y = z ⟹ y.M ≡ z.M`)

The receiver-alias map (substrate change 2 above) landed, completing the WI-400 core. A
`let` whose value is a **stable receiver path** (a value reference / field-access chain —
immutable `let` ⟹ one runtime value) records the bound name's **canonical receiver path**
on the typing env (`TypingEnv.receiver_aliases`, populated at `LetAfterValue` via
`stable_receiver_path`; heads stored already de-aliased, so transitive `let w = y` resolves
to `y`'s target). Where a body's annotation is read (`read_written_annotation`) a projection's
receiver is read through that map by the elimination walk, at the receiver and before its type
(`project_expr_carried` → `build_projection_from_segs`), at any depth of the annotation, so `y.M`
carries the **same** receiver as `z.M` and the ζ arm equates them. *(Delivered as a step before
elimination, `canonicalize_projection_receivers`, which rewrote a TOP-LEVEL projection only, so
`(k: y.M, n: Int64)` and `Option[T = y.M]` kept a `y`-keyed neutral; WI-20261103-FV92R moved the
read into the walk and removed the step.)* `unify_types` stays env-free (the WI-399
invariant): canonicalization runs entirely at the site. An **unstable** value (`let y = pick(p)`) records no alias — `y`
stays its own neutral receiver (the §4.1 stability rule).

**No alias is not the same as no equality (WI-1082).** The stability rule decides only whether
the *receivers* are canonicalized to one path; the two projections can still be equal because
the callee's signature says so. When `pick` is a **member of the sort it returns**, §3's
parametricity tie makes its return this instance's parameter — `pick(p: DataProvider) ->
DataProvider` means `-> DataProvider[K = K]` — so `y.K` and `p.K` denote one type even though
`y` records no alias and is a distinct value. Independence needs a **foreign** reference: a
`pick` declared *outside* the sort has a parameter and a return that §3 keeps apart, and the
return's elided slot is then the existential WI-1063 opens to a fresh ρ per call.
`wi400_body_projection_test::let_unstable_value_does_not_alias` drives the foreign form;
`wi1082_self_return_tie_test::a_self_returning_member_result_shares_the_receivers_parameter`
drives the member one.

Two enabling fixes: `stable_receiver_path` reads the `Expr::VarRef` form a param/let
reference actually takes; and the loader's `try_expr_carried_projection` is now
**local-aware** (consults `lookup_local_name` before the static scope, mirroring
`remap_symbol`) so a projection off a **let-local** receiver (`let y = p; … : y.K`)
resolves its head at all — previously "unresolved name 'y.K'". Acceptance:
`wi400…::let_alias_canonicalizes_receiver` / `_distinct_receiver_rejected` /
`let_unstable_value_does_not_alias`. Limitation: the canonicalization handles the top-level
let-annotation projection; a projection NESTED inside a parameterized/denoted annotation is
unchanged (the same carrier-promotion boundary eliminate documents). **Value-position field
access** (`let y = s.provider`) remains a separate unsupported form (design §5.1 INC-1b), so
the let-alias is exercised via a value-reference receiver (`let y = p`, `p : DataProvider`).

#### Increment B DELIVERED (2026-06-09) — abstract→neutral + the ζ arm

The neutral-formation + σ-equality core landed; the **eager-let-alias** map (substrate
change 2 above) is **increment C** (above). What B does:

- **`project_type_member` → `ProjResult::{Grounded, Neutral}`** (the abstract→neutral
  relaxation, co-delivering **WI-376 abstract-stays-poly**). Neutral when the member is
  *declared* on the receiver's interface: a declared-but-unbound type-parameter of a
  concrete sort (`peek(l: List) -> l.T`, bare `List` — `T` is `List`'s param), OR a member
  lent to an abstract type-variable receiver by its declaring sort's `requires Spec[param]`
  bound (`s.provider : P`, `State requires DataProvider[P]`, `K` a param of DataProvider).
  A member **no** interface declares stays a **loud** error. The callers keep the original
  `ExprCarried` for a neutral (no reconstruction).
- **The declaring sort is threaded** from `resolve_field_type` (which knows the field's
  owning sort) through `resolve_receiver_path_type` → `project_type_member`, because the
  abstract type-param's *source identity* is **erased** on the substrate — it opens to a
  fresh logic var named `_`, so its sort (and thus its `requires`) cannot be recovered from
  the var alone.
- **The ζ arm** is `expr_carried_zeta`, shared by `unify_types` **and both
  `types_compatible` (subtype) dispatchers** (so the two relations refuse a bare projection
  symmetrically — the return-type conformance check goes through `types_compatible`, *not*
  `unify_types`). It replaces the WI-399 `return false` guard: two neutrals are equal iff
  same member off structurally-equal receivers; a neutral never equals a concrete type;
  placed after the `type_var`/`nothing` wildcards so a neutral still flows into an
  unconstrained var for inference.
- **`occurrence_structural_eq` (+ display) gained a `DotApply` arm** — a compound receiver
  `s.provider` is a `DotApply` occurrence, previously unhandled (so it compared unequal and
  printed `?`). Now ζ equates `s.provider` with `s.provider` and prints `s.provider.K`.
- **The body-site loop is a true fixpoint** (iterate while `decl` *changes*, not while a
  projection *remains*): a stable abstract neutral eliminates to itself and is bound as-is;
  only a post-fixpoint `Err` (genuinely un-dischargeable) is surfaced.

**Test matrix (acceptance):**

- **abstract-stays-poly** ✓ (B) — `peek(l: List) -> l.T` is well-formed (forms a neutral),
  and the WI-399 loud error is now reachable only for a *genuinely missing* member, not an
  unbound one (`wi376_projection_test::projection_bare_receiver_stays_poly`,
  `wi399_let_projection_test::let_projection_missing_member_off_abstract_is_loud_error`,
  `wi400…::abstract_projection_missing_member_is_loud`).
- **path-identity (within an operation)** ✓ (B) —
  `idK(s: State, k: s.provider.K) -> s.provider.K = k` typechecks: `k`'s type and the
  declared return are the *same* neutral (`wi400…::abstract_projection_path_identity_within_op`).
- **Non-decomposition** ✓ (B) — `s.provider.K` and `t.provider.K` are distinct neutrals; ζ
  does **not** unify `s =?= t` (`wi400…::abstract_projection_distinct_receivers_rejected`).
  This is the soundness core of the non-injective head.
- **body-site manifest δ-ground (BIDIR-3b)** ✓ (increment A) —
  `idElem(s: Wrapper[P = Inner[T = String]], k: s.cell.T) -> String = k` typechecks.
- **§1 *full* typechecks** — *not* B. The §1 motivating body `s.provider.hasKey(k)` needs
  abstract spec-op **dispatch** through the `requires` bound (resolving `hasKey` on the
  abstract `s.provider : P`) — a **separate concern** from the projection/ζ core (probed
  2026-06-09: the projection now forms the neutral; the residual error is *"unknown
  functor"* at the `hasKey` dispatch). The within-operation path-identity that the ζ core
  *does* deliver is `idK` above.
- **let-alias** ✓ (C) — `let y = z ⟹ y.M ≡ z.M`: `let y = p; let m: y.K = k` conforms via
  receiver canonicalization, while `let y = pick(p)` (unstable) does not alias
  (`wi400…::let_alias_canonicalizes_receiver` / `_distinct_receiver_rejected` /
  `let_unstable_value_does_not_alias`).
- **flexible / rule-body** — **deferred**: `?p.M =?= ?q.M` with logic-var receivers
  **suspends** (the resolver delay/wake); not formed in the base operation-signature scope.

**Deferred from B + C (all sound — no false accept; at most over-rejection / less-precise
error):**

- **nested let-alias canonicalization** — increment C canonicalizes a TOP-LEVEL
  let-annotation projection (`let m: y.K`); a projection nested in a parameterized/denoted
  annotation (`let m: List[T = y.K]`) is unchanged (the carrier-promotion boundary).
- **value-position field access** (`let y = s.provider`) — a separate unsupported form
  (§5.1 INC-1b); the let-alias is exercised via a value-reference receiver (`let y = p`).
- **cross-call neutral threading** — `relay(l: List) -> l.T = peek(l)` does *not* typecheck:
  at the call the neutral keeps the *callee's* receiver symbol (`peek`'s `l`) rather than
  substituting the argument expression, so it ζ-mismatches the caller's `l.T`. The
  call-site eliminator works on *types* and lacks the argument *expression* needed to
  rebuild the neutral's receiver. Incompleteness, not unsoundness (a neutral-vs-concrete
  return is still correctly rejected). Within-operation path-identity (`idK`) is unaffected.
- **carrier-precise `requires` matching** — `abstract_member_declared_by_requires` consults
  the declaring sort's *whole* `requires` chain rather than only the bound whose carrier is
  the specific param; matters only when a sort has several parameters each with their own
  `requires` (a minor over-acceptance).
- **abstract spec-op dispatch** for the §1 body (above) — its own concern.

### Bidirectional flow — the checklist example (WI-427 + WI-400)

The whole effort is rooted in **bidirectional** inference (WI-379). The acceptance
example below must thread information in *both* directions **and** through a projection —
it is the regression anchor for the `expected → argument` direction (**WI-427**) and the
projection it feeds. (The bidirectional-inference design itself — WI-379's delivered
`argument → expected` half and WI-427's `expected → argument` half, plus the variance
soundness caveat — lives in [`expansion-during-unification.md`](expansion-during-unification.md)
§8 + its variance note; this example is duplicated there by reference.)

```anthill
operation check(s: Wrapper[P = Inner[T = String]], k: s.cell.T) -> String
operation poly[X]() -> Wrapper[P = Inner[T = X]]      -- X appears ONLY in the return
operation caller() -> String = check(poly(), "abc")   -- must typecheck
```

Three flows must meet:

1. **expected → argument (WI-427, DELIVERED).** `poly()`'s `X` appears only in its
   return, so it is unconstrained *from the argument*; it is pinned to `String` only by
   the **param type** `Wrapper[P = Inner[T = String]]` flowing *down* into the argument.
   Before WI-427 this failed (`X unconstrained`) — args were synthesized in isolation
   (`push_visit_no_hint`). It is the half of "both sides" that used to be missing;
   `wi427_bidirectional_flow_test`'s three rows are live and carry no `#[ignore]`.

   **AND IT DOES NOT REACH AN ∃-BOUND SLOT, which is the boundary worth stating beside
   it** (WI-20260921-EE0EP). `poly`'s `X` is **∀**-bound — the CALLER chooses, so an
   expectation may solve it. A return's omitted named slot is **∃** (§"In a RETURN the
   quantifier flips to ∃", WI-1063): the producer already chose and packed, and the use
   site opens a fresh skolem. MEASURED on `mk() -> MySet[T = String]` with the slot
   omitted: the expectation DOES flow down — the refusal reads *"expected
   `MySet[T = String, O = ByLength]`, got `MySet[O = ?O, T = String]`"*, naming the
   pushed type — and correctly fails to unify, because solving `?O` from the expectation
   would let a caller assert a witness the producer never packed. Bidirectionality is
   working there and declining; the missing piece is not a direction but a **default** on
   the slot, which would make omission *mean* one determinate provider so producer and
   consumer reconstruct the same witness instead of one of them guessing.
2. **projection off the now-grounded receiver (WI-398, delivered).** With
   `poly() : Wrapper[P = Inner[T = String]]`, the call-site projection `s.cell.T` grounds
   to `String`.
3. **argument → parameter (WI-379, delivered).** `"abc" : String` checks against
   `k : String`.

Soundness twin: `check(poly(), 42)` must be **rejected** for the *right* reason
(`k : String`, `42 : Int64`) — not the current `X unconstrained`. When both pass,
"bidirectional from both sides" is restored end-to-end. **On-disk anchor:**
`wi427_bidirectional_flow_test`, `#[ignore]`'d until WI-427 lands.

## 5. What the harder cases add (deferred)

- **Plain (non-parametric) field** — `entity stateErased(provider: DataProvider)`.
  The construction's type is just `StateErased`; the declared field type
  `DataProvider` does **not** carry the specific provider, so
  `stateErased(provider = ss).provider` grounds only if the type is **refined** to
  record the field's actual type (`StateErased{provider: SubscriberStore}`). *This* is
  where "typed terms / refinement types" are genuinely required — and it is why the
  parametric form is the right starting point. (Scala 3's experimental `tracked val
  provider` is exactly this route: it keeps the constructor argument's precise type in
  the instance type, grounding `stateErased(provider = ss).provider.K`.) An abstract
  `stateErased` param stays rigid regardless.
- **Arbitrary-expression receiver** — `(expr).M`. The substrate already holds the
  receiver as a `NodeOccurrence`, so the type machinery is uniform; it adds (a) a
  grammar form (`(expr).M` does not parse yet) and (b) a **stability guard** —
  projecting an *abstract* member off an *unstable* receiver is a loud error
  (`makeProvider().K`); `let p = makeProvider(); p.K` is the escape.
### Sealing & escape (ML's avoidance problem) — resolved: the base model is escape-free

A path type is **rigid** (ungrounded) only when its receiver's type is abstract, and
that abstraction always comes from a **declared** boundary — it is never minted inside
a body. So a rigid `p.M` roots at exactly one of three places, and only the last can
escape:

| root of a rigid `p.M` | in scope | escapes? |
|---|---|---|
| **top-level / global** (`defaultKVStore`) | everywhere | never (ML's `Stdlib.Map.t`) |
| **operation interface** (a param / type-param) | the op + its callers | never (rooted at the boundary) |
| **hidden local** (sealing / existential-unpack / local type definition) | one body | yes — *and all three are absent* |

All three hidden-local introducers are **absent from the base model** — no sealing (an
abstracting return), no existentials, no local sort definitions — so no scope-local
type can be *formed*. Escape (ML's avoidance problem, where no principal avoiding-type
exists) is therefore **unformable, not merely rejected**.

**The deeper reason it cannot arise: abstraction is a call-site contract, discharged
statically per call.** `requires` and `ensures` are one mechanism — the
dictionary-passing / `req_insertion` path (011's per-call elaboration, resolved at
type-check time):

- **`requires`** discharges an op's abstract **inputs** — the caller supplies the
  dictionaries;
- **`ensures`** discharges its abstract **outputs** — the caller assumes the manifest
  facts (`ensures result.K = String` is ML's `with type t = string`, a translucent
  manifest written as a postcondition — sound because types are terms, so an equation
  is a fact).

Both **ground the abstraction at the call**, from the caller's view, so nothing
abstract *survives* a call into runtime — hence no escape and no runtime existential
packaging. An abstraction **not** discharged at the call (an unmet `requires`, an
un-manifested `ensures`) is an undischarged residual → no-silent-drop **rejects** it
(§4). That yields one rule:

> **A return must be interface-expressible** — concrete, rooted at the op's own
> inputs, or made so by an `ensures` manifest. The `requires`/`ensures` dual covers
> abstract inputs and outputs symmetrically.

**Build note.** Implement **strict** first — *forbid the abstracting return* (a return
must be concrete or input-rooted); it is the degenerate case and covers every current
use-case. Add the **`ensures`-manifest** admit-form (translucent returns — `K`
manifest, `V` still abstract) when a real need appears. **Existentials** — deliberately
letting an abstraction *outlive* its call — are the separate opt-in, co-designed
if/when wanted.

> **Strict gate DELIVERED — WI-401 (2026-06-09).** `abstracting_return_error`
> (`kb/typing.rs`), called in `check_operation_bodies` in the SUCCESS branch of the
> return-conformance check (after the body conforms), rejects exactly the sealing return:
> the body's value type **provides** the declared return's base spec (`sort_provides_-
> admissibly`, the concrete→bare-spec upcast), the base sorts **differ** (a same-sort
> return carries no new abstraction — input-rooted), and the return leaves ≥1 of the spec's
> members **unbound** (a bare *or partial* manifest; a fully-manifest `DataProvider[K =
> String]` / `Stream[T = Elem, E = {}]` binds them all and is admitted, the members rooting
> at the op's inputs). This **supersedes WI-344's provider-admissibility at the *return*
> position** (the bare form was the escape); WI-344 admissibility stays at the *argument*
> position (the `requires` input dual). The diagnostic names the unbound members. Tests:
> `wi401_escape_free_return_test`. The **`ensures`-manifest admit-form is WI-402** (the next
> ticket); existentials remain the deferred opt-in.

### `ensures Spec[C]` — the output dual of `requires` (WI-402, reframed 2026-06-09)

The admit-form is *not* a postcondition that equates a type member (`ensures result.K =
String` — a static **type** equation wearing a runtime **value-postcondition**'s clothes; a
strange form). It is **`ensures Spec[C]`, the exact mirror of `requires Spec[C]`** — one
mechanism, the arrow flipped:

| | carrier | who discharges | who benefits | dict flow |
|---|---|---|---|---|
| `requires Spec[C]` | abstract **input** | the **caller** (`req_insertion`) | the body (gets `Spec` on `C`) | **in** |
| `ensures Spec[C]` | abstract **output** | the **operation** (its body proves it) | the **caller** (gets `Spec` on the result) | **out** |

A member is pinned by **binding it in the spec application**, exactly as `requires` does —
`ensures Spec[C, K = String]` manifests `K` (translucent); `ensures Spec[C]` leaves it
abstract. Two regimes fall out of the same surface:

- **bound** (`ensures Spec[C, K = String]`) — translucent manifest, `K` fully concrete. The
  simple case: reuses provider-admissibility + the WI-401 admit. The remaining gap is
  *binding-precise* provider-admissibility (`sort_provides_admissibly` is bare-only today, so
  even `-> DataProvider[K = String] = s` from a providing carrier is rejected).
- **unbound** (`ensures Spec[C]`) — an **interface-rooted existential**: an abstract `C`
  usable only through `Spec`. This is escape-free *for the right reason* — §5's escape table
  middle row ("operation interface" root) never escapes, and the `ensures` clause names `C` in
  the signature (visible to the caller), so `c.M` is a neutral rooted at the op interface, not
  a hidden local. So the existential return stops being §5's deferred "deliberately-let-it-
  escape" opt-in: controlled by `ensures`, it is safe. It is the genuinely new capability
  (Rust `-> impl Trait`, ML abstract-type-with-signature).

**The MEMBERS are existential too, and the caller opens them (WI-1063).** `ensures Spec[C]`
leaves both `C` *and* every unwritten member abstract, and both are enforced at the consumer:
`needs_mem(openOne(m))` is refused because the carrier is a `KVStore` and not the `MemStore`
that witnessed it, and `needs_int_key(openOne(m))` is refused because `openOne`'s `K` is a
fresh skolem — not the `String` its witness happens to carry, and certainly not the `Int64`
the demand asked for. Until WI-1063 only the carrier half held: the loader rewrites the return
to a bare `-> Spec` (`strip_spec_carrier`), so the members rode the ordinary width-tolerant
expansion and a demand could name them into existence. The two halves are one rule now — a
bare or partial return is the *implicit* spelling of this same existential, opened at the same
place (kernel-language.md §"Expansion during unification"). `wi402_existential_return_test::-
an_existential_results_members_are_abstract_to_the_caller` drives both halves together.

#### Worked example — a factory returning an interface

```anthill
sort KVStore
  sort K = ?
  sort V = ?
  operation get(s: Self, k: K) -> Option[V]
  operation put(s: Self, k: K, v: V) -> Self
end

sort MemStore                                    -- in-memory backend
  provides KVStore[K = String, V = Bytes]
  entity memStore(...)
end
sort DiskStore                                   -- on-disk backend
  provides KVStore[K = String, V = Bytes]
  entity diskStore(path: String)
end

-- `C` is introduced by the `ensures` and EXISTENTIALLY quantified — the OPERATION picks it
-- (here, at runtime from `cfg`), not the caller. Contrast a `requires`/type-param `C`, which
-- the caller picks. The op promises: ∃ C. C provides KVStore[K=String, V=Bytes], result : C.
operation openStore(cfg: Config) -> C ensures KVStore[C, K = String, V = Bytes] =
  if cfg.persistent then diskStore(cfg.path) else memStore(...)
```

```anthill
let store = openStore(cfg)        -- store : C, an opaque carrier known to be a KVStore
KVStore.put(store, "k", bytes)    -- uses the interface; never learns Mem vs Disk
```

**Why this is unwritable today, and what it exposes.** The two `if` branches are `MemStore`
and `DiskStore` — *no common concrete type*, so the branch-join has no LUB (WI-287, "match
takes branch-0 type, no lub"). A bare `-> KVStore` return is the WI-401 escape. So
`ensures KVStore[C, …]` is **simultaneously the existential packaging and the explicit upper
bound the join needs**: it is not only "factories," it is the principled answer to "how do
divergent branches unify on an interface."

**Typing story.**
- *Producer.* Each branch's value type must **provide** `KVStore[K=String, V=Bytes]`
  (`MemStore`, `DiskStore` both do); the branch-join unifies them to the existential `C`
  (the `ensures` spec is the join's upper bound, not branch-0). The op's body discharges the
  guarantee.
- *Consumer.* `store : C` is abstract; the `ensures` lends it `KVStore`'s interface, so
  `KVStore.put(store, …)`/`store.put(…)` resolves against `KVStore` (a neutral receiver,
  abstract-stays-poly — the WI-376/400 path) — interface-rooted, never grounded to a concrete
  backend at compile time.
- *Eval.* The op returns a concrete value (a `memStore`/`diskStore` entity, carrying its real
  sort); `KVStore.put` dispatches on that runtime sort — so the **dict flows out** with the
  value (the eval dual of `req_insertion`'s dict-in).

**Symmetry, not a free copy.** The *bound* case reuses the `requires` world directly (the dict
is a constant — just binding-precise admissibility). The *unbound* case needs the genuinely
dual plumbing the `requires` code lacks: the op constructs the evidence and the caller receives
it on the result value (dict-out). Symmetric in concept, new implementation.

**Status / driver.** **DELIVERED 2026-06-14 (WI-402 existential half).** Both regimes
work end-to-end against the KVStore factory fixture (`wi402_existential_return_test.rs`):
load + admit, branch-join on the ensures bound, dotted dispatch at the caller, and the
dict-out at eval. The first real driver remains the **anthill-todo pluggable backend**
(`examples/github-todo/docs/pluggable-backend.md`); this KVStore example was its rehearsal.

**Implementation (the load-bearing choices).** The carrier `C` is introduced *implicitly* —
no separate binder — when the return type is an undeclared Capitalized name that is also the
carrier (first positional) of an `ensures Spec[C, …]` clause (the loader's
`detect_existential_carrier`; a concrete-sort return carrying an `ensures` is left alone).
The loader then **rewrites the return type to the ensures spec with the carrier dropped**
(`Spec[K = String]` bound, or a bare `Ref(Spec)` unbound) and registers `C` as an op-scoped
type variable so the `ensures` clause itself still resolves. Consequences, both deliberate:

- The **bound** case (`ensures Spec[C, K = String, V = …]`) reduces *exactly* to the
  delivered manifest-return half — the rewritten return is a full manifest, so the WI-287
  branch-join takes the spec as its upper bound for the divergent backends and the WI-401
  gate sees all members bound (no escape). No new typer code beyond the rewrite.
- The **unbound** case (`ensures Spec[C]`) is a bare-`Spec` return; the WI-401
  `abstracting_return_error` gate **skips exactly the ops the loader existential-rewrote**
  (recorded in `kb.existential_return_ops`). The skip is keyed on *the rewrite having
  happened*, NOT on an `ensures` merely naming the return sort — so a bare `-> Spec` return
  whose written type is a real sort (the WI-401 sealing escape) is still rejected even with an
  `ensures`. The caller sees `store : Spec` (carrier abstract) and dispatches through the
  interface via the ordinary abstract-receiver path; eval dispatches on the concrete value's
  runtime sort (value-directed dispatch — the dict flows out, no new code).

**Caveat / deferred.** The dispatch surface is the **dotted/receiver form** (`store.op(…)` /
`Spec.op(store, …)`); a direct `op(store)` call to a body-less spec op does not resolve
regardless of the existential (a pre-existing spec-op-call limitation). Two refinements are
deferred (sound, no driver): the named carrier `C` is *dropped* by the rewrite rather than
preserved as a distinct nominal, so two existentials returning the same spec are not kept
non-injectively distinct (matters only for the multi-existential abstract-member case — the
worked example uses a single result through the interface); a **carrier-valued member**
(`ensures Spec[C, V = C]`, a member typed as the result itself) is kept by the rewrite but
does not fully type-check — the abstract carrier `C` is not unified with a provider's concrete
member, a separate conformance gap; and a bare abstracting return via an `if`-join *without*
an `ensures` is currently accepted (a pre-existing WI-401 gap for join-typed bodies, orthogonal
to this work — the direct upcast is correctly rejected).

## 5.1 Value-position projection — projection is one arm of the *generic dot*

The projections so far are **type-position** (`k: s.cell.T`, a return / param / effect
annotation). The **value-position** form is the simple-looking case the architecture
currently *misses*:

```anthill
let x = [1,2,3].T     -- x = Int64, a value of sort Type
```

`.T` projects the element-type member off the receiver's type and **reifies it as a
value** (`anthill.prelude.Type` is `sort Type = ?`, the opaque handle for a reified type
— types are terms). The meaning is exactly δ-grounding (§3 rule 1):
`type([1,2,3]) = List[Int64]`, project `T` ⟹ `Int64`; so `x : Type`, `x = Int64`.

**Why it errors today, and the global gap.** Value-position member access goes through
*one* place — the `DotApply` build frame in `kb/typing.rs` — which resolves `member`
**only to an operation** (a method, or a spec-provided op), synthesizing
`op(receiver, …)`; anything else falls to `DotDispatchNoMatch`. So `[1,2,3].T` looks for
an *operation* `T` on `List`, finds none, and errors (*"no such member (dot dispatch)"* —
probe-confirmed, 2026-06-09). Meanwhile the **type-position** projection is a *separate*
subsystem (`eliminate_type_projections` → `resolve_receiver_path_type` →
`project_type_member`). The two share nothing but `project_type_member`, and the
value-position dot never reaches it.

That is the **"something global we are missing"**: *member resolution off the receiver's
type is one operation with several arms — method, field, and type-member projection — and
`project_type_member` is the type-member arm.* The value-position dot wires only the
method arm; the type-position path reimplements receiver-typing (`resolve_field_type`) and
uses `project_type_member` directly. The unification is a single resolver

```
resolve_member(type(receiver), member) -> Method(op) | Field(τ) | TypeProjection(τ)
```

used by **both** the `DotApply` frame and the annotation-side receiver resolver. `.Self`
(η) is the whole-type case of the `TypeProjection` arm; plain value-position field access
(the existing **INC-1b** follow-up — see the `DotApply` frame's TODO) is the `Field` arm.
So the right altitude is not "add a value-position `.T` special case" but "give the dot
its `TypeProjection` arm, the same one the annotation path already projects with."

**Implementation (value-position, concrete — the immediate win).** In the `DotApply`
build frame, *before* the `DotDispatchNoMatch` error and after method resolution fails:
if `member` is `Self` or a type member the receiver's sort declares
(`kb.type_params_of_sort(recv_sort)` contains it), call
`project_type_member(kb, &recv.ty, &short, &ctx, dot_span)` — **the receiver's type
`recv.ty` is already inferred and in hand** at this frame (it is what `recv_sort` is read
from), so no bespoke receiver-typing is needed here, unlike the annotation path. Produce a
`TypeResult` whose **value** is the reified projected type and whose **type** is
`anthill.prelude.Type` (the typer already mints this sort for type-valued expressions,
`kb/typing.rs:1595`). A concrete receiver ⟹ δ-grounds to the member (`Int64`); an abstract
receiver ⟹ a **neutral** `Type` value (the WI-400 relaxation: project returns the rigid
neutral rather than erroring).

**Relationship to WI-400 / eager-let-alias.** `[1,2,3].T` is a *concrete* receiver, so it
is pure δ — no σ-equality, no aliasing. The two meet only when the receiver is abstract:
`let a = abstractProvider; let x = a.K` makes `x` a neutral `Type` value, and
`let z = x` aliases it (eager-let-alias, §4.1), so `z` and `x` denote the **same** neutral
type. So value-position projection rides the *same* δ / ζ / eager-let-alias model — it is
not a new mechanism, only the missing wiring of the type-member arm into the generic dot.

## 5.2 Host realization of an ungrounded projection — rule decided (WI-403)

A rigid `s.K` that survives δ means the operation is *intentionally polymorphic* over the
member (§4's middle residual level: well-typed, with obligations — realizable despite §4's
"codegen requires ground" row because the residual roots at the operation interface, so
every *concrete instantiation* grounds it, while an abstract-context call re-roots the
neutral at its own interface; see the refinement note under the §4 table) — the host
language must make that polymorphism explicit. **Decision (2026-06-09): in the Rust full mapper (WI-002 /
proposal 029's `anthill-rust-gen`), spec-sort members lower to associated types, and the
projection lowers to `S::K` off the receiver lifted to a named generic** —
`check(s: KVStore, k: s.K)` → `fn check<S: KVStore>(s: &S, k: S::K)`; a manifest member
becomes an equality bound (`S: KVStore<K = String>`); the lift-to-parameter form
(`fn merge<K, A: KVStore<K = K>, B: KVStore<K = K>>`) is reserved for constraining two
receivers to *share* a member. Associated types are forced, not chosen: δ's "project *the*
manifest member off the receiver's type" is the functional-member reading — one provider,
one binding — which is exactly Rust's `type K;` (trait generics encode the
multi-instantiation reading, under which `s.K` would be ambiguous). The induced host
generic is the receiver itself, so the ticket's decidability property ("receiver in scope
⟹ nameable") is the lifted `S`. The normative rule lives in
`docs/rust-forward-mapping.md` §2.14; the emitter lands with the WI-002 KB-driven mapper
(WI-403 stays open, re-pointed onto WI-002). The bootstrap (parse-IR) mapper is exempt —
projections are outside its scope and must be rejected loudly, never lowered by stripping
the receiver.

## 5.3 Type-receiver projection — `RigidTypeProjection` (decided 2026-06-10)

§1's own commentary prescribes `P.K` — projecting the spec's still-abstract param off the
*type parameter* the `requires` bound names — yet every form so far keys on an
**expression** receiver (`ExprCarried`). The type-receiver spellings are real needs:

```anthill
operation a(k: MemStore.Key) -> String                  -- manifest: = String
operation getKey(w: Wrapper, k: P.Key) -> P.Key         -- rigid type param (the §1 form)
operation roundtrip(s: Storage, k: Storage.Key) -> …    -- bare-spec sugar
```

**Today all three mis-load (probed 2026-06-10).** The WI-376 classifier
(`try_expr_carried_projection`) gates on a VALUE head; a type head falls through to
`remap_name`, which emits only an *"unresolved name"* **warning** and mints a degenerate
nominal sort literally named `MemStore.Key`. Both failure directions are live: a **false
reject** (`expected String, got MemStore.Key` — semantically it *is* `String`) and a
**false accept** (`roundtrip`'s two `Storage.Key` positions conflate to one meaningless
global nominal — Scala 2's carrier-conflating `T#K` arriving by accident). Making the
fall-through a **hard error** is its own seam (**WI-429**), deliverable before and
independently of the form below.

**Why not a general `TypeMember(τ, M)`.** Projection off an arbitrary type is the `T#K`
mistake Scala 3 removed: keyed on a *bare spec*, it would equate `a.K ≡ b.K` for two
values that are different concrete providers. The sound fragment is exactly the **rigid**
one — projection off a type *variable* pinned per instantiation (the functional-member
reading WI-403 already decided for the host: associated types, one provider one binding).
The head admits only that fragment, and says so in its name.

### The form (WI-428)

```anthill
entity RigidTypeProjection(requires: Term, var: Type, member: Symbol)
```

- **`requires`** — the **canonical bound application** (named-sorted; a positional
  application is sugar for names), *not* the bare spec symbol: two same-spec bounds over
  distinct bindings (`requires Convert[A = X, B = Y]` vs `… B = Z`) lend distinct
  members and must stay distinct identities. (The dict-passing side already has this
  ambiguity filed as **WI-419**; the type side carries the full application from day one
  instead of re-filing its twin.)
- **`var`** — the carrier's actual **type-var term** (plus the source name for display).
  Holding the var, not a name, makes δ-on-binding an *ordinary σ walk*: an instantiation
  binds the var and the projection grounds through `project_type_member` with no bespoke
  machinery — which also buys this head **cross-call neutral threading** for free (the
  callee's neutral grounds under the caller's substitution; `ExprCarried`'s
  symbol-keyed gap does not apply).
- **`member`** — the spec's declared param **name**. Identity is by name, never by
  position — there is no `<A as Convert<B>>::M` positional puzzle, because the bound
  binds *every* param by name, carrier included
  (`requires Iterable[C = C, Element = Element, E = E]` is the stdlib norm).

Strictly `(requires, member)` is the identity — `var` is recoverable as the carrier
binding inside the application; the slot is kept for display and the WI-403 lift.

### Formation — rigid by construction

The constructor is reachable **only for the stuck case**; a ground projection never
becomes one:

1. **δ at formation** — a manifest receiver (`MemStore.Key`, a bound alias) grounds
   immediately; nothing is stored.
2. **δ through the bound** — a member the bound application *binds* grounds through it:
   `requires Storage[P, Key = String]` ⟹ `P.Key = String` at formation. Only
   **bound-open** members form the projection.
3. A member the spec does not declare is a **loud error** at formation.

So a stored `RigidTypeProjection` is well-formed by construction — no environment is
needed to validate it (contrast the delivered `ExprCarried` neutral, whose declaring
sort must be threaded sideways because the param's source identity erases to a fresh `_`
var).

### Grounding a bound-open member at a binding (WI-20261003-QGVB1, 2026-10-14)

A bound-open member is open in the BOUND, not in the program: `requires Storage[C = P]`
is `Storage` at `C = P` and any `Key` (kernel-language §8.1), and wherever `P` is bound to
a type the member is what the provision answering the bound there says. At `P =
MemStore`, `P.Key` is `MemStore`'s `Key` — `String` where `MemStore provides
Storage[C = MemStore, Key = String, …]`. Two places bind `P`, and both read it so:

- **a provision** of the declaring sort (`Car provides Sp[P = MemStore]`): the member rule
  reads the spec's `x: P.Key` as `String`, which is what a member writing `MemStore.Key`
  reads, so the member written as the spec writes it fits;
- **a call** that binds `P` (by its receiver's provision, its arguments or a bracket): an
  argument at `x: P.Key` is checked against `String`, and a result typed `P.Val` is
  `Int64`. An operation's own bound (`f[X](…, y: X.Q) requires Pair[P = X]`) is read the
  same way.

"The provision answering the bound" is the one provision that answers the slots the bound
writes, or several that name one type for the open member, a witness included. Two that
name different types (`LeafLeaf` at `Pair[P = Leaf, Q = Leaf]` beside `AnyPebble[X]` at
`Pair[P = X, Q = Pebble]`) leave the member unread at that binding. A call whose argument
would be checked against it is then refused, where the neutral would have taken any
argument while the dictionary handed to the callee is at one type. This holds whoever
supplies that dictionary — a caller's `requires` that writes `Q` supplies the requirement,
but the call still cannot read `P.Q` off it. Where no bound lends the member (the WI-383
self-carrier reading of an operation's own parameter), nothing changes.

The bound is read as the formation read it: a written `?` in it is a member left out, so
`requires Storage[C = P, Key = ?]` forms and grounds `P.Key` as `requires Storage[C = P]`
does.

**ζ** — two projections are equal iff same `member`, same canonical `requires`
application, and carrier vars **in the same σ-class** — a *check*, never a binding (the
§4 non-injectivity rule unchanged: never unify two vars to force `P.Key ≡ Q.Key`).

### Bare-spec sugar

`Storage.Key` (the spec sort itself as receiver) is **never** a type of its own — it
desugars at classification when exactly **one** carrier of `Storage` is in scope: a
*value* carrier → that carrier's `ExprCarried(s, Key)`; a *type-param* carrier → its
`RigidTypeProjection`; inside the declaring sort it is the qualified spelling of bare
`Key`. Two carriers in scope → loud ambiguity error naming the explicit forms. The
degenerate global nominal is never an outcome.

### Relation to `ExprCarried`

`ExprCarried` remains the general head — required wherever the receiver's *type* does
not carry identity (the §5 erased plain field `provider: DataProvider` has no instance
var to key on). But where the receiver's type *is* carried by an instance var,
var-keying is semantically exact: fields typed by the same `P` instance share the member
(same instantiation — the functional reading), while two `State`-typed params each open
fresh `P` instances, so `s.provider.K ≠ t.provider.K` — the delivered WI-400 verdicts
reproduce. The recorded (not scheduled) convergence: normalize such `ExprCarried`
neutrals to the var-keyed form, which makes carrier-precise `requires` matching
(**WI-430**, promoted from WI-400's deferred list) hold by construction.

**Delivered for the body's own parameters (WI-20261103-G5FK3, 2026-11-29).** Where the
receiver's type is one of the type parameters of the body it is read in — an operation's
bracket parameter or its sort's `sort P = ?`, as the body's rigid — and a `requires` of
the declaration that declares it names it, the projection IS the var-keyed form: `x.Key`
off `x: P` under `requires Storage[C = P]` is the `RigidTypeProjection` a written `P.Key`
is (the same term), and under `Storage[C = P, Key = Int64]` it is `Int64`
(`bounded_param_member`). The receiver may be a field path: `b.v.Key` over `b: Box[T =
P]`, and `s.provider.K` off `s: Self` inside `State`, where `t.provider.K` is now the same
type — the "fields typed by the same `P` instance share the member" verdict above. A call
reads the callee's projection off the type the callee DECLARES for the receiver, so it is
the callee's `P.Key`, read at what the call binds `P` to as a written one is — through the
callee's bound, where reading it off the argument's type by name refused an argument whose
sort provides two specs declaring the member. Not converged: a receiver whose type a field
path opens fresh (`s: State` from outside, its `P` an instance variable of `s`) keeps the
`ExprCarried` neutral and WI-430's gate.

### Groundedness stratification — the representation contract

*(The invariant pressed in review 2026-06-10: "`Type` is term-backed for
efficiency/history, but can be directly represented as the enum, and the mapping is
known" — this must survive neutrals.)*

`Type` has three citizen classes; the enum mapping stays total over all three because
the contextual part never lives *inside* the value:

| class | forms | meaning lives in | in facts / at runtime |
|---|---|---|---|
| **ground** | sorts, applications, arrows, … | the value itself (denotes; host-maps) | yes |
| **flexible** | `TypeVar` | σ (the substitution) | no — typing-time |
| **rigid neutral** | `ExprCarried`, `RigidTypeProjection` | the instantiation (interface-rooted) | no — typing-time |

The fences: a neutral roots only at an operation interface and dies at instantiation
(escape-free, WI-401) — it never lands in an asserted fact; **runtime `Type` values stay
ground** (at eval the receiver carries its real sort, so a value-position projection
δ-grounds dynamically — `extract` never meets an un-eliminable projection at runtime)
— **but read §5.5 before relying on that last clause**: a receiver names its sort and
NONE of its type arguments, so it grounds a projection its own data determines and no
other, and a WITNESS member (a named requirement slot) is exactly the case it does not;
and the host mapping is known per class — ground as today, rigid by the WI-403
transliteration `(Convert[A = X, B = Y], X, M)` → `<X as Convert<B = Y>>::M` (carrier
param → `Self`, other bindings → equality bounds, member name → associated-type name).
The neutral forms stay in the reflected `TypeExtractor` *deliberately*: the
enum-representability property exists for the self-hosted typer (WI-010 / WI-079), and
that consumer must case over neutrals to implement δ/ζ at all.

**Extractability criterion (added 2026-06-11).** Totality of `extract` is not enough —
the `Error` variant satisfies it vacuously. The committed criterion is stronger:

> **No type is ever represented as an opaque value. Every type value's backing term
> has a clear term identity and classifies into exactly one *structural*
> `TypeExtractor` variant. `TypeExtractor.Error` is reserved for genuinely malformed
> USER input — it is never a shape the system itself mints or stores.**

(`sort Type = ?` being an opaque *handle* is unaffected — WI-361's contract is exactly
that the handle's backing term carries the reflected structure; this criterion pins
that the backing term always *has* extractable structure.) Consequences, with the known
violation named:

- every new type form ships with its `TypeExtractor` variant + recognition **as part
  of the form** (§5.3's `RigidTypeProjection` complied; §5.4's application classifies
  as `Parameterized` with a rigid-param base — whether that reading or a dedicated
  variant is the honest one is decided at WI-383's implementation, but it must
  classify);
- **known violation**: `provides`/`requires` binding values store plain sort names as
  a NULLARY `Fn{S}` (`name_to_sort_term`), which `extract` classifies as `Error` — the
  Ref-vs-nullary-Fn divergence WI-391 decides. This criterion is decision pressure for
  WI-391: whatever the fact-side reading, a binding value **used in a type position**
  must lower to the extractable type shape (`Ref(S)` / `Fn{S, named}`), not the opaque
  nullary functor. WI-428's `normalize_ground_leaf` is this criterion's *local* fix at
  one consumer (δ-grounding); the WI-391 decision is the global one;
- a spec-application record (`SortView`) is not a type value: where one would flow
  into a type position (δ-through-the-bound), it must normalize or fail loudly —
  never be stored as the type (the §5.3 eliminator already complies);
- instance-fact bindings (§5.4 / WI-431) inherit the rule: the fact's type-valued
  bindings must lower extractably before they reach any type position.

## 5.4 Higher-kinded emulation — applications, fill-as-requirement-discharge, instance facts (decided 2026-06-11)

Driven by proposal 002's `CpsMonad` (the dotty-cps `CpsMonad[F[_]]` shape) and **WI-383**
(structured sort params + `T.V`, whose immediate driver is the sound `Modify` value-type
tie). **Probed 2026-06-11: 002's surface already loads** — a structured member sort
(`sort F` with nested `sort T = ?`, the body form) with applications `F[T = A]` /
`F[T = B]` in operation signatures parses, loads, and passes `anthill check`. The
application is an ordinary term whose functor is the **rigid param symbol** `F` — the
head is never a logic variable, so the fragment stays first-order and decidable (the
Miller-pattern concern of 002 §Higher-Order Unification arises only in rule bodies,
where heads can be flexible). What is missing is purely the instantiation-time
semantics (WI-383: "no semantic support") — supplied by **marking the carrier a
non-rigid type variable** so it has a backing var to fill (*The carrier is a non-rigid
type variable*, below).

### The two rigid heads — the algebra

| head | example | decomposition | role |
|---|---|---|---|
| `RigidTypeProjection` (§5.3) | `C.Elem` | **non-injective — never decompose** (`p.M ≟ q.M` ⇏ `p ≟ q`, the WI-400 rule) | read a member |
| rigid-functor **application** | `F[T = A]` | **injective — always decompose** (`F[T=A] ≟ F[T=B]` ⟹ `A ≟ B`; once `F` fills, `F[T=A] ≟ List[T=Int]` ⟹ `F := List, A := Int`) | construct an instance of the family |

The two are related by the conversion laws — **β**: `F[T = A].T ≡ A` (projection of an
explicit application reduces), and **η**: `C ≡ Fam(C)[T = C.Elem]` for a family member.
The injectivity of applications is what makes inference work: calling `fmap` on a
`List[Int]` pins `F` and `A` by ordinary decomposition — no relational solving.

### The carrier is a non-rigid type variable — the surface marker (decided 2026-06-13)

The probe above loads `sort F` (the body form) as a **rigid nominal sort**: it has no
backing logic var — `type_params_of_sort` omits it, and unlike `sort T = ?` it carries
no `SortAlias → Var::Global`. That is exactly why the fill stalls. At a use
`flatMap(o, …)` with `o : Option[T = Int]`, or `unit(42)` against an expected
`Option[T = Int]`, the unifier meets `F[T = A] ≟ Option[T = X]` and **cannot bind the
rigid `F`** — the typer reports `got F[T = …]`. (First-order `T` fills precisely
*because* it is a var; the carrier `F` is not one.)

**Resolution: mark the carrier a non-rigid type variable.** A type-parameter variable —
something the loader gives a backing var and the unifier may fill — has three
**synonymous** spellings:

```
sort T = ?     ≡     sort ?T     ≡     sort [T]
```

the existing hole form, the `?`-prefix (the same `?x` marker logical variables use
everywhere), and the operation-style bracket binder (`operation f[T](…)` already
introduces a type variable exactly this way). A **structured / higher-kinded**
parameter is then just a marked variable carrying a *body of members*:

```
sort ?F { sort T = ? }    ≡    sort [F] { sort [T] }     -- F : a carrier of kind (member T)
```

This is the `(requires, non-rigid-var, member)` form written on the surface: `?F` /
`[F]` is the **non-rigid var** (the slot that gets a backing var), the member body
(`sort [T]`) is the **member**, and the bound that introduces `F` — `requires
CpsMonad[F]`, or the enclosing spec's own structured param — is the **requirement** the
loader mints (implicit licensing, below).

**Every spelling desugars to one alias.** The loader registers the qualified
`CpsMonad.F` as a `SortAlias → Var::Global` — a non-rigid var — exactly as `sort T = ?`
registers `CpsMonad.T`, with the member sub-declarations (`sort [T]`) hung off it. Every
reference to `F` inside the spec then resolves *through* that alias to the var, so the
binder placement is **free**: a per-parameter `sort [F] …` statement and an
operation-style enclosing list `sort CpsMonad[F[T]]` are the same desugaring
(`CpsMonad.F ↦ ?F`). The enclosing list goes **after the name**, mirroring
`operation name[…](…)` (grammar `operation_type_param_list`), and reuses the flat
op-param shape for any simple params; the kind `F[T]` is the one new addition — a param
whose binder carries its own bracketed member.

**`CpsMonad`'s only parameter is its type constructor `F[T]`.** The element types `A` /
`B` are **per-operation** type params — `operation unit[A](a: A) -> F[T = A]`,
`operation flatMap[A, B](…)` — universally quantified *per call*, not part of the
monad's identity (exactly as Haskell's `class Monad m` is parameterized by `m` alone,
with `a` / `b` quantified per method). The current fixtures wrongly declare them as sort
params (`sort A = ?`); moving them to op type-params is part of the migration. Two
consequences carry the decision:

- **The marker distinguishes a parameter-variable from a concrete nested sort.**
  Unmarked `sort F { … }` stays a genuine structured sort — e.g. `sort Modify { sort T
  = ? entity Modify(target: T) }`, a rigid inhabitant, never filled. Marked `sort [F] {
  … }` is the fillable carrier. There was previously no way to tell the two apart (the
  "nested sort vs pattern" question); the marker *is* the distinction.
- **The marker is what makes the fill ordinary.** Minting the backing var is the *only*
  new loader work: with it, `F[T = A] ≟ Option[T = X]` is the existing injective
  parameterized arm (`F := Option, A := X`), and the implicit `requires CpsMonad[F]`
  discharges by CHECK against `fact CpsMonad[F = Option, …]`. No bespoke "open the
  structured carrier" code path — the fill rides the machinery WI-383/WI-431 already
  delivered.

**Rigid at the definition site, filled at the use site.** Inside the spec's own
operation bodies the marked `?F` skolemizes to a rigid — you are proving `∀F`, so
`reFmap`/`wrongFmap` decompose against a fixed-but-arbitrary `F` and `wrongFmap :
F[T = A]` vs `F[T = B]` still rejects. At an external call it is the fillable
existential. This is the ordinary universal-at-binder / instantiate-at-use treatment of
any `?`-variable: the decidability argument above (rigid head, no flexible functor) is
the *definition-site* reading, preserved verbatim; the use-site fill is unification
against a *concrete* functor, never relational.

*Migration sweep — DONE (WI-383 close, 2026-06-14): every structured param that was
written unmarked (`CpsMonad.F` in proposal 002's §Examples and the WI-383/WI-431 test
fixtures) now uses the marked enclosing form `sort …[F[T]]`, with the element types
moved to per-operation type params (`operation map[A, B](…)`); the unmarked body form is
reserved for concrete structured sorts (`Modify`).*

### Fill ⟹ check/add require — the substitution model

(User-proposed 2026-06-11; generalizes WI-383's recorded desugaring
`get(target: T) -> T.V ≡ get[Vi](target: T) -> Vi requires T[V = Vi]`.)

A projection/application over an abstract subject is a fresh type var plus a
**requirement**. Substitution never rewrites the rigid term; instead, **filling the
subject discharges or propagates the requirement**:

- **concrete fill** (`F := Option`) → **CHECK**: resolve the requirement against the
  `provides` facts by ordinary SLD; the fresh var binds; δ-grounding falls out of
  requirement discharge. No substitution-through-terms — this *dissolves* the WI-428
  increment-B problem (the `walk_type_deep` opacity exists precisely because rewriting
  through the term destroys subject identity; here nothing rewrites);
- **abstract fill** (the caller is itself generic) → **ADD**: forward the requirement
  to the caller's interface — the WI-415/WI-418 dict-forwarding discipline. The
  type-level obligation and the value-level dictionary are the *same requirement*,
  discharged by one mechanism at two levels;
- residuals read off §4's three levels (discharged / interface-rooted obligation /
  refuted), and the escape-free model (§5/WI-401) guarantees an undischarged
  obligation has an interface to root at.

**One mechanism, three consumers**: WI-428's remaining increment B (projection-fill),
WI-383's `T.V` plumbing, and the HK application fill are the same check/add step.

### Implicit licensing — decided (Option 1)

Two surfaces were weighed (2026-06-11): **explicit** — no abstract application syntax;
the programmer writes the fresh carrier vars + `requires Applied[F = F, T = A, R = FA]`
clauses (the triple form, undisguised) — vs **implicit** — `F[T = B]` is licensed by
the bound that introduces `F` (`requires CpsMonad[F]`, or the enclosing spec's own
structured param), and the loader **mints** the application obligations. The tell is
`flatten(ffa: F[T = F[T = A]])`: explicit costs one extra var and one extra clause per
nesting level (the boilerplate associated-type encodings are notorious for).
**Decided: implicit.** The explicit `Applied`-clause form is the **lowering** — what
the loader emits and reflection shows — never the required surface. An application of
a subject NO bound licenses is a loud load/type error. The two spellings are the same
semantics; only authorship of the clauses differs.

### Instance facts — retroactive typeclasses (decided 2026-06-11)

Adding a typeclass to a carrier must **not** modify the carrier. The substrate already
exists — provisions are **facts**, assertable anywhere: `fact Eq[T = Type]` /
`fact Lattice[T = Type]` attach specs to `Type` retroactively in the stdlib itself, the
third-party form `fact Iterable[MyVec[T], T]` is the recorded WI-424 pattern, and the
carrier is **derived from the binding value** (WI-387/WI-407, load-order-independent).

The new primitive: **op-valued bindings in the provision fact are the dictionary**:

```anthill
-- a third file; touches neither Option nor CpsMonad
namespace app.optionInstance
  import anthill.prelude.Option
  import app.monad.CpsMonad

  operation optionPure[A](a: A) -> Option[T = A] = some(a)
  operation optionFlatMap[A, B](fa: Option[T = A], f: (A) -> Option[T = B]) -> Option[T = B]
    = case fa of
        some(x) -> f(x)
        none    -> none

  fact CpsMonad[F = Option, pure = optionPure, flatMap = optionFlatMap]
end
```

The surface is already sketched by the stdlib (`requires Monoid[T = Int64,
combine = add]` — the documented op-binding example). At eval, requirements already
travel as dictionaries (`__req` / `req_insertion` / `build_concrete_dispatch_dict`);
the instance fact is exactly the material the dict builder needs, read from the fact's
bindings instead of (only) the carrier sort's own ops. Three rules:

1. **Coverage moves to the fact**: every spec op bound in the fact or defaulted on the
   spec — checked loudly at the fact declaration, replacing the carrier-side
   `provides … but backs no operation` coupling for retroactive instances (derived ops
   like `flatten` stay defaults on the spec).
2. **Coherence is loud**: two loaded instance facts covering the same (spec, carrier)
   → ambiguity error at the use site, keyed on the full canonical application (the
   WI-419 / §5.3 identity rule). Scoped / named instance selection is the deferred
   refinement.
3. **The witness-sort spelling is a valid provider; value-directed dispatch should
   resolve it like `requires`** (rule 3 reframed 2026-06-13 by the WI-431 (D) probe
   + decision — the original "NOT supported / invisible" claim below was too
   strong): a `sort OptionMonad / provides CpsMonad[F = Option] / …ops…` files the
   provision under the *declaring* sort (`sort_ref = OptionMonad`), not the carrier
   `Option`. It IS a sound `CpsMonad[Option]` provider: `requires CpsMonad[F]`
   -polymorphic code resolves it, because the `requires`-dict path **unifies the
   spec application** (`CpsMonad[F = Option]`) against provisions — it privileges no
   parameter and never consults `sort_ref`. What it does NOT *yet* do is resolve a
   spec op called directly on a carrier **value** (`flatMap(opt, f)`): value-directed
   dispatch collapses the structured bindings the typer already computed (`F :=
   Option`) down to "the value's sort, looked up by `sort_ref`", and the witness is
   filed elsewhere. That **"carrier" — privileging one type parameter as the dispatch
   key — is an implementation artifact of that value→sort→`sort_ref` lookup, not a
   principle**; the fix is to make value-directed dispatch *also* unify the spec
   application (reusing the typer's bindings), after which a witness resolves
   identically to a `fact` and the carrier concept disappears. Tracked in **WI-450**.
   Until then, the `fact` form (which files under the carrier) is the way to make a
   carrier *value* directly dispatchable. (Two genuinely-different shapes are out of
   scope of WI-450 and singled out for real reasons: self-receiver specs like
   `Stream.splitFirst(s: Stream)` — no parameter is pinned by an argument, WI-357;
   and result-determined params like `pure(a: A) -> F[T = A]` — `F` is only in the
   result, so it comes from the expected type, WI-383.) A witness sort remains a
   legitimate place to put the implementation operations.

### Seam split

WI-383 retains the mechanism core, in four pieces: (1) **marked** structured-param
registration through the loader — **mint the carrier's backing var** and register its
members (so `F`'s `T` feeds the declared-interface lookups exactly as a `requires`-lent
member does); the marker (`?F` / `[F]`) is what licenses minting the var (*The carrier
is a non-rigid type variable*, above); (2) **fill-time check/add-require** — the
one new typer mechanism, co-delivering WI-428's increment B; (3) injective
decomposition for rigid-functor applications (possibly already free via the
parameterized unify arm — probe with bodies); (4) the Miller-fragment guard for
flexible heads in rule bodies. The **instance-fact** primitive is its own ticket
(op-valued fact bindings are new; the binding-lowering question is WI-391's
fact-vs-provides decision, which it depends on).

## 5.5 Rigids, and why projection cannot be fully eliminated (2026-09-21, WI-20260921-R10KC)

§5.3 stratified `Type` into **ground / flexible / rigid neutral** and fenced the rigid
class with a promise: *"runtime `Type` values stay ground — at eval the receiver carries
its real sort, so a value-position projection δ-grounds dynamically; `extract` never
meets an un-eliminable projection at runtime."* That promise is **narrower than it
reads**, and this section says where it stops. It was written when the only rigid was
§5.3's type-receiver projection; three more sources have arrived since, and one of them
breaks the dynamic-δ argument outright.

### Where rigids come from now — four sources, three of them later than §5.3

| source | spelling | what the rigid is | reference |
|---|---|---|---|
| type-receiver projection | `P.Key` | `RigidTypeProjection(requires, var, member)` | §5.3, WI-428 |
| an **unwritten parameter slot**, top level | `s: Stream[T = Int64]` | the projection `s.E` — *the language already spells this name* | WI-1059 |
| an **unwritten parameter slot**, nested | `List[T = Stream]` | a **fresh rigid per slot**, with **no name at all** | WI-1061 |
| an **existential return**, opened per use | `-> Stream[T = Int64]` ≡ `∃E. Stream[T = Int64, E]` | a fresh **skolem** ρ, minted per *use* | WI-1063 |

Reflect keeps the three kinds apart by the question they answer, which is the operative
distinction here: `Skolem(name, id)` unifies with **nothing but itself**, `FlexVar` with
**anything**, and `TypeVar` is a *placeholder* carrying no identity and is not a variable
at all (WI-1079). A rigid is a skolem; `name` is only what a diagnostic prints, so two
rigids for one parameter name render alike and are different types.

### Two reasons elimination can fail, and they are not the same reason

**(a) A rigid that nothing spells.** WI-1061's nested filler is minted precisely because
*nothing spells the inner row of `List[T = Stream]`*. δ needs a path to eliminate along;
there is none, so the rigid is not merely un-eliminated but un-nameable. This is a
*syntactic* limit and it is by design — §5.3's own argument against a general
`TypeMember(τ, M)` is that the sound fragment is the one keyed to something that carries
identity.

**(b) A rigid that is a WITNESS — and this is the one that breaks the runtime fence.**
The dynamic-δ argument is that a runtime receiver names its own sort, so the projection
grounds. True for a member the sort *determines* — a `MySet[T = String]`'s `T` is
recoverable from its elements. **False for a member that is a SELECTION the data does not
record**, which is exactly what a named requirement slot is (058 §4.7: a named slot is a
type parameter, and a `Value::Entity` carries its functor and none of its type
arguments). MEASURED, on a carrier `enum MySet requires O: WeakOrd[T]` with two rival
`WeakOrd[String]` in scope:

```anthill
operation mk(n: Int64) -> MySet[T = String] =          -- packs O := ByLength (WI-1063)
  MySet.insert(MySet.empty[T = String, O = ByLength](), "zz")
```

A use of `mk` opens `O = ρ`. At run time the value is `node(elem: "zz", rest: nothing())`
— it names `MySet`, and nothing in it names `ByLength`. So the projection does **not**
δ-ground dynamically; the dispatch is refused naming the slot
(`UnavailableWhy::NamedSlotNotCarried`). **The fence should be read as: a runtime value
grounds a projection whose member its own data determines, and no other.**

The two halves refuse at *different phases*, which is worth recording because it is not
obviously right: the DIRECT call `MySet.contains(mk(0), …)` is refused **at load**
(WI-1094's message, naming the slot and the repair), while the same value reached through
a spec's default body loads clean and refuses **at run time**. One phase apart for one
cause.

### What carries a witness, then: the dictionary, not δ

A witness is **evidence**, and evidence travels in the requirement dictionary — the
`dict_layout` provider half — not in the type's projection and not in the datum. Written
out, the discipline is:

* a **written** slot (`MySet[T = String, O = ByLength]`) pins the provider in the type,
  and every dictionary resolved at that type carries it;
* a **declared and forwarded** slot (`requires O: WeakOrd[T]` on the consumer, `O` written
  in the parameter's type) hands the caller's evidence through the frame — this is the
  form that RUNS, at any nesting depth;
* an **unwritten** slot at the TOP LEVEL of a parameter's type is the projection `s.O`,
  which NAMES the parameter — so the caller reads the provider out of that argument's
  type and the dictionary is forwarded like any other (WI-20260921-EE0EP). Writing `O`
  and omitting it mean the same thing **at a typed call site**, a host call among them
  (`Interpreter::call`, typed as the same call in a body, proposal 074 §1.4), which reads
  it off the type the argument is passed at. An argument whose type leaves the slot open
  (a value passed bare, `let s = mk()` over `mk() -> MySet[T = String]`) is the existential
  return below, refused naming `O`. The resolver's route from a rule body passes no types,
  so there the slot takes a provider only when its goal has exactly one — never a ranking
  (specificity or 058 §3.2's default, which built `String`'s own ordering for a `ByLength`
  set until WI-20260922-ATFGH).
  That is the same §5.5 fence one step out — the channel reads a TYPE, so it reaches
  exactly as far as types do, and past it the evidence must be NAMED.
* an unwritten slot with **no name** still has no channel and is refused: WI-1061's
  nested slot (`List[T = SortedSet]`) takes a fresh rigid nothing spells, and an
  existential return's opened skolem (WI-1063) names no provider at all. For the return
  case a bracket at the CONSUMER does not repair it — `MySet[O = W].contains(mk(), x)`
  and `MySet.contains[O = W](mk(), x)` both pin the parameter's type and leave the
  argument's own reading `?O` (measured) — so the slot must be written where the value is
  PRODUCED. **A DEFAULT would change this**, and is the natural next step rather than a
  wider channel: a slot with a declared default provider is not erased by omission,
  because omitting it names that default on both sides, so the producer's choice and the
  consumer's reconstruction agree by construction. Not built; recorded here because it is
  the one thing that makes an ∃-bound slot fillable without the caller choosing. So **depth is
  the axis**, which it was not before EE0EP — WI-1094 refused both alike, and the
  difference WI-1059/WI-1061 already drew is what the channel now keys on.

A container needs nothing of its own. `List[T = MySet[T = String, O = ByLength]]` has ONE
element type, hence one witness for every element, and a generic consumer over it —
written against the spec alone, knowing no ordering — keeps that witness through its own
`requires` slot. MEASURED: two such lists at the two rival orderings give different
answers through one polymorphic body.

**And a heterogeneous list cannot be built at all** — `cons(byLength_set, cons(alphabetical_set, nil()))`
is refused *`expected List[T = MySet[T = String, O = ByLength]], got List[T = MySet[T =
String, O = Alphabetical]]`*. The reason is **rank-1-ness, not a missing ∃**: an unwritten
nested slot is one fresh rigid **per slot**, and a list has one element type. A witness
quantified *per datum* rather than per type is the one shape a value-carried dictionary
would be the sole answer for, and it is the type discipline that excludes it.

### The open question this leaves

**Should `O` and `s.O` differ at all?** WI-1059 says a top-level unwritten slot *is* the
projection `s.O` — the language names it — yet a call through it is refused exactly as a
nested, nameless one is. MEASURED: the two produce the same WI-1094 message, word for
word, so **depth is not the axis**; the axis is that a signature which omits the slot has
nowhere for the caller to put a dictionary. WI-1094 put the two outcomes side by side in
its own acceptance — *"either forwards the value's comparator … or is refused"* — and
shipped the refusal. Whether the projection should instead **be** the channel, so that
writing `O` and projecting `s.O` are one thing, is undecided; it is a question about the
requirement channel's surface, not about δ.

Driver for everything measured here: `wi_r10kc_spec_default_body_dictionary_test`.

## 6. Seam map

| piece | seam |
|---|---|
| construction infers `P` | **WI-384** |
| `s.provider.K` classified + eliminated (compound receiver) | **WI-376** + **WI-397** |
| `k : s.provider.K` depends on param `s` (cross-param + synthesis order) | **WI-398** |
| projection at `let` / body / `requires`, not only call args | **WI-399** ✓ (delivered 2026-06-09: eager δ-elimination at the let annotation site + a loud `unify_types` guard refusing an un-eliminated `ExprCarried`) |
| identity by unification; rigid abstract member; abstract-stays-poly | **WI-376** (keystone) — **DELIVERED 2026-06-09**: abstract-stays-poly co-delivered by WI-400 inc. B (the requires-side + the bare-concrete case), plus the cross-sort provider **divergent member name** (`List provides Iterable[List[T], T]` ⟹ `l.Element` grounds to `List`'s `T`; `project_via_provided_spec` in the concrete arm of `project_type_member`, effect members excluded per WI-396) |
| equality = ζ/δ/η conversion; non-injective `ExprCarried` head; delay + no-silent-drop | **WI-400** — **increments B + C DELIVERED** (2026-06-09): σ-equality ζ arm (`expr_carried_zeta`) in `unify_types` **and** both `types_compatible` dispatchers, replacing the WI-399 guard; abstract→neutral (`project_type_member` → `ProjResult`), co-delivering WI-376 abstract-stays-poly; **eager let-alias** (`let y = z ⟹ y.M ≡ z.M`, the receiver-alias map). **Remaining:** flexible/rule-body delay, §1 abstract dispatch, value-position field access (§5.1) — §4.1 |
| value-position projection (`let x = [1,2,3].T`); the generic dot's `TypeProjection` arm | **§5.1** (own follow-on — wire `project_type_member` into the `DotApply` frame; not yet a WI) |
| `expected → argument` inference (push the param type into a polymorphic arg); the missing half of bidirectional flow | **WI-427** (anchor: the §4.1 bidirectional-flow checklist example) |
| ungrounded `s.K` lowered to the host (realization / codegen) | **WI-403** — rule **decided** 2026-06-09 (§5.2: associated types + `S::K`, normative in `docs/rust-forward-mapping.md` §2.14); emitter rides **WI-002** (the KB-driven full mapper), WI-403 re-pointed onto it and left open |
| Capitalized dotted fall-through in type position → **hard error** (today: warning + degenerate nominal; a false reject *and* a false accept, §5.3) | **WI-429** (fix vs the delivered WI-376 classifier; independent of WI-428, deliverable first) |
| rigid sources beyond §5.3, and the runtime-δ fence's real boundary — a witness rigid does NOT δ-ground at eval (§5.5) | **WI-20260921-R10KC** ✓ **DELIVERED** (2026-09-21): the evidence travels in the frame's dictionary, not in the projection. The `O`-vs-`s.O` channel question (§5.5, last paragraph) is **DECIDED** by **WI-20260921-EE0EP** ✓ (2026-09-22): they are one thing for a TOP-LEVEL parameter slot — the projection names the parameter, the caller reads the witness out of that argument's type, and the dictionary rides the ordinary op-scoped channel. Whether `s.O` becomes WRITABLE in a signature is a separate question and stays open |
| type-receiver projection `RigidTypeProjection` (§5.3): classifier arm, δ-at-formation / δ-through-the-bound, ζ by σ-class, bare-spec sugar, `TypeExtractor` entity | **WI-428** |
| carrier-precise `requires` matching for `ExprCarried` neutrals (promoted from WI-400's deferred list; end-state = the §5.3 convergence onto var-keying) | **WI-430** |
| HK emulation (§5.4): structured-param member registration, **fill-as-requirement-discharge** (co-delivers WI-428 increment B), injective application decomposition, Miller guard for rule bodies | **WI-383** ✓ **DELIVERED** (2026-06-14): the op-type-param projection `T.V` (forms + grounds via explicit-requires, self-carrier structured member, entity-resource provider-fact bind), the marked carrier `sort …[F[T]]` (WI-451/452) + concrete fill `F := Option` (WI-453, requirement-discharge), and injective application decomposition (free via the parameterized unify arm) are end-to-end. The rule-body Miller-fragment guard is a resolver/SLD refinement (deferred — flexible `?f(?x)` heads load; the guard fires only once concrete monad values flow through the law rules, downstream of instances) |
| instance facts (§5.4): op-valued provision-fact bindings → dict builder, fact-side coverage, loud-ambiguity coherence | **WI-431** (depends WI-391, the fact-binding lowering decision) |

The parametric working example of §1 needs **WI-384 + WI-376 + WI-397 + WI-398**, the
two rules of §3, and the conversion/delay discipline of §4 (its soundness rule is
**WI-400**, an arm of the Rust typer's `unify_types`). **WI-370** (custom unification at a
discrimination-tree node) is the *self-hosted* realization of that same soundness rule,
deferred to the anthill-typing track (WI-010 / WI-079) — downstream of the bootstrapped
Rust typer, not a prerequisite of any seam here. The plain-field and arbitrary-expression
cases (§5) are the genuinely new representation work, deferred.
