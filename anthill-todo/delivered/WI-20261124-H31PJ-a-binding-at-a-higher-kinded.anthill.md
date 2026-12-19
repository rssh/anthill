## Attributes

- id: WI-20261124-H31PJ-a-binding-at-a-higher-kinded
- created: 2026-11-24T04:08:26Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-19T13:46:52Z

- acceptance: cargo-test

- tags: typing

## Description

A SUBSTITUTION FOR A TYPE PARAMETER IS OF THE PARAMETER'S KIND, WRITTEN OR INFERRED. Filed during WI-20261024-XGRKZ (user, 2026-11-24); widened to every kind and to inferred substitutions with the user 2026-12-19, and settled that day as below.

THE RULE (kernel-language §5.2, decided with the user 2026-12-19). A type parameter is a logical variable; its kind is a CONSTRAINT on it. A row is a `Type` (`TypeExtractor.EffectsRows`), so a type parameter (`sort T = ?`) writes no constraint and takes any type, a row included (`Option[T = E]` over a row `E`; `SortDomain[T = E]` is lawful). An effect-row parameter (`effects E = ?` = `sort E = ?` + `requires EffectsRuntime[Effects = E]`) takes an effect or a row — `{}`, `{Error[T = String], Modify[c]}`, or ONE effect, `Error[T = String]` — not `Int64`. An operation's own parameter is a row where its signature writes it at one. A higher-kinded parameter takes a constructor leaving its parameters open BY NAME. The `EffectsRuntime` anchor is checked as every requirement is — at each call, construction and function value, at what that binds the parameter to — and holds no dictionary slot (proposal 073 §6.3; the user: "We can check without slot … maybe we will revert this in future"). Rejected on the way: an implied "value type" constraint on `sort T = ?` with a row-kinded twin of `SortDomain`; a check at every bind of the unifier.

BY NAME, NOT BY ORDER (decided with the user 2026-12-19): a constructor leaves open exactly the slot's parameters by name, and an application of the slot binds them by name, as every application does; `M[A]` is `M[T = A]`. This withdraws proposal 074's H4 (and H2's two-constructor refusal): H4 put a dictionary's run-time layout, which is by position, in place of how a type is applied. A name mismatch is a kind error (`Box` over `V` does not fit `M[T]`).

FOUND ON THE WAY, fixed inline: a type compared with a row was read as the EMPTY row, so `g(5, bx)` over `g[X](a: X, b: Box[V = X])` at `bx: Box[V = {}]` loaded, and so did `f(some(5))` at `f(o: Option[T = {}])`. A type is a row now only where it is one effect.

ROW POSITIONS AND THE PROVISION (decided with the user 2026-12-19). An operation's type variable gets the anchor where written at an EFFECT POSITION — its effects, after an arrow's `@` (an arrow is `Function` applied, whose `E` is a row parameter), anywhere inside a row — or at a row slot of its `requires`. Written as another sort's row parameter (`-> Eff[E = X]`) it gets none: `Eff`'s own requirement is checked where `Eff` is applied, as `Holder[T = Y]` gives `Y` no `Ordy` (MEASURED: `use[Y](x: Holder2[T = Y]) = Holder2.m(x)` refused for want of `requires Prov[T = Y]`, so `use[R](x: Car2[EC = R])` calling `x`'s member owes `requires EffectsRuntime[Effects = R]`). Proposal 074 G1's kind check at the provision is withdrawn both ways: `Delay` over `sort E = ?` providing `DelayMonad` loads and runs; `RowBox` over `effects T` at `Mon[M = RowBox]` is refused where its provider builds `RowBox[T = A]`, as one requiring `Prov[T = T]` is.

ALREADY DELIVERED by WI-20261113-64272 (proposal 074 stage 8, d9f5f26a9), by order (withdrawn above): a constructor of another count refused at a `provides` and at a call's bracket; a default at its declaration.

MEASURED on b6b97b482, each loading clean: `requires Mon[M = Int64]` (sort and operation); `x: OptionT[F = Int64, T = Int64]` in a signature, a field, an annotation; `sort Bad = OptionT[F = Int64]` with `f(optT(run: 5))` LOADING; `m: Mon[M = Int64]`; `requires Mon[M = X]` with `X` a type; `UseM2[F[A, B]] requires Mon[M = F]`; `Wrap[F = Result]` over `Wrap[F[T]]` in a field, `Result` leaving `E` open too (`anthill-cpp-gen`'s k6wfs test, which now writes it at `F[E, T]`); `requires Sp[Q = Int64]` (a label the spec does not declare); `g(5)` over `g[X](a: X) -> Eff[E = X]` and `g(5, e)` over `g[X](a: X, b: Eff[E = X])` (the anchor never checked at a call).

ACCEPTANCE (cargo-test via rustland/scripts/test.sh): §5.2 written as above; each measured row refused, naming the parameter, each DRIVEN with its well-kinded twin loading AND running (`Car provides Lift[C = Self, F = Option]`, `OptionT[F = List]`, `requires Mon[M = F]` over `F[T]`, `Option[List]`, `Option[T = E]` over a row, `g[X = Error[T = String]]()`); the empty-row reading's two programs refused; each back-out measured; the full gate; families green.

## Changes

### 2026-12-19T13:46:49Z — feedback — user

DELIVERED in bc654336e (the CLAUDE.md proposal rule agreed on the way: 88f202e63). Rows: wi_h31pj_binding_kind_test (13), each refusal with a twin that loads and runs; back-outs at the file's end. Fallout: 8 fixtures (gjw9z 6, wi411 1, wi_skwth 1) write requires EffectsRuntime[Effects = R]; anthill-cpp-gen k6wfs moved bare Result from F[T] to F[E, T]. Gate: scripts/test.sh 13 724 / 0 / 26; families green, no verdict moved; node carrier 29, the rows 26d9adef8 recorded (wi839 1, scpw9 15, zy2bq 13). The node-carrier wi_tests run once died with WI-20261104-5AZBW's malloc SIGABRT and ran to the end on the rerun.

