## Attributes

- id: WI-20261025-MS797-a-requirement-dictionary-does
- created: 2026-10-25T10:51:24Z

- status: Claimed
- status_agent: claude
- status_at: 2026-12-16T11:00:34Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing

## Description

TWO READERS STILL ASK A DICTIONARY'S PROVIDER WITHOUT THE APPLICATION THE DICTIONARY CARRIES. WI-20261122-CXR5B gave a dictionary whose provider provides its spec at more than one application the one it is for, under `at` (`Dictionary(impl: W, at: SortView(Tag, T: Foo))`, docs/design/requirement-channel.md §9), and eval's dispatch and the reflect `Dictionary.resolveOp` / `ops` read it (`typing::resolve_dictionary_op`). Two readers were left out. MEASURED at 1c565dd38, over `WT provides Tag[T = Foo, tag = tagFoo, base = baseFoo]` beside `Tag[T = Bar, base = baseBar]`: (1) THE TYPER'S DEFAULT PIN (`defaulted_call_target`). A call by name at the application that supplies nothing pins the default, and enters it WITHOUT the instance's dictionary: whether the dictionary answers is asked of `resolve_op_target` with no application, which refuses. So a default body that reads the instance loads and dies at run — `Tag.tag(bar)` over `tag(x: T) = Tag.base(x) + 100` raises `var_ref(__req_self) unbound in requirement position`, and over `tag(x: T) = Tag.k[T = T]() + 100` `operation has no body: Tag.k` — where `viaReq(bar)`, through `viaReq[X](x: X) requires Tag[T = X]`, answers 103. (2) THE SLD CROSSING (`dictionary_dispatch_target`). A clause's dictionary is resolved at its `impl` alone and the refusal dropped (`.ok()?`), so under `rule via[A](?x: A, ?r) :- Desc[T = A], Desc.describe(?x, ?r)` both `via(foo(), ?r)` and `via(bar(), ?r)` answer a non-definite residual — for a default at one application and a binding at the other, and for a binding at each; the provider at one application answers 7. WHAT: both read the application the dictionary carries, and answer as the call through an operation's `requires` does; a refusal the crossing can still meet is raised at load, where the clause's dictionary is built, not left as an unreduced call. HISTORY: filed 2026-10-25 (WI-20261025-ZAWX9) against the representation — a dictionary named its provider alone — with a design point for the user; CXR5B settled it by the `at` key, and WI-20261105-CBRD2 made both of the rows it measured (a static operation with a body, bound at one application) load refusals. Rewritten to what is left with the user 2026-12-16. Left open for the user: `Dictionary.ops` lists the provider's whole table (another spec's members, operations of no spec), not the operations of the spec the dictionary is for.

## Changes

### 2026-10-25T19:49:34Z — feedback — claude

Measured with WI-20261025-7K84M (56059e50), which gave a BODY-LESS operation the same provider walk: this ticket's shape stays defaulted-only. A body-less operation supplied differently at two applications needs a binding at each, and two op-binding provisions of one provider are refused at load (`ambiguous instance: 2 distinct instance facts`, receiving shape and receiver-less alike); one binding beside a bare provision is refused 'backs no operation', and an own member beside it is a tie. The SLD crossing's silent residual this ticket names (dictionary_dispatch_target's .ok()?) now covers a body-less supplier TIE through a rule-head dictionary too, where it used to run the own member.

