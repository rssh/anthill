## Attributes

- id: WI-20261025-MS797-a-requirement-dictionary-does
- created: 2026-10-25T10:51:24Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-16T13:30:54Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing

## Description

TWO READERS STILL ASK A DICTIONARY'S PROVIDER WITHOUT THE APPLICATION THE DICTIONARY CARRIES. WI-20261122-CXR5B gave a dictionary whose provider provides its spec at more than one application the one it is for, under `at` (`Dictionary(impl: W, at: SortView(Tag, T: Foo))`, docs/design/requirement-channel.md §9), and eval's dispatch and the reflect `Dictionary.resolveOp` / `ops` read it (`typing::resolve_dictionary_op`). Two readers were left out. MEASURED at 1c565dd38, over `WT provides Tag[T = Foo, tag = tagFoo, base = baseFoo]` beside `Tag[T = Bar, base = baseBar]`: (1) THE TYPER'S DEFAULT PIN (`defaulted_call_target`). A call by name at the application that supplies nothing pins the default, and enters it WITHOUT the instance's dictionary: whether the dictionary answers is asked of `resolve_op_target` with no application, which refuses. So a default body that reads the instance loads and dies at run — `Tag.tag(bar)` over `tag(x: T) = Tag.base(x) + 100` raises `var_ref(__req_self) unbound in requirement position`, and over `tag(x: T) = Tag.k[T = T]() + 100` `operation has no body: Tag.k` — where `viaReq(bar)`, through `viaReq[X](x: X) requires Tag[T = X]`, answers 103. (2) THE SLD CROSSING (`dictionary_dispatch_target`). A clause's dictionary is resolved at its `impl` alone and the refusal dropped (`.ok()?`), so under `rule via[A](?x: A, ?r) :- Desc[T = A], Desc.describe(?x, ?r)` both `via(foo(), ?r)` and `via(bar(), ?r)` answer a non-definite residual — for a default at one application and a binding at the other, and for a binding at each; the provider at one application answers 7. WHAT: both read the application the dictionary carries, and answer as the call through an operation's `requires` does; a refusal the crossing can still meet is raised at load, where the clause's dictionary is built, not left as an unreduced call. HISTORY: filed 2026-10-25 (WI-20261025-ZAWX9) against the representation — a dictionary named its provider alone — with a design point for the user; CXR5B settled it by the `at` key, and WI-20261105-CBRD2 made both of the rows it measured (a static operation with a body, bound at one application) load refusals. Rewritten to what is left with the user 2026-12-16. Left open for the user: `Dictionary.ops` lists the provider's whole table (another spec's members, operations of no spec), not the operations of the spec the dictionary is for.

## Changes

### 2026-10-25T19:49:34Z — feedback — claude

Measured with WI-20261025-7K84M (56059e50), which gave a BODY-LESS operation the same provider walk: this ticket's shape stays defaulted-only. A body-less operation supplied differently at two applications needs a binding at each, and two op-binding provisions of one provider are refused at load (`ambiguous instance: 2 distinct instance facts`, receiving shape and receiver-less alike); one binding beside a bare provision is refused 'backs no operation', and an own member beside it is a tie. The SLD crossing's silent residual this ticket names (dictionary_dispatch_target's .ok()?) now covers a body-less supplier TIE through a rule-head dictionary too, where it used to run the own member.

### 2026-12-16T13:30:43Z — feedback — user

Delivered (35588b46b). The three readers that asked the provider alone now resolve at the application the dictionary carries, as eval does: the typer's default pin and its dispatch arm through `resolve_op_through_tree`, the resolver's bridge (`classified_entry`, found by /code-review) and the SLD crossing (`dictionary_dispatch_target`) through `member_through`. `Tag.tag(bar)` answers 103 by name, in a rule body (`Tag.tag(bar, ?v)`) and through `requires`; `via(foo(), ?r)` / `via(bar(), ?r)` answer 7 / 1 and 7 / 8. A clause's dictionary whose provider supplies an operation twice is refused at load where the goal builds it (`fetch_at_goal`), whichever operation the clause dispatches, as at an operation's call (WI-20261025-7K84M); wi1040's tie row asserts it. Rows: wi_ms797_dictionary_application_readers_test (6), back-outs B1-B5 measured each alone (B5, the dispatch arm, fails no row; said at its site). /code-review (high): 3 findings, 2 fixed with code, 1 intended (a row says so). Gate on the rebase onto 1ae906acf: scripts/test.sh 13 645 / 0 (36 binaries); families green; scaland testFull 1 + 51 + 819 / 0. Before the rebase one gate run aborted wi_tests once (malloc: pointer being freed was not allocated); that binary rerun alone passed 10 828 / 0, and the rebased gate did not abort. Left open: `Dictionary.ops` lists the provider's whole table.

### 2026-12-16T19:28:36Z — feedback — user

Follow-up delivered after the ticket closed (a9d3773ac): a fourth reader, `CallClass::sibling_through_dictionary` (the resolver's `neq` as `not(eq)`), asked the provider alone; at a provider supplying `eq` apart, `ensures PartialEq.neq(x, x)` was discharged over an eigenvariable. It now asks the dictionary the `neq` call enters with. Found by an independent review of docs/design/operation-call-model.md. Gate 13 646 / 0; families green.

