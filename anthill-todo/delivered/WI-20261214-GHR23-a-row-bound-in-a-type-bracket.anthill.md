## Attributes

- id: WI-20261214-GHR23-a-row-bound-in-a-type-bracket
- created: 2026-12-14T04:45:18Z

- status: Delivered
- status_agent: claude
- status_at: 2026-12-14T07:32:54Z

- acceptance: cargo-test

- tags: typing

## Description

A ROW BOUND IN A TYPE BRACKET COMES BACK FROM THE TYPER WITH ITS CONSTRUCTORS RE-HEADED AS TYPE FACES. `Box[EB = {Error[String]}]` binds `EB` to the data `merge(left: present(label: Error[String]), right: empty_row)`; after `check_apply_call` runs `typing::type_ctor::reduce_type_ctor` over the type, its `merge` and `present` are the type faces `merge†` and `present†`. MEASURED (WI-20260930-K5KQ9, a probe on the face minting, in `wi_n2yek_field_row_own_parameter_test::what_the_row_variable_takes_still_runs`): `make_sort_ref(present)` and `make_sort_ref(merge)`, called from `reduce_type_ctor`'s rebuild. That walk rebuilds every parameterized type it reads, whether or not it mentions the type constructor it reduces, and re-heads each level with `make_sort_ref`, which gives a constructor its type face (WI-20260902-JB6RS): right for a type application, whose head the loader has already faced, and a change of identity for a data application bound as a value, which a row is. (That any other constructor-built binding is re-headed the same way follows from the walk; it was not measured.) The row readers take it only because they read the qualified name and not the face: K5KQ9 tried refusing a face in `KnowledgeBase::effect_ctor`, and three wi_n2yek rows failed ("expected declared: [Modify[T = q]], got undeclared effect: merge[left = present[…], right = ]"), so the classifier was left face-agnostic, with this reason at its site (kb/effect_ctor.rs). The same rebuild, an extracted `Parameterized` base re-headed through `make_sort_ref`, stands at about twenty sites under kb/typing (sort_alias.rs, signature.rs, subtype.rs, apply.rs, result.rs, callable.rs, …); only `reduce_type_ctor` was measured. ACCEPTANCE: a row bound in a bracket keeps its constructors' plain symbols through the typer (a test that drives a program through `reduce_type_ctor` and reads the row's heads); `KnowledgeBase::effect_ctor` refuses a type face and its face-agnostic note goes; the three wi_n2yek rows stay green; full workspace green via rustland/scripts/test.sh.

## Changes

### 2026-12-14T05:42:14Z — feedback — user

CORRECTION (measured while fixing): the description's example is wrong. A row WRITTEN in a bracket (`let b: Box[EB = {Error[String]}] = …`) was never re-headed: a probe on the walk met no row at all in that program, and its test passes with the walk backed out. The row the walk re-headed is one the TYPER binds: `b = box(g: lambda (z) -> put(q, 5))` types `b` as `Box[EB = {Modify[q]}]`, the row a bare `merge(…)` term, which `reduce_type_ctor` read as an application and rebuilt through `make_sort_ref`. Every failure measured (three wi_n2yek rows, the new program row) is that case. A probe on `make_sort_ref` across all of anthill-core (12 457 tests) found `reduce_type_ctor` the only site re-heading a row constructor; the other ~19 rebuilds never did.

