## Attributes

- id: WI-20261218-S7SQQ-a-dictionary-holds-a-member-s
- created: 2026-12-18T04:56:35Z

- status: Open
- status_agent: user
- status_at: 2026-12-18T04:56:35Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing

## Description

A DICTIONARY HOLDS A MEMBER'S FRAME AT EACH TYPE ITS PROVIDER PROVIDES THE SPEC AT. TODAY (measured 2026-12-18 at 7b4d8592b with the CLI; the programs are docs/measurements/077-s3b/derived-member/two*.anthill; record in docs/design/077-s3b-check-member.md, "A carrier at two types, left as it is"): under `Mid requires Sz[T = T]`, `Mid provides Sp2[T = T]` and `Mid.name(x: T) -> Int64 = Sz[T = T].tagOf() + 50`, a sort `V` with `provides Mid[T = Int64]` and `provides Mid[T = String]` gets two derived provisions of `Sp2`. Where `Sp2.name` has no default (two-bodyless), the typer's route answers `Sp2.name(3)` 60 and `Sp2.name("s")` 80, and a dispatch through `Dictionary.instance[Sp2[T = Int64]]()` or `Dictionary.instance[Sp2[T = String]]()` fails at run time: "dispatch of `Sp2.name` landed on `Mid.name` … so its 1 requirement slot(s) cannot be filled", a panic at `bridged_value`'s internal-error assert (kb/resolve.rs) in a debug build. The same happens where `V` binds `name = Mid.name` by hand at both types, `provides Sp2[T = Int64, name = Mid.name]` and `provides Sp2[T = String, name = Mid.name]` (two-written), so the gap is older than the derivation. Where `Sp2.name` has a default (two), the typer refuses the call at load (`defaulted_call_target`, typing/apply.rs): "a call of `Sp2.name` that no dictionary can answer: `Mid.name`, which `V` supplies for it, reads the requirements of `Mid`, and a dictionary of `Sp2` at `V` carries no slot for them", pinned by `wi1109_derived_row_member_test::at_two_types_a_call_with_a_default_is_refused`. CAUSE: a dictionary's layout is keyed by its provider and its spec, and holds one frame for a member. `provider_dispatch_layout` and `bound_member_requirements_of_row` (typing/requires.rs) lay out the frame of a bound or derived member only where the provider has one row of the spec (`if let [row] = rows.as_slice()`), because the frames differ per application: `Sz[T = Int64]` and `Sz[T = String]`. WHAT: the dictionary built at an application (its `at`, WI-20261122-CXR5B) lays out each member's frame at that application, and the WI-866 prediction (`dict_layout`) and the resolver's sub-goals agree per application. RELATED: WI-20261216-P0R3N (a dictionary contains its operations, resolved where it is built), whose constraint (3) keeps the provider half of the layout as it is; this ticket changes that half per application, and whichever lands second reads the other. Acceptance: two-bodyless and two-written answer `viaDictAtInt()` 60 and `viaDictAtStr()` 80; two loads and answers 60 and 80 by both routes, `at_two_types_a_call_with_a_default_is_refused` turned into those answers and `defaulted_call_target`'s doc comment updated (it names that program as a case that reaches its refusal); `wi1109_derived_row_member_test`, `wi_p0qgf_provision_at_a_parameter_test` and the wi866 tests keep their answers.

