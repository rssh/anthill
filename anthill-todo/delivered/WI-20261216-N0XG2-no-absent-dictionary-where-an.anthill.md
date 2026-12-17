## Attributes

- id: WI-20261216-N0XG2-no-absent-dictionary-where-an
- created: 2026-12-16T20:13:31Z

- status: Delivered
- status_agent: user
- status_at: 2026-12-17T19:50:23Z

- acceptance: cargo-test

- tags: typing

## Description

NO ABSENT DICTIONARY: where an absence marker is made today, fire an error instead (the user, 2026-12-16: 'in all cases where now absence is created, we should fire error'; docs/design/operation-call-model.md §2.5). A dictionary then always names a provider that provides its substituted sort; `marker_refusal`, the side table `KnowledgeBase::absence_records` (WI-865), `absence_marker_sym` and `Dictionary.impl` returning a marker go. THREE PRODUCERS, each its own change of behaviour: (1) the SLD-to-eval bridge's slot that its argument VALUES leave undetermined (`resolve_bridge_requirements` -> `BridgeSlot::Absent`, `dictionary_of_absence`: `UnderDetermined`, `NamedSlotFromValue`, `ParamSlotNotCarried` — the last 4 host-entry slots in 4ZZKZ's census): today the call goes ahead and only a body that reads the slot fails; after, the call is refused where the bridge builds the dictionary, naming the requirement. This route reads types off values, which WI-20261127-DAPCN S4 withdraws: whichever lands first, the other is smaller. (2) eval's stand-in `__req_self` of a bridged or woven call's frame (`Interpreter::stand_in_requirement`, `AbsenceRecord::StandIn`: a real functor over NoProvider sub-slots, its cross-sort requires dispatched value-directed, WI-350/WI-822; WI-868 decided to keep it apart from (1)): built from the frame's own requirement dictionaries, which are built beside it, where the layouts agree (the parent bundle's sub-dictionaries are the parent's chain), and refused where none can be built — the ticket measures which. (3) proposal 077 S3.3's dictionary for a typed column's parameter that the argument is at EVERY type of (`every_instance_absence`, `UnavailableWhy::EveryInstance`, e.g. `nil` at `List[T = ?]`): today refused only where a fill reads it; after, the citation is refused AT LOAD even where nothing reads it — a LANGUAGE change, kernel-language and 077 updated with it. ACCEPTANCE: a census before the change of which programs in the suites reach each producer and which of them would be refused (a log-only probe, as 4ZZKZ's); each producer gone, with a row per producer driving the refusal and its back-out measured; the rows that pinned a marker (wi857, wi865, wi868, wi869, wi_r10kc's no-static-type section, 077 S3.3's) rewritten to the refusal; operation-call-model.md §2.5's Not-built note and its table row deleted.


### Census (2026-12-17, before the change)

A log-only probe (not committed) wrote one line where a marker is minted (`absence_marker_sym`, with its caller), where a stand-in with sub-slots is built (`stand_in_requirement`, at its two callers) and where a marker is read (`marker_refusal`'s refusal), each with the test's name. Run over the whole workspace (36 binaries, all green with the probe on). Only `anthill-core`'s `wi_tests` reached any producer.

PRODUCER (1), the bridge's slot its argument values leave undetermined. ONE program: `wi_h6323_map_readable_test::a_generic_reader_decides_in_a_rule_body`, two mints, `UnderDetermined` at `Eq` and never read. `genSize[M](?x: M, ?n) :- MapReadable[M = M, K = String, V = Int64, E = {}], MapReadable.size(?x, ?n)`: the goal is not woven (the weave reads the strict `body_less_weavable_arity`, and `size` has `effects E`), so the SLD bridge enters the spec operation `MapReadable.size` with nothing supplied. `size(m: M)` does not pin `K`, so `MapReadable`'s `requires Eq[T = K]` is recorded absent, and the stand-in's value-directed rescue lands on `Map.size` / `Assoc.size`. The clause holds the dictionary that determines the slot. Refused where the bridge builds the frame, `genAssocSize` (HOLDS) and `genMapSize` (UNDECIDED) become faults. `NamedSlotNotCarried`, `ParamSlotNotCarried` and `NoProvider` (the resolver's derived slot read, and its fetch under a form, KCNA0): no program reaches them.

PRODUCER (2), the stand-in `__req_self`. 26 builds in 9 tests (wi625, wi945, wi1045, cbrd2 bridge slot, n31xx, p7vp4 ×2 fixtures, h6323 ×2), all at the bridge's frame (`frame_requirements_from_trees`), none at the woven one (`start_apply_with_woven_slots`). Every one has layout arity 1 and a frame of one slot, which is that same slot: supplied by the clause (16), resolved from the values (8), or the absent one of producer (1) (2). So each can be built from the frame's own dictionary. No program reads a stand-in's marker sub-slot (the one read is `wi1045 the_marker_is_refused_at_every_dispatch_read`, over a marker it interns by hand).

PRODUCER (3), 077 S3.3's absence for a column's parameter the argument is at every instance of (`every_instance_absence`). Minted at load in 42 tests of 7 files: `wi_dapcn_s33_column_domain_test` 13, `wi_dapcn_s35_types_from_the_citation_test` 12, `wi_shed7_fillable_test` 7, `wi_dapcn_s2_citation_fixes_types_test` 5, `wi_cbrd2_no_typed_caller_test` 2, `wi_wf14z_clause_typed_as_a_whole_test` 1, `wi582_typed_rule_pattern_test` 1; at the operation-body site (`relation.rs`, 218 mints) and the rule-goal sites (`rule_goal_routes.rs`, 113). Read (refused at the fill today) in 17 of them. The mints are an upper bound on the citations: a mint inside `domain_dictionary_over` is discarded where another part has no route.

### After the change (2026-12-17)

The weave first: a call a clause's written condition covers is typed as the same call in an operation body under that `requires` — its row read at the condition's bindings — and woven where the row is then empty (the typer's `row_is_empty_at_requirement`; the inferred-demand path keeps the strict reading, widened it broke `wi_cbrd2_stream_pairing_test::a_receiver_at_the_abstract_sort_keeps_its_instance`). `genSize` is woven, and the census probe re-run over `anthill-core` found no slot left to producer (1).

PRODUCER (1): `BridgeSlot::Absent` gone; `BridgeRequirements::Refused` refuses the call where its frame is built, naming the requirement (`refused_requirement_detail`), at the SLD bridge, value-directed dispatch, the resolver's derived slot read and its fetch under a form. The scan goes on past a refused slot, so a later tie or unresolvable verdict stands. Driven by a covered call the weave does not take (`E = {Error}`): a fault where it answered `3`.

PRODUCER (2): `stand_in_requirement` replaced by `Interpreter::own_sort_dictionary`, the parent over the frame's own first slots, an evaluator invariant where there are fewer. No program tells the two apart — a member of another sort reached from that frame is given a frame built from the values — so its row passes backed out, by measurement.

PRODUCER (3): refused at load at both sites (`rule_goal_routes`' `GuardRoute::EveryInstance`, reported where nothing else refuses the goal; `relation.rs`' `CarriedMisfit::EveryInstance`, dropped beside another misfit or an expected type that did not fit), naming the variable and the repair. The fixtures of the seven files the census named, and wi1045's hand-interned marker row, rewritten: the every-instance argument given a type (a typed head variable, a `let`, a bracket), `n4`'s `E` written in its head, the bare spelling asserted refused; wi1045's row deleted, no marker being left to refuse.

Back-outs measured on the tree before the change with the new rows: 13 fail — (1), (3), the weave, and the ten rewritten rows asserting (3); (2) passes, as said.

