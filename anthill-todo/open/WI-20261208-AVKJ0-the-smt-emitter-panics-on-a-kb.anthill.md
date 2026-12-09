## Attributes

- id: WI-20261208-AVKJ0-the-smt-emitter-panics-on-a-kb
- created: 2026-12-08T10:19:23Z

- status: Open
- status_agent: user
- status_at: 2026-12-08T10:19:23Z

- acceptance: cargo-test, scaland-sbt-test

- tags: rustland

## Description

THE SMT EMITTER PANICS ON A KB WITH THE KERNEL AND NO PRELUDE, where its own doc says such a KB has no builtins (found by 077 S3.5d's review, WI-20261127-DAPCN; filing agreed with the user 2026-12-08). `SmtBuiltinTable::resolve` (`anthill-smt-gen/src/lib.rs`) resolves `SMT_BUILTINS` all or none: none is 'a KB that never loaded the prelude', and a partial resolution is refused by an assert, as a row an operation moved out from under (WI-897). But every load bootstraps the kernel (`load::register_prelude`), and the bootstrap defines the kernel's `and`, `or`, `not` and some prelude names (`anthill.prelude.PartialEq.eq`, …). So a KB loaded with no stdlib resolves those rows and not the rest. MEASURED 2026-12-08 with 662512cca's `anthill-smt-gen` (HEAD's table, before any S3.5d change to it): `load_all` over `namespace test.kernel_only entity a rule p(?x) :- ?x <=> a end` into `KnowledgeBase::new()` loads, and `emit_satisfiability_check(&kb, "test.kernel_only.p")` panics, 'WI-897: the prelude is loaded but 21 SMT_BUILTINS row(s) resolve to nothing — ["anthill.prelude.Float.div", …, "anthill.prelude.Int64.gt"]. An operation moved and its row is now dead'. The assert cannot tell 'no prelude' from 'a row went dead'. Reachable through the library only: the CLI's `prove` always loads the stdlib. ASKED: the table asks whether the prelude is LOADED by something the bootstrap does not define, and gives a KB without it the empty table, so the emitter's own 'unhandled …' error names what it cannot lower. The assert stays for a loaded prelude. The row: the kernel-only program above, emitted, gives the emitter's error and no panic; it panics as above with the fix reverted. The control: `wi897_symbol_identity_test`'s rows over the stdlib pass as before.

