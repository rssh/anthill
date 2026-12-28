## Attributes

- id: WI-20261228-0SEQ1-a-rule-counts-as-an-operation
- created: 2026-12-28T01:37:47Z

- status: Claimed
- status_agent: claude
- status_at: 2026-12-28T01:37:58Z

- acceptance: cargo-test, scaland-sbt-test

- tags: proposal-077

## Description

A rule counts as an operation: the rules that a sort declares are in its dictionary
kernel-language §5.3: "A rule is an operation, one that returns a `Relation`." Where §8.2 and §8.7 ask whether a sort declares an operation, today's build counts only a member written `operation`. Decided with the user on 2026-12-27 and 2026-12-28: a rule counts there too. The decisions, each with its program, are in docs/design/077.1-rest-of-sortdomain.md, section 4.
WHAT IS BUILT. (0) A sort with no constructors that declares only rules has a dictionary, as `Additive` has: `Dictionary.instance[SortDomain[Colour]]()` gives `Colour`'s provider, and `f(red)` over `operation f(x: SortDomain[Colour]) -> Int64 = 1` is refused at load, as `h(3)` over `operation h(x: Additive[Int64]) -> Int64 = 1` is today. (1) A rule with no body counts as an operation with no body: a sort that declares one, and that no sort provides, is not its own provider. (2) A typed variable of a rule head counts as a parameter of an operation: `rule round(?s: Shape) :- false` in `sort Shape` gives `Shape` the values of the sorts that provide it; a rule with no typed variable at its sort does not. (3) A provision of a spec that declares a rule, written at the sort itself (`provides Pick[H]` in `sort H`), gives the sort its values, as one of a spec that declares an operation does. (4) A spec that declares a rule is no marker: a goal of a rule body whose requirement of it stands at a type that nothing in the rule gives is refused at load. (5) A call of another operation of a sort that declares a rule with no body (`Pick[T = Van].one()`) is refused at load where no sort provides it.
THE STARTING POINT: the trial of 2026-12-27, docs/measurements/077.1-rest-of-sortdomain/trial-rule-is-operation/ (report.md; rule-is-operation.patch, 29 added code lines in 4 product files and 8 tests; the programs p1 to p26; after/, the programs for (3)). The patch builds (0) and (1). It does the opposite of (2) and of (3), and has neither (4) nor (5).
ALSO HERE: the three tests that hold the old answer (the report, section 4); the sentences of the spec and of proposal 074 §2 that say "no operation" (the report, section 6), each shown to the user as old text, new text and reason before it is edited; scaland, which the trial read as having no reader of a sort's kind (to be checked).
DONE WHEN: each of (0) to (5) has a test that calls the operation or resolves the goal, and says which back-out fails it; the gate (rustland/scripts/test.sh), scripts/families.sh, and scaland `sbt testFull`.
WHAT IT IS FOR: the library sort `SortDomainCarrier` (proposal 077.1 §10), whose operation returns a `SortDomain[T]`: a position of that type must take a provider.

