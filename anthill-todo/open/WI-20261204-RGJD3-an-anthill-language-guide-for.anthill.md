## Attributes

- id: WI-20261204-RGJD3-an-anthill-language-guide-for
- created: 2026-12-04T09:40:57Z

- status: Open
- status_agent: user
- status_at: 2026-12-04T09:40:57Z

- acceptance: cargo-test, scaland-sbt-test

## Description

An anthill language guide for prompts: a model writing anthill code is given one, every example in it loaded by a test
WHO NEEDS IT. Two loops in reach of anthill ask an LLM to write anthill code, load it, and feed the loader's diagnostics back: guardians' generation (examples/guardians/prompt/primer.md) and anthill-traces' generate-model (private; filed from there, its WI-20261122-HS08J, at the user's request, 2026-12-04), which asks for a provider of a user's spec, with bodies, loads it as a discardable layer (KB.loaded), runs it and checks every step against the spec's contract. Each writes its own primer of the language. Neither is held to the language as it moves: guardians' primer is task-specific (it names guardians.agent and the guardians library) and was last changed 2026-10-17.

WHY NOT THE SPECIFICATION. docs/kernel-language.md is 1 018 691 bytes (measured 2026-12-04), about a quarter of a million tokens: more than most models' context, and a loop sends its prompt every round.

WHAT. A guide written for a model that writes anthill code, small enough for a prompt (tens of KB), task-neutral (no reply format, no namespace rule: each tool states its own), on what a program writes:
- namespaces and imports; sorts, entities, enums;
- operations with requires / ensures / effects;
- providers: provides, bodies, and what the loader holds a provider to (every ensures restated; a requires that binds a variable an ensures restates, restated too; a const of the spec named qualified, Spec.c);
- expressions: let, if, match, lambda; List (foldLeft, mapElems, filterElems, append); Error.raise;
- rules and facts;
- the refusals a writer meets most, each with the loader's message and its fix.

Every example is loaded by a test, and run where it has a body, so the guide moves with the language; each quoted refusal is held to the loader's words by a test.

DONE WHEN: the guide exists under docs/; a test loads every example in it and fails when one stops loading or a quoted message changes; guardians' primer is the guide plus its own task section.

