## Attributes

- id: WI-20261226-KYGPD-by-z3-cannot-use-the-contract
- created: 2026-12-26T10:27:19Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:19Z

- acceptance: cargo-test

## Description

`by z3` CANNOT USE THE CONTRACT OF AN OPERATION WITHOUT A BODY — so nothing can be proved about a program written against a specification, only about one whose code is all there. Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED. With `operation take0(a: Acc) -> Acc` (no body) a rule that calls it gives "v0: unhandled body goal functor 'S.take0'". Writing `ensures` on a bodyless operation changes nothing: the same refusal came back for a `withdraw` with `requires` and `ensures` (`ensures eq(balance(result), balance(account) - amount)`), which is where this was found.

WHAT IS MISSING. The usual modular step: at a call, prove the callee's `requires`, then assume its `ensures` of a fresh result. The load does the first half for ordinary calls (WI-539 Part 1). The solver path does neither.

WHY IT MATTERS. Partial specifications are the point of the language: leave `withdraw` open, state what it guarantees, and prove what follows. Today the proof has to wait for the implementation.

DEPENDS IN SUBSTANCE ON a decision about trust: an `ensures` nobody has proved of the implementation is an assumption (WI-20260830-2FP2K). A verdict that rests on one should say so, as a cited `by trust` lemma would.

RELATED. WI-20261012-ZZ7PH (delivered) is about lowering a spec's laws for abstract carriers; an operation with no theory row is an uninterpreted function there, which is the same representation this needs.

SIZE. A feature rather than a fix; it may want a proposal first.

ACCEPTANCE. A rule about `pay_rent`, whose body calls the bodyless `withdraw`, proves from `withdraw`'s `ensures`; it stops proving when that `ensures` is weakened; a call that does not establish the `requires` is reported.

