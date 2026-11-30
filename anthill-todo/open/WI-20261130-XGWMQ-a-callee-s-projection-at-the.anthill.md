## Attributes

- id: WI-20261130-XGWMQ-a-callee-s-projection-at-the
- created: 2026-11-30T15:24:35Z

- status: Open
- status_agent: user
- status_at: 2026-11-30T15:24:35Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing

## Description

A CALLEE'S PROJECTION AT THE CALLER'S OWN TYPE PARAMETER SKIPS THE ARGUMENT CHECK. Over `sort Storage { sort C = ?  sort Key = ?  operation has(c: C, k: Key) -> Bool }` with `Mem provides Storage[C = Self, Key = Int64]`, `k[P](x: P, s: P.Key) -> Bool requires Storage[C = P] = Storage.has(x, s)` and `c[Q, R](y: Q, z: R, j: y.Key) -> Bool requires Storage[C = Q], Storage[C = R] = k(z, true)`: `c(mem(n: 1), mem(n: 2), 41)` LOADS and fails at run time "type mismatch: expected Ord scalars of matching type, got Bool and Int64"; the same with `s: x.Key` (reachable since WI-20261103-G5FK3). MEASURED on the WI-20261104-G36KK tree (found by its review; the written spelling loads on a build of 2026-11-27 too). `ground_rigid_projection_if_concrete` reads a projection off an operation's parameter only at a concrete fill, so `k`'s `P.Key` at `P := R`, the caller's rigid, stays the callee's neutral, and `validate_arg_against_param` (typing/args.rs) skips a pair holding a neutral that is not determined ("stays non-ground and skipped"). A return typed so leaks the callee's name (`let w: String = k(z, true)` is refused "expected String, got P.Key"). EXPECTED: `k`'s `P.Key` at `P := R` is the caller's `R.Key`, read through the caller's bound `Storage[C = R]`: `k(z, true)` is refused naming `R.Key`, and `k(z, i)` with `i: z.Key` loads and runs. ACCEPTANCE: rows, both spellings; back-outs measured; full gate green.

