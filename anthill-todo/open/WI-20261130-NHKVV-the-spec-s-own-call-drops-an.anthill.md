## Attributes

- id: WI-20261130-NHKVV-the-spec-s-own-call-drops-an
- created: 2026-11-30T15:23:52Z

- status: Open
- status_agent: user
- status_at: 2026-11-30T15:23:52Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing

## Description

THE SPEC'S OWN CALL DROPS AN ARGUMENT'S OPEN ROW, AND AN EFFECT ESCAPES. Over `sort Strm { sort C = ?  effects E = ?  operation step(s: C) -> Int64 effects {E} }` and `sort Wrap { sort T = ?  effects R = ?  entity wrap(f: (Int64) -> Int64 @ {R})  provides Strm[C = Wrap, E = R]  operation step(s: Self) -> Int64 effects {R} = match s case wrap(f) -> f(1) }`, with `boom(x: Int64) -> Int64 effects {Error} = Int64.div(x, 0)`, `mke() -> Wrap[T = Int64, R = {Error}] = wrap(f: boom)` and `mkb() -> Wrap = mke()`: `main0() -> Int64 = Strm.step(mkb())`, which declares no effects, LOADS and fails at run time with `division_by_zero` — an `Error` escapes a pure operation. MEASURED on the WI-20261104-G36KK tree and on a build of 2026-11-27 alike (found by G36KK's review). `Wrap.step(mkb())` and `g(mkb())` over `g[P](x: P) -> Int64 effects {P.E} requires Strm[C = P] = Strm.step(x)` are refused "undeclared effect: ?R". The direct call's binder leaves the receiver's unwritten row parameter unbound for a receiver that is no value path (WI-612 binds it to `s.E` only for a stable reference), and the unbound row is closed as pure. EXPECTED: the call incurs the argument's open row (`?R`, the unknown its type opened), refused under no row as `Wrap.step(mkb())` is, and running under a row variable that covers it. ACCEPTANCE: rows; back-outs measured; full gate green.

