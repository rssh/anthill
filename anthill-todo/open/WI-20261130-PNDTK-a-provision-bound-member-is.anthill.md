## Attributes

- id: WI-20261130-PNDTK-a-provision-bound-member-is
- created: 2026-11-30T15:23:15Z

- status: Open
- status_agent: user
- status_at: 2026-11-30T15:23:15Z

- acceptance: cargo-test, scaland-sbt-test

- tags: typing

## Description

A PROVISION-BOUND MEMBER IS NOT READ AT AN ARGUMENT WHOSE TYPE LEAVES THE PARAMETER UNFIXED. Over `sort Stk { sort T = ?  entity nil  entity cons(h: T, t: Stk[T = T])  provides Storage[C = Stk, Val = T]  operation put(s: Self, v: T) -> Int64 = 7 }` and `push[P](c: P, v: P.Val) -> Int64 requires Storage[C = P] = Storage.put(c, v)`, `push(nil, 5)` is refused "`P.Val` does not read at this call, where `P` is `Stk`", while the spec's own call `Storage.put(nil, 5)` runs to 7; likewise `kk(wrap(v: []), [1])`, the empty list's element type a placeholder `?_`. MEASURED on the WI-20261104-G36KK tree. The call binds `P` to the bare `Stk` — the constructor's type writes no argument for `T` — and a projection is read by the grounding walk, which mints nothing (`binding_at_receiver_arguments`); the direct call's binder opens a variable of the call for the unwritten slot (`provision_binding_at_receiver`, `once_per_call`). Before G36KK the projection read the provider's declaration-wide `T` there, the leak G36KK removed, and the call loaded. EXPECTED: as kernel-language §8.1's expansion during unification has it, the call binds `P` to `Stk[T = ?t]`, `?t` a variable of the call, so `P.Val` is `?t` and `5` fixes it: `push(nil, 5)` runs to 7, and `push(nil, 5)` beside `push(nil, "a")` in one body runs too; a placeholder argument reads the same way. The spec sentence of G36KK (a bare `Wrap` reads the unknown `Storage.get` returns there) then holds for a constructor's bare type as for a call's result. ACCEPTANCE: rows, both clause kinds; back-outs measured; full gate green.

