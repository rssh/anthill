## Attributes

- id: WI-20261205-HZGRJ-a-construction-nested-116-deep
- created: 2026-12-05T03:16:22Z

- status: Open
- status_agent: user
- status_at: 2026-12-05T03:16:22Z

- acceptance: cargo-test

## Description

A CONSTRUCTION NESTED 116 DEEP OVERFLOWS THE LOADER'S STACK ON A 2 MiB THREAD AT OPT-LEVEL 0, AND 4 000 DEEP THE CLI'S 8 MiB MAIN THREAD IN THE GATE'S OPT-LEVEL 2 BUILD. The loader converts a term recursively, one cycle of host frames per nesting level. So the host stack bounds how deep a program may nest a value. Past the bound the process aborts ("has overflowed its stack", exit 134): the program is neither loaded nor refused.

MEASURED 2026-12-05 on 688b13c0d (the working tree's uncommitted simp edits do not touch the converter). The source, with the chain N deep:
  namespace test.deep
    import anthill.prelude.{Int64}
    sort Nat
      entity z(k: Int64)
      entity s(n: Nat)
    end
    fact held(s(n: s(n: … s(n: z(k: 0)) …)))
  end
- Opt-level 0 (the build of a selected `scripts/test.sh` run), `load_all_with` on a spawned 2 MiB thread, over a KB holding the stdlib: the fact loads at 115 and aborts at 116. `operation deep() -> Nat = <chain>` is the same (115 / 116). `rule viaDeep(?v) :- ?v = <chain>` aborts one level sooner (114 / 115): the `=` is one more level. The bound is the same with `run_typer: false` as with the typer on. The parse, and dropping it, are fine at 150.
- Opt-level 2 (the gate's build, which `target/debug/anthill` is after a gate run): `anthill load` on the 8 MiB main thread loads 3 000 and aborts at 4 000.
- In both builds the last `ANTHILL_LOAD_TIMING=1` mark before the abort is the program load's `declare_field_types`. So the overflow is in item loading (`load_with_visited`), after the parse.

WHERE. `Loader::convert_term_inner` (kb/load.rs) converts each argument through `convert_arg_value` -> `convert_term_with_expected` -> `convert_term_inner`: one cycle per level. At opt-level 0 its frame is 14 936 bytes, read off the built binary's prologue (three 4 KiB stack probes, then `sub $0xa58,%rsp`). The two wrappers add 184 and 200 bytes. That is about 15 KiB a level: 116 levels are about 1.7 MiB of the 2 MiB. The function is 1 431 lines, and an unoptimized frame holds the locals of all its arms at once.

THE CLAIM IT BREAKS. The comment of `typing_test.rs::typing_pass_spec_parses_and_loads` says the pipeline "runs in constant host stack regardless of source nesting depth", on the default 2 MiB debug-build test stack. The test loads one fixed file (`docs/proposals/typing_pass_spec.anthill`) and drives no deep input. Nothing held the claim, and it is false as measured.

FOUND by `simp_defined_call_test`'s chain rows (the configurable simp rewrite limit). Written 150 deep, they aborted a selected run. They were cut to 60 deep under limits below the default; the comment above `chain_program` cites this ticket.

NEXT IN LINE, not measured. With the converter fixed, other walks over the same tree recurse per level too. A scan of kb/load.rs for functions that call themselves finds 47, among them `build_body_atom_occurrence_inner`, `check_bare_arrow_typo` and `find_arrow_witness`. The typer, the resolver and the evaluator have their own. Two are open tickets: WI-20261118-GWVNZ (the discrimination tree's skip recurses once per symbol of a key path, and a deep fact's key path is long) and WI-20261124-YYR1P (a 3 500-word argv's cons chain aborts at run time).

THE FIX is the implementer's design: an explicit work stack, or growing the stack at the recursion (the `stacker` crate's `maybe_grow`; not a dependency today). A depth limit refused by a load error naming it would be a third choice. The kernel language states no limit, so that choice needs the user.

ACCEPTANCE (cargo-test via rustland/scripts/test.sh; every row driven), on a spawned 2 MiB thread, at opt-level 0 and in the gate's build, with the chain 10 000 deep:
  (1) the fact loads, and `held(?x)` answers once; the test counts the answer's depth iteratively: 10 000;
  (2) the operation loads typed, and running `deep()` returns a value of depth 10 000;
  (3) the rule loads, and `viaDeep(?v)` answers once, at depth 10 000;
  (4) `anthill load` and `anthill query` on the fact's file exit 0;
  (5) the comment of `typing_pass_spec_parses_and_loads` claims only what rows drive.
A stage a row crosses that does not hold 10 000 is this ticket's, unless it is GWVNZ's or YYR1P's: then the row waits on that ticket and says so at its site. An overflow aborts the whole test binary, so the rows run where an abort is reported as theirs (a binary of their own, or a subprocess).

CONTROLS. At depth 100 the three spellings load today in both builds: rows at 100 pass with and without the fix, by design. At 10 000 the rows abort today. With the fix backed out, (1)-(3) abort at opt-level 0; record that measurement at the rows' site.

