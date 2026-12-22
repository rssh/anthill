## Attributes

- id: WI-20261222-PZAYF-a-pattern-written-as-reflect
- created: 2026-12-22T21:46:58Z

- status: Open
- status_agent: user
- status_at: 2026-12-22T21:46:58Z

- acceptance: cargo-test

## Description

A PATTERN WRITTEN AS REFLECT DATA WITH NO ANNOTATION READS ONE. The reflect surface declares `type_ann: Term` on every `Pattern` variant and says the key is OMITTED when the pattern is unannotated (WI-819; `stdlib/anthill/reflect/reflect.anthill`, the doc above `enum Pattern`). The loader's own producers omit it. A program cannot: `entity_slots::complete_named_slots` fills an omitted declared field with a fresh variable (WI-716's `none()` fill is for an `Option` field in a value position only), so a `wildcard` or `wildcard()` written in a rule body carries `type_ann: ?fresh`, and `node_occurrence.rs` `param_occurrence` reads that variable as the pattern's annotation. Found 2026-12-22 measuring WI-20261221-0H36M's `param_occurrence`; filed with the user as a bug.

MEASURED 2026-12-22 (the debug CLI; the same at 95da10e7b — a variable annotation never met the check 0H36M removed):

  rule value(?y) :- ?y <=> let_expr(pattern: wildcard, value: 1, body: 2)
      refused: "type mismatch in _.annotation (let-binding): expected ?, got Int64"
  … pattern: wildcard() …                  the same
  … pattern: wildcard(type_ann: ?t) …      the same — what the fill writes
  … pattern: wildcard(type_ann: Int64) …   loads

The refusal shows because a `let_expr` written as data is typed as code (the companion ticket, a binding form written as reflect data is typed as code); with that fixed the program loads, and the stored pattern still carries an annotation the program did not write. Not measured: in a PATTERN position (`occurrence_term(?e, lambda_expr(param: wildcard, body: ?b))`) the filled variable asks for a `type_ann` key — whether such a pattern matches an unannotated binder, whose term has no key, is to be measured.

WHAT IT TAKES. A program must be able to write the omission the surface chose: either the fill leaves out a field the surface carries by its key's presence (`Pattern`'s `type_ann`; `constructor_pattern.named` and `tuple_pattern.labels` are omitted the same way when empty), or the declaration changes. Which one is a language question to settle with the user first: the surface is WI-819's choice, its trade-off stated at the declaration.

ACCEPTANCE, driven: `wildcard`, `wildcard()` and `var_pattern(name: …)` written as reflect data in a rule body are read with NO annotation — the stored pattern's `pattern_type_ann()` is `None` — and a pattern written with one keeps it (THE CONTROL); and, if a pattern position is affected, an unannotated reflect pattern in `occurrence_term` matches an unannotated binder.

