## Attributes

- id: WI-20261129-7WYH9-capabilities-anthill-code
- created: 2026-11-29T03:30:25Z

- status: Open
- status_agent: claude
- status_at: 2026-11-29T03:30:25Z

- acceptance: cargo-test, scaland-sbt-test

## Description

Capabilities anthill code cannot reach today, from an inventory of anthill-traces' Rust half: files, JSON at a type, a clause's source, a const's value, a PRNG, a call chosen at run time, and six more
WHO NEEDS IT. anthill-traces (private) checks recorded traces of operations against a spec's requires/ensures and generates traces from a model. It is an anthill program with a Rust runner: the CLI is anthill code, and everything after the arguments is Rust over anthill-core's public API. Asked why the internals are not anthill code, an inventory (2026-11-29) listed what each Rust piece uses and whether anthill code can reach it. Much now can: KB.operations gives each operation's params and its requires/ensures as quoted terms (OperationInfo, reflect.anthill:1175); execute_with runs a goal under a budget with undecided as data (WI-20261122-96QKW); typed_query and SLDProof.of reach the rest. The whole contract route, from substituting the clause terms to reading the verdict and the refutation, was run from anthill code. The twelve below were not found.
WHAT HAPPENS. Measured with anthill's debug CLI built from d92997ae7 (an ancestor of d16c5ce60; the stdlib differs only in lattice.anthill), on scratch specs of our own; read at d16c5ce60. "Not found" means a grep by name found nothing.
G1 FILES. Read a file, list a directory, write a file. Not found among the host builtins (eval/builtins.rs, eval/reflect_builtins.rs, anthill-stl/src: only console_read_line). Filesystem.exists/status (realization/platform.anthill:118–120) is a spec with no host binding, and persistence/filesystem.anthill holds fact-store backends. Standard input cannot stand in: Console.read_line gives "" at end of input, the same as an empty line (measured).
G2 JSON AT A DECLARED TYPE. term_ser::decode_value and encode_value with CodecOptions (term_ser.rs:497, 512) are Rust-only; no operation_map entry reaches them (grep by name). A reader of a stream of JSON documents that gives each value's line and column is not found either.
G3 A CLAUSE AS WRITTEN. OperationInfo's requires/ensures are Terms with no source span or text (reflect.anthill:1175–1213). SourceSpan and occurrence_span exist for a NodeOccurrence only (:145, :276), and nothing turns a span into text (grep by name). Every finding a checker reports quotes the clause and its file:line:col.
G4 A CONST'S VALUE. A clause goal naming a const of the sort, `lt(5, limit)`, is undecided from anthill code: "no order for this operand pair (Int64 and limit) — the goal is UNDECIDED" (measured), for a literal const and a computed one alike.
G5 A SEEDED PRNG, or wrapping and bitwise 64-bit arithmetic to write one. Not found (grep by name: random, prng, seed; xor, shift, bitand, rotl, wrapping). Int64 add/sub/mul are checked, and an overflow is a fault (measured). kernel.hash_mix is no PRNG: hash_mix(42, 1) and hash_mix(42, 2) differ by 1 (measured). BigInt modulo 2^64 works (measured).
G6 A CALL CHOSEN AT RUN TIME, at a carrier named at run time (`Spec.op[Spec = Carrier](…)`, the operation and the carrier read from the command line), with the selection checked before the call. Rust has Interpreter::call_bracketed_assuming_requires and typing::dictionary_at_selection. In anthill code, a call term built by name stays data: `rule callit(?t, ?r) :- ?r <=> ?t` binds ?r to the unevaluated call, where the same call written in a rule reduces (measured). Function.apply needs a function value written in the source (prelude/function.anthill:15), and Dictionary.instance[S] needs S written statically (realization/runtime.anthill:64).
G7 A CALL WITH ITS OWN STEP BUDGET, whose fault or loop is caught as that call's failure. Under `anthill run`, one cap covers the whole program (anthill-stl/src/runner.rs:32, 40), and the count is reset only at a top-level entry (eval/mod.rs:2062). Error.reify does not catch a fault in a called body: an Int64 overflow inside it ends the run, exit 1 (measured; kernel-language.md:3838 says so).
G8 A CONSTRUCTOR'S FIELD TYPES AT A SORT APPLICATION. KB.fields (reflect.anthill:848) gives `v: ?_` for a field typed by the sort's parameter (measured). resolve_sort_instantiation_param raised "'T' not bound" in both spellings tried (measured). Rust has DeclaredType::closed_type.
G9 A STRUCTURAL ORDER ON TERMS, for a deterministic order of answers. Not found: reflect.anthill:62–73 has equality and hashes only. Comparing term_to_string texts is the only order.
G10 A TYPE READ FROM TEXT AND WRITTEN AS TEXT. Rust has term_ser::type_from_text and type_to_text. Not found in anthill code: lookup_symbol (:380) reads a bare name only. (WI-20261129-FFQ8E is about the Rust reader's messages.)
G11 WHETHER A MEMBER IS WRITTEN OR DERIVED (Rust: is_derived_member). Not found (grep by name: derived, comments only).
G12 WHETHER A SORT IS A RUNTIME ACCOUNT (Rust: runtime_account_of). Not found (grep by name).
FOUND ON THE WAY, each worked around with a written helper rule (measured): (a) a `not(…)` built with make_fn("anthill.kernel.not", …) is not read as a negation by SLDProof.of (it reifies with the head anthill.reflect.quoted), where `rule refute(?g, ?p) :- SLDProof.of(!?g, ?p)` gives the refutation of a built ?g; (b) a reflect row (SortProvidesInfo) asked as a goal built with make_fn finds nothing, positional, open or through replace_named_arg, where a written rule over it answers; (c) reflect(reify(Counter(n: 8))) is Counter(8): TermRepr is positional, and the field names are lost, where make_fn keeps them.
WHAT WAS TRIED. Each gap was looked for by name, and where a nearby surface existed it was driven (the measurements above). Nothing in anthill was changed.
WHAT IS ASKED. For each of G1–G12, anthill's answer: an anthill-language surface (in the stdlib or anthill-stl), an item of its own, or a decision that it stays host-side, with the reason. The same for (a)–(c): a defect, or the intended reading. This item is the list and the answers; it does not ask that all of it be built here.
DONE WHEN. Each of G1–G12 and (a)–(c) has its answer written in this item, naming the item filed for it where one is. Where a surface is added here, a row drives it from anthill code, with the back-out measured and said at the row.

