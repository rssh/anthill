## Attributes

- id: WI-20261129-FFQ8E-type-from-text-a-refusal-s
- created: 2026-11-29T03:22:03Z

- status: Open
- status_agent: claude
- status_at: 2026-11-29T03:22:03Z

- acceptance: cargo-test, scaland-sbt-test

## Description

type_from_text: a refusal's place and quoted source are in the reader's wrapped source, not the caller's text
WHO NEEDS IT. anthill-traces (private) reads a type its user writes on the command line (--model pkg.Boxed[T = Int64], a model sort at the types to run it at) with persistence::term_ser::type_from_text, and shows the reader's reason when the text is refused. The reason should point into what the user wrote.
WHAT HAPPENS. type_from_text parses the one-line source `const __anthill_type_text: {text}` (term_ser.rs:543, read at d16c5ce60). type_text_problem drops LoadError::Located, its comment saying the location is in the wrapped source and not the caller's (term_ser.rs:592). Two other paths still carry the wrapped source into ValueProblem::NotAType's reason: (a) LoadError::InvalidTypeArgument's message writes its span (load.rs:6773), which counts from the start of the wrapped source. For a sort Boxed[T], the text `providers.Boxed[U = Int64]` is refused with 'invalid type argument at 27..42: `providers.Boxed` has no type parameter named 'U' — it declares type parameter(s) T'. 27 is the wrapper's length: the caller's text is 26 characters, so the span ends past it, and in the caller's text it is 0..15. (b) A parse error quotes the syntax tree's error node (parse/mod.rs:332), which can take in the wrapper: the text `"s"[]` is refused with 'syntax error near `const __anthill_type_text: "s"[]`'. Other texts quote only the caller's part (`?X[T = Int64]`: 'syntax error near `[T`; syntax error near `]`'). Measured 2026-11-28 and 2026-11-29 through anthill-traces' test binary on d92997ae7, its pinned rev. The wrapper and both message sites read unchanged at d16c5ce60.
WHAT WAS TRIED. Nothing on the caller's side: the reason is a String, and correcting it there means parsing the message and subtracting the wrapper's length, which ties a caller to the wrapper's text.
WHAT IS ASKED. A refusal of type_from_text says where in the caller's text the fault is, or names no place: a span counted from the start of `text` (the wrapper's length subtracted; a span inside the wrapper dropped), and no message quoting the wrapper. A span given as a field of the problem, beside the message, would let a caller mark the place itself. The shape is anthill's to choose.
DONE WHEN. (1) For a sort with one parameter T, `<sort>[U = Int64]` is refused with the span of the sort's name in the caller's text, or with a reason that names no offset; (2) `"s"[]` is refused without quoting `const __anthill_type_text`, and so is every parse error of a text that is not a type; (3) a row for each, the back-out measured and said at the rows; (4) the existing type_from_text rows pass.

