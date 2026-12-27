## Attributes

- id: WI-20261017-8QY61-a-body-is-not-checkable
- created: 2026-10-17T09:39:54Z

- status: Open
- status_agent: user
- status_at: 2026-10-17T09:39:54Z

- acceptance: cargo-test, scaland-sbt-test

## Description

A BODY IS NOT CHECKABLE AGAINST A FIELDOF / PROJECT / CONCAT RETURN TYPE -- the operation's own return check compares the UNREDUCED declared type with the body's value, though a CALL of the same operation reduces it. MEASURED: `name_of(r: Rec) -> FieldOf[T = Rec, Name = "name"] = r.name` -> 'expected FieldOf[...], got String'; `kept(r) -> Project[T = (name: String, age: Int64), Keep = (person: "name", years: "age")] = kept(r)` -> 'expected Project[...], got (person: String, years: Int64)'; `resid() -> Concat[A = Without[...], B = (c: Bool)]` likewise. Pre-existing, made visible by WI-20260909-M8QWJ: a namespace operation with such a return can no longer be declared without a body either, so it can only be written as a signature in a sort without constructors or as @[host_implemented] (wi759, wi763, wi_yqb1y, wi_0rp29_review9 fixtures were moved that way). FIX: reduce the declared return (the call site's reduction, reduce_concat_in_type / the FieldOf and Project reductions) before checking the body against it; then move those fixtures back to bodied namespace operations.

## Changes

### 2026-12-26T21:30:26Z — feedback — claude

2026-12-26, from WI-20261127-V69PS (docs/design/077-s4-plan.md, section 15.2). DECIDED by the user: a type written with a type constructor is the type that it reduces to, in every place where a program writes a type. Asked: "Shall a type written with a type constructor be the type that it reduces to in every place where a program writes a type?" The user: "yes". This ticket's place, an operation's declared return type checked against its body, is one of them. BUILT so far (WI-20261127-V69PS, commit 1c8fe322f): a typed column of a rule head and a typed variable of a query (kernel-language §5.3). NOT BUILT, each measured with its program (the plan, 15.2; docs/measurements/077-s4/step6d-typing/): an operation's parameter (no value of the reduced type can be passed, and the body cannot read a field); a field of an entity (it takes the value, and a pattern reads the type as it is written); a typed variable of a constraint (refused at load); a `SortDomain` goal (refused at load, "has no domain"). NOT DECIDED: a type that does not reduce (one field name on both sides of `Concat`, an operand that is no record type, an operand not written), which at a rule head's column loads and gives no value and at a call's return type is refused; a constructor inside a tuple's field; a constructor over a type parameter of the rule. When it is built, kernel-language says the rule once, and the two sentences of §5.3 on a rule head's column cite it.

