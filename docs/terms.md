# Terms

**Status: draft (2026-12-20).** These are the words the design documents and the proposals use,
each defined once. A word with two meanings in the spec says which one it means here. The user
asked for this list on 2026-12-20: "maybe add terms document with common definitions".

## A variable when the program runs

- **Variable.** A logical variable: `?x`. While a search runs, at each moment it is either bound or
  unbound.
- **Bound.** The variable has a value. After `?x <=> red`, `?x` is bound to `red`.
- **Unbound.** The variable has no value yet. In the query `colour(?x)`, `?x` is unbound when the
  call starts.
- **Ground.** A term with no unbound variable in it. `red` and `[red, green]` are ground.
  `[red, ?c]` is not ground while `?c` is unbound.

Bound, unbound and ground say what a variable holds when a goal runs. They say nothing about its
type.

## When things happen

- **Load.** What is done with a program before it runs: it is read, its names are resolved, its
  types are checked, and its clauses are stored. No value exists yet. Only the text of the
  program is known.
- **At load.** At that time. "The choice is made at load" means it is made once, from the text of
  the program, before any query is asked.
- **Refused at load.** The load reports an error, and the program does not run.
- **Known at load.** Found from the text of the program alone. The type of `5` is known at load.
  The value that a fact will give to `?v` is not.
- **When the program runs.** A query is asked, and the search goes through the clauses. Values
  exist only then.
- **New variable.** At a goal of a body, a variable that is not in the rule head and in no
  earlier goal of that body. Nothing can have given it a value when that goal starts. This is
  known at load. Whether any other variable has a value at a goal is not known at load.

## Types in a clause

- **Typed column.** A head column with a written type. In `rule colour(?x: Colour) :- true`, `?x`
  is a typed column.
- **Untyped column.** A head column with no written type. In `rule len(?l, ?n) :-
  List.length(?l, ?n)`, both columns are untyped.
- **Typed position.** A place that declares the type of the value written there: a typed column
  of a goal, a typed field of an entity, a parameter or the declared result of an operation.
- **Inferred type.** The type the typing gives an untyped column, from the clause's goals. In
  `len`, `?l` gets `List[T = ?T]`.
- **Type parameter.** A name for a type that a declaration leaves open: `T` in `sort Wrap[T]`, `B`
  in `rule goB[B](?x: B, ?t)`.
- **Rigid.** Inside its clause, a type parameter is rigid: the clause cannot fix it, and nothing
  in the clause may assume it is some type. Only a citation fixes it.
- **Checked only at load.** Proven by the typing when the program loads. Nothing tests it when
  the program runs.

## A sort that refines another

- **Refines.** A sort refines another sort when it names it after `requires`: `enum Square
  requires Figure`. Every value of `Square` is then a value of `Figure`, so a `Square` may be
  passed where a `Figure` is asked for. The sort that is refined has no constructors of its own.
  It is the spec's word (kernel-language, "Spec refinement").
- **Wider sort, narrower sort.** Of two such sorts, the refined one is the wider (`Figure`) and
  the one that refines it is the narrower (`Square`).

## Calls

- **Goal.** One item of a clause's body, or of a query: `colour(?x)`.
- **Call.** A goal when it runs. It opens the clauses of the rule it names, one at a time.
- **Caller.** The clause whose body has the goal. For a query's goal, the query.
- **Callee.** The clause the call opens.
- **Citation.** A goal that names a sort's rule through the sort, with the sort's type arguments in
  a bracket: `Fwd[A = Int64].go(?t)`.
- **Proven.** A value is proven at a type if the typing of its clause gives it that type. The
  typing is done at load (kernel-language §5.3). In proposal 060's rewrite a value that nothing
  proves is not passed at a typed position: the load refuses the clause, and the program narrows
  the value (not built). In today's build a call runs none of a typed column's tests on a proven
  argument (WI-20261124-YFD7F). Proposals 060.1 and 077 say *trusted* of a citation that passes
  such a value. Both words mean that the load has typechecked the value, and new text says
  *typechecked* (the user, 2026-12-23: "trusted means typechecked").

## Waiting

- **Wait.** A goal that needs a value its variable does not have yet waits. The search goes on
  with the next goals, and they may bind the variable. Then the waiting goal runs.
- **Conditional answer.** An answer given while goals still wait. The answer holds only if those
  goals hold.

A goal that waits does not stop the goals after it. Over `rule fromBody(?x: Colour) :- ?x <=>
red`, the call `fromBody(?x)` answers `red`: the guard waits, the body binds `?x`, and the guard
then tests `red`.

## Domains

- **Domain.** The values a type's `SortDomain` lists. `Hue` has three constructors, `hr`, `hg`
  and `hb`; a domain written for it may list `hr` and `hg` alone.
- **`SortDomain`.** The spec of a domain, with two rules, `fill` and `check`. The loader derives
  it for every sort with constructors, one clause per constructor. A sort may write its own, in a
  `SortDomain` provision. In proposal 077.1 (not built) it declares `check` alone and requires
  `SortDomainFill`, and a type provides it only if a value can be tested at the type.
- **`SortDomainFill`, and its rule `fill`.** In proposal 077.1 (not built), `SortDomainFill` is
  the spec that declares `fill`, and every type that a typed variable may have provides it. Today
  `fill` is a rule of `SortDomain`. A `fill` goal is `SortDomain[T = X].fill(?x)` today, and
  `SortDomainFill[X].fill(?x)` in proposal 077.1. If `?x` has no value, the goal gives `?x` the
  values of `X`'s domain, one answer per value. If the values of `X` cannot be enumerated, it
  gives no value. If `?x` has a value, the goal does nothing, and it does not go into the value
  (proposal 060's rewrite; not built). Today's build goes into a value: it gives each unbound
  variable in the value the values of its type, and it tests a ground value.
- **Check.** `SortDomain[T = X].check(?x)`. It tests a value against `X`'s domain. It waits on an
  unbound variable.
- **Walk.** Going over every part of a value: every element of a list, every field of an entity.
  A check walks the value. In today's build a fill walks it too. In proposal 060's rewrite a fill
  does not (not built).
- **Guard** (the conformance guard). A test that a value is of a typed column's type. It does not
  test the domain: at `Hue`, whose domain leaves out `hb`, the guard holds of `hb`. It waits on an
  unbound variable.

## Providers

- **Spec.** A sort that declares operations or rules for other sorts to provide: `SortDomain`,
  `Eq`.
- **Provider.** A sort that provides a spec at some types. `List provides SortDomain[T = List[T =
  T]]` makes `List` the provider of `SortDomain` at lists.
- **Substituted sort.** A spec with its type parameters given: `SortDomain[T = Int64]`,
  `Eq[T = Set]`.
- **Requirement.** `requires SortDomain[T = X]` on an operation, a rule or a provision. The caller
  passes a dictionary for it.
- **Dictionary.** What a requirement passes when the program runs: which provider's clauses the
  calls run.

The spec also says "instance" for a substituted sort, and "instance" for a value of a sort. These
documents do not use the word.

## The search

- **Answer.** One set of values for the query's variables.
- **Step.** One resolution step: a goal matched against a clause.
- **Step limit** (`--max-steps`). The most steps the whole search may take, across every branch.
  The default is 10 000 000.
- **Depth limit** (`--max-depth`). The deepest a goal may be nested. A goal opened from a clause's
  body is one deeper than the goal the clause answered. The default is 100.
- **Answer limit** (`--max-results`). The most answers the command reads. The default is 100;
  0 means no limit.
- **Undecided.** Where the search stops at a limit, an answer it did not reach is undecided: it is
  not known whether it exists.
- **Lazy.** Answers are found when they are read, one at a time. `takeN(5)` reads five and stops
  the search.
