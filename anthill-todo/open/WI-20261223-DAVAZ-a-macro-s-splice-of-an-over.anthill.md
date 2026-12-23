## Attributes

- id: WI-20261223-DAVAZ-a-macro-s-splice-of-an-over
- created: 2026-12-23T06:55:51Z

- status: Open
- status_agent: user
- status_at: 2026-12-23T06:55:51Z

- acceptance: cargo-test

## Description

A MACRO'S SPLICE OF AN OVER-ARITY CONSTRUCTOR IS READ AS DATA — A SILENT WRONG ANSWER. The loader refuses a constructor given more positional arguments than it has fields wherever one is written ("constructor 'mk' given 2 positional argument(s) but has 1 unfilled field(s) (declares: v)", in an operation body's `match` arm and in a `@[simp]` right side), but a `@[simp]` macro's result is spliced unchecked: a spliced `mk(1, 1, 1)` for a one-field `mk` then fails to match the value it is compared with, the goal has no solutions, and nothing says why. Found 2026-12-23 measuring WI-20261221-0H36M's `anf_flatten`; filed with the user as a bug.

  namespace anf.e
    import anthill.prelude.{Int64}
    import anthill.prelude.List.{cons, nil}
    import anthill.reflect.{NodeOccurrence, make_apply}

    sort Box
      entity mk(v: Int64)
    end

    operation over(x: NodeOccurrence) -> NodeOccurrence =
      make_apply("anf.e.Box.mk", cons(x, cons(x, cons(x, nil()))), x)

    operation trigger(x: Int64) -> Box = mk(v: x)
    rule trigger(?x) <=> over(?x) @[simp]

    sort C
      entity red
      entity green
      operation pick(c: C) -> Box =
        match c
          case red() -> trigger(1)
          case green() -> mk(v: 2)
    end
    rule gm(?c) :- C.pick(?c) === mk(v: 1)
    rule h1(1) :- C.pick(red()) === mk(v: 1)
    rule h2(1) :- trigger(1) === mk(v: 1)
    rule h3(1) :- trigger(1) = mk(v: 1)
  end

MEASURED 2026-12-23 (the debug CLI, `anthill query --path`, at 974c9dbe3; "without" is the same file with the `rule trigger(?x) <=> over(?x) @[simp]` line removed):

  h2(?x)   no solutions, no warning          without: ?x = 1
  h3(?x)   no solutions, no warning          without: ?x = 1
  gm(?c)   no solutions, no warning          without: ?c = red
  h1(?x)   warns "`anf.e.C.pick` could not be evaluated by the resolver: constructor 'mk' given 3 positional argument(s) but has 1 unfilled field(s) (declares: v). An empty answer set here is NOT a refutation", the answer conditional — the loud reading, reached only where the call is evaluated through an operation at a ground argument.

The file loads clean. The unground case-split (`gm`) loses its `red` arm and says nothing.

WHERE. `kb/simp_rewrite.rs` `try_expand_macro`: a `Value::Node` result is spliced as it is (re-parented onto the template when the macro built it). Its doc says a macro that fails to produce an occurrence declines and "its downstream type-check surfaces the failure loudly at the redex — never a silently-wrong rewrite"; a macro that produces an ill-formed occurrence is not covered by that. The loader's check is `positional_to_named_plan`'s `OverArity` (`kb/resolve.rs`), which a splice does not reach. Where the check goes — at the splice, or where a spliced occurrence is read — is to be decided at the code; it is by the constructor's declaration (its unfilled fields), never by how the macro spelled it. Other ill-formed splices — a named field the constructor does not declare, a name that names no constructor — are not measured; the fix says which it covers. Not WI-20261221-0H36M's site in the same function (a macro result that is not an occurrence at all, waiting on proposal 043.1's decision).

ACCEPTANCE, each driven: `h2`, `h3` and `gm` above are refused loudly where the splice is made, naming the macro, the constructor and its arity — not "no solutions"; THE CONTROLS, a macro splicing a well-formed `mk(v: x)` rewrites and the same goals solve (`?x = 1`, `?c = red`), and a written over-arity constructor is still refused by the loader as before.

