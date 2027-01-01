# Tests whose expected result the rewrite of proposal 060 changes

Ticket `WI-20261221-KRBX3`, stages S3.2 and S4. Each group has the rule of the proposal, a program, the
answer before and now, and the test files. Tests that only got types written in their rules are not listed.

## 1. A value that is not of the type is refused when the program is loaded (§3, §8)

Before, the goal ran and had no answer.

| program | query | before | now |
|---|---|---|---|
| `rule isHue(?h: Hue) :- true`, `Hue` lists `hr` and `hg` and leaves `hb` out | `isHue(hb)` | no answer | refused |
| `rule r(1) :- isRed(blue)` over `rule isRed(?x: Red) :- true` | | loads, no answer | refused |
| `fact item(c: blue)`, where nothing declares `blue` | | loads | refused |

Files: wi_c7anm, wi_dy84v, wi_hrfr5, wi_qmfc5, wi_pw9a0, wi_hwd8a, wi_yr3n7, wi_gfs6a, wi_v69ps_s3b3, wi_v69ps_s3b4,
wi_v69ps_s3b_check_member, wi_fheek, wi_80259, wi_0h77h, wi_s8cyd, wi_h6323.

## 2. A value with no type is narrowed by the program (§3)

`rule any(1) :- seed(?x), isRed(?x)` over `fact seed(red)` is refused, and asks for
`SortDomain[Colour].narrowAndFill(?x, ?y)`. Before, the called rule tested the value.

Files: wi_wf14z, wi_40ksw, wi_0h77h, wi_h6323, wi_1zg70, wi_cbrd2 (two files), wi_v69ps_s4_one_table,
wi863, make_fn_rule_body_term, typing_test, wi727, wi_dapcn_s2.

## 3. A variable gets its values, where a goal waited (§1)

`rule same(?x: Colour, ?y: Colour) :- …` with a variable that has no value: a goal over it had one
conditional answer, and has an unconditional one for each colour now.

Files: wi_v69ps_s3b_check_member, wi_v69ps_s3b5, wi_c0gk0_two_sorts, wi_hh0ht, wi_krbx3_check_runs_first,
wi_shed7_reads_wait, wi_1zg70, wi_09e6m, wi_dapcn_s35e, wi_p1tpe, wi_2hx69, wi_cbrd2_structural, wi_0qv5a, wi_dey66,
wi_jy1xe, wi_4kxpd, and `kernel_not_on_ungrounded_goal_flounders`. The tests whose subject is the waiting ask it at
`Int64` or `String` now, whose values are not listed (wi_k4jgc, wi_vpewk).

## 4. The load has proven the value, so the answer is unconditional (§4, §8)

`mkF()` at a column of `(Int64) -> Int64`: the load chooses the rule by the declared type of `mkF`, and the
answer waited for nothing. Files: wi_v69ps_s3b6a, wi_h6323, wi_shed7_fillable, wi_v69ps_s4_one_table.

## 5. A column with no written type has no type ("The rule", item 6)

`rule anyHue(?h) :- pal(?h)` over `fact pal(hr)`, `fact pal(hb)` answers both. It answered `hr`: the load worked
out a type for the column and tested it. With `?h: Hue` it answers `hr` alone. File: wi_v69ps_s3b5.

## 6. A `fill` goal does nothing for a value (§1)

`SortDomainFill[Int64].fill(?x)` for a `?x` that is `"a"` holds; it failed. `SortDomain[Int64].check(?x, [], ?)`
is the test. File: wi_v69ps_s4_primitive_domains.

## 7. A rule that tests a value at its type parameter writes the requirement (§7)

`rule anys[A](?p: Box[A]) :- SortDomain[A], Held(b: ?p)`, where the field `b` leaves the argument of `Box` out.
Files: wi_kpbvx, wi_qv5w5, wi_dapcn_s2, wi_v69ps_s3b6c, wi_c0gk0_no_test.

## 8. Nothing tests the result of a host function (§3)

A host function declared `-> List[Int64]` that returns `cons(5, "junk")`: the list is passed on. It was refused at the
column. With the debug switch on, the program stops there. File: wi_v69ps_s3b5.

## 9. Another text or cost, the same answers

- A conditional answer names other goals, since no test stands in the called rule: wi_c0gk0_every_type, wi_dapcn_s35d,
  wi_atvc1, wi_gfs6a.
- The proof that a query has no answer holds the `fill` goals of the query: wi_5mmgp.
- A pattern with an open field gives a conditional answer: wi_vnwaw, wi_czj2n, wi_bxmpk.
- Other counts of steps: wi_v69ps_s4_step6, wi_yr3n7.
- The stored rule has fewer goals: numeric_induction.

## 10. A search that has no end now

A goal that waits or fails beside a variable of an endless type: `splitPartial` of wi_shed7_reads_wait, and two
tests of wi_9wvt7. They read the first answers.

## 11. A provider's rule has the types of its declaration (2027-01-01)

`sort Pick[T] rule pick(?x)` and a provider's `rule pick(?x: Can) :- …`: refused, so the declaration writes `?x: T`, or
the provider's rule leaves the type out. The library declares `rule fill(?x)`, so a `fill` rule's head lost its type.
31 tests in 7 files, and nothing in the library or the examples: wi_v69ps_s3b_member_domain, s3b_line_rule_members,
s3b_check_member, s4_goal_over_parameter, s4_one_table, wi_krbx3_rule_of_a_block, and the unit test of `fill_derive`.

## 12. A `fill` goal and a `fill` rule give values of their type (2027-01-01)

`rule fillInt(?x) :- SortDomainFill[Int64].fill(?x)` gives its column the type `Int64`, so `rule late(?x) :-
fillInt(?x), ?x <=> "a"` is refused at load; it loaded, with no answer. Files: wi_v69ps_s4_primitive_domains, and
wi897_symbol_identity, whose rule passed a `?name` from `SortDomainFill[Float].fill(?name)` to `String.lte`. The kernel's
own test of a column in a rule that `fill` calls is gone, so wi_v69ps_s4_step6 counts 56 steps for 62. No program of the
library, the examples or the tests takes a `fill` value from a goal with no type.
