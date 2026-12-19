#!/usr/bin/env bash
# A rule of a `where` block whose head is a variable, at a sort with a type parameter: its answer
# is checked against the column's type `Box[T]` with `T` unknown, and comes back conditional
# (`residual: apply_domain(…, Box[T = ?_], …)`). The same rule with the value in its head, or at a
# sort with no type parameter, answers plainly. `line`: the sort's own rule, taken by a `provides`
# line, answers plainly called by name (`direct`) and conditionally through the spec (`q`).
# `with-condition`: a `SortDomain[T]` condition on the provision does not help today. `generic`:
# through a generic rule's requirement, the same. `no-domain`: `Hidden` has no domain
# (`no-domain-sd`: asking for it is refused at load), yet `Box[T = Hidden].pick` answers plainly by
# name; through the spec, conditionally. `typed-head`: a head variable typed at `Box[T = Hidden]`,
# a type with no domain, loads; `q` answers what its body binds, `t` generates nothing. `thread`:
# what a call passes with `T` is chosen where it fixes `T`, the domain or the type itself, and a
# sort's rule in between hands it on. `unknown-t`: a rule's own `T` is filled by each call, and
# handed on by a rule that does not know it either; `unknown-t-bare`: a call that fixes nothing is
# refused at load. `line-inferred`, `line-typed` and their `-cond` forms: the sort's own `pick`,
# its column's type inferred (`Box[T = ?]`, a variable of the rule's own, which even a bracket does
# not fix: `direct` is refused) or written `?x: Box[T]` (`Box`'s `T`: `direct` answers), with and
# without `:- SortDomain[T = T]` on the provision; through the spec (`q`, `typedCaller`) every one
# is conditional today. `op-with`: an operation whose type parameter `X` is rigid holds `X`'s
# domain by `requires SortDomain[T = X]` and hands it to a typed rule; `op-without`: refused at load.
# `line-own-param`: `pick[U](?x: Box[T = U])`, a type parameter of `pick`'s own, written; it
# behaves as `line-inferred-cond` does, whose inferred `?` is such a parameter.
# `cond-body-fixed`, `written-plain-fixed`: the block forms written as the refusals of 2026-12-19
# advise, `?x: Box[T]` and `:- SortDomain[T = T]`.
# "Today" above is `before.txt`, run on ec6afc62f. `after.txt` is the tree of 2026-12-19 that reads
# a typed column's domain from the provision's condition and refuses, at load, a column the call
# through the spec cannot fill (docs/design/077-s3b-check-member.md, "A rule member's domain,
# through the spec"). `goal-*`: the domain a GOAL of the member needs at `Box`'s `T`, which the
# rule takes with no line written — through a bracket (`goal-param`), or a written `SortDomain[T =
# T]` goal; `goal-sd-built*`: a written `SortDomain[T = Option[T = T]]`, whose domain the rule takes
# whole, with the condition at `T` alone and with one at `Option[T = T]` beside it;
# `sortreq-*`: `SortDomain[T = T]` in `Box`'s sort-level `requires`, with no condition on the
# provision, on a line and in a block (all added 2026-12-19, after `after.txt` was first
# recorded; both files were recorded again, whole, on ec6afc62f and on the final tree).
# Each program's queries `q`, `t` and `direct`. Usage, from the repo root:
#   docs/measurements/077-s3b/open-column-type/run.sh [ANTHILL_BINARY]
set -u
A=${1:-rustland/target/debug/anthill}
D=$(dirname "$0")
for n in cond-body cond-body-named cond-body-eqfirst cond-head cond-body-not cond-head-not plain-body plain-head no-param \
         written-plain with-condition generic line no-domain no-domain-sd typed-head thread unknown-t unknown-t-bare \
         line-inferred line-inferred-cond line-typed line-typed-cond op-with op-without line-own-param \
         cond-body-fixed written-plain-fixed goal-param goal-param-nocond goal-sd-nocond goal-sd-built \
         goal-sd-built-cond sortreq-line sortreq-block; do
  echo "== $n"
  grep "rule pick(\|rule pick\[U\](\|rule t(\|provides Pick\[T = Box\|rule picks\|rule direct\|rule q(?x) :- SortDomain\|rule q(?x: Box\|operation countAt\|rule el(" "$D/$n.anthill" | sed 's/^ */    /'
  for q in q t direct colourBoxes hiddenBoxes viaMidColour viaMidHidden viaColour viaMid typedCaller nColours nLetters; do
    grep -q "^  rule $q(" "$D/$n.anthill" || continue
    echo "-- $q(?x)"
    timeout 300 "$A" query -p "$D/$n.anthill" -i "lv.*" "$q(?x)" 2>&1 | grep -v '^✓\|^loaded' | cut -c1-240 | sed 's/^/    /'
  done
done
