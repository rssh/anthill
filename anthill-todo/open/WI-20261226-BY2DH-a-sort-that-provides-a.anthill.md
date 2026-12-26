## Attributes

- id: WI-20261226-BY2DH-a-sort-that-provides-a
- created: 2026-12-26T10:27:45Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:45Z

- acceptance: cargo-test

## Description

A SORT THAT `provides` A SPECIFICATION OWES NOTHING FOR THE SPECIFICATION'S RULES — an implementation that breaks a stated law loads, and neither `prove` nor `check` mentions it. Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED:
  sort Bank
    sort Account = ?
    operation balance(account: Account) -> Int64
    operation withdraw(account: Account, amount: Int64) -> Account
    rule solvent(account: Account) :- balance(account) >= 0
    rule stays_solvent: solvent(withdraw(?a, ?m)) :- solvent(?a)
  end
  sort BadBank
    provides Bank[Account = Acc]
    operation balance(account: Acc) -> Int64 = account.cents
    operation withdraw(account: Acc, amount: Int64) -> Acc = Acc(cents: account.cents - amount)
  end
`load` is clean, `prove` says "no proof obligations found", `check` has nothing about it. A missing operation IS refused, and so is a weaker `ensures`.

KNOWN, IN PART. `eq_refl` is documented as dormant (eq.anthill; WI-644, WI-658), WI-1109 calls law discharge "a separate arc", and docs/proposals/library/001-map.md item 13 waits on "the same machinery". No open ticket for that machinery was found; this is meant to be it.

THE SMALL FIRST STEP: SAY IT. `check` lists, for each `provides`, the rules of the specification that nothing proves at that carrier, as it lists trusted axioms. No program is refused, and the gap stops being silent.

TO DECIDE, before any more:
1. Which rules are laws. `solvent` defines a predicate; `stays_solvent` claims something. Both are written `rule … :- …`. A claim may need its own mark.
2. How an implementation says "this is my proof of Bank.stays_solvent". On the site `BasicBank` proves a rule of its own, and nothing connects the two.
3. Whether a law with no proof is a warning, an error, or an error under `--require-proofs`.

SIZE. Beyond the first step it is a language change and wants a proposal.

ACCEPTANCE of the first step: `check` names `Bank.stays_solvent` as unproved for `BadBank`; `--require-proofs` makes it an error.

