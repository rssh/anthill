## Attributes

- id: WI-20261226-TDE1D-anthill-prove-cannot-run-proof
- created: 2026-12-26T10:27:00Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:00Z

- acceptance: cargo-test

## Description

`anthill prove` CANNOT RUN `proof <operation>.ensures …` — it looks for a rule of that name and answers "not in KB", though the in-process pass proves these contracts. Found while writing the examples of the language site; measured at cc57dc977 with the debug CLI, `prove --no-cache`.

MEASURED:
  sort S
    operation same(x: Int64) -> Int64 ensures eq(result, x) = x
    proof same.ensures by derivation end
  end
`load` is clean. `prove`: "error: S.same.ensures: rule `S.same.ensures` not in KB". `by z3` on a contract of the same shape: "rule '….ensures' not found". `check` calls it "trusted axiom (pending — not yet discharged)" and then prints the same "not in KB" error. The message reads as a misspelt name.

WHY. `kb/proof_verify.rs` `verify_proofs` asks `contract_target` first and sends a contract to `discharge_contract_proof`. The CLI's `dispatch_derivation` goes straight to `discharge_by_derivation`, which knows rules only. docs/measurements/077-s4/contract-not.anthill already notes that `anthill prove` does not run a contract proof. The syntax is proposal 025's.

PROPOSED. The CLI sends a contract target to `discharge_contract_proof`, so the two passes answer alike. `by z3` on a contract is either supported or refused with a message that says it is a contract and what is supported.

TAKE CARE. WI-20261024-S2HQX: the in-process pass accepts some false `not …` postconditions. Wiring it to the CLI before that is fixed would print them as proved. To decide: wait for it, or refuse a postcondition with `not` until then.

RELATED. WI-20260830-2FP2K is about demanding the proof at load; this one is about running a proof somebody wrote.

ACCEPTANCE. `same.ensures` above proves from the command line; the same with body `7` does not, and the message is not "not in KB".

