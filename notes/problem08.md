# Agent 08: radical-square divisibility for powerful numbers

Target: `Erdos936.erdos_936.variants.factorial_add_one.R1.H1`.

This is one published reduction step for the factorial-plus-one powerful-number problem. It does not settle the parent conjecture.

## Exact statement

For every positive natural number `c`, if `c` is powerful, then the square of the product of its distinct prime factors divides `c`.

## Proof

For each prime factor `p` of `c`, powerfulness gives `p^2 ∣ c`. Since `c` is nonzero, the prime-power divisibility characterization yields `2 ≤ c.factorization p`. Consequently `p^2` divides `p^(c.factorization p)`. Multiplying these divisibilities over the finite set of prime factors gives the desired result: the product on the right is exactly `c`, by unique factorization; the product on the left is the square of its radical.

The candidate uses only existing proved Mathlib results:

- `Nat.prime_of_mem_primeFactors`
- `Nat.Prime.pow_dvd_iff_le_factorization`
- `pow_dvd_pow`
- `Finset.prod_dvd_prod_of_dvd`
- `Finset.prod_pow`
- `Nat.prod_primeFactors_pow_factorization`

## Verification status

**Draft only; not yet Lean-compiled or axiom-audited.** The shared Lean toolchain was still installing when the draft was saved. Source contains no `sorry`, extra axioms, or `native_decide`. These source-level observations are not a substitute for compilation and the official checker.

Candidate: `work/problem08/Candidate.lean` (local scratch, excluded from Git until verified).

Parent coordinates live unresolved status, lease acquisition, official checking, and submission. No independent lease or submission was made by this agent.
