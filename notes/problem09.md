# Agent 09: elementary totient bound

Target: `Erdos977.erdos_977.variants.stewart.R1.H3`, namely

`∀ n : ℕ, 1 ≤ n → n ≤ n.totient * (Nat.log 2 n + 1)`.

Status: complete mathematical argument and Lean candidate drafted; **not compiled or axiom-audited**. This is an elementary component of the Stewart reduction, not a proof of Stewart's full bound or of the parent conjecture.

## Site status caveat

The reduction is present in the cloned `open-math-agents` repository and the step ID was absent from the solved snapshot. However, on 28 November 2026 MYT both the live brief and problem API returned not found for this exact step. Its registration/lease eligibility must be resolved before any site submission or claim that it is a currently listed open step. No lease was acquired by this agent.

## Argument

For any finite set S of distinct integers at least two,

`product(S) ≤ (|S| + 1) * product(p - 1 for p in S)`.

Induct by adjoining the largest element a. The smaller set lies in [2,a), so its size k satisfies k+2≤a. This gives a(k+1)≤(k+2)(a-1), completing the product induction.

Apply this to the distinct prime factors of n. Euler's product identity in Mathlib gives

`phi(n) * product(p) = n * product(p - 1)`.

The second product is positive, so cancel it to obtain n≤phi(n)(omega(n)+1). Finally 2^omega(n)≤product(p)≤n, hence omega(n)≤floor(log_2(n)).

The candidate uses checked source names `Nat.totient_mul_prod_primeFactors`, `Nat.prod_primeFactors_dvd`, `Finset.induction_on_max`, and `Nat.le_log_of_pow_le`. Source inspection is not a substitute for compilation. The draft contains no `sorry`, new axioms, or `native_decide`.

Candidate: `work/problem09/Candidate.lean` (ignored working file until verified).
