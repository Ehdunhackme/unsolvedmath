# Agent 07: products of cubes, fourth powers, and fifth powers

Target: `Erdos366.erdos_366.variants.weaker.R2.H2`.

Exact claim: for positive natural numbers a, b, c, the integer a^3 b^4 c^5 is 3-full: every prime factor p divides it to at least the third power.

Status: complete candidate proof written; **not compiled or axiom-audited yet**. Shared Lean installation was still in progress when this draft was completed. There is no claim of a verified solution.

Candidate: `work/problem07/CubeFullCandidate.lean`.

## Argument

A prime p dividing a^3 b^4 c^5 divides one of a, b, or c by primality and the prime-divides-power lemma. In the three cases, p^3 divides a^3, b^4, or c^5 respectively. That factor divides the full product. This proves the exact reduction hypothesis; positivity is not needed for this implication under the repository's definition of `Nat.Full`.

The candidate uses the existing proved lemmas `Nat.mem_primeFactors`, `Nat.Prime.dvd_mul`, `Nat.Prime.dvd_of_dvd_pow`, `pow_dvd_pow_of_dvd`, `pow_dvd_pow_of_dvd_of_le`, and divisibility of a product. Their declarations were inspected in the pinned sources. The candidate contains no proof holes, new axioms, or `native_decide`.

## Scope

This is one component of the reduction authored by the contributors to Left to Solve. Proving it does **not** prove the existence of consecutive 3-full integers, which remains the difficult part of Erdős 366.

Sources:
- https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker.R2.H2
- https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/reductions/Erdos366.erdos_366.variants.weaker.R2.lean
- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Data/Nat/Full.lean

Next check: compile against the actual reduction module, then run the official checker and inspect transitive axioms. The parent coordinates the lease and submission.
