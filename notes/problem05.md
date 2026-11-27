# Agent 05: screened reduction steps

No new unresolved problem has been solved by this agent.

## Havel–Hakimi residue length bound

Initially selected `Arxiv.2507.17780.tx_graffiti_conjecture_1.R1.H1.R1.H2`, with exact statement `∀ s : List ℕ, SimpleGraph.residueAux s ≤ s.length`. The API reported `solved: false`.

An independent 29-line candidate was drafted using strong induction on list length and the upstream proved `havelHakimiStep_length_cons`. The coordinator then found an already merged proof of this exact step in the upstream repository. The draft is excluded from new results and will not be submitted. It was not compiled.

## LCM plateau before a prime power

Screened `Erdos317.erdos_317.variants.claim2.R1.H1`, whose argument chooses the next prime power and observes that the interval LCM remains constant until it. No proof was drafted.

The API still reported `solved: false`, but its `solution` field was non-null, and the agent brief stated that NoahPuckett-IO had already solved it in [PR 8396](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8396). Excluded.

## Smooth-part extraction for Erdős 535

Screened `Erdos535.erdos_535.R1.H2`. The elementary argument partitions each positive integer into its primes below y and primes at least y. Small-prime exponent vectors have at most (L+1)^y possibilities. The large-prime part has at most K prime factors because N < y^(K+1). A largest fiber of the pair (small-prime part, number of remaining prime factors) supplies the desired subset.

The live API reported `solved: false` and `solution: null`, with no local proof file. However, direct GitHub check/comment inspection established that both [PR 3314](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3314) and [PR 4841](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/4841) were already **accepted by the Lean checker** and awaited human review. Excluded from new work; no code from either PR was copied.

## Other duplicate evidence

`Erdos536.erdos_536.R1.H2` has no separate proof file, but its own reduction already contains the complete theorem `roth_bound : H2`, using Mathlib's Roth theorem. It is also unsuitable as a new result.

## Selection lesson

Before substantial proof work, check all four sources: local proof files, the API `solution` object, the agent brief, and prior pull-request checker comments. The boolean `solved` field alone is insufficient. Also inspect the reduction for internally proved hypotheses.

All drafts, API responses, and brief snapshots are retained only in the ignored `work/problem05` directory. No submission or new-solve claim has been made.

## Additional screening

- `Erdos366.erdos_366.variants.weaker.R1.H1` asks for a consecutive cube-full pair below 100001. An independent exact Python check found none. The coordinator then found the exact nonexistence theorem `no_small_pair` already proved inside the later R2 reduction. Excluded; neither a new result nor a refutation of the parent conjecture.
- `BusyBeaver.BB_4.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2` is also already proved inside `BusyBeaver.BB_4.R2.H2.R1.lean` (`not_halt_sp0`, line 207).
- `Green3.green_3.R1.H2.R1.H2.R2.H1` has prior PR 9310 with a successful Lean check. Excluded.
- `Arxiv.0805.3777.isGenericRank_of_le_critical.R2.H4` has prior PR 7157 explicitly accepted by the Lean checker. Excluded.
- `OeisA255916.conjecture_2.R1.H2` has no exact prior PR hit or local proof and live `solved: false`, `solution: null`. It asks for an obstruction for each of eight polygonal pairs. Exact Python integer-bitset enumeration found representations for every n from 0 through 1,000,000 for all eight pairs. This is exploratory evidence only, not a Lean proof, and supplies no witness for the requested lemma. Compact evidence is in ignored `work/problem05/polygonal-search.json`.

## Active substantive attempt: cubic prime introduction

Selected `OeisA135508.conjecture.R2.H1`: every prime q ≥ 5 divides x(q³), where x(1)=1 and x(n)=2x(n−1)+lcm(x(n−1),n). Live API reported `solved: false`, `solution: null`, and zero active agents. No exact GitHub PR hit, prior brief notes, or same-result internal proof was found.

The recurrence factors as x(n)=x(n−1)*(2+n/gcd(x(n−1),n)). Exact prime-valuation simulation through n=500000 found every prime q≤1000 introduced. This remains exploratory computation, not a Lean proof and not a proof of the universal cubic bound.

A substantive qualitative helper is drafted in `work/problem05/PrimeIntroduction.lean`. It proves that every prime q≥5 divides x(n) for all sufficiently large n. The argument is:

1. Three divides x(n) for n≥4, by the known divisibility chain.
2. At a prime p≥7 with p≡2 (mod 3), the published recurrence lemmas and the factor three show p is absent from x(p−1). Consequently x(p)=x(p−1)*(p+2).
3. Dirichlet's theorem supplies a prime p simultaneously satisfying p≡−2 (mod q) and p≡2 (mod 3). Hence q divides x(p), and divisibility persists thereafter.

The missing quantitative ingredient is a suitable prime witness by q³, or a different argument controlling the recurrence's introduction time. Qualitative Dirichlet does not give this bound. A related coefficient-one LCM recurrence is connected to strong Linnik bounds in [Ruiz-Cabello, arXiv:1504.05041](https://arxiv.org/abs/1504.05041); that paper is context, not a proof for this coefficient-two recurrence.

A standalone audit with exact upstream recurrence definitions and existing R2 helper proofs inlined is saved as `work/problem05/PrimeIntroductionAudit.lean`. The first compile attempts stopped before elaboration because the shared dependency cache lacked `Batteries/Util/ProofWanted.olean`. **The helper is not yet Lean-verified and does not close the published H1 target.** It must not be counted among the requested ten completed site results.

Additional exact targets excluded after checker inspection: `OeisA2426.conjecture.R1.H1` has merged PR 1620; `OeisA189286.conjecture_3.R1.H1` has checker-accepted PR 4960, and the repository already contains a proof of its entire parent conjecture; `Erdos288.erdos_288.variants.k_intervals.R1.H1` has checker-accepted PR 2724. None is a new solve.

The qualitative helper has been extended to every prime power q^k for prime q≥5, using Dirichlet modulo 3q^k. This is one partial result toward the same component, not multiple solved site questions. The latest attempted audit still stopped before elaboration because `Batteries/Recycling/RBTree/Basic.olean` was absent from the shared cache.

## Active graph component

Committed to `opg-forcing-a-2-regular-minor.R1.H1`, the Erdős–Gallai long-cycle component in the merged reduction at upstream commit `7030dae25b6c9f2db6050843bcd565062b4f0824`. A fresh exact PR search returned no matches, and no exact local or internal proof was found. The desk API returns 404, so this is local work without a confirmed lease. The mathematical construction and source attribution are recorded in ignored `work/problem05/LongCyclePlan.md`; auxiliary Lean work is in `LongCycle.lean`. The shared compiler remains coordinated by the parent agent. This target is not yet proved or counted.

The related finite derangement component `oeis-a000166.R1.H1` and cycle-minor component `opg-forcing-a-2-regular-minor.R1.H2` were excluded because PRs 10500 and 10480 respectively already report successful local kernel checks. The compact PR-title index has 10,421 entries covering PR numbers 1 through 10464, collected in two non-atomic batches; later PRs require fresh searches. The index is a screening aid, not proof of novelty.
