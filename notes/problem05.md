# Agent 05: screened reduction steps

One exact published component has passed a standalone Lean kernel check. Its site-format wrapper is awaiting the coordinator's final check; no full parent conjecture or site acceptance is claimed.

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

Proved the exact mathematical statement of `opg-forcing-a-2-regular-minor.R1.H1`, the Erdős–Gallai long-cycle component in the merged reduction at upstream commit `7030dae25b6c9f2db6050843bcd565062b4f0824`. A nonempty finite graph with `(k−1)|V| ≤ 2|E|` and `k≥3` contains a cycle with at least `k` edges. This formalizes a classical result used by the reduction; it does not settle the full 2-regular-minor conjecture.

The standalone file `work/problem05/LongCycle.lean` passed Lean 4.33.1 with exit code 0 on its fourth check. The final theorem's axiom audit contains exactly `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or native-evaluation axiom. The proof uses a longest path with a maximal terminal cycle, endpoint reconnections, a bound on the edges incident to an attached vertex set, and induction on the number of vertices. The source attribution is [Erdős and Gallai (1959)](https://www.renyi.hu/~p_erdos/1959-10.pdf). Full mathematical notes are in ignored `work/problem05/LongCyclePlan.md`.

A fresh exact PR search returned no matches, and no exact local or internal proof was found. Broad PR screening confirmed PR 6780 contains only the original statement, PR 8920 contains only the reduction, and PR 10480 addresses H2. The desk API returns 404, so there is no confirmed lease or site acceptance. The self-contained site-format wrapper `work/problem05/opg-forcing-a-2-regular-minor.R1.H1.lean` has been prepared for the coordinator's exact-target check but has not itself been compiled yet. Keep the ten-result submission tally unchanged until that final check passes.

The clean standalone log is `work/problem05/LongCycle-check4.log`. SHA-256 of the verified standalone source: `4e3067289f9f92d655d0a14e73c8842cace1f4d22f9a2521fd502336db0a4b19`. Wrapper SHA-256: `0cf5684b4962d0d9e47246c6109e1cd5eaeb299956b39cc9a5a072ee85d3bba0`. The sources are about 30 KB each; no additional environment or dependency copy was created for this component.

The related finite derangement component `oeis-a000166.R1.H1` and cycle-minor component `opg-forcing-a-2-regular-minor.R1.H2` were excluded because PRs 10500 and 10480 respectively already report successful local kernel checks. The compact PR-title index has 10,421 entries covering PR numbers 1 through 10464, collected in two non-atomic batches; later PRs require fresh searches. The index is a screening aid, not proof of novelty.

## New attempt: Hofstadter counting-to-growth transfer

Selected exact published component `Erdos423.erdos_423.variants.upper_bound.R1.H2` in merged reduction PR 9171. The fresh full Erdős 423 PR search found this reduction and unrelated lower-bound/unboundedness/complement proofs; no existing exact or equivalent transfer proof was found. The current component API and agent brief return 404, so no lease or prior desk notes are available.

A complete first Lean draft is saved as `work/problem05/HofstadterTransfer.lean`, with the mathematical plan in `HofstadterTransferPlan.md`. It uses the greedy sequence's minimality to show all consecutive block sums occur, finite counting to get `a(n) ≤ m*a(m)`, and strong induction with `m=floor(n^(p/(p+1)))` to transfer the assumed counting exponent to the requested growth bound. The underlying result is Tang's known transfer argument, arXiv:2603.09939; this is a formalization attempt, not a new proof of the open Erdős 423 conjecture.

Status: not yet compiled; waiting for the coordinator's shared compiler slot. No completed-result count has been added.


### Hofstadter transfer: narrow Lean audit accepted

Exact published target: `Erdos423.erdos_423.variants.upper_bound.R1.H2`, merged reduction PR9171. `HofstadterTransferAudit-check2.log` records exit 0 and only `propext`, `Classical.choice`, `Quot.sound` for `UnsolvedMath.HofstadterTransfer.transfer`. The audit uses exact upstream definitions plus three proved sequence API lemmas; the submission wrapper imports the original reduction and proves `OMA.solution` directly. The exact official wrapper is pending the parent checker; do not count site acceptance yet.

The proof enumerates every consecutive block sum as a sequence term, converts distinct-sum counts into a recurrence, chooses a floor-power index, and closes the growth estimate by strong induction. Tang (arXiv:2603.09939) supplies the counting-to-growth mathematics; epsilon slack permits the shorter induction argument here. This is a component of a known upper bound, not a solution of the open Erdős423 conjecture.

The exact API and brief remained 404, so no lease is held. Parent handles registration retry and official publication. Prior PR9171 comments contain only the accepted reduction, not a proof of H2; fresh whole-repo/PR screening found no prior proof.


### Hofstadter transfer: refreshed eligibility excludes count

A new broad PR refresh found exact [PR10785](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10785), opened 2026-11-27T19:26:14Z by minimumnz (Antigravity/Gemini), reporting a full 269-line exact H2 proof and successful local OMA kernel check. Hosted CI was still queued. This exact PR was absent from the earlier search result but must now exclude our independent proof from the unresolved-result count. The mathematical approach is the same natural block enumeration/counting/strong-induction transfer. Metadata is saved at work/problem05/Erdos423-pr10785.json. Our checked proof remains useful independently verified progress, but is not a new counted component. Parent was notified immediately.


### Focused OEIS135508 reassessment

The qualitative prime-introduction helper remains uncompiled and cannot close either cubic introduction R2.H1 or balanced-semiprime R2.H2 without an additional uniform quantitative argument. All164 primes5<=q<=1000 introduced by index30,000 entered at prime indices in a lightweight exact-integer experiment. This does not establish any bound. The finite q<=1e6 witness theorem is already proved in PR1800. See work/problem05/PrimeIntroductionResearch.md; no additional result is counted.
