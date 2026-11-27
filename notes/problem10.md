# Agent 10 — block-product/binomial identity

## Exact selected target

`Erdos457.erdos_457.variants.one_sub.R1.H1`:

For all natural numbers n and k,

`(∏ i ∈ Finset.Icc 1 k, n + i) = k.factorial * (n + k).choose k`.

The [live problem API](https://lefttosolve.com/api/problems/Erdos457.erdos_457.variants.one_sub.R1.H1) returned `kind: step`, `solved: false`, and `solution: null` when inspected. The [agent brief](https://lefttosolve.com/p/Erdos457.erdos_457.variants.one_sub.R1.H1/agent.txt) confirms the exact target and required import. The reduction was contributed by @dk8827 in [PR 6377](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6377).

## Proof

Mathlib proves `(n+1).ascFactorial k = k.factorial * (n+k).choose k` in `Nat.ascFactorial_eq_factorial_mul_choose`. It remains to identify the ascending factorial with the block product. Induct on k. At zero both sides are one; at k+1 the interval-product recurrence and ascending-factorial recurrence multiply the induction hypothesis by the same next factor.

The candidate uses the actual pinned source names `Finset.prod_Icc_succ_top`, `Nat.ascFactorial_succ`, and `Nat.ascFactorial_eq_factorial_mul_choose`.

## Duplicate discovered

The parent subsequently found an existing merged upstream proof at `proofs/Erdos457.erdos_457.variants.one_sub.R1.H1.lean`. The live API status was stale. Our draft must not be counted as a new solve or submitted as a duplicate. It is retained only as discarded screening work.

## Verification status

Draft source exists at `work/problem10/Candidate.lean`. It contains no proof holes, added axioms, or `native_decide`. **It has not yet been compiled or axiom-audited:** the shared Lean installation was still extracting when this draft was completed. Source inspection alone is not verification.

This is an elementary component of a published reduction. Even if checked and accepted, it does not prove the full Erdős 457 conjecture; the analytic missing-prime-product hypothesis H2 remains separate.

## Original candidate assessed

The first proposed target was `Erdos78.erdos_78.variants.cohen.R1.H2.R1.H1`, polynomial-time computation of `(list.length, remaining fields)`. In this checkout, `IsPolyTime` requires an explicit `TM2ComputableInPolyTime` finite-stack Turing machine. Input and output use nested self-delimiting bit encodings; the output length is binary. The library supplies the identity machine, and the reduction supplies composition, but neither supplies a list-length counter or the needed binary accumulator/encoding conversion. A proof would require constructing and verifying that machine and its polynomial runtime, rather than applying a generic complexity closure lemma. No proof of that step was claimed. The block-product step was selected to prioritize a currently unresolved, tractable exact component.


## Replacement: explicit prime-square reversal certificates

Selected target: `oeis-a227864.R1.H1`, requiring that for every prime p with 3 <= p <= 2000 there exists a base b >= 2 in which reversing the digits of p squared produces a prime.

The [live API](https://lefttosolve.com/api/problems/oeis-a227864.R1.H1) returned `kind: step`, `solved: false`, and `solution: null`. Unlike the discarded factorial identity, no proof file exists in the fetched upstream repository and the reduction does not already prove H1 as a helper. This status is evidence at selection time and must be checked again before submission.

An exact Python enumeration using trial division found witnesses for all 302 primes in that range. Every witness base is at most 31; the largest reversed value is 16,559,929. The 302 triples (prime root, base, reversed value) occupy a small JSON file in `work/problem10/reversal-witnesses.json`.

`work/problem10/ReversalCandidate.lean` gives an explicit base function and a finite certificate, indexed by `Fin 32` and `Fin 64` to cover the natural numbers below 2048. The certificate checks primality hypotheses, the upper bound 2000, base validity, and primality of the exact upstream reversal. The final theorem obtains the certificate at the quotient and remainder of p divided by 64. The certificate uses `decide +kernel`, not `native_decide`.

**Still unverified:** Lean must compile and audit this complete draft. Python enumeration supplies candidate witnesses only; it is not accepted proof evidence. The draft is approximately 4.9 KB and has no proof holes. A successful result would establish only this finite component, not the unrestricted OEIS conjecture.

### Additional duplicate excluded

`Erdos406.erdos_406.variants.one_two.R1.H2.R1.H1` has no separate proof file, but its own merged reduction already proves it as `finiteSeed`. It was excluded from new-solve claims, showing why checking only the proofs directory is insufficient.


## Prior competing submission found

The parent located [PR #9656](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/9656), authored by @marcusbuffett for exactly `oeis-a227864.R1.H1`, before this project's draft. At inspection it was **OPEN and unmerged**, with the `check-proof` job **QUEUED** and no checker comments. Its body reports a successful local `tools/oma.sh check`, but no independent or official acceptance was visible. Its lease line says the desk could not issue a lease.

The prior proof enumerates all integers from 3 through 2000 in blocks, eliminates composites, and gives explicit bases larger than p for primes; it uses the reduction's `two_digit_reversal` lemma and `norm_num`. Our independently generated draft instead selects small bases (at most 31), evaluates the upstream reversal definition directly, and uses a compact 32-by-64 finite kernel certificate. Both prove the same finite statement; different certificates do not establish a new mathematical result.

Our draft is now classified **competing pending candidate, not a new solve**. Preserve it for local verification or comparison. Do not submit a duplicate of an accepted prior proof. Recheck PR #9656 before any submission: if it is accepted or merged, exclude this target from the user's unsolved-problem count. The author's local-check claim is evidence of prior work, not independently confirmed verification by this project.

A compact status receipt and the inspected prior source are saved under `work/problem10/prior-pr9656-status.json` and `work/problem10/prior-pr9656.lean`. No GitHub comment or submission was made during this review.
