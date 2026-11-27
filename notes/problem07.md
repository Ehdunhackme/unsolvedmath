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

## Duplicate discovered before submission

The upstream proof repository already contains a merged proof of this exact step at `proofs/Erdos366.erdos_366.variants.weaker.R2.H2.lean`. The initial live solved-status snapshot was incomplete for reduction steps. This draft is therefore excluded from new-result counts and must not be submitted as a new solve. Agent 07 is selecting a replacement from the catalogue filtered against actual merged proof files.

## Replacement screening

- `Erdos727.erdos_727.variants.k_2.R1.H1` initially appeared absent in the checkout, but GitHub PR [8687](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8687) is already merged. Excluded; no candidate proof was written.
- `Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H3` has an already accepted pending proof in [PR 4793](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/4793). Excluded from new work.
- Replacement selected: `DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2.H2`. The live API reported `solved: false` and `solution: null`; no exact proof file or matching PR was found. The brief and API receipt are saved in the ignored work directory. A lease was not confirmed because the desk returned HTTP 500 to the parent.

## Replacement target and remaining obligation

For fixed binary program `code` and natural-coefficient polynomials p and q, construct in polynomial time the string

`delimit code ++ delimit x ++ replicate (p.eval x.length) true ++ [false] ++ replicate (q.eval x.length) true`.

An auxiliary candidate `work/problem07/PaddingSizeLemma.lean` proves the raw and canonically encoded output lengths are polynomial in the input word length. **It is uncompiled, and it does not prove the target.** A polynomial output size is a necessary resource bound, not a computation-time certificate.

The missing obligation is an explicit finite TM2 transducer with a polynomial running-time bound: decode the canonical input-list encoding, copy/delimit the input, evaluate p and q on the unary length using fixed-degree loops, append the unary bounds, and emit the canonical output encoding. The pinned library supplies identity but does not expose enough ready-made list/unary-polynomial transducers to finish by a short lemma application.

The existing merged proof of the parent complete-pair theorem includes roughly 11,000 lines of Cook–Levin infrastructure, including unary arithmetic, polynomial Horner evaluation, bit encoders, and composition. Adapting and checking an appropriately attributed subset is a possible next route. The parent theorem already being proved does not automatically provide this separate padding-transducer statement.

No new solve, formal reduction, or submission is claimed by agent 07.

## Padding transducer draft and attribution

The complete first candidate is now saved as `work/problem07/PaddingCandidate.lean`. It contains the exact `OMA.solution` declaration, but it is **not kernel checked**. A helper-only compilation attempt stopped before elaboration because the cache had not yet supplied `Batteries.olean`.

Reusable infrastructure was found in the already merged [PR 7436](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7436), authored by `stevenczp`, for the parent complete-disjoint-pair theorem. Its Cook–Levin construction credits Meta Platforms, Joshua Tan, Adam Kiezun, Metamate, and the Formal Conjectures Authors. The candidate preserves the source attribution and Apache 2.0 license. It extracts unary-counter transfer, multiplication, polynomial Horner evaluation, exact execution traces, and stack embeddings. The parent proof builds SAT encodings and does not contain this exact padding-transducer theorem; it is not counted as our work.

The new construction reads canonical Boolean-list triples, stores the input in reverse, and counts its length in unary. Two embedded Horner programs compute q(n) and p(n), while a frame lemma preserves the stored input. The machine emits the two unary suffixes in reverse construction order, restores the input while delimiting it, prepends the fixed code, empties all working stacks, and halts. The exact running-time formula is `3*n + hornT(coeffs q,n,0) + hornT(coeffs p,n,0) + q(n) + p(n) + 9`, which the candidate represents by a natural-coefficient polynomial.

The smallest new bridge is `lift_run`: it transfers an existing counter-machine execution to the full machine while preserving the input and saved-input stacks. This bridge and all phase/composition lemmas are drafted. Remaining work is Lean elaboration repair, final kernel checking, and a transitive axiom audit. There is still no confirmed lease, submission, or verified new result.

## Lease update

The parent confirmed an active lead lease for the exact padding target; its receipt is saved at D:\lefttosolve\work\lease-problem07.json. The proof remains uncompiled, and no solve is claimed. A repeat exact-title GitHub PR search returned no existing pull request for this target.

## First Lean elaboration pass

After the shared Mathlib cache completed, a helper-only Lean 4.33.1 check (`-M 2500`) reached elaboration. It reported one error: `TM2Program.Run.zero` was out of scope in the extracted Horner proof. Restored the original `open MetaMathlibExt` in that namespace. The helper file still needs a successful rerun; an erroring pass is not a verified proof.

The exact-target build remains pending. The shared `FormalConjecturesUtil` build encountered an operating-system allocation failure while launching Lean, and the helper process has exited to release its memory. The parent coordinates a serial retry. No candidate proof has yet passed a complete kernel check or axiom audit.

## Full-import diagnostics and static gate

The first complete check against the exact compiled reduction reached the new machine definitions and reported an automatic `Fintype` enumeration failure for `Counter`, a reserved-word collision on `stacks`, and consequent parsing/type-instance errors. The independent official static gate also rejected the label name `prefix`.

The canonical candidate now uses an explicit five-element counter enumeration, `sview` for the stack map, `pre` for the label, and a reducible alphabet family (`abbrev Gamma`). Record layout and the module documentation were also repaired. The unmodified official staged lint subsequently returned `ok: true` and `errors: []`, recognizing the exact H2 target and `OMA.solution`. This is a static pass only; the repaired proof has not yet passed Lean. The checker classifies the parent as a known result, so any eventual success is a newly formalized component, not a new resolution of an open parent conjecture.

`CorePaddingCheck.lean` is an ignored development copy with narrow imports of the actual pinned complexity/encoding definitions. It omits only the final reduction alias and adds an axiom print; it is intended to shorten repair iterations. Final acceptance must still check `PaddingCandidate.lean` against the exact reduction and official axiom gate.
