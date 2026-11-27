# Problem 01 — Erdős 332

Status: draft formalization of an already-known sufficient condition; not compiled or kernel-checked. This result is excluded from the count of genuinely unresolved targets, even if Lean verification succeeds.

- Target: `Erdos332.erdos_332` in `FormalConjectures.ErdosProblems.«332»`.
- Pinned upstream: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Main candidate: `work/problem01/DensityCandidate.lean`.
- Simpler intermediate candidate: `work/problem01/ProgressionCandidate.lean`.
- Parent owns the lease and heartbeat. Neither candidate has been submitted.

The target is a value-answer problem asking for sufficient conditions on a set A of natural numbers so that D(A), the integer differences occurring infinitely often between members of A, has bounded gaps. The proposed condition is explicit and does not invoke the target, D(A), choice, or an infimum. A human must still decide whether the condition answers the site's original question; a verified classical sufficient-condition result must not be advertised as a new resolution of a broader open problem.

## Source attribution and eligibility

The Erdős problem page explicitly credits Prikry, Tijdeman, Stewart, and others for positive-density sufficient conditions. The primary paper is C. L. Stewart and R. Tijdeman, *On Infinite-Difference Sets*, Canadian Journal of Mathematics 31(5) (1979), 897–910, DOI [10.4153/CJM-1979-085-6](https://doi.org/10.4153/CJM-1979-085-6). See Theorems 1–2 and their finite-translate covering argument. An [author-hosted PDF](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/on_infinitedifference_sets.pdf) is available. The [Erdős 332 source page](https://www.erdosproblems.com/332) is explicit that positive density is already known to suffice.

Accordingly, this candidate is a formalization of a classical partial result, not a solution of an unresolved mathematical question. It must not be counted among the user's requested genuinely unresolved targets or represented as solving the entire Erdős 332 problem. Keep it as attributed, verified supporting work if compilation succeeds, then pivot to an eligible unresolved component.

## Main sufficient condition

There is an integer k > 0 such that arbitrarily large initial intervals satisfy

    n ≤ k · |A ∩ [0,n)|.

This is the discrete form of positive upper asymptotic density. The draft uses this counting formulation directly, avoiding any unproved real-analysis equivalence lemma.

## Complete mathematical argument

1. Call a finite set S of natural shifts independent when every difference s − t between distinct members lies outside D(A).
2. For each ordered pair s ≠ t from S, the set of pairs (b,a) in A × A with b − a = s − t is finite, by the definition of D(A). The union over the finitely many ordered pairs is finite. Consequently there is B such that, whenever a,b > B belong to A and s+a=t+b, one has s=t and then a=b.
3. Fix n. Write U=A∩[0,n) and T={a∈U : a>B}. Then |U| ≤ |T|+B+1. The map S×T → [0,n+max(S)), (s,a) ↦ s+a, is injective by step 2. Hence |S|·|T| ≤ n+max(S).
4. Set E=max(S)+|S|(B+1). At an initial segment supplied by the density condition, |S|·|U| ≤ n+E and n≤k|U|. If |S|≥k+1, these imply |U|≤E, hence n≤kE. Taking a dense segment with n≥kE+1 is a contradiction. Therefore every independent S has cardinality at most k.
5. The empty set is independent, so choose an independent S of maximum cardinality. The density condition implies A is infinite, so 0 belongs to D(A). Also D(A) is symmetric under negation, by swapping the ordered pairs witnessing a difference.
6. For every natural n there is s∈S with n−s∈D(A): otherwise n∉S (because 0∈D(A)), and adjoining n preserves independence by symmetry. This contradicts maximality.
7. Let M=max(S). For an integer z with z+M≥0, apply step 6 to n=z+M. The resulting n−s lies between z and z+M. If z+M<0, apply step 6 to n=−z and negate the resulting difference, obtaining z+s between z and z+M. Thus every interval [z,z+M+1) meets D(A), exactly the required bounded-gaps conclusion.

The main Lean draft implements these seven steps and the exact conditional answer skeleton `Erdos332.erdos_332.answer = OMA.answer → type_of% @Erdos332.erdos_332`. It contains no `sorry`, new axioms, or native-decision shortcut, but syntax, elaboration, and transitive axioms still require actual verification.

## Intermediate progression lemma

If there are q>0 and r with r+qj∈A for every natural j, every integer multiple of q belongs to D(A). Positive multiples are witnessed by the injective family `(r+q(j+t), r+qj)`; negative multiples follow by swapping coordinates. Integer division then gives the bounded-gaps conclusion. This simpler file is retained independently as a fallback lemma, not as a stronger answer.

## Screening evidence and limits

The assigned partition was indices i ≡ 0 mod 10 of the parent's unsolved catalogue snapshot. No previously solved target was intentionally selected. For the unrelated candidate OeisA108301, Python evaluated the digital sums of Fermat numbers for n=12 through 27; all were composite. Those computations are exploratory only and establish no universal statement.

## Next required work

Compile the main candidate in the shared Lean 4.33.1 environment; repair errors; run the official target/axiom checker. Then document the mathematical significance honestly and obtain the site's normal human review of the supplied sufficient condition. Do not mark the original question solved solely because this draft exists.

### Verification preparation update

The official static submission linter passed for `work/problem01/proofs/Erdos332.erdos_332.lean` with `ok: true` and no errors. It recognized the exact target and allowed answer-placeholder skip. `DensityCandidate.lean` remains the working source; the named proof copy must be refreshed after any repairs. `DensityAudit.lean` is a scratch-only audit file combining the candidate with a standard axiom report for the pure sufficient-condition theorem and the site's placeholder-aware audit for `OMA.solution`.

Compilation is waiting for the shared Mathlib cache and parent-built upstream module. The shared invocation is `wsl -d Ubuntu -- bash /mnt/d/lefttosolve/work/run-lean.sh /mnt/d/lefttosolve/unsolvedmath/work/problem01/DensityCandidate.lean`. No successful Lean check has yet occurred.


## Later eligible target: zeta-kernel finite packing

The exact published component `riemannZeta.distinct_prop_lt.R1.H2` passed the official checker on 2026-11-27T20:03:41.003939+00:00. The proof and full input-hash receipt are under `proofs/` and `receipts/zeta-packing-official/`. It counts as the third previously unresolved component formalization. It does not resolve the full zeta-zero conjecture. See the source file for the kernel packing argument and attribution.
