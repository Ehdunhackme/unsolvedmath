# Agent 14: Erdős 1182, order-nine common-host bound

Target: `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H2`.

The published component specifies three triangle-free graphs on 17 vertices and asks that a connected common subgraph of their complement pullbacks on nine vertices have at most 27 edges. The proof under development gives the stronger bound without connectedness.

If a common subgraph has at least 28 edges, retain exactly 28. Map it into each of the three host complements. In each host, enumerate all nine-element vertex sets and all 28-edge subsets of the available induced edges. The two invariants used are the sum of cubed degrees and the sum of squared per-vertex triangle counts. Both are preserved by graph embeddings when the sums range over the image vertex set. Python enumeration finds no signature common to the three hosts. The candidate counts, including repeated labeled graphs from different vertex placements, are 2,955, 29,458, and 33,831. Distinct labeled graph counts are 2,764, 29,071, and 27,464.

`work/problem14/invariants.py` independently computes the invariants from the host masks in the published target. `invariants.json` records all spectra. `Structural.lean` contains the reusable invariant lemmas; `Proof.lean` contains the proposed certificates and complete transfer to the common-edge bound. These reuse agent12's verified `edge_subset_small`, `mapEdge_mem`, and `smallCliques_map` machinery. The optimized certificate computes each signature on the host complement with at most three edges removed, rather than testing adjacency in a new 28-edge list. `restricted_delete_adj`, `degreeCube_delete`, and `triangleMoment_delete` prove the two computations agree on the selected vertex set.

**Verification status:** `ProofParams.lean` passed Lean 4.33.1 with exit code 0 in 3.072 seconds. It contains every structural lemma, the complete common-subgraph argument, and a wrapper against a byte-copied exact published H2 statement. The three finite certificates remain explicit hypotheses in that test. `Submission.lean` replaces those hypotheses with three `decide +kernel` proofs and uses the original OMAReductions import with exact `OMA.solution`; root is sending this full file for hosted checking. The numerical certificate proofs have not yet passed, so this is not yet a counted solve. No heavy local numerical check was run by agent14.

The successful local command was:

```
wsl -d Ubuntu -u root -- bash /mnt/d/lefttosolve/work/with-memory-limit.sh bash /mnt/d/lefttosolve/work/run-lean.sh -M3000 /mnt/d/lefttosolve/unsolvedmath/work/problem14/ProofParams.lean
```

An initial concrete Fin9/Fin17 transfer proof caused expensive elaboration of finite adjacency decision instances. The solution was to prove `invariants_of_embedding` generically over abstract finite vertex types, then instantiate it in the concrete wrapper. This cut the complete parameterized verification to three seconds. Finset-to-Set casts in the delete-edge lemmas need an explicit inner `: Finset (Sym2 V)` ascription. The signature equality uses `dsimp only` to remove local graph lets before rewriting.

Source provenance and exact hashes:

- Repository source commit: `7030dae25b6c9f2db6050843bcd565062b4f0824`.
- Source file: `reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.lean`.
- Source Git blob: `c445529e8af178aed22292dfd08419b70f575efb`.
- Source SHA256: `C059BC2C11F830291C214B8E85D9DA3A6B1A27D5BB3EDA228F1C53F2F9B27635`.
- Submission SHA256: `8037B185F197672A04B482A580C3AF40CA4443B701943545BECF1FB580768D37`.
- Passing parameterized test SHA256: `327CC0F73FD15942CE78E2DFA3BF65C4B10070A4CD9887E8F487B438ED21A96E`.

`generate.py` rebuilds `Proof.lean`, `ProofParams.lean`, and `Submission.lean` from `Structural.lean` and `invariants.json`. No changes were committed or pushed by agent14.

Novelty audit: live GitHub search for 1182 returned no exact H2 proof. The nearest ancestor submissions are reductions #4963, #5999, and #8675, each accepted as a reduction, with no comments claiming a proof of this leaf. PR #8244 is an earlier unmerged reduction. Bodies/comments/reviews are saved in `work/problem14/erdos1182-prs.json` and `pr-*.json`. Exact problem `agent.txt` and `/api/problems/<id>` each returned HTTP404, so no desk notes were available. This audit does not itself establish acceptance or solve status.

Earlier screening did not yield a candidate. In particular Erdős207.R1.H2 appears false for large vector-space Steiner triple systems, but a disproof would not count toward the user's requested true unresolved component solves, so it was not pursued. OEIS153330.H1, OEIS110475.H2, and Erdős1210 reciprocal-sum H1 had prior proofs and were excluded.
