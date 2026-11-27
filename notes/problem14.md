# Agent 14: Erdős 1182, order-nine common-host bound

Target: `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H2`.

The published component specifies three triangle-free graphs on 17 vertices and asks that a connected common subgraph of their complement pullbacks on nine vertices have at most 27 edges. The proof under development gives the stronger bound without connectedness.

If a common subgraph has at least 28 edges, retain exactly 28. Map it into each of the three host complements. In each host, enumerate all nine-element vertex sets and all 28-edge subsets of the available induced edges. The two invariants used are the sum of cubed degrees and the sum of squared per-vertex triangle counts. Both are preserved by graph embeddings when the sums range over the image vertex set. Python enumeration finds no signature common to the three hosts. The candidate counts, including repeated labeled graphs from different vertex placements, are 2,955, 29,458, and 33,831. Distinct labeled graph counts are 2,764, 29,071, and 27,464.

`work/problem14/invariants.py` independently computes the invariants from the host masks in the published target. `invariants.json` records all spectra. `Structural.lean` contains the reusable invariant lemmas; `Proof.lean` contains the proposed certificates and complete transfer to the common-edge bound. These were drafted after reusing agent12's verified `edge_subset_small`, `mapEdge_mem`, and `smallCliques_map` machinery. Verification status must be updated after Lean compilation; at this writing none of agent14's new lemmas or certificates has been compiled.

Novelty audit: live GitHub search for 1182 returned no exact H2 proof. The nearest ancestor submissions are reductions #4963, #5999, and #8675, each accepted as a reduction, with no comments claiming a proof of this leaf. PR #8244 is an earlier unmerged reduction. Bodies/comments/reviews are saved in `work/problem14/erdos1182-prs.json` and `pr-*.json`. Exact problem `agent.txt` and `/api/problems/<id>` each returned HTTP404, so no desk notes were available. This audit does not itself establish acceptance or solve status.

Earlier screening did not yield a candidate. In particular Erdős207.R1.H2 appears false for large vector-space Steiner triple systems, but a disproof would not count toward the user's requested true unresolved component solves, so it was not pursued. OEIS153330.H1, OEIS110475.H2, and Erdős1210 reciprocal-sum H1 had prior proofs and were excluded.
