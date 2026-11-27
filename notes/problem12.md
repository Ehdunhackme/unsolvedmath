# Problem 12: Erdős 1182, eight-vertex finite obstruction

Status: complete structural proof and exact-target correspondence verified with the two finite certificates as hypotheses. Full Solution.lean delivered to root for hosted kernel/audit verification. Do not count as solved until that full check passes.

Target: `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H1`.

Published source: `reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.lean`, definition H1, merged PR https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8675 . The exact target says that every common graph pulled back from the complements of two specified 15-vertex hosts along injections of eight vertices has at most 20 edges when connected. Our proof does not need the connectivity hypothesis.

Novelty audit: live GitHub all-state PR query for 1182 and full body/comments of merged PR 8675 and open predecessor PR 8244 saved under work/problem12/prior-pr*.json. PR 8675 supplies a reduction with this H1 still assumed; its accepted checker result is for the reduction, not this child proof. No exact or equivalent child proof found in these records or existing PR title indexes. The exact child desk endpoint returned 404 (recent reduction not indexed). This is a published unresolved Lean component, not a claim to new mathematical knowledge: the parent cites Brandt, Brinkmann and Harmuth (1998), Table 2.

Method: choose a 21-edge subgraph of any hypothetical common graph with more than 20 edges. Mapping to either host preserves clique counts. Enumerate every eight-vertex subset S and every deletion of |E(S)|−21 edges in its induced complement. The simpler sufficient invariant is four-clique count alone: the first host permits {11,14,17}, while the second host permits {4,5,6,7,8,9,10,12}. The spectra are disjoint. Python discovery independently enumerated 705 and 15160 candidates respectively. The final claim will rely on Lean kernel checking, not the Python census.

Files:
- Structural.lean: verified generic structural lemmas (exit 0, Lean 4.33.1, Mathlib 0df444a).
- Proof.lean: full draft, including finite kernel certificates and contradiction.
- Certificates.lean: isolated certificate definitions.
- invariants.py: exploratory census.

No commits, push, lease claims, or submission performed.

Final work: FastParams.lean passed exit0 in2.8seconds after moving map transport to abstract vertex types. Solution.lean contains the exact official import and OMA.solution wrapper, scoped numeric options, and optimized checks that count cliques after deleting at most three edges. Canonical SHA256: ee8649e051478203f843c26a5d8be4e384c56b6fa0d4a137ea5465d8153a0e28. See work/problem12/verification.txt.
