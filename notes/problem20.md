# Agent20: Erdős151 Ramsey upper-bound assessment

No new Lean-verified component was obtained. The exact published target is `Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R1.H1.R1.H2`, stating `8 ≤ Erdos151.H 28`. Since H is the supremum of guaranteed independent-set sizes in triangle-free graphs, this is precisely the full upper bound R(3,8) ≤28. It is not just a routine consequence of R(3,7) ≤23.

## Prior-work audit

The pinned repository contains the published target definition but no proof of this exact component. Live searches found [PR10388](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10388) and [PR11008](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/11008), which are reductions, not completed proofs. Exact source snapshots and hashes are retained in `work/problem20/assessment.json`. These are prior work attributed to ply-math, not this project's contribution.

PR10388 at a74e49afa3189ff569bcab3dfc7e7d936ea572d0 splits the proof into the R(3,7) input, a minimum-degree5 branch, and a degrees6–7 branch. PR11008 at bf57a05159802530e32a1ee0a671e8f304bce97c further reduces the smaller R(3,7) input. The repository already contains a full independent formal proof of R(3,7), so rewrapping that input would not count as a newly solved mathematical component under this task's exclusions.

The related `RamseyNumbers.ramsey_number_three_eight.R1` reduction and its H1 proof likewise leave the full 27-vertex extension obstruction as H2. The source theorem in FormalConjectures is an upstream placeholder and cannot be used as proof.

## Concrete computational obstacle

[McKay and Zhang,1992](https://users.cecs.anu.edu.au/~bdm/papers/McKayRamsey_R38.pdf), pp103–104, establish the upper bound by exhaustive extensions. The degree5 case extends191 triangle-free22-vertex graphs without independent7-sets. The7-regular branch requires a restricted20-vertex49-edge classification containing2,820,645 nonisomorphic graphs, obtained from almost695million generated graphs. Degree bounds alone do not settle the target.

[Li,Duggan,Bright,Ganesh,2025](https://arxiv.org/html/2502.06055v1), §8.2, report41 cubes and5.8GiB of combined certificates for the equivalent R(8,3) computation, with8hours wall time on24CPUs. Their §8.4 uses DRAT-trim plus separately checked symmetry-permutation clauses. The paper explicitly distinguishes these exhaustive-search certificates from a fully formal proof of the Ramsey statement: the encoding and all surrounding arguments are not formalized in a proof assistant. Simply replaying those external checkers would not meet this project's Lean/axiom requirement.

The missing work is therefore a compact classification/extension certificate together with a Lean proof of its exhaustive coverage and the graph-to-certificate encoding. No short direct contradiction or compact certificate was found in this assessment. A RAM-bounded stream of an existing certificate could reduce temporary disk usage, but would not supply the missing formal soundness proof or make the total computation small.

No large certificate, software, or cache was downloaded. No Lean compiler was run; no candidate proof, axiom acceptance, external submission, commit, or push is claimed. Only two small prior reduction sources, this note, and the assessment JSON were saved on D:.
