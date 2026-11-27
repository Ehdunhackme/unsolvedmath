# Problem 01 — Kedlaya subgroup bound

Status: the complete generic action theorem and subgroup-bound specialization are kernel-checked. The repaired narrowed-import run exited 0 with `#print axioms OMA.Kedlaya.subgroup_bound` reporting only `[propext, Classical.choice, Quot.sound]`. The exact official import and `OMA.solution` wrapper are prepared but have not yet been checked. Competing PR 10606 excludes this result from the unclaimed-solve count.

Exact target: `Green5.green_5.variants.kedlaya.R1.H2`, published in merged reduction PR 9146. The target asks for an absolute positive constant b such that every finite group Q with proper subgroup H has a product-free set of size at least b |Q| / sqrt([Q:H]). It is an unresolved formal component of a classical theorem, not a new mathematical theorem or a resolution of the broader Green problem.

Source: K. S. Kedlaya, *Product-free subsets of groups, then and now*, [arXiv:0708.2295](https://arxiv.org/abs/0708.2295), Theorem 3.2. The proof below averages the base point of the action instead of the subset used in the paper.

Eligibility audit: the initial all-PR-title index (through 10464) had no matching exact proof; the only matching Kedlaya title was merged reduction PR 9146. A later live check by the parent found competing [PR 10606](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10606), created at 19:02:22 UTC, whose author reports an officially accepted local proof. This draft was developed independently, but must not be presented as a first solution. Exclude it from unclaimed-solve counts unless a further eligibility audit establishes otherwise. The merged reduction itself defines H1 and H2 and does not internally prove H2. The desk returned 404 for the newly merged component, so there is no active site lease or submission from this agent.

## Mathematical proof

Let G act transitively on a finite set X of size m >= 2. Every fiber {g : g x = y} has size |G|/m, by translating the fibers with a group element. Fix a k-element subset S of X and let E be the set of g such that g S is disjoint from S.

The complement of E is covered by the k^2 sets {g : g s = t}, for s,t in S. Consequently m |E-complement| <= k^2 |G|. If 2 k^2 <= m then 2 |E| >= |G|.

For each base point x in X define T_x = {g in E : g x belongs to S}. This set is product-free: if a,b belong to T_x, then b x belongs to S, while a sends every member of S outside S; hence ab x is outside S and ab does not belong to T_x.

For each g in E, precisely k base points x satisfy g x in S. Therefore sum_x |T_x| = k |E|. Some x satisfies m |T_x| >= k |E|, and hence 2 m |T_x| >= k |G|.

Take k = max(1, floor(floor(sqrt(m))/2)). Elementary integer estimates give 2 k^2 <= m and m <= 16 k^2 for every m >= 2. Thus sqrt(m) <= 4 k, and the last inequality implies |T_x| >= |G| / (8 sqrt(m)). Apply this to the left action on G/H to obtain the exact target with b = 1/8.

Checked core: `work/problem01/KedlayaCandidate.lean`, using narrow imports. Successful check log: `work/problem01/kedlaya-check-3.log`. The command was the shared `run-lean.sh` wrapper with `-M3000`; no parallel compiler ran. An earlier 2000 MB run exhausted interpreter memory, and the first 3000 MB run identified local normalization issues that were repaired.

Exact standalone target source: `work/problem01/proofs/Green5.green_5.variants.kedlaya.R1.H2.lean`. It imports only the required official reduction, retains the independently developed mathematical core, and proves `OMA.solution : OMA.R_Green5_green_5_variants_kedlaya_R1.H2` with b = 1/8. It contains no diagnostic commands, `sorry`, `axiom`, or `native_decide`. Its exact-import check and official axiom audit are still pending and must pass before calling this an officially verified target proof.
