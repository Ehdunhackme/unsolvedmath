# Problem 01 — Kedlaya subgroup bound

Status: complete mathematical proof and Lean draft; first checker run was stopped after a missing import was identified statically. The import is fixed. Waiting for the shared dependency build before restarting verification. No kernel-verified claim yet.

Exact target: `Green5.green_5.variants.kedlaya.R1.H2`, published in merged reduction PR 9146. The target asks for an absolute positive constant b such that every finite group Q with proper subgroup H has a product-free set of size at least b |Q| / sqrt([Q:H]). It is an unresolved formal component of a classical theorem, not a new mathematical theorem or a resolution of the broader Green problem.

Source: K. S. Kedlaya, *Product-free subsets of groups, then and now*, [arXiv:0708.2295](https://arxiv.org/abs/0708.2295), Theorem 3.2. The proof below averages the base point of the action instead of the subset used in the paper.

Eligibility audit: exact H2 has no matching proof or PR title in the current all-PR-title index (through 10464); the only matching Kedlaya title was the merged reduction PR 9146. The merged reduction defines H1 and H2 and proves their implication; it does not prove H2. The desk currently returns 404 for this newly merged component, so there is no active site lease. The parent authorized local proof preparation and will handle registration/submission later.

## Mathematical proof

Let G act transitively on a finite set X of size m >= 2. Every fiber {g : g x = y} has size |G|/m, by translating the fibers with a group element. Fix a k-element subset S of X and let E be the set of g such that g S is disjoint from S.

The complement of E is covered by the k^2 sets {g : g s = t}, for s,t in S. Consequently m |E-complement| <= k^2 |G|. If 2 k^2 <= m then 2 |E| >= |G|.

For each base point x in X define T_x = {g in E : g x belongs to S}. This set is product-free: if a,b belong to T_x, then b x belongs to S, while a sends every member of S outside S; hence ab x is outside S and ab does not belong to T_x.

For each g in E, precisely k base points x satisfy g x in S. Therefore sum_x |T_x| = k |E|. Some x satisfies m |T_x| >= k |E|, and hence 2 m |T_x| >= k |G|.

Take k = max(1, floor(floor(sqrt(m))/2)). Elementary integer estimates give 2 k^2 <= m and m <= 16 k^2 for every m >= 2. Thus sqrt(m) <= 4 k, and the last inequality implies |T_x| >= |G| / (8 sqrt(m)). Apply this to the left action on G/H to obtain the exact target with b = 1/8.

Draft: `work/problem01/KedlayaCandidate.lean`. It imports Mathlib plus the existing FormalConjectures combinatorics definitions and contains the general action theorem and subgroup specialization. The exact reduction import/wrapper and axiom audit will be added after the shared build is available.
