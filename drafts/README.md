# Unverified proof drafts

These source snapshots are research work in progress. **They are not verified results and do not count toward the goal of ten.**

- `Green5-Kedlaya.lean`: proposed proof of the published subgroup/product-free-set component `Green5.green_5.variants.kedlaya.R1.H2`. The current scratch version uses narrower imports for compiler repairs; the final submission must use the exact reduction import and target.
- `DisjointNPPairs-padding.lean`: proposed proof of the published polynomial-time padding component. Full compilation and the official axiom audit remain pending. Its initial static check found a forbidden constructor name, which also requires repair.

The mathematical source, prior-work checks, and limitations are in the corresponding files under `notes/`. These are components of classical results awaiting an exact formal proof at the site; neither file resolves the entire parent conjecture.

Original copyright and license notices are preserved in the source. In particular, reused padding-machine helpers retain their Apache-2.0 notice and attribution; the repository's general license does not replace those notices.

Only concise source snapshots are stored here. Shared Lean installations, dependency caches, and local build output stay outside Git.
