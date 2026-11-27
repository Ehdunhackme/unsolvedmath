# Proof drafts awaiting the exact official check

These source snapshots are research work in progress. **None has passed the exact official target check, and none counts toward the goal of ten.**

- `Green5-Kedlaya.lean`: the complete mathematical core of the subgroup/product-free-set bound passes Lean 4.33.1 with only `propext`, `Classical.choice`, and `Quot.sound`; see the source hash and scope in [the receipt](../receipts/kedlaya-core.json). The exact reduction import and official target wrapper remain pending. A [competing exact proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10606) was posted during our work, before our successful check. This independent formalization is excluded from the ten; no first-solve claim is made.
- `DisjointNPPairs-padding.lean`: proposed proof of the published polynomial-time padding component. Full compilation and the official axiom audit remain pending. Its latest development version passes the official static gate and is undergoing Lean repair; this snapshot may lag those edits.
- `Erdos-Gallai-long-cycle.lean`: the complete long-cycle theorem passes Lean with only the permitted axioms ([receipt](../receipts/long-cycle-core.json)). The official check against the exact published H1 wrapper is running. This is a formalization of a classical component; it does not solve the full minor conjecture and is not counted until that check passes.

The mathematical source, prior-work checks, and limitations are in the corresponding files under `notes/`. These are components of classical results awaiting an exact formal proof at the site; neither file resolves the entire parent conjecture.

Original copyright and license notices are preserved in the source. In particular, reused padding-machine helpers retain their Apache-2.0 notice and attribution; the repository's general license does not replace those notices.

Only concise source snapshots are stored here. Shared Lean installations, dependency caches, and local build output stay outside Git.
