# Proof drafts awaiting the exact official check

These source snapshots are research work in progress. The long-cycle and padding exact wrappers have passed; their canonical verified files are under `proofs/`. Other drafts remain uncounted.

- `Green5-Kedlaya.lean`: the complete mathematical core of the subgroup/product-free-set bound passes Lean 4.33.1 with only `propext`, `Classical.choice`, and `Quot.sound`; see the source hash and scope in [the receipt](../receipts/kedlaya-core.json). The exact reduction import and official target wrapper remain pending. A [competing exact proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10606) was posted during our work, before our successful check. This independent formalization is excluded from the ten; no first-solve claim is made.
- `DisjointNPPairs-padding.lean`: proposed proof of the published polynomial-time padding component. The complete machine core passes Lean with only the permitted axioms. The exact imported target audit also passed; see `proofs/` and `receipts/padding-official/`.
- `Erdos-Gallai-long-cycle.lean`: the complete long-cycle theorem passes Lean with only the permitted axioms ([receipt](../receipts/long-cycle-core.json)). The exact published H1 wrapper has passed the official checker; see `proofs/` and `receipts/long-cycle-official/`. It counts as one component and does not solve the full minor conjecture.

The mathematical source, prior-work checks, and limitations are in the corresponding files under `notes/`. These are components of classical results awaiting an exact formal proof at the site; neither file resolves the entire parent conjecture.

Original copyright and license notices are preserved in the source. In particular, reused padding-machine helpers retain their Apache-2.0 notice and attribution; the repository's general license does not replace those notices.

Only concise source snapshots are stored here. Shared Lean installations, dependency caches, and local build output stay outside Git.
