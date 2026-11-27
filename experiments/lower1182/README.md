# Lower-bound helper proofs

These are Lean-verified reusable lemmas, not completed published targets. They do not increase the verified-result count.

- `VerifiedSaturatedProfiles.lean` proves the soundness of an embedding certificate tree with symmetry and degree pruning, and proves that an arbitrary labeling admits a maximal canonical score. The source includes the axiom audit commands; the receipt records its exact hash.
- `LowerLargeIndependent.lean` proves the exact seven- and eight-vertex complement embedding when a triangle-free host has an independent set of size one below the target order.

A competing complete lower-bound candidate appeared as upstream PR13482 before our complete source was public. Its exact audit passed in run46079013555, so that target is excluded from the count; these helpers remain useful separately.
