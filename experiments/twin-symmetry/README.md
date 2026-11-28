# Ordered embeddings for interchangeable vertices

This generic helper passed a complete Lean kernel and axiom audit. It does not count as a solved problem.

Among the finitely many graph embeddings, maximize the integer sum `sum i, i * f(i)`. If swapping two source vertices preserves adjacency and their images are reversed, that swap strictly increases the sum. Consequently an embedding can be chosen with images in increasing order within every interchangeable class. This justifies symmetry pruning in a separate finite embedding search; the pruned search still needs its own completeness proof and numerical certificates.

The source contains the score identity and the complete existence proof. The logs and source hash are preserved alongside it.
