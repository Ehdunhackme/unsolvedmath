# Native discovery receipts for Erdős 1182 H3

These are **native research results, not Lean proofs**. They do not add to the verified-result count. The exact published component is `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3`.

The [family receipt](native-family-receipt.json) records the selected hosts for sizes 11 and 12, their provenance, exact row encodings, and hashes of the local native-search inputs and programs. The [size-10 receipt](native-receipt-n10.json) records the earlier search. The families were found after the C5 and circulant invariant screens described in [the research note](../../notes/problem12-h3.md); the selected additional hosts alone are not asserted sufficient. Some paths in these historical receipts refer to ignored local scratch files. These compact receipts preserve evidence and provenance, rather than constitute a standalone reproducible proof package.

The [size-12 orbit census](colored-orbit-census-n12.json) measures a possible route to smaller certificates. The 34 eligible C5 part allocations reduce to eight forms under rotation and reflection. For each form, the native program builds deletion graphs one edge at a time, identifying graphs only after an exact color-preserving bijection test. Vertices in the same original part with equal neighborhoods outside each other are interchangeable; generating only one edge between each pair of these twin classes reduces the number of extension checks.

Across all eight allocation forms, this gives 13,639 final colored representatives and 83,336 extension checks. Every layer's representative count agrees with the version without twin pruning. For the hardest allocation, the final count is 10,329 and the extension count drops from 154,661 to 66,882. These counts are evidence about computation size. Lean must still verify the orbit coverage, graph transport, and final obstructions before they can establish the component.

Only small JSON receipts are retained here. Compiled programs, solver traces, downloaded front-end code, and dependency caches are excluded from Git.
