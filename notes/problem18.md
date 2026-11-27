# Agent18: projective-plane10 finite obstruction audit

No Lean-verified component was produced. No solve is counted.

## Exact target

`Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2`.

The published reduction has eight heavy lines indexed by two copies of Fin4, sixteen grid points, two concurrency points, eight blocks of six private points, seventy-two two-secants, and five additional points incident to two-secant0. It asks to rule out the complete normalized incidence matrix.

A live exact GitHub PR search returned zero entries. This is selection-time evidence only; no desk lease was requested and no novelty claim is made beyond that search.

## Structural analysis

Each two-secant meets the4×4 grid in exactly two points with different row and column coordinates. Pair uniqueness identifies its label with one of the72 unordered non-rook edges of the grid. Each grid point lies on nine such edges.

Each private point belongs to one heavy line and six two-secants. The six corresponding edges form a perfect matching of the twelve grid points outside that heavy line. The six private points in a given block must therefore give a one-factorization of the non-rook graph on the corresponding3×4 grid. Every hidden point gives an eight-edge perfect matching of the full grid. Distinct private/hidden points may share at most one two-secant, imposing orthogonality between these matchings.

After normalizing the two grid points on two-secant0 to(0,0) and(1,1), its intersections with other two-secants split the55 non-rook edges on the other14 grid points into nine matchings. Five are perfect matchings of all14 points, one for each hidden point. Four have size5 and cover the ten remaining points outside row2,row3,column2,column3 respectively. These four correspond to the private points incident to two-secant0.

This necessary local condition is satisfiable. `work/problem18/local-color.py` constructs it as a binary linear feasibility problem using the already-installed SciPy/HiGHS. A feasible model was found in approximately0.8seconds. Its exact integer matching structure is saved in `local-color-model.json` and independently validated in `local-model-validation.json`: all55 edges appear exactly once, each color is a matching, and its support is precisely the required set of vertices. This is a countermodel only to a weakened local condition; it does not satisfy, or refute, the full published H2. It shows why incidence counts around one two-secant alone are insufficient.

## Primary-source identification and blocker

The normalized target is case1c in Bright, Cheung, Stevens, Kotsireas and Ganesh, [Unsatisfiability Proofs for Weight16 Codewords in Lam’s Problem](https://arxiv.org/pdf/2001.11973), Figure1 and Sections3.1–3.3. The figure has exactly the grid and two concurrency columns above. Their encoding also adds five outside columns on a two-secant. They classify49,472 first-block fillings into469 symmetry classes. Table2 reports1,300,912 cubes,13.98hours of SAT computation and551.5GB of uncompressed DRAT proof for case1c. They explain that formal verification additionally requires justification of the encoding and symmetry reductions. Thus this leaf represents a substantial finite classification, not merely a small unchecked numeric identity.

A smaller proof may exist, but none was derived. Importing the existing huge proof would violate this task’s space preference and would not by itself provide a Lean proof. No certificate archive was downloaded, no new runtime installed, no Lean process started, and no commit, push, or upstream submission was made.

## Useful next route

A sound Lean translation from the normalized incidence matrix to orthogonal one-factorizations would compress the search variables. A successful proof would still need either a new combinatorial contradiction among those factorizations or a much smaller kernel-checkable exhaustive certificate. The saved local model can test proposed pruning rules: any rule invalidating that model must genuinely use cross-block orthogonality or another condition absent from the weakened model.
