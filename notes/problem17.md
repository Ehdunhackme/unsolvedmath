# Agent 17: certificates for the Erdős 1 nine-element bound

Target: `Erdos1.erdos_1.variants.least_N_9.R2.H1`.

**Status: no complete proof and no countable result.** Work continues on certificate verification. New files are confined to `work/problem17`; agent 11's sources are unchanged. No installs, commits, pushes, leases, or additional agents.

## Mathematical target and attribution

Any nine-element subset of `[1,151]` satisfying the published maximum, square-sum and sum hypotheses must have two distinct subsets with the same sum. Prior PR 9920 by physbuzz supplies interval-growth bounds, and agent 11 supplied moment pruning and a sound search theorem. Their native complete search covers all 286 branches with maximum 148–151; it is not a kernel certificate.

The valid maximum lower bounds for remaining cardinalities 0–9 are `[0,1,2,4,7,13,23,43,78,148]`. Only the branch with largest two values 148 and 100 has been kernel checked locally by the existing search route.

## Native pruning experiments

The following were exploratory native computations, with no new Lean proof of their pruning rules:

- A lower bound on all remaining subset-sum gaps, using the selected signed-difference set.
- A compatibility graph on prospective coefficients: two coefficients cannot coexist if their sum or difference is a selected signed difference. Greedy incompatible classes yield cardinality and square-sum bounds.
- The published equal-cardinality span bounds from Borwein–Mossinghoff (2003), Section 3.1 and Algorithm 4: `p(1..9) = 0,1,2,4,7,13,22,40,73`. These numerical span bounds themselves need Lean certification before use.
- Scaled interval-growth bounds and coloring bounds on intervals of possible remaining subset sums.

Weighted coloring cuts maximum-148 rank-2 calls from 233,499,068 to 54,541,466. Native time drops from 55.656 to 41.277 seconds. The later span and packing variants give little additional reduction; full interval packing takes 258 seconds for the same maximum and still has 53.4 million rank-2 calls. This remains too large for the current direct kernel search.

Primary source: https://www.researchgate.net/publication/220576238_Newman_polynomials_with_prescribed_vanishing_and_integer_sets_with_distinct_subset_sums (author-uploaded paper).

## SAT experiments

The existing Lean runtime includes CaDiCaL at `/var/tmp/lefttosolve-runtime/lean/bin/cadical`; no solver was installed. `encode_sat.py` is an exploratory custom binary encoding. A known nine-element set at maximum 161 satisfies every circuit clause except the upper-bound-151 clause. This is a native sanity check, not a formal encoding proof.

- Whole target: UNKNOWN after 120 s. Incomplete 39.2 MB LRAT and DIMACS were removed with hashes retained in `sat-run-receipt.json`.
- Fixed largest values 151 and 150: UNKNOWN after 600.04 s, 597.31 CPU s, 84.33 MB peak RSS; no proof was requested. Small log and reproducible DIMACS retained.
- Fixed largest values 148 and 100: custom encoding UNSAT in 8.69 s without proof. Raw LRAT 17.0 MB; dependency closure 6.7 MB. Original raw proof removed with a hash receipt.
- Lean core BV encoding of 148/100: 265,741 variables, 796,997 clauses, 14.5 MB DIMACS; UNSAT in 20.01 CPU s without proof. Proof run: 21.36 CPU s, 53.75 wall s, 199.73 MB RSS; raw LRAT 22.85 MB. Dependency closure has 46,198 pure RUP additions, 3.08 MB; renumbered closure is 2.88 MB.

The core native LRAT checker validates both the original proof and the renumbered trimmed proof. **Trimming must renumber clause IDs and hints** because Lean's compact checker appends clauses and ignores explicit IDs. The unrenumbered trimmed stream fails that checker.

`CoreCheck.lean` proves the generic core soundness bridge with exactly `propext`, `Classical.choice`, and `Quot.sound`, and reports native checking only. It does not prove the closed certificate in the kernel.

## Concrete obstacles in the core route

1. `Mathlib.Tactic` does not expose the core BV/LRAT APIs transitively. The official import gate permits only the designated first module followed by Mathlib imports.
2. Lean's `mixHash` is opaque (`Init/Prelude.lean`), and the core BV bitblaster/AIG caches use it. Even kernel reduction of the CNF clause count gets stuck. Raising time or memory does not resolve this opacity.
3. A proof connecting the chosen explicit circuit to the exact mathematical statement is still required.

The native core result therefore cannot be counted or submitted as a finished theorem.

## Transparent checker

`PlainRUP.lean` contains an independently written transparent RUP checker and its soundness theorem, using only Mathlib imports. All recursion is structural. `PlainRUP.checkProof_sound` was Lean verified and audits to exactly the allowed three axioms. A small contradictory-CNF example passes `decide +kernel`.

For a real certificate test, `encode_rup_data.py` extracts only the 42,725 initial clauses used by the core proof and consistently renames its 30,160 variables and all clause references. It emits 46,198 additions as packed natural-number data in `RUPData.lean` (~4.8 MB). The first validation load timed out at 60 s before a result. The declarations have now been split to reduce elaboration cost; a retry is pending. This is still a SAT checker experiment, not a proof of H1 or of its mathematical encoding.

All bulky raw proofs have reproducibility/hash receipts; the current retained artifacts are below 40 MB. The parent controls the shared Lean compiler slot and final publication.
