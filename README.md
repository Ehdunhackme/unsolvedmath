# Unsolved mathematics: Lean proof attempts

Work on currently unresolved targets from [Left to Solve](https://lefttosolve.com), requested by Ehdunhackme.

The goal is ten genuinely unresolved exact targets with complete Lean proofs and axiom audits. The owner explicitly allows unresolved published component lemmas to count, provided they are labelled clearly. A problem may already be known mathematically while still awaiting a Lean formalization; that is recorded separately from a genuinely open conjecture.

## Current status

**8/10 exact component targets are Lean-verified.** No full original open conjecture is claimed solved. The padding component has been [merged and credited upstream](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12832). Two eligible shorter-proof replacements are in review: [long-cycle PR17260](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17260), reducing the site's normalized length by79.42%, and [zeta PR12872](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12872), reducing it by13.80%. Existing first-solve credit is preserved.

The order10 and low-density order11/12 components depend on verified public reductions whose upstream merge is pending. [Order-split PR14217](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14217) passes the upstream checker, but its child targets are not registered yet. The ten-proof search is paused; the current publication task prepares eight companion formalization papers with the requested author label **GPT-6 Astra**.

| Verified component | What was proved | Evidence |
|---|---|---|
| Long-cycle bound, `opg-forcing-a-2-regular-minor.R1.H1` | A finite nonempty graph with `2 * |E| >= (k - 1) * |V|`, `k >= 3`, contains a cycle of length at least `k`. This formalizes the classical Erdős–Gallai theorem. | [Exact proof](proofs/opg-forcing-a-2-regular-minor.R1.H1.lean), [official checker verdict](receipts/long-cycle-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46058051743) |
| Polynomial-time padding, `DisjointNPPairs...R2.H2` | A complete finite Turing machine computes the published encoding with any two natural-coefficient polynomial unary paddings. | [Exact proof](proofs/DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2.H2.lean), [official verdict](receipts/padding-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46058550203) |
| Finite zeta-kernel packing, `riemannZeta.distinct_prop_lt.R1.H2` | A sufficiently large finite real set in the stated interval admits linearly many units of positive kernel energy from disjoint bounded-diameter triples. | [Exact proof](proofs/riemannZeta.distinct_prop_lt.R1.H2.lean), [official verdict](receipts/zeta-packing-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46060247767) |
| Eight-vertex graph upper bound, `Erdos1182...R1.H2.R1.H2.R1.H1` | Every common complement pullback of the specified two fifteen-vertex triangle-free hosts has at most 20 edges. | [Exact proof](proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H1.lean), [official verdict](receipts/erdos1182-h1-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46076051287) |
| Nine-vertex graph upper bound, `Erdos1182...R1.H2.R1.H2.R1.H2` | The exact nine-vertex upper-bound component for the specified host graphs. | [Exact proof](proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H2.lean), [official verdict](receipts/erdos1182-h2-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46076206844) |
| Ten-vertex graph upper bound, `Erdos1182...R1.H3.R1.H1` | Every connected common complement pullback of the three specified nineteen-vertex triangle-free hosts has at most 33 edges. The exact order-split reduction is public as PR14217 and awaits upstream merge. | [Exact proof](proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H1.lean), [official verdict](receipts/order10-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46085249145) |
| Twelve-vertex low-density case, `Erdos1182...R1.H3.R1.H3.R1.H1` | A single 23-vertex triangle-free host forces at most 49 common edges whenever the fixed balanced-C5 base has at most 51 edges. Other density cases remain unresolved. | [Exact proof](proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean), [official verdict](receipts/low12-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46086146172) |
| Eleven-vertex low-density case, `Erdos1182...R1.H3.R1.H2.R1.H1` | A single 21-vertex triangle-free host forces at most 41 common edges when the fixed balanced-C5 base has at most 45 edges. Other density cases remain unresolved. | [Exact proof](proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.lean), [official verdict](receipts/low11-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46086842345) |

Later equivalent long-cycle and zeta component proofs are now merged upstream. Our public exact checker passes predate those competing commits and pull requests; see the [chronology and scope review](receipts/result-eligibility-review/review.md). We claim independent formalizations and make no first-solver claim.

Our complete eight- and nine-vertex candidates were public before the later independent PR12188 and PR12433. Both current optimized sources are verified. PR12188 and PR12433 are now merged upstream. We make no first-solver claim; upstream registration and acceptance are recorded separately.

The independent Erdős423 transfer proof also passes the exact checker ([receipt](receipts/hofstadter-independent-official/verdict.json)), but an earlier exact proof (PR10785) also passed our audit ([prior-proof receipt](receipts/prior-423-official/verdict.json)), so it is excluded from the ten. An independent Kedlaya core is likewise excluded: the earlier exact proof passed the same audit ([receipt](receipts/prior-kedlaya-official/verdict.json)).

The independent Erdős692 divisor-density proof also passed the exact kernel and axiom audit ([receipt](receipts/erdos692-independent-official/verdict.json)). A competing submission appeared while it was in development and was also verified ([prior-proof receipt](receipts/prior-692-official/verdict.json)); our proof is retained with attribution and excluded from the ten.

The lower seven/eight-vertex graph target is also excluded: the earlier complete PR13482 passed the [exact audit](receipts/prior-lower1182-h2-official/verdict.json). Our [verified generic helpers](experiments/lower1182) remain available separately. The remaining upper-bound target has an exact verified split into its natural order-10, order-11, and order-12 components ([PR14217](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14217), [audit](receipts/upper1182-order-split-official/verdict.json)); the reduction itself is not counted.

The complete OEIS A234360 candidate exceeded the official 30-minute limit and is [unverified](receipts/oeis234360-full-timeout/verdict.json). Its local arithmetic samples do not count as a full result.

Twenty distinct subagents have been launched in batches. This session permits three active subagents at once. The current workers are improving graph certificates and proving the symmetry arguments needed to compress them; all share one local Lean installation on D:. [Native graph-search receipts](experiments/erdos1182-h3) are retained separately from verified proofs. See [results.json](results.json), [progress.json](progress.json), and [notes](notes) for precise status and prior-work exclusions.

## What counts as a result

- The exact upstream target must compile under the pinned Lean and Mathlib versions.
- The site's official checker must accept the file and audit its transitive axioms.
- Permitted axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorry`, `admit`, extra axioms, or `native_decide` in a completed proof.
- Partial lemmas, reductions, counterexamples to mistranslated statements, local acceptance, and site acceptance are reported explicitly and separately.

## Reproducibility and storage

- Lean: `leanprover/lean4:v4.33.1`.
- Formal Conjectures commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Local project: `D:\lefttosolve\unsolvedmath`.
- Tool wrappers and source checkout: sibling directories under `D:\lefttosolve`.
- Shared runtime: `/var/tmp/lefttosolve-runtime` inside the existing Ubuntu disk at `D:\WSL\Ubuntu\ext4.vhdx`, keeping runtime storage on D:.

Only source files, concise mathematical notes, and verification receipts belong in Git. Toolchains, caches, downloaded archives, and scratch files are excluded. All agents share one dependency installation.

Proofs are credited to their actual authors. Reused results and prior contributions will be cited; a pending proof by another contributor is not a new solve by this project.

The manually dispatched [exact-target workflow](.github/workflows/verify-lean.yml) runs the unmodified site checker against pinned sources on a GitHub runner. It publishes compact verdicts and input hashes for seven days, without storing toolchains or build caches in this repository. Files in [candidates](candidates) remain uncounted until the exact audit succeeds.

The exact-target workflow also accepts optional compiler worker-count and memory limits. These resource-only flags are recorded in every input manifest and diagnostic receipt. They do not change the proof, kernel, axiom rules, or official checker timeout. Live compiler logs, heartbeat messages, and resource telemetry help diagnose interrupted hosted runners.
