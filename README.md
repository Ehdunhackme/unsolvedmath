# Unsolved mathematics: Lean proof attempts

Work on currently unresolved targets from [Left to Solve](https://lefttosolve.com), requested by Ehdunhackme.

The goal is ten genuinely unresolved exact targets with complete Lean proofs and axiom audits. The owner explicitly allows unresolved published component lemmas to count, provided they are labelled clearly. Ten distinct subagents have been created and are reused in batches as targets change. A problem may already be known mathematically while still awaiting a Lean formalization; that is recorded separately from a genuinely open conjecture.

## Current status

**2/10 exact published component targets are Lean-verified.** No full original open conjecture is claimed solved. Site acceptance is tracked separately; it is currently zero because registration/submission endpoints are unavailable.

| Verified component | What was proved | Evidence |
|---|---|---|
| Long-cycle bound, `opg-forcing-a-2-regular-minor.R1.H1` | A finite nonempty graph with `2 * |E| >= (k - 1) * |V|`, `k >= 3`, contains a cycle of length at least `k`. This formalizes the classical Erdős–Gallai theorem. | [Exact proof](proofs/opg-forcing-a-2-regular-minor.R1.H1.lean), [official checker verdict](receipts/long-cycle-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46058051743) |
| Polynomial-time padding, `DisjointNPPairs...R2.H2` | A complete finite Turing machine computes the published encoding with any two natural-coefficient polynomial unary paddings. | [Exact proof](proofs/DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2.H2.lean), [official verdict](receipts/padding-official/verdict.json), [run](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46058550203) |

The zeta triple-packing core passes Lean and its exact-target audit is running. The independent Erdős423 transfer proof also passes the exact checker ([receipt](receipts/hofstadter-independent-official/verdict.json)), but an earlier exact proof claim (PR10785) was found, so it is conservatively excluded from the ten pending an audit of that claim. An independent Kedlaya proof core also passes Lean but is excluded because a prior exact proof submission predates its verification.

Thirteen distinct subagents have been created so far. The owner requested twenty; this session permits three active subagents at once, so further assignments run in batches. See [results.json](results.json), [progress.json](progress.json), and [notes](notes) for precise status and prior-work exclusions.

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
