# Unsolved mathematics: Lean proof attempts

Work on currently unresolved targets from [Left to Solve](https://lefttosolve.com), requested by Ehdunhackme.

The goal is ten genuinely unresolved exact targets with complete Lean proofs and axiom audits. The owner explicitly allows unresolved published component lemmas to count, provided they are labelled clearly. Ten distinct subagents have been created and are reused in batches as targets change. A problem may already be known mathematically while still awaiting a Lean formalization; that is recorded separately from a genuinely open conjecture.

## Current status

Ten distinct subagents have been created in batches. Proof drafts, finite searches, and shared environment setup are in progress; see [progress.json](progress.json) and [notes](notes). **No new problem has yet been verified as solved by this project.**

The independent Kedlaya product-free-set core now passes Lean with the permitted axioms ([receipt](receipts/kedlaya-core.json)). Its exact official wrapper is still pending, and a competing proof was posted before our successful check, so it does not count toward the ten. The long-cycle mathematical core also passes Lean with the permitted axioms; its exact-target audit is pending. The padding component is in final compiler repair.

Three proof agents can run concurrently in this session. Ten agent assignments will be processed in batches. Candidate selection excludes problems reported solved by the site's live status, and checks prior attempts before committing substantial work.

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
