# Agent 05: Havel–Hakimi residue length bound

Target: `Arxiv.2507.17780.tx_graffiti_conjecture_1.R1.H1.R1.H2`, an unresolved component step of a published reduction, not the entire graph conjecture.

Exact statement: for every finite list `s` of natural numbers, `SimpleGraph.residueAux s ≤ s.length`.

The site response saved by the coordinator reported `solved: false` and no existing solution at selection time. [Target page](https://lefttosolve.com/p/Arxiv.2507.17780.tx_graffiti_conjecture_1.R1.H1.R1.H2). The reduction was contributed by lucasfreund2-cmd in [PR 4874](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/4874).

## Argument

Use strong induction on the list length. The empty list has residue zero. If the first element is zero, the definition returns exactly the full list length. Otherwise the residue is that of the Havel–Hakimi step. The upstream proved lemma `havelHakimiStep_length_cons` shows that this step has length exactly one smaller. Apply the induction hypothesis and the inequality `length(rest) ≤ length(rest) + 1`.

This argument works for arbitrary lists, without assuming they are graphical or sorted. It uses only the residue definition, its proved length lemma, and elementary induction/arithmetic.

## Verification status

A complete candidate without `sorry` is saved in `work/problem05/Candidate.lean`. **Not yet compiled or axiom-audited**: the shared Lean toolchain was still being installed when this draft was written. No submission or solved claim has been made. The coordinator must run the official checker and fix any elaboration errors before promoting it to the proofs directory.
