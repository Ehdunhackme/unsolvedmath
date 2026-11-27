# Agent 06: arithmetic step in the Ringel reduction

Target: `Arxiv.2001.02665.ringel_conjecture_large.R1.H3`.

Exact statement: for every natural number n, `(2*n+1)*n = Nat.choose (2*n+1) 2`.

The proof uses Mathlib's proved `Nat.choose_two_right`, simplifies `(2*n+1)-1` to `2*n`, rearranges the numerator to `2*((2*n+1)*n)`, and cancels the exact division by two. It covers n=0 without a separate positive-n assumption.

The candidate is saved under `work/problem06/Candidate.lean`. Its first import and theorem type match the published reduction in `reductions/Arxiv.2001.02665.ringel_conjecture_large.R1.lean` in the Left to Solve repository. It does not use any upstream open theorem.

Status: drafted, not yet compiled or axiom-audited. The shared Lean 4.33.1 toolchain and Mathlib cache were still being prepared when the candidate was written. A static source review is not kernel verification.

This is only the arithmetic H3 component of the published reduction. The existence of the required tree packing is the separate deep H1 input. No resolution of the whole Ringel conjecture is claimed.

No lease, external submission, or Git operation was performed by this agent; the parent coordinates those operations.
