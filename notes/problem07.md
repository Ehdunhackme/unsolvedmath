# Agent 07 — polynomial-time padding transducer

Target: `DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2.H2`.

The complete polynomial-time theorem passed Lean 4.33.1 locally with the pinned repository's actual encoding and complexity definitions. The successful development check used narrow imports, exited 0, and reported exactly `[propext, Classical.choice, Quot.sound]` for `OMA.Padding.padding_polytime`. There was no `sorryAx`. The exact `OMA.solution` wrapper also passed the unmodified hosted official checker in run 46058550203, with verdict accepted and only the same three standard axioms. No upstream merge is claimed here.

This is a newly formalized component. The parent complete-disjoint-pair theorem was already proved in PR 7436 and is classified as a known result by the official checker. This work must not be described as a new resolution of an open parent conjecture.

## Exact statement

For any fixed binary program `code` and natural-coefficient polynomials `p` and `q`, the function

```lean
fun x : List Bool => delimit code ++ delimit x ++
  List.replicate (p.eval x.length) true ++ [false] ++
  List.replicate (q.eval x.length) true
```

is polynomial-time computable under the catalogue's canonical bit encodings and finite TM2 machine definition.

## Verified construction

The machine reads the canonical Boolean-list triples, saves the input in reverse, and counts its length in unary. Embedded Horner programs compute `q(n)` and then `p(n)` while a proved frame lemma preserves the saved input. It emits the unary suffixes and separators, restores the input while delimiting it, prepends the fixed program code, empties every work stack, resets its finite control state, and halts with the exact canonical output encoding.

The exact running-time formula is

```text
3*n + hornT(coeffs q,n,0) + hornT(coeffs p,n,0) + q(n) + p(n) + 9.
```

The proof represents this formula by a natural-coefficient polynomial and uses monotonicity to bound it by a polynomial in the canonically encoded input length. It proves computation time and the full halting configuration, not merely output size.

## Sources, checks, and hashes

Canonical exact-target candidate: `work/problem07/PaddingCandidate.lean` (about 76 KB, no `#print` command).

Canonical SHA256:
`9e33314cd14025388c7a4e90912811d42393c05701b5a3d18a2b71bf04387410`

Successful narrow check: `work/problem07/CorePaddingCheck.lean`; log: `work/problem07/core-check-6.log`.

Checked narrow-source SHA256:
`2ab5d15f68a1f9b6c1d755cc9e5e43f02b48c08eb237b7a0fe0e789130f3532c`

The official staged static gate previously returned `ok: true`, `errors: []`, and recognized the exact H2 target, required import, and `OMA.solution`. The hosted compile and transitive axiom audit passed: [run 46058550203](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46058550203). The accepted published source uses LF line endings and has SHA256 `eb5a69726e1d8f4becc2b9c318173c17870954ecfb4f4c08eb8cfb5f751d4c28`; its contents equal the canonical source after CRLF-to-LF normalization. The verdict and pinned-input receipt are retained in `work/problem07/hosted-padding-receipt`. Parent publication commit: `f43556f`. The parent coordinates lease maintenance and upstream submission.

The selected exact step was absent from merged proof files and matching pull requests when screened, and the live API reported `solved: false` and `solution: null`. A later active lead lease was confirmed; its local receipt is `D:\lefttosolve\work\lease-problem07.json`. Status must be checked again before submission.

## Attribution

The generic execution traces, unary counter arithmetic, Horner evaluator, and stack embeddings were extracted from the already merged [PR 7436](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7436), authored by `stevenczp`. That construction credits Meta Platforms, Joshua Tan, Adam Kiezun, Metamate, and the Formal Conjectures Authors. The source's original copyright notices and complete Apache 2.0 license are preserved in the candidate.

The parent proof constructs SAT encodings. It does not contain this exact padding-transducer theorem. The new work is the specific finite machine, the framed integration of its polynomial evaluators, its input/output phases, and the final complexity proof.

## Duplicate screening retained for audit

- The first cube-full-product target `Erdos366.erdos_366.variants.weaker.R2.H2` already had a merged proof; its draft was excluded.
- The factorial-cancellation target `Erdos727.erdos_727.variants.k_2.R1.H1` was already merged in [PR 8687](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8687); excluded.
- The polynomial-time pairing target had an accepted pending proof in [PR 4793](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/4793); excluded.
- A possible future list-length target from Erdos78 was found already merged in [PR 5079](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5079); no new solve was claimed.

Development reused the single shared toolchain and cache. No extra installation, clone, or external submission was made by this agent.
