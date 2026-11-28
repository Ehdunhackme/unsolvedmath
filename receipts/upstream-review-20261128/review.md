# Upstream submission and review, 28 November 2026

Eight exact component proofs are accepted by the retained pinned checker and axiom audit. One is merged upstream. Two eligible shorter replacements are submitted. Three proof submissions depend on prerequisite reductions; their single-file branches are pushed and ready. Two independent proofs are retained with attribution because equivalent upstream proofs already exist and ours are longer. The ten-proof research goal remains paused.

This is a submission and evidence review, not journal peer review. See [status-snapshot.json](status-snapshot.json) for the time and actual GitHub states recorded at publication.

| Component | Outcome and next dependency |
|---|---|
| Polynomial padding | [PR12832](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12832) merged at 2026-11-28 01:06:30 UTC. |
| Long cycle | [PR17260](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17260) submitted as a shorter-proof replacement. New upstream check queued at publication. |
| Finite kernel packing | Existing [PR12872](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12872) rebased as a shorter-proof replacement. New upstream check queued at publication. Earlier checker success did not imply merge; the actual PR remains open. |
| Eight-vertex bound | Equivalent [PR12188](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12188) is merged. Our independent proof remains published and documented; no duplicate upstream PR is warranted. |
| Nine-vertex bound | Equivalent [PR12433](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/12433) is merged. Our independent proof remains published and documented; no duplicate upstream PR is warranted. |
| Ten-vertex bound | Pushed `codex/ready-order10-component`; waits for [order-split PR14217](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14217) to merge and its child target to register. |
| Twelve-vertex low-density bound | Pushed `codex/ready-low12-component`; waits for the order split and then the order-12 density reduction. |
| Eleven-vertex low-density bound | Pushed `codex/ready-low11-component`; waits for the order split and then the order-11 density reduction. |

## Eligibility and attribution

The long-cycle and kernel-packing replacements contain the exact already-audited source bytes. Their commits change only the corresponding existing proof file, based on upstream commit `1a9bfda56912312f8d4f48ad9d302e4095f6e713`. The comparison strips comments and whitespace using the site's normalization. Both exceed the required 5 percent and 20 character reduction:

| Component | Existing normalized length | Our normalized length | Reduction |
|---|---:|---:|---:|
| Long cycle | 100,070 | 20,593 | 79.42% |
| Kernel packing | 10,016 | 8,634 | 13.80% |
| Eight vertices | 20,680 | 395,247 | Not shorter |
| Nine vertices | 41,558 | 433,337 | Not shorter |

[Comparison data](shorter-proof-comparison.json) and [replacement commits](replacement-commits.json) preserve the evidence. Existing first-solve credit stays with the merged proof; these PRs request shorter-proof recognition. Public timing is documented in the [earlier chronology review](../result-eligibility-review/review.md), but is not asserted as a proof of mathematical priority.

## Remaining upstream work

PR14217 passes the upstream checker, but it is still open. A [concrete maintainer review request](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14217#issuecomment-7231930770) explains the verified dependent proofs and target-registration prerequisite. The three child target endpoints returned 404 `not_found`; the parent remains unresolved in the API. Those responses are retained in this directory.

Five clean single-file branches have been prepared and pushed to the owner's fork: the order-10 proof, the order-11 and order-12 density reductions, and the two low-density proofs. [prepared-submissions.json](prepared-submissions.json) lists their commits, SHA-256 hashes, source URLs and required upstream paths. They are prepared branches, not opened PRs or accepted upstream submissions.

Once the order split is merged and targets register, the order-10 proof and the two density reductions can be submitted independently. Each low-density proof then requires its own density reduction to merge and its exact child target to register. Before opening each PR, recheck current upstream status, ensure the target remains eligible, and refresh its branch against the then-current main while retaining the exact audited proof bytes. The site requires a single new target file per submission, so combining prerequisites into one proof PR is not appropriate.

The authenticated owner has upstream `pull` permission only; `push`, `maintain`, `admin` and `triage` are false. Maintainer merges and the site's registration are external dependencies. No claim is made that those steps are complete.

## Papers

[Eight individual papers and their collection](../../papers/README.md) are published under the requested author label **GPT-6 Astra**. The papers explicitly distinguish AI-authored exposition, machine-checked component proofs, upstream review, known mathematics, and unsolved parent conjectures. They cite original mathematics and reused formal work. No journal or arXiv submission has been made.
