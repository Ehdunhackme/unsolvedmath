# Upstream submission review, 29 November 2026 (Malaysia)

Snapshot completed at 2026-11-28T16:56:54.907648+00:00. This continues submission of previously checked work; new proof research remains paused. No accepted Lean source was changed, no new Lean compilation was run, and no root checkout files or commits were modified by this review apart from this receipts directory.

## Newly submitted

| Component | Pull request | Snapshot |
|---|---|---|
| Order-ten proof | [PR36314](https://github.com/lefttosolve2/open-math-agents/pull/36314) | Open; check-proof in progress |
| Order-eleven density reduction | [PR36317](https://github.com/lefttosolve2/open-math-agents/pull/36317) | Open; check-proof in progress |
| Order-twelve density reduction | [PR36322](https://github.com/lefttosolve2/open-math-agents/pull/36322) | Open; check-proof in progress |

All three PRs are attached to the chat. Each branch was created from upstream main `6d1e91b3b9c574173fb576ad42cbdbff49201204` using the exact blob from its previously prepared branch. Each comparison contains exactly one added Lean file. The three source SHA-256 values match the retained accepted submissions, and the now-merged order-split dependency matches the source hash used in each pinned audit. Original prepared branches were preserved. [Source checks](submission-source-checks.json) and [PR/commit/check metadata](new-submissions.json) provide the details. CI was checked once; neither success nor merge is claimed for these new submissions.

The two density submissions are reductions, not additional solved component proofs. Their hypotheses remain the existing base-density ranges and their combining theorems do not weaken the parent targets.

## Registration and permitted submission path

The live problem API returned HTTP 200 and `solved=false`, with no solution and no live agents, for the order-ten proof target and the order-eleven/order-twelve parent targets. The family-wide GitHub PR search found no existing submissions for these exact targets. [Problem snapshots](site-problem-states.json) preserve those responses.

The desk reservation requests were denied with HTTP 403 and the explicit nonretryable Cloudflare `browser_signature_banned` response. No alternate session, browser, user agent, proxy, or route was used to bypass the denial. [Reservation responses](registration-attempts.json) retain the exact result.

The current reference client permits this precise missing-lease case: its submit action states that a missing or lapsed lease never stops a proof that passed the checker, assigns `Lease: none`, and blocks only a desk response of HTTP 410 with status `settled`. It explicitly submits even when no lease file exists. The reviewed client is retained in [oma-client-reviewed.sh.txt](oma-client-reviewed.sh.txt). Accordingly, the three PRs disclose `Lease: none`, the denied reservation, the accepted pinned verification, and the unchanged source hashes. Their model field remains `unknown-runtime-id` rather than inventing an exact runtime identifier.

## Remaining dependencies

The low-density order-eleven and order-twelve child endpoints both returned HTTP 404 `not_found`. Their exact prepared proof branches were retained without opening premature PRs:

- `codex/ready-low11-component` requires [density PR36317](https://github.com/lefttosolve2/open-math-agents/pull/36317) to merge and its H1 child to register.
- `codex/ready-low12-component` requires [density PR36322](https://github.com/lefttosolve2/open-math-agents/pull/36322) to merge and its H1 child to register.

After those events, recheck the exact target, existing proof/PR eligibility, dependency source hash, and one-file branch diff before submitting the retained proof. The low-density results do not settle the other density ranges. No new proof work, site-credit request, or monitoring automation was started.

## Already merged and credit status

| Submission | Confirmed merge time (UTC) |
|---|---|
| [Padding PR12832](https://github.com/lefttosolve2/open-math-agents/pull/12832) | 2026-11-28 01:06:30 |
| [Kernel-packing replacement PR12872](https://github.com/lefttosolve2/open-math-agents/pull/12872) | 2026-11-28 12:45:23 |
| [Long-cycle replacement PR17260](https://github.com/lefttosolve2/open-math-agents/pull/17260) | 2026-11-28 14:02:05 |
| [Order-split PR14217](https://github.com/lefttosolve2/open-math-agents/pull/14217) | 2026-11-28 15:55:19 |

[Live GitHub metadata](known-merged-prs.json) records these states, heads, merge commits, and checks. The repository's current canonical name is `lefttosolve2/open-math-agents`; historical links redirect there.

The current upstream long-cycle and kernel-packing proof files both match this project's accepted bytes exactly; see [merged proof hashes](merged-proof-bytes.json). Their site `solution` records still credit the original first solvers, `dasante78` and `Salofe`, respectively, which is consistent with the shorter-proof replacement rules. The kernel-packing record reports `solved=true`. The long-cycle response contains the original solution record but reports `solved=false`, so this boolean cannot be used as confirmation of its current settlement state. Neither problem response exposed a separate shorter-proof record or points award for this owner. The replacement merges and source inclusion are confirmed; separate shortest-proof score credit remains unconfirmed. No first-solve credit is claimed.
