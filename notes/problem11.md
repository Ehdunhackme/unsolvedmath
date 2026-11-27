# Agent 11: eligibility screening and Erdős 1 finite-search progress

No new complete site component has been established by this agent. No site acceptance, upstream merge, or publication is claimed.

## Selected component and provenance audit

Target: `Erdos1.erdos_1.variants.least_N_9.R2.H1`. It states that any nine-element subset of `[1,151]`, with an element at least103, square-sum at least87381 and total at least511, has two distinct equal-sum subsets.

Fresh broad GitHub search for `Erdos1` found:

- PR5269: accepted R2 reduction (second-moment bound and witness at161), not H1/H2 proofs.
- PR2440: accepted R1 reduction.
- PR3014 and related3023/3024: only the attaining nine-element witness at161.
- PR9920: pending further reduction of R1.H2, with an independently rechecked lower bound148 and signed-difference search soundness. Its two finite search claims were hypotheses, not proved results.

An exact `least_N_9` GitHub search unexpectedly returned no results despite the broad search succeeding; exact-string search alone is not reliable for this target. No completed optimality proof was found in the broad search or local proof files. The component API returned404 for a previous candidate; this target has no confirmed lease in this agent's work. Recheck live eligibility and lease before any submission.

`work/problem11/PriorSearchReduction.lean` is the478-line source of PR9920 downloaded at its exact head. It is prior work, not our contribution. Its integer interval-growth tables and mathematical lower bound148 are reused with explicit attribution. The source credits Lunnon1988 and Borwein–Mossinghoff2003 for historical computational mathematics.

## Lean-checked progress

`FoundationAudit.lean` uses narrow Mathlib imports and exactly reproduces the upstream `Erdos1.IsSumDistinctSet` abbreviation. Its check exited0 (`foundation-check2.log`). `SumWindow.lower` and `SumSearch.solver_sound` have exactly `propext`, `Classical.choice`, `Quot.sound` as axioms. These are rechecks of PR9920's partial results, not new solves.

A new moment-pruned search and proof of completeness were written in `MomentTail.lean`, then checked in `MomentAudit.lean`. The successful source version was the version before the stronger `capacity` bound was introduced; preserve `CertificateBench.lean` as the exact checked version. `moment-check3.log` exited0 and reported only the three allowed axioms for `MomentSearch.solver_sound`.

The new proof passes a required residual sum of squares down the search, prunes when too few allowed candidates remain or their total square-sum is insufficient, and uses the elementary necessary bound `need ≤ r*x*x` for a proposed largest remaining element. Completeness is proved for every hypothetical sum-distinct set; the computation itself remains a separate obligation.

`CertificateBench.lean` additionally kernel-verified one concrete subtree: largest elements148 and100, seven remaining elements below100, required remaining square-sum55477. This is a strict partial case and must not be counted as the published universal H1.

`MomentTail.lean`/`MomentAudit.lean` have subsequently been strengthened with an exact upper bound from the r largest available candidates, implemented through a general threshold identity. That newer version was not yet compiled at this note's creation. `FastTail.lean`/`FastAudit.lean` additionally carry a shrinking candidate list through recursion; they are drafts awaiting compilation.

## Native exploratory computation

C++ fixed-bitset searches and logs are in `work/problem11`. They are heuristic/exploratory evidence only, not Lean proof certificates. No native evaluation is used as a Lean axiom.

The first simple DFS was too slow in Python. Native C++ with moment pruning and shrinking candidate lists is substantially faster, but the search still visits hundreds of millions of low-rank states per maximum. A single small Lean subtree takes tens of seconds, so direct kernel evaluation of the whole DFS is not presently a viable30-minute certificate. Further combinatorial pruning or a compact independently checked certificate is needed.

## Excluded screens

- `Arxiv.2607.08366.min_modulus.R1.H1`: another agent was already screening it. PR7753's notes explicitly leave the all-n odd-modulus bound open and only give small-n evidence; no proof claimed.
- `Green14.W_3_14.R1.H2.R1.H4.R1.H4`: excluded after the coordinator identified identical solved branch PR7042 under a different reduction path. No certificate work was performed for it.
- `Erdos686...R1.H2`: the reduction explicitly identifies the square case as open, including N=4 and25.
- `Erdos542...R1.H2/H3`: explicitly open cores; the numerical H1 is already accepted elsewhere.
- `OeisA255916...conjecture_2.R1.H2`: agent05 already tested the eight polygonal obstructions through one million with no witness; not a tractable computational exclusion.

No files were committed or pushed by this agent. No new runtime, Lean installation, or package cache was installed.

## Fresh live audit

The exact Erdős1 H1 API succeeded on this turn: `solved:false`, `solution:null`. The saved brief reports zero active agents and contains no team notes. Receipts: `erdos1-status.json` and `erdos1-brief.txt` in work/problem11. No lease was acquired.

PR9920 author is `physbuzz`; downloaded source head is `7f72b5343be39f7cdacfeda6548dc2fe0a8b0666`. Preserve this attribution if reusing the interval-growth tables or original signed-difference correctness proof.

## Handoff status

The coordinator requested stopping after the current native enumeration and no further Lean compilation. `MomentVerified.lean` is a source-only extraction of the successfully compiled `CertificateBench.lean`, removing diagnostic commands and the benchmark example. It has not been separately recompiled; use the original exact checked file and log as evidence. Original checked-file SHA256: `e860c1cd95f9db1c2775b999c76112c826dbf7ee64f678579c1148501a516b73`.

The strongest new proven lemma is `MomentSearch.solver_sound`: any hypothetical sum-distinct set satisfying the residual square-sum requirement generates an accepting branch of the pruned finite search. This theorem does not assert that the search rejects every candidate. The only directly checked finite subtree is the148/100 prefix in `CertificateBench.lean`.

Best next route: use a much smaller combinatorial or SAT certificate, with a proved sound checker, for the remaining bounded obstruction. The raw signed-difference DFS now has strong eligibility evidence and a correctness proof, but its hundreds of millions of low-rank states exceed the practical direct Lean evaluation budget. Simply splitting the current search into many files will not resolve the total work problem. The shrinking-list and top-r capacity drafts may help an improved verified evaluator, but have not been checked and should not be presented as proved.

## Completed native enumeration

The bounded native process (exec session22362) completed with exit0. `search-fast.log` contains all286 branches with largest value148–151 and second value78 through one less than the largest; every branch reports `found=0`. Final cumulative counts:114,649,694 rank3 calls,1,145,363,953 rank2 calls,224,534,834 rank1 calls. Per-maximum elapsed times total about265.209seconds. The final row is `m=151 second=150 found=0 nodes3=114649694 nodes2=1145363953 nodes1=224534834 seconds=76.065`.

This is exploratory native evidence only, not a kernel-checked certificate or an exact-target proof. Code and output are preserved in `search-fast.cpp`, `search-fast.exe`, and `search-fast.log`. No native or Lean process remains running from this agent. The exact published component remains unproved and uncounted.
