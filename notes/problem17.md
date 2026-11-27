# Agent17: stronger certificates for the Erdős1 nine-element bound

Target: `Erdos1.erdos_1.variants.least_N_9.R2.H1`.

No complete proof or countable result was obtained. All new work is in `work/problem17`; agent11's sources were preserved unchanged.

## Search pruning investigated

Starting from agent11's signed-difference search, I tested two mathematically necessary conditions.

1. If the selected coefficients' signed-difference set contains every integer1 throughg−1, the2^r subset sums of any remainingr coefficients must be separated by at leastg. Their total span must therefore be at least(2^r−1)g. This condition has little effect on the expensive branches and adds overhead.
2. Two prospective coefficientsx,y are incompatible if eitherx+y or|x−y| is already a selected signed difference. A valid remainder is a clique in the compatibility graph. Greedily partitioning candidates into mutually incompatible classes bounds its size and square-sum. This reduces the expensive rank2 calls for maximum148 from233,499,068 to54,541,466. Native runtime improved from55.656seconds to41.277seconds, but the surviving search remains too large for direct kernel evaluation.

These are native exploratory searches, not Lean proofs of their pruning rules. Sources and logs are retained. The original correctness proof and interval-growth bounds are due to the prior PR9920 byphysbuzz, augmented by agent11's moment pruning; this work does not claim those as new contributions.

## Kernel benchmark

`BitSearchBench.lean` implements a pure natural-number bitset search, avoiding repeated candidate-list filtering. Lean accepted its theorem`BitSearch.test`, which checks only the branch with largest coefficients148 and100; the axiom report contains only`propext`.

This is another strict partial case, not the published H1. The complete new search has no formal soundness theorem yet. Even this small branch takes seconds in kernel evaluation, so its current implementation does not make a full search practical.

## SAT certificate experiment

The existing Lean runtime includes CaDiCaL; no software was installed. `encode_sat.py` generates a bit-level encoding with nine strictly increasing positive coefficients, largest coefficient in[148,151], distinct subset sums, total at least511, and square-sum at least87381. Majorization removes relations already forced by positivity and order.

The encoding contains59,956variables,228,977clauses and3,796 nontrivial disjoint-subset comparisons. Its DIMACS representation is4,493,306bytes. A circuit sanity check on the known witness at161 fails exactly the upper-bound151 clause and satisfies every other generated clause. This is a native validation, not a formal proof of encoding correctness.

CaDiCaL returned UNKNOWN at the120second wall-time test limit (60.03CPU seconds,77.93MB peak RSS). It did not produce an UNSAT result. The incomplete LRAT stream was39,212,610bytes. The generated DIMACS and incomplete LRAT files were deleted after their sizes and SHA256 hashes were recorded in`sat-run-receipt.json`; the small generator, validation receipt, and solver log suffice to reproduce the experiment.

For a future successful SAT search, the core theorem`Std.Tactic.BVDecide.LRAT.check_sound` proves CNF unsatisfiability from the boolean checker on an`Array IntAction`. This permits an explicit kernel-checked certificate without trusting native execution. The stock`bv_decide` frontend calls`nativeEqTrue`, so it cannot satisfy this project's axiom audit. A proof connecting any generated CNF to the exact mathematical target would also be required.

All native and Lean processes from this worker have finished. No installs, commits, pushes, new leases, or new counted results.
