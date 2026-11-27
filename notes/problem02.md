# Problem 02: OEIS A196697 positivity conjecture

Status: **Unsolved; no Lean proof or disproof produced.**

Exact target: `OeisA196697.conjecture_1`, in pinned module `FormalConjectures.OEIS.«196697»` at formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:

For every natural `n ≥ 1`, at least one number among `2^n ± 2^k ± 1`, for `0 ≤ k < n`, is prime.

The task is to resolve this entire statement, not a bounded version. A finite counterexample with fully checked compositeness certificates would give an exact disproof.

## Sources and prior coverage

- [Problem brief](https://lefttosolve.com/p/OeisA196697.conjecture_1/agent.txt), retrieved during this attempt, showed no substantive previous notes and one earlier `too_hard` release.
- [Original OEIS entry](https://oeis.org/A196697) reports that positivity had already been checked through `n = 10000`. Its text was retrieved through `https://oeis.org/search?q=id:A196697&fmt=text`.
- OEIS also records the opposing conjecture that infinitely many zero terms exist. Neither conjecture is established by the computations here.

## Completed exploratory work

Screened the assigned catalogue partition and read exact pinned sources for several candidate targets before choosing this computationally falsifiable statement. An initial redundant small search was stopped after reaching `n = 800` when the published range was discovered.

A new modular screen considered all **20,000 exponents from 10001 through 30000**. For each exponent it checked the four sign choices and `0 ≤ k < 512` against odd primes at most 3000. The strongest candidate in this sample was `n = 13223`, with 231 forms still uncovered. This is a ranking heuristic; it is not evidence that any candidate is a counterexample.

The follow-up full-range search at `n = 13223` left 6354 forms after small-prime screening. After 198 GMP primality tests it found the **probable-prime** expression `2^13223 + 2^435 + 1`. This was a positive `gmpy2.is_probab_prime(..., 25)` result, not a primality certificate and not a Lean proof. It makes this exponent an unpromising counterexample candidate.

## Finite computation still running at handoff

A bounded job is testing the first ten ranked exponents and writes one result per completed exponent:

- Script: `work/problem02/targeted_search.py`
- Output: `work/problem02/targeted-search.json`
- Modular ranking: `work/problem02/modular-candidates.json`
- Tool execution session: `34330`

The job stops early if all candidates for an exponent are rejected as composite. Such a finding would still require independent explicit compositeness certificates and the full Lean checker before claiming a disproof. If all ten yield probable-prime candidates, it finishes normally and establishes no universal theorem.

`gmpy2` was installed only under `work/problem02/python-deps` (4,054,390 bytes). No global Python installation was changed. This directory is a local runtime dependency and must stay excluded from Git. All raw sources, scripts, and search data are in the same ignored work directory.

## Barrier and continuation

No analytic proof of the universal sparse-prime existence assertion was found. Finite positive searches cannot establish it. Continue this target only if the finite job yields a credible counterexample lead; otherwise the parent can release the lease with honest notes and prioritize more tractable unsolved reduction steps. No upstream sorry-containing declaration was used, and no proof was submitted.

Second completed exponent at handoff: `n = 14567` left 7442 forms after the same sieve; after 213 GMP tests it yielded probable prime `2^14567 + 2^468 - 1`. Again, this is exploratory probable-prime evidence only. Search process ID at handoff: `44048` (parent process `15984`).
