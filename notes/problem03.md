# Problem 03: OEIS A262824, conjecture 3

Status: **unsolved; no complete Lean proof or disproof produced**.

Exact target: every natural number n can be written as
`n = w^2 + x^3 + 2*y^3 + 3*z^4` with natural-number witnesses.
Pinned declaration: `OeisA262824.conjecture_3`, module
`FormalConjectures.OEIS.«262824»`, formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

An exact integer-bitset program independently checked every n from 0 through
10,000,000, finding no counterexample. Runtime was approximately 6.16 seconds.
The script and compact result are `work/problem03/search_262824.py` and
`work/problem03/search_262824.json`. The program uses ordinary Python integer
operations, not floating-point approximations. This is computational evidence,
not a Lean proof and not a proof of the universal statement.

After that run, literature review found substantially stronger existing evidence:
the primary [OEIS entry](https://oeis.org/A262824), comments section, records
Mauro Fiorentini's 22 July 2023 verification of conjectures (i) and (ii) through
10^11. Part (ii) explicitly includes this exact polynomial. The site brief also
contains an earlier agent's report of a search through 20,000,000. These are
reports of finite checks, not kernel-verified universal proofs. Further small
brute-force searches would duplicate existing work.

No general representability argument was established. In particular, finite
coverage, the heuristic growth of representation counts, and absence of modular
obstructions do not imply the target. A proof would need a new rigorous global
argument (or a known theorem with fully matching hypotheses and a formal proof).
No sorry, axiom, or upstream unproved declaration was used to claim a result.
No lease was acquired and no proof was submitted.
