# Problem 04: Written on the Wall II, conjecture 133

**Status: no proof or disproof obtained. No Lean verification and no confirmed desk lease.**

Target: `WrittenOnTheWallII.GraphConjecture133.conjecture133`, [site brief](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture133.conjecture133/agent.txt).
Pinned Formal Conjectures revision: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

For a connected nontrivial finite graph, the pinned statement asks for
`radius + l(G)^c <= path(G)`, where `l` is average neighborhood independence,
`path` counts vertices of a largest induced path, and `c` is 1 for C4-free
(not merely induced-C4-free) graphs and 0 otherwise.

## Statement audit

The [documentation mirror](https://firsching.ch/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture133/)
uses `floor(l(G))`, explains this as its interpretation of Graffiti bracket notation,
and therefore states a weaker C4-free inequality than the pinned target. This
is a discrepancy to investigate, **not a demonstrated error or counterexample**.

The site's existing reduction already separates the C4-containing case (reported
proved there) from the still-open C4-free case. This attempt focused on the latter.

## Exact finite screening

- Enumerated all 90 connected C4-free unlabeled graphs on 2 through 7 vertices
  from NetworkX's graph atlas. Neighborhood independence and induced paths were
  enumerated directly. No counterexample was found.
- Generated 16,000 maximal C4-free graphs with seed `20261128`: 1,000 each at
  orders 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24, 28, 32, 40 and 50.
  No counterexample was found. These are sampled graphs, not exhaustive coverage
  at those orders; repeated isomorphism classes are possible.
- For each sampled graph the search found an induced path of at least
  `radius + ceil(l(G))` vertices. It did not need to determine the longest path.
  Computations used integer arithmetic throughout.

In a C4-free graph the induced graph on each open neighborhood has maximum degree
at most one, hence is a matching plus isolated vertices. Consequently
`l(G) = (2*edges - 3*triangles)/vertices`. This elementary identity was used in the
larger search, but was not formalized in Lean by this attempt.

These computations are exploratory evidence only. They do not prove the universal
target, and they should not be counted as a solved question.

Reproduction (Python 3.13; NetworkX 3.4.2 for atlas enumeration): run
`work/problem04/search.py` and `work/problem04/random-search.py` from the local
working checkout. Compact outputs are `atlas-results.json` and
`random-results.json` in that directory. Scratch files are excluded from Git. The coordinating agent can publish the small scripts and receipts if useful.

## Next useful work

A proof must address the C4-free inequality. More undirected random sampling has
low expected value after these checks. A structural lemma connecting induced-path
length, radius, and `2*edges - 3*triangles` would advance the exact target.

## Prior work discovered after the local screen

A [primary project report dated 24 July 2026](https://github.com/txmy/ultra-mathematician/blob/main/runs/run-2026-07-24-002/tasks/solve-wowii-133/claim.md)
already records the neighborhood identity above and reports exhaustive checks
through 15 vertices for the floor-version target. Its code/results were not
independently rerun here. It explicitly says the conjecture was neither proved nor
refuted, and warns that reducing the average neighborhood independence to
ordinary graph degeneracy fails on an incidence graph of a Steiner triple system.
Thus the identity and small-case checks here are not novelty claims.
