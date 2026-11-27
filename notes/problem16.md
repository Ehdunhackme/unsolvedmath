# Agent 16: source audit and finite-root proof-route assessment

Status: **0 new verified components**. No compiler calls, installations, commits, or pushes. No mathematical statement is claimed solved.

## Erdős 697 delta_lt: upstream axiom contamination

Target: `Erdos697.erdos_697.variants.delta_lt`.

The upstream definition of delta chooses a witness from `density_exists`, which is admitted with `sorry` in the pinned FormalConjectures source. Consequently the required theorem type itself mentions a constant whose dependency closure includes `sorryAx`. Standard `#print axioms` traverses the theorem type and value. Proof irrelevance does not erase the delta constant from the required theorem type.

I checked the official checker/audit route: this declaration is absent from the authorized `data/placeholders.json` list. The special audit skips only explicitly authorized placeholder values, not arbitrary dependencies. Replacing the witness by a clean density proof would require proving that the exact original chosen real agrees, and the resulting original theorem type would still retain the upstream dependency. Do not count a proof by changing the target, checker, skip list, or upstream admitted declaration.

Parent reported existing density-existence PR752. That does not modify the pinned upstream theorem type for this submission.

## Erdős 60 two_copies: substantial open conjecture

Target: `Erdos60.erdos_60.variants.two_copies`.

The assertion is the Erdős–Simonovits conjecture that exceeding the C4 extremal number forces at least two C4 copies for sufficiently large graph order. Although the local theorem has a research-solved category annotation, primary literature still presents this as a conjecture, so the annotation cannot justify an elementary proof route.

Sources inspected:
- [UCSD problem page](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/TwoC4s.html)
- [The number of 4-cycles in a graph, 2022](https://www.sciencedirect.com/science/article/abs/pii/S0096300322002855)
- [Electronic Journal of Combinatorics 32(4), 2025, paper1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p1/pdf/)

No proof or disproof was obtained.

## Erdős 517 Fejér finite-root component

Target: `Erdos517.erdos_517.variants.fejer.R1.H1`.

Read the exact reduction at FETCH_HEAD `2f6b301d76b634a28795f6954da4069d23ec0901`. It requires a degree-n polynomial P whose roots lie in radius R to retain at least n roots after adding higher monomials, within the sharp radius

    R * product over tail exponents m of m / (m - n).

Live GitHub search on 2026-11-28 found no exact H1 proof. The original Fejér theorem already has three full-proof submissions:
- [PR7003](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7003), head `849bded6a38bf336b75d6a699f96150c95792eb0`; author says checked locally.
- [PR8342](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8342), head `09a6a76dbaeafd7726463de7cb5eca4d84f0c2b5`.
- [PR10911](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10911), head `006397292722521b0161c8c15ba7cc6065bbd2dc`; author says ACCEPTED.

I did not independently compile any prior proof. PR7003 and PR10911 source snapshots are in `work/problem16/prior-7003.lean` and `work/problem16/prior-10911.lean`, solely for attribution and route assessment; neither is a new proof.

Both inspected full proofs use weaker finite bounds sufficient for the infinite theorem. They do **not** prove H1:
- PR7003 `count_eliminate` incurs an exponential radius loss `exp (4*m^2/N)`, requires `2*m <= N`, and its `finite_sections` bounds m roots with `2*m <= base degree`.
- PR10911 `lacunary_roots_bound` has the desired forward product **and an additional backward product** involving `(1 + 5*m/(N-2*m+2))^m`. Its `eulerOp_forward_step` correctly controls all roots of the low-degree polynomial by N/(N-n). The reverse step is where the extra loss enters.

The natural operation is E_N(P) = N P - X P'. It removes the highest monomial. For a low-degree polynomial with all roots in radius R, all roots of E_N(P) lie within R*N/(N-n), by bounding the logarithmic derivative. However, induction on the tail also needs sharp reverse control of the number of roots under E_N for a polynomial with only some roots in the disk. Ordinary Gauss–Lucas alone does not supply this. The available prior proofs explicitly introduce additional radius losses for that reverse step. Thus simply reusing their elimination lemmas cannot yield the required sharp finite bound.

The primary thesis confirms the sharp assertion:
[M. Biernacki, Sur les équations algébriques contenant des paramètres arbitraires (1928)](https://www.numdam.org/item/THESE_1928__86__1_0.pdf).
The indexed introductory text states the n-root product bound for an arbitrary degree-n base polynomial whose roots lie in the unit disk. The complete PDF was not downloaded; web open rejected its 11.9MB size. I have not reconstructed its full proof. No concrete short Lean proof route was established, and no attempt is presented as verified.

## Other notable duplicate and difficulty checks

- `Erdos963.erdos_963.parts.ii.R1.H3`: exact prior [PR10673](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10673), head `88bad9ea2124ed0f14bdb9e56737fbfc3cda632d`, claims ACCEPTED. Excluded.
- `Erdos687.erdos_687.variants.fgkmt.R1.H3`: existing PR10987 and11012. Excluded.
- `Erdos151...cliqueFree_four.R1.H1.R1.H1.R1.H2`: the compact statement `8 <= H28` encodes R(3,8)<=28, a substantial finite Ramsey classification.
- `Arxiv.2607.08366.min_modulus.R1.H1`: odd-modulus bound is a genuine unique-multiset conjecture component, not the elementary generic subset-sum counting bound.

These screenings produced no counted result. All work stayed on D; two small source snapshots and this note are the only retained artifacts.

