# Agent 15: exact component audit and proof-route investigation

Status: no new verified component. No local Lean compiler was used, no dependencies installed, and no commits or pushes made.

## Erdős 186 extraction H1

Exact target: `Erdos186.erdos_186.variants.erdos_sarkozy.R1.H1`.
Source read with `git show FETCH_HEAD:reductions/Erdos186.erdos_186.variants.erdos_sarkozy.R1.lean` (parent supplied FETCH_HEAD 2f6b301...).

Live GitHub audit found prior exact PR [11085](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/11085), opened 2026-11-27T19:56:45Z. Head: `2c34733266fdfceed68c21366f55257816ce1f05`. Author claims official local checker ACCEPTED with allowed axioms. The 211-line proof and metadata are saved under `work/problem15/prior-11085.lean` and `prior-11085.json`. The proof states the exact OMA.solution and uses induction on L with a linear cardinality-loss invariant. I did not independently compile this prior proof. Excluded from the user's new-result count.

Before reading that prior proof, I found a different potential invariant which would establish the same extraction under a constant density bound, without the logarithm:

Let k=|U|, n=|W|, A=42480 and C=4A=169920. Maintain d L <= M, inclusion dW subset U, density D L <= n^2, and

    d (k-n) k <= C (d-1) M.

The original state d=1, L=M, W=U satisfies this. This implies (k-n)k <= C M, hence n >= k/2 whenever k^2 >= 2 C M. If r>1 is an almost-divisor, remove t nonmultiples and divide the remaining elements by r. Since t n^2 <= A sum(W) <= A n L, obtain t n <= A L and t k <= 2 A L. Therefore

    dr (k-(n-t)) k <= r C(d-1) M + 2r A M
                      <= C(dr-1)M,

where the last step uses r>=2. Also density gives t<=n/4 once D>=4A. Thus n-t>=3n/4 and (n-t)^2 >= n^2/2; L'=floor(L/r)<=L/2 preserves density. L strictly decreases and remains positive because the retained set is nonempty. At termination there is no almost-divisor. The cardinal bound and injectivity of dW subset [1,M] imply d k <= 2 M (stronger than requested4M). This is an informal proof route only, not a counted Lean result.

## Other duplicate exclusions discovered live

Broad GitHub searches are necessary: dotted identifier exact searches sometimes returned zero despite matching PRs. Clearing process-local GH_TOKEN and GITHUB_TOKEN restores the valid gh keyring login; no token contents were accessed.

- Erdos977 factorial R1.H2: prior PR10713.
- OeisA232616 conjecture_2 R1.H2: prior PR10610 and10611.
- OeisA110475 conjecture R1.H2: prior PR10599.
- Erdos1057 agp_infinite R2.H2: prior PR10600.
- SnakeInBox coil_small_dimensions R1.H3.R1.H2: prior PR10519.
- Erdos99 R1.H1: prior PR10527.
- Kakeya kakeya_set_conjecture R1.H1: prior PR10540.

These were excluded from selection; their claims were not independently compiled in this slot.

## Tenenbaum transfer source audit

Exact target investigated: `Erdos976.erdos_976.variants.tenenbaum.R1.H3`.
The primary Tenenbaum paper is https://tenenb.perso.math.cnrs.fr/PPP/Erdos-Schinzel2.pdf . Printed p215, equation(1.3), states the exact transfer from divisor-band hits to a large prime. It attributes this argument to Erdős and Schinzel, Acta Arithmetica55(1990),191-200. The estimate is not proved in that Tenenbaum paper; H1 and H2 are its substantial analytic inputs. No elementary Lean route or counterexample was established.

## Other screening, explicitly not a proof

For published `OeisA255916.conjecture_2.R1.H2` and `conjecture_3.R1.H2`, I screened the nine additional polygonal pairs using an exact Python integer-bitset computation through n=1,000,000. Every n in that finite interval had a representation for all nine pairs. Thus no finite obstruction was found. This neither proves universality nor disproves the published components. Results: `work/problem15/polygonal-screen.json` (about0.7KB).

The treewidth component `Erdos559.erdos_559.variants.draganic_petrova.R1.H1.R1.H1` was read. It requires the full bounded-chordality tree-decomposition theorem in a direct finite graph encoding; no complete proof was obtained.

Verified status at handoff: 0 new solved components, 0 new Lean proof files submitted, no unverified artifact presented as accepted.
