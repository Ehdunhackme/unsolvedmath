# Zeta finite-packing component

Exact target: `riemannZeta.distinct_prop_lt.R1.H2`, namespace `OMA.R_riemannZeta_distinct_prop_lt_R1.H2`, imported from `OMAReductions.R_riemannZeta_distinct_prop_lt_R1`.

Status: the complete mathematical core in `work/problem01/ZetaPackingCandidate.lean` passed Lean 4.33.1 with exit code 0 on the third local pass. Its axiom audit reports exactly `propext`, `Classical.choice`, and `Quot.sound`. The exact official-import wrapper is prepared at `work/problem01/proofs/riemannZeta.distinct_prop_lt.R1.H2.lean` and awaits the hosted audit. Until that audit and refreshed eligibility checks succeed, this is not counted as an exact-target result. The desk registration request returned HTTP 500, so there is no confirmed lease or official acceptance.

The target was published in [merged reduction PR 9109](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/9109). That reduction explicitly leaves the finite-packing assertion H2 as one of three unproved inputs. Inspection of the reduction body found no internal proof of H2. Broad and exact prior-PR searches found the reduction but no separate proof of this component. These checks must be refreshed before submission or a result claim.

The post-check search refresh is recorded in `work/problem01/zeta-pr-audit.json`. It again found no exact H2 proof, but did find related [open PR 10096](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10096). That simple-zero reduction points to Thomas Lince's external three-point development. Inspection of its `ThreePoint/Base.lean`, `ThreePoint/Main.lean`, and `Zeta23Ext/Bridge/Main.lean` at commit `0306ab722d6e99db486fd84250a06aabd145592e` found a numerical pressure-weighted two-gap certificate and a global spectral block estimate, not this finite disjoint-triple theorem. This is a scoped prior-proof audit, not a claim that every external repository has been exhaustively searched.

This formalizes a known mathematical argument; it is not a new theorem about zeta zeros. The zero-set and compactness argument is described in [the primary proof exposition, Section 3](https://github.com/ainta/zeta-simple-zeros/blob/main/docs/proof.md). The [Oliver D'Souza Lean project](https://github.com/Oliverds321/simple-zeros/tree/v1.0) has a stronger number-theoretic result via a different weighted spectral packing theorem; inspection of its `ZetaS/KSide/K2_Packing.lean` did not find this exact disjoint-triple assertion. None of that project's source or its large compiled certificate has been copied or installed.

The proof draft follows these steps:

1. Put `c=1/sqrt(2)` and `beta=c*tan(c)>0`. If the stated shifted-sinc kernel vanishes at `x`, multiplying out the sinc denominators gives `t*sin(t)=beta*cos(t)`, where `t=pi*x`. This forces both `t` and `cos(t)` to be nonzero and therefore `tan(t)=beta/t`.
2. If the kernel vanished at `x`, `y`, and `x+y`, the tangent addition identity would force `t^2+t*s+s^2+beta^2=0`. This is impossible: twice this expression is `(t+s)^2+t^2+s^2+2*beta^2>0`.
3. Consequently the sum of the three squared kernel values is everywhere positive. Continuity and compactness on `[-100,100]^2` give a uniform positive lower bound `eta` for the relevant triples.
4. Assign each point `y` in the given interval to the bucket `floor((y-a)/100)`. There are at most `|Y|/25+1` buckets, and points in a single bucket are at distance at most 100.
5. Group each bucket's points into triples by a finite-type equivalence, leaving at most two unused points per bucket. For `|Y|>=100`, the total number `n` of disjoint triples satisfies `|Y|<=4*n`.
6. Every triple contributes at least `eta` to the energy. Taking `M=100` and `b=eta/16` gives exactly the inequality in H2, including its division by four.

The draft includes a reusable elementary grouping lemma for finite fibers. All constructed triples are injective jointly over `Fin n × Fin 3`, so different triples cannot reuse points.

First local checker pass: completed with errors (see work/problem01/zeta-check-1.log). The compactness and kernel-continuity parts elaborated; failures were a missing Pi.Bounds import, field-simplification denominator normalization, and a default heartbeat timeout in the final finite-fiber transport. Static repairs are saved and awaiting a second pass. No verified result is claimed.

Second local pass: all declarations elaborated and OMA.ZetaPacking.packing reported only propext, Classical.choice, and Quot.sound. The process still exited1 because one trailing ring tactic had no remaining goal. That redundant tactic has been removed; a clean pass is queued. The exact standalone wrapper is now prepared in work/problem01/proofs/riemannZeta.distinct_prop_lt.R1.H2.lean, with the official reduction import and OMA.solution. This wrapper has not yet been checked.

Third local pass: clean exit 0, with exactly the three permitted axioms listed above. The final log is `work/problem01/zeta-check-3.log`; the receipt, checked-source hash, exact-wrapper hash, and dependency pins are in `work/problem01/zeta-packing-core-receipt.json`. The exact wrapper is generated from the same repaired core, adds the official reduction import and `OMA.solution`, and omits the diagnostic command. Its own exact-target audit remains pending.
