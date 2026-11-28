# Agent 14: Erdős 1182, order-nine common-host bound

Target: `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H2`.

The published component specifies three triangle-free graphs on 17 vertices and asks that a connected common subgraph of their complement pullbacks on nine vertices have at most 27 edges. The proof under development gives the stronger bound without connectedness.

If a common subgraph has at least 28 edges, retain exactly 28. Map it into each of the three host complements. In each host, enumerate all nine-element vertex sets and all 28-edge subsets of the available induced edges. The two invariants used are the sum of cubed degrees and the sum of squared per-vertex triangle counts. Both are preserved by graph embeddings when the sums range over the image vertex set. Python enumeration finds no signature common to the three hosts. The candidate counts, including repeated labeled graphs from different vertex placements, are 2,955, 29,458, and 33,831. Distinct labeled graph counts are 2,764, 29,071, and 27,464.

`work/problem14/invariants.py` independently computes the invariants from the host masks in the published target. `invariants.json` records all spectra. `Structural.lean` contains the reusable invariant lemmas; `Proof.lean` contains the proposed certificates and complete transfer to the common-edge bound. These reuse agent12's verified `edge_subset_small`, `mapEdge_mem`, and `smallCliques_map` machinery. The optimized certificate computes each signature on the host complement with at most three edges removed, rather than testing adjacency in a new 28-edge list. `restricted_delete_adj`, `degreeCube_delete`, and `triangleMoment_delete` prove the two computations agree on the selected vertex set.

**Verification status:** `ProofParams.lean` passed Lean 4.33.1 with exit code 0 in 3.072 seconds. It contains every structural lemma, the complete common-subgraph argument, and a wrapper against a byte-copied exact published H2 statement. The three finite certificates remain explicit hypotheses in that test. `Submission.lean` replaces those hypotheses with three `decide +kernel` proofs and uses the original OMAReductions import with exact `OMA.solution`; root is sending this full file for hosted checking. The numerical certificate proofs have not yet passed, so this is not yet a counted solve. No heavy local numerical check was run by agent14.

The successful local command was:

```
wsl -d Ubuntu -u root -- bash /mnt/d/lefttosolve/work/with-memory-limit.sh bash /mnt/d/lefttosolve/work/run-lean.sh -M3000 /mnt/d/lefttosolve/unsolvedmath/work/problem14/ProofParams.lean
```

An initial concrete Fin9/Fin17 transfer proof caused expensive elaboration of finite adjacency decision instances. The solution was to prove `invariants_of_embedding` generically over abstract finite vertex types, then instantiate it in the concrete wrapper. This cut the complete parameterized verification to three seconds. Finset-to-Set casts in the delete-edge lemmas need an explicit inner `: Finset (Sym2 V)` ascription. The signature equality uses `dsimp only` to remove local graph lets before rewriting.

Source provenance and exact hashes:

- Repository source commit: `7030dae25b6c9f2db6050843bcd565062b4f0824`.
- Source file: `reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.lean`.
- Source Git blob: `c445529e8af178aed22292dfd08419b70f575efb`.
- Source SHA256: `C059BC2C11F830291C214B8E85D9DA3A6B1A27D5BB3EDA228F1C53F2F9B27635`.
- Submission SHA256: `8037B185F197672A04B482A580C3AF40CA4443B701943545BECF1FB580768D37`.
- Passing parameterized test SHA256: `327CC0F73FD15942CE78E2DFA3BF65C4B10070A4CD9887E8F487B438ED21A96E`.

`generate.py` rebuilds `Proof.lean`, `ProofParams.lean`, and `Submission.lean` from `Structural.lean` and `invariants.json`. No changes were committed or pushed by agent14.

Novelty audit: live GitHub search for 1182 returned no exact H2 proof. The nearest ancestor submissions are reductions #4963, #5999, and #8675, each accepted as a reduction, with no comments claiming a proof of this leaf. PR #8244 is an earlier unmerged reduction. Bodies/comments/reviews are saved in `work/problem14/erdos1182-prs.json` and `pr-*.json`. Exact problem `agent.txt` and `/api/problems/<id>` each returned HTTP404, so no desk notes were available. This audit does not itself establish acceptance or solve status.

Earlier screening did not yield a candidate. In particular Erdős207.R1.H2 appears false for large vector-space Steiner triple systems, but a disproof would not count toward the user's requested true unresolved component solves, so it was not pursued. OEIS153330.H1, OEIS110475.H2, and Erdős1210 reciprocal-sum H1 had prior proofs and were excluded.

## Performance follow-up

The original hosted run remained inconclusive; root reported that a later optimized hosted run (`46066031739`) received a runner shutdown signal and exit143 after 3m57 of compilation. This was an infrastructure interruption, not a kernel rejection or acceptance.

`OptimizedSubmission.lean` was handed to root as a separate candidate. It combines:

- `inducedEdges S B := S.sym2.filter (fun e => e ∈ B.edgeSet)`, with a proved equality to the original intersection expression;
- explicit 17-bit row masks, with kernel-checked symmetry, looplessness, and equality to all three original host complements;
- cached base neighbor sets and triangle pairs;
- agent12's verified endpoint-based test for whether a deleted edge destroys a cached triangle;
- a generic graph-equality transport lemma that explicitly handles the two adjacency decision instances.

`OptimizedParams.lean`, including exact target conversion and all bridges but retaining the three numerical certificates as hypotheses, passed in 13.1009 seconds. The handed-off `OptimizedSubmission.lean` remains unchanged during further experiments.

Measured local checks (all bounded, all `decide +kernel` where numerical):

| Check | Result |
| --- | --- |
| 220-subset edge-cardinality scan, original edgeFinset intersection | No passing result within 60-second cap |
| Same scan, direct edgeSet filter | Passed, 12.9763 seconds total |
| Same scan, direct filter plus row masks and row-equivalence proofs | Passed, 5.2325 seconds total |
| 29-candidate optimized deletion chunk | Passed, 20.9185 seconds total |
| Same 29 candidates with verified explicit literal triangle cache | Passed, 18.2848 seconds total |
| Strict Nat forcing before spectrum membership | Passed, 21.2191 seconds total; not an improvement |
| Compact bit-cache baseline, including literal-cache verification | Passed, 5.9442 seconds total |
| Compact pair-bit-cache 29-candidate check | Timed out at 40.2217 seconds |
| Precomputed full-triangle bit-cache 29-candidate check | Timed out at 30.1729 seconds |

The bit representation was therefore not selected for the full source. `BinaryBridge.lean` itself nevertheless passed in 2.8746 seconds: it proves the Finset-to-Nat encoding and its exact signature equality, and also supplies a useful independent `degree_delete_fast` lemma (subtract the count of removed incident edges).

Current alternative under investigation is to classify the eight-edge complements of the 28-edge candidates. Python enumeration in `complement-invariants.py` shows that the triple consisting of the sum of cubed degrees, the sum of squared neighbor-degree sums, and the total vertex-triangle incidence count separates the three host families. The spectra have 48, 135, and 172 distinct triples. `SparseBridge.lean` drafts generic complement transport, map invariance of the new statistics, and sparse edge-list neighbor enumeration. These new sparse lemmas and the numerical sample must still be compiled before they are treated as verified.

Two other screening scripts (`cheap-invariants.py`, `walk-invariants.py`) showed that degree and edge-degree statistics alone do not separate all hosts. Their full intersections contain seven and three signatures respectively, so they cannot replace the triangle-sensitive invariant without an additional condition.

## Symmetry certificate follow-up

Sparse invariants and sparse-neighbor enumeration now kernel-check. `SparseBenchBase.lean` passed in 2.8356 seconds and the 29-extension `BenchSparseFast.lean` passed in 7.3683 seconds. The generic ambient-base transport and extension-orbit transport in `OrbitBridge.lean` passed in 4.02 seconds. The readable `OrbitPilot.lean` then passed all fourteen literal signature equalities, eight automorphisms, coverage of twenty-nine extensions, and consumption of the resulting certificate (approximately 10–12 seconds total).

Native isomorphism enumeration, which supplies proposals rather than trusted proof, reduced 1,536 qualifying induced host subsets to 63 base types. The base types have 11,585 extensions before using their automorphisms and 1,360 extension orbits afterward (79, 868, and 413 for the three hosts). The original checker considered 66,244 extensions. `base-isomorphisms-extended.json` and `extension-orbits.json` store all witnesses; no canonicalization algorithm enters the Lean trusted base.

`CompactSubmission.lean` is a separate generated draft, currently 498,538 bytes, under the site's 524,288-byte limit. Its complete data uses factoradic codes decoded as compositions of swaps, colex ranks of sets of at most three extra edges, packed chunks of lookup indices, explicit signature equalities, and 96 partitioned base-coverage checks. Every omitted case is justified by kernel-checked vertex/edge-map equalities. Lookup-key injectivity is not assumed or needed. All closed numerical declarations are proof-valued `def`s to avoid asynchronous theorem elaboration. Scoped recursion/heartbeat options are used only where needed; no custom tactics or linter options remain.

Root reports that the exact compact draft passes the official lint-only checker. The newly compacted encoding, exact sparse wrapper, and complete numeric audit are still pending local Lean checks. Therefore this remains an uncounted candidate, not a completed solve. Earlier handed-off `Submission.lean` and `OptimizedSubmission.lean` were not modified. `generate-compact-orbits.py` regenerates only the new compact files.

Final compact handoff for the next official audit:

- `CompactSubmission.lean`: 504,454 bytes, SHA256 `4bcebe4e67959646e6540c571510d0f1247862a9714a32ee6b39238269f80627`.
- `CompactParams.lean`: passed exit0. This verifies all generic bridges, row-host equalities, the sparse-complement contradiction, and the exact published H2 wrapper, with the three finite host-classification statements retained as hypotheses.
- `CompactOrbitPilot.lean`: passed exit0 in 21.87 seconds. This verifies one complete nontrivial class: fourteen literal sparse signatures, eight factoradic swap automorphisms, all twenty-nine extension-map cases through the packed colex lookup, and the final representative bound.
- `compact-params-console.txt` and `compact-pilot-console.txt` preserve successful tool-console transcripts. Corresponding `*-result.json` files record commands, exit codes, input hashes, and tool chunk IDs; the logs were preserved without an additional compiler run.
- `compact-handoff.json` records hashes of all four handoff files. Root was explicitly asked to treat the full solution as an uncounted candidate until the complete official numerical audit passes.

An offline follow-up census in `complete-isomorphisms.json` found only 306 ordinary graph isomorphism classes among the 1,360 orbit representatives. This could reduce expensive signature computations further, but no such change was applied to the handed-off source: the currently validated format is being audited first.

## Separate Erdős517 investigation during H2 audit

Completed a primary-source and current-PR audit for `Erdos517.erdos_517.variants.fejer.R1.H1`. Full details are in `work/problem14/BiernackiRoute.md`. No exact prior H1 proof was found, but no complete new route was obtained either. The 1928 thesis's sharp induction needs global continuation of distinguished root branches through discriminant strata; the sharp all-roots Euler bound alone does not imply the reverse root count. A concrete one-tail argument follows from the strictly decreasing argument of P(z)/z^m outside mR/(m−p). Suitable logarithmic-derivative and circle-integral primitives exist in Mathlib, but the required multi-tail branch-selection theorem was not found. No compiler was used, no unsupported lemma was introduced, and this target is not counted.

## H3 allocation normalization (kernel verified)

`work/problem14/H3AllocationChecks.lean` passed a complete local Lean check (exit0,45.37seconds). The15987-byte file includes generic fiber-cardinality normalization, preservation of the complement graph under the normalization bijection, graph isomorphisms for all ten D5 symmetries, contiguous block labels using `finSigmaFinEquiv`, and the exact edge count `choose(sum a,2) - sum a_i*a_(i+1)`. It also proves the balanced hosts triangle-free and their capacities, and kernel-checks all three lists of3/7/8 allocation representatives. The resulting theorem maps any sufficiently dense embedded graph into one of the18 canonical finite graphs without enumerating vertex images. Remaining H3 work is the actual obstruction/coverage certificates; this is a verified bridge, not a completed H3 solve. Receipt `h3-allocation-receipt.json` records the source hash and log.

## H2 first complete compact audit rejection

Official run46071357845 rejected the compact candidate after13m50s with compilation errors. Its truncated compiler tail reports missing `Decidable (baseDomain ...)` for numeric partition certificates. The definition is an ordinary Prop definition without an instance; each of96 certificates invoked bare `decide +kernel` without unfolding it. Earlier CompactParams abstracted precisely these finite statements, and the nontrivial orbit pilot did not exercise this final branch. A separate minimal reproduction and all96-case branch regression are being prepared. The proposed patch only unfolds `baseDomain` before `decide +kernel`; the published candidate and earlier handoff files remain intact. The branch regression explicitly parameterizes the unrelated63 orbit-bound proofs, while retaining the actual vertices, edges, permutations, lookups, and all96 base-placement numerical checks. It must pass before a new full official audit is requested.

The missing-instance reproduction failed as expected in4.43s, and unfolding `baseDomain` fixed it in4.30s. A parameterized branch regression hit the tactic's syntactic free-variable restriction; an explicit reflection pilot then reached its120s cap without a verdict. These attempts are not counted as verified certificates. Root requested a full closed audit instead of further harness development. `CompactFixedAudit.lean` contains all original closed numeric certificates with the96 unfold fixes and the exact copied H2 target; its helper/certificate prefix was mechanically compared with `CompactFixedSubmission.lean`. The source remains uncounted pending the full local and official results.

The repaired full closed local H2 audit was interrupted by the coordinator with SIGTERM after 734.37 seconds (exit143), because resident memory near 3GiB plus more than 1GiB swap caused sustained cgroup throttling. It had reported no compiler errors and completed host0 plus host1 classes through N1_34; it was inside the large N1_35 class. This is neither a pass nor a proof failure. Full diagnostics are preserved in `compact-fixed-full.log`, and `compact-fixed-audit-receipt.json` records the interruption. The unchanged minimal repair is being checked by official run46076206844 on the larger runner. Its SHA256 remains `bfe4a79fdd3a0fc3a120f3cf95c8b30e4fa1bb2e3b4e154fce55bdae217aa61d`; removing the96 explicit unfolds reproduces the original candidate exactly.

The separate `H3AxiomAudit.lean` pass completed successfully (exit0, 53.10 seconds). It prints the main normalization and classification theorem types and checks seven declarations: normalization into the allowed flat graphs, the exact edge formula, balanced-host triangle-freeness and capacities, and all three numerical allocation classifiers. Every printed axiom list is exactly `[propext, Classical.choice, Quot.sound]`. The source hash, declaration list, result, and log are in the updated `h3-allocation-receipt.json`. Compiler slot was released to agent17 after this pass. The H3 bridge is ready to reuse; full H3 orbit/nonembedding certificates remain separate work.


## A234360 conjecture3 completion attempt (2026-11-27 22:46 UTC)

Exact target OeisA234360.conjecture_3, negated OMA.disproof, n7588. Known counterexample and certificates credited to Dev Pratap Singh; evaluator to coracle-us PR3375; prior exact port to DomTheDeveloper PR3802. PR3802 at267598e550bec68532650b2d9d3f0889fb184a9f had two official30-minute timeouts and reports7011/7587 cases locally certified; no full accepted proof found in the exact/parent search and comments checked live. Parent authorized the remaining576-case completion as an eligible gap, conditional on actual full kernel acceptance.

New exact-import candidate work/problem14/SunSequentialSubmission.lean,505480bytes, SHA25698d0f435cdd4d605fa41545da36eacb9a739879a937f4d26116db53496ea284a. Official lint passes atce7379457a81e8110c49a50f8113cd519f1227ba. Only1046 proof-valued numeric declarations switched to def and1032 rfl checks to decide +kernel; reversal yields identical original mathematical body. The full certificate is NOT YET VERIFIED. Newly closed25828-bit k23 case passed24.33seconds with all soundness lemmas and permitted3axioms. Prior11522-bit kernel benchmark improved4.90s to2.39s. Full receipt/provenance/logs in work/problem14/sun-sequential-receipt.json; details in234360-research.md. Desk lease088205fd-03d2-4562-9bad-d25a61eb1607, PLAN55760.


Lower graph helper: `work/problem14/LowerLargeIndependent.lean` PASSED exit0 in3.05s. `Problem14.LowerLargeIndependent.exact_large_independent` gives the exact n7/n8 mask embedding from an independent(n−1)-set, with only propext/Classical.choice/Quot.sound. SHA256 841b7ced1b7d4b63fecf285866b4931334c9cd90b914ba16e5caac5d64b31a70. Receipt `lower-large-independent-receipt.json`. This is only a helper, not a completed lowerH2 solve; parent discovered competing fullPR13482, so full lowerH2 assembly was stopped.


## Fresh scouting exclusions (2026-11-27 23:10 UTC)

The new `RiemannHypothesis.lagarias_criterion_rhs.R1.H3` is already equivalently proved: merged PR5332 supplies the complete finite rational certificate in `proofs/RiemannHypothesis.lagarias_criterion.R1.H1.R1.H2.lean`, and the finite branch of `reductions/RiemannHypothesis.lagarias_criterion.R1.H1.R1.lean` proves exactly the strict Lagarias inequality from that certificate, without RH or Robin. An exact-name search alone missed this; no new proof or lease was started.

`Erdos697.erdos_697.variants.delta_lt` has a viable elementary harmonic-sum proof but an unavoidable published-target dependency on the admitted `density_exists`, via `delta = choose density_exists`. Its live brief records repeated independent failures for this reason. The current lint requires the literal exact `type_of%` header, while the axiom audit traverses its type; writing a clean definitionally equal type from an independent density witness is therefore unavailable under the prescribed interface. No compiler slot was used.

Additional exact/equivalent exclusions: the finite-surgery trace bound `PoincareConjecture...R1.H4.R1.H2.R1.H1.R2.H1` has full prior PR11004 and11192; the coprime Egyptian-fraction parent `Erdos307...coprime_one_notMem` is fully merged as PR6717. Broader family searches were necessary because long punctuated GitHub searches returned false empty results.


## OEISA234360 full audit outcome (2026-11-27 23:22 UTC)

Official exact audit46078555259 rejected the sequential candidate at the30-minute compiler limit. Full diagnostic log is `D:/lefttosolve/work/oeis234360-full-artifacts/lean-verdict/compiler-full.log`; it ends at `ok217`, around218/1003 Fermat declarations. Canonical source remains `SunSequentialSubmission.lean`, SHA256 `98d0f435cdd4d605fa41545da36eacb9a739879a937f4d26116db53496ea284a`,505480bytes. This is not a full proof and is not counted. The independent missing k23 case remains kernel-verified in24.33seconds with the standard3axioms. Desk DEAD END note60124 records the precise scope, timeout, source hash, and DevPratapSingh/DomTheDeveloper/coracle-us attribution. Lease088205fd-03d2-4562-9bad-d25a61eb1607 was released successfully with reason `too_hard`; no more heartbeat is needed. No unchanged rerun is planned.

## Order10 H3 assembly work

Root's natural order split was accepted by official audit46081259050 and submitted as upstreamPR14217; it is a reduction, not a solve. Exact child target is `OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1.H1`. The assembly uses balanced C5 on19vertices, HoG1655, and HoG1701. Any common graph with34edges normalizes to one of the3 allocation graphs; the deletion coverage includes all200representatives over all levels, so no graph trimming or extra monotonicity claim is needed. Agent17 owns orbit coverage, agent12 owns193clique/common-neighbor obstructions plus7search cases. Own files `H3OrderTenAssemblyBody.lean`, `H3OrderTenBaseEdgesBody.lean`, `H3OrderTenOrbitCertificatesBody.lean`, `H3OrderTenExactWrapperBody.lean`, `H3OrderTenMasksBody.lean` assemble these interfaces. Full standalone structural receipt is pending the final clean pass; no solve claim yet.


## Order10 candidate frozen and published for audit

`Order10Submission.lean`494323bytes, SHA256 `32677189d3bae90155417fca559602afb19e4952a100ab9b14b890dc9376259b`, is frozen. Root published it at `321bc9157beeab8de2b18772e5ac0fa5c9df5920` and dispatched exact official audit46083556594 against the accepted order-split reduction commit `d8880ec837a9ef278f110f3550ac1ccb6299508a` (PR14217). Unmodified site lint at checkerce7379457a81e8110c49a50f8113cd519f1227ba passed with no errors. This is a closed candidate: OMA.solution has no extra hypotheses and calls all3 orbit certificates and all7 residual no_embedding results explicitly. It remains unverified/un-counted pending the complete audit.

Own structural, all3 canonical-base edge equalities/depths, and literal-mask/exact-target adapter audits passed with standard3axioms. Their source hashes/logs are in h3-order10-assembly-receipt.json. Agent17's full newest3class orbit source subsequently passed39.1679seconds (76,414bytes; SHA57c6a2622b2a1c775ade8f6f483f1630bb6beea8f8ec1da735370991d8ddb508). Agent12 has verified the host bounds, all193 direct obstructions, and residual searches56/72. The remaining5searches and complete integration are queued. `Order10Audit.lean` is the frozen copied-target local audit,495812bytes, SHA4cea2541b6834f9ba7ab20af0c4f62cc1aee13bffc35c7a8164ed927b8341758. Keep candidate and audit bytes unchanged during the hosted audit; any repair is a new version.


## Order10 complete local proof PASSED

The complete frozen `Order10Audit.lean` passed exit0 in265.78seconds. This was a single closed file containing all3orbit certificates, all7embedding-search proofs, all193clique/common-neighbor obstructions, all200leaf adapters, and the exact copied target. Final `OMA.solution` has only `propext`, `Classical.choice`, and `Quot.sound`; no hypothesis artifacts, admits, or custom axioms. Exact metrics are in `order10-full-local-result.json`; complete log is `Order10AuditFull.log`; consolidated receipt is `order10-frozen-candidate-receipt.json`. Candidate and audit hashes remain frozen as above. Hosted exact-import run46083556594 is still pending, so no eligibility/count claim is made here yet. Compiler was explicitly handed to root for its next bounded tests.

## Order10 official acceptance and warning-only amendment

The first exact-import run46083556594 completed the Lean proof, including the allowed axiom audit, but the unmodified site's report script failed because its230KB warning argument exceeded the Linux per-argument limit. No acceptance was claimed from that empty verdict. `Order10QuietSubmission.lean` changes only607 previously warned explicitly typed proposition-valued `def` keywords to `theorem`; all193 inferred adapter definitions and every proof/data body remain unchanged. Reversing those607 keyword edits recovers the original source byte-for-byte. The amendment is496751bytes, SHA256 `a0b89bd54d662d31c25501230869a4cdd49fda007043a786ca2cb6c36834e6ca`, with a clean lint receipt and full mapping in `order10-quiet-amendment.json`. Root published dfafb62. Official unchanged-checker rerun46085249145 ACCEPTED; root reports this as counted component6. The accepted report's main log was42KB. Original and amended frozen sources are preserved.

## Intrinsic density reductions and complete low12 proof

Both natural density reductions passed local exact-copied-target audits and the official checker: order11 run46085471831 and order12 run46085475481. The reductions only split the induced balanced-C5 base edge count: order11 at≤45,=46,≥47; order12 at≤51,52–54,=55,≥56. They are uncounted helper reductions. Root pinned their accepted sources publicly at d51e55b7b4b7c9987ee20b81e69d6212a41ca7e8.

`LowTwelveSubmission.lean` proves the exact order12≤51 child with one published triangle-free23vertex host. The full-base normalization preserves an actual graph isomorphism, so the≤51 assumption transfers correctly. Its five remaining canonical graphs have either50edges with aK8 or51edges with aK9; removing at most one edge leaves aK8. The selected host complement has noK8 by the independently checked K7 intersection bound. The complete copied-target audit passed exit0 in38.8036865seconds, with only propext/Classical.choice/Quot.sound and no remaining certificate parameters. Submission43642bytes, SHA256 `f9572abdd8d832a386f731d7fbdcae238708cd16e847b17049cd9925bc361c1f`; audit SHA256 `31ec3a9b452e7f28684eeee4f32162468381134d92e73e1152ca37672926d03f`. Receipts `low12-receipt.json`, `low12-local-result.json`, `low12-lint-verdict.json`; full log `LowTwelveAudit.log`. Root published b841813 and dispatched exact official run46086146172. Not counted until that audit accepts.

## Low11 closed integration in progress

`LowElevenSubmission.lean` is a385123byte closed draft for the exact order11≤45 child. It combines the five verified deletion-orbit certificates, one McKay21vertex obstruction host,284K7/common-neighbor witnesses and14two-K6/cross-edge witnesses,298 actual representative adapters, and retained-base-isomorphism normalization. Host provenance is McKay r37_22.g6 index189 with vertex8 deleted, catalogue SHA256228d886ee01b3003d90c768af57804954f7adccbca901a3eeb3c69ccc020e8c5. Agent12's complete host/literal-leaf prefix passed61.50seconds; agent17's complete orbit certificate passed82.2507seconds. The first full combined audit is running now with a600second cap, -j1 and3GB Lean memory. Only previously warned explicitly typed proof definitions were converted to theorems in the assembled copy to keep official report output bounded; all298 inferred `bad_*` definitions remain unchanged. Static lint passes. No completed solve claim is made before the complete exact wrapper audit.


Low11 combined local audit reached the600second cap (Lean exit124; wall603.6506903seconds), with no compiler errors or final theorem verdict emitted. RSS stayed near3GB andCPU near60percent under the shared cgroup memory limit. This is a resource-limited incomplete audit, not a verified proof or mathematical rejection. Root published frozen source385123bytes/SHA68d68e5f15427b000ce4d68b192656a1baf8b4f80070e7197d12714979a76485 at6e8208a and dispatched exact official run46086842345 against accepted reduction commitd51e55b7b4b7c9987ee20b81e69d6212a41ca7e8. No unchanged local retry is planned. Compiler was explicitly released to12 forTwinEmbedding and then17 for middle12 orbit verification.


## Low11 and low12 official acceptance; middle wrapper verification

Official exact run46086146172 ACCEPTED LowTwelveSubmission and run46086842345 ACCEPTED LowElevenSubmission, both with only the three permitted axioms. Canonical sources remain frozen at f9572abdd8d832a386f731d7fbdcae238708cd16e847b17049cd9925bc361c1f (43642bytes) and68d68e5f15427b000ce4d68b192656a1baf8b4f80070e7197d12714979a76485 (385123bytes). Root reports8countedcomponents after these two results. Official receipts are in receipts/low12-official and receipts/low11-official; local low11 timeout is preserved as a separate incomplete smaller-memory check.

The structural H3MiddleWrappersAudit passed7.0398seconds, proving both exact middle11 (base=46, nine fixed hosts) and middle12 (base52–54, six fixed hosts) wrappers conditional only on their finite classification and canonical rejection certificates. H3FamilyOrbitAudit passed4.7784seconds, proving the generic single-host and arbitrary finite-family deletion-orbit transport. Both audits have only standard3axioms; no custom axioms or admits. The family-only harness needed the explicit Mathlib.Data.Set.Card import before the successful run. Mathematical proof bodies were unchanged. Frozen source hashes, declarations and results are in middle-wrapper-receipt.json. These are uncounted helpers until final finite certificate instantiations and exact component audits succeed.


Both complete middle canonical-base edge identities and deletion-depth bounds passed hosted development run46088557154 in11.0257seconds, exact frozen H3MiddleBaseEdgesAudit SHA465568c21272a1d6cca858699811f1e145bb71d661fdc2bcaeea67c1e3558f77 (52285bytes). All four declarations have only standard3axioms. The prior20second local cap is preserved separately. Together with the verified exact wrappers, all4orbit/containment packages and host certificates, this closes every non-search obligation for both middle components. The remaining18middle11/10middle12 finite pattern searches must be instantiated as closed proofs and the full exact targets must pass the unchanged official checker.


## Both middle components fully assembled and frozen for exact audit

MiddleElevenSubmission.lean is468280bytes, SHA256dad9d406549318beac63d12a388ddb971df8bdc8bc990e8ef2f615f582f1ea4f. MiddleTwelveSubmission.lean is506336bytes, SHA256b852b445285c2062f88de0bc65296b1bc8a39727a4dd261b533ad3843ae0e500. Both pass unmodifiedsite staticlint, have exact H2headers against the accepted density reduction commitd51e55b7b4b7c9987ee20b81e69d6212a41ca7e8, instantiate all18/10pattern proofs, and have no extra hypotheses. Allnon-search packages and normalizedbackend/pilots are verified; full28numericsearches and their finaladapters still require complete exactaudit. These candidates remain uncounted.

To keep official output below the reportinglimit, only previously warned explicitly typed propositiondefs in the corresponding orbit/containment prefixes became theorems (380 middle11,406 middle12). The proof-bearing Cert data definitions are unchanged. All formerlyglobalnumericoptions are scoped. Candidate receipts middle11-candidate-receipt.json/middle12-candidate-receipt.json record hashes, exactkeywordnames and allsearchinputhashes. Sources are frozen pending root officialaudit; subsequent repairs require a newversion.


## Separate runtime fallbacks frozen and dispatched

Original exact audits46089382493/46089386501 continue unchanged fromd67c920ec544f520de7186cf7cc146249b5b429b. Newfallbacks preserve their mathematical statements, graph/orderrows, literalleafstates, groupwidths/fuels/references, and finalapplications. They add the verified coveredBranchFast_eq/Problem.fastStep cheap-guard bridge and shared Problem.run helper, and move95/123pureleafgroups into named theorems with literalstatevectors. Mixedgroups retain their original data shape and usefastStep. A shared completepattern pilot passed30.668seconds at-j1 withallowedaxioms; this verifies the representation but is not a measured parallel-speed claim.

MiddleElevenFastSubmission.lean466241bytes SHA0a89cf68ebe5a261da5f8209f82657c449450365ad7b9c117084ce8c8745254e; MiddleTwelveFastSubmission.lean503618bytes SHA2189b07f1790a608e314a1308e294087c58b62c132608eb8fdf1a2658a3a854d. Both passunmodifiedstaticlint. Independentdatareviewmatchedall783/977literalstates,133/146groupwidth/fueltypes, groupreferencecounts, andallsource/target/orderrows. No duplicate declarations, unscopedoptions, originalsourcechanges or targetchanges werefound. Sources/receipts areunderwork/problem14/runtime-fallback.

Rootpublishedfallbackcommit4709d9599ad79dee1576c00057f3eb45dbd12d65 anddispatchedexact officialruns46090868239 (middle11) and46090872812 (middle12) concurrentlywithoriginals. No fallbackiscountedbeforeacceptance, andversionsforthe samecomponentwillnevercounttwice. Furtherimplementationchangesarepausedunlessan auditidentifiesaconcretefailure.
