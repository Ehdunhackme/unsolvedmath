# Agent 17: finite certificates and deletion-orbit coverage

Target: `Erdos1.erdos_1.variants.least_N_9.R2.H1`.

**Status: no complete published component proof and no countable result.** The generic deletion-orbit coverage and transport theorems, and the concrete order-23 host clique certificate below, are Lean verified. New files are confined to `work/problem17`; agent 11's sources are unchanged. No installs, commits, pushes, leases, or additional agents.

## Verified generic deletion-orbit bridge

`DeletionOrbit.lean` provides three reusable theorems:

- `coverage_up_to`: if every one-edge extension of every representative maps to the next layer by an allowed permutation, every deletion set of cardinality at most the final layer is represented.
- `extension_via_stabilizer`: it suffices to check one missing edge from each orbit of permutations fixing the current deletion set. This supports the parent's twin pruning.
- `property_of_representatives`: a permutation-invariant property of the remaining edge set transfers from the representatives to every deletion set of the specified cardinality.

The action is a monoid homomorphism into edge permutations, so its acting monoid can be the subgroup of color-preserving vertex permutations. Preservation of the allowed edge set is an explicit hypothesis. Finset induction and permutation composition prove coverage. All three theorems compiled in 2.47 seconds and audited to exactly `propext`, `Classical.choice`, and `Quot.sound`; see `DeletionOrbit.log`. No concrete representative table or graph obstruction is asserted by these generic results.

`CliqueIntersection.lean` also passed Lean in 2.38 seconds with exactly the allowed three axioms. It proves that an injective adjacency-preserving map preserves clique sizes, distinctness, and intersection cardinalities. Consequently, two distinct K7s meeting in at least four vertices cannot map into a graph whose distinct K7s meet in at most three. Its finite-family adapter reduces the target bound to a complete list of K7s and the pair checks. Verification receipts record the exact source hashes and successful command-output provenance.

## Verified order-23 host certificate

`HostOneBoolCover.lean` passed the complete local Lean check in 7.57 seconds. It proves that host 1 from the native H3 family is triangle-free, its complement has exactly twelve K7s, and every two distinct K7s intersect in at most three vertices. It also proves equality with the site's row-major upper-triangle mask encoding and exports the triangle-free and pair-bound results for that encoding. The approximately 10 KB source and captured log are paired with `HostOneBoolCover.verification.json`, which records the source hash, command, timing, and theorem-specific axiom audit. Every audit uses only the permitted standard axioms.

The successful numeric checker returns a Boolean and stores only natural numbers, lists, and the host-row array during evaluation. It covers 2,902 clique prefixes and checks leaf membership in twelve literal vertex lists. `BoolCliqueCover.complete` proves that every actual clique reaches an accepted leaf; finite checks establish the listed sets are themselves cliques and verify their intersection bound. The earlier Finset and list-of-Finset enumerators had verified generic completeness theorems but exceeded the 2 GB numeric-check limit. Their unverified concrete files are superseded by the successful Boolean certificate.

These are reusable host and transport facts for H3. They do not yet prove the complete published H3 obstruction-family target; representative coverage, final obstructions, and target assembly remain separate obligations.

## Erdős 1182 graph-SAT feasibility pilot

Target: `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3`.

The hardest order-12 balanced-C5 allocation `(5,0,5,0,2)` has 56 allowed edges and needs a bound below 50. The pilot requires a 50-edge graph to embed in the complements of the circulant host with mask 5570730 and the seven hosts in agent 12's native family receipt. The matrix encoding uses 4,160 variables and 114,933 clauses (2.01 MB). It returned UNKNOWN after 600.05 seconds, with 195.84 MB peak RSS. Adding the necessary per-host image-density bound of at most 16 host edges returned UNKNOWN after 600.04 seconds, with 224.79 MB peak RSS. Adding a checked native K8 exclusion and host-twin symmetry instead returned UNKNOWN after 120.05 seconds. No proof files were generated for these unresolved runs.

An easier allocation `(4,0,4,0,4)` has exactly 50 allowed edges. Sorting interchangeable source vertices independently in each host gives UNSAT in 0.53 CPU seconds. Its trimmed pure-RUP trace has 6,919 additions and 487,000 bytes, but this is only a native SAT certificate with no formal math-to-CNF bridge. It is also unnecessarily large: this graph contains K8, while the first HoG host has independence number seven. A native exact independent-set enumeration visits only 2,902 sets for that host. The difficult-case SAT pilot therefore does not presently offer a compact full proof; the parent's colored deletion-orbit route is more promising.

Later fixed-graph pilots reinforced that assessment. Two complete trimmed traces were 3.80 MB and 1.59 MB, but those input graphs were subsequently found to contain K8 and were already covered by the clique prefilter. One corrected graph with no K8 and six K7s hit a 2.048 MB raw trace cap before a complete SAT proof. This incomplete raw size is not a lower bound on a possible trimmed proof. All six large pilot traces were removed with hashes in `graph-trace-cleanup-receipt.json`, freeing 19.9 MB. The parent then found the much smaller two-K7 intersection obstruction, which also excludes this corrected graph.

## Mathematical target and attribution

Any nine-element subset of `[1,151]` satisfying the published maximum, square-sum and sum hypotheses must have two distinct subsets with the same sum. Prior PR 9920 by physbuzz supplies interval-growth bounds, and agent 11 supplied moment pruning and a sound search theorem. Their native complete search covers all 286 branches with maximum 148–151; it is not a kernel certificate.

The valid maximum lower bounds for remaining cardinalities 0–9 are `[0,1,2,4,7,13,23,43,78,148]`. Only the branch with largest two values 148 and 100 has been kernel checked locally by the existing search route.

## Native pruning experiments

The following were exploratory native computations, with no new Lean proof of their pruning rules:

- A lower bound on all remaining subset-sum gaps, using the selected signed-difference set.
- A compatibility graph on prospective coefficients: two coefficients cannot coexist if their sum or difference is a selected signed difference. Greedy incompatible classes yield cardinality and square-sum bounds.
- The published equal-cardinality span bounds from Borwein–Mossinghoff (2003), Section 3.1 and Algorithm 4: `p(1..9) = 0,1,2,4,7,13,22,40,73`. These numerical span bounds themselves need Lean certification before use.
- Scaled interval-growth bounds and coloring bounds on intervals of possible remaining subset sums.

Weighted coloring cuts maximum-148 rank-2 calls from 233,499,068 to 54,541,466. Native time drops from 55.656 to 41.277 seconds. The later span and packing variants give little additional reduction; full interval packing takes 258 seconds for the same maximum and still has 53.4 million rank-2 calls. This remains too large for the current direct kernel search.

Primary source: https://www.researchgate.net/publication/220576238_Newman_polynomials_with_prescribed_vanishing_and_integer_sets_with_distinct_subset_sums (author-uploaded paper).

## SAT experiments

The existing Lean runtime includes CaDiCaL at `/var/tmp/lefttosolve-runtime/lean/bin/cadical`; no solver was installed. `encode_sat.py` is an exploratory custom binary encoding. A known nine-element set at maximum 161 satisfies every circuit clause except the upper-bound-151 clause. This is a native sanity check, not a formal encoding proof.

- Whole target: UNKNOWN after 120 s. Incomplete 39.2 MB LRAT and DIMACS were removed with hashes retained in `sat-run-receipt.json`.
- Fixed largest values 151 and 150: UNKNOWN after 600.04 s, 597.31 CPU s, 84.33 MB peak RSS; no proof was requested. The log and generator are retained.
- Fixed largest values 148 and 100: custom encoding UNSAT in 8.69 s without proof. Raw LRAT 17.0 MB; dependency closure 6.7 MB. Original raw proof removed with a hash receipt.
- Lean core BV encoding of 148/100: 265,741 variables, 796,997 clauses, 14.5 MB DIMACS; UNSAT in 20.01 CPU s without proof. Proof run: 21.36 CPU s, 53.75 wall s, 199.73 MB RSS; raw LRAT 22.85 MB. Dependency closure has 46,198 pure RUP additions, 3.08 MB; renumbered closure is 2.88 MB.
- A different barrel-shift subset-sum encoding of 151/150, with 129,480 variables and 394,327 clauses, returned UNKNOWN after 600.06 wall seconds and 596.69 CPU seconds, with 110.94 MB peak RSS. A known maximum-161 witness satisfies its clauses and yields exactly 512 subset sums; this is a native encoding sanity check only.

The core native LRAT checker validates both the original proof and the renumbered trimmed proof. **Trimming must renumber clause IDs and hints** because Lean's compact checker appends clauses and ignores explicit IDs. The unrenumbered trimmed stream fails that checker.

`CoreCheck.lean` proves the generic core soundness bridge with exactly `propext`, `Classical.choice`, and `Quot.sound`, and reports native checking only. It does not prove the closed certificate in the kernel.

## Concrete obstacles in the core route

1. `Mathlib.Tactic` does not expose the core BV/LRAT APIs transitively. The official import gate permits only the designated first module followed by Mathlib imports.
2. Lean's `mixHash` is opaque (`Init/Prelude.lean`), and the core BV bitblaster/AIG caches use it. Even kernel reduction of the CNF clause count gets stuck. Raising time or memory does not resolve this opacity.
3. A proof connecting the chosen explicit circuit to the exact mathematical statement is still required.

The native core result therefore cannot be counted or submitted as a finished theorem.

## Transparent checker

`PlainRUP.lean` contains an independently written transparent RUP checker and its soundness theorem, using only Mathlib imports. All recursion is structural. `PlainRUP.checkProof_sound` was Lean verified and audits to exactly the allowed three axioms. A small contradictory-CNF example passes `decide +kernel`.

For a real certificate test, `encode_rup_data.py` extracts only the 42,725 initial clauses used by the core proof and consistently renames its 30,160 variables and all clause references. It emits 46,198 additions as packed natural-number data (~4.8 MB). The first validation load timed out at 60 s before a result. An independent native checker validated all steps in 2.68 seconds, but that is not a Lean theorem. The official 512 KiB source cap makes this generated file ineligible, so the bulky generated copy was removed with its hash retained. This remains a SAT checker experiment, not a proof of H1 or its mathematical encoding.

Completed or superseded large experiments have reproducibility/hash receipts. `space-cleanup-receipt.json` records removal of nine generated files totaling 42.3 MB; retained artifacts were 32.9 MB immediately afterward. The parent controls the shared Lean compiler slot and final publication.

## Packed colored-orbit bridge (active draft)

- Existing root-generated parent packets remain unchanged (389,106 bytes across18 allocation forms); all original97,851 stored witnesses already had independent native replay.
- New draft files: `ListEncodedOrbit.lean`, `EncodedCoverageBody.lean`, `PackedOrbitDecoder.lean`, `NumericPermutations.lean`, and `DeletionRows.lean`. Assembly scripts produce standalone structural/pilot sources without new dependencies.
- Generic design: verify actual generator permutations and edge-action tables once; then, for every missing edge, expand its stored twin-pruned witness to at most two within-color swaps followed by a palette permutation. Compare its transformed short deletion list with the decoded target list. The mathematical soundness theorem does not assume correctness of combinadic decoding, binary target lookup, factoradic decoding, or twin normalization.
- Native small-allocation test `check-small-expanded-normalization.py` checked211 raw extensions of N10_A03304, using45 compressed witnesses and39 generators. This is only an algorithm sanity check, not Lean verification.
- First structural Lean pass exposed one missing identity-map proof and two reserved decoder identifiers; these were corrected offline. The larger real-vertex-permutation bridge and row bridge are drafted but await the shared compiler after the priority full H2 audit. No new completed theorem or countable component is claimed from these drafts.

### Generic packed-orbit soundness now verified

`VerifiedOrbitBridge.lean` is the frozen successful standalone source (37,869 bytes; SHA25610ce220291df5e1b9f6d73a54b7ba7a000815d8ebc41c036738a687019174797). Lean completed with exit0 in4.8536 seconds. Its actual log is `VerifiedOrbitBridge.log`; receipt is `VerifiedOrbitBridge.verification.json`. Key theorems `ListEncodedOrbit.checked_coverage`, `NumericPermutations.checked_vertex_orbit_coverage`, and `NumericPermutations.deleted_graph_row` have only propext, Classical.choice, and Quot.sound.

The first real packed numerical pilot remains unverified: kernel `decide` stopped at a reduction blockage, while the first full parent reduced to true under `#reduce`. A suspected source is the library merge sort's well-founded recursion; the next draft replaces it with structural insertion sort. No numerical orbit coverage or new component solve is claimed yet. The successful generic source/log are frozen separately from evolving drafts.

### First complete packed numerical orbit pilot verified

`SmallFastPilot.lean` now passes the complete local Lean run with exit0 in22.977 seconds. The file includes the generic soundness bridge, the original compact N10_A03304 orbit data, and compact lookup tables. It checks211 raw extensions represented by45 stored witnesses, validates39 genuine vertex permutations and their edge actions, and proves coverage through two deletions with layer sizes1/5/25. Both numeric certificates use only propext; the final `SmallFastPilot.packedCoverage` theorem uses only propext, Classical.choice, and Quot.sound. The actual log and SHA256 receipt are `SmallFastPilot.log` and `SmallFastPilot.verification.json`.

The earlier dynamically rebuilt factoradic/list-action implementation exceeded kernel memory. Literal nibble-packed vertex images plus a tiny edge-index lookup resolved that small pilot. This is verified coverage for one allocation, not a complete H3 obstruction and not a counted component. Remaining work is efficient coverage for all allocations plus the separate leaf obstruction certificates.

### Disk-space cleanup

Removed eight generated CNF/LRAT files from the superseded SAT approaches, freeing30,668,042 bytes. Their SHA256 hashes, names and sizes are retained in `superseded-sat-cleanup-receipt.json`; generation scripts and the small mathematical/checker sources remain. Current orbit data, verified proofs, logs and receipts were preserved.

### Decoder bounds and graph transport verified

`GraphTransportStructural.lean` now passes Lean with exit0 (receipt/log beside it). Its added `DecoderBounds.lean` proves all decoded edge indices are below the table length, and `DeletionGraphTransport.lean` proves a rejecting host for a representative also rejects the original graph under the actual vertex permutation. The printed bounds theorem uses propext/Quot.sound; graph transport uses only the standard three allowed axioms. These remain uncounted helpers.

The smaller direct-factoradic evaluator also exceeded kernel memory with `rfl`; changing the proof tactic alone did not resolve it. The verified literal-image `SmallFastPilot.lean` remains the baseline. A compact CPS-forced packed-word evaluator is prepared for the next slot.

### Order-10 coverage with explicit compact routes

The current priority is the natural order-10 child of H3. `generate-order10-orbits.py` expands the native twin-pruned witnesses into explicit three-generator routes, then packs those routes as natural-number literals. The complete proposed standalone `Order10Orbit.lean` is 76,025 bytes for all three allocation classes. It covers 1,479 raw one-edge extensions and 158 final representatives; no twin, rank, or binary-search algorithm is evaluated in the final numerical checker. Every route still has to pass the generic Lean action-and-image checker, so native generation is not trusted.

`Order10-A03304.lean` has passed the full local check with exit0 in 23.351 seconds. The run checks all 211 routes, 39 actual vertex generators, complete coverage through two deletions, and the exact adjacency-row interpretation of each representative graph. The coverage and row theorems use only propext, Classical.choice, and Quot.sound. Source SHA256 is `de4350223d3eb68147d2f2af8149119fe10ab5bf0ac4569c9944fa678f357195`; the log, timing, and axiom receipt are saved beside the source.

The other two classes, A02404 and A04114, are generated with the same stable interface but await their numerical Lean checks. `order10-interface-replay.json` independently confirms all 158 final-layer indices, deletion lists, and adjacency rows match agent12's obstruction data. This replay is native evidence only. A complete mathematical order-10 result also needs agent12's rejecting-host certificates and agent14's normalization/assembly theorem; none of these orbit helpers is separately counted.

The first combined run reached the configured 2.6 GB interpreter limit in A02404's third four-parent block, after 39.675 seconds, exit134. Its log and source hash are preserved as `Order10Orbit-four-parent.*`; it is not a completed proof. The replacement uses one parent per proof in the largest layer and literal packed edge-action tables, verified by the unchanged generator soundness checker. This removes nested table lookups during each route. The proposed source is now83,933bytes; the previously successful A03304 source remains byte-identical. The interface replay also now covers all200 representatives across every layer.

The replacement's last-parent feasibility check passed in9.195seconds, exit0, with only propext (`Order10LastParentPilot.lean` and its receipt). This checks one genuine parent and all35 of its missing-edge extensions, not complete coverage. Removing7,519bytes of unused decoder and strict-list helper definitions gives a proposed33,534byte `Order10Core.lean` and76,414byte full `Order10Orbit.lean`; the next full pass will validate this compact prefix together with all numerical blocks. Mathematical interfaces and all checked data are unchanged.

### Complete order-10 orbit coverage verified

The final `Order10Orbit.lean` passed the complete local Lean run with exit0 in39.1678934seconds. All three allocation classes are now closed proofs:1,479 raw extensions,134 generator entries and200 representatives across all layers. Each `packedCoverage` theorem gives an actual vertex permutation preserving the base graph, and each `graph_adj_iff` theorem identifies the remaining graph with the literal-row computation. All six main theorems use only propext, Classical.choice, and Quot.sound. The compact generic prefix passed in this same run.

The frozen source is76,414bytes, SHA256 `57c6a2622b2a1c775ade8f6f483f1630bb6beea8f8ec1da735370991d8ddb508`. `Order10Orbit.log`, `.metrics.json`, and `.verification.json` preserve the clean verdict, timing and complete axiom outputs. `Order10Core.lean` and `Order10OrbitBody.lean` are exact portions of that source for the final concatenated submission; agent14 will scope options and remove audit commands in the submission copy. No original verified source was changed after recording the result. This completes our order-10 coverage obligation, but remains an uncounted helper until the rejecting-host proofs and exact published target pass their final gate.

### Order-11 feasibility profile

`profile-order11.py` decodes all seven existing order-11 packets and reuses agent12's native graph-obstruction profiler. The bounded run completed in12.803 seconds: all2,926 final representatives were rejected by nine already-saved triangle-free hosts of order21, with zero unknown searches. There are36,780 raw orbit extensions, versus14,116 twin-pruned extensions. Allocation02405 dominates, with2,150 final representatives and27,612 raw extensions.

The native rejection census is1,168 clique-count bounds,1,223 common-neighbor bounds,70 clique-union bounds, and465 DFS rejections. Their best DFS costs range from2,998 to112,126 nodes, median29,266 and total15,805,017. Testing all37 already-saved HoG order-21 graphs, together with the prior extra and circulant hosts, gives41 distinct hosts and70 additional clique-union rejections;395 graphs still need stronger obstructions or DFS. No downloads or Lean claims were added. The compact full receipt, readable summary and logs are `order11-profile.json`, `order11-profile-summary.json`, and `order11-extra-cheap.json`; retained data are under1MB. Order10 remains the active verification priority.

### Natural density components: low11 and low12 packages verified

Root approved intrinsic base-density reductions, classified by the edge count of the graph induced by a placement into the complement of the fixed balanced C5 blow-up. The order11 buckets are≤45,46,≥47; the order12 buckets are≤51,52–54,55,≥56. Each child quantifies over every placement and may choose a finite triangle-free host family. Reductions and helper lemmas are not counted; root handles publication, prior-proof checks and exact-child verification.

`Order11LowOrbit.lean` passed the complete local Lean check in82.2507068seconds, exit0. It verifies2,680 raw extensions and298 representatives for A01415, A02504, A03215, A03404 and A04115, with the same actual vertex-permutation and exact row interface as order10. The108,302byte source is frozen at SHA256 `e94dc65ca332ddf873a74a67ab82d1b6d6bdbe41363eec0a0bd7c1973930141a`. Every main theorem has only the permitted standard axioms. Agent12 has a single McKay21 host:284 representatives haveK7, and14 have twoK6s intersecting in3vertices with more than5exclusive crossedges. Its host and leaf checks are a separate obligation.

The low12 component needs no orbit enumeration. `OneEdgeClique.lean` proves that removing at most one edge from aK9 leaves aK8, the corresponding density50/base51 statement, the unchanged-base50 case, and that the verified host's K7-pair intersection bound forbids K8. All five generic results passed in13.6031278seconds, permitted axioms only. `LowTwelveClique.lean` then proves all five actual canonical rejections, including literal clique and edge-count certificates, in20.0835226seconds, exit0. This29,912byte source is frozen at SHA256 `50d69f0fd4cde5bfb809c07eb9ec5c6e1248ef4688abb9eabba66b7ad26ef6a2`. Its exact body is `LowTwelveCliqueBody.lean`. Agent14 is assembling the normalized intrinsic low12 child using the full induced-base isomorphism; no exact child is claimed by these packages alone.

### Middle12 exploration

The sole canonical base in the52–54bucket is A03405 (54edges,606final representatives). Existing clique/common-neighbor/pair/union profiles leave38representatives even after testing all42saved23-vertex hosts. Root's new clique-plus-three-outside-vertices Hall-pattern profiler rejects23of38 with the original8hosts in2.20seconds; the additional34hosts reject none of the remaining15. These are native profiles, not Lean certificates.

Root's single-vertex-deletion search finds smaller11-vertex nonembedding obstructions for34of38 in6.84seconds. The best native searches total1,386,245nodes, median19,704.5,max193,966. The four remaining indices are514,586,601,604. Data and exact row provenance are in `middle12-cheap-profile.json`, `middle12-three-profile.json`, and `middle12-smaller-profile.json`. The next step is deduplicating/minimizing a small reusable obstruction library before considering larger DFS certificates.

### Middle12 pattern library, full coverage, and parallel verification

Native minimization reduced the 38 difficult final representatives to ten reusable obstruction patterns. `middle12-minimal-profile.json` preserves their exact rows, rejecting host choices and provenance. The complete A03405 family has 766 representatives across all deletion layers, sizes 1/5/26/128/606. Direct native containment searches found explicit injective maps into the ten patterns for 762 representatives, including every intermediate layer. The remaining four contain K8 with one edge absent. All 766 maps were independently replayed for bounds, injectivity and edge preservation; they are saved in `middle12-complete-pattern-maps.json`. Native replay is not treated as a Lean proof.

`Middle12Patterns.lean` passed a complete local Lean run with exit0 in21.2669665 seconds. It proves a generic pure Boolean containment checker sound, verifies the exact rows and site encodings of six triangle-free hosts, supplies row equivalences for all eleven patterns, and proves the extra K8-minus-edge pattern cannot embed into the existing host. The last proof uses two K7s meeting in six vertices and the already verified intersection bound of three. The file is27,432 bytes, SHA256 `f2c6e6818b07355538b08b5a75b563d796ec9620a33a8c5617e57c2abbc95501`; log, timing and verification receipt are adjacent. Only permitted axioms occur. The ten other pattern rejections remain separate search obligations with agent12.

The complete proposed `Order12MiddleOrbit.lean` is159,938 bytes, SHA256 `f3306d7c5b884fd4b0c970c9282ca91ea57e26d229cef7c1e2b26d3282a85095`. It checks147 actual vertex/edge generators and8,199 raw one-edge extensions with the same proved orbit framework. Its duplicate local run was deliberately interrupted after236.54 seconds, once the exact source was dispatched to the larger hosted development runner in run46088002177. The local log reached the final layer's parent47 without a mathematical diagnostic, but there is no complete local verdict. `Order12MiddleOrbit.interrupted.json` records that limitation.

`Middle12ContainmentChecks.lean` is206,997 bytes, SHA256 `bc7baa20c99656dc08f123c0a117f7ee2c3e200be08e8d82c441bf123b39a1fa`, including the corrected global Fin8 alias. Hosted development run46088019546 checks all766 actual containment maps and their generic rejection adapter. Both hosted verdicts are pending in this note. `Middle12Interface.md` and `Middle12FinalApplicationBody.lean` document the precise final assembly for agent14. These development checks, pattern lemmas and reductions remain uncounted; only the complete exact published density component may count after all search certificates and the official gate pass.

Hosted development run46088019546 has now passed the complete middle12 containment package in74.976 seconds, exit0, at the frozen SHA256 above. The printed `Order12MiddleLeaves.rejected_of_rows` audit contains only propext, Classical.choice and Quot.sound. This verifies all766 concrete maps, host definitions and the rejection adapter with its ten explicit pattern-rejection hypotheses; it does not discharge those ten separate search obligations. Root saved the compiler log and receipt under `receipts/middle12-containment-development`; the matching local verification receipt is `Middle12ContainmentChecks.verification.json`. The orbit run remains pending at this update.

Hosted development run46088002177 has now passed the complete middle12 orbit package in344.822 seconds, exit0, at the frozen SHA256 above. All8,199 extension checks,147 actual generators,766 representative coverage and graph-row semantics are closed. Every printed axiom audit uses only the permitted standard axioms. The root receipt/log are under `receipts/middle12-orbit-development`, and the matching local receipt is `Order12MiddleOrbit.verification.json`. Together with the passed containment package, this completes all orbit and containment obligations for middle12. Ten finite pattern search proofs remain; agent17 is generating those in parallel with agent12's middle11 work using the newly verified source/target twin-normalized search backend.

### Final middle12 search bundle and adapter regressions

The ten normalized search bodies use threshold256 checkpoints and total170,199 bytes after removing optional comma spaces. Exact source-order/target-row adapters add11,255 bytes and the `all_patterns` theorem adds575 bytes. Agent12's verified compact normalized backend is29,425 bytes. Agent14 assembled these with the already verified coverage, containment, host and normalization packages into the complete506,336-byte middle12 candidate, below the524,288-byte official limit. All ten numeric pattern obligations are instantiated in that candidate; no additional splitting was introduced.

`Middle12Search2T256.lean` passed locally in30.623785 seconds, exit0, checking380 native search states through15 blocks and3 grouped certificate definitions, with only permitted axioms. Its source SHA256 is `64eca5524561d40a8dd5754ba76cfe4b568ab39d1866b10c856d5f9a84b2830a`; its receipt is in `middle12-search/`. Agent12 also checked a223-node actual leaf from middle12 pattern5. These are feasibility and soundness checks, not a claim that all ten searches had passed locally.

All ten middle12 concrete ordering/target adapters passed a parameterized regression in25.905795 seconds, and all eighteen middle11 adapters passed in15.0793235 seconds. Their only explicit parameters are the corresponding numeric `reject(H,hh)` theorems. Exact original rows, target rows and containment maps are checked in the harness; only standard axioms occur. Compact records are in `middle12-search/adapter-regression-receipts.json`. Frozen final bodies were not changed by these tests.

Root dispatched the complete exact component audits from repository commitd67c920: middle11 run46089382493 and middle12 run46089386501. Their verdicts are pending in this note. No duplicate full local compile is running; agent17 is standing by for audit diagnostics. These pending components are not counted here.

### Separate runtime fallback, without changing the frozen targets

While the complete exact audits run, root requested a bounded runtime fallback. The separate `middle12-search/runtime-fallback/` bundle moves123 pure-leaf groups from inline certificate proofs into literal state functions plus named theorems, retaining23 mixed/internal groups. It also uses agent12's kernel-verified equivalent `fastStep`, which checks impossible image choices before building and searching their child-state tables. The original candidate, proof data, mathematical statements and adapters remain unchanged.

`Middle12AsyncPilot.lean` checks the same380-node pattern2 using the alternative layout and passed in30.668225 seconds, exit0, with only permitted axioms. It ran with `-j1 -M2600`; this proves correctness and does not measure parallel speedup. The full ten-pattern fallback body is165,481 bytes,4,718 bytes smaller than the frozen original body bundle, plus a216-byte shared `Problem.run` helper and the small verified FastStep helper. Agent14 received the exact paths and hashes for a separate candidate. The complete fallback has not passed an exact component audit at this update.

The read-only storage inventory is in `task-space-report.md` and `task-space-reclaim-candidates.json`. It identifies15,297,042 bytes of conservative generated-output cleanup candidates after successful completion, with every exact path and purpose recorded. No task files were deleted; sources, receipts, generators and runtime remain protected.
