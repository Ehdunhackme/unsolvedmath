# Problem 12: Erdős 1182, eight-vertex finite obstruction

Status: OFFICIALLY ACCEPTED. The unchanged official checker accepted the exact published H1 theorem in run46076051287, with only propext, Classical.choice, and Quot.sound. Candidate LF SHA256: 8e569941b753d9742f1d99babec5381cb244dd9434187ff904a9b2e50433c6ed. Earlier partial, timeout, and import-diagnostic entries below are historical development records.

Target: `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H1`.

Published source: `reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.lean`, definition H1, merged PR https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8675 . The exact target says that every common graph pulled back from the complements of two specified 15-vertex hosts along injections of eight vertices has at most 20 edges when connected. Our proof does not need the connectivity hypothesis.

Novelty audit: live GitHub all-state PR query for 1182 and full body/comments of merged PR 8675 and open predecessor PR 8244 saved under work/problem12/prior-pr*.json. PR 8675 supplies a reduction with this H1 still assumed; its accepted checker result is for the reduction, not this child proof. No exact or equivalent child proof found in these records or existing PR title indexes. The exact child desk endpoint returned 404 (recent reduction not indexed). This is a published unresolved Lean component, not a claim to new mathematical knowledge: the parent cites Brandt, Brinkmann and Harmuth (1998), Table 2.

Method: choose a 21-edge subgraph of any hypothetical common graph with more than 20 edges. Mapping to either host preserves clique counts. Enumerate every eight-vertex subset S and every deletion of |E(S)|−21 edges in its induced complement. The simpler sufficient invariant is four-clique count alone: the first host permits {11,14,17}, while the second host permits {4,5,6,7,8,9,10,12}. The spectra are disjoint. Python discovery independently enumerated 705 and 15160 candidates respectively. The final claim will rely on Lean kernel checking, not the Python census.

Files:
- Structural.lean: verified generic structural lemmas (exit 0, Lean 4.33.1, Mathlib 0df444a).
- Proof.lean: full draft, including finite kernel certificates and contradiction.
- Certificates.lean: isolated certificate definitions.
- invariants.py: exploratory census.

No commits, push, lease claims, or submission performed.

Final work: FastParams.lean passed exit0 in2.8seconds after moving map transport to abstract vertex types. Solution.lean contains the exact official import and OMA.solution wrapper, scoped numeric options, and optimized checks that count cliques after deleting at most three edges. Canonical SHA256: ee8649e051478203f843c26a5d8be4e384c56b6fa0d4a137ea5465d8153a0e28. See work/problem12/verification.txt.

## Optimized candidate, subsequent pass

The earlier hosted run ended with runner shutdown/exit143 and no Lean verdict. It did not establish a proof failure or success.

Canonical original Solution.lean was preserved. New exact candidate: work/problem12/OptimizedSolution.lean, SHA25655691eb878d4454a746ca76e9d2d2766f192c9a1e6ed695d08365b1b903de715.

RowsParams.lean passed exit0 in2.79seconds, including:
- Direct induced-edge filtering over S.sym2, with generic equality to the original intersection.
- Generic equality between deletion-graph clique counts and surviving cached host cliques.
- Each removed edge tested through its two endpoints using a symmetric Boolean lift; looplessness hypothesis derived from edge containment.
- Two explicit15-bit row tables, each proved in Lean to equal the exact published host complement.
- Generic finite-check extraction, invariant transport, complete common bound, and wrapper against the exact copied published H1.

The two exhaustive quickCheck certificates remain hypotheses in that structural test. OptimizedSolution.lean replaces them with decide+kernel and imports the official target. Root received it for fresh hosted checking. Forbidden-construct/double-quote scan returned no matches. No commits or submissions performed by agent12.

## Isomorphism and deletion-orbit certificate

Native census reduces the75 qualifying first-host vertex subsets to2 isomorphism classes and the845 second-host subsets to5. Deletion enumeration reduces from705+15160 cases to23+2070 cases on these classes. Taking automorphism orbits of the deletion sets reduces the expensive K4 calculations further to35 representatives (6 for host0 and29 for host1). Complete native witness data are in work/problem12/h1-base-orbits.json and h1-delete-orbits.json, with generators preserved beside them.

IsoBridge.lean passed, validating generic transport of a graph's clique count along an embedding, transport of an upper-bound certificate along an induced-graph isomorphism, and deletion-orbit coverage using an arbitrary lookup function whose actual mapped-set equations are checked. These results use only propext, Classical.choice and Quot.sound.

The largest class, a24-edge graph on8 vertices, has2024 three-edge deletions,384 automorphisms and16 deletion orbits. Its complete OrbitPilotProgress.lean check PASSED exit0 in227.89seconds using direct Lean invocation with-j1 andM3000. This includes every permutation/inverse law, vertex and base-edge preservation, all16 explicit K4-count equalities, all2024 mapped-deletion coverage checks, and the final generic certificate consumption. Problem12.C1_4Bound has only the three allowed axioms. This certifies one representative class, not the whole H1 target.

The assembled OrbitSubmission.lean is453582bytes and passes the unmodified official lint.py. It uses shared explicit finite permutations, balanced lookup trees, proof-valued definitions to control asynchronous elaboration, and scoped numeric options only. It has no custom macros, string literals, native_decide, holes or custom axioms. Its full Lean check and the exact OMA.solution target are still pending; do not count it as solved yet. Canonical Solution.lean and OptimizedSolution.lean remain unchanged.

Subsequent assembly fixes: OrbitParams.lean passed exit0 in5.24seconds, including the new generic base-witness coverage, partition-domain coverage and exact copied-source wrapper. Full OrbitSubmission is now455567bytes after LF normalization (458583bytes in the Windows working file), with official lint still passing. LF SHA256 is1633b2f040cc1603991facfafa03b526037ff7279b4040a706ce63b6fb06411d. A complete closed audit is running as OrbitAuditProgress.lean with a1200second cap; its log and provenance receipt are stored beside it. As of this note, the complete verdict remains pending.

Later independent work: root's fresh GitHub audit reported exact-target PR12188 by dasante78, created21:12:18UTC, after our earlier candidate publication at20:14:12UTC (d034a655) and optimized publication at20:42:59UTC. That PR claims local official acceptance; this agent has not read or copied its proof, and has not independently verified the claim. Do not make a first-solver claim. Root is maintaining the timestamp record separately.

Representative22-candidate timings (same host1 vertex subset): original10.05s; host-clique cache7.99s; direct edges plus endpoint survivors2.95s. These are sample timings, not a full-certificate completion estimate.

## Local full check and partition fallback

The hosted optimized checks also ended with runner shutdown/exit143, without Lean verdicts. A complete local audit against the byte-copied H1 definition ran with a600second timeout andM3000, then timed out without a Lean diagnostic. It held about2.85GiB resident plus1.55GiB swap under the3GiB memory.high cgroup. No success is claimed. PartitionedAudit.lean splits the exact checker by the16 membership patterns on vertices0–3; its generic combiner is in PartitionBridge.lean. These new drafts await checking. Plan: use one Lean thread and bounded independent certificate pieces to avoid reduction-cache memory growth.

## H3 native host discovery

Exact sibling target: Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3. This jointly requires finite triangle-free host families on19,21,23vertices that bound common graphs on10,11,12vertices by33,41,49edges respectively. All three native searches now close, but no complete Lean proof exists yet. This is not an additional verified result.

Fresh all-state GitHub audit and PR8675 body/comments saved as h3-pr-audit.json and h3-parent-pr8675.json; no existing exact H3 proof identified. The reduction still assumes H3.

Sources: McKay's191 Ramsey(3,7,22) graphs at https://users.cecs.anu.edu.au/~bdm/data/r37_22.g6 ; HoG documentation https://houseofgraphs.org/meta-directory/ramsey-numbers and its public read-only search/download APIs. The query `ramsey * order 10` yielded279 small witness graphs. The entire data file is12739bytes. Exact query, source URLs, hashes, selected masks and row encodings are preserved in h3/native-receipt-n10.json and h3/native-family-receipt.json.

All censuses start from the balanced C5 blowup and root's prior invariant filters, recorded by SHA256. Their host families are required; the newly selected catalogue hosts alone are not asserted sufficient.

- n10:51030 C5 deletion leaves;21 surviving rich signatures/graph isomorphism classes. One induced/maximalized McKay19host reduces21→8; HoG19indices0(graph1655) and3(graph1701) reduce8→2→0. Full McKay census tested294140 induced/maximalized19hosts. Files h3/catalog-search-all.*, h3/hog-search.*, h3/hosts10-all.txt and h3/hog-hosts10.txt.
- n11:3288257 C5 leaves,518535 rich-filter hits,160 signatures,163 isomorphism classes, zero unknown isomorphism tests. HoG21indices0,2,3,4,5 reduce163→52→20→8→5→2. Root's subsequent413706 induced/maximalized larger HoG hosts eliminate the final2; rows/provenance copied into receipt. Root files work/1182-n11-hog-extra.*.
- n12:70313864 C5 leaves,28232295 rich-filter hits,3503 signatures,3652 isomorphism classes, zero unknown isomorphism tests. HoG23indices0,6,7,8,9,23,29 reduce3652→92→75→23→22→16→4→0, with zero unknown embedding tests. Total native runtime214.39seconds. Files h3/larger-search.cpp, h3/larger-search12.log, h3/hog-hosts12-rows.txt.

Native matching retains budget-unknown cases, so no elimination is based on timeout. Python additionally validated every selected n11/n12 host's symmetry, looplessness and triangle-freeness and generated the published upper-triangular mask encoding. These validations are reproducibility checks, not Lean certificates.

Directly replaying70million deletion leaves is too large for the present kernel checker. Agent17 is piloting a proof-producing SAT encoding for fixed C5 part allocation. Hardest n12 allocation(5,0,5,0,2) has56 allowed dense edges and threshold50. Boolean edge variables plus injective-map matrices into all blocking host complements encode the obstruction; verified RUP soundness is available in agent17's PlainRUP.lean. The remaining formal bridge and finite certificates have not been completed.

## Closed H1 audit completed

OrbitAuditProgress.lean passed exit0 in658.27seconds with no Lean errors. The final output is:

    'exact_complete_target' depends on axioms: [propext, Classical.choice, Quot.sound]

This complete run checks1310 shared ambient permutations,35 explicit K4-count representatives,2093 deletion-orbit coverage cases, both host-family base covers (75+845 qualifying subsets, with every eight-subset considered), all transport/coverage lemmas, and the final contradiction proving H1. No finite-check hypotheses remain in the final theorem. Only nonfatal style warnings were emitted.

The copied target definition is byte-identical to the published H1 after newline normalization and trimming outer blank lines. The checked core and the official-import candidate core are identical after removing diagnostic commands and blank lines. These comparisons are recorded in work/problem12/orbit-source-correspondence.json. The official source declares exactly OMA.solution at the published namespace target and passed unmodified tools/lint.py. Its official import/checker audit is still pending and should be reported separately from this closed local proof.

Files to hand off:
- work/problem12/OrbitSubmission.lean — official-import candidate,458583 raw Windows bytes /455567 LF bytes.
- work/problem12/OrbitAuditProgress.lean and OrbitAuditProgress.log — complete local closed audit and output.
- work/problem12/orbit-verification-receipt.json — exit code, runtime, axioms, source/data hashes and correspondence evidence.
- work/problem12/orbit-lint-verdict.json — official static gate passed.
- work/problem12/generate-full-orbit.py, generate-h1-orbits.py, generate-delete-orbits.py and the two h1-*-orbits.json files — reproducible generator inputs.

Candidate raw SHA256:d95a33320de9a0ea4e45cb257e92204aec6d06f2521207c36278e0e5b2d52c49. LF SHA256:1633b2f040cc1603991facfafa03b526037ff7279b4040a706ce63b6fb06411d. Full-success log SHA256:24488c2636ea259fd641181b878897ae515e4c097ce164ee45fbb33251ca0345.

The local compiler slot was explicitly released to agent17, then agent14. No commit, push or PR submission was performed by this agent. H3 remains native discovery only; this completed proof is H1 alone.


### Full-import qualification repair

The official full-output diagnostic isolated one error: `map_sdiff` became ambiguous between `Finset.map_sdiff` and `CoheytingHomClass.map_sdiff` under the full Mathlib import. The candidate and matching audit now qualify the intended theorem as `Finset.map_sdiff`. This is the only source change (7 added bytes); all finite data and numerical proofs are unchanged. `h1-import-fix-receipt.json` records exact before/after hashes. The pre-fix source corresponding to the successful 658.27-second local run is preserved separately. Official lint passes; the corrected official audit is pending.

Official acceptance receipt: `receipts/erdos1182-h1-official/verdict.json` and `inputs.json`; run https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46076051287 .
