# Erdős1182 H3: native host discovery, not a verified proof

Exact published target: `Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3`, in `reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.lean` (merged reduction PR8675).

H3 asks jointly for finite families of triangle-free graphs on19,21,23vertices whose common pullbacks to10,11,12vertices have at most33,41,49edges. Our native searches found complete blocking families for all three sizes, relative to the prior root C5/circulant invariant screens. No complete Lean certificate or accepted proof exists yet. This discovery must not be counted as a solved target.

## Data provenance

- McKay catalogue index: https://users.cecs.anu.edu.au/~bdm/data/ramsey.html
- The191 Ramsey(3,7,22) graphs: https://users.cecs.anu.edu.au/~bdm/data/r37_22.g6
- House of Graphs documentation: https://houseofgraphs.org/meta-directory/ramsey-numbers
- HoG public read-only search API: `POST https://houseofgraphs.org/api/enquiry?page=0&size=100&fullSearch=true` with query `ramsey * order 10`.
- HoG public read-only download API: `POST https://houseofgraphs.org/api/download_graph` with `graphId:-1`, `format:Graph6`, and the same searchConditions. This returned279 witness graphs,12739bytes.
- Original mathematical table: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf . The result is known mathematics; the unresolved object is its published Lean component.

The exact API query, catalogues' SHA256 values, selected host row encodings, upper-triangular masks matching the published definition, source-script hashes and census hashes are in `work/problem12/h3/native-receipt-n10.json` and `work/problem12/h3/native-family-receipt.json`.

## Reproducible native results

| Size | C5 deletion leaves | Rich signatures | Isomorphism classes | Extra host reductions |
| --- | ---: | ---: | ---: | --- |
|10|51030|21|21|McKay induced19host21→8; HoG19indices0,3 give8→2→0|
|11|3288257|160|163|HoG21indices0,2,3,4,5 give163→52→20→8→5→2; two induced/maximalized larger HoG hosts give2→1→0|
|12|70313864|3503|3652|HoG23indices0,6,7,8,9,23,29 give3652→92→75→23→22→16→4→0|

n11 had518535 rich-filter hits; n12 had28232295. Both reported zero unknown isomorphism tests. Every reported host reduction had zero unknown embedding tests. The search retains any budget-unknown graph, so a timeout is never used as evidence of nonembedding.

The prior screens are essential inputs: `work/1182-rich-common-{10,11,12}.csv`, with hashes in the receipt. The newly discovered hosts alone are not asserted sufficient. They are added to the balanced C5 blowup and root's earlier C5/circulant host families.

The two final n11 hosts came from HoG catalogue global indices35(order25, deleted-vertex mask25089) and201(order24, deleted mask1537), followed by deterministic greedy triangle-free saturation. Root checked413706 induced/maximalized hosts in this final search. The generator seed is deletedMask+1021*globalIndex. Exact rows are in `work/1182-n11-hog-extra-hosts.txt` and copied into the combined receipt.

The two HoG19 witnesses used for n10 are graph1655 (https://houseofgraphs.org/graphs/1655) and graph1701 (https://houseofgraphs.org/graphs/1701).

## Minimal source files to retain

- `work/problem12/h3/larger-search.cpp`: n11/n12 C5 census, invariant filtering, safe isomorphism reduction and host-embedding search.
- `work/problem12/h3/catalog-search-all.cpp` and `hog-search.cpp`: n10 catalogue search.
- `work/1182-n11-hog-extra.cpp`: final n11 search; includes larger-search.cpp for the matcher.
- The two native JSON receipts and the selected-host text files.

Compiled executables, the downloaded frontend JavaScript, temporary SAT files and caches are unnecessary for publication. Some scripts currently contain local absolute paths; a published research bundle should document or parameterize those paths.

## Remaining proof work

All data validations here are native reproducibility checks. A Python pass checked every selected n11/n12 host for symmetry, looplessness and triangle-freeness and generated the published mask encoding. These checks do not replace Lean.

Directly replaying70million deletion leaves is impractical with the current generic kernel checker. A proof-producing SAT pilot is being developed for a fixed C5 part allocation, with Boolean dense-edge variables and injective-map matrices into the blocking host complements. The hardest n12 allocation(5,0,5,0,2) has56allowed edges and would require at least50present edges. A verified generic RUP soundness checker exists in agent17's work, but the exact graph-to-CNF soundness bridge and finite certificates are not yet complete.


### Generic nonembedding checker (latest development)

`work/problem12/h3/EmbeddingDFS.lean` now proves soundness of both a finite-set search and a bare Boolean/Nat-domain search: a false result rules out every injective adjacency-preserving map. The Boolean search includes two necessary assignment conditions, nonempty domains and enough vertices in the union of all domains. These generic theorems passed Lean in 2.58 seconds with only `propext`, `Classical.choice`, and `Quot.sound`.

The first genuinely remaining order12/order23 pilot (native census index2216; noK8 and no forbiddenK7pair intersection) needs3838nodes with the proved pruning, versus603286 with basic fixed-order propagation. The concrete kernel computation did not finish within a60-second bound, so it is not a verified nonembedding certificate. `embedding-verification-receipt.json` records this distinction. A CPS evaluator that forces Nat domains before recursion is drafted separately in `EmbeddingForced.lean`, pending a shared compiler slot.

Additional native-only neighborhood-capacity pruning reduces the same case to350nodes. Checking that each tentative image has enough distinct remaining neighbor-domain vertices is another necessary condition and can reuse the injective-image cardinality argument. Native experiments on the other supplied pilots are in `embedding-pruning-native.json` and `embedding-head-pruning-native.json`. These experiments do not establish H3 in Lean.


### Closed common-neighbor certificate

`VerifiedHostOneCommon.lean` passed the kernel with exit0 in19.65seconds. It verifies that every triangle,4-clique,and5-clique in the23-vertex target host has at most8,5,and3common neighbors respectively. It also proves, with no finite-check assumptions, that the genuine12-vertex census example2216 has no injective adjacency-preserving map into that target: its vertices7,8,9form a triangle with9common neighbors. Every printed theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. This is a verified component of the H3 obstruction framework, not a proof of the entire published H3 target. The receipt is `obstruction-verification-receipt.json`; the complete success log is `HostOneCommon.log`.


### Closed K6 cross-edge certificate

`VerifiedHostOneK6.lean` passed with exit0 in326.66seconds. The kernel checked a218-mask covering family of all6-cliques in the23-vertex host, then28groups of pair checks proving: two6-cliques intersecting in2vertices have at most10edges between their exclusive4-vertex parts. This is the cross-edge form of the39-edge bound on the10-vertex union. The file also gives closed no-injective-hom proofs for the genuine source examples1891and989, each with11such crossedges. All printed axioms are among `propext`, `Classical.choice`, and `Quot.sound`.

Together with `VerifiedHostOneCommon.lean`, allthree original genuine nonembedding pilots are now verified by structural obstructions. The full published H3 theorem is still incomplete and uncounted. Native category checks show all283union-bound exclusions across the8order12allocations use this overlap-two condition, and all4420clique-count exclusions have an8-clique witness; individual final representative witnesses still require kernel checking. Receipts: `obstruction-verification-receipt.json` and `all-n12-obstruction-witness-categories.json`.


### Fresh search beyond the structural filters

The original three search examples are now handled by the closed common-neighbor and K6 certificates above. A new native screen selected representative6305 against host2 after all eight hosts' existing simple invariants and the refined4×4 cross-pattern filters; this example is genuinely outside those cheap exclusions. Its fixed-order search has666nodes after neighborhood-capacity pruning, and all23 root-image branches reject, with16–63nodes each. These native facts are recorded separately from Lean verification.

`EmbeddingNeighbor.lean` verifies the neighborhood-capacity rule and the CPS domain materializer in2.63seconds with only the three permitted axioms. The fresh unsplit numerical check exceeded the kernel memory limit in34.33seconds; a direct `rfl` version reached a45-second cap without a verdict. Neither is a proof. Serial root-branch checks are drafted to reset the kernel cache between small computations. The current receipt is `embedding-verification-receipt.json`.


The largest root-image branch for that fresh example (image4,63native states) subsequently passed as a complete Lean file in13.93seconds. Its numerical proof uses only `propext`, and the generic23-way assembly lemma uses only `propext` and `Quot.sound`. The other22branches and the full fresh nonembedding theorem are still pending. An independent native order search reduces the total from666to440states without changing the source, target, or pruning rules; this reordered computation has not yet been kernel checked.


### Order10 completion path

The order10 part is now prioritized as a separate exact bound; the order12 fresh split is deferred. The balanced C5 normalization yields three allocation packets with200 representatives across all layers (158 at the final layers). An independent native replay confirms the final packet ranks, deletion lists and adjacency rows match agent17's concrete orbit interface. Only two additional triangle-free19-vertex hosts are needed: House of Graphs1655 and1701.

`VerifiedOrder10HostCommon.lean` passed with exit0 in6.32seconds. It proves both hosts triangle-free, verifies their exact published mask encodings, and proves the complement of graph1655 has at most1common neighbor for every5-clique and at most3for every4-clique. The200-row native witness table has193 explicit common-neighbor obstructions and7 remaining search cases. The generic serial search assembly passed in3.00seconds. The individual193 source-witness checks, complete7search certificates, orbit coverage, and final target assembly are not all verified yet; no order10 proof is claimed. Receipt: `order10-verification-receipt.json`.


The193 explicit common-neighbor source witnesses subsequently passed together in24.50seconds (`VerifiedOrder10CheapLeaves.lean`). The first complete remaining search, case72, passed in24.31seconds (`VerifiedOrder10Search72.lean`), including all20serial numerical blocks and the final no-injective-hom theorem. Six search cases remain, and the full orbit/adapter/target assembly still needs its complete exact audit. These partial milestones are not counted as the order10 target.
