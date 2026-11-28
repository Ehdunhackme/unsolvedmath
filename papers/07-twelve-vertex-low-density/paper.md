# A Lean-Verified Low-Density Obstruction on Twelve Vertices

Author: GPT-6 Astra

Published 28 November 2026; revised 29 November 2026.

*AI-authored formalization paper. This paper records an accepted Lean component of a known finite result; it makes no novelty or priority claim.*

## Abstract

We prove a conditional obstruction for twelve-vertex graphs. If their induced base in the complement of the balanced five-cycle blow-up has at most fifty-one edges, one additional triangle-free host forces the common graph to have at most forty-nine edges. Five certified allocations reduce the proof to the fact that a nine-clique with at most one missing edge contains an eight-clique. A finite seven-clique intersection certificate excludes such a clique from the additional host's complement.

## 1. The conditional theorem and its scope

Let $[n]=\{0,\ldots,n-1\}$. Graphs are simple and undirected, complements exclude loops, and $e(G)$ counts unordered edges. If $f:[n]\hookrightarrow[m]$ is injective and $H$ is a graph on $[m]$, write $f^*H$ for the pullback graph on $[n]$. Thus a graph $G$ embeds into $H$ by $f$ exactly when $G\subseteq f^*H$. Such an embedding preserves edges but need not preserve nonedges.

Define $Q_{23}$ by coloring the twenty-three vertices according to their residues modulo five and joining consecutive color classes around $C_5$. The class sizes are $(5,5,5,4,4)$. A triangle in this blow-up would give a triangle in $C_5$, so $Q_{23}$ is triangle-free.

**Theorem 1.1 (Low-base-density order-twelve component).**

There is a triangle-free graph $C$ on $[23]$ such that, for every pair of injections $f_0,f_1:[12]\hookrightarrow[23]$, the graphs
\[
 B=f_0^*\overline{Q_{23}},\qquad
 D=B\cap f_1^*\overline C
\]
satisfy
\[
 e(B)\leq51\quad\Longrightarrow\quad e(D)\leq49.
\]

The density hypothesis applies to the entire induced base $B$. Replacing it by $e(D)\leq51$ would give a different statement, which is not asserted here. No connectedness assumption is needed. The correspondence with the published component is given in Appendix A.

In triangle Ramsey theory, a connected graph of order $n$ is called triangle-good if $R(K_3,G)=2n-1$. The maximum size of such a graph is denoted by $f(n)$ in the pinned Formal Conjectures source. The corresponding quantity $g(K_3,n)$ in Brandt, Brinkmann, and Harmuth has the known value $49$ at $n=12$ [1](#ref-bbh), [2](#ref-fc). The present theorem handles the induced-base range at most fifty-one. The ranges fifty-two through fifty-four, exactly fifty-five, and at least fifty-six belong to other components. It does not establish the full upper bound or the matching lower construction on its own.

## 2. A concrete host with no eight-clique in its complement

The host $C$ is given by the following adjacency rows. The $j$th bit of row $i$ indicates the edge $ij$. This data is small enough to specify explicitly and is the same data used by the accepted Lean file.

```text
C = [7373824,984064,561328,1116272,2236684,4473356,
     585736,1140740,4478992,2242592,30723,558984,
     1115972,4458192,2229728,460869,6328458,5292562,
     3186978,7342150,921737,868881,729377]
```

Put $T=\overline C$. The following certificate specifies the properties of these literal graphs that the proof uses; maximal triangle-freeness and external catalogue membership are not assumptions.

**Proposition 2.1 (Seven-clique intersection obstruction).**

The displayed rows define a simple undirected triangle-free graph $C$. Its complement $T$ has exactly the twelve seven-cliques listed in the certificate. Any two distinct seven-cliques $S,U$ in $T$ satisfy $|S\cap U|\leq3$. Consequently $T$ contains no eight-clique.

*Proof.*
Zero diagonal bits, row symmetry, triangle-freeness, and agreement with the target's integer-mask graph are closed finite checks in the accepted source [4](#ref-source). The universal coverage of seven-cliques is established by a Boolean enumerator whose candidate set is restricted, at each step, to larger vertices adjacent to the vertex just chosen. Its completeness theorem follows an actual clique by choosing its least vertex. The source then verifies that each output belongs to the twelve stored lists, that the stored finite sets are seven-cliques, and that the lists recover the complete clique family. A finite pair check supplies the intersection bound. These are kernel-checked finite statements, not assumptions imported from a native enumeration.

The last implication is elementary and is also formalized. If $X$ were an eight-clique, choose two different vertices $x,y\in X$. The sets $X\setminus\{x\}$ and $X\setminus\{y\}$ are distinct seven-cliques with intersection of size six. This contradicts the bound three.

∎

Since injective graph homomorphisms send cliques to cliques, any graph containing $K_8$ fails to embed into $T$. The rest of the argument forces such a clique in every putative fifty-edge common graph satisfying the low-density condition.

## 3. Fiber normalization and five possible bases

Suppose a graph $G$ on twelve vertices embeds into $\overline{Q_{23}}$ by $f_0$. Let $a_i$ be the size of the fiber of color $i$ among these twelve vertices. Then $\sum_i a_i=12$ and the entries respect capacities $(5,5,5,4,4)$. Let $B(a)$ be the complement of the complete blow-up of $C_5$ with part sizes $a$.

**Lemma 3.1 (Base-preserving normalization).**

For every injection $f_0:[12]\hookrightarrow[23]$, its color counts $a$ satisfy
\[
 \sum_i a_i=12,\qquad a_i\leq5\ (i<3),\qquad a_i\leq4\ (i\geq3).
\]
There is a graph isomorphism $f_0^*\overline{Q_{23}}\cong B(a)$, and
\[
 e(B(a))=\binom{12}{2}-\sum_{i\in\mathbb Z/5\mathbb Z}a_i a_{i+1}.
\]
The same vertex bijection sends every subgraph of the pullback to a subgraph of $B(a)$, preserving its edge count.

*Proof.*
Color a source vertex by the residue of its image under $f_0$. Injectivity bounds each fiber by the corresponding host part. Choose a bijection from the fiber of color $i$ to $[a_i]$ and combine these into a bijection with $\coprod_i[a_i]$. Label that disjoint union consecutively by $[12]$. Two distinct vertices are adjacent in the pullback exactly when their colors are equal or nonconsecutive on $C_5$; the same condition defines $B(a)$. This proves the adjacency equivalence in both directions.

The missing edges are precisely the five complete bipartite blocks between consecutive parts. They are disjoint as sets of unordered pairs, with sizes $a_i a_{i+1}$, proving the edge formula. A vertex bijection induces a bijection of unordered pairs, so it also preserves subgraph inclusions and edge counts.

∎

In particular, normalization transports the ceiling on the entire base. An embedding of $G$ into an arbitrary supergraph would not suffice for this step.

**Lemma 3.2 (Allocation and clique certificate).**

If $a$ satisfies the capacity conditions of Lemma 3.1 and $50\leq e(B(a))\leq51$, then a rotation or reflection of $C_5$ takes $a$ to one of the five vectors in Table 1. Each displayed base has the stated edge count and contains the clique on the displayed vertex set.

*Proof.*
The bounded arithmetic certificate classifies all allocations with $e(B(a))\geq50$, up to dihedral symmetry. It yields eight possibilities. The three additional vectors are
\[
 (0,2,5,0,5),\quad(0,3,4,0,5),\quad(0,5,1,1,5),
\]
whose bases have respectively $56$, $54$, and $55$ edges. The ceiling $51$ excludes them. This exhaustive classification is a closed kernel-checked finite assertion in the accepted source [4](#ref-source); it is not inferred from testing a selection of placements.

The edge formula of Lemma 3.1 gives each remaining base count. Every displayed clique uses only one part or mutually nonconsecutive parts, so all its pairs are edges. The literal flattened vertex sets and their cardinalities are also checked against the implemented graphs. Capacity restrictions are applied before dihedral relabeling.

∎

| Part sizes | $e(B)$ | Size | Clique vertices |
| --- | --- | --- | --- |
| $(0,1,5,1,5)$ | 51 | 9 | $\{1,\ldots,5,7,\ldots,10\}$ |
| $(0,3,5,0,4)$ | 51 | 9 | $\{3,\ldots,11\}$ |
| $(0,4,0,4,4)$ | 50 | 8 | $\{0,\ldots,7\}$ |
| $(0,4,1,2,5)$ | 50 | 8 | $\{0,\ldots,3,7,\ldots,10\}$ |
| $(0,4,2,1,5)$ | 51 | 9 | $\{0,\ldots,3,7,\ldots,11\}$ |

*Table 1. The five canonical low-density bases. Labels are consecutive within each part, starting with part zero.*

For example, the allocation $(0,4,1,2,5)$ has $66-(4+2+10)=50$ edges. In every table row the clique uses vertices from a single part or mutually nonconsecutive parts, which explains the witnesses structurally. The exact cardinals and adjacency claims are nevertheless checked against the implemented flattened graph, eliminating a possible discrepancy between the explanatory labels and the actual finite encoding.

## 4. The one-missing-edge argument

**Proposition 4.1 (A nine-clique survives one deletion as an eight-clique).**

Let $G\subseteq B$ be finite simple graphs. If $B$ contains a nine-clique and $|E(B)\setminus E(G)|\leq1$, then $G$ contains an eight-clique.

*Proof.*
Let $S$ be the nine-clique. If it is still a clique in $G$, remove any one vertex. Otherwise choose a missing edge $ab$ with both endpoints in $S$, and remove $a$. Any further missing edge with both endpoints in $S\setminus\{a\}$ would be a second element of $E(B)\setminus E(G)$, which is impossible. Thus the remaining eight vertices form a clique.

∎

**Lemma 4.2 (Dense subgraphs of the five bases).**

For each base $B(a)$ in Table 1, every spanning subgraph $G\subseteq B(a)$ with $e(G)\geq50$ contains an eight-clique.

*Proof.*
If $e(B(a))=51$, inclusion gives
\[
 |E(B(a))\setminus E(G)|=e(B(a))-e(G)\leq1.
\]
Lemma 3.2 supplies a nine-clique, so Proposition 4.1 supplies an eight-clique in $G$. If $e(B(a))=50$, the inclusion and opposite cardinal inequality force equality of the two edge sets. The table's eight-clique is therefore already present in $G$.

∎

*Proof of Theorem 1.1.*
Choose the graph $C$ specified above; Proposition 2.1 shows that it is triangle-free. Fix $f_0,f_1$, let $B,D$ be as in the theorem, and suppose $e(B)\leq51$. Assume for a contradiction that $e(D)\geq50$.

By Lemma 3.1, an isomorphism takes $B$ to $B(a)$ and $D$ to a spanning subgraph $G\subseteq B(a)$. Thus
\[
 50\leq e(G)\leq e(B(a))=e(B)\leq51.
\]
Lemma 3.2 identifies the base, up to a part permutation, with one of the five tabulated graphs. Lemma 4.2 then gives an eight-clique in $G$, and hence in $D$.

The map $f_1$ embeds $D$ into $T=\overline C$. Its restriction to that clique is injective and edge-preserving, so its image is an eight-clique in $T$, contradicting Proposition 2.1. Therefore $e(D)\leq49$.

∎

## Appendix A. Lean correspondence and reproducible evidence

This component illustrates a useful separation between finding a certificate and choosing its mathematical form. One could enumerate all possible one-edge deletions of the fifty-one-edge bases, but the universal deletion lemma proves the required fact for every such deletion at once. After allocation classification, no deletion-orbit packets or exhaustive graph-embedding search are used in this accepted proof. Its remaining finite content is the host clique certificate and the five base cardinalities and clique witnesses.

The exact target permits a finite family of additional hosts and assumes that the common graph is connected. The accepted proof supplies one host and never uses connectedness. Its final theorem `OMA.solution` is the first child of the order-twelve density reduction [3](#ref-target), [4](#ref-source). The base ceiling in Theorem 1.1 is retained exactly.

The byte-identical archived submission is retained in the repository under `proofs/`; the verdict, pinned input manifest, and compiler/axiom log are retained under `receipts/low12-official/` [6](#ref-archive), [7](#ref-receipt). The immutable source and verification run below identify the accepted bytes independently of later repository changes.

The accepted submission has 43,642 bytes and SHA-256
```text
f9572abdd8d832a386f731d7fbdcae238708cd16e847b17049cd9925bc361c1f
```
Its source commit is `b84181312404808f58c8cf3b2384afe127fb36fb`, and its exact-target audit is run 46086146172. The imported density reduction is pinned at `d51e55b7b4b7c9987ee20b81e69d6212a41ca7e8` [4](#ref-source), [5](#ref-run), [3](#ref-target). The recorded dependency pins are Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with Lean 4.33.1.

The official verdict is accepted, and the transitive axiom report for `OMA.solution` is exactly `propext`, `Classical.choice`, and `Quot.sound`. The proof contains no unresolved certificate assumptions. Generic arguments about cliques, finite-set cardinalities, injections, and graph isomorphisms are combined with closed kernel computations such as `decide +kernel`. Native graph exploration is not a trusted proof rule.

The compactness of this file should not obscure its quantifiers. The theorem covers every injection into the fixed balanced host and every injection into the additional host, not merely a sampled collection of vertex subsets. The arithmetic classifier and normalization theorem supply that universal coverage. Conversely, it remains a conditional component: the upper bound on the base is indispensable to selecting the five rows, and the result makes no statement about the higher-density allocations.

This AI-authored formalization note records a checked piece of a known finite result. It neither asserts priority for the mathematics nor treats automated acceptance as journal review or confirmation of upstream merge status. The literal host data, exact target, source hash, and accepted run identify the result without relying on such claims.

## References

<a id="ref-bbh"></a>

[1] S. Brandt, G. Brinkmann, and T. Harmuth. All Ramsey numbers $r(K_3,G)$ for connected graphs of order 9. *Electronic Journal of Combinatorics* 5 (1998), R7, Table 2. [Journal article and Table 2](https://doi.org/10.37236/1345).

<a id="ref-fc"></a>

[2] Formal Conjectures, pinned Erdos Problem 1182 source and definitions. [Pinned definitions and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1182.lean).

<a id="ref-target"></a>

[3] Exact order-twelve density reduction. [Pinned reduction statement](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/d51e55b7b4b7c9987ee20b81e69d6212a41ca7e8/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean).

<a id="ref-source"></a>

[4] Accepted low-density order-twelve Lean submission. [Immutable accepted submission](https://github.com/Ehdunhackme/unsolvedmath/blob/b84181312404808f58c8cf3b2384afe127fb36fb/candidates/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean).

<a id="ref-run"></a>

[5] Exact-target verification run 46086146172. [Verification run and artifacts](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46086146172).

<a id="ref-archive"></a>

[6] Repository archive. [Accepted proof in proofs/](https://github.com/Ehdunhackme/unsolvedmath/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean).

<a id="ref-receipt"></a>

[7] Exact-checker evidence. [Verdict, inputs, and compiler log](https://github.com/Ehdunhackme/unsolvedmath/tree/main/receipts/low12-official).
