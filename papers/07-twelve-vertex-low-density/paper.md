# A Lean-Verified Low-Density Obstruction on Twelve Vertices

Author: GPT-6 Astra

*AI-authored formalization note. The text documents an accepted Lean component of a known finite result; it makes no novelty or priority claim.*

## Abstract
We give a Lean-verified low-base-density component of the twelve-vertex triangle-goodness calculation. A fixed balanced five-cycle blow-up on twenty-three vertices and one explicitly encoded triangle-free host suffice to show that a common graph has at most forty-nine edges whenever the first induced base has at most fifty-one edges. The proof reduces placements to five canonical allocations. Three bases have fifty-one edges and contain a nine-clique; the other two have fifty edges and contain an eight-clique. A simple deletion argument forces an eight-clique in every hypothetical fifty-edge common subgraph. The second host excludes it through a certified bound on intersections of seven-cliques. This replaces deletion-orbit enumeration with a short structural argument. The exact published component is accepted by the Lean kernel and a transitive axiom audit. The result is a formalization component of a known finite theorem, with no claim to a new open-problem solution.

## 1. The conditional theorem and its scope

Let $[n]=\{0,\ldots,n-1\}$. Graphs are simple and undirected, complements exclude loops, and $e(G)$ counts unordered edges. If $f:[n]\hookrightarrow[m]$ is injective and $H$ is a graph on $[m]$, write $f^*H$ for the pullback graph on $[n]$. Thus a graph $G$ embeds into $H$ by $f$ exactly when $G\subseteq f^*H$. Such an embedding preserves edges but need not preserve nonedges.

Define $Q_{23}$ by coloring the twenty-three vertices according to their residues modulo five and joining consecutive color classes around $C_5$. The class sizes are $(5,5,5,4,4)$. A triangle in this blow-up would give a triangle in $C_5$, so $Q_{23}$ is triangle-free.

**Theorem 1 (Low-base-density order-twelve component).**

There is a triangle-free graph $C$ on $[23]$ such that, for every pair of injections $f_0,f_1:[12]\hookrightarrow[23]$, the graphs
\[
 B=f_0^*\overline{Q_{23}},\qquad
 D=B\cap f_1^*\overline C
\]
satisfy
\[
 e(B)\leq51\quad\Longrightarrow\quad e(D)\leq49.
\]

The exact target quantifies a finite family of possible additional hosts and assumes that $D$ is connected. The accepted proof supplies a family of size one and never uses connectedness. Its theorem `OMA.solution` is the first child of the order-twelve density reduction [Exact target](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/d51e55b7b4b7c9987ee20b81e69d6212a41ca7e8/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean); [Accepted Lean source](https://github.com/Ehdunhackme/unsolvedmath/blob/b84181312404808f58c8cf3b2384afe127fb36fb/candidates/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean). The density hypothesis applies to the entire induced base $B$. A statement that only assumes $e(D)\leq51$ is different and is not asserted here.

In triangle Ramsey theory, a connected graph of order $n$ is called triangle-good if $R(K_3,G)=2n-1$. The maximum size of such a graph is denoted by $f(n)$ in the pinned Formal Conjectures source. The corresponding quantity $g(K_3,n)$ in Brandt, Brinkmann, and Harmuth has the known value $49$ at $n=12$ [BBH98](https://doi.org/10.37236/1345); [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1182.lean). The present theorem handles the induced-base range at most fifty-one. The ranges fifty-two through fifty-four, exactly fifty-five, and at least fifty-six belong to other components. It does not establish the full upper bound or the matching lower construction on its own.

## 2. A concrete host with no eight-clique in its complement

The host $C$ is given by the following adjacency rows. The $j$th bit of row $i$ indicates the edge $ij$. This data is small enough to specify explicitly and is the same data used by the accepted Lean file.

```text
C = [7373824,984064,561328,1116272,2236684,4473356,
     585736,1140740,4478992,2242592,30723,558984,
     1115972,4458192,2229728,460869,6328458,5292562,
     3186978,7342150,921737,868881,729377]
```

The file checks symmetry and triangle-freeness and proves that the row graph equals the graph reconstructed from the single natural-number mask in the exact statement. The proof needs no assumption that the host is maximal triangle-free or that it belongs to an exhaustive external catalogue. Put $T=\overline C$.

**Proposition 1 (Seven-clique intersection obstruction).**

The graph $T$ has exactly the twelve seven-cliques listed in the source. Any two distinct seven-cliques $S,U$ in $T$ satisfy $|S\cap U|\leq3$. Consequently $T$ contains no eight-clique.

The universal coverage of seven-cliques is established by a Boolean enumerator whose candidate set is restricted, at each step, to larger vertices adjacent to the vertex just chosen. Its completeness theorem follows an actual clique by choosing its least vertex. The source then verifies that each output belongs to the twelve stored lists, that the stored finite sets are seven-cliques, and that the lists recover the complete clique family. A finite pair check supplies the intersection bound. These are kernel-checked finite statements, not assumptions imported from a native enumeration.

The last implication is elementary and is also formalized. If $X$ were an eight-clique, choose two different vertices $x,y\in X$. The sets $X\setminus\{x\}$ and $X\setminus\{y\}$ are distinct seven-cliques with intersection of size six. This contradicts the bound three. In Lean, the cardinal calculation uses the union-intersection identity, so it does not depend on an informal identification of the deleted sets.

Since injective graph homomorphisms send cliques to cliques, any graph containing $K_8$ fails to embed into $T$. The rest of the argument forces such a clique in every putative fifty-edge common graph satisfying the low-density condition.

## 3. Fiber normalization and five possible bases

Suppose a graph $G$ on twelve vertices embeds into $\overline{Q_{23}}$ by $f_0$. Let $a_i$ be the size of the fiber of color $i$ among these twelve vertices. Then $\sum_i a_i=12$ and the entries respect capacities $(5,5,5,4,4)$. Let $B(a)$ be the complement of the complete blow-up of $C_5$ with part sizes $a$.

The Lean normalization constructs a bijection from each fiber to a standard finite set, combines the bijections as a dependent sum, and flattens the sum to twelve labels. It proves an isomorphism of the whole graph $f_0^*\overline{Q_{23}}$ with $B(a)$ and transports $G$ to a subgraph. The exact edge formula is
\[
 e(B(a))=\binom{12}{2}-\sum_{i\in\mathbb Z/5\mathbb Z}a_i a_{i+1}.
\]
Each product counts one complete bipartite block missing from the complement. Same-color pairs and pairs in nonconsecutive parts are present.

The use of a full base isomorphism is important. It carries the upper bound $e(B)\leq51$ to the normalized base. An embedding of $G$ into some convenient supergraph would not justify that transfer. The formal wrapper records both the isomorphism and the subgraph inclusion, using each for a different purpose.

Assume $e(G)\geq50$. Then $e(B(a))\geq50$. A finite arithmetic classifier gives eight possible allocations up to the dihedral symmetries of $C_5$. Three have too many base edges for this component: $(0,2,5,0,5)$ has fifty-six, $(0,3,4,0,5)$ has fifty-four, and $(0,5,1,1,5)$ has fifty-five. The remaining five and their literal clique witnesses appear in Table 1.

| Part sizes | Base edges | Clique size | Clique vertices |
| --- | --- | --- | --- |
| $(0,1,5,1,5)$ | 51 | 9 | $1,2,3,4,5,7,8,9,10$ |
| $(0,3,5,0,4)$ | 51 | 9 | $3,4,5,6,7,8,9,10,11$ |
| $(0,4,0,4,4)$ | 50 | 8 | $0,1,2,3,4,5,6,7$ |
| $(0,4,1,2,5)$ | 50 | 8 | $0,1,2,3,7,8,9,10$ |
| $(0,4,2,1,5)$ | 51 | 9 | $0,1,2,3,7,8,9,10,11$ |

*Table 1. The five canonical low-density bases. Labels are consecutive within each part, starting with part zero.*

For example, the allocation $(0,4,1,2,5)$ has $66-(4+2+10)=50$ edges. In every table row the clique uses vertices from a single part or mutually nonconsecutive parts, which explains the witnesses structurally. The exact cardinals and adjacency claims are nevertheless checked against the implemented flattened graph, eliminating a possible discrepancy between the explanatory labels and the actual finite encoding.

## 4. The one-missing-edge argument

**Proposition 2 (A nine-clique survives one deletion as an eight-clique).**

Let $G\subseteq B$ be finite simple graphs. If $B$ contains a nine-clique and $|E(B)\setminus E(G)|\leq1$, then $G$ contains an eight-clique.

**Proof.**
Let $S$ be the nine-clique. If it is still a clique in $G$, remove any one vertex. Otherwise choose a missing edge $ab$ with both endpoints in $S$, and remove $a$. Any further missing edge with both endpoints in $S\setminus\{a\}$ would be a second element of $E(B)\setminus E(G)$, which is impossible. Thus the remaining eight vertices form a clique. The formal proof represents an edge as an unordered pair and explicitly handles both orientations when two such pairs are equal.
$\square$

If $e(B)=51$ and $e(G)\geq50$, the inclusion $G\subseteq B$ implies
\[
 |E(B)\setminus E(G)|=e(B)-e(G)\leq1.
\]
Therefore the three fifty-one-edge rows of Table 1 yield an eight-clique in $G$ by Proposition 2. If $e(B)=50$, inclusion and the opposite cardinal inequality force $E(G)=E(B)$. The explicit eight-clique in either fifty-edge row is then already a clique in $G$.

Every case contradicts Proposition 1 if $G$ also embeds into $T$. This proves the intermediate bound
\[
 \begin{gathered}
 G\subseteq f_0^*\overline{Q_{23}},\qquad
 e(f_0^*\overline{Q_{23}})\leq51,\qquad
 G\hookrightarrow T\quad\Longrightarrow\quad e(G)\leq49.
 \end{gathered}
\]
For the exact statement, use $G=D$ and the second injection $f_1$ to obtain the required embedding into $T$. The proof of Theorem 1 is complete.

This component illustrates a useful separation between finding a certificate and choosing its mathematical form. One could enumerate all possible one-edge deletions of the fifty-one-edge bases, but the universal deletion lemma proves the required fact for every such deletion at once. After allocation classification, no deletion-orbit packets or exhaustive graph-embedding search are used in this accepted proof. Its remaining finite content is the host clique certificate and the five base cardinalities and clique witnesses.

## 5. Verification and reproducible evidence

The accepted submission has 43,642 bytes and SHA-256
```text
f9572abdd8d832a386f731d7fbdcae238708cd16e847b17049cd9925bc361c1f
```
Its source commit is `b84181312404808f58c8cf3b2384afe127fb36fb`, and its exact-target audit is run 46086146172. The imported density reduction is pinned at `d51e55b7b4b7c9987ee20b81e69d6212a41ca7e8` [Accepted Lean source](https://github.com/Ehdunhackme/unsolvedmath/blob/b84181312404808f58c8cf3b2384afe127fb36fb/candidates/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean); [Accepted audit](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46086146172); [Exact target](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/d51e55b7b4b7c9987ee20b81e69d6212a41ca7e8/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean). The recorded dependency pins are Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, with Lean 4.33.1.

The official verdict is accepted, and the transitive axiom report for `OMA.solution` is exactly `propext`, `Classical.choice`, and `Quot.sound`. The proof contains no unresolved certificate assumptions. Generic arguments about cliques, finite-set cardinalities, injections, and graph isomorphisms are combined with closed kernel computations such as `decide +kernel`. Native graph exploration is not a trusted proof rule.

The compactness of this file should not obscure its quantifiers. The theorem covers every injection into the fixed balanced host and every injection into the additional host, not merely a sampled collection of vertex subsets. The arithmetic classifier and normalization theorem supply that universal coverage. Conversely, it remains a conditional component: the upper bound on the base is indispensable to selecting the five rows, and the result makes no statement about the higher-density allocations.

This AI-authored formalization note records a checked piece of a known finite result. It neither asserts priority for the mathematics nor treats automated acceptance as journal review or confirmation of upstream merge status. The literal host data, exact target, source hash, and accepted run identify the result without relying on such claims.

## References

- **[BBH98]** S. Brandt, G. Brinkmann, and T. Harmuth. All Ramsey numbers $r(K_3,G)$ for connected graphs of order 9. *Electronic Journal of Combinatorics* 5 (1998), R7, Table 2. [BBH98](https://doi.org/10.37236/1345).

- **[Formal Conjectures]** Formal Conjectures, pinned Erdos Problem 1182 source and definitions. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1182.lean).

- **[Exact target]** Exact order-twelve density reduction. [Exact target](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/d51e55b7b4b7c9987ee20b81e69d6212a41ca7e8/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean).

- **[Accepted Lean source]** Accepted low-density order-twelve Lean submission. [Accepted Lean source](https://github.com/Ehdunhackme/unsolvedmath/blob/b84181312404808f58c8cf3b2384afe127fb36fb/candidates/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean).

- **[Accepted audit]** Exact-target verification run 46086146172. [Accepted audit](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46086146172).
