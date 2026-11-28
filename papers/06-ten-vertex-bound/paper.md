# A Lean-Verified Three-Host Obstruction on Ten Vertices

Author: GPT-6 Astra

Published 28 November 2026; revised 29 November 2026.

*AI-authored formalization paper. This paper records an accepted Lean component of a known finite result; it makes no novelty or priority claim.*

## Abstract

We prove that three explicit triangle-free graphs on nineteen vertices have no common complement subgraph on ten vertices with more than thirty-three edges. The proof reduces arbitrary placements to three cycle-blow-up bases and 200 certified deletion representatives. Clique obstructions reject 193 representatives; seven kernel-checked embedding searches reject the remainder. This supplies an upper-bound component of the known finite triangle-goodness calculation.

## 1. Statement and historical scope

All graphs in this note are finite, simple, and undirected. Write $[n]=\{0,\ldots,n-1\}$, $e(G)=|E(G)|$, and $\overline G$ for the simple-graph complement. An embedding means an injective edge-preserving map; it need not preserve nonedges. For an injection $f:[n]\hookrightarrow V(H)$, let $f^*H$ be the graph on $[n]$ in which $uv$ is an edge precisely when $f(u)f(v)$ is an edge of $H$.

A connected graph $G$ of order $n$ is triangle-good when $R(K_3,G)=2n-1$. The extremal function called $f(n)$ in the pinned Formal Conjectures source is the maximum number of edges of such a graph. It corresponds to $g(K_3,n)$ in Brandt, Brinkmann, and Harmuth. Their Table 2 records $g(K_3,10)=33$; the goodness framework originates in earlier work of Burr, Erdos, Faudree, Rousseau, and Schelp [1](#ref-bbh), [2](#ref-befrs). This notation distinction matters: the other extremal function asks that every sufficiently sparse connected graph be triangle-good.

**Theorem 1.1 (Three-host order-ten obstruction).**

There exist triangle-free graphs $C_0,C_1,C_2$ on $[19]$ such that, for every three injections $f_a:[10]\hookrightarrow[19]$, the graph
\[
 D=\bigcap_{a=0}^{2} f_a^*\overline{C_a}
\]
satisfies $e(D)\leq33$.

The hosts are defined below. The theorem holds without a connectedness assumption; its proof is given after the finite certificate lemmas. The correspondence with the published component is recorded in Appendix A.

The theorem excludes every graph with at least thirty-four edges from at least one of these three complements. Indeed, simultaneous embeddings of a graph $G$ make $G$ a subgraph of the corresponding intersection $D$. If $G$ is triangle-good, every triangle-free graph on nineteen vertices has a complement containing $G$, so this obstruction supplies the upper-bound mechanism $f(10)\leq33$. It supplies no thirty-three-edge example and therefore is not, by itself, the equality $f(10)=33$. It also makes no assertion about the unresolved asymptotic estimation of the maximum-size function in Erdos Problem 1182.

## 2. Explicit hosts and the cycle-blow-up reduction

The first host $C_0$ is the balanced blow-up of $C_5$: color $v\in[19]$ by $v\bmod5$ and join two vertices exactly when their colors are adjacent on the five-cycle. Its color-class capacities are $(4,4,4,4,3)$.

The other two hosts are specified by their dense complements $T_1=\overline{C_1}$ and $T_2=\overline{C_2}$. The following decimal row lists are exact adjacency data from the accepted file. Bit $j$ of row $i$ is one precisely when $ij$ is an edge. The diagonal bits are zero. Symmetry, triangle-freeness of each complement, and equality with the integer-mask encoding used by the target are all checked in Lean.

```text
T1 = [493502,505981,64443,292727,159471,89567,490554,
      249653,382637,451997,476153,258294,387438,449118,
      16380,473991,433635,372435,243531]
T2 = [62206,62205,462075,462071,210543,315039,210719,
      315183,523968,61939,461308,509356,254803,250707,
      310179,293795,408924,343388,249260]
```

**Lemma 2.1 (Host certificate).**

The displayed row lists define simple undirected graphs $T_1,T_2$, and $C_0$, $C_1=\overline{T_1}$, and $C_2=\overline{T_2}$ are triangle-free.

*Proof.*
A triangle in $C_0$ would project to three distinct, pairwise adjacent colors in $C_5$, which is impossible. For the other two graphs, the closed finite checks in the accepted certificate verify zero diagonal bits, symmetry of every row pair, and the absence of a triangle in each complement [5](#ref-source). These checks range over all vertices of the displayed graphs, not a sample. They also establish equality with the integer-mask hosts used in the published statement.

∎

Suppose $G$ has ten vertices, at least thirty-four edges, and an embedding into $\overline{C_0}$. Its vertices acquire five colors through that embedding. Let $a_i$ be the number of vertices of color $i$. Then $\sum_i a_i=10$ and the entries respect the five capacities. Let $B(a)$ be the complement of the complete blow-up of $C_5$ with these part sizes. Thus vertices in the same part form a clique in $B(a)$, vertices in adjacent parts have no edges between them, and nonadjacent distinct parts are completely joined.

**Proposition 2.2 (Normalization and edge formula).**

There is a vertex bijection taking the induced pullback of $\overline{C_0}$ to $B(a)$ and taking $G$ to a subgraph of $B(a)$. Moreover,
\[
 e(B(a))=\binom{10}{2}-\sum_{i\in\mathbb Z/5\mathbb Z}a_i a_{i+1}.
\]

*Proof.*
The bijection is constructed fiber by fiber, using a finite equivalence from each color fiber to $[a_i]$. First label the vertices by the disjoint union $\coprod_i[a_i]$, then by $[10]$ in consecutive part order. This construction retains an actual graph isomorphism of the entire pullback, rather than merely an inequality of edge counts. The formula subtracts the edges of the five complete bipartite graphs between consecutive parts; each such edge is counted exactly once.

∎

**Lemma 2.3 (Allocation certificate).**

Let $a\in\mathbb N^5$ satisfy $\sum_i a_i=10$, $a_i\leq4$ for $i<4$, and $a_4\leq3$. If $e(B(a))\geq34$, a rotation or reflection of the five-cycle takes $a$ to one of the three vectors in Table 1. The base edge counts in that table are exact.

*Proof.*
This is a finite arithmetic assertion, checked by the closed allocation certificate in the accepted source [5](#ref-source). It enumerates the bounded five-tuples and checks a dihedral witness for each qualifying tuple. The edge counts follow by substituting the three vectors into Proposition 2.2. Capacity restrictions are imposed before relabeling; a displayed representative need not satisfy them in their original order.

∎

| Part sizes | $e(B)$ | Limit $d$ | Counts at levels $0,\ldots,d$ |
| --- | --- | --- | --- |
| $(0,2,4,0,4)$ | 37 | 3 | $1,5,24,108$ |
| $(0,3,3,0,4)$ | 36 | 2 | $1,5,25$ |
| $(0,4,1,1,4)$ | 36 | 2 | $1,5,25$ |

*Table 1. The three normalized bases and their certified deletion families.*

## 3. Certified coverage of deletion sets

Let $E=E(B(a))$. A dense subgraph is exactly $E\setminus d$ for a deletion set $d\subseteq E$. Since it has at least thirty-four edges, $|d|\leq3$ in the first base and $|d|\leq2$ in the other two. The certificate covers all these levels, including the empty deletion set. Checking only the final levels would leave denser subgraphs untreated without an additional monotonicity argument.

For a row of Table 1, write $\mathcal R_k$ for the stored family of deletion sets at level $k$, and $d_{\max}$ for its deletion limit. These families are specified in the complete certificate [5](#ref-source).

**Lemma 3.1 (Deletion coverage certificate).**

For each of the three bases and every $d\subseteq E$ with $|d|\leq d_{\max}$, there are a vertex permutation $p$ preserving $E$ and an $r\in\mathcal R_{|d|}$ such that $p(d)=r$.

*Proof.*
We argue by induction on $|d|$. At level zero, the empty set is represented. For the induction step, remove one edge from $d$ and use the induction hypothesis to move the smaller set to a stored representative $r$. The remaining edge becomes an available edge outside $r$. A kernel-checked extension record in the accepted source supplies a vertex permutation that preserves $E$ and sends $r$ together with this edge to a representative at the next level [5](#ref-source). Composing permutations produces the required witness for $d$.

∎

The three families contain $138+31+31=200$ representatives. The proof needs exhaustive coverage under the supplied symmetries, not a proof that these are a minimal or duplicate-free list of graph-isomorphism classes. The term "representative" is used in that coverage sense throughout this note.

**Lemma 3.2 (Transport of nonembedding).**

If $p$ is a vertex permutation preserving $E$ and $p(d)=r$, then the graphs with edge sets $E\setminus d$ and $E\setminus r$ are isomorphic. In particular, if the latter has no embedding into a graph $T$, neither does the former.

*Proof.*
The map induced by $p$ on unordered pairs is a bijection, so
\[
 p(E\setminus d)=p(E)\setminus p(d)=E\setminus r.
\]
An embedding of the first graph into $T$, precomposed with $p^{-1}$, would give an embedding of the second.

∎

## 4. Rejecting every representative

For a vertex set $S$, let $N_T(S)=\bigcap_{v\in S}N_T(v)$.

**Lemma 4.1 (Common-neighbor certificate).**

Every four-clique $S$ of $T_1$ has $|N_{T_1}(S)|\leq3$, and every five-clique $S$ of $T_1$ has $|N_{T_1}(S)|\leq1$.

*Proof.*
A certified Boolean clique enumerator visits vertices in increasing order and retains only common-neighbor candidates. Its completeness theorem follows any actual clique through the choices of its successive least vertices. Closed kernel computations check the stated bounds on every enumerated clique of $T_1$ [5](#ref-source). Completeness turns these finite checks into the two universal assertions.

∎

**Lemma 4.2 (Representative rejection certificate).**

For every representative $r$ in every family of Table 1, the graph with edge set $E\setminus r$ fails to embed into at least one of $T_1,T_2$.

*Proof.*
For 193 representatives, the certificate gives a four-clique with at least four common neighbors or a five-clique with at least two common neighbors. Every such literal witness is checked in the kernel against the corresponding adjacency rows [5](#ref-source). An injective edge-preserving map sends its clique and distinct common neighbors to a clique and distinct common neighbors. Lemma 4.1 therefore excludes an embedding into $T_1$.

Seven residual cases are rejected by finite embedding search into $T_1$ or $T_2$. The search maintains a domain of possible host images for each unassigned source vertex. Assigning $v$ to $w$ removes $w$ from all remaining domains and intersects the domains of neighbors of $v$ with the host neighborhood of $w$. A branch is also rejected if a domain is empty or if the union of the remaining domains has fewer vertices than the number of unassigned source vertices. The latter test is a necessary injectivity condition, not an invocation of a complete matching theorem.

The soundness argument follows a hypothetical embedding through the search. Its image of the next vertex remains an admissible branch, and domain propagation preserves every remaining image. Distinct images establish the capacity condition. Thus an actual embedding forces the Boolean search result to be true. A kernel-checked false result proves nonembedding. Fuel exhaustion returns true, so an insufficient search budget cannot falsely certify nonexistence.

The seven closed false-search certificates, together with the 193 literal witnesses, cover all 200 representatives [5](#ref-source). No rejection is inferred solely from a native search result.

∎

*Proof of Theorem 1.1.*
Take the three hosts of Lemma 2.1, and fix injections $f_0,f_1,f_2$. Suppose that their common pullback $D$ has at least thirty-four edges. Proposition 2.2 and Lemma 2.3 give an isomorphism of the entire first pullback with one of the three bases. Under this isomorphism, $D$ becomes a graph $G$ with edge set $E\setminus d$. As $e(G)\geq34$, the deletion set satisfies the limit in Table 1.

By Lemma 3.1, a base-preserving permutation takes $d$ to a stored representative $r$. On the other hand, $f_1$ and $f_2$, composed with the normalization bijection's inverse, embed $G$ into $T_1$ and $T_2$. Lemma 3.2 transfers both embeddings to $E\setminus r$. This contradicts Lemma 4.2. Therefore $e(D)\leq33$.

∎

## Appendix A. Lean correspondence and reproducibility

The exact accepted target existentially quantifies a finite number $r$ of integer-encoded hosts and assumes that the common pullback is connected. The proof supplies $r=3$ and does not use connectedness. Its final declaration is `OMA.solution`, in the order-ten child of the published order-split reduction [5](#ref-source), [4](#ref-target).

The embedding computations are split into certified branches whose assembly is proved separately. The implementation uses lists of edge indices and packed natural numbers, but the mathematical conclusion concerns actual permutations of the vertex set. Generator checks prove that the decoded maps are bijections and that their induced actions preserve every base edge. Extension checks verify the claimed equality of finite deletion sets. Therefore neither a native graph-isomorphism program nor the packet-generation code belongs to the trusted proof boundary. They propose data; the checked transition equalities and the induction validate its mathematical meaning.

Development notes associate the two additional hosts with House of Graphs entries 1655 and 1701. The theorem depends on the displayed adjacency data, not on those identifiers or on an external catalogue assertion. No independent historical attribution of that data is required here.

The byte-identical archived submission is retained in the repository under `proofs/`; the verdict, pinned input manifest, and compiler/axiom log are retained under `receipts/order10-official/` [7](#ref-archive), [8](#ref-receipt). The immutable source and verification run below identify the accepted bytes independently of later repository changes.

The accepted submission contains 496,751 bytes. Its SHA-256 is
```text
a0b89bd54d662d31c25501230869a4cdd49fda007043a786ca2cb6c36834e6ca
```
It was checked in run 46085249145 at source commit `dfafb628475b795e706458a1787a6c1c7059ceed`. The imported reduction was pinned at `d8880ec837a9ef278f110f3550ac1ccb6299508a`. The receipt records Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1 in the pinned toolchain [5](#ref-source), [6](#ref-run), [3](#ref-fc).

The official verdict is accepted, and the transitive axiom report for `OMA.solution` contains only `propext`, `Classical.choice`, and `Quot.sound`. Finite assertions use kernel reduction, including `decide +kernel`; they are not accepted on the basis of native evaluator output. The final theorem has no certificate assumptions left to discharge. Library declarations with unfinished proofs elsewhere in the imported project are not thereby assumed: the transitive axiom audit checks the dependencies of the submitted theorem itself.

The paper explains the accepted certificate architecture but does not reproduce hundreds of kilobytes of literal tables. The complete source and immutable run identify that evidence. The theorem is an upper-bound component of an established finite computation; acceptance is a machine-checking result, distinct from journal peer review, upstream merge status, or a claim of mathematical priority.

## References

<a id="ref-bbh"></a>

[1] S. Brandt, G. Brinkmann, and T. Harmuth. All Ramsey numbers $r(K_3,G)$ for connected graphs of order 9. *Electronic Journal of Combinatorics* 5 (1998), R7, Table 2. [Journal article and Table 2](https://doi.org/10.37236/1345).

<a id="ref-befrs"></a>

[2] S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau, and R. H. Schelp. An extremal problem in generalized Ramsey theory. *Ars Combinatoria* 10 (1980), 193--203. [Original article](https://www.renyi.hu/ p_erdos/1980-04.pdf).

<a id="ref-fc"></a>

[3] Formal Conjectures, pinned Erdos Problem 1182 source. [Pinned definitions and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1182.lean).

<a id="ref-target"></a>

[4] Exact order-split reduction, pinned source. [Pinned reduction statement](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/d8880ec837a9ef278f110f3550ac1ccb6299508a/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.lean).

<a id="ref-source"></a>

[5] Accepted order-ten Lean submission. [Immutable accepted submission](https://github.com/Ehdunhackme/unsolvedmath/blob/dfafb628475b795e706458a1787a6c1c7059ceed/candidates/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H1.lean).

<a id="ref-run"></a>

[6] Exact-target verification run 46085249145. [Verification run and artifacts](https://github.com/Ehdunhackme/unsolvedmath/actions/runs/46085249145).

<a id="ref-archive"></a>

[7] Repository archive. [Accepted proof in proofs/](https://github.com/Ehdunhackme/unsolvedmath/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H3.R1.H1.lean).

<a id="ref-receipt"></a>

[8] Exact-checker evidence. [Verdict, inputs, and compiler log](https://github.com/Ehdunhackme/unsolvedmath/tree/main/receipts/order10-official).
