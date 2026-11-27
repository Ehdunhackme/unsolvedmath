import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation


namespace Problem14
open SimpleGraph Finset

def smallCliques {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ((S.powersetCard k).filter (fun (T : Finset V) => G.IsClique (T : Set V))).card

lemma smallCliques_map {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V ↪ W) {k : ℕ} (hk : 1 < k) :
    smallCliques (univ.map f) (G.map f) k = (G.cliqueFinset k).card := by
  have eq : ((univ.map f).powersetCard k).filter (fun (T : Finset W) => (G.map f).IsClique (T : Set W)) =
      (G.map f).cliqueFinset k := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_cliqueFinset_iff]
    constructor
    · rintro ⟨⟨_, hc⟩, hcl⟩
      exact ⟨hcl, hc⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := (isNClique_map_iff hk).mp h
      exact ⟨⟨map_subset_map.mpr (subset_univ _), by simpa using hs.card_eq⟩,
        hs.map.isClique⟩
  unfold smallCliques
  rw [eq, cliqueFinset_map _ _ (by omega), card_map]

lemma edge_subset_small {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hq : q ≤ G.edgeFinset.card) :
    ∃ (E : SimpleGraph V), E ≤ G ∧ E.edgeSet.ncard = q := by
  classical
  obtain ⟨F, hFG, hF⟩ := exists_subset_card_eq hq
  let E := fromEdgeSet (F : Set (Sym2 V))
  have ef : E.edgeSet = F := by
    change (fromEdgeSet (F : Set (Sym2 V))).edgeSet = _
    rw [edgeSet_fromEdgeSet]
    apply sdiff_eq_left.mpr
    refine Set.disjoint_left.mpr ?_
    intro e he hd
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hFG he)) hd
  refine ⟨E, ?_, ?_⟩
  · apply edgeSet_subset_edgeSet.mp
    rw [ef]
    exact fun e he => mem_edgeFinset.mp (hFG he)
  · rw [ef, Set.ncard_coe_finset, hF]

lemma mapEdge_mem {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : SimpleGraph W) [DecidableRel B.Adj] (f : V ↪ W)
    (hsub : G ≤ B.comap f) :
    (G.map f).edgeFinset ⊆ B.edgeFinset ∩ (univ.map f).sym2 := by
  apply Finset.subset_inter
  · exact edgeFinset_mono ((map_le_iff_le_comap f G B).mpr hsub)
  · rw [edgeFinset_map, Finset.sym2_map]
    exact map_subset_map.mpr (by simp)

lemma smallCliques_map_general {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ W) (k : ℕ) :
    smallCliques (S.map f) (G.map f) k = smallCliques S G k := by
  unfold smallCliques
  rw [powersetCard_map, filter_map]
  rw [card_map]
  congr 1
  apply filter_congr
  intro T _
  change (G.map f).IsClique (T.map f : Set W) ↔ G.IsClique (T : Set V)
  simp

lemma neighbors_map {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ W) (v : V) :
    (S.map f).filter ((G.map f).Adj (f v)) = (S.filter (G.Adj v)).map f := by
  rw [filter_map]
  congr 1
  apply filter_congr
  intro w _
  exact SimpleGraph.map_adj_apply

def degreeCube {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v ∈ S, (S.filter (G.Adj v)).card ^ 3

def triangleMoment {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v ∈ S, (smallCliques (S.filter (G.Adj v)) G 2) ^ 2

lemma degreeCube_map {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ W) :
    degreeCube (S.map f) (G.map f) = degreeCube S G := by
  unfold degreeCube
  rw [sum_map]
  apply sum_congr rfl
  intro v _
  rw [neighbors_map, card_map]

lemma triangleMoment_map {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ W) :
    triangleMoment (S.map f) (G.map f) = triangleMoment S G := by
  unfold triangleMoment
  rw [sum_map]
  apply sum_congr rfl
  intro v _
  rw [neighbors_map, smallCliques_map_general]

lemma smallCliques_congr {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hadj : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ H.Adj u v) (k : ℕ) :
    smallCliques S G k = smallCliques S H k := by
  unfold smallCliques
  congr 1
  apply filter_congr
  intro T hT
  have hTS := (mem_powersetCard.mp hT).1
  constructor
  · intro h u hu v hv huv
    exact (hadj u (hTS hu) v (hTS hv)).mp (h hu hv huv)
  · intro h u hu v hv huv
    exact (hadj u (hTS hu) v (hTS hv)).mpr (h hu hv huv)

lemma degreeCube_congr {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hadj : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ H.Adj u v) :
    degreeCube S G = degreeCube S H := by
  apply sum_congr rfl
  intro u hu
  rw [show S.filter (G.Adj u) = S.filter (H.Adj u) from filter_congr (fun v hv => hadj u hu v hv)]

lemma triangleMoment_congr {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hadj : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ H.Adj u v) :
    triangleMoment S G = triangleMoment S H := by
  apply sum_congr rfl
  intro u hu
  rw [show S.filter (G.Adj u) = S.filter (H.Adj u) from filter_congr (fun v hv => hadj u hu v hv)]
  rw [smallCliques_congr _ G H (fun v hv w hw => hadj v (mem_filter.mp hv).1 w (mem_filter.mp hw).1)]

lemma restricted_delete_adj {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V)
    (R : Finset (Sym2 V)) (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S) :
    (fromEdgeSet (((B.edgeFinset ∩ S.sym2) \ R : Finset (Sym2 V)) : Set (Sym2 V))).Adj i j ↔
      (B.deleteEdges (R : Set (Sym2 V))).Adj i j := by
  simp only [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_inter,
    Finset.mk_mem_sym2_iff, hi, hj, and_self, and_true, deleteEdges_adj,
    mem_edgeFinset, mem_edgeSet]
  exact and_iff_left_of_imp (fun h => h.1.ne)

lemma degreeCube_delete {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V) (R : Finset (Sym2 V)) :
    degreeCube S (fromEdgeSet (((B.edgeFinset ∩ S.sym2) \ R : Finset (Sym2 V)) : Set (Sym2 V))) =
      degreeCube S (B.deleteEdges (R : Set (Sym2 V))) :=
  degreeCube_congr _ _ _ (restricted_delete_adj B S R)

lemma triangleMoment_delete {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V) (R : Finset (Sym2 V)) :
    triangleMoment S (fromEdgeSet (((B.edgeFinset ∩ S.sym2) \ R : Finset (Sym2 V)) : Set (Sym2 V))) =
      triangleMoment S (B.deleteEdges (R : Set (Sym2 V))) :=
  triangleMoment_congr _ _ _ (restricted_delete_adj B S R)

lemma invariants_of_embedding {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : SimpleGraph W) [DecidableRel B.Adj] (f : V ↪ W) (q : ℕ)
    (P : ℕ × ℕ → Prop)
    (hcheck : ∀ S : Finset W, S.card = Fintype.card V →
      ∀ F : Finset (Sym2 W), F ⊆ B.edgeFinset ∩ S.sym2 → F.card = q →
      P (degreeCube S (fromEdgeSet (F : Set (Sym2 W))),
        triangleMoment S (fromEdgeSet (F : Set (Sym2 W)))))
    (hsub : G ≤ B.comap f) (hcard : G.edgeSet.ncard = q) :
    P (degreeCube univ G, triangleMoment univ G) := by
  have hgc : G.edgeFinset.card = q := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset] at hcard
    exact hcard
  have key := hcheck (univ.map f) (by simp) (G.map f).edgeFinset
    (mapEdge_mem G B f hsub) (by rw [card_edgeFinset_map, hgc])
  simp only [coe_edgeFinset, fromEdgeSet_edgeSet] at key
  rw [degreeCube_map, triangleMoment_map] at key
  exact key

def walkMoment {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v ∈ S, (∑ w ∈ S.filter (G.Adj v), (S.filter (G.Adj w)).card)^2

def triangleIncidences {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v ∈ S, smallCliques (S.filter (G.Adj v)) G 2

lemma walkMoment_map {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ W) :
    walkMoment (S.map f) (G.map f) = walkMoment S G := by
  unfold walkMoment
  rw [sum_map]
  apply sum_congr rfl
  intro v _
  rw [neighbors_map, sum_map]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [neighbors_map, card_map]

lemma triangleIncidences_map {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ W) :
    triangleIncidences (S.map f) (G.map f) = triangleIncidences S G := by
  unfold triangleIncidences
  rw [sum_map]
  apply sum_congr rfl
  intro v _
  rw [neighbors_map, smallCliques_map_general]

def sparseSignature {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ × ℕ × ℕ :=
  (degreeCube S G, walkMoment S G, triangleIncidences S G)

lemma sparseSignature_map {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ W) :
    sparseSignature (S.map f) (G.map f) = sparseSignature S G := by
  unfold sparseSignature
  rw [degreeCube_map, walkMoment_map, triangleIncidences_map]

lemma complement_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    simp only [mem_edgeFinset, mem_edgeSet, compl_adj, mem_sdiff, top_adj]

lemma complement_edge_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 - G.edgeFinset.card := by
  rw [complement_edgeFinset, card_sdiff_of_subset (edgeFinset_mono le_top),
    card_edgeFinset_top_eq_card_choose_two]

lemma complement_lower {V W : Type*} (G : SimpleGraph V) (C : SimpleGraph W)
    (f : V ↪ W) (hsub : G ≤ Cᶜ.comap f) : C.comap f ≤ Gᶜ := by
  intro i j hc
  exact ⟨fun h => C.ne_of_adj hc (congrArg f h), fun hg => (hsub hg).2 hc⟩

lemma inducedBase_subset_mapped {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : SimpleGraph W) [DecidableRel C.Adj] (f : V ↪ W) (hsub : C.comap f ≤ H) :
    C.edgeFinset ∩ (univ.map f).sym2 ⊆ (H.map f).edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have hh := mem_inter.mp he
    have hv := Finset.mk_mem_sym2_iff.mp hh.2
    obtain ⟨x, _, rfl⟩ := mem_map.mp hv.1
    obtain ⟨y, _, rfl⟩ := mem_map.mp hv.2
    apply mem_edgeFinset.mpr
    change (H.map f).Adj (f x) (f y)
    exact SimpleGraph.map_adj_apply.mpr (hsub (mem_edgeFinset.mp hh.1))

lemma sparse_invariants_of_supergraph {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (H : SimpleGraph V) [DecidableRel H.Adj]
    (C : SimpleGraph W) [DecidableRel C.Adj] (f : V ↪ W) (q : ℕ)
    (P : ℕ × ℕ × ℕ → Prop)
    (hcheck : ∀ S : Finset W, S.card = Fintype.card V →
      ∀ F : Finset (Sym2 W), C.edgeFinset ∩ S.sym2 ⊆ F →
      F ⊆ (⊤ : SimpleGraph W).edgeFinset ∩ S.sym2 → F.card = q →
      P (sparseSignature S (fromEdgeSet (F : Set (Sym2 W)))))
    (hsub : C.comap f ≤ H) (hcard : H.edgeFinset.card = q) :
    P (sparseSignature univ H) := by
  have key := hcheck (univ.map f) (by simp) (H.map f).edgeFinset
    (inducedBase_subset_mapped H C f hsub)
    (mapEdge_mem H ⊤ f (fun _ _ hij => f.injective.ne hij.ne))
    (by rw [card_edgeFinset_map, hcard])
  simp only [coe_edgeFinset, fromEdgeSet_edgeSet] at key
  rw [sparseSignature_map] at key
  exact key

def edgeNeighbors {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (v : V) : Finset V :=
  F.biUnion (fun e => if v ∈ e then e.toFinset.erase v else ∅)

lemma mem_edgeNeighbors {V : Type*} [DecidableEq V]
    (F : Finset (Sym2 V)) (v w : V) :
    w ∈ edgeNeighbors F v ↔ (fromEdgeSet (F : Set (Sym2 V))).Adj v w := by
  constructor
  · intro h
    obtain ⟨e, he, hw⟩ := mem_biUnion.mp h
    by_cases hv : v ∈ e
    · rw [if_pos hv] at hw
      have hw' := mem_erase.mp hw
      have heq : e = s(v,w) := (Sym2.mem_and_mem_iff (Ne.symm hw'.1)).mp
        ⟨hv, (Sym2.mem_toFinset).mp hw'.2⟩
      exact (fromEdgeSet_adj _).mpr ⟨heq ▸ he, Ne.symm hw'.1⟩
    · rw [if_neg hv] at hw
      exact (notMem_empty _ hw).elim
  · intro h
    have hh := (fromEdgeSet_adj _).mp h
    apply mem_biUnion.mpr
    refine ⟨s(v,w), hh.1, ?_⟩
    rw [if_pos (by simp : v ∈ s(v,w))]
    exact mem_erase.mpr ⟨Ne.symm hh.2, (Sym2.mem_toFinset).mpr (by simp)⟩

lemma supported_neighbors {V : Type*} [DecidableEq V]
    (S : Finset V) (F : Finset (Sym2 V)) (hF : F ⊆ S.sym2) (v : V) :
    S.filter ((fromEdgeSet (F : Set (Sym2 V))).Adj v) = edgeNeighbors F v := by
  ext w
  rw [mem_filter, mem_edgeNeighbors]
  constructor
  · exact And.right
  · intro h
    exact ⟨(Finset.mk_mem_sym2_iff.mp (hF ((fromEdgeSet_adj _).mp h).1)).2, h⟩

def sparseFastSignature {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (F : Finset (Sym2 V)) : ℕ × ℕ × ℕ :=
  (∑ v ∈ S, (edgeNeighbors F v).card^3,
    ∑ v ∈ S, (∑ w ∈ edgeNeighbors F v, (edgeNeighbors F w).card)^2,
    ∑ v ∈ S, smallCliques (edgeNeighbors F v) (fromEdgeSet (F : Set (Sym2 V))) 2)

lemma sparseFastSignature_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (F : Finset (Sym2 V)) (hF : F ⊆ S.sym2) :
    sparseFastSignature S F = sparseSignature S (fromEdgeSet (F : Set (Sym2 V))) := by
  unfold sparseFastSignature sparseSignature degreeCube walkMoment triangleIncidences
  simp only [supported_neighbors S F hF]

lemma fromEdgeSet_finite_exact {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) (hF : F ⊆ (⊤ : SimpleGraph V).edgeFinset)
    [Fintype (fromEdgeSet (F : Set (Sym2 V))).edgeSet] :
    (fromEdgeSet (F : Set (Sym2 V))).edgeFinset = F := by
  have he : (fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]
    apply sdiff_eq_left.mpr
    refine Set.disjoint_left.mpr ?_
    intro e he hd
    exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hF he)) hd
  apply Finset.coe_injective
  rw [coe_edgeFinset, he]

lemma transport_sparse_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (S T : Finset V) (p : V ↪ V)
    (hst : S.map p = T)
    (hbase : (C.edgeFinset ∩ S.sym2).map p.sym2Map = C.edgeFinset ∩ T.sym2)
    (q : ℕ) (P : ℕ × ℕ × ℕ → Prop)
    (hcert : ∀ F : Finset (Sym2 V), C.edgeFinset ∩ T.sym2 ⊆ F →
      F ⊆ (⊤ : SimpleGraph V).edgeFinset ∩ T.sym2 → F.card = q →
      P (sparseSignature T (fromEdgeSet (F : Set (Sym2 V))))) :
    ∀ F : Finset (Sym2 V), C.edgeFinset ∩ S.sym2 ⊆ F →
      F ⊆ (⊤ : SimpleGraph V).edgeFinset ∩ S.sym2 → F.card = q →
      P (sparseSignature S (fromEdgeSet (F : Set (Sym2 V)))) := by
  intro F hl hu hc
  let G := fromEdgeSet (F : Set (Sym2 V))
  have he : ∀ i : Fintype G.edgeSet, @SimpleGraph.edgeFinset V G i = F := by
    intro i
    exact fromEdgeSet_finite_exact F (hu.trans inter_subset_left)
  have hl' : C.edgeFinset ∩ T.sym2 ⊆ (G.map p).edgeFinset := by
    rw [← hbase, edgeFinset_map, he]
    exact map_subset_map.mpr hl
  have hu' : (G.map p).edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset ∩ T.sym2 := by
    apply subset_inter
    · exact edgeFinset_mono le_top
    · rw [edgeFinset_map, he, ← hst, Finset.sym2_map]
      exact map_subset_map.mpr (hu.trans inter_subset_right)
  have hc' : (G.map p).edgeFinset.card = q := by rw [card_edgeFinset_map, he, hc]
  have key := hcert (G.map p).edgeFinset hl' hu' hc'
  simp only [coe_edgeFinset, fromEdgeSet_edgeSet] at key
  have hm := sparseSignature_map G S p
  rw [hst] at hm
  rwa [hm] at key

end Problem14



namespace Problem14
open SimpleGraph Finset

lemma sparseSignature_graph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G H : SimpleGraph V) (dG : DecidableRel G.Adj)
    (dH : DecidableRel H.Adj) (h : G = H) :
    @sparseSignature V _ _ S G dG = @sparseSignature V _ _ S H dH := by
  cases h
  have hd : dG = dH := Subsingleton.elim _ _
  cases hd
  rfl

structure OrbitAction {V : Type*} [DecidableEq V]
    (S : Finset V) (B : Finset (Sym2 V)) where
  perm : V ↪ V
  vertices : S.map perm = S
  base : B.map perm.sym2Map = B

structure OrbitPoint {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : Finset (Sym2 V)) (P : ℕ × ℕ × ℕ → Prop) where
  extra : Finset (Sym2 V)
  bound : P (sparseSignature S (fromEdgeSet ((B ∪ extra : Finset (Sym2 V)) : Set (Sym2 V))))

structure OrbitWitness {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : Finset (Sym2 V)) (P : ℕ × ℕ × ℕ → Prop) where
  action : OrbitAction S B
  point : OrbitPoint S B P

lemma orbitWitness_sound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B R : Finset (Sym2 V)) (P : ℕ × ℕ × ℕ → Prop)
    (w : OrbitWitness S B P)
    (hR : R.map w.action.perm.sym2Map = w.point.extra)
    (hF : B ∪ R ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    P (sparseSignature S (fromEdgeSet ((B ∪ R : Finset (Sym2 V)) : Set (Sym2 V)))) := by
  let G := fromEdgeSet ((B ∪ R : Finset (Sym2 V)) : Set (Sym2 V))
  have he : ∀ i : Fintype G.edgeSet, @SimpleGraph.edgeFinset V G i = B ∪ R := by
    intro i
    exact fromEdgeSet_finite_exact _ hF
  have hg : G.map w.action.perm =
      fromEdgeSet ((B ∪ w.point.extra : Finset (Sym2 V)) : Set (Sym2 V)) := by
    conv_lhs => rw [← fromEdgeSet_edgeSet (G.map w.action.perm), ← coe_edgeFinset]
    rw [edgeFinset_map, he, map_union, w.action.base, hR]
  have hm := sparseSignature_map G S w.action.perm
  rw [w.action.vertices] at hm
  have hg' := sparseSignature_graph_eq S _ _ inferInstance inferInstance hg
  rw [hg'] at hm
  rw [← hm]
  exact w.point.bound

lemma orbitCertificate_sound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B A : Finset (Sym2 V)) (q : ℕ)
    (P : ℕ × ℕ × ℕ → Prop) (key : Finset (Sym2 V) → ℕ)
    (lookup : ℕ → OrbitWitness S B P)
    (hA : A = ((⊤ : SimpleGraph V).edgeFinset ∩ S.sym2) \ B)
    (hcheck : ∀ R ∈ A.powersetCard (q - B.card),
      R.map (lookup (key R)).action.perm.sym2Map = (lookup (key R)).point.extra) :
    ∀ F : Finset (Sym2 V), B ⊆ F →
      F ⊆ (⊤ : SimpleGraph V).edgeFinset ∩ S.sym2 → F.card = q →
      P (sparseSignature S (fromEdgeSet (F : Set (Sym2 V)))) := by
  intro F hl hu hc
  let R := F \ B
  have hBR : B ∪ R = F := union_sdiff_of_subset hl
  have hR : R ∈ A.powersetCard (q - B.card) := by
    apply mem_powersetCard.mpr
    constructor
    · rw [hA]
      exact sdiff_subset_sdiff hu subset_rfl
    · dsimp [R]
      rw [card_sdiff_of_subset hl, hc]
  have h := orbitWitness_sound S B R P (lookup (key R)) (hcheck R hR)
    (by rw [hBR]; exact hu.trans inter_subset_left)
  rwa [hBR] at h

end Problem14


namespace Problem14
open SimpleGraph Finset

def baseEdges {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (C : SimpleGraph V) [DecidableRel C.Adj] : Finset (Sym2 V) :=
  S.sym2.filter (fun e => e ∈ C.edgeSet)

lemma baseEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (C : SimpleGraph V) [DecidableRel C.Adj] :
    baseEdges S C = C.edgeFinset ∩ S.sym2 := by
  ext e
  simp only [baseEdges, mem_filter, mem_inter, mem_edgeFinset, and_comm]

structure BasePoint {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (q : ℕ) (P : ℕ × ℕ × ℕ → Prop) where
  vertices : Finset V
  base : Finset (Sym2 V)
  base_eq : base = C.edgeFinset ∩ vertices.sym2
  bound : ∀ F : Finset (Sym2 V), base ⊆ F →
    F ⊆ (⊤ : SimpleGraph V).edgeFinset ∩ vertices.sym2 → F.card = q →
    P (sparseSignature vertices (fromEdgeSet (F : Set (Sym2 V))))

structure BaseWitness {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (q : ℕ) (P : ℕ × ℕ × ℕ → Prop) where
  perm : V ↪ V
  point : BasePoint C q P

lemma baseCertificate_sound {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (n q : ℕ)
    (P : ℕ × ℕ × ℕ → Prop) (key : Finset V → ℕ)
    (lookup : ℕ → BaseWitness C q P)
    (hcheck : ∀ S : Finset V, S.card = n → (baseEdges S C).card ≤ q →
      S.map (lookup (key S)).perm = (lookup (key S)).point.vertices ∧
      (baseEdges S C).map (lookup (key S)).perm.sym2Map = (lookup (key S)).point.base) :
    ∀ S : Finset V, S.card = n →
    ∀ F : Finset (Sym2 V), C.edgeFinset ∩ S.sym2 ⊆ F →
      F ⊆ (⊤ : SimpleGraph V).edgeFinset ∩ S.sym2 → F.card = q →
      P (sparseSignature S (fromEdgeSet (F : Set (Sym2 V)))) := by
  intro S hs F hl hu hc
  have hsmall : (baseEdges S C).card ≤ q := by
    rw [baseEdges_eq, ← hc]
    exact card_le_card hl
  have hw := hcheck S hs hsmall
  apply transport_sparse_certificate C S (lookup (key S)).point.vertices
    (lookup (key S)).perm hw.1 ?_ q P ?_ F hl hu hc
  · rw [← baseEdges_eq, hw.2, (lookup (key S)).point.base_eq]
  · intro E hel heu hec
    apply (lookup (key S)).point.bound E ?_ heu hec
    rwa [(lookup (key S)).point.base_eq]

end Problem14

namespace Problem14
open SimpleGraph Finset

def packedVertex (code : ℕ) (i : Fin 17) : Fin 17 :=
  ⟨((code >>> (5 * i.val)) % 32) % 17, Nat.mod_lt _ (by decide)⟩

def packedEmbedding (forward backward : ℕ)
    (h : Function.LeftInverse (packedVertex backward) (packedVertex forward)) : Fin 17 ↪ Fin 17 :=
  ⟨packedVertex forward, h.injective⟩

def pointFromValue {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B R : Finset (Sym2 V)) (P : ℕ × ℕ × ℕ → Prop)
    (value : ℕ × ℕ × ℕ)
    (h : B ∪ R ⊆ S.sym2 ∧ sparseFastSignature S (B ∪ R) = value ∧ P value) : OrbitPoint S B P :=
  ⟨R, by rw [← sparseFastSignature_eq _ _ h.1, h.2.1]; exact h.2.2⟩

def extensionKey {V : Type*} [DecidableEq V] (index : Sym2 V → ℕ)
    (R : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ R, (index e).choose ((R.filter (fun f => index f ≤ index e)).card)

end Problem14

namespace Problem14
open SimpleGraph Finset

def subsetUnion {V : Type*} [DecidableEq V] (I J : Finset V) (k : ℕ)
    (hd : Disjoint I J) : {T : Finset V // T ∈ J.powersetCard k} ↪ Finset V where
  toFun T := I ∪ T.val
  inj' := by
    intro S T h
    dsimp only at h
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hxi : x ∉ I := fun hi => disjoint_left.mp hd hi
        ((mem_powersetCard.mp S.property).1 hx)
      have hu : x ∈ I ∪ S.val := mem_union_right _ hx
      rw [h] at hu
      exact (mem_union.mp hu).resolve_left hxi
    · intro hx
      have hxi : x ∉ I := fun hi => disjoint_left.mp hd hi
        ((mem_powersetCard.mp T.property).1 hx)
      have hu : x ∈ I ∪ T.val := mem_union_right _ hx
      rw [← h] at hu
      exact (mem_union.mp hu).resolve_left hxi

def partDomain {V : Type*} [DecidableEq V] (I J : Finset V) (n : ℕ)
    (hd : Disjoint I J) : Finset (Finset V) :=
  (J.powersetCard (n-I.card)).attach.map (subsetUnion I J (n-I.card) hd)

lemma disjoint_subset_sdiff {V : Type*} [DecidableEq V]
    (I A U : Finset V) (hi : I ⊆ A) : Disjoint I (U \ A) := by
  apply Finset.disjoint_left.mpr
  intro x hx hu
  exact (mem_sdiff.mp hu).2 (hi hx)


lemma property_of_domains {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (A : Finset V) (P : Finset V → Prop)
    (hc : ∀ I (hi : I ⊆ A), ∀ S ∈
      partDomain I (univ \ A) n (disjoint_subset_sdiff I A univ hi), P S) :
    ∀ S : Finset V, S.card = n → P S := by
  intro S hs
  let I := S ∩ A
  let T := S \ A
  have hi : I ⊆ A := inter_subset_right
  have ht : T ∈ (univ \ A).powersetCard (n-I.card) := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · dsimp [T, I]
      rw [card_sdiff, hs, inter_comm]
  have heq : I ∪ T = S := by
    ext x
    by_cases hx : x ∈ A <;> simp [I, T, hx]
  apply hc I hi S
  apply mem_map.mpr
  exact ⟨⟨T, ht⟩, mem_attach _ _, heq⟩

end Problem14

namespace Problem14
open SimpleGraph Finset

def baseDomain {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (q : ℕ) (P : ℕ × ℕ × ℕ → Prop)
    (key : Finset V → ℕ) (lookup : ℕ → BaseWitness C q P)
    (sets : Finset (Finset V)) : Prop :=
  (sets.filter fun S => (baseEdges S C).card ≤ q ∧
    ¬ (S.map (lookup (key S)).perm = (lookup (key S)).point.vertices ∧
      (baseEdges S C).map (lookup (key S)).perm.sym2Map = (lookup (key S)).point.base)) = ∅

lemma baseDomain_sound {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (q : ℕ) (P : ℕ × ℕ × ℕ → Prop)
    (key : Finset V → ℕ) (lookup : ℕ → BaseWitness C q P)
    (sets : Finset (Finset V)) (hc : baseDomain C q P key lookup sets) :
    ∀ S ∈ sets, (baseEdges S C).card ≤ q →
      S.map (lookup (key S)).perm = (lookup (key S)).point.vertices ∧
      (baseEdges S C).map (lookup (key S)).perm.sym2Map = (lookup (key S)).point.base := by
  intro S hs hb
  by_contra hn
  rw [baseDomain, filter_eq_empty_iff] at hc
  exact hc hs ⟨hb, hn⟩

end Problem14

namespace Problem14

def fin17 (n : ℕ) : Fin 17 := ⟨n % 17, Nat.mod_lt _ (by decide)⟩

def swapDecode : ℕ → ℕ → Equiv.Perm (Fin 17)
  | 0, _ => Equiv.refl _
  | n + 1, code =>
      (Equiv.swap (fin17 (16 - n)) (fin17 ((16 - n) + code % (n + 1)))).trans
        (swapDecode n (code / (n + 1)))

def compactPerm (code : ℕ) : Fin 17 ↪ Fin 17 := (swapDecode 17 code).toEmbedding

end Problem14

namespace Problem14
open SimpleGraph Finset
abbrev pe:=compactPerm
def masks:Fin 3→ℕ:=![3794289654249960540213394811365649999491732653694874493236865398263569676450744992,3794304128205901233965105136443933563551981921148588106415553686027566907782081184,165643176072884037276740330230205787895060569518802011647374886495636132]
def host (mask:ℕ):SimpleGraph (Fin 17) where
 Adj i j:=i≠j∧mask.testBit ((min i j).val*17+(max i j).val)=true
 symm:=⟨fun i j h=>⟨h.1.symm,by simpa[min_comm j i,max_comm j i] using h.2⟩⟩
 loopless:=⟨by simp⟩
instance (mask:ℕ):DecidableRel (host mask).Adj:=fun _ _=>inferInstanceAs (Decidable (_∧_))
def rows:Fin 3→Fin 17→ℕ:=![![84640,84800,86344,35492,91296,4441,9382,4441,9382,13323,35664,13323,35492,35664,32791,95240,32791],![10912,13120,43080,21124,13472,16721,66598,65817,33954,33803,2896,21509,34842,16407,75816,70404,49344],![51876,117072,69977,51876,9382,69977,9382,69977,9382,78857,52048,13323,51876,52048,13323,13323,678]]
def rs:∀a:Fin 3,∀i j:Fin 17,(rows a i).testBit j.val=(rows a j).testBit i.val:=by decide +kernel
def rl:∀a:Fin 3,∀i:Fin 17,(rows a i).testBit i.val=false:=by decide +kernel
def CH (a:Fin 3):SimpleGraph (Fin 17) where
 Adj i j:=(rows a i).testBit j.val=true
 symm:=⟨fun i j h=>(rs a j i).trans h⟩
 loopless:=⟨fun i h=>Bool.false_ne_true ((rl a i).symm.trans h)⟩
instance (a:Fin 3):DecidableRel (CH a).Adj:=fun _ _=>inferInstanceAs (Decidable (_=true))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def CH_eq:∀a:Fin 3,CH a=host (masks a):=by
 have h:∀a:Fin 3,∀i j:Fin 17,(CH a).Adj i j↔(host (masks a)).Adj i j:=by decide +kernel
 intro a;ext i j;exact h a i j
def sp0:List (ℕ×ℕ×ℕ):=[(58,106,0),(58,114,3),(64,128,0),(70,118,0),(70,126,0),(70,134,0),(70,142,0),(76,148,3),(76,156,0),(82,136,0),(82,152,0),(82,160,0),(82,184,6),(88,172,0),(88,180,0),(88,182,0),(88,192,0),(88,196,3),(88,196,6),(94,210,0),(94,214,0),(94,214,3),(94,218,9),(100,144,0),(100,168,0),(100,198,0),(100,202,0),(100,206,6),(100,234,6),(106,202,0),(106,238,0),(106,244,0),(106,254,0),(106,262,3),(106,266,6),(112,240,0),(118,214,0),(118,222,0),(118,254,6),(118,288,6),(118,336,12),(124,204,0),(124,276,3),(124,292,6),(124,328,0),(136,296,0),(136,308,3),(136,316,6)]
def sp1:List (ℕ×ℕ×ℕ):=[(58,106,0),(58,106,3),(58,108,0),(58,114,0),(58,114,3),(64,128,0),(64,128,3),(70,116,0),(70,118,0),(70,120,0),(70,122,3),(70,124,0),(70,126,0),(70,126,3),(70,128,0),(70,130,0),(70,132,0),(70,132,3),(70,134,0),(70,134,6),(70,136,3),(70,140,0),(70,142,0),(70,142,3),(76,148,0),(76,148,3),(76,154,0),(76,156,0),(76,156,3),(82,138,0),(82,138,3),(82,142,0),(82,144,0),(82,146,0),(82,148,0),(82,150,0),(82,152,0),(82,152,3),(82,154,0),(82,156,0),(82,158,0),(82,158,3),(82,160,0),(82,162,3),(82,164,0),(82,166,0),(82,166,3),(82,170,3),(82,176,3),(82,184,0),(82,184,6),(82,188,3),(88,168,0),(88,168,6),(88,172,0),(88,174,0),(88,176,0),(88,176,3),(88,180,0),(88,182,0),(88,184,0),(88,184,3),(88,188,0),(88,188,3),(88,192,3),(88,196,0),(88,196,3),(88,196,6),(88,200,0),(88,200,6),(88,202,3),(94,166,0),(94,186,0),(94,186,3),(94,190,3),(94,202,3),(94,208,0),(94,214,0),(94,226,6),(100,162,0),(100,166,3),(100,172,0),(100,174,0),(100,178,3),(100,180,0),(100,184,0),(100,188,3),(100,196,3),(100,198,0),(100,208,0),(100,210,3),(100,212,6),(100,218,3),(100,226,3),(100,230,0),(100,232,3),(100,238,3),(100,250,6),(106,198,0),(106,202,3),(106,210,0),(106,214,3),(106,226,3),(106,242,0),(106,252,3),(106,254,3),(106,262,3),(112,188,0),(112,192,0),(112,202,0),(112,208,3),(112,216,3),(112,218,3),(112,232,0),(112,240,3),(112,246,6),(112,280,6),(112,328,12),(118,228,0),(118,230,3),(118,242,3),(118,246,3),(118,256,3),(118,262,6),(118,274,6),(118,328,6),(124,244,3),(124,284,3),(130,272,3),(130,302,6),(136,362,9),(154,234,0),(154,254,3),(160,284,3),(160,304,6)]
def AP (a:ℕ)(v:ℕ×ℕ×ℕ):Prop:=if a=0 then v∈sp0 else if a=1 then v∈sp1 else ¬(v∈sp0∧v∈sp1)
instance (a:ℕ)(v:ℕ×ℕ×ℕ):Decidable (AP a v):=by unfold AP;infer_instance
namespace N0_0
def s:Finset (Fin 17):={0,1,2,3,4,5,10,12,13}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(2,3),s(2,12),s(3,5),s(4,5),s(4,10),s(4,13),s(5,12)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (118,222,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,0,0,6,0,7,8,0,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,12),s(0,13),s(1,2),s(1,3),s(1,4),s(1,5),s(1,10),s(1,12),s(1,13),s(2,4),s(2,5),s(2,10),s(2,13),s(3,4),s(3,10),s(3,12),s(3,13),s(4,12),s(5,10),s(5,13),s(10,12),s(10,13),s(12,13)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_0
namespace N0_1
def s:Finset (Fin 17):={0,1,2,3,4,6,8,12,15}
def b:Finset (Sym2 (Fin 17)):={s(1,6),s(1,8),s(2,3),s(2,6),s(2,8),s(2,12),s(3,15),s(12,15)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (112,240,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,0,5,0,6,0,0,0,7,0,0,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,6),s(0,8),s(0,12),s(0,15),s(1,2),s(1,3),s(1,4),s(1,12),s(1,15),s(2,4),s(2,15),s(3,4),s(3,6),s(3,8),s(3,12),s(4,6),s(4,8),s(4,12),s(4,15),s(6,8),s(6,12),s(6,15),s(8,12),s(8,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_1
namespace N0_2
def s:Finset (Fin 17):={0,1,2,3,4,10,12,13,14}
def b:Finset (Sym2 (Fin 17)):={s(0,14),s(1,14),s(2,3),s(2,12),s(2,14),s(4,10),s(4,13),s(4,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (124,204,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,0,0,0,0,0,5,0,6,7,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,12),s(0,13),s(1,2),s(1,3),s(1,4),s(1,10),s(1,12),s(1,13),s(2,4),s(2,10),s(2,13),s(3,4),s(3,10),s(3,12),s(3,13),s(3,14),s(4,12),s(10,12),s(10,13),s(10,14),s(12,13),s(12,14),s(13,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_2
namespace N0_3
def s:Finset (Fin 17):={0,1,2,3,5,7,10,12,13}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,7),s(2,3),s(2,12),s(3,5),s(3,7),s(5,12),s(7,12)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (124,328,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,0,4,0,5,0,0,6,0,7,8,0,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,10),s(0,12),s(0,13),s(1,2),s(1,3),s(1,5),s(1,7),s(1,10),s(1,12),s(1,13),s(2,5),s(2,7),s(2,10),s(2,13),s(3,10),s(3,12),s(3,13),s(5,7),s(5,10),s(5,13),s(7,10),s(7,13),s(10,12),s(10,13),s(12,13)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_3
namespace N0_4
def s:Finset (Fin 17):={0,1,2,3,5,7,10,13,14}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,7),s(0,14),s(1,14),s(2,3),s(2,14),s(3,5),s(3,7)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (106,238,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,0,4,0,5,0,0,6,0,0,7,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,10),s(0,13),s(1,2),s(1,3),s(1,5),s(1,7),s(1,10),s(1,13),s(2,5),s(2,7),s(2,10),s(2,13),s(3,10),s(3,13),s(3,14),s(5,7),s(5,10),s(5,13),s(5,14),s(7,10),s(7,13),s(7,14),s(10,13),s(10,14),s(13,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_4
namespace N0_5
def s:Finset (Fin 17):={0,1,2,3,10,12,13,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,14),s(0,16),s(1,14),s(1,16),s(2,3),s(2,12),s(2,14),s(2,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (136,296,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,0,0,0,0,0,0,4,0,5,6,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,10),s(0,12),s(0,13),s(1,2),s(1,3),s(1,10),s(1,12),s(1,13),s(2,10),s(2,13),s(3,10),s(3,12),s(3,13),s(3,14),s(3,16),s(10,12),s(10,13),s(10,14),s(10,16),s(12,13),s(12,14),s(12,16),s(13,14),s(13,16),s(14,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_5
namespace N0_6
def s:Finset (Fin 17):={0,1,3,5,7,10,12,13,14}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,7),s(0,14),s(1,14),s(3,5),s(3,7),s(5,12),s(7,12)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (106,254,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,0,2,0,3,0,4,0,0,5,0,6,7,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,3),s(0,10),s(0,12),s(0,13),s(1,3),s(1,5),s(1,7),s(1,10),s(1,12),s(1,13),s(3,10),s(3,12),s(3,13),s(3,14),s(5,7),s(5,10),s(5,13),s(5,14),s(7,10),s(7,13),s(7,14),s(10,12),s(10,13),s(10,14),s(12,13),s(12,14),s(13,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_6
namespace N0_7
def s:Finset (Fin 17):={0,1,3,5,10,12,13,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,14),s(0,16),s(1,14),s(1,16),s(3,5),s(5,12)}
def a0:OrbitAction s b:=⟨(pe 118562476032000),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 118774194739200),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 211718707200),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 118562476068720),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 118774194775920),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 36720),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (136,316,6) (by decide +kernel)
def p1:=mk {s(0,3)} (124,276,3) (by decide +kernel)
def p2:=mk {s(0,10)} (118,222,0) (by decide +kernel)
def p3:=mk {s(1,3)} (106,238,0) (by decide +kernel)
def p4:=mk {s(1,5)} (136,296,0) (by decide +kernel)
def p5:=mk {s(1,10)} (100,198,0) (by decide +kernel)
def p6:=mk {s(3,10)} (88,180,0) (by decide +kernel)
def p7:=mk {s(3,12)} (94,214,3) (by decide +kernel)
def p8:=mk {s(3,14)} (106,244,0) (by decide +kernel)
def p9:=mk {s(5,10)} (118,214,0) (by decide +kernel)
def p10:=mk {s(5,14)} (136,308,3) (by decide +kernel)
def p11:=mk {s(10,13)} (82,160,0) (by decide +kernel)
def p12:=mk {s(10,14)} (100,202,0) (by decide +kernel)
def p13:=mk {s(14,16)} (118,288,6) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,0,2,0,3,0,0,0,0,4,0,5,6,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 22046628753181997457679946087420667398538840427800340850156349948032 else 27729480)) >>> (7*(k%32)))%128
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨(if (c/16)<3 then (if (c/16)<1 then a0 else (if (c/16)<2 then a1 else a2)) else (if (c/16)<5 then (if (c/16)<4 then a3 else a4) else (if (c/16)<6 then a5 else a6))),(if (c%16)<7 then (if (c%16)<3 then (if (c%16)<1 then p0 else (if (c%16)<2 then p1 else p2)) else (if (c%16)<5 then (if (c%16)<4 then p3 else p4) else (if (c%16)<6 then p5 else p6))) else (if (c%16)<10 then (if (c%16)<8 then p7 else (if (c%16)<9 then p8 else p9)) else (if (c%16)<12 then (if (c%16)<11 then p10 else p11) else (if (c%16)<13 then p12 else p13))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,3),s(0,10),s(0,12),s(0,13),s(1,3),s(1,5),s(1,10),s(1,12),s(1,13),s(3,10),s(3,12),s(3,13),s(3,14),s(3,16),s(5,10),s(5,13),s(5,14),s(5,16),s(10,12),s(10,13),s(10,14),s(10,16),s(12,13),s(12,14),s(12,16),s(13,14),s(13,16),s(14,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_7
namespace N0_8
def s:Finset (Fin 17):={0,3,6,8,10,12,13,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,14),s(0,16),s(6,10),s(6,13),s(8,10),s(8,13)}
def a0:OrbitAction s b:=⟨(pe 118562476032000),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 118774194739200),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 118562493853440),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 118774212560640),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 118567412570880),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 118776217472640),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 118779131278080),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 118564498765440),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 118562476068720),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 118774194775920),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 118562493890160),by decide +kernel,by decide +kernel⟩
def a11:OrbitAction s b:=⟨(pe 118774212597360),by decide +kernel,by decide +kernel⟩
def a12:OrbitAction s b:=⟨(pe 118567412607600),by decide +kernel,by decide +kernel⟩
def a13:OrbitAction s b:=⟨(pe 118776217509360),by decide +kernel,by decide +kernel⟩
def a14:OrbitAction s b:=⟨(pe 118779131314800),by decide +kernel,by decide +kernel⟩
def a15:OrbitAction s b:=⟨(pe 118564498802160),by decide +kernel,by decide +kernel⟩
def a16:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a17:OrbitAction s b:=⟨(pe 211718707200),by decide +kernel,by decide +kernel⟩
def a18:OrbitAction s b:=⟨(pe 17821440),by decide +kernel,by decide +kernel⟩
def a19:OrbitAction s b:=⟨(pe 211736528640),by decide +kernel,by decide +kernel⟩
def a20:OrbitAction s b:=⟨(pe 4936538880),by decide +kernel,by decide +kernel⟩
def a21:OrbitAction s b:=⟨(pe 213741440640),by decide +kernel,by decide +kernel⟩
def a22:OrbitAction s b:=⟨(pe 216655246080),by decide +kernel,by decide +kernel⟩
def a23:OrbitAction s b:=⟨(pe 2022733440),by decide +kernel,by decide +kernel⟩
def a24:OrbitAction s b:=⟨(pe 36720),by decide +kernel,by decide +kernel⟩
def a25:OrbitAction s b:=⟨(pe 211718743920),by decide +kernel,by decide +kernel⟩
def a26:OrbitAction s b:=⟨(pe 17858160),by decide +kernel,by decide +kernel⟩
def a27:OrbitAction s b:=⟨(pe 211736565360),by decide +kernel,by decide +kernel⟩
def a28:OrbitAction s b:=⟨(pe 4936575600),by decide +kernel,by decide +kernel⟩
def a29:OrbitAction s b:=⟨(pe 213741477360),by decide +kernel,by decide +kernel⟩
def a30:OrbitAction s b:=⟨(pe 216655282800),by decide +kernel,by decide +kernel⟩
def a31:OrbitAction s b:=⟨(pe 2022770160),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 0 v):OrbitPoint s b (AP 0):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,3),s(0,6)} (118,214,0) (by decide +kernel)
def p1:=mk {s(0,3),s(0,12)} (100,144,0) (by decide +kernel)
def p2:=mk {s(0,3),s(3,6)} (88,172,0) (by decide +kernel)
def p3:=mk {s(0,3),s(3,12)} (70,118,0) (by decide +kernel)
def p4:=mk {s(0,3),s(3,14)} (76,148,3) (by decide +kernel)
def p5:=mk {s(0,3),s(6,8)} (100,206,6) (by decide +kernel)
def p6:=mk {s(0,3),s(6,12)} (82,136,0) (by decide +kernel)
def p7:=mk {s(0,3),s(6,14)} (88,172,0) (by decide +kernel)
def p8:=mk {s(0,3),s(12,14)} (70,118,0) (by decide +kernel)
def p9:=mk {s(0,3),s(14,16)} (76,148,3) (by decide +kernel)
def p10:=mk {s(0,6),s(0,8)} (136,296,0) (by decide +kernel)
def p11:=mk {s(0,6),s(0,10)} (136,308,3) (by decide +kernel)
def p12:=mk {s(0,6),s(3,6)} (118,222,0) (by decide +kernel)
def p13:=mk {s(0,6),s(3,8)} (100,198,0) (by decide +kernel)
def p14:=mk {s(0,6),s(3,10)} (100,202,0) (by decide +kernel)
def p15:=mk {s(0,6),s(3,12)} (82,160,0) (by decide +kernel)
def p16:=mk {s(0,6),s(3,14)} (88,180,0) (by decide +kernel)
def p17:=mk {s(0,6),s(6,8)} (136,316,6) (by decide +kernel)
def p18:=mk {s(0,6),s(6,14)} (124,276,3) (by decide +kernel)
def p19:=mk {s(0,6),s(8,14)} (106,238,0) (by decide +kernel)
def p20:=mk {s(0,6),s(10,13)} (118,288,6) (by decide +kernel)
def p21:=mk {s(0,6),s(10,14)} (106,244,0) (by decide +kernel)
def p22:=mk {s(0,6),s(14,16)} (94,214,3) (by decide +kernel)
def p23:=mk {s(3,6),s(3,8)} (88,192,0) (by decide +kernel)
def p24:=mk {s(3,6),s(3,10)} (88,196,3) (by decide +kernel)
def p25:=mk {s(3,6),s(3,12)} (70,134,0) (by decide +kernel)
def p26:=mk {s(3,6),s(3,14)} (76,156,0) (by decide +kernel)
def p27:=mk {s(3,6),s(6,8)} (118,254,6) (by decide +kernel)
def p28:=mk {s(3,6),s(6,12)} (100,168,0) (by decide +kernel)
def p29:=mk {s(3,6),s(6,14)} (106,202,0) (by decide +kernel)
def p30:=mk {s(3,6),s(8,12)} (82,152,0) (by decide +kernel)
def p31:=mk {s(3,6),s(8,14)} (88,180,0) (by decide +kernel)
def p32:=mk {s(3,6),s(10,12)} (82,152,0) (by decide +kernel)
def p33:=mk {s(3,6),s(10,13)} (100,234,6) (by decide +kernel)
def p34:=mk {s(3,6),s(10,14)} (88,182,0) (by decide +kernel)
def p35:=mk {s(3,6),s(12,14)} (70,126,0) (by decide +kernel)
def p36:=mk {s(3,6),s(14,16)} (76,148,3) (by decide +kernel)
def p37:=mk {s(3,12),s(3,14)} (58,106,0) (by decide +kernel)
def p38:=mk {s(3,12),s(6,8)} (82,184,6) (by decide +kernel)
def p39:=mk {s(3,12),s(6,14)} (70,142,0) (by decide +kernel)
def p40:=mk {s(3,12),s(14,16)} (58,114,3) (by decide +kernel)
def p41:=mk {s(3,14),s(3,16)} (64,128,0) (by decide +kernel)
def p42:=mk {s(3,14),s(6,8)} (88,196,6) (by decide +kernel)
def p43:=mk {s(3,14),s(6,14)} (88,180,0) (by decide +kernel)
def p44:=mk {s(3,14),s(6,16)} (76,156,0) (by decide +kernel)
def p45:=mk {s(3,14),s(12,14)} (70,118,0) (by decide +kernel)
def p46:=mk {s(3,14),s(12,16)} (58,106,0) (by decide +kernel)
def p47:=mk {s(3,14),s(14,16)} (76,148,3) (by decide +kernel)
def p48:=mk {s(6,8),s(6,14)} (124,292,6) (by decide +kernel)
def p49:=mk {s(6,8),s(10,13)} (118,336,12) (by decide +kernel)
def p50:=mk {s(6,8),s(10,14)} (106,266,6) (by decide +kernel)
def p51:=mk {s(6,8),s(14,16)} (94,218,9) (by decide +kernel)
def p52:=mk {s(6,14),s(6,16)} (112,240,0) (by decide +kernel)
def p53:=mk {s(6,14),s(8,14)} (106,254,0) (by decide +kernel)
def p54:=mk {s(6,14),s(8,16)} (94,210,0) (by decide +kernel)
def p55:=mk {s(6,14),s(10,14)} (106,262,3) (by decide +kernel)
def p56:=mk {s(6,14),s(10,16)} (94,214,0) (by decide +kernel)
def p57:=mk {s(6,14),s(14,16)} (94,214,3) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,0,0,2,0,3,0,4,0,5,6,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<320 then (if k<160 then (if k<64 then (if k<32 then 1209770575945173856327699105567283176007981654631152177776006215608376834992388075257456011710484130824192 else 111987237283717583751625186389905410742606109900872516948242332332991068535630296250874407262002883490310) else (if k<96 then 2329929617861468832803408263422456987169813736340285755098526316411737928279831388562823067236998289344665 else (if k<128 then 615443522602622976306760537491490249394243526426489287490035867293255196475728 else 7805363295657229935945568277530673583684130085910075157259780397887662409646080))) else (if k<224 then (if k<192 then 80646122289592659507517211561738265763358687393598062892360116238947685840901118921635092730650843676672 else 10200315621520237168663201473542863654105044739527264479379) else (if k<256 then 171067133252342556833602222893497344185247835803875229013129455112286649710794418364969123840 else (if k<288 then 5338227253263174120619281516236543824771026263636558767128089832294741920267038946872693880034767776251904 else 815267666073245821294665615672110168123622942147365533538265010865772885475782994658089290987565574610402)))) else (if k<480 then (if k<384 then (if k<352 then 1171182985450365167764579826631376484870426867339339464831140379362540786738207820550772776470678155034677 else 6109480418098128936250143494031127120451566849563896276152123394599478090169023459937831487173335592509460) else (if k<416 then 725751662990337602398552711692917704776105147583641251120457174162935706119409043124262957703693709869056 else (if k<448 then 1560737119989873143915974658715210355661517530464165711750744002246780427454743949948223339145007748167965 else 208396160888837223257692823587766997131192378437411051494222711299999859292562554353710529902224019758947))) else (if k<544 then (if k<512 then 2481736196741270980081471803287734608495995636175263525850873955870590256172002462308067953736552965735978 else 5098456674483858827638226528208010339736511885476266493678675623891624560872252729195399134467728086192128) else (if k<576 then 1629090959744107306753949396313755894031426095717974201306407909718245305339456433043973144845294184370176 else (if k<608 then 1594786058399227247939076547932190732111457632887096321754783453368148434810929536040446575438372639080562 else 1303340327254703450547608481970206256261124827685889941048795490192292911)))))) >>> (11*(k%32)))%2048
def l (k:ℕ):OrbitWitness s b (AP 0):=let c:=t k;⟨(if (c/64)<16 then (if (c/64)<8 then (if (c/64)<4 then (if (c/64)<2 then (if (c/64)<1 then a0 else a1) else (if (c/64)<3 then a2 else a3)) else (if (c/64)<6 then (if (c/64)<5 then a4 else a5) else (if (c/64)<7 then a6 else a7))) else (if (c/64)<12 then (if (c/64)<10 then (if (c/64)<9 then a8 else a9) else (if (c/64)<11 then a10 else a11)) else (if (c/64)<14 then (if (c/64)<13 then a12 else a13) else (if (c/64)<15 then a14 else a15)))) else (if (c/64)<24 then (if (c/64)<20 then (if (c/64)<18 then (if (c/64)<17 then a16 else a17) else (if (c/64)<19 then a18 else a19)) else (if (c/64)<22 then (if (c/64)<21 then a20 else a21) else (if (c/64)<23 then a22 else a23))) else (if (c/64)<28 then (if (c/64)<26 then (if (c/64)<25 then a24 else a25) else (if (c/64)<27 then a26 else a27)) else (if (c/64)<30 then (if (c/64)<29 then a28 else a29) else (if (c/64)<31 then a30 else a31))))),(if (c%64)<29 then (if (c%64)<14 then (if (c%64)<7 then (if (c%64)<3 then (if (c%64)<1 then p0 else (if (c%64)<2 then p1 else p2)) else (if (c%64)<5 then (if (c%64)<4 then p3 else p4) else (if (c%64)<6 then p5 else p6))) else (if (c%64)<10 then (if (c%64)<8 then p7 else (if (c%64)<9 then p8 else p9)) else (if (c%64)<12 then (if (c%64)<11 then p10 else p11) else (if (c%64)<13 then p12 else p13)))) else (if (c%64)<21 then (if (c%64)<17 then (if (c%64)<15 then p14 else (if (c%64)<16 then p15 else p16)) else (if (c%64)<19 then (if (c%64)<18 then p17 else p18) else (if (c%64)<20 then p19 else p20))) else (if (c%64)<25 then (if (c%64)<23 then (if (c%64)<22 then p21 else p22) else (if (c%64)<24 then p23 else p24)) else (if (c%64)<27 then (if (c%64)<26 then p25 else p26) else (if (c%64)<28 then p27 else p28))))) else (if (c%64)<43 then (if (c%64)<36 then (if (c%64)<32 then (if (c%64)<30 then p29 else (if (c%64)<31 then p30 else p31)) else (if (c%64)<34 then (if (c%64)<33 then p32 else p33) else (if (c%64)<35 then p34 else p35))) else (if (c%64)<39 then (if (c%64)<37 then p36 else (if (c%64)<38 then p37 else p38)) else (if (c%64)<41 then (if (c%64)<40 then p39 else p40) else (if (c%64)<42 then p41 else p42)))) else (if (c%64)<50 then (if (c%64)<46 then (if (c%64)<44 then p43 else (if (c%64)<45 then p44 else p45)) else (if (c%64)<48 then (if (c%64)<47 then p46 else p47) else (if (c%64)<49 then p48 else p49))) else (if (c%64)<54 then (if (c%64)<52 then (if (c%64)<51 then p50 else p51) else (if (c%64)<53 then p52 else p53)) else (if (c%64)<56 then (if (c%64)<55 then p54 else p55) else (if (c%64)<57 then p56 else p57))))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,6),s(0,8),s(0,10),s(0,12),s(0,13),s(3,6),s(3,8),s(3,10),s(3,12),s(3,13),s(3,14),s(3,16),s(6,8),s(6,12),s(6,14),s(6,16),s(8,12),s(8,14),s(8,16),s(10,12),s(10,13),s(10,14),s(10,16),s(12,13),s(12,14),s(12,16),s(13,14),s(13,16),s(14,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 2).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 0 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 0) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 2).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 0) 8 (AP 0):=⟨s,b,by decide +kernel,f⟩
end N0_8
namespace N1_0
def s:Finset (Fin 17):={0,1,2,3,4,5,7,10,15}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,7),s(2,3),s(2,15),s(3,7),s(4,5),s(4,7),s(4,10)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (88,182,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,6,0,0,7,0,0,0,0,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,15),s(1,2),s(1,3),s(1,4),s(1,5),s(1,7),s(1,10),s(1,15),s(2,4),s(2,5),s(2,7),s(2,10),s(3,4),s(3,5),s(3,10),s(3,15),s(4,15),s(5,7),s(5,10),s(5,15),s(7,10),s(7,15),s(10,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_0
namespace N1_1
def s:Finset (Fin 17):={0,1,2,3,4,5,7,10,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,7),s(2,3),s(3,7),s(4,5),s(4,7),s(4,10),s(7,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (118,228,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,6,0,0,7,0,0,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,7),s(1,10),s(1,16),s(2,4),s(2,5),s(2,7),s(2,10),s(2,16),s(3,4),s(3,5),s(3,10),s(3,16),s(4,16),s(5,7),s(5,10),s(5,16),s(7,10),s(10,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_1
namespace N1_2
def s:Finset (Fin 17):={0,1,2,3,4,5,8,9,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,9),s(1,8),s(1,9),s(2,3),s(3,9),s(4,5),s(5,8)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (88,176,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,6,7,0,0,0,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,8),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,16),s(2,4),s(2,5),s(2,8),s(2,9),s(2,16),s(3,4),s(3,5),s(3,8),s(3,16),s(4,8),s(4,9),s(4,16),s(5,9),s(5,16),s(8,9),s(8,16),s(9,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_2
namespace N1_3
def s:Finset (Fin 17):={0,1,2,3,4,5,8,10,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(1,8),s(2,3),s(4,5),s(4,10),s(5,8),s(8,10)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 272),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 2570401),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 2570673),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (88,200,0) (by decide +kernel)
def p1:=mk {s(0,2)} (88,182,0) (by decide +kernel)
def p2:=mk {s(0,4)} (100,232,3) (by decide +kernel)
def p3:=mk {s(0,8)} (118,256,3) (by decide +kernel)
def p4:=mk {s(0,10)} (100,230,0) (by decide +kernel)
def p5:=mk {s(0,16)} (82,166,0) (by decide +kernel)
def p6:=mk {s(2,4)} (100,208,0) (by decide +kernel)
def p7:=mk {s(2,5)} (118,228,0) (by decide +kernel)
def p8:=mk {s(2,16)} (82,152,0) (by decide +kernel)
def p9:=mk {s(4,8)} (130,302,6) (by decide +kernel)
def p10:=mk {s(4,16)} (94,186,0) (by decide +kernel)
def p11:=mk {s(5,16)} (112,202,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,6,0,7,0,0,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 4021507804309889080054394614600558707774258768208953151552 else 11186187)) >>> (6*(k%32)))%64
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/16)<2 then (if (c/16)<1 then a0 else a1) else (if (c/16)<3 then a2 else a3)),(if (c%16)<6 then (if (c%16)<3 then (if (c%16)<1 then p0 else (if (c%16)<2 then p1 else p2)) else (if (c%16)<4 then p3 else (if (c%16)<5 then p4 else p5))) else (if (c%16)<9 then (if (c%16)<7 then p6 else (if (c%16)<8 then p7 else p8)) else (if (c%16)<10 then p9 else (if (c%16)<11 then p10 else p11))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,8),s(0,10),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,10),s(1,16),s(2,4),s(2,5),s(2,8),s(2,10),s(2,16),s(3,4),s(3,5),s(3,8),s(3,10),s(3,16),s(4,8),s(4,16),s(5,10),s(5,16),s(8,16),s(10,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_3
namespace N1_4
def s:Finset (Fin 17):={0,1,2,3,4,5,8,11,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,11),s(1,8),s(2,3),s(2,11),s(4,5),s(5,8)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (88,182,0) (by decide +kernel)
def p1:=mk {s(0,2)} (100,210,3) (by decide +kernel)
def p2:=mk {s(0,3)} (88,180,0) (by decide +kernel)
def p3:=mk {s(0,4)} (88,192,3) (by decide +kernel)
def p4:=mk {s(0,8)} (100,218,3) (by decide +kernel)
def p5:=mk {s(0,16)} (82,148,0) (by decide +kernel)
def p6:=mk {s(1,2)} (88,168,0) (by decide +kernel)
def p7:=mk {s(1,3)} (76,148,0) (by decide +kernel)
def p8:=mk {s(1,4)} (76,156,0) (by decide +kernel)
def p9:=mk {s(1,5)} (106,202,3) (by decide +kernel)
def p10:=mk {s(1,11)} (88,176,0) (by decide +kernel)
def p11:=mk {s(1,16)} (70,126,0) (by decide +kernel)
def p12:=mk {s(2,4)} (88,176,0) (by decide +kernel)
def p13:=mk {s(2,5)} (118,228,0) (by decide +kernel)
def p14:=mk {s(2,8)} (100,198,0) (by decide +kernel)
def p15:=mk {s(2,16)} (82,138,0) (by decide +kernel)
def p16:=mk {s(3,4)} (76,154,0) (by decide +kernel)
def p17:=mk {s(3,5)} (106,198,0) (by decide +kernel)
def p18:=mk {s(3,8)} (88,172,0) (by decide +kernel)
def p19:=mk {s(3,11)} (88,176,3) (by decide +kernel)
def p20:=mk {s(3,16)} (70,124,0) (by decide +kernel)
def p21:=mk {s(4,8)} (88,184,3) (by decide +kernel)
def p22:=mk {s(4,11)} (88,184,0) (by decide +kernel)
def p23:=mk {s(4,16)} (70,130,0) (by decide +kernel)
def p24:=mk {s(5,11)} (118,242,3) (by decide +kernel)
def p25:=mk {s(5,16)} (100,162,0) (by decide +kernel)
def p26:=mk {s(8,11)} (100,208,0) (by decide +kernel)
def p27:=mk {s(8,16)} (82,142,0) (by decide +kernel)
def p28:=mk {s(11,16)} (82,144,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,6,0,0,7,0,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 2354472245327337982723328683371200137562380865144057765952 else 7452313)) >>> (6*(k%32)))%64
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,(if (c%32)<14 then (if (c%32)<7 then (if (c%32)<3 then (if (c%32)<1 then p0 else (if (c%32)<2 then p1 else p2)) else (if (c%32)<5 then (if (c%32)<4 then p3 else p4) else (if (c%32)<6 then p5 else p6))) else (if (c%32)<10 then (if (c%32)<8 then p7 else (if (c%32)<9 then p8 else p9)) else (if (c%32)<12 then (if (c%32)<11 then p10 else p11) else (if (c%32)<13 then p12 else p13)))) else (if (c%32)<21 then (if (c%32)<17 then (if (c%32)<15 then p14 else (if (c%32)<16 then p15 else p16)) else (if (c%32)<19 then (if (c%32)<18 then p17 else p18) else (if (c%32)<20 then p19 else p20))) else (if (c%32)<25 then (if (c%32)<23 then (if (c%32)<22 then p21 else p22) else (if (c%32)<24 then p23 else p24)) else (if (c%32)<27 then (if (c%32)<26 then p25 else p26) else (if (c%32)<28 then p27 else p28)))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,8),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,11),s(1,16),s(2,4),s(2,5),s(2,8),s(2,16),s(3,4),s(3,5),s(3,8),s(3,11),s(3,16),s(4,8),s(4,11),s(4,16),s(5,11),s(5,16),s(8,11),s(8,16),s(11,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_4
namespace N1_5
def s:Finset (Fin 17):={0,1,2,3,4,5,8,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(1,8),s(2,3),s(3,14),s(4,5),s(5,8),s(5,14),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (112,188,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,6,0,0,0,0,0,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,8),s(0,14),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,14),s(1,16),s(2,4),s(2,5),s(2,8),s(2,14),s(2,16),s(3,4),s(3,5),s(3,8),s(3,16),s(4,8),s(4,14),s(4,16),s(5,16),s(8,14),s(8,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_5
namespace N1_6
def s:Finset (Fin 17):={0,1,2,3,4,5,8,15,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(1,8),s(2,3),s(2,15),s(4,5),s(5,8),s(8,15),s(15,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (94,166,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,6,0,0,0,0,0,0,7,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,8),s(0,15),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,15),s(1,16),s(2,4),s(2,5),s(2,8),s(2,16),s(3,4),s(3,5),s(3,8),s(3,15),s(3,16),s(4,8),s(4,15),s(4,16),s(5,15),s(5,16),s(8,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_6
namespace N1_7
def s:Finset (Fin 17):={0,1,2,3,4,5,9,10,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,9),s(1,9),s(2,3),s(3,9),s(4,5),s(4,10),s(9,10)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (106,198,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,0,6,7,0,0,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,10),s(1,16),s(2,4),s(2,5),s(2,9),s(2,10),s(2,16),s(3,4),s(3,5),s(3,10),s(3,16),s(4,9),s(4,16),s(5,9),s(5,10),s(5,16),s(9,16),s(10,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_7
namespace N1_8
def s:Finset (Fin 17):={0,1,2,3,4,5,9,11,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,9),s(0,11),s(1,9),s(2,3),s(2,11),s(3,9),s(4,5)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (88,180,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,0,6,0,7,0,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,11),s(1,16),s(2,4),s(2,5),s(2,9),s(2,16),s(3,4),s(3,5),s(3,11),s(3,16),s(4,9),s(4,11),s(4,16),s(5,9),s(5,11),s(5,16),s(9,11),s(9,16),s(11,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_8
namespace N1_9
def s:Finset (Fin 17):={0,1,2,3,4,5,10,11,15}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,11),s(2,3),s(2,11),s(2,15),s(4,5),s(4,10),s(10,11)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (88,174,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,0,0,6,7,0,0,0,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,15),s(1,2),s(1,3),s(1,4),s(1,5),s(1,10),s(1,11),s(1,15),s(2,4),s(2,5),s(2,10),s(3,4),s(3,5),s(3,10),s(3,11),s(3,15),s(4,11),s(4,15),s(5,10),s(5,11),s(5,15),s(10,15),s(11,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_9
namespace N1_10
def s:Finset (Fin 17):={0,1,2,3,4,5,10,11,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,11),s(2,3),s(2,11),s(4,5),s(4,10),s(10,11)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 255),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 57130),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 57385),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (88,180,0) (by decide +kernel)
def p1:=mk {s(0,2)} (106,252,3) (by decide +kernel)
def p2:=mk {s(0,3)} (94,214,0) (by decide +kernel)
def p3:=mk {s(0,4)} (106,254,3) (by decide +kernel)
def p4:=mk {s(0,10)} (106,262,3) (by decide +kernel)
def p5:=mk {s(1,2)} (88,174,0) (by decide +kernel)
def p6:=mk {s(1,3)} (76,156,0) (by decide +kernel)
def p7:=mk {s(1,4)} (88,176,0) (by decide +kernel)
def p8:=mk {s(1,11)} (106,198,0) (by decide +kernel)
def p9:=mk {s(1,16)} (70,140,0) (by decide +kernel)
def p10:=mk {s(2,4)} (106,242,0) (by decide +kernel)
def p11:=mk {s(3,4)} (94,208,0) (by decide +kernel)
def p12:=mk {s(3,11)} (112,240,3) (by decide +kernel)
def p13:=mk {s(4,11)} (124,284,3) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,0,0,6,7,0,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 4467780106118192878698735762643438072594289939409388970048 else 6488119)) >>> (6*(k%32)))%64
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/16)<2 then (if (c/16)<1 then a0 else a1) else (if (c/16)<3 then a2 else a3)),(if (c%16)<7 then (if (c%16)<3 then (if (c%16)<1 then p0 else (if (c%16)<2 then p1 else p2)) else (if (c%16)<5 then (if (c%16)<4 then p3 else p4) else (if (c%16)<6 then p5 else p6))) else (if (c%16)<10 then (if (c%16)<8 then p7 else (if (c%16)<9 then p8 else p9)) else (if (c%16)<12 then (if (c%16)<11 then p10 else p11) else (if (c%16)<13 then p12 else p13))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,10),s(1,11),s(1,16),s(2,4),s(2,5),s(2,10),s(2,16),s(3,4),s(3,5),s(3,10),s(3,11),s(3,16),s(4,11),s(4,16),s(5,10),s(5,11),s(5,16),s(10,16),s(11,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_10
namespace N1_11
def s:Finset (Fin 17):={0,1,2,3,4,5,10,12,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(1,12),s(2,3),s(3,12),s(4,5),s(4,10),s(4,12)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 465275),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (88,180,0) (by decide +kernel)
def p1:=mk {s(0,2)} (88,172,0) (by decide +kernel)
def p2:=mk {s(0,3)} (100,198,0) (by decide +kernel)
def p3:=mk {s(0,4)} (118,230,3) (by decide +kernel)
def p4:=mk {s(0,10)} (88,180,0) (by decide +kernel)
def p5:=mk {s(0,12)} (118,228,0) (by decide +kernel)
def p6:=mk {s(0,16)} (82,148,0) (by decide +kernel)
def p7:=mk {s(1,3)} (100,210,3) (by decide +kernel)
def p8:=mk {s(1,4)} (118,242,3) (by decide +kernel)
def p9:=mk {s(1,5)} (100,208,0) (by decide +kernel)
def p10:=mk {s(1,10)} (88,188,0) (by decide +kernel)
def p11:=mk {s(1,16)} (82,154,0) (by decide +kernel)
def p12:=mk {s(3,4)} (130,272,3) (by decide +kernel)
def p13:=mk {s(3,5)} (112,232,0) (by decide +kernel)
def p14:=mk {s(3,16)} (94,166,0) (by decide +kernel)
def p15:=mk {s(4,16)} (112,188,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,0,0,6,0,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 1312309652549283041274290411136564678183803258912 else 1044254)) >>> (5*(k%32)))%32
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/16)<1 then a0 else a1),(if (c%16)<8 then (if (c%16)<4 then (if (c%16)<2 then (if (c%16)<1 then p0 else p1) else (if (c%16)<3 then p2 else p3)) else (if (c%16)<6 then (if (c%16)<5 then p4 else p5) else (if (c%16)<7 then p6 else p7))) else (if (c%16)<12 then (if (c%16)<10 then (if (c%16)<9 then p8 else p9) else (if (c%16)<11 then p10 else p11)) else (if (c%16)<14 then (if (c%16)<13 then p12 else p13) else (if (c%16)<15 then p14 else p15))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,12),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,10),s(1,16),s(2,4),s(2,5),s(2,10),s(2,12),s(2,16),s(3,4),s(3,5),s(3,10),s(3,16),s(4,16),s(5,10),s(5,12),s(5,16),s(10,12),s(10,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_11
namespace N1_12
def s:Finset (Fin 17):={0,1,2,3,4,5,10,15,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(2,3),s(2,15),s(4,5),s(4,10),s(15,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 56576),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 423444950992),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 423438043539),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 57130),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 113706),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 7454720),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 423445497427),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1),s(0,2)} (82,148,0) (by decide +kernel)
def p1:=mk {s(0,1),s(0,3)} (70,126,0) (by decide +kernel)
def p2:=mk {s(0,1),s(0,4)} (82,152,3) (by decide +kernel)
def p3:=mk {s(0,1),s(0,10)} (70,126,0) (by decide +kernel)
def p4:=mk {s(0,1),s(1,2)} (70,124,0) (by decide +kernel)
def p5:=mk {s(0,1),s(1,3)} (58,106,0) (by decide +kernel)
def p6:=mk {s(0,1),s(1,4)} (70,126,0) (by decide +kernel)
def p7:=mk {s(0,1),s(1,5)} (70,132,3) (by decide +kernel)
def p8:=mk {s(0,1),s(1,10)} (58,106,0) (by decide +kernel)
def p9:=mk {s(0,1),s(2,4)} (82,148,0) (by decide +kernel)
def p10:=mk {s(0,1),s(2,5)} (82,154,0) (by decide +kernel)
def p11:=mk {s(0,1),s(2,10)} (70,124,0) (by decide +kernel)
def p12:=mk {s(0,1),s(2,16)} (70,126,3) (by decide +kernel)
def p13:=mk {s(0,1),s(3,4)} (70,126,0) (by decide +kernel)
def p14:=mk {s(0,1),s(3,5)} (70,130,0) (by decide +kernel)
def p15:=mk {s(0,1),s(3,10)} (58,106,0) (by decide +kernel)
def p16:=mk {s(0,1),s(3,16)} (58,106,0) (by decide +kernel)
def p17:=mk {s(0,1),s(5,10)} (70,132,3) (by decide +kernel)
def p18:=mk {s(0,2),s(0,3)} (88,192,3) (by decide +kernel)
def p19:=mk {s(0,2),s(0,4)} (100,210,3) (by decide +kernel)
def p20:=mk {s(0,2),s(0,10)} (88,180,0) (by decide +kernel)
def p21:=mk {s(0,2),s(0,15)} (100,218,3) (by decide +kernel)
def p22:=mk {s(0,2),s(0,16)} (88,182,0) (by decide +kernel)
def p23:=mk {s(0,2),s(1,2)} (100,162,0) (by decide +kernel)
def p24:=mk {s(0,2),s(1,4)} (82,138,0) (by decide +kernel)
def p25:=mk {s(0,2),s(1,5)} (82,144,0) (by decide +kernel)
def p26:=mk {s(0,2),s(1,15)} (82,142,0) (by decide +kernel)
def p27:=mk {s(0,2),s(2,4)} (118,228,0) (by decide +kernel)
def p28:=mk {s(0,2),s(2,5)} (118,242,3) (by decide +kernel)
def p29:=mk {s(0,2),s(2,10)} (106,198,0) (by decide +kernel)
def p30:=mk {s(0,2),s(2,16)} (106,202,3) (by decide +kernel)
def p31:=mk {s(0,2),s(3,4)} (88,176,0) (by decide +kernel)
def p32:=mk {s(0,2),s(3,5)} (88,184,0) (by decide +kernel)
def p33:=mk {s(0,2),s(3,10)} (76,154,0) (by decide +kernel)
def p34:=mk {s(0,2),s(3,15)} (88,184,3) (by decide +kernel)
def p35:=mk {s(0,2),s(3,16)} (76,156,0) (by decide +kernel)
def p36:=mk {s(0,2),s(4,15)} (100,198,0) (by decide +kernel)
def p37:=mk {s(0,2),s(4,16)} (88,168,0) (by decide +kernel)
def p38:=mk {s(0,2),s(5,10)} (88,176,3) (by decide +kernel)
def p39:=mk {s(0,2),s(5,15)} (100,208,0) (by decide +kernel)
def p40:=mk {s(0,2),s(10,15)} (88,172,0) (by decide +kernel)
def p41:=mk {s(0,2),s(10,16)} (76,148,0) (by decide +kernel)
def p42:=mk {s(0,3),s(0,4)} (88,184,3) (by decide +kernel)
def p43:=mk {s(0,3),s(0,10)} (76,156,0) (by decide +kernel)
def p44:=mk {s(0,3),s(0,16)} (76,156,0) (by decide +kernel)
def p45:=mk {s(0,3),s(1,2)} (70,124,0) (by decide +kernel)
def p46:=mk {s(0,3),s(1,4)} (70,120,0) (by decide +kernel)
def p47:=mk {s(0,3),s(2,4)} (88,180,0) (by decide +kernel)
def p48:=mk {s(0,3),s(2,5)} (88,188,0) (by decide +kernel)
def p49:=mk {s(0,3),s(2,16)} (76,156,3) (by decide +kernel)
def p50:=mk {s(0,3),s(4,15)} (88,172,0) (by decide +kernel)
def p51:=mk {s(0,3),s(10,16)} (64,128,0) (by decide +kernel)
def p52:=mk {s(0,4),s(0,10)} (88,196,6) (by decide +kernel)
def p53:=mk {s(0,4),s(1,2)} (82,138,3) (by decide +kernel)
def p54:=mk {s(0,4),s(1,4)} (100,166,3) (by decide +kernel)
def p55:=mk {s(0,4),s(1,5)} (82,152,3) (by decide +kernel)
def p56:=mk {s(0,4),s(2,4)} (118,230,3) (by decide +kernel)
def p57:=mk {s(0,4),s(2,5)} (100,210,3) (by decide +kernel)
def p58:=mk {s(0,4),s(2,16)} (88,168,6) (by decide +kernel)
def p59:=mk {s(0,4),s(3,16)} (76,148,3) (by decide +kernel)
def p60:=mk {s(0,4),s(5,10)} (88,196,6) (by decide +kernel)
def p61:=mk {s(0,10),s(1,2)} (70,118,0) (by decide +kernel)
def p62:=mk {s(0,10),s(1,4)} (70,126,0) (by decide +kernel)
def p63:=mk {s(0,10),s(2,4)} (88,180,0) (by decide +kernel)
def p64:=mk {s(0,10),s(3,16)} (64,128,0) (by decide +kernel)
def p65:=mk {s(1,2),s(1,4)} (82,144,0) (by decide +kernel)
def p66:=mk {s(1,2),s(1,15)} (82,152,3) (by decide +kernel)
def p67:=mk {s(1,2),s(2,4)} (112,188,0) (by decide +kernel)
def p68:=mk {s(1,2),s(4,15)} (94,166,0) (by decide +kernel)
def p69:=mk {s(2,4),s(2,5)} (130,272,3) (by decide +kernel)
def p70:=mk {s(2,4),s(5,15)} (112,232,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,5,0,0,0,0,6,0,0,0,0,7,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<320 then (if k<160 then (if k<64 then (if k<32 then 110645728888346004912723123818481813118056218756154871020159437860858753801827443993223702250496 else 670195326870840324412995021295251361599903578384310490235142436970824890980016985401484367688704) else (if k<96 then 1589427682760612598592193102135404212531793645083540416156268734235902990544888695126745221508 else (if k<128 then 371628820704120205730264371057900489190132789883349356427959568593000012277120158562287313238288 else 351519077289686141449117117885389843429888588220673966975791558903552939142403206129609535793219))) else (if k<224 then (if k<192 then 62602189624711426403201872896197009645433726674141552854549868973491008171219521010041524608553 else 1920124169423854726370222008460795544611851499586689509053488674871237321502173272044700270913585) else (if k<256 then 892843084234262603026669156043584875238986444138604514776878387703010932991750424779660726371083 else (if k<288 then 913483070839752684342975171863641282020477819805651030942369444607568633848137467496988601746353 else 1114894877862952866802452915343010413390798612780064556189188620513221950787876921822768716428)))) else (if k<480 then (if k<384 then (if k<352 then 480395737846068 else 398412010522508119680484680413917430452665556955061465928187719754765309506301490526355325976576) else (if k<416 then 1893548734013319698071410106836143703435217347456480546699802427670403114314085179448493353385115 else (if k<448 then 1073319458702062894649623668542381985806362934708420571371282230735051113684855556198279821421335 else 556297483742256099772218994002045594752082328612861659911898482539652013757877285781925662044853))) else (if k<544 then (if k<512 then 522041470351964218355626410647720070999329006759663363383241632465399985716680751165297727488 else 1594282279285550931523031307609835178875104060779556249726107087407203322620349435890883652900) else (if k<576 then 1605472847895231275396975558820800181040537759358038047421249374415764120617332895890371719631527 else (if k<608 then 1008799119509961364916045280249563090899747744880616324096 else 0)))))) >>> (10*(k%32)))%1024
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/128)<4 then (if (c/128)<2 then (if (c/128)<1 then a0 else a1) else (if (c/128)<3 then a2 else a3)) else (if (c/128)<6 then (if (c/128)<5 then a4 else a5) else (if (c/128)<7 then a6 else a7))),(if (c%128)<35 then (if (c%128)<17 then (if (c%128)<8 then (if (c%128)<4 then (if (c%128)<2 then (if (c%128)<1 then p0 else p1) else (if (c%128)<3 then p2 else p3)) else (if (c%128)<6 then (if (c%128)<5 then p4 else p5) else (if (c%128)<7 then p6 else p7))) else (if (c%128)<12 then (if (c%128)<10 then (if (c%128)<9 then p8 else p9) else (if (c%128)<11 then p10 else p11)) else (if (c%128)<14 then (if (c%128)<13 then p12 else p13) else (if (c%128)<15 then p14 else (if (c%128)<16 then p15 else p16))))) else (if (c%128)<26 then (if (c%128)<21 then (if (c%128)<19 then (if (c%128)<18 then p17 else p18) else (if (c%128)<20 then p19 else p20)) else (if (c%128)<23 then (if (c%128)<22 then p21 else p22) else (if (c%128)<24 then p23 else (if (c%128)<25 then p24 else p25)))) else (if (c%128)<30 then (if (c%128)<28 then (if (c%128)<27 then p26 else p27) else (if (c%128)<29 then p28 else p29)) else (if (c%128)<32 then (if (c%128)<31 then p30 else p31) else (if (c%128)<33 then p32 else (if (c%128)<34 then p33 else p34)))))) else (if (c%128)<53 then (if (c%128)<44 then (if (c%128)<39 then (if (c%128)<37 then (if (c%128)<36 then p35 else p36) else (if (c%128)<38 then p37 else p38)) else (if (c%128)<41 then (if (c%128)<40 then p39 else p40) else (if (c%128)<42 then p41 else (if (c%128)<43 then p42 else p43)))) else (if (c%128)<48 then (if (c%128)<46 then (if (c%128)<45 then p44 else p45) else (if (c%128)<47 then p46 else p47)) else (if (c%128)<50 then (if (c%128)<49 then p48 else p49) else (if (c%128)<51 then p50 else (if (c%128)<52 then p51 else p52))))) else (if (c%128)<62 then (if (c%128)<57 then (if (c%128)<55 then (if (c%128)<54 then p53 else p54) else (if (c%128)<56 then p55 else p56)) else (if (c%128)<59 then (if (c%128)<58 then p57 else p58) else (if (c%128)<60 then p59 else (if (c%128)<61 then p60 else p61)))) else (if (c%128)<66 then (if (c%128)<64 then (if (c%128)<63 then p62 else p63) else (if (c%128)<65 then p64 else p65)) else (if (c%128)<68 then (if (c%128)<67 then p66 else p67) else (if (c%128)<69 then p68 else (if (c%128)<70 then p69 else p70)))))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,15),s(0,16),s(1,2),s(1,3),s(1,4),s(1,5),s(1,10),s(1,15),s(1,16),s(2,4),s(2,5),s(2,10),s(2,16),s(3,4),s(3,5),s(3,10),s(3,15),s(3,16),s(4,15),s(4,16),s(5,10),s(5,15),s(5,16),s(10,15),s(10,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 2).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 2).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_12
namespace N1_13
def s:Finset (Fin 17):={0,1,2,3,4,6,8,9,14}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,6),s(1,8),s(1,9),s(2,3),s(2,6),s(3,9),s(3,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (100,198,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,0,5,0,6,7,0,0,0,0,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,6),s(0,8),s(0,14),s(1,2),s(1,3),s(1,4),s(1,14),s(2,4),s(2,8),s(2,9),s(2,14),s(3,4),s(3,6),s(3,8),s(4,6),s(4,8),s(4,9),s(4,14),s(6,8),s(6,9),s(6,14),s(8,9),s(8,14),s(9,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_13
namespace N1_14
def s:Finset (Fin 17):={0,1,2,3,4,6,8,15,16}
def b:Finset (Sym2 (Fin 17)):={s(1,6),s(1,8),s(2,3),s(2,6),s(2,15),s(6,16),s(8,15),s(15,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (106,242,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,0,5,0,6,0,0,0,0,0,0,7,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,6),s(0,8),s(0,15),s(0,16),s(1,2),s(1,3),s(1,4),s(1,15),s(1,16),s(2,4),s(2,8),s(2,16),s(3,4),s(3,6),s(3,8),s(3,15),s(3,16),s(4,6),s(4,8),s(4,15),s(4,16),s(6,8),s(6,15),s(8,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_14
namespace N1_15
def s:Finset (Fin 17):={0,1,2,3,4,8,9,12,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,8),s(1,9),s(1,12),s(2,3),s(3,9),s(3,12),s(4,12)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (112,232,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,0,0,0,5,6,0,0,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,8),s(0,12),s(0,16),s(1,2),s(1,3),s(1,4),s(1,16),s(2,4),s(2,8),s(2,9),s(2,12),s(2,16),s(3,4),s(3,8),s(3,16),s(4,8),s(4,9),s(4,16),s(8,9),s(8,12),s(8,16),s(9,12),s(9,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_15
namespace N1_16
def s:Finset (Fin 17):={0,1,2,3,4,10,14,15,16}
def b:Finset (Sym2 (Fin 17)):={s(2,3),s(2,15),s(3,14),s(4,10),s(14,16),s(15,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 342720),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 118562476080960),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 118562476423680),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 59281238016272),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 59281238358992),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 237124952116496),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 237124952459216),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 296406190132768),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 296406190475488),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 177843714051264),by decide +kernel,by decide +kernel⟩
def a11:OrbitAction s b:=⟨(pe 177843714393984),by decide +kernel,by decide +kernel⟩
def a12:OrbitAction s b:=⟨(pe 56576),by decide +kernel,by decide +kernel⟩
def a13:OrbitAction s b:=⟨(pe 399296),by decide +kernel,by decide +kernel⟩
def a14:OrbitAction s b:=⟨(pe 296406190125152),by decide +kernel,by decide +kernel⟩
def a15:OrbitAction s b:=⟨(pe 296406190467872),by decide +kernel,by decide +kernel⟩
def a16:OrbitAction s b:=⟨(pe 48688),by decide +kernel,by decide +kernel⟩
def a17:OrbitAction s b:=⟨(pe 391408),by decide +kernel,by decide +kernel⟩
def a18:OrbitAction s b:=⟨(pe 237124952120304),by decide +kernel,by decide +kernel⟩
def a19:OrbitAction s b:=⟨(pe 237124952463024),by decide +kernel,by decide +kernel⟩
def a20:OrbitAction s b:=⟨(pe 1),by decide +kernel,by decide +kernel⟩
def a21:OrbitAction s b:=⟨(pe 342721),by decide +kernel,by decide +kernel⟩
def a22:OrbitAction s b:=⟨(pe 118562476080961),by decide +kernel,by decide +kernel⟩
def a23:OrbitAction s b:=⟨(pe 118562476423681),by decide +kernel,by decide +kernel⟩
def a24:OrbitAction s b:=⟨(pe 59281238016273),by decide +kernel,by decide +kernel⟩
def a25:OrbitAction s b:=⟨(pe 59281238358993),by decide +kernel,by decide +kernel⟩
def a26:OrbitAction s b:=⟨(pe 237124952116497),by decide +kernel,by decide +kernel⟩
def a27:OrbitAction s b:=⟨(pe 237124952459217),by decide +kernel,by decide +kernel⟩
def a28:OrbitAction s b:=⟨(pe 296406190132769),by decide +kernel,by decide +kernel⟩
def a29:OrbitAction s b:=⟨(pe 296406190475489),by decide +kernel,by decide +kernel⟩
def a30:OrbitAction s b:=⟨(pe 177843714051265),by decide +kernel,by decide +kernel⟩
def a31:OrbitAction s b:=⟨(pe 177843714393985),by decide +kernel,by decide +kernel⟩
def a32:OrbitAction s b:=⟨(pe 56577),by decide +kernel,by decide +kernel⟩
def a33:OrbitAction s b:=⟨(pe 399297),by decide +kernel,by decide +kernel⟩
def a34:OrbitAction s b:=⟨(pe 296406190125153),by decide +kernel,by decide +kernel⟩
def a35:OrbitAction s b:=⟨(pe 296406190467873),by decide +kernel,by decide +kernel⟩
def a36:OrbitAction s b:=⟨(pe 48689),by decide +kernel,by decide +kernel⟩
def a37:OrbitAction s b:=⟨(pe 391409),by decide +kernel,by decide +kernel⟩
def a38:OrbitAction s b:=⟨(pe 237124952120305),by decide +kernel,by decide +kernel⟩
def a39:OrbitAction s b:=⟨(pe 237124952463025),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1),s(0,2)} (70,140,0) (by decide +kernel)
def p1:=mk {s(0,1),s(0,4)} (58,106,0) (by decide +kernel)
def p2:=mk {s(0,1),s(2,4)} (70,140,0) (by decide +kernel)
def p3:=mk {s(0,1),s(2,14)} (82,188,3) (by decide +kernel)
def p4:=mk {s(0,2),s(0,3)} (88,202,3) (by decide +kernel)
def p5:=mk {s(0,2),s(0,4)} (76,156,0) (by decide +kernel)
def p6:=mk {s(0,2),s(0,14)} (88,196,0) (by decide +kernel)
def p7:=mk {s(0,2),s(1,2)} (100,174,0) (by decide +kernel)
def p8:=mk {s(0,2),s(1,3)} (82,158,0) (by decide +kernel)
def p9:=mk {s(0,2),s(1,4)} (70,128,0) (by decide +kernel)
def p10:=mk {s(0,2),s(1,14)} (82,156,0) (by decide +kernel)
def p11:=mk {s(0,2),s(2,4)} (106,198,0) (by decide +kernel)
def p12:=mk {s(0,2),s(2,14)} (118,256,3) (by decide +kernel)
def p13:=mk {s(0,2),s(3,4)} (88,180,0) (by decide +kernel)
def p14:=mk {s(0,2),s(3,15)} (100,238,3) (by decide +kernel)
def p15:=mk {s(0,2),s(3,16)} (100,232,3) (by decide +kernel)
def p16:=mk {s(0,2),s(4,14)} (88,176,0) (by decide +kernel)
def p17:=mk {s(0,4),s(0,10)} (64,128,3) (by decide +kernel)
def p18:=mk {s(0,4),s(1,4)} (70,116,0) (by decide +kernel)
def p19:=mk {s(0,4),s(1,10)} (58,106,0) (by decide +kernel)
def p20:=mk {s(0,4),s(2,4)} (88,174,0) (by decide +kernel)
def p21:=mk {s(0,4),s(2,10)} (76,156,0) (by decide +kernel)
def p22:=mk {s(0,4),s(2,14)} (88,196,3) (by decide +kernel)
def p23:=mk {s(2,4),s(2,10)} (112,240,3) (by decide +kernel)
def p24:=mk {s(2,4),s(2,14)} (124,284,3) (by decide +kernel)
def p25:=mk {s(2,4),s(3,4)} (106,252,3) (by decide +kernel)
def p26:=mk {s(2,4),s(3,10)} (94,214,0) (by decide +kernel)
def p27:=mk {s(2,4),s(3,15)} (106,262,3) (by decide +kernel)
def p28:=mk {s(2,4),s(3,16)} (106,254,3) (by decide +kernel)
def p29:=mk {s(2,4),s(4,14)} (106,242,0) (by decide +kernel)
def p30:=mk {s(2,4),s(10,14)} (94,208,0) (by decide +kernel)
def p31:=mk {s(2,14),s(2,16)} (136,362,9) (by decide +kernel)
def p32:=mk {s(2,14),s(3,15)} (118,328,6) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,3,4,0,0,0,0,0,5,0,0,0,6,7,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<320 then (if k<160 then (if k<64 then (if k<32 then 12400323629579321434566605428337436066294250952213770425746661369217721821043839635571227139102099595315713252786176 else 12978255594830097592987712180660688718016997670946308912086675425088379854895824688545137557528843712006056621679945) else (if k<96 then 17944840976201014235134551175241720672633177451915005133233677132775049929968092443014090251395806537007475041834565 else (if k<128 then 5080097608805009399824193656419657641608818550825520908072277371640179764011936377904791831321209050955903258363016 else 3839763836274884399308431312213240592427746515585124674452306613928415274846896687091944361091337257642741362382091))) else (if k<224 then (if k<192 then 1347055917744170298353797275381056828128897615259893936561451589832700662744128059378036522516299282454029135823887 else 16165519766460607120935742048892748253636115771267479739764380088742574461334531857597384802046453278293797502542095) else (if k<256 then 39067442118248364297647136597188850625011049942562413811302533417129731895189900974070149617377311983888 else (if k<288 then 15606700456794592492426559894329577589686640191378013484643678540444406488749556364972356559010965507218557156458496 else 1578273370011756327808738292409198706568535946736728836270030106670679738649000738090963793409940658479809742735)))) else (if k<480 then (if k<384 then (if k<352 then 6175802729024720618721470640696337905971970852450882998247754972052185883130178030402333724520536174874608063316511 else 11236830027593374838281991861197206750630401637639602206505318591050261123933712463975633026571141930545329718480912) else (if k<416 then 21089574503161414355172746124947047551667178362059523345619559918566912646214783208592013840217384022457785673372043 else (if k<448 then 19195870278559546414108294465459018950274560592324643926102974799302346912255923699869315205405015856709107400922900 else 17983174809302113715310665199942729158651947260124336706873243240323596402259245952903337626810952360512469278709840))) else (if k<544 then (if k<512 then 4385947774462592663310559565519240415341336274032741146692599984113302363197459513923284820289739126644822089728 else 4242649398470735481332485092801736353265559209509552076623248126287178002453784074529396003676178989728876318878) else (if k<576 then 3786404626609481460778093508846542024054444789224694302490780 else (if k<608 then 0 else 0)))))) >>> (12*(k%32)))%4096
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/64)<20 then (if (c/64)<10 then (if (c/64)<5 then (if (c/64)<2 then (if (c/64)<1 then a0 else a1) else (if (c/64)<3 then a2 else (if (c/64)<4 then a3 else a4))) else (if (c/64)<7 then (if (c/64)<6 then a5 else a6) else (if (c/64)<8 then a7 else (if (c/64)<9 then a8 else a9)))) else (if (c/64)<15 then (if (c/64)<12 then (if (c/64)<11 then a10 else a11) else (if (c/64)<13 then a12 else (if (c/64)<14 then a13 else a14))) else (if (c/64)<17 then (if (c/64)<16 then a15 else a16) else (if (c/64)<18 then a17 else (if (c/64)<19 then a18 else a19))))) else (if (c/64)<30 then (if (c/64)<25 then (if (c/64)<22 then (if (c/64)<21 then a20 else a21) else (if (c/64)<23 then a22 else (if (c/64)<24 then a23 else a24))) else (if (c/64)<27 then (if (c/64)<26 then a25 else a26) else (if (c/64)<28 then a27 else (if (c/64)<29 then a28 else a29)))) else (if (c/64)<35 then (if (c/64)<32 then (if (c/64)<31 then a30 else a31) else (if (c/64)<33 then a32 else (if (c/64)<34 then a33 else a34))) else (if (c/64)<37 then (if (c/64)<36 then a35 else a36) else (if (c/64)<38 then a37 else (if (c/64)<39 then a38 else a39)))))),(if (c%64)<16 then (if (c%64)<8 then (if (c%64)<4 then (if (c%64)<2 then (if (c%64)<1 then p0 else p1) else (if (c%64)<3 then p2 else p3)) else (if (c%64)<6 then (if (c%64)<5 then p4 else p5) else (if (c%64)<7 then p6 else p7))) else (if (c%64)<12 then (if (c%64)<10 then (if (c%64)<9 then p8 else p9) else (if (c%64)<11 then p10 else p11)) else (if (c%64)<14 then (if (c%64)<13 then p12 else p13) else (if (c%64)<15 then p14 else p15)))) else (if (c%64)<24 then (if (c%64)<20 then (if (c%64)<18 then (if (c%64)<17 then p16 else p17) else (if (c%64)<19 then p18 else p19)) else (if (c%64)<22 then (if (c%64)<21 then p20 else p21) else (if (c%64)<23 then p22 else p23))) else (if (c%64)<28 then (if (c%64)<26 then (if (c%64)<25 then p24 else p25) else (if (c%64)<27 then p26 else p27)) else (if (c%64)<30 then (if (c%64)<29 then p28 else p29) else (if (c%64)<31 then p30 else (if (c%64)<32 then p31 else p32))))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,3),s(0,4),s(0,10),s(0,14),s(0,15),s(0,16),s(1,2),s(1,3),s(1,4),s(1,10),s(1,14),s(1,15),s(1,16),s(2,4),s(2,10),s(2,14),s(2,16),s(3,4),s(3,10),s(3,15),s(3,16),s(4,14),s(4,15),s(4,16),s(10,14),s(10,15),s(10,16),s(14,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 2).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 2).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_16
namespace N1_17
def s:Finset (Fin 17):={0,1,2,4,5,8,9,12,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,9),s(1,8),s(1,9),s(1,12),s(4,5),s(4,12),s(5,8)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (94,208,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,4,0,0,5,6,0,0,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,8),s(0,12),s(0,16),s(1,2),s(1,4),s(1,5),s(1,16),s(2,4),s(2,5),s(2,8),s(2,9),s(2,12),s(2,16),s(4,8),s(4,9),s(4,16),s(5,9),s(5,12),s(5,16),s(8,9),s(8,12),s(8,16),s(9,12),s(9,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_17
namespace N1_18
def s:Finset (Fin 17):={0,1,2,4,5,9,12,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,9),s(1,9),s(1,12),s(4,5),s(4,12),s(5,14),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (76,154,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,4,0,0,0,5,0,0,6,0,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,12),s(0,14),s(0,16),s(1,2),s(1,4),s(1,5),s(1,14),s(1,16),s(2,4),s(2,5),s(2,9),s(2,12),s(2,14),s(2,16),s(4,9),s(4,14),s(4,16),s(5,9),s(5,12),s(5,16),s(9,12),s(9,14),s(9,16),s(12,14),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_18
namespace N1_19
def s:Finset (Fin 17):={0,1,2,4,5,10,11,15,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,11),s(2,11),s(2,15),s(4,5),s(4,10),s(10,11),s(15,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (76,156,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,4,0,0,0,0,5,6,0,0,0,7,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,10),s(0,15),s(0,16),s(1,2),s(1,4),s(1,5),s(1,10),s(1,11),s(1,15),s(1,16),s(2,4),s(2,5),s(2,10),s(2,16),s(4,11),s(4,15),s(4,16),s(5,10),s(5,11),s(5,15),s(5,16),s(10,15),s(10,16),s(11,15),s(11,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_19
namespace N1_20
def s:Finset (Fin 17):={0,1,2,4,6,7,11,14,15}
def b:Finset (Sym2 (Fin 17)):={s(0,7),s(0,11),s(1,6),s(2,6),s(2,11),s(2,15),s(4,7),s(11,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (82,148,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,0,4,5,0,0,0,6,0,0,7,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,6),s(0,14),s(0,15),s(1,2),s(1,4),s(1,7),s(1,11),s(1,14),s(1,15),s(2,4),s(2,7),s(2,14),s(4,6),s(4,11),s(4,14),s(4,15),s(6,7),s(6,11),s(6,14),s(6,15),s(7,11),s(7,14),s(7,15),s(11,15),s(14,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_20
namespace N1_21
def s:Finset (Fin 17):={0,1,2,4,6,8,9,11,14}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(0,11),s(1,6),s(1,8),s(1,9),s(2,6),s(2,11),s(11,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (88,168,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,0,4,0,5,6,0,7,0,0,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,6),s(0,8),s(0,14),s(1,2),s(1,4),s(1,11),s(1,14),s(2,4),s(2,8),s(2,9),s(2,14),s(4,6),s(4,8),s(4,9),s(4,11),s(4,14),s(6,8),s(6,9),s(6,11),s(6,14),s(8,9),s(8,11),s(8,14),s(9,11),s(9,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_21
namespace N1_22
def s:Finset (Fin 17):={0,1,2,4,6,8,9,11,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(0,11),s(1,6),s(1,8),s(1,9),s(2,6),s(2,11),s(6,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (88,172,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,0,4,0,5,6,0,7,0,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,6),s(0,8),s(0,16),s(1,2),s(1,4),s(1,11),s(1,16),s(2,4),s(2,8),s(2,9),s(2,16),s(4,6),s(4,8),s(4,9),s(4,11),s(4,16),s(6,8),s(6,9),s(6,11),s(8,9),s(8,11),s(8,16),s(9,11),s(9,16),s(11,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_22
namespace N1_23
def s:Finset (Fin 17):={0,1,2,4,6,8,9,12,14}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,6),s(1,8),s(1,9),s(1,12),s(2,6),s(4,12)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 53464864),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 26732162),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 26491571108),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 26464838404),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 26518303266),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (160,284,3) (by decide +kernel)
def p1:=mk {s(0,2)} (106,198,0) (by decide +kernel)
def p2:=mk {s(0,6)} (118,228,0) (by decide +kernel)
def p3:=mk {s(0,8)} (106,210,0) (by decide +kernel)
def p4:=mk {s(0,14)} (100,172,0) (by decide +kernel)
def p5:=mk {s(1,14)} (154,234,0) (by decide +kernel)
def p6:=mk {s(6,8)} (118,246,3) (by decide +kernel)
def p7:=mk {s(6,9)} (130,272,3) (by decide +kernel)
def p8:=mk {s(6,14)} (112,192,0) (by decide +kernel)
def p9:=mk {s(8,14)} (100,180,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,0,4,0,5,6,0,0,7,0,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 4696379986948860382981922236697592321241169818575519518805675229312 else 50989961)) >>> (7*(k%32)))%128
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/16)<3 then (if (c/16)<1 then a0 else (if (c/16)<2 then a1 else a2)) else (if (c/16)<4 then a3 else (if (c/16)<5 then a4 else a5))),(if (c%16)<5 then (if (c%16)<2 then (if (c%16)<1 then p0 else p1) else (if (c%16)<3 then p2 else (if (c%16)<4 then p3 else p4))) else (if (c%16)<7 then (if (c%16)<6 then p5 else p6) else (if (c%16)<8 then p7 else (if (c%16)<9 then p8 else p9))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,6),s(0,8),s(0,12),s(0,14),s(1,2),s(1,4),s(1,14),s(2,4),s(2,8),s(2,9),s(2,12),s(2,14),s(4,6),s(4,8),s(4,9),s(4,14),s(6,8),s(6,9),s(6,12),s(6,14),s(8,9),s(8,12),s(8,14),s(9,12),s(9,14),s(12,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_23
namespace N1_24
def s:Finset (Fin 17):={0,1,2,4,6,8,9,12,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,6),s(1,8),s(1,9),s(1,12),s(2,6),s(4,12),s(6,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (112,192,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,0,4,0,5,6,0,0,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,6),s(0,8),s(0,12),s(0,16),s(1,2),s(1,4),s(1,16),s(2,4),s(2,8),s(2,9),s(2,12),s(2,16),s(4,6),s(4,8),s(4,9),s(4,16),s(6,8),s(6,9),s(6,12),s(8,9),s(8,12),s(8,16),s(9,12),s(9,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_24
namespace N1_25
def s:Finset (Fin 17):={0,1,2,4,6,9,12,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,6),s(1,9),s(1,12),s(2,6),s(4,12),s(6,16),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (82,154,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,0,4,0,0,5,0,0,6,0,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,6),s(0,12),s(0,14),s(0,16),s(1,2),s(1,4),s(1,14),s(1,16),s(2,4),s(2,9),s(2,12),s(2,14),s(2,16),s(4,6),s(4,9),s(4,14),s(4,16),s(6,9),s(6,12),s(6,14),s(9,12),s(9,14),s(9,16),s(12,14),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_25
namespace N1_26
def s:Finset (Fin 17):={0,1,2,4,8,9,12,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,8),s(1,9),s(1,12),s(4,12),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 118562476032000),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 26464838404),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 118588940870404),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1),s(0,2)} (112,218,3) (by decide +kernel)
def p1:=mk {s(0,1),s(0,4)} (118,256,3) (by decide +kernel)
def p2:=mk {s(0,1),s(0,8)} (118,274,6) (by decide +kernel)
def p3:=mk {s(0,1),s(0,12)} (130,302,6) (by decide +kernel)
def p4:=mk {s(0,1),s(0,14)} (118,242,3) (by decide +kernel)
def p5:=mk {s(0,1),s(1,2)} (154,254,3) (by decide +kernel)
def p6:=mk {s(0,1),s(1,4)} (160,304,6) (by decide +kernel)
def p7:=mk {s(0,1),s(1,14)} (160,284,3) (by decide +kernel)
def p8:=mk {s(0,1),s(2,4)} (100,188,3) (by decide +kernel)
def p9:=mk {s(0,1),s(2,8)} (100,196,3) (by decide +kernel)
def p10:=mk {s(0,1),s(2,9)} (112,218,3) (by decide +kernel)
def p11:=mk {s(0,1),s(2,12)} (112,208,3) (by decide +kernel)
def p12:=mk {s(0,1),s(2,14)} (100,178,3) (by decide +kernel)
def p13:=mk {s(0,1),s(4,8)} (106,226,3) (by decide +kernel)
def p14:=mk {s(0,1),s(4,9)} (118,256,3) (by decide +kernel)
def p15:=mk {s(0,1),s(4,14)} (106,202,3) (by decide +kernel)
def p16:=mk {s(0,1),s(8,9)} (118,274,6) (by decide +kernel)
def p17:=mk {s(0,1),s(8,12)} (118,262,6) (by decide +kernel)
def p18:=mk {s(0,1),s(8,14)} (106,214,3) (by decide +kernel)
def p19:=mk {s(0,1),s(9,12)} (130,302,6) (by decide +kernel)
def p20:=mk {s(0,1),s(9,14)} (118,242,3) (by decide +kernel)
def p21:=mk {s(0,1),s(12,14)} (118,230,3) (by decide +kernel)
def p22:=mk {s(0,2),s(0,4)} (82,156,0) (by decide +kernel)
def p23:=mk {s(0,2),s(0,8)} (82,164,0) (by decide +kernel)
def p24:=mk {s(0,2),s(0,12)} (94,186,0) (by decide +kernel)
def p25:=mk {s(0,2),s(0,14)} (82,144,0) (by decide +kernel)
def p26:=mk {s(0,2),s(1,2)} (100,184,0) (by decide +kernel)
def p27:=mk {s(0,2),s(1,14)} (100,172,0) (by decide +kernel)
def p28:=mk {s(0,2),s(2,4)} (70,134,0) (by decide +kernel)
def p29:=mk {s(0,2),s(2,8)} (70,140,0) (by decide +kernel)
def p30:=mk {s(0,2),s(2,9)} (82,166,3) (by decide +kernel)
def p31:=mk {s(0,2),s(2,12)} (82,158,0) (by decide +kernel)
def p32:=mk {s(0,2),s(2,14)} (70,124,0) (by decide +kernel)
def p33:=mk {s(0,2),s(4,8)} (70,142,0) (by decide +kernel)
def p34:=mk {s(0,2),s(4,9)} (82,166,0) (by decide +kernel)
def p35:=mk {s(0,2),s(4,14)} (70,126,0) (by decide +kernel)
def p36:=mk {s(0,2),s(8,9)} (82,176,3) (by decide +kernel)
def p37:=mk {s(0,2),s(8,12)} (82,170,3) (by decide +kernel)
def p38:=mk {s(0,2),s(8,14)} (70,132,0) (by decide +kernel)
def p39:=mk {s(0,2),s(9,12)} (94,202,3) (by decide +kernel)
def p40:=mk {s(0,2),s(9,14)} (82,154,0) (by decide +kernel)
def p41:=mk {s(0,2),s(12,14)} (82,148,0) (by decide +kernel)
def p42:=mk {s(0,4),s(0,8)} (88,196,0) (by decide +kernel)
def p43:=mk {s(0,4),s(0,12)} (100,232,3) (by decide +kernel)
def p44:=mk {s(0,4),s(0,14)} (88,176,0) (by decide +kernel)
def p45:=mk {s(0,4),s(1,2)} (100,174,0) (by decide +kernel)
def p46:=mk {s(0,4),s(1,14)} (106,198,0) (by decide +kernel)
def p47:=mk {s(0,4),s(2,8)} (70,140,0) (by decide +kernel)
def p48:=mk {s(0,4),s(2,9)} (82,158,0) (by decide +kernel)
def p49:=mk {s(0,4),s(2,14)} (70,128,0) (by decide +kernel)
def p50:=mk {s(0,4),s(8,9)} (88,202,3) (by decide +kernel)
def p51:=mk {s(0,4),s(8,14)} (76,156,0) (by decide +kernel)
def p52:=mk {s(0,4),s(9,12)} (100,238,3) (by decide +kernel)
def p53:=mk {s(0,4),s(9,14)} (88,180,0) (by decide +kernel)
def p54:=mk {s(0,8),s(0,12)} (100,230,0) (by decide +kernel)
def p55:=mk {s(0,8),s(0,14)} (88,184,0) (by decide +kernel)
def p56:=mk {s(0,8),s(1,2)} (100,184,0) (by decide +kernel)
def p57:=mk {s(0,8),s(1,14)} (106,210,0) (by decide +kernel)
def p58:=mk {s(0,8),s(2,8)} (82,166,0) (by decide +kernel)
def p59:=mk {s(0,8),s(2,9)} (82,166,0) (by decide +kernel)
def p60:=mk {s(0,8),s(2,12)} (82,160,0) (by decide +kernel)
def p61:=mk {s(0,8),s(2,14)} (70,134,0) (by decide +kernel)
def p62:=mk {s(0,8),s(4,8)} (88,200,0) (by decide +kernel)
def p63:=mk {s(0,8),s(4,9)} (88,200,0) (by decide +kernel)
def p64:=mk {s(0,8),s(4,14)} (76,156,0) (by decide +kernel)
def p65:=mk {s(0,8),s(8,9)} (100,250,6) (by decide +kernel)
def p66:=mk {s(0,8),s(8,12)} (100,238,3) (by decide +kernel)
def p67:=mk {s(0,8),s(8,14)} (88,188,0) (by decide +kernel)
def p68:=mk {s(0,8),s(9,12)} (100,238,3) (by decide +kernel)
def p69:=mk {s(0,8),s(9,14)} (88,188,0) (by decide +kernel)
def p70:=mk {s(0,8),s(12,14)} (88,180,0) (by decide +kernel)
def p71:=mk {s(0,12),s(0,14)} (100,208,0) (by decide +kernel)
def p72:=mk {s(0,12),s(1,2)} (112,202,0) (by decide +kernel)
def p73:=mk {s(0,12),s(1,14)} (118,228,0) (by decide +kernel)
def p74:=mk {s(0,12),s(2,8)} (82,166,0) (by decide +kernel)
def p75:=mk {s(0,12),s(2,9)} (94,186,0) (by decide +kernel)
def p76:=mk {s(0,12),s(2,12)} (112,202,0) (by decide +kernel)
def p77:=mk {s(0,12),s(2,14)} (82,152,0) (by decide +kernel)
def p78:=mk {s(0,12),s(4,9)} (100,230,0) (by decide +kernel)
def p79:=mk {s(0,12),s(4,14)} (88,182,0) (by decide +kernel)
def p80:=mk {s(0,12),s(8,9)} (100,232,3) (by decide +kernel)
def p81:=mk {s(0,12),s(8,12)} (118,256,3) (by decide +kernel)
def p82:=mk {s(0,12),s(8,14)} (88,182,0) (by decide +kernel)
def p83:=mk {s(0,12),s(9,12)} (130,302,6) (by decide +kernel)
def p84:=mk {s(0,12),s(9,14)} (100,208,0) (by decide +kernel)
def p85:=mk {s(0,12),s(12,14)} (118,228,0) (by decide +kernel)
def p86:=mk {s(0,14),s(0,16)} (88,176,3) (by decide +kernel)
def p87:=mk {s(0,14),s(1,2)} (100,162,0) (by decide +kernel)
def p88:=mk {s(0,14),s(1,14)} (118,228,0) (by decide +kernel)
def p89:=mk {s(0,14),s(1,16)} (106,198,0) (by decide +kernel)
def p90:=mk {s(0,14),s(2,8)} (70,130,0) (by decide +kernel)
def p91:=mk {s(0,14),s(2,9)} (82,148,0) (by decide +kernel)
def p92:=mk {s(0,14),s(2,12)} (82,142,0) (by decide +kernel)
def p93:=mk {s(0,14),s(2,14)} (82,138,0) (by decide +kernel)
def p94:=mk {s(0,14),s(2,16)} (70,124,0) (by decide +kernel)
def p95:=mk {s(0,14),s(4,14)} (88,168,0) (by decide +kernel)
def p96:=mk {s(0,14),s(4,16)} (76,148,0) (by decide +kernel)
def p97:=mk {s(0,14),s(8,9)} (88,192,3) (by decide +kernel)
def p98:=mk {s(0,14),s(8,12)} (88,184,3) (by decide +kernel)
def p99:=mk {s(0,14),s(8,14)} (88,176,0) (by decide +kernel)
def p100:=mk {s(0,14),s(8,16)} (76,154,0) (by decide +kernel)
def p101:=mk {s(0,14),s(9,12)} (100,218,3) (by decide +kernel)
def p102:=mk {s(0,14),s(9,14)} (100,210,3) (by decide +kernel)
def p103:=mk {s(0,14),s(9,16)} (88,180,0) (by decide +kernel)
def p104:=mk {s(0,14),s(12,14)} (100,198,0) (by decide +kernel)
def p105:=mk {s(0,14),s(12,16)} (88,172,0) (by decide +kernel)
def p106:=mk {s(1,2),s(1,14)} (154,234,0) (by decide +kernel)
def p107:=mk {s(1,2),s(2,8)} (100,196,3) (by decide +kernel)
def p108:=mk {s(1,2),s(2,9)} (112,218,3) (by decide +kernel)
def p109:=mk {s(1,2),s(2,14)} (100,172,0) (by decide +kernel)
def p110:=mk {s(1,2),s(8,9)} (112,218,3) (by decide +kernel)
def p111:=mk {s(1,2),s(8,14)} (100,172,0) (by decide +kernel)
def p112:=mk {s(1,2),s(9,12)} (124,244,3) (by decide +kernel)
def p113:=mk {s(1,2),s(9,14)} (112,188,0) (by decide +kernel)
def p114:=mk {s(1,14),s(1,16)} (160,284,3) (by decide +kernel)
def p115:=mk {s(1,14),s(2,8)} (100,180,0) (by decide +kernel)
def p116:=mk {s(1,14),s(2,9)} (112,192,0) (by decide +kernel)
def p117:=mk {s(1,14),s(2,14)} (112,192,0) (by decide +kernel)
def p118:=mk {s(1,14),s(2,16)} (100,172,0) (by decide +kernel)
def p119:=mk {s(1,14),s(8,9)} (118,246,3) (by decide +kernel)
def p120:=mk {s(1,14),s(8,14)} (118,246,3) (by decide +kernel)
def p121:=mk {s(1,14),s(8,16)} (106,210,0) (by decide +kernel)
def p122:=mk {s(1,14),s(9,12)} (130,272,3) (by decide +kernel)
def p123:=mk {s(1,14),s(9,14)} (130,272,3) (by decide +kernel)
def p124:=mk {s(1,14),s(9,16)} (118,228,0) (by decide +kernel)
def p125:=mk {s(2,8),s(2,9)} (82,166,0) (by decide +kernel)
def p126:=mk {s(2,8),s(2,14)} (70,130,0) (by decide +kernel)
def p127:=mk {s(2,8),s(8,9)} (94,202,3) (by decide +kernel)
def p128:=mk {s(2,8),s(8,14)} (82,154,0) (by decide +kernel)
def p129:=mk {s(2,8),s(9,12)} (94,202,3) (by decide +kernel)
def p130:=mk {s(2,8),s(9,14)} (82,154,0) (by decide +kernel)
def p131:=mk {s(2,9),s(2,12)} (94,186,0) (by decide +kernel)
def p132:=mk {s(2,9),s(2,14)} (82,148,0) (by decide +kernel)
def p133:=mk {s(2,9),s(8,9)} (112,216,3) (by decide +kernel)
def p134:=mk {s(2,9),s(8,12)} (94,190,3) (by decide +kernel)
def p135:=mk {s(2,9),s(8,14)} (82,150,0) (by decide +kernel)
def p136:=mk {s(2,9),s(9,12)} (124,244,3) (by decide +kernel)
def p137:=mk {s(2,9),s(9,14)} (112,188,0) (by decide +kernel)
def p138:=mk {s(2,9),s(12,14)} (94,166,0) (by decide +kernel)
def p139:=mk {s(2,14),s(2,16)} (70,122,3) (by decide +kernel)
def p140:=mk {s(2,14),s(8,9)} (82,162,3) (by decide +kernel)
def p141:=mk {s(2,14),s(8,14)} (82,146,0) (by decide +kernel)
def p142:=mk {s(2,14),s(8,16)} (70,130,0) (by decide +kernel)
def p143:=mk {s(2,14),s(9,12)} (94,186,3) (by decide +kernel)
def p144:=mk {s(2,14),s(9,14)} (94,166,0) (by decide +kernel)
def p145:=mk {s(2,14),s(9,16)} (82,148,0) (by decide +kernel)
def p146:=mk {s(8,9),s(8,12)} (112,280,6) (by decide +kernel)
def p147:=mk {s(8,9),s(8,14)} (100,226,3) (by decide +kernel)
def p148:=mk {s(8,9),s(9,12)} (130,302,6) (by decide +kernel)
def p149:=mk {s(8,9),s(9,14)} (118,242,3) (by decide +kernel)
def p150:=mk {s(8,9),s(12,14)} (100,210,3) (by decide +kernel)
def p151:=mk {s(8,14),s(8,16)} (88,188,3) (by decide +kernel)
def p152:=mk {s(8,14),s(9,12)} (100,218,3) (by decide +kernel)
def p153:=mk {s(8,14),s(9,14)} (100,208,0) (by decide +kernel)
def p154:=mk {s(8,14),s(9,16)} (88,180,0) (by decide +kernel)
def p155:=mk {s(9,12),s(9,14)} (130,272,3) (by decide +kernel)
def p156:=mk {s(9,14),s(9,16)} (118,230,3) (by decide +kernel)
def p157:=mk {s(9,14),s(12,14)} (112,232,0) (by decide +kernel)
def p158:=mk {s(9,14),s(12,16)} (100,198,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,0,0,0,4,5,0,0,6,0,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<320 then (if k<160 then (if k<64 then (if k<32 then 116903509377353512741305676521785973333248715173793738636474245891400310403648509762560734528512 else 688227934633883100143192791602171027456) else (if k<96 then 638193577336520853334851540752203683779668881417144119860859309001645913807694513647420178432 else (if k<128 then 721913475004871960462226013378276656124336889098966429288351441871528289974821330897280209872201 else 192059900110343274194713643595486770256051194137645820099871956951650998850460529555240837981291))) else (if k<224 then (if k<192 then 601293560855742936196465779874805133596707641877529955297689558692489684113027729400499916091740 else 1186891233828122507626943328788553174348008535048138448965483588221817102211690000810425039779121) else (if k<256 then 1101154766551086352487440828470571928515308947644094015572508070833180428114302650048313 else (if k<288 then 1027639486584821450328795632956905922262787276470652761669914969419640198254698418870943744 else 1799818738242655354807854480765029282859597120862599874579492049368960892312641730318987609858048)))) else (if k<480 then (if k<384 then (if k<352 then 37226008901359312772737791751837223856929709507697813603119573751602859610908002519210811776861 else 171045970242629723860345344411016399363831957524309330761897645472072011322405656763476709263397) else (if k<416 then 1640285222653698389942004383746394971816937594551963593644802618103163061045905866567680454398051 else (if k<448 then 1031770322769244088574155977181995763812961621141658278819209480669054217492145077485568 else 792901994536365355357405502718009677398455210977097039410483299518166244113324399520271096473722))) else (if k<544 then (if k<512 then 1688285478678465656551182887970949765820834653148650354431234644103332834581715039596852393675305 else 1153248810843026434701715560965660328869984024277429713952775958288521383528789142088214238340482) else (if k<576 then 1859854587112913947986064111610299311719015546670570740350898675566249779918996558077340987566722 else (if k<608 then 1024325340114753557225727307553298548536609884926515219240 else 0)))))) >>> (10*(k%32)))%1024
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/256)<2 then (if (c/256)<1 then a0 else a1) else (if (c/256)<3 then a2 else a3)),(if (c%256)<79 then (if (c%256)<39 then (if (c%256)<19 then (if (c%256)<9 then (if (c%256)<4 then (if (c%256)<2 then (if (c%256)<1 then p0 else p1) else (if (c%256)<3 then p2 else p3)) else (if (c%256)<6 then (if (c%256)<5 then p4 else p5) else (if (c%256)<7 then p6 else (if (c%256)<8 then p7 else p8)))) else (if (c%256)<14 then (if (c%256)<11 then (if (c%256)<10 then p9 else p10) else (if (c%256)<12 then p11 else (if (c%256)<13 then p12 else p13))) else (if (c%256)<16 then (if (c%256)<15 then p14 else p15) else (if (c%256)<17 then p16 else (if (c%256)<18 then p17 else p18))))) else (if (c%256)<29 then (if (c%256)<24 then (if (c%256)<21 then (if (c%256)<20 then p19 else p20) else (if (c%256)<22 then p21 else (if (c%256)<23 then p22 else p23))) else (if (c%256)<26 then (if (c%256)<25 then p24 else p25) else (if (c%256)<27 then p26 else (if (c%256)<28 then p27 else p28)))) else (if (c%256)<34 then (if (c%256)<31 then (if (c%256)<30 then p29 else p30) else (if (c%256)<32 then p31 else (if (c%256)<33 then p32 else p33))) else (if (c%256)<36 then (if (c%256)<35 then p34 else p35) else (if (c%256)<37 then p36 else (if (c%256)<38 then p37 else p38)))))) else (if (c%256)<59 then (if (c%256)<49 then (if (c%256)<44 then (if (c%256)<41 then (if (c%256)<40 then p39 else p40) else (if (c%256)<42 then p41 else (if (c%256)<43 then p42 else p43))) else (if (c%256)<46 then (if (c%256)<45 then p44 else p45) else (if (c%256)<47 then p46 else (if (c%256)<48 then p47 else p48)))) else (if (c%256)<54 then (if (c%256)<51 then (if (c%256)<50 then p49 else p50) else (if (c%256)<52 then p51 else (if (c%256)<53 then p52 else p53))) else (if (c%256)<56 then (if (c%256)<55 then p54 else p55) else (if (c%256)<57 then p56 else (if (c%256)<58 then p57 else p58))))) else (if (c%256)<69 then (if (c%256)<64 then (if (c%256)<61 then (if (c%256)<60 then p59 else p60) else (if (c%256)<62 then p61 else (if (c%256)<63 then p62 else p63))) else (if (c%256)<66 then (if (c%256)<65 then p64 else p65) else (if (c%256)<67 then p66 else (if (c%256)<68 then p67 else p68)))) else (if (c%256)<74 then (if (c%256)<71 then (if (c%256)<70 then p69 else p70) else (if (c%256)<72 then p71 else (if (c%256)<73 then p72 else p73))) else (if (c%256)<76 then (if (c%256)<75 then p74 else p75) else (if (c%256)<77 then p76 else (if (c%256)<78 then p77 else p78))))))) else (if (c%256)<119 then (if (c%256)<99 then (if (c%256)<89 then (if (c%256)<84 then (if (c%256)<81 then (if (c%256)<80 then p79 else p80) else (if (c%256)<82 then p81 else (if (c%256)<83 then p82 else p83))) else (if (c%256)<86 then (if (c%256)<85 then p84 else p85) else (if (c%256)<87 then p86 else (if (c%256)<88 then p87 else p88)))) else (if (c%256)<94 then (if (c%256)<91 then (if (c%256)<90 then p89 else p90) else (if (c%256)<92 then p91 else (if (c%256)<93 then p92 else p93))) else (if (c%256)<96 then (if (c%256)<95 then p94 else p95) else (if (c%256)<97 then p96 else (if (c%256)<98 then p97 else p98))))) else (if (c%256)<109 then (if (c%256)<104 then (if (c%256)<101 then (if (c%256)<100 then p99 else p100) else (if (c%256)<102 then p101 else (if (c%256)<103 then p102 else p103))) else (if (c%256)<106 then (if (c%256)<105 then p104 else p105) else (if (c%256)<107 then p106 else (if (c%256)<108 then p107 else p108)))) else (if (c%256)<114 then (if (c%256)<111 then (if (c%256)<110 then p109 else p110) else (if (c%256)<112 then p111 else (if (c%256)<113 then p112 else p113))) else (if (c%256)<116 then (if (c%256)<115 then p114 else p115) else (if (c%256)<117 then p116 else (if (c%256)<118 then p117 else p118)))))) else (if (c%256)<139 then (if (c%256)<129 then (if (c%256)<124 then (if (c%256)<121 then (if (c%256)<120 then p119 else p120) else (if (c%256)<122 then p121 else (if (c%256)<123 then p122 else p123))) else (if (c%256)<126 then (if (c%256)<125 then p124 else p125) else (if (c%256)<127 then p126 else (if (c%256)<128 then p127 else p128)))) else (if (c%256)<134 then (if (c%256)<131 then (if (c%256)<130 then p129 else p130) else (if (c%256)<132 then p131 else (if (c%256)<133 then p132 else p133))) else (if (c%256)<136 then (if (c%256)<135 then p134 else p135) else (if (c%256)<137 then p136 else (if (c%256)<138 then p137 else p138))))) else (if (c%256)<149 then (if (c%256)<144 then (if (c%256)<141 then (if (c%256)<140 then p139 else p140) else (if (c%256)<142 then p141 else (if (c%256)<143 then p142 else p143))) else (if (c%256)<146 then (if (c%256)<145 then p144 else p145) else (if (c%256)<147 then p146 else (if (c%256)<148 then p147 else p148)))) else (if (c%256)<154 then (if (c%256)<151 then (if (c%256)<150 then p149 else p150) else (if (c%256)<152 then p151 else (if (c%256)<153 then p152 else p153))) else (if (c%256)<156 then (if (c%256)<155 then p154 else p155) else (if (c%256)<157 then p156 else (if (c%256)<158 then p157 else p158))))))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,8),s(0,12),s(0,14),s(0,16),s(1,2),s(1,4),s(1,14),s(1,16),s(2,4),s(2,8),s(2,9),s(2,12),s(2,14),s(2,16),s(4,8),s(4,9),s(4,14),s(4,16),s(8,9),s(8,12),s(8,14),s(8,16),s(9,12),s(9,14),s(9,16),s(12,14),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 2).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 2).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_26
namespace N1_27
def s:Finset (Fin 17):={0,1,2,4,9,10,12,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,9),s(1,12),s(4,10),s(4,12),s(9,10),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 118562476032000),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 457113),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 118562476489113),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (88,202,3) (by decide +kernel)
def p1:=mk {s(0,2)} (70,140,0) (by decide +kernel)
def p2:=mk {s(0,4)} (88,196,0) (by decide +kernel)
def p3:=mk {s(0,14)} (76,156,0) (by decide +kernel)
def p4:=mk {s(1,2)} (82,158,0) (by decide +kernel)
def p5:=mk {s(1,4)} (100,232,3) (by decide +kernel)
def p6:=mk {s(1,10)} (100,238,3) (by decide +kernel)
def p7:=mk {s(1,14)} (88,180,0) (by decide +kernel)
def p8:=mk {s(2,4)} (82,156,0) (by decide +kernel)
def p9:=mk {s(2,9)} (100,174,0) (by decide +kernel)
def p10:=mk {s(2,14)} (70,128,0) (by decide +kernel)
def p11:=mk {s(4,9)} (118,256,3) (by decide +kernel)
def p12:=mk {s(4,14)} (88,176,0) (by decide +kernel)
def p13:=mk {s(9,14)} (106,198,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,3,0,0,0,0,4,5,0,6,0,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 3882510732351212537579556895617222322675823122346403700800 else 248631)) >>> (6*(k%32)))%64
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/16)<2 then (if (c/16)<1 then a0 else a1) else (if (c/16)<3 then a2 else a3)),(if (c%16)<7 then (if (c%16)<3 then (if (c%16)<1 then p0 else (if (c%16)<2 then p1 else p2)) else (if (c%16)<5 then (if (c%16)<4 then p3 else p4) else (if (c%16)<6 then p5 else p6))) else (if (c%16)<10 then (if (c%16)<8 then p7 else (if (c%16)<9 then p8 else p9)) else (if (c%16)<12 then (if (c%16)<11 then p10 else p11) else (if (c%16)<13 then p12 else p13))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,4),s(0,10),s(0,12),s(0,14),s(0,16),s(1,2),s(1,4),s(1,10),s(1,14),s(1,16),s(2,4),s(2,9),s(2,10),s(2,12),s(2,14),s(2,16),s(4,9),s(4,14),s(4,16),s(9,12),s(9,14),s(9,16),s(10,12),s(10,14),s(10,16),s(12,14),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_27
namespace N1_28
def s:Finset (Fin 17):={0,1,2,6,7,8,10,12,14}
def b:Finset (Sym2 (Fin 17)):={s(0,7),s(1,6),s(1,8),s(1,12),s(2,6),s(6,10),s(7,8),s(8,10)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (100,208,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,2,0,0,0,3,4,5,0,6,0,7,0,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,2),s(0,6),s(0,8),s(0,10),s(0,12),s(0,14),s(1,2),s(1,7),s(1,10),s(1,14),s(2,7),s(2,8),s(2,10),s(2,12),s(2,14),s(6,7),s(6,8),s(6,12),s(6,14),s(7,10),s(7,12),s(7,14),s(8,12),s(8,14),s(10,12),s(10,14),s(12,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_28
namespace N1_29
def s:Finset (Fin 17):={0,1,4,6,8,9,11,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(0,11),s(1,6),s(1,8),s(1,9),s(6,16),s(11,14),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (76,148,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,0,0,2,0,3,0,4,5,0,6,0,0,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,4),s(0,6),s(0,8),s(0,14),s(0,16),s(1,4),s(1,11),s(1,14),s(1,16),s(4,6),s(4,8),s(4,9),s(4,11),s(4,14),s(4,16),s(6,8),s(6,9),s(6,11),s(6,14),s(8,9),s(8,11),s(8,14),s(8,16),s(9,11),s(9,14),s(9,16),s(11,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_29
namespace N1_30
def s:Finset (Fin 17):={0,1,4,6,8,9,12,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,6),s(1,8),s(1,9),s(1,12),s(4,12),s(6,16),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (100,172,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,0,0,2,0,3,0,4,5,0,0,6,0,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,4),s(0,6),s(0,8),s(0,12),s(0,14),s(0,16),s(1,4),s(1,14),s(1,16),s(4,6),s(4,8),s(4,9),s(4,14),s(4,16),s(6,8),s(6,9),s(6,12),s(6,14),s(8,9),s(8,12),s(8,14),s(8,16),s(9,12),s(9,14),s(9,16),s(12,14),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_30
namespace N1_31
def s:Finset (Fin 17):={0,2,3,4,6,8,9,12,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(2,3),s(2,6),s(3,9),s(3,12),s(4,12),s(6,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 26464838404),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,2)} (88,188,0) (by decide +kernel)
def p1:=mk {s(0,3)} (106,214,3) (by decide +kernel)
def p2:=mk {s(0,4)} (76,156,0) (by decide +kernel)
def p3:=mk {s(0,6)} (88,176,0) (by decide +kernel)
def p4:=mk {s(0,8)} (70,132,0) (by decide +kernel)
def p5:=mk {s(0,12)} (88,182,0) (by decide +kernel)
def p6:=mk {s(0,16)} (76,154,0) (by decide +kernel)
def p7:=mk {s(2,8)} (82,154,0) (by decide +kernel)
def p8:=mk {s(2,9)} (100,226,3) (by decide +kernel)
def p9:=mk {s(2,16)} (88,188,3) (by decide +kernel)
def p10:=mk {s(3,6)} (118,246,3) (by decide +kernel)
def p11:=mk {s(3,8)} (100,172,0) (by decide +kernel)
def p12:=mk {s(3,16)} (106,210,0) (by decide +kernel)
def p13:=mk {s(6,8)} (82,146,0) (by decide +kernel)
def p14:=mk {s(6,9)} (100,208,0) (by decide +kernel)
def p15:=mk {s(8,9)} (82,150,0) (by decide +kernel)
def p16:=mk {s(8,16)} (70,130,0) (by decide +kernel)
def p17:=mk {s(9,12)} (100,218,3) (by decide +kernel)
def p18:=mk {s(9,16)} (88,180,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,1,2,3,0,4,0,5,6,0,0,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 4632751313766673502329179095689669624934863887551922184256 else 13182032)) >>> (6*(k%32)))%64
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/32)<1 then a0 else a1),(if (c%32)<9 then (if (c%32)<4 then (if (c%32)<2 then (if (c%32)<1 then p0 else p1) else (if (c%32)<3 then p2 else p3)) else (if (c%32)<6 then (if (c%32)<5 then p4 else p5) else (if (c%32)<7 then p6 else (if (c%32)<8 then p7 else p8)))) else (if (c%32)<14 then (if (c%32)<11 then (if (c%32)<10 then p9 else p10) else (if (c%32)<12 then p11 else (if (c%32)<13 then p12 else p13))) else (if (c%32)<16 then (if (c%32)<15 then p14 else p15) else (if (c%32)<17 then p16 else (if (c%32)<18 then p17 else p18)))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,2),s(0,3),s(0,4),s(0,6),s(0,8),s(0,12),s(0,16),s(2,4),s(2,8),s(2,9),s(2,12),s(2,16),s(3,4),s(3,6),s(3,8),s(3,16),s(4,6),s(4,8),s(4,9),s(4,16),s(6,8),s(6,9),s(6,12),s(8,9),s(8,12),s(8,16),s(9,12),s(9,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_31
namespace N1_32
def s:Finset (Fin 17):={0,2,3,5,8,10,12,13,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,13),s(2,3),s(2,13),s(3,12),s(5,8),s(8,10)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 141145826029),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,2)} (88,192,3) (by decide +kernel)
def p1:=mk {s(0,3)} (88,182,0) (by decide +kernel)
def p2:=mk {s(0,8)} (88,184,3) (by decide +kernel)
def p3:=mk {s(0,10)} (76,156,0) (by decide +kernel)
def p4:=mk {s(0,12)} (76,156,0) (by decide +kernel)
def p5:=mk {s(0,16)} (70,126,0) (by decide +kernel)
def p6:=mk {s(2,5)} (88,188,0) (by decide +kernel)
def p7:=mk {s(2,8)} (88,180,0) (by decide +kernel)
def p8:=mk {s(2,10)} (76,154,0) (by decide +kernel)
def p9:=mk {s(2,12)} (76,156,3) (by decide +kernel)
def p10:=mk {s(2,16)} (70,124,0) (by decide +kernel)
def p11:=mk {s(3,8)} (88,172,0) (by decide +kernel)
def p12:=mk {s(3,10)} (76,148,0) (by decide +kernel)
def p13:=mk {s(3,16)} (70,120,0) (by decide +kernel)
def p14:=mk {s(10,12)} (64,128,0) (by decide +kernel)
def p15:=mk {s(10,16)} (58,106,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,1,2,0,3,0,0,4,0,5,0,6,7,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 934738349493203752255671891940956414525041606688 else 720495)) >>> (5*(k%32)))%32
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/16)<1 then a0 else a1),(if (c%16)<8 then (if (c%16)<4 then (if (c%16)<2 then (if (c%16)<1 then p0 else p1) else (if (c%16)<3 then p2 else p3)) else (if (c%16)<6 then (if (c%16)<5 then p4 else p5) else (if (c%16)<7 then p6 else p7))) else (if (c%16)<12 then (if (c%16)<10 then (if (c%16)<9 then p8 else p9) else (if (c%16)<11 then p10 else p11)) else (if (c%16)<14 then (if (c%16)<13 then p12 else p13) else (if (c%16)<15 then p14 else p15))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,2),s(0,3),s(0,8),s(0,10),s(0,12),s(0,16),s(2,5),s(2,8),s(2,10),s(2,12),s(2,16),s(3,5),s(3,8),s(3,10),s(3,13),s(3,16),s(5,10),s(5,12),s(5,13),s(5,16),s(8,12),s(8,13),s(8,16),s(10,12),s(10,13),s(10,16),s(12,13),s(12,16),s(13,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_32
namespace N1_33
def s:Finset (Fin 17):={0,2,3,8,10,12,13,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,13),s(2,3),s(2,13),s(3,12),s(3,14),s(8,10),s(13,14),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (94,186,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,1,2,0,0,0,0,3,0,4,0,5,6,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,2),s(0,3),s(0,8),s(0,10),s(0,12),s(0,14),s(0,16),s(2,8),s(2,10),s(2,12),s(2,14),s(2,16),s(3,8),s(3,10),s(3,13),s(3,16),s(8,12),s(8,13),s(8,14),s(8,16),s(10,12),s(10,13),s(10,14),s(10,16),s(12,13),s(12,14),s(12,16),s(13,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_33
namespace N1_34
def s:Finset (Fin 17):={0,2,4,5,6,8,9,12,14}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,9),s(2,6),s(4,5),s(4,12),s(5,6),s(5,8),s(5,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (154,234,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,1,0,2,3,4,0,5,6,0,0,7,0,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,2),s(0,4),s(0,6),s(0,8),s(0,12),s(0,14),s(2,4),s(2,5),s(2,8),s(2,9),s(2,12),s(2,14),s(4,6),s(4,8),s(4,9),s(4,14),s(5,9),s(5,12),s(6,8),s(6,9),s(6,12),s(6,14),s(8,9),s(8,12),s(8,14),s(9,12),s(9,14),s(12,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_34
namespace N1_35
def s:Finset (Fin 17):={0,2,4,6,8,9,12,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(2,6),s(4,12),s(6,16),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 456960),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 89110464),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 89567424),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 26464838404),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 26465295372),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 26553948868),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 26554405836),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 9),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 456969),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 89110473),by decide +kernel,by decide +kernel⟩
def a11:OrbitAction s b:=⟨(pe 89567433),by decide +kernel,by decide +kernel⟩
def a12:OrbitAction s b:=⟨(pe 26465124004),by decide +kernel,by decide +kernel⟩
def a13:OrbitAction s b:=⟨(pe 285612),by decide +kernel,by decide +kernel⟩
def a14:OrbitAction s b:=⟨(pe 26554234468),by decide +kernel,by decide +kernel⟩
def a15:OrbitAction s b:=⟨(pe 89396076),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,2),s(0,4),s(0,6)} (118,242,3) (by decide +kernel)
def p1:=mk {s(0,2),s(0,4),s(0,8)} (100,162,0) (by decide +kernel)
def p2:=mk {s(0,2),s(0,4),s(0,12)} (106,202,3) (by decide +kernel)
def p3:=mk {s(0,2),s(0,4),s(0,14)} (106,198,0) (by decide +kernel)
def p4:=mk {s(0,2),s(0,4),s(0,16)} (118,228,0) (by decide +kernel)
def p5:=mk {s(0,2),s(0,4),s(2,4)} (100,218,3) (by decide +kernel)
def p6:=mk {s(0,2),s(0,4),s(2,8)} (82,148,0) (by decide +kernel)
def p7:=mk {s(0,2),s(0,4),s(2,9)} (88,192,3) (by decide +kernel)
def p8:=mk {s(0,2),s(0,4),s(2,12)} (88,182,0) (by decide +kernel)
def p9:=mk {s(0,2),s(0,4),s(2,14)} (88,180,0) (by decide +kernel)
def p10:=mk {s(0,2),s(0,4),s(2,16)} (100,210,3) (by decide +kernel)
def p11:=mk {s(0,2),s(0,4),s(4,6)} (100,208,0) (by decide +kernel)
def p12:=mk {s(0,2),s(0,4),s(4,8)} (82,142,0) (by decide +kernel)
def p13:=mk {s(0,2),s(0,4),s(4,9)} (88,184,3) (by decide +kernel)
def p14:=mk {s(0,2),s(0,4),s(4,14)} (88,172,0) (by decide +kernel)
def p15:=mk {s(0,2),s(0,4),s(4,16)} (100,198,0) (by decide +kernel)
def p16:=mk {s(0,2),s(0,4),s(6,8)} (82,144,0) (by decide +kernel)
def p17:=mk {s(0,2),s(0,4),s(6,9)} (88,184,0) (by decide +kernel)
def p18:=mk {s(0,2),s(0,4),s(6,12)} (88,176,0) (by decide +kernel)
def p19:=mk {s(0,2),s(0,4),s(6,14)} (88,176,3) (by decide +kernel)
def p20:=mk {s(0,2),s(0,4),s(8,9)} (70,130,0) (by decide +kernel)
def p21:=mk {s(0,2),s(0,4),s(8,12)} (70,126,0) (by decide +kernel)
def p22:=mk {s(0,2),s(0,4),s(8,14)} (70,124,0) (by decide +kernel)
def p23:=mk {s(0,2),s(0,4),s(8,16)} (82,138,0) (by decide +kernel)
def p24:=mk {s(0,2),s(0,4),s(9,12)} (76,156,0) (by decide +kernel)
def p25:=mk {s(0,2),s(0,4),s(9,14)} (76,154,0) (by decide +kernel)
def p26:=mk {s(0,2),s(0,4),s(9,16)} (88,176,0) (by decide +kernel)
def p27:=mk {s(0,2),s(0,4),s(12,14)} (76,148,0) (by decide +kernel)
def p28:=mk {s(0,2),s(0,4),s(12,16)} (88,168,0) (by decide +kernel)
def p29:=mk {s(0,2),s(0,6),s(0,8)} (112,216,3) (by decide +kernel)
def p30:=mk {s(0,2),s(0,6),s(0,14)} (118,256,3) (by decide +kernel)
def p31:=mk {s(0,2),s(0,6),s(0,16)} (130,302,6) (by decide +kernel)
def p32:=mk {s(0,2),s(0,6),s(2,4)} (100,226,3) (by decide +kernel)
def p33:=mk {s(0,2),s(0,6),s(2,8)} (94,202,3) (by decide +kernel)
def p34:=mk {s(0,2),s(0,6),s(2,9)} (100,250,6) (by decide +kernel)
def p35:=mk {s(0,2),s(0,6),s(2,14)} (100,238,3) (by decide +kernel)
def p36:=mk {s(0,2),s(0,6),s(2,16)} (112,280,6) (by decide +kernel)
def p37:=mk {s(0,2),s(0,6),s(4,6)} (118,246,3) (by decide +kernel)
def p38:=mk {s(0,2),s(0,6),s(4,8)} (82,162,3) (by decide +kernel)
def p39:=mk {s(0,2),s(0,6),s(4,9)} (88,192,3) (by decide +kernel)
def p40:=mk {s(0,2),s(0,6),s(4,14)} (88,184,3) (by decide +kernel)
def p41:=mk {s(0,2),s(0,6),s(4,16)} (100,210,3) (by decide +kernel)
def p42:=mk {s(0,2),s(0,6),s(6,8)} (112,218,3) (by decide +kernel)
def p43:=mk {s(0,2),s(0,6),s(6,9)} (118,274,6) (by decide +kernel)
def p44:=mk {s(0,2),s(0,6),s(6,14)} (118,262,6) (by decide +kernel)
def p45:=mk {s(0,2),s(0,6),s(8,9)} (82,176,3) (by decide +kernel)
def p46:=mk {s(0,2),s(0,6),s(8,14)} (82,170,3) (by decide +kernel)
def p47:=mk {s(0,2),s(0,6),s(8,16)} (94,190,3) (by decide +kernel)
def p48:=mk {s(0,2),s(0,6),s(9,14)} (88,202,3) (by decide +kernel)
def p49:=mk {s(0,2),s(0,6),s(9,16)} (100,232,3) (by decide +kernel)
def p50:=mk {s(0,2),s(0,8),s(0,14)} (100,174,0) (by decide +kernel)
def p51:=mk {s(0,2),s(0,8),s(0,16)} (112,202,0) (by decide +kernel)
def p52:=mk {s(0,2),s(0,8),s(2,4)} (82,150,0) (by decide +kernel)
def p53:=mk {s(0,2),s(0,8),s(2,8)} (82,170,3) (by decide +kernel)
def p54:=mk {s(0,2),s(0,8),s(2,9)} (82,170,3) (by decide +kernel)
def p55:=mk {s(0,2),s(0,8),s(2,14)} (82,160,0) (by decide +kernel)
def p56:=mk {s(0,2),s(0,8),s(2,16)} (94,190,3) (by decide +kernel)
def p57:=mk {s(0,2),s(0,8),s(4,6)} (82,146,0) (by decide +kernel)
def p58:=mk {s(0,2),s(0,8),s(4,8)} (70,126,0) (by decide +kernel)
def p59:=mk {s(0,2),s(0,8),s(4,9)} (70,126,0) (by decide +kernel)
def p60:=mk {s(0,2),s(0,8),s(4,14)} (70,120,0) (by decide +kernel)
def p61:=mk {s(0,2),s(0,8),s(4,16)} (82,138,0) (by decide +kernel)
def p62:=mk {s(0,2),s(0,8),s(6,8)} (82,164,0) (by decide +kernel)
def p63:=mk {s(0,2),s(0,8),s(6,9)} (82,164,0) (by decide +kernel)
def p64:=mk {s(0,2),s(0,8),s(6,14)} (82,158,3) (by decide +kernel)
def p65:=mk {s(0,2),s(0,8),s(8,9)} (70,142,3) (by decide +kernel)
def p66:=mk {s(0,2),s(0,8),s(8,14)} (70,134,0) (by decide +kernel)
def p67:=mk {s(0,2),s(0,8),s(8,16)} (82,156,0) (by decide +kernel)
def p68:=mk {s(0,2),s(0,8),s(9,14)} (70,134,0) (by decide +kernel)
def p69:=mk {s(0,2),s(0,8),s(9,16)} (82,156,0) (by decide +kernel)
def p70:=mk {s(0,2),s(0,14),s(2,4)} (88,180,0) (by decide +kernel)
def p71:=mk {s(0,2),s(0,14),s(2,8)} (82,158,0) (by decide +kernel)
def p72:=mk {s(0,2),s(0,14),s(2,9)} (88,202,3) (by decide +kernel)
def p73:=mk {s(0,2),s(0,14),s(2,14)} (100,238,3) (by decide +kernel)
def p74:=mk {s(0,2),s(0,14),s(2,16)} (100,232,3) (by decide +kernel)
def p75:=mk {s(0,2),s(0,14),s(4,6)} (88,176,0) (by decide +kernel)
def p76:=mk {s(0,2),s(0,14),s(4,8)} (70,128,0) (by decide +kernel)
def p77:=mk {s(0,2),s(0,14),s(4,9)} (76,156,0) (by decide +kernel)
def p78:=mk {s(0,2),s(0,14),s(6,8)} (82,156,0) (by decide +kernel)
def p79:=mk {s(0,2),s(0,14),s(6,9)} (88,196,0) (by decide +kernel)
def p80:=mk {s(0,2),s(0,14),s(8,9)} (70,140,0) (by decide +kernel)
def p81:=mk {s(0,2),s(0,16),s(2,4)} (100,208,0) (by decide +kernel)
def p82:=mk {s(0,2),s(0,16),s(2,8)} (94,186,0) (by decide +kernel)
def p83:=mk {s(0,2),s(0,16),s(2,9)} (100,232,3) (by decide +kernel)
def p84:=mk {s(0,2),s(0,16),s(2,14)} (100,230,0) (by decide +kernel)
def p85:=mk {s(0,2),s(0,16),s(2,16)} (130,302,6) (by decide +kernel)
def p86:=mk {s(0,2),s(0,16),s(4,6)} (100,208,0) (by decide +kernel)
def p87:=mk {s(0,2),s(0,16),s(4,8)} (82,152,0) (by decide +kernel)
def p88:=mk {s(0,2),s(0,16),s(4,9)} (88,182,0) (by decide +kernel)
def p89:=mk {s(0,2),s(0,16),s(4,14)} (88,182,0) (by decide +kernel)
def p90:=mk {s(0,2),s(0,16),s(4,16)} (118,228,0) (by decide +kernel)
def p91:=mk {s(0,2),s(0,16),s(6,8)} (94,186,0) (by decide +kernel)
def p92:=mk {s(0,2),s(0,16),s(6,9)} (100,230,0) (by decide +kernel)
def p93:=mk {s(0,2),s(0,16),s(6,14)} (100,232,3) (by decide +kernel)
def p94:=mk {s(0,2),s(0,16),s(8,9)} (82,166,0) (by decide +kernel)
def p95:=mk {s(0,2),s(0,16),s(8,14)} (82,166,0) (by decide +kernel)
def p96:=mk {s(0,2),s(0,16),s(8,16)} (112,202,0) (by decide +kernel)
def p97:=mk {s(0,2),s(0,16),s(9,14)} (88,200,0) (by decide +kernel)
def p98:=mk {s(0,2),s(0,16),s(9,16)} (118,256,3) (by decide +kernel)
def p99:=mk {s(0,2),s(2,4),s(2,8)} (100,172,0) (by decide +kernel)
def p100:=mk {s(0,2),s(2,4),s(2,9)} (106,214,3) (by decide +kernel)
def p101:=mk {s(0,2),s(2,4),s(2,14)} (106,210,0) (by decide +kernel)
def p102:=mk {s(0,2),s(2,4),s(2,16)} (118,246,3) (by decide +kernel)
def p103:=mk {s(0,2),s(2,4),s(6,8)} (82,154,0) (by decide +kernel)
def p104:=mk {s(0,2),s(2,4),s(6,9)} (88,188,0) (by decide +kernel)
def p105:=mk {s(0,2),s(2,4),s(6,14)} (88,188,3) (by decide +kernel)
def p106:=mk {s(0,2),s(2,4),s(8,9)} (70,132,0) (by decide +kernel)
def p107:=mk {s(0,2),s(2,4),s(8,14)} (70,130,0) (by decide +kernel)
def p108:=mk {s(0,2),s(2,4),s(8,16)} (82,146,0) (by decide +kernel)
def p109:=mk {s(0,2),s(2,4),s(9,12)} (76,156,0) (by decide +kernel)
def p110:=mk {s(0,2),s(2,4),s(9,14)} (76,154,0) (by decide +kernel)
def p111:=mk {s(0,2),s(2,4),s(9,16)} (88,176,0) (by decide +kernel)
def p112:=mk {s(0,2),s(2,8),s(2,9)} (100,188,3) (by decide +kernel)
def p113:=mk {s(0,2),s(2,8),s(2,14)} (100,184,0) (by decide +kernel)
def p114:=mk {s(0,2),s(2,8),s(2,16)} (112,218,3) (by decide +kernel)
def p115:=mk {s(0,2),s(2,8),s(4,6)} (82,154,0) (by decide +kernel)
def p116:=mk {s(0,2),s(2,8),s(4,8)} (70,132,0) (by decide +kernel)
def p117:=mk {s(0,2),s(2,8),s(4,9)} (70,126,0) (by decide +kernel)
def p118:=mk {s(0,2),s(2,8),s(4,14)} (70,124,0) (by decide +kernel)
def p119:=mk {s(0,2),s(2,8),s(4,16)} (82,144,0) (by decide +kernel)
def p120:=mk {s(0,2),s(2,8),s(6,8)} (82,176,3) (by decide +kernel)
def p121:=mk {s(0,2),s(2,8),s(6,9)} (82,166,0) (by decide +kernel)
def p122:=mk {s(0,2),s(2,8),s(6,14)} (82,166,3) (by decide +kernel)
def p123:=mk {s(0,2),s(2,8),s(8,9)} (70,142,0) (by decide +kernel)
def p124:=mk {s(0,2),s(2,8),s(8,14)} (70,140,0) (by decide +kernel)
def p125:=mk {s(0,2),s(2,8),s(8,16)} (82,164,0) (by decide +kernel)
def p126:=mk {s(0,2),s(2,8),s(9,14)} (70,134,0) (by decide +kernel)
def p127:=mk {s(0,2),s(2,8),s(9,16)} (82,156,0) (by decide +kernel)
def p128:=mk {s(0,2),s(2,9),s(2,14)} (106,226,3) (by decide +kernel)
def p129:=mk {s(0,2),s(2,9),s(2,16)} (118,262,6) (by decide +kernel)
def p130:=mk {s(0,2),s(2,9),s(4,6)} (88,188,3) (by decide +kernel)
def p131:=mk {s(0,2),s(2,9),s(4,8)} (70,136,3) (by decide +kernel)
def p132:=mk {s(0,2),s(2,9),s(4,14)} (76,156,3) (by decide +kernel)
def p133:=mk {s(0,2),s(2,9),s(4,16)} (88,176,3) (by decide +kernel)
def p134:=mk {s(0,2),s(2,9),s(6,8)} (82,166,3) (by decide +kernel)
def p135:=mk {s(0,2),s(2,9),s(6,14)} (88,200,6) (by decide +kernel)
def p136:=mk {s(0,2),s(2,9),s(8,14)} (70,142,3) (by decide +kernel)
def p137:=mk {s(0,2),s(2,9),s(8,16)} (82,158,3) (by decide +kernel)
def p138:=mk {s(0,2),s(2,14),s(2,16)} (118,274,6) (by decide +kernel)
def p139:=mk {s(0,2),s(2,14),s(4,6)} (88,188,0) (by decide +kernel)
def p140:=mk {s(0,2),s(2,14),s(4,8)} (70,134,0) (by decide +kernel)
def p141:=mk {s(0,2),s(2,14),s(4,9)} (76,156,0) (by decide +kernel)
def p142:=mk {s(0,2),s(2,14),s(4,14)} (88,188,0) (by decide +kernel)
def p143:=mk {s(0,2),s(2,14),s(4,16)} (88,184,0) (by decide +kernel)
def p144:=mk {s(0,2),s(2,14),s(6,8)} (82,166,0) (by decide +kernel)
def p145:=mk {s(0,2),s(2,14),s(6,9)} (88,200,0) (by decide +kernel)
def p146:=mk {s(0,2),s(2,14),s(6,14)} (100,250,6) (by decide +kernel)
def p147:=mk {s(0,2),s(2,14),s(8,9)} (70,142,0) (by decide +kernel)
def p148:=mk {s(0,2),s(2,14),s(8,14)} (82,166,0) (by decide +kernel)
def p149:=mk {s(0,2),s(2,14),s(8,16)} (82,164,0) (by decide +kernel)
def p150:=mk {s(0,2),s(2,14),s(9,14)} (88,200,0) (by decide +kernel)
def p151:=mk {s(0,2),s(2,14),s(9,16)} (88,196,0) (by decide +kernel)
def p152:=mk {s(0,2),s(2,16),s(4,6)} (100,226,3) (by decide +kernel)
def p153:=mk {s(0,2),s(2,16),s(4,8)} (82,162,3) (by decide +kernel)
def p154:=mk {s(0,2),s(2,16),s(4,9)} (88,184,3) (by decide +kernel)
def p155:=mk {s(0,2),s(2,16),s(4,14)} (88,192,3) (by decide +kernel)
def p156:=mk {s(0,2),s(2,16),s(4,16)} (118,242,3) (by decide +kernel)
def p157:=mk {s(0,2),s(2,16),s(6,8)} (94,202,3) (by decide +kernel)
def p158:=mk {s(0,2),s(2,16),s(6,9)} (100,238,3) (by decide +kernel)
def p159:=mk {s(0,2),s(2,16),s(6,14)} (100,250,6) (by decide +kernel)
def p160:=mk {s(0,2),s(2,16),s(8,9)} (82,170,3) (by decide +kernel)
def p161:=mk {s(0,2),s(2,16),s(8,14)} (82,176,3) (by decide +kernel)
def p162:=mk {s(0,2),s(2,16),s(8,16)} (112,216,3) (by decide +kernel)
def p163:=mk {s(0,2),s(2,16),s(9,14)} (88,202,3) (by decide +kernel)
def p164:=mk {s(0,2),s(2,16),s(9,16)} (118,256,3) (by decide +kernel)
def p165:=mk {s(0,2),s(4,6),s(4,8)} (82,150,0) (by decide +kernel)
def p166:=mk {s(0,2),s(4,6),s(4,9)} (88,180,0) (by decide +kernel)
def p167:=mk {s(0,2),s(4,6),s(4,16)} (100,218,3) (by decide +kernel)
def p168:=mk {s(0,2),s(4,6),s(6,8)} (100,172,0) (by decide +kernel)
def p169:=mk {s(0,2),s(4,6),s(6,9)} (106,210,0) (by decide +kernel)
def p170:=mk {s(0,2),s(4,6),s(6,12)} (106,214,3) (by decide +kernel)
def p171:=mk {s(0,2),s(4,6),s(6,14)} (106,214,3) (by decide +kernel)
def p172:=mk {s(0,2),s(4,6),s(8,9)} (70,130,0) (by decide +kernel)
def p173:=mk {s(0,2),s(4,6),s(8,12)} (70,132,0) (by decide +kernel)
def p174:=mk {s(0,2),s(4,6),s(8,14)} (70,132,0) (by decide +kernel)
def p175:=mk {s(0,2),s(4,6),s(8,16)} (82,150,0) (by decide +kernel)
def p176:=mk {s(0,2),s(4,6),s(9,12)} (76,154,0) (by decide +kernel)
def p177:=mk {s(0,2),s(4,6),s(9,14)} (76,154,0) (by decide +kernel)
def p178:=mk {s(0,2),s(4,6),s(9,16)} (88,180,0) (by decide +kernel)
def p179:=mk {s(0,2),s(4,6),s(12,14)} (76,156,0) (by decide +kernel)
def p180:=mk {s(0,2),s(4,6),s(12,16)} (88,182,0) (by decide +kernel)
def p181:=mk {s(0,2),s(4,8),s(4,9)} (70,120,0) (by decide +kernel)
def p182:=mk {s(0,2),s(4,8),s(4,16)} (82,142,0) (by decide +kernel)
def p183:=mk {s(0,2),s(4,8),s(6,8)} (70,132,0) (by decide +kernel)
def p184:=mk {s(0,2),s(4,8),s(6,9)} (70,134,0) (by decide +kernel)
def p185:=mk {s(0,2),s(4,8),s(6,14)} (70,136,3) (by decide +kernel)
def p186:=mk {s(0,2),s(4,8),s(8,9)} (58,106,0) (by decide +kernel)
def p187:=mk {s(0,2),s(4,8),s(8,12)} (58,106,3) (by decide +kernel)
def p188:=mk {s(0,2),s(4,8),s(8,14)} (58,106,0) (by decide +kernel)
def p189:=mk {s(0,2),s(4,8),s(8,16)} (70,126,0) (by decide +kernel)
def p190:=mk {s(0,2),s(4,8),s(9,12)} (58,106,0) (by decide +kernel)
def p191:=mk {s(0,2),s(4,8),s(9,14)} (58,108,0) (by decide +kernel)
def p192:=mk {s(0,2),s(4,8),s(9,16)} (70,128,0) (by decide +kernel)
def p193:=mk {s(0,2),s(4,8),s(12,14)} (58,106,0) (by decide +kernel)
def p194:=mk {s(0,2),s(4,8),s(12,16)} (70,126,0) (by decide +kernel)
def p195:=mk {s(0,2),s(4,9),s(4,16)} (88,172,0) (by decide +kernel)
def p196:=mk {s(0,2),s(4,9),s(6,8)} (70,124,0) (by decide +kernel)
def p197:=mk {s(0,2),s(4,9),s(6,9)} (88,188,0) (by decide +kernel)
def p198:=mk {s(0,2),s(4,9),s(6,14)} (76,156,3) (by decide +kernel)
def p199:=mk {s(0,2),s(4,9),s(8,9)} (70,124,0) (by decide +kernel)
def p200:=mk {s(0,2),s(4,9),s(8,14)} (58,106,0) (by decide +kernel)
def p201:=mk {s(0,2),s(4,9),s(8,16)} (70,120,0) (by decide +kernel)
def p202:=mk {s(0,2),s(4,9),s(9,12)} (76,156,3) (by decide +kernel)
def p203:=mk {s(0,2),s(4,9),s(9,16)} (88,180,0) (by decide +kernel)
def p204:=mk {s(0,2),s(4,9),s(12,14)} (64,128,0) (by decide +kernel)
def p205:=mk {s(0,2),s(4,9),s(12,16)} (76,148,0) (by decide +kernel)
def p206:=mk {s(0,2),s(4,14),s(6,8)} (70,126,0) (by decide +kernel)
def p207:=mk {s(0,2),s(4,14),s(6,9)} (76,156,0) (by decide +kernel)
def p208:=mk {s(0,2),s(4,16),s(6,8)} (82,148,0) (by decide +kernel)
def p209:=mk {s(0,2),s(4,16),s(6,9)} (88,180,0) (by decide +kernel)
def p210:=mk {s(0,2),s(4,16),s(6,14)} (88,192,3) (by decide +kernel)
def p211:=mk {s(0,2),s(4,16),s(8,9)} (70,124,0) (by decide +kernel)
def p212:=mk {s(0,2),s(4,16),s(8,14)} (70,130,0) (by decide +kernel)
def p213:=mk {s(0,2),s(4,16),s(8,16)} (100,162,0) (by decide +kernel)
def p214:=mk {s(0,2),s(4,16),s(9,16)} (106,198,0) (by decide +kernel)
def p215:=mk {s(0,2),s(4,16),s(12,16)} (106,202,3) (by decide +kernel)
def p216:=mk {s(0,2),s(6,8),s(6,9)} (100,184,0) (by decide +kernel)
def p217:=mk {s(0,2),s(6,8),s(6,14)} (100,188,3) (by decide +kernel)
def p218:=mk {s(0,2),s(6,8),s(8,9)} (70,140,0) (by decide +kernel)
def p219:=mk {s(0,2),s(6,8),s(8,14)} (70,142,0) (by decide +kernel)
def p220:=mk {s(0,2),s(6,8),s(8,16)} (82,170,3) (by decide +kernel)
def p221:=mk {s(0,2),s(6,8),s(9,14)} (70,134,0) (by decide +kernel)
def p222:=mk {s(0,2),s(6,8),s(9,16)} (82,158,0) (by decide +kernel)
def p223:=mk {s(0,2),s(6,9),s(6,14)} (106,226,3) (by decide +kernel)
def p224:=mk {s(0,2),s(6,9),s(8,9)} (82,166,0) (by decide +kernel)
def p225:=mk {s(0,2),s(6,9),s(8,14)} (70,142,0) (by decide +kernel)
def p226:=mk {s(0,2),s(6,9),s(8,16)} (82,160,0) (by decide +kernel)
def p227:=mk {s(0,2),s(6,9),s(9,16)} (100,238,3) (by decide +kernel)
def p228:=mk {s(0,2),s(6,14),s(8,9)} (70,142,3) (by decide +kernel)
def p229:=mk {s(0,2),s(6,14),s(8,14)} (82,170,3) (by decide +kernel)
def p230:=mk {s(0,2),s(6,14),s(8,16)} (82,170,3) (by decide +kernel)
def p231:=mk {s(0,2),s(6,14),s(9,16)} (88,202,3) (by decide +kernel)
def p232:=mk {s(0,2),s(8,9),s(8,14)} (58,114,0) (by decide +kernel)
def p233:=mk {s(0,2),s(8,9),s(8,16)} (70,134,0) (by decide +kernel)
def p234:=mk {s(0,2),s(8,9),s(9,16)} (82,158,0) (by decide +kernel)
def p235:=mk {s(0,2),s(8,14),s(8,16)} (70,142,3) (by decide +kernel)
def p236:=mk {s(0,2),s(8,14),s(9,16)} (70,140,0) (by decide +kernel)
def p237:=mk {s(0,2),s(8,16),s(9,16)} (100,174,0) (by decide +kernel)
def p238:=mk {s(0,4),s(0,6),s(0,8)} (112,188,0) (by decide +kernel)
def p239:=mk {s(0,4),s(0,6),s(0,12)} (118,230,3) (by decide +kernel)
def p240:=mk {s(0,4),s(0,6),s(0,16)} (130,272,3) (by decide +kernel)
def p241:=mk {s(0,4),s(0,6),s(2,8)} (82,154,0) (by decide +kernel)
def p242:=mk {s(0,4),s(0,6),s(2,14)} (88,180,0) (by decide +kernel)
def p243:=mk {s(0,4),s(0,6),s(2,16)} (100,210,3) (by decide +kernel)
def p244:=mk {s(0,4),s(0,6),s(4,6)} (130,272,3) (by decide +kernel)
def p245:=mk {s(0,4),s(0,6),s(4,8)} (94,166,0) (by decide +kernel)
def p246:=mk {s(0,4),s(0,6),s(4,9)} (100,210,3) (by decide +kernel)
def p247:=mk {s(0,4),s(0,6),s(4,16)} (112,232,0) (by decide +kernel)
def p248:=mk {s(0,4),s(0,6),s(6,8)} (112,188,0) (by decide +kernel)
def p249:=mk {s(0,4),s(0,6),s(6,9)} (118,242,3) (by decide +kernel)
def p250:=mk {s(0,4),s(0,6),s(6,12)} (118,228,0) (by decide +kernel)
def p251:=mk {s(0,4),s(0,6),s(6,14)} (118,230,3) (by decide +kernel)
def p252:=mk {s(0,4),s(0,6),s(8,9)} (82,154,0) (by decide +kernel)
def p253:=mk {s(0,4),s(0,6),s(8,12)} (82,148,0) (by decide +kernel)
def p254:=mk {s(0,4),s(0,6),s(8,14)} (82,148,0) (by decide +kernel)
def p255:=mk {s(0,4),s(0,6),s(8,16)} (94,166,0) (by decide +kernel)
def p256:=mk {s(0,4),s(0,6),s(9,12)} (88,180,0) (by decide +kernel)
def p257:=mk {s(0,4),s(0,6),s(9,16)} (100,208,0) (by decide +kernel)
def p258:=mk {s(0,4),s(0,6),s(12,16)} (100,198,0) (by decide +kernel)
def p259:=mk {s(0,4),s(0,8),s(0,12)} (100,166,3) (by decide +kernel)
def p260:=mk {s(0,4),s(0,8),s(2,8)} (70,124,0) (by decide +kernel)
def p261:=mk {s(0,4),s(0,8),s(2,14)} (70,118,0) (by decide +kernel)
def p262:=mk {s(0,4),s(0,8),s(2,16)} (82,138,3) (by decide +kernel)
def p263:=mk {s(0,4),s(0,8),s(4,8)} (82,152,3) (by decide +kernel)
def p264:=mk {s(0,4),s(0,8),s(4,9)} (82,152,3) (by decide +kernel)
def p265:=mk {s(0,4),s(0,8),s(6,8)} (82,144,0) (by decide +kernel)
def p266:=mk {s(0,4),s(0,8),s(6,9)} (82,144,0) (by decide +kernel)
def p267:=mk {s(0,4),s(0,8),s(6,12)} (82,138,0) (by decide +kernel)
def p268:=mk {s(0,4),s(0,8),s(8,9)} (70,132,3) (by decide +kernel)
def p269:=mk {s(0,4),s(0,8),s(8,12)} (70,126,0) (by decide +kernel)
def p270:=mk {s(0,4),s(0,8),s(9,12)} (70,126,0) (by decide +kernel)
def p271:=mk {s(0,4),s(0,12),s(2,8)} (70,126,3) (by decide +kernel)
def p272:=mk {s(0,4),s(0,12),s(2,14)} (76,148,3) (by decide +kernel)
def p273:=mk {s(0,4),s(0,12),s(2,16)} (88,168,6) (by decide +kernel)
def p274:=mk {s(0,4),s(0,12),s(4,9)} (88,196,6) (by decide +kernel)
def p275:=mk {s(0,4),s(0,12),s(6,8)} (82,138,3) (by decide +kernel)
def p276:=mk {s(0,4),s(0,12),s(6,9)} (88,176,3) (by decide +kernel)
def p277:=mk {s(0,4),s(0,12),s(8,9)} (70,132,3) (by decide +kernel)
def p278:=mk {s(0,4),s(2,8),s(2,14)} (70,126,0) (by decide +kernel)
def p279:=mk {s(0,4),s(2,8),s(2,16)} (82,152,3) (by decide +kernel)
def p280:=mk {s(0,4),s(2,8),s(6,8)} (70,132,3) (by decide +kernel)
def p281:=mk {s(0,4),s(2,8),s(6,9)} (70,130,0) (by decide +kernel)
def p282:=mk {s(0,4),s(2,8),s(6,14)} (70,132,3) (by decide +kernel)
def p283:=mk {s(0,4),s(2,8),s(8,9)} (58,106,0) (by decide +kernel)
def p284:=mk {s(0,4),s(2,8),s(8,14)} (58,106,0) (by decide +kernel)
def p285:=mk {s(0,4),s(2,8),s(8,16)} (70,126,0) (by decide +kernel)
def p286:=mk {s(0,4),s(2,8),s(9,12)} (58,106,0) (by decide +kernel)
def p287:=mk {s(0,4),s(2,8),s(9,16)} (70,126,0) (by decide +kernel)
def p288:=mk {s(0,4),s(2,14),s(2,16)} (88,196,6) (by decide +kernel)
def p289:=mk {s(0,4),s(2,14),s(6,8)} (70,126,0) (by decide +kernel)
def p290:=mk {s(0,4),s(2,14),s(6,9)} (76,156,0) (by decide +kernel)
def p291:=mk {s(0,4),s(2,14),s(8,9)} (58,106,0) (by decide +kernel)
def p292:=mk {s(0,4),s(2,14),s(9,12)} (64,128,0) (by decide +kernel)
def p293:=mk {s(0,4),s(2,16),s(6,8)} (82,152,3) (by decide +kernel)
def p294:=mk {s(0,4),s(2,16),s(6,9)} (88,184,3) (by decide +kernel)
def p295:=mk {s(0,4),s(2,16),s(6,14)} (88,196,6) (by decide +kernel)
def p296:=mk {s(0,4),s(2,16),s(8,9)} (70,126,3) (by decide +kernel)
def p297:=mk {s(0,4),s(2,16),s(8,16)} (100,166,3) (by decide +kernel)
def p298:=mk {s(0,4),s(2,16),s(9,12)} (76,148,3) (by decide +kernel)
def p299:=mk {s(0,4),s(2,16),s(9,16)} (106,202,3) (by decide +kernel)
def p300:=mk {s(0,4),s(6,8),s(6,9)} (100,162,0) (by decide +kernel)
def p301:=mk {s(0,4),s(6,8),s(8,9)} (70,124,0) (by decide +kernel)
def p302:=mk {s(0,4),s(6,8),s(8,16)} (82,152,3) (by decide +kernel)
def p303:=mk {s(0,4),s(6,8),s(9,12)} (70,118,0) (by decide +kernel)
def p304:=mk {s(0,4),s(6,8),s(9,16)} (82,142,0) (by decide +kernel)
def p305:=mk {s(0,4),s(6,9),s(6,12)} (106,198,0) (by decide +kernel)
def p306:=mk {s(0,4),s(6,9),s(8,9)} (82,148,0) (by decide +kernel)
def p307:=mk {s(0,4),s(6,9),s(8,12)} (70,124,0) (by decide +kernel)
def p308:=mk {s(0,4),s(6,9),s(9,16)} (100,218,3) (by decide +kernel)
def p309:=mk {s(0,4),s(6,9),s(12,16)} (88,172,0) (by decide +kernel)
def p310:=mk {s(0,4),s(8,9),s(8,12)} (58,106,0) (by decide +kernel)
def p311:=mk {s(0,6),s(0,8),s(0,16)} (124,244,3) (by decide +kernel)
def p312:=mk {s(0,6),s(0,8),s(2,8)} (82,166,0) (by decide +kernel)
def p313:=mk {s(0,6),s(0,8),s(2,14)} (82,160,0) (by decide +kernel)
def p314:=mk {s(0,6),s(0,8),s(2,16)} (94,190,3) (by decide +kernel)
def p315:=mk {s(0,6),s(0,8),s(4,6)} (112,192,0) (by decide +kernel)
def p316:=mk {s(0,6),s(0,8),s(4,8)} (82,148,0) (by decide +kernel)
def p317:=mk {s(0,6),s(0,8),s(4,16)} (94,166,0) (by decide +kernel)
def p318:=mk {s(0,6),s(0,8),s(6,8)} (112,218,3) (by decide +kernel)
def p319:=mk {s(0,6),s(0,8),s(6,9)} (112,218,3) (by decide +kernel)
def p320:=mk {s(0,6),s(0,8),s(6,14)} (112,208,3) (by decide +kernel)
def p321:=mk {s(0,6),s(0,8),s(8,9)} (82,166,3) (by decide +kernel)
def p322:=mk {s(0,6),s(0,8),s(8,14)} (82,158,0) (by decide +kernel)
def p323:=mk {s(0,6),s(0,8),s(8,16)} (94,186,0) (by decide +kernel)
def p324:=mk {s(0,6),s(0,8),s(9,16)} (94,186,0) (by decide +kernel)
def p325:=mk {s(0,6),s(0,16),s(2,8)} (94,202,3) (by decide +kernel)
def p326:=mk {s(0,6),s(0,16),s(2,14)} (100,238,3) (by decide +kernel)
def p327:=mk {s(0,6),s(0,16),s(2,16)} (130,302,6) (by decide +kernel)
def p328:=mk {s(0,6),s(0,16),s(4,6)} (130,272,3) (by decide +kernel)
def p329:=mk {s(0,6),s(0,16),s(4,8)} (94,186,3) (by decide +kernel)
def p330:=mk {s(0,6),s(0,16),s(6,8)} (124,244,3) (by decide +kernel)
def p331:=mk {s(0,6),s(0,16),s(6,9)} (130,302,6) (by decide +kernel)
def p332:=mk {s(0,6),s(0,16),s(8,9)} (94,202,3) (by decide +kernel)
def p333:=mk {s(0,6),s(2,8),s(2,14)} (82,166,0) (by decide +kernel)
def p334:=mk {s(0,6),s(2,8),s(2,16)} (94,202,3) (by decide +kernel)
def p335:=mk {s(0,6),s(2,8),s(4,6)} (100,180,0) (by decide +kernel)
def p336:=mk {s(0,6),s(2,8),s(4,8)} (70,130,0) (by decide +kernel)
def p337:=mk {s(0,6),s(2,8),s(4,16)} (82,154,0) (by decide +kernel)
def p338:=mk {s(0,6),s(2,8),s(6,8)} (100,196,3) (by decide +kernel)
def p339:=mk {s(0,6),s(2,8),s(6,9)} (100,196,3) (by decide +kernel)
def p340:=mk {s(0,6),s(2,8),s(6,14)} (100,196,3) (by decide +kernel)
def p341:=mk {s(0,6),s(2,8),s(8,9)} (70,140,0) (by decide +kernel)
def p342:=mk {s(0,6),s(2,8),s(8,14)} (70,140,0) (by decide +kernel)
def p343:=mk {s(0,6),s(2,8),s(8,16)} (82,166,0) (by decide +kernel)
def p344:=mk {s(0,6),s(2,8),s(9,16)} (82,166,0) (by decide +kernel)
def p345:=mk {s(0,6),s(2,14),s(2,16)} (100,250,6) (by decide +kernel)
def p346:=mk {s(0,6),s(2,14),s(4,6)} (106,210,0) (by decide +kernel)
def p347:=mk {s(0,6),s(2,14),s(4,8)} (70,134,0) (by decide +kernel)
def p348:=mk {s(0,6),s(2,14),s(4,16)} (88,188,0) (by decide +kernel)
def p349:=mk {s(0,6),s(2,14),s(6,8)} (100,184,0) (by decide +kernel)
def p350:=mk {s(0,6),s(2,14),s(6,9)} (106,226,3) (by decide +kernel)
def p351:=mk {s(0,6),s(2,14),s(6,14)} (118,274,6) (by decide +kernel)
def p352:=mk {s(0,6),s(2,14),s(8,9)} (70,142,0) (by decide +kernel)
def p353:=mk {s(0,6),s(2,14),s(8,14)} (82,164,0) (by decide +kernel)
def p354:=mk {s(0,6),s(2,14),s(8,16)} (82,166,0) (by decide +kernel)
def p355:=mk {s(0,6),s(2,14),s(9,16)} (88,200,0) (by decide +kernel)
def p356:=mk {s(0,6),s(2,16),s(4,6)} (118,246,3) (by decide +kernel)
def p357:=mk {s(0,6),s(2,16),s(4,8)} (82,162,3) (by decide +kernel)
def p358:=mk {s(0,6),s(2,16),s(4,16)} (118,242,3) (by decide +kernel)
def p359:=mk {s(0,6),s(2,16),s(6,8)} (112,218,3) (by decide +kernel)
def p360:=mk {s(0,6),s(2,16),s(6,9)} (118,262,6) (by decide +kernel)
def p361:=mk {s(0,6),s(2,16),s(6,14)} (118,274,6) (by decide +kernel)
def p362:=mk {s(0,6),s(2,16),s(8,9)} (82,170,3) (by decide +kernel)
def p363:=mk {s(0,6),s(2,16),s(8,14)} (82,176,3) (by decide +kernel)
def p364:=mk {s(0,6),s(2,16),s(8,16)} (112,216,3) (by decide +kernel)
def p365:=mk {s(0,6),s(2,16),s(9,16)} (118,256,3) (by decide +kernel)
def p366:=mk {s(0,6),s(4,6),s(6,8)} (154,234,0) (by decide +kernel)
def p367:=mk {s(0,6),s(4,6),s(6,9)} (160,284,3) (by decide +kernel)
def p368:=mk {s(0,6),s(4,6),s(6,14)} (160,284,3) (by decide +kernel)
def p369:=mk {s(0,6),s(4,6),s(8,9)} (100,172,0) (by decide +kernel)
def p370:=mk {s(0,6),s(4,6),s(8,14)} (100,172,0) (by decide +kernel)
def p371:=mk {s(0,6),s(4,6),s(8,16)} (112,192,0) (by decide +kernel)
def p372:=mk {s(0,6),s(4,6),s(9,16)} (118,228,0) (by decide +kernel)
def p373:=mk {s(0,6),s(4,8),s(6,8)} (100,172,0) (by decide +kernel)
def p374:=mk {s(0,6),s(4,8),s(6,9)} (100,178,3) (by decide +kernel)
def p375:=mk {s(0,6),s(4,8),s(6,14)} (100,178,3) (by decide +kernel)
def p376:=mk {s(0,6),s(4,8),s(8,9)} (70,124,0) (by decide +kernel)
def p377:=mk {s(0,6),s(4,8),s(8,12)} (70,122,3) (by decide +kernel)
def p378:=mk {s(0,6),s(4,8),s(8,14)} (70,124,0) (by decide +kernel)
def p379:=mk {s(0,6),s(4,8),s(8,16)} (82,148,0) (by decide +kernel)
def p380:=mk {s(0,6),s(4,8),s(9,16)} (82,152,0) (by decide +kernel)
def p381:=mk {s(0,6),s(4,8),s(12,16)} (82,148,0) (by decide +kernel)
def p382:=mk {s(0,6),s(4,16),s(6,8)} (112,188,0) (by decide +kernel)
def p383:=mk {s(0,6),s(4,16),s(6,9)} (118,230,3) (by decide +kernel)
def p384:=mk {s(0,6),s(6,8),s(6,9)} (154,254,3) (by decide +kernel)
def p385:=mk {s(0,6),s(6,8),s(6,14)} (154,254,3) (by decide +kernel)
def p386:=mk {s(0,6),s(6,8),s(8,9)} (100,184,0) (by decide +kernel)
def p387:=mk {s(0,6),s(6,8),s(8,14)} (100,184,0) (by decide +kernel)
def p388:=mk {s(0,6),s(6,8),s(8,16)} (112,218,3) (by decide +kernel)
def p389:=mk {s(0,6),s(6,8),s(9,16)} (112,202,0) (by decide +kernel)
def p390:=mk {s(0,6),s(6,9),s(6,14)} (160,304,6) (by decide +kernel)
def p391:=mk {s(0,6),s(6,9),s(8,14)} (100,188,3) (by decide +kernel)
def p392:=mk {s(0,6),s(6,9),s(8,16)} (112,208,3) (by decide +kernel)
def p393:=mk {s(0,6),s(6,14),s(8,9)} (100,188,3) (by decide +kernel)
def p394:=mk {s(0,6),s(6,14),s(8,14)} (112,218,3) (by decide +kernel)
def p395:=mk {s(0,6),s(6,14),s(8,16)} (112,218,3) (by decide +kernel)
def p396:=mk {s(0,6),s(8,9),s(8,14)} (70,134,0) (by decide +kernel)
def p397:=mk {s(0,6),s(8,9),s(8,16)} (82,158,0) (by decide +kernel)
def p398:=mk {s(0,6),s(8,14),s(8,16)} (82,166,3) (by decide +kernel)
def p399:=mk {s(0,8),s(2,8),s(2,14)} (70,142,0) (by decide +kernel)
def p400:=mk {s(0,8),s(2,8),s(2,16)} (82,170,3) (by decide +kernel)
def p401:=mk {s(0,8),s(2,8),s(4,8)} (70,130,0) (by decide +kernel)
def p402:=mk {s(0,8),s(2,8),s(6,8)} (82,176,3) (by decide +kernel)
def p403:=mk {s(0,8),s(2,8),s(6,14)} (70,142,3) (by decide +kernel)
def p404:=mk {s(0,8),s(2,8),s(8,9)} (70,142,3) (by decide +kernel)
def p405:=mk {s(0,8),s(2,8),s(8,14)} (70,140,0) (by decide +kernel)
def p406:=mk {s(0,8),s(2,8),s(8,16)} (82,166,0) (by decide +kernel)
def p407:=mk {s(0,8),s(2,14),s(2,16)} (82,184,6) (by decide +kernel)
def p408:=mk {s(0,8),s(2,14),s(4,8)} (58,106,0) (by decide +kernel)
def p409:=mk {s(0,8),s(2,14),s(6,8)} (70,142,0) (by decide +kernel)
def p410:=mk {s(0,8),s(2,14),s(8,9)} (58,114,3) (by decide +kernel)
def p411:=mk {s(0,8),s(2,16),s(4,8)} (70,126,3) (by decide +kernel)
def p412:=mk {s(0,8),s(2,16),s(6,8)} (82,170,3) (by decide +kernel)
def p413:=mk {s(0,8),s(2,16),s(6,14)} (82,184,6) (by decide +kernel)
def p414:=mk {s(0,8),s(2,16),s(8,9)} (70,134,6) (by decide +kernel)
def p415:=mk {s(0,8),s(2,16),s(8,16)} (100,188,3) (by decide +kernel)
def p416:=mk {s(0,8),s(4,8),s(6,8)} (82,154,0) (by decide +kernel)
def p417:=mk {s(0,8),s(4,8),s(8,9)} (70,132,3) (by decide +kernel)
def p418:=mk {s(0,8),s(6,8),s(8,9)} (82,166,3) (by decide +kernel)
def p419:=mk {s(0,8),s(6,8),s(8,16)} (94,202,3) (by decide +kernel)
def p420:=mk {s(2,8),s(2,14),s(2,16)} (112,246,6) (by decide +kernel)
def p421:=mk {s(2,8),s(2,14),s(6,8)} (82,188,3) (by decide +kernel)
def p422:=mk {s(2,8),s(2,14),s(6,14)} (94,226,6) (by decide +kernel)
def p423:=mk {s(2,8),s(2,14),s(8,14)} (82,188,3) (by decide +kernel)
def p424:=mk {s(2,8),s(2,14),s(8,16)} (82,184,0) (by decide +kernel)
def p425:=mk {s(2,8),s(2,16),s(6,8)} (94,226,6) (by decide +kernel)
def p426:=mk {s(2,8),s(2,16),s(6,14)} (94,226,6) (by decide +kernel)
def p427:=mk {s(2,8),s(2,16),s(8,14)} (82,188,3) (by decide +kernel)
def p428:=mk {s(2,8),s(2,16),s(8,16)} (112,246,6) (by decide +kernel)
def p429:=mk {s(2,8),s(6,8),s(6,14)} (100,212,6) (by decide +kernel)
def p430:=mk {s(2,8),s(6,8),s(8,14)} (82,188,3) (by decide +kernel)
def p431:=mk {s(2,8),s(6,8),s(8,16)} (94,226,6) (by decide +kernel)
def p432:=mk {s(2,8),s(6,14),s(8,16)} (82,188,3) (by decide +kernel)
def p433:=mk {s(2,14),s(2,16),s(6,8)} (94,226,6) (by decide +kernel)
def p434:=mk {s(2,14),s(2,16),s(6,14)} (112,328,12) (by decide +kernel)
def p435:=mk {s(2,14),s(2,16),s(8,16)} (112,246,6) (by decide +kernel)
def p436:=mk {s(2,14),s(6,8),s(8,16)} (82,188,3) (by decide +kernel)
def p437:=mk {s(2,16),s(6,8),s(6,14)} (112,246,6) (by decide +kernel)
def p438:=mk {s(2,16),s(6,8),s(8,16)} (112,246,6) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,1,0,2,0,3,0,4,5,0,0,6,0,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<3584 then (if k<1792 then (if k<896 then (if k<448 then (if k<224 then (if k<96 then (if k<32 then 21196405689461578865930694767468800774070716787131715178964525353697293290108442889227209931317378940605388006697806686330880 else (if k<64 then 681301155958056418155531798660222254100372420140653418383678637100114673007840966454090343720404220928188967198664196 else 240692357915438603586504855228652099388191155480060808596572480960416224116736)) else (if k<160 then (if k<128 then 96052160284101682397474345546451246430540266839641084754974270749820721239287392610012441035675831598052832658325504 else 9941235971460043265243850231512350527507834051958066671487701743476148689730295998913058703935755775901696000) else (if k<192 then 99385634640867392373996991374496060950332524243967556780217141215648651779829341161329227393446738173921696178160890741260288 else 11657985848996006273425151039703680877003296275499823692875343718660450320284464766073594467342903187900235446886984967816240))) else (if k<320 then (if k<256 then 45060594030959833168097732189564451108079754979538397526147365816188713685127633419509266072313003226237296470318573782608565 else (if k<288 then 723054110367144409902168146483111939064461977671071988593404694181015346656512747056161215759386545860749048121174595207168 else 45220360538668176279238939684379853597823857355678537645138582857382383648427715214462790585734859039414512841624232529420530)) else (if k<384 then (if k<352 then 86949519187056823383238498746800318854846549552246291779085106938500649816086624032008151530260910860487724063981309816595598 else 2743984378729856659384720888344270133937420106749680802452661342779390642390935237141777439464877197708676192195532923493) else (if k<416 then 25886467465119890181569634196158092013600411218919078450730172570742643776347618216276084071413767835655398975930380248065555 else 16526399345055246827585660842694167536546505812880494148259082128914970994416146354893935433528749629798044454175018576659850)))) else (if k<672 then (if k<544 then (if k<480 then 27703204210283277234654772124266215350405976744350054373827481399291919213043690260483172522110649585575600331673086592803986 else (if k<512 then 88044719668020997289491977386214023922987888046604306945102018501561566611400868638052106816218465244309262200167484503375872 else 49186696319057080588802870251016297946558725609095432826298775723152573916054041912436485826243964676554434495788986909692073)) else (if k<608 then (if k<576 then 1570008166319400621848186468944391172627076726641769951744006982888514344077068938652285468785435271402341602391681422995595 else 6946907857144960225791011682043248422435775120902607609863165975328570566020225971690218488936918604774017215801876911154188) else (if k<640 then 47699674871631821993730468488838232730877643489941380459466395601406316259870679724457903103854887256175939368509988904370577 else 24920774097455903648960663297878760485076650194138867274511985878352028095512245268215114240909664784845973452594242892530011))) else (if k<768 then (if k<704 then 90981030326969105257521444548759236894780124997373668771202356830522164556554828960364865893054794600321711403507270654601533 else (if k<736 then 84759771891632658223433088737202850268082746484430941228970060515418871527506159302449708873892300313237050985802727166055730 else 15517860218289240932350902645149664354325749536224762148394688758806163784531826653309378113224601810332792158599568830477)) else (if k<832 then (if k<800 then 131958745637970001598619098834470320011216620576829017373776898696883275669578716482449349532166802853954449487207192523256086 else 320522979661057737934167702652568608241722034307896277660098741) else (if k<864 then 0 else 0))))) else (if k<1344 then (if k<1120 then (if k<992 then (if k<928 then 0 else (if k<960 then 0 else 63688835902249512798463410536380254201170667649849381322457745354742979485931132362467181997444775813944117710536488354054144)) else (if k<1056 then (if k<1024 then 5344541725095355617139886882310911839829755271436089297967846991508714029174699732669917724842753993567820441468072668327 else 43823713547687477764730001176676554215932832209712400126171244968766004116449827099445995185103933623366761103750347859648644) else (if k<1088 then 65204638513255055796768016006944799875627599782521635148219953868742779341893361453069026652320379852594028700145975211229184 else 148487139649549598228282204456644181487769437082638519548678310620461396252700127854586799117246985195419168680786783545822301))) else (if k<1216 then (if k<1152 then 68544602497273048997028316560402413471542404740830253497104987431179664584010683445758281603135883392857646135471552828816388 else (if k<1184 then 2177857186058905176654279910399485320089396691630863070282944941555528294396705889381825733378 else 5374657173658711747752412245309612118967425534877632448037233645326299115131584716309624491005247753055273846185166561280)) else (if k<1280 then (if k<1248 then 49089175448783251345453048942769457004406078971941597088315403082451283242986370940037877156515050636947742260923371327711871 else 153321738136562932810243031273690765734121576144030360258575364583588133076645800819023414607310404543987688843553101186074953) else (if k<1312 then 64287692964851676248073763706186983623312355418276348575432095340435963198407842145957316970579003528062600988788955031797760 else 16053181840442204596075616101421477265111744925456103568527977901791024254242933567204504064434995867334404382018587003792384)))) else (if k<1568 then (if k<1440 then (if k<1376 then 2478959882963432246069682405122891399390761276774934325393451981780185964253608637873076403609848280907221772379449006342144 else (if k<1408 then 97326591637524221525033869604997544754595587456198028197194520833992207831655107053505435942597693939114706123041074999607576 else 6105217199482445181483986407217456570451954597492913882600283638882206676087665281213944129727396032086261208955564073104)) else (if k<1504 then (if k<1472 then 16836270558812320232195279773548107629565774995392211694840063366208421069939389040314846219172570694940178168228638176750380 else 67869331608923943276922289054763768665575806897856893101271043319075017196629043247072853050390789720923968030290962524013769) else (if k<1536 then 49133465567800134760012137054854448813515744996212122039578993359162943698219661411960707176852415590391409158608828095270077 else 22170554412563726878323611992431020697454626534091716158294105713804838989573541848578739440594441909155174202880775807823171))) else (if k<1664 then (if k<1600 then 10443751546401513258672927594386753758189751494721390743790451906233002059791316752656361907700084285633181669638925336680 else (if k<1632 then 3281100262161151967498726183184921528963693487776412715108089067436899112384583283221429917623690580415040837708756174639655 else 92383515477486714577550931797877306885282359784178429002730481877088082832425138287079130892839299752283396422003858346934566)) else (if k<1728 then (if k<1696 then 163140283626985829675653477163045458696706760563302637375104522860458045998993509799864088451225039035169262428160 else 149354979925655415025790538596124191158231133873210821881606505022373518973558048997204371681713850318900852037567931545026560) else (if k<1760 then 15918530295890745623961295358187397664248384922659848782914027708292022784703034340693456352445280207779501183060278254607 else 32040556978965059224836854285850255561063112556858833418123874624077602071835458741017679898393512413987010572257558933098834)))))) else (if k<2688 then (if k<2240 then (if k<2016 then (if k<1888 then (if k<1824 then 59850632018006123521000992408289476560433988523814810291679285647415311023296477694127478837515049646756246785542747020345942 else (if k<1856 then 34691846245539782554989262818596004691745696779490415241663703738099109327776551300247855898873101262941359966054780791425145 else 88133043205111211131911016188211494765222111968762111922947573157156735133288358079384422262847716668114089181255449349072732)) else (if k<1952 then (if k<1920 then 138315679838754352361256888218299776156900194395554566675030879457589507652322147752817067306547323155180940499879726668302891 else 5364716860687967066446511036090827026427713857602996465859098725784314096381730621360712568955015603171418243914436761890) else (if k<1984 then 18143644371398025269840187130866730787304965883628287087227908118086872492330280879751763533302887469532175546233998208822508 else 102356606526546206218871092032721019961783166961250936033510769401670463302960723811283670868607040048238461456976180678757237))) else (if k<2112 then (if k<2048 then 27912151740927874949531703926133198416074573764556064651771879236683810782213323746282629057259719701048602016492202826265444 else (if k<2080 then 2788830536373121868111774239579311701751144976031237869909479860900803845605517905078175199102832164100148645342662214288698 else 5533093562514794950379876974992095444418554850975847773417744676131851462425696509159172357947072885112924107263499301062)) else (if k<2176 then (if k<2144 then 49771170133760429213740469869530390279533510076150549882177856231207161445022824111397948944521842026283100125063873364640166 else 132118978337307910258332042980561787299180347525561020088840445805725838224301775064381519710790996095128186685653647462809785) else (if k<2208 then 66847094457145769958525100455138368429420071594757213231297779322154300181900707019092880894708045673852623813516647584505094 else 37866112655245642176597906854995509213571033082971410531608456791051291162039356560659107868900576714976965099165145063746698)))) else (if k<2464 then (if k<2336 then (if k<2272 then 92373172007132135256936153189213587212281532471101026618775957307955453996230458883195703443472070736267904617782472849851554 else (if k<2304 then 22826547473351018462680647697133655045404815261663733939374363364411944343539852452972791139464978655954866427 else 0)) else (if k<2400 then (if k<2368 then 0 else 0) else (if k<2432 then 0 else 0))) else (if k<2560 then (if k<2496 then 0 else (if k<2528 then 0 else 0)) else (if k<2624 then (if k<2592 then 0 else 6861673430627169190104292831770702163897336128780306359640014307985774560037538021570672919608983048671364539011663025668096) else (if k<2656 then 85730697879543095368188309614898125768668416379016948904998847558903279439121114942932829635938890507110645792813479006045505 else 15846964859613734501984913730771253822778854949943772660382884124840705330706281300187853440048872420614918815981607841851))))) else (if k<3136 then (if k<2912 then (if k<2784 then (if k<2720 then 134314022304266864712069950517245290217313293393367741950954548909786979459926272499597603996442589966377975478635489164456335 else (if k<2752 then 131994946802594602721519885115479547715373450238885051532151177201462508441912032707034025519130567876862349403711548952780986 else 141455801889688718828136507761765568076235721881317417546141030455119425756918952604122465195718531528872762213329593880809735)) else (if k<2848 then (if k<2816 then 16794953335763935932022756122323653587961259908017318994775076185716694787958844880581162001056832730326358944508820816608396 else 91154216398600744140885762614654464254970492316267170029781807604802882334546067661423420352426682962701397819813934713119977) else (if k<2880 then 29707194043113427098726512686980978531591160100884236746097067131762283535941929324452693646743638163761069047566867986649326 else 1590227750297951770265770225401141573181568357904277549861872415759419631271936))) else (if k<3008 then (if k<2944 then 32932943532254426524441560606350572997288565036763774050257692647059743200734872977015444931235511977598376356095321134071808 else (if k<2976 then 58255557530719655823762795816193345462625553091438607220652089209917534690797856072876850133149431220196029169930925452132352 else 2320254637139517648248049635590146257236813969616630925591487774318292524577640764589510417632293433705271947777727743676)) else (if k<3072 then (if k<3040 then 5278567705648480514158763670936661385314379074259530736957776162766714702366086538963392568842205076009246188021304363781 else 132768961629373289509159639040447961491607316673819920152210024812409060232996961010658799614516769673620070304193171397388629) else (if k<3104 then 67022563895861718952866364842815237800235059238130774108688658448046372723805168058374164460482091651363952459811948864172053 else 14365169549854152640797412295338401700099195213681037052412268218456824407660533958160798279546158379351977954323309959055440)))) else (if k<3360 then (if k<3232 then (if k<3168 then 95989530894164199924764888192949009602632358971603665553124797764339492364496581828059093304576229702562186380949757021301037 else (if k<3200 then 59460994875448659954629646267619879154698982944443820662016383313297401274599739731924580102708908195344914356967862916839993 else 24034929926496305551427095619797125630183085593665911061994495820185209906657321724531613602626363)) else (if k<3296 then (if k<3264 then 103637455428840512536093176870975002618760784907816422293429283901623859711271511198779285306212721851366799402529745216208896 else 2716241979773873910395468966353835024800740868334904397542273351939609486063109431251237985567959803128112492766823388059) else (if k<3328 then 23717390176169057732597410147911343179295176619512334885848633679527171862410178970830846239129494968170325676049884294931974 else 37473610668849978755427043895662483308594009444575537764451993739766554828721527043333676649929015250338131088190746802488662))) else (if k<3456 then (if k<3392 then 49372618313665034461749940072233767355012160263631484877501517275829124698527341252215679982910547336515887517175737922200689 else (if k<3424 then 85080685154303812470094584202971093172384271698142447971634210786197842379511066261405774891103430156567298468889186268885166 else 64936128028827966544652837267803178008713218676820108576054222286023230037166678381499996002132322781983464556384486829513416)) else (if k<3520 then (if k<3488 then 27041873937651467838830425650423241162599417920148843712175479639090909196542213116788860077643720828195090960438312286781440 else 141104579703828737730534265162917480439219327912209197740242011703311661804810352769461691922979902001953652032926293492416899) else (if k<3552 then 102842951730178985418401480819549175272677186102151422297400730729682123457129874307355711204963733407873195615890764431454561 else 3009260404422367107339390619148429546291640521491780201979072366936280729509341751696800538853))))))) else (if k<5376 then (if k<4480 then (if k<4032 then (if k<3808 then (if k<3680 then (if k<3616 then 114108048139345068404940936489316862679042314004100240910940484202523290172574816557185766272123378151302259518578250043359232 else (if k<3648 then 70513807593791990673393644144039393697877985777516489795156110095223803111840635902310019663952078891827416585786104856328570 else 3384576355340705131302932560460446937220408647065159079409889171528634168415169484618868649976375807499147358255086260118)) else (if k<3744 then (if k<3712 then 89294707693825479174295877775652688094634523215910733758693958117012954422644992697533589078422632026433430586336636072969976 else 87694275072754123332773914985977858845535203550103881269521852875987974125585608217347452542939532665718113007828014962053353) else (if k<3776 then 68936220094646889530690540731839906231637437719706176334472685345761042704303092675311678824960017530767243560030904748624533 else 18745977129280032775459403356982133419319292862722042017144284328787976795942095789123285416263719163281869969183651135867))) else (if k<3904 then (if k<3840 then 67952269684701386089139871205278269901232779412998160110046158053500297644740817085008439025853880653675474502869544159150080 else (if k<3872 then 29172231903567186648975485099278330205325118893023666769175805348129154788619919938792319756353599167564667453986613936770139 else 10973417952424294995330165984231272003287021590305172240953427876731633894007121273500239654496241889347637288094241130716)) else (if k<3968 then (if k<3936 then 37783480658223752329973583801170608128650506160333049493010410642845631587517340396212476467637239293614649795015118049762512 else 9960177863858516240349139137683143939374361595794378492327918241113245) else (if k<4000 then 155800507870872577755231659286352458024057477580171749619126417150859365411633822177793949367106284774068923832673941250375680 else 124939579331546722594883814674608490791269076259899387982443115948566889615626132904275658616401151925627680469126904841531811)))) else (if k<4256 then (if k<4128 then (if k<4064 then 11796363175184763840452231945089281966941992081386339910571811367317697660333206001324470313566508175341484558126375600586987 else (if k<4096 then 131162024307813692012950475755231475302778156352880054846281266421436551540568520705635009590848144231867557104696858952220942 else 138012239703318345777849967384051943197949123002315139807308144309612956556249119498475678264906190206254189378602983298695168)) else (if k<4192 then (if k<4160 then 130116452512653275107351184377449008141479756901645143189896820914304753582240737788077549626549198023165204474119558533397010 else 95643375758891308291889909623181881496486806126089173188036383334592126271204281671070562338956455144579688894259100152684544) else (if k<4224 then 11873376585504420451564184186906604138331775571213662394100701737634074687749519892 else 79739878694132138076908665846475263661193237906688381929277474237152814335341933754599312755589249035044187499936480516636672))) else (if k<4352 then (if k<4288 then 90313659542834911828913418358561791458237475551459071646180104321993918061189392591173835345743750554285131803905117884130480 else (if k<4320 then 35766054629789156443926699484616559001381387255097304479573566405097013479028137002758168797215732747865192133810221821272064 else 164842540074965560269196801380847470763371587155950520471728807449868355837271849457576958681636842981611865080941472120355586)) else (if k<4416 then (if k<4384 then 17102372464105026943035105230632 else 17465100500945819633559877994371432459117215116482331556157660783361981119161615818847783918353430956865509352817827569664) else (if k<4448 then 15999665197956607355129146405820001255543184001165179968965419257681759158998902291826125264210177097493198826005494934275 else 122332856274917505837217026343388425062699289139038045952088081991826819655584512965493874642640883619119171709237710087705372))))) else (if k<4928 then (if k<4704 then (if k<4576 then (if k<4512 then 21301160809002598338743220664902137660221605805913238108214378121982020943040919362937790957138701815007750475452380973765417 else (if k<4544 then 110575118795111720259362551435097673394917319756196121024074659432726900968092348350226176915908207866356856952043940593714259 else 108901579718613153014294405500029252571991868685962023082543071713043883399597900441193689639601493642616900136724456340520960)) else (if k<4640 then (if k<4608 then 110089396239148990259147282022880979514342688205156435840371907888237254941155454379621543104753283542232230126012461301634195 else 106071122689987025335745107704823784863441506895440601713107969468065517611241148849931630627377787074131794493733605709191208) else (if k<4672 then 108020678509038172110542536887139605311625686305695339217802022446779531885010706195177943257494138869829858780271609360072704 else 12940615473385459889997036573547831045384986936874119023644095140679262415453270641856010969199368341804257075326849188964))) else (if k<4800 then (if k<4736 then 13137287813706725894852585940723541639898880202959603438858586780060420247077332012099670274264520577425891624785429642272 else (if k<4768 then 150369576485656004663543483035587238167675287670710902682697124938196182789863795461824955198010895034630323335094492423509087 else 3241266456008775970135957597921170321005226308121095290516877693237367269623225051638152661224485142836404)) else (if k<4864 then (if k<4832 then 85661141640045863201500446823413422459528147992788526879739408352671388202107213224037277650360138838905442156312074383261696 else 106216157592184517785384404579013354654069824108500891038887464504871891359285342026801184702844591168722459282040545570387516) else (if k<4896 then 107476139003581394066457580488282075034165677067515436944125303167211683858509631026452847040641813839297382658311618994978816 else 107049752570599625298587440637437542870588826250653116805233362122284854623953304334633396355695742984717697562678578952164983)))) else (if k<5152 then (if k<5024 then (if k<4960 then 116690597733772615299065030733247632973705685177941008381006761366844839068008279016340994495106684899945360836743318616348343 else (if k<4992 then 46320852863289812650373902239111813393728769198796875406113702728545469999557056266434657201852852344482181675695413483937818 else 86299039345947340055648677855659512627795145694153181208036227658256150012930319634861254746667092628206185782727875468304384)) else (if k<5088 then (if k<5056 then 13902401018805735086386910754458102320946553400366760621772763623951610753026690046303185971055065089860176444276836286464 else 28882929451754390120437084960803273011877022922888623552654944192613513151614950613805983558422798751624420267391541978063659) else (if k<5120 then 44769414115294046715502496837819245505157133376155332193664071903764734543035680285060609345591357 else 68626412410184344637828012708504647856244053650056067089606818155555140519996834364597881136233047571318335527193648293740544))) else (if k<5248 then (if k<5184 then 113099197093979862463329332206341928472574939420511065579738511416655337121236363443671001567071403334918151375786020088722804 else (if k<5216 then 18265032814351023389905971396402772320748395732882691591693692446230006540635834195113128830602080464944924793335289194993035 else 86550184551485638418239760251202604692788671873982773945530130249979438990816232722932689388150512889438143246145782760344445)) else (if k<5312 then (if k<5280 then 66798146853106565425133216677743227267575397074 else 14543232986347327378395162173926405297010364365902724347329065547649319657646797153112107229444759472272546942340816128966656) else (if k<5344 then 37535585909126283220520135677084230395755387306811405633892677014635613375264776965503326555948677930387118327110308868359475 else 16031060885662367987355794554643554001205511621623582917980458543717917268646161680669823766754558836481625077243991188601)))))) else (if k<6272 then (if k<5824 then (if k<5600 then (if k<5472 then (if k<5408 then 137821143516983772745993161109963871941259908005976542429917932694608618033046194709165241027953367454910407167129669321102723 else (if k<5440 then 106690908219605625305426025033473322733488085030888539610071092569272865333974600243031916290755285163769872423644568569738994 else 33176747540745968115666668170624603007474215945979767971233729733927018093766994714319369598353317182086497589267611441746985)) else (if k<5536 then (if k<5504 then 78427306711927607327947743677138657472355713705302941903602999377511838838864336052808193940732141366390422932713114383819784 else 76952697647912390860272899787772151301298632496092113423693685953234151585358235851928077292907840817611118432764778923429564) else (if k<5568 then 76340409835902539862923017243428401110511716340876462387099993692258296032556908959318851013606187472372483332606871064383119 else 77678225686710633764233809324192929045866814040521174218711797633629681438281074069559537382748846145856993698231894560607922))) else (if k<5696 then (if k<5632 then 8078082759220372528224540710854921443862942256692579209949326191553349134621087142066313327218307565549447252302314346521 else (if k<5664 then 162732662232535007772805120816115002284619268245448455522768485332061077421130024430332297626060055040483904467382970732023303 else 130588704127912208786413793828919097378064317652203251510093364844088706987901324935957709160865179916122921321568107162255360)) else (if k<5760 then (if k<5728 then 19589918514945916731173642790261976776819240791951945663569749115190144078429982249150595411659257592792534410880821657600 else 16834080760161334423837843361544680623976028779061268229302886738069511310051672594357766248119696844634426963) else (if k<5792 then 162537138276535035941023291056273728078750307709472236788620679698435009942893373646867893048642163157442041848474911884967936 else 75390251438039633124298601853845152782199745832513699162741888980096875056945589327024474963916951822895277617560638494183996)))) else (if k<6048 then (if k<5920 then (if k<5856 then 76629862366428980633387274555749474411326659074617688708965042486097579222792543339181537039047599211420353861728389107293755 else (if k<5888 then 9434917496525144437705742438151080568720237619160014430898391318350474406310944920695429520217287717745741728529668267639 else 158796752267436228887324771797413841424415592355892077594590735536487583364117016142366667605852234905490030732631290486972087)) else (if k<5984 then (if k<5952 then 116463604379015385170147121259723139384663450033398049271157240276204267987589473044238515925404408690594803680486270687895056 else 117026303505100466731975136814394302640318964908612912716143677727235846634952143702938995523736290859948578555819819972042419) else (if k<6016 then 46279531821244931991997537295426020079068838256986065571189925198698265905583283882512129180640714368864143593341741884055580 else 129227944201287304587108095009624163959844212997415859135297200221049519362932387675487730539660391061117575727249316134871040))) else (if k<6144 then (if k<6080 then 9983790620724050346886303942478317437640496216978165658162502227334406014477868441280161741115735862018826170087198613504 else (if k<6112 then 81665380959279025444756761507971896217944988987509259493039948194780547709532711970329727384356041493560596452917374589693691 else 62033581370115917821868154469590771224424586250373013661216471046536714286149390742345547654367301)) else (if k<6208 then (if k<6176 then 68605756932888252635336286983374448531281337067064523351634634025883994323446260508551318002578256388081719400389808872226816 else 81357886743879386767088302032395378831748747245043304423817832496766815401379476941371737476915821528274430536544192637619583) else (if k<6240 then 59666242584625125225855650583195624547815027618820560395642515464626198780182642226102980405003701260237627150937780487499659 else 99540192563048709432585065773417483582729922983301290929791797558542259434351626948532063299529468831879110261231526357240649))))) else (if k<6720 then (if k<6496 then (if k<6368 then (if k<6304 then 43620048650431508713459016414004295621023574621 else (if k<6336 then 14336653797416041895095105549754262619374664031162216841656623257012547364708053251007922207739574415618489572647598276214784 else 79016847476293196156132610907755205995680776776708917936581144455236705466589298731953517426855788465187983534498922912787762)) else (if k<6432 then (if k<6400 then 5762734939394795539627469133332914705901058421699332057409459120643586885453067862518981770495683076230577638284471166579 else 137593933897156586231971758027712761830713402431150095174097918256595688495113254947813428662967401087037056309950845441191811) else (if k<6464 then 119892923311398751887084597372532664169836928811467391544101670593238769785740778034801026349533967736286159785743031981801202 else 166353340357676053677567125840800388989168499281105515985867270304603644974252849156928915179742957565628034506905401146324660))) else (if k<6592 then (if k<6528 then 75059660401506661585006439066503124986481318963064874474738294714116082369601375637667770717798442753130129731193412983414641 else (if k<6560 then 3174976986361579814642720796835615046932141090889426164812758707757 else 0)) else (if k<6656 then (if k<6624 then 0 else 0) else (if k<6688 then 0 else 0)))) else (if k<6944 then (if k<6816 then (if k<6752 then 0 else (if k<6784 then 0 else 0)) else (if k<6880 then (if k<6848 then 0 else 0) else (if k<6912 then 0 else 0))) else (if k<7040 then (if k<6976 then 0 else (if k<7008 then 0 else 0)) else (if k<7104 then (if k<7072 then 0 else 0) else (if k<7136 then 0 else 0))))))))) >>> (13*(k%32)))%8192
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/512)<8 then (if (c/512)<4 then (if (c/512)<2 then (if (c/512)<1 then a0 else a1) else (if (c/512)<3 then a2 else a3)) else (if (c/512)<6 then (if (c/512)<5 then a4 else a5) else (if (c/512)<7 then a6 else a7))) else (if (c/512)<12 then (if (c/512)<10 then (if (c/512)<9 then a8 else a9) else (if (c/512)<11 then a10 else a11)) else (if (c/512)<14 then (if (c/512)<13 then a12 else a13) else (if (c/512)<15 then a14 else a15)))),(if (c%512)<219 then (if (c%512)<109 then (if (c%512)<54 then (if (c%512)<27 then (if (c%512)<13 then (if (c%512)<6 then (if (c%512)<3 then (if (c%512)<1 then p0 else (if (c%512)<2 then p1 else p2)) else (if (c%512)<4 then p3 else (if (c%512)<5 then p4 else p5))) else (if (c%512)<9 then (if (c%512)<7 then p6 else (if (c%512)<8 then p7 else p8)) else (if (c%512)<11 then (if (c%512)<10 then p9 else p10) else (if (c%512)<12 then p11 else p12)))) else (if (c%512)<20 then (if (c%512)<16 then (if (c%512)<14 then p13 else (if (c%512)<15 then p14 else p15)) else (if (c%512)<18 then (if (c%512)<17 then p16 else p17) else (if (c%512)<19 then p18 else p19))) else (if (c%512)<23 then (if (c%512)<21 then p20 else (if (c%512)<22 then p21 else p22)) else (if (c%512)<25 then (if (c%512)<24 then p23 else p24) else (if (c%512)<26 then p25 else p26))))) else (if (c%512)<40 then (if (c%512)<33 then (if (c%512)<30 then (if (c%512)<28 then p27 else (if (c%512)<29 then p28 else p29)) else (if (c%512)<31 then p30 else (if (c%512)<32 then p31 else p32))) else (if (c%512)<36 then (if (c%512)<34 then p33 else (if (c%512)<35 then p34 else p35)) else (if (c%512)<38 then (if (c%512)<37 then p36 else p37) else (if (c%512)<39 then p38 else p39)))) else (if (c%512)<47 then (if (c%512)<43 then (if (c%512)<41 then p40 else (if (c%512)<42 then p41 else p42)) else (if (c%512)<45 then (if (c%512)<44 then p43 else p44) else (if (c%512)<46 then p45 else p46))) else (if (c%512)<50 then (if (c%512)<48 then p47 else (if (c%512)<49 then p48 else p49)) else (if (c%512)<52 then (if (c%512)<51 then p50 else p51) else (if (c%512)<53 then p52 else p53)))))) else (if (c%512)<81 then (if (c%512)<67 then (if (c%512)<60 then (if (c%512)<57 then (if (c%512)<55 then p54 else (if (c%512)<56 then p55 else p56)) else (if (c%512)<58 then p57 else (if (c%512)<59 then p58 else p59))) else (if (c%512)<63 then (if (c%512)<61 then p60 else (if (c%512)<62 then p61 else p62)) else (if (c%512)<65 then (if (c%512)<64 then p63 else p64) else (if (c%512)<66 then p65 else p66)))) else (if (c%512)<74 then (if (c%512)<70 then (if (c%512)<68 then p67 else (if (c%512)<69 then p68 else p69)) else (if (c%512)<72 then (if (c%512)<71 then p70 else p71) else (if (c%512)<73 then p72 else p73))) else (if (c%512)<77 then (if (c%512)<75 then p74 else (if (c%512)<76 then p75 else p76)) else (if (c%512)<79 then (if (c%512)<78 then p77 else p78) else (if (c%512)<80 then p79 else p80))))) else (if (c%512)<95 then (if (c%512)<88 then (if (c%512)<84 then (if (c%512)<82 then p81 else (if (c%512)<83 then p82 else p83)) else (if (c%512)<86 then (if (c%512)<85 then p84 else p85) else (if (c%512)<87 then p86 else p87))) else (if (c%512)<91 then (if (c%512)<89 then p88 else (if (c%512)<90 then p89 else p90)) else (if (c%512)<93 then (if (c%512)<92 then p91 else p92) else (if (c%512)<94 then p93 else p94)))) else (if (c%512)<102 then (if (c%512)<98 then (if (c%512)<96 then p95 else (if (c%512)<97 then p96 else p97)) else (if (c%512)<100 then (if (c%512)<99 then p98 else p99) else (if (c%512)<101 then p100 else p101))) else (if (c%512)<105 then (if (c%512)<103 then p102 else (if (c%512)<104 then p103 else p104)) else (if (c%512)<107 then (if (c%512)<106 then p105 else p106) else (if (c%512)<108 then p107 else p108))))))) else (if (c%512)<164 then (if (c%512)<136 then (if (c%512)<122 then (if (c%512)<115 then (if (c%512)<112 then (if (c%512)<110 then p109 else (if (c%512)<111 then p110 else p111)) else (if (c%512)<113 then p112 else (if (c%512)<114 then p113 else p114))) else (if (c%512)<118 then (if (c%512)<116 then p115 else (if (c%512)<117 then p116 else p117)) else (if (c%512)<120 then (if (c%512)<119 then p118 else p119) else (if (c%512)<121 then p120 else p121)))) else (if (c%512)<129 then (if (c%512)<125 then (if (c%512)<123 then p122 else (if (c%512)<124 then p123 else p124)) else (if (c%512)<127 then (if (c%512)<126 then p125 else p126) else (if (c%512)<128 then p127 else p128))) else (if (c%512)<132 then (if (c%512)<130 then p129 else (if (c%512)<131 then p130 else p131)) else (if (c%512)<134 then (if (c%512)<133 then p132 else p133) else (if (c%512)<135 then p134 else p135))))) else (if (c%512)<150 then (if (c%512)<143 then (if (c%512)<139 then (if (c%512)<137 then p136 else (if (c%512)<138 then p137 else p138)) else (if (c%512)<141 then (if (c%512)<140 then p139 else p140) else (if (c%512)<142 then p141 else p142))) else (if (c%512)<146 then (if (c%512)<144 then p143 else (if (c%512)<145 then p144 else p145)) else (if (c%512)<148 then (if (c%512)<147 then p146 else p147) else (if (c%512)<149 then p148 else p149)))) else (if (c%512)<157 then (if (c%512)<153 then (if (c%512)<151 then p150 else (if (c%512)<152 then p151 else p152)) else (if (c%512)<155 then (if (c%512)<154 then p153 else p154) else (if (c%512)<156 then p155 else p156))) else (if (c%512)<160 then (if (c%512)<158 then p157 else (if (c%512)<159 then p158 else p159)) else (if (c%512)<162 then (if (c%512)<161 then p160 else p161) else (if (c%512)<163 then p162 else p163)))))) else (if (c%512)<191 then (if (c%512)<177 then (if (c%512)<170 then (if (c%512)<167 then (if (c%512)<165 then p164 else (if (c%512)<166 then p165 else p166)) else (if (c%512)<168 then p167 else (if (c%512)<169 then p168 else p169))) else (if (c%512)<173 then (if (c%512)<171 then p170 else (if (c%512)<172 then p171 else p172)) else (if (c%512)<175 then (if (c%512)<174 then p173 else p174) else (if (c%512)<176 then p175 else p176)))) else (if (c%512)<184 then (if (c%512)<180 then (if (c%512)<178 then p177 else (if (c%512)<179 then p178 else p179)) else (if (c%512)<182 then (if (c%512)<181 then p180 else p181) else (if (c%512)<183 then p182 else p183))) else (if (c%512)<187 then (if (c%512)<185 then p184 else (if (c%512)<186 then p185 else p186)) else (if (c%512)<189 then (if (c%512)<188 then p187 else p188) else (if (c%512)<190 then p189 else p190))))) else (if (c%512)<205 then (if (c%512)<198 then (if (c%512)<194 then (if (c%512)<192 then p191 else (if (c%512)<193 then p192 else p193)) else (if (c%512)<196 then (if (c%512)<195 then p194 else p195) else (if (c%512)<197 then p196 else p197))) else (if (c%512)<201 then (if (c%512)<199 then p198 else (if (c%512)<200 then p199 else p200)) else (if (c%512)<203 then (if (c%512)<202 then p201 else p202) else (if (c%512)<204 then p203 else p204)))) else (if (c%512)<212 then (if (c%512)<208 then (if (c%512)<206 then p205 else (if (c%512)<207 then p206 else p207)) else (if (c%512)<210 then (if (c%512)<209 then p208 else p209) else (if (c%512)<211 then p210 else p211))) else (if (c%512)<215 then (if (c%512)<213 then p212 else (if (c%512)<214 then p213 else p214)) else (if (c%512)<217 then (if (c%512)<216 then p215 else p216) else (if (c%512)<218 then p217 else p218)))))))) else (if (c%512)<329 then (if (c%512)<274 then (if (c%512)<246 then (if (c%512)<232 then (if (c%512)<225 then (if (c%512)<222 then (if (c%512)<220 then p219 else (if (c%512)<221 then p220 else p221)) else (if (c%512)<223 then p222 else (if (c%512)<224 then p223 else p224))) else (if (c%512)<228 then (if (c%512)<226 then p225 else (if (c%512)<227 then p226 else p227)) else (if (c%512)<230 then (if (c%512)<229 then p228 else p229) else (if (c%512)<231 then p230 else p231)))) else (if (c%512)<239 then (if (c%512)<235 then (if (c%512)<233 then p232 else (if (c%512)<234 then p233 else p234)) else (if (c%512)<237 then (if (c%512)<236 then p235 else p236) else (if (c%512)<238 then p237 else p238))) else (if (c%512)<242 then (if (c%512)<240 then p239 else (if (c%512)<241 then p240 else p241)) else (if (c%512)<244 then (if (c%512)<243 then p242 else p243) else (if (c%512)<245 then p244 else p245))))) else (if (c%512)<260 then (if (c%512)<253 then (if (c%512)<249 then (if (c%512)<247 then p246 else (if (c%512)<248 then p247 else p248)) else (if (c%512)<251 then (if (c%512)<250 then p249 else p250) else (if (c%512)<252 then p251 else p252))) else (if (c%512)<256 then (if (c%512)<254 then p253 else (if (c%512)<255 then p254 else p255)) else (if (c%512)<258 then (if (c%512)<257 then p256 else p257) else (if (c%512)<259 then p258 else p259)))) else (if (c%512)<267 then (if (c%512)<263 then (if (c%512)<261 then p260 else (if (c%512)<262 then p261 else p262)) else (if (c%512)<265 then (if (c%512)<264 then p263 else p264) else (if (c%512)<266 then p265 else p266))) else (if (c%512)<270 then (if (c%512)<268 then p267 else (if (c%512)<269 then p268 else p269)) else (if (c%512)<272 then (if (c%512)<271 then p270 else p271) else (if (c%512)<273 then p272 else p273)))))) else (if (c%512)<301 then (if (c%512)<287 then (if (c%512)<280 then (if (c%512)<277 then (if (c%512)<275 then p274 else (if (c%512)<276 then p275 else p276)) else (if (c%512)<278 then p277 else (if (c%512)<279 then p278 else p279))) else (if (c%512)<283 then (if (c%512)<281 then p280 else (if (c%512)<282 then p281 else p282)) else (if (c%512)<285 then (if (c%512)<284 then p283 else p284) else (if (c%512)<286 then p285 else p286)))) else (if (c%512)<294 then (if (c%512)<290 then (if (c%512)<288 then p287 else (if (c%512)<289 then p288 else p289)) else (if (c%512)<292 then (if (c%512)<291 then p290 else p291) else (if (c%512)<293 then p292 else p293))) else (if (c%512)<297 then (if (c%512)<295 then p294 else (if (c%512)<296 then p295 else p296)) else (if (c%512)<299 then (if (c%512)<298 then p297 else p298) else (if (c%512)<300 then p299 else p300))))) else (if (c%512)<315 then (if (c%512)<308 then (if (c%512)<304 then (if (c%512)<302 then p301 else (if (c%512)<303 then p302 else p303)) else (if (c%512)<306 then (if (c%512)<305 then p304 else p305) else (if (c%512)<307 then p306 else p307))) else (if (c%512)<311 then (if (c%512)<309 then p308 else (if (c%512)<310 then p309 else p310)) else (if (c%512)<313 then (if (c%512)<312 then p311 else p312) else (if (c%512)<314 then p313 else p314)))) else (if (c%512)<322 then (if (c%512)<318 then (if (c%512)<316 then p315 else (if (c%512)<317 then p316 else p317)) else (if (c%512)<320 then (if (c%512)<319 then p318 else p319) else (if (c%512)<321 then p320 else p321))) else (if (c%512)<325 then (if (c%512)<323 then p322 else (if (c%512)<324 then p323 else p324)) else (if (c%512)<327 then (if (c%512)<326 then p325 else p326) else (if (c%512)<328 then p327 else p328))))))) else (if (c%512)<384 then (if (c%512)<356 then (if (c%512)<342 then (if (c%512)<335 then (if (c%512)<332 then (if (c%512)<330 then p329 else (if (c%512)<331 then p330 else p331)) else (if (c%512)<333 then p332 else (if (c%512)<334 then p333 else p334))) else (if (c%512)<338 then (if (c%512)<336 then p335 else (if (c%512)<337 then p336 else p337)) else (if (c%512)<340 then (if (c%512)<339 then p338 else p339) else (if (c%512)<341 then p340 else p341)))) else (if (c%512)<349 then (if (c%512)<345 then (if (c%512)<343 then p342 else (if (c%512)<344 then p343 else p344)) else (if (c%512)<347 then (if (c%512)<346 then p345 else p346) else (if (c%512)<348 then p347 else p348))) else (if (c%512)<352 then (if (c%512)<350 then p349 else (if (c%512)<351 then p350 else p351)) else (if (c%512)<354 then (if (c%512)<353 then p352 else p353) else (if (c%512)<355 then p354 else p355))))) else (if (c%512)<370 then (if (c%512)<363 then (if (c%512)<359 then (if (c%512)<357 then p356 else (if (c%512)<358 then p357 else p358)) else (if (c%512)<361 then (if (c%512)<360 then p359 else p360) else (if (c%512)<362 then p361 else p362))) else (if (c%512)<366 then (if (c%512)<364 then p363 else (if (c%512)<365 then p364 else p365)) else (if (c%512)<368 then (if (c%512)<367 then p366 else p367) else (if (c%512)<369 then p368 else p369)))) else (if (c%512)<377 then (if (c%512)<373 then (if (c%512)<371 then p370 else (if (c%512)<372 then p371 else p372)) else (if (c%512)<375 then (if (c%512)<374 then p373 else p374) else (if (c%512)<376 then p375 else p376))) else (if (c%512)<380 then (if (c%512)<378 then p377 else (if (c%512)<379 then p378 else p379)) else (if (c%512)<382 then (if (c%512)<381 then p380 else p381) else (if (c%512)<383 then p382 else p383)))))) else (if (c%512)<411 then (if (c%512)<397 then (if (c%512)<390 then (if (c%512)<387 then (if (c%512)<385 then p384 else (if (c%512)<386 then p385 else p386)) else (if (c%512)<388 then p387 else (if (c%512)<389 then p388 else p389))) else (if (c%512)<393 then (if (c%512)<391 then p390 else (if (c%512)<392 then p391 else p392)) else (if (c%512)<395 then (if (c%512)<394 then p393 else p394) else (if (c%512)<396 then p395 else p396)))) else (if (c%512)<404 then (if (c%512)<400 then (if (c%512)<398 then p397 else (if (c%512)<399 then p398 else p399)) else (if (c%512)<402 then (if (c%512)<401 then p400 else p401) else (if (c%512)<403 then p402 else p403))) else (if (c%512)<407 then (if (c%512)<405 then p404 else (if (c%512)<406 then p405 else p406)) else (if (c%512)<409 then (if (c%512)<408 then p407 else p408) else (if (c%512)<410 then p409 else p410))))) else (if (c%512)<425 then (if (c%512)<418 then (if (c%512)<414 then (if (c%512)<412 then p411 else (if (c%512)<413 then p412 else p413)) else (if (c%512)<416 then (if (c%512)<415 then p414 else p415) else (if (c%512)<417 then p416 else p417))) else (if (c%512)<421 then (if (c%512)<419 then p418 else (if (c%512)<420 then p419 else p420)) else (if (c%512)<423 then (if (c%512)<422 then p421 else p422) else (if (c%512)<424 then p423 else p424)))) else (if (c%512)<432 then (if (c%512)<428 then (if (c%512)<426 then p425 else (if (c%512)<427 then p426 else p427)) else (if (c%512)<430 then (if (c%512)<429 then p428 else p429) else (if (c%512)<431 then p430 else p431))) else (if (c%512)<435 then (if (c%512)<433 then p432 else (if (c%512)<434 then p433 else p434)) else (if (c%512)<437 then (if (c%512)<436 then p435 else p436) else (if (c%512)<438 then p437 else p438)))))))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,2),s(0,4),s(0,6),s(0,8),s(0,12),s(0,14),s(0,16),s(2,4),s(2,8),s(2,9),s(2,12),s(2,14),s(2,16),s(4,6),s(4,8),s(4,9),s(4,14),s(4,16),s(6,8),s(6,9),s(6,12),s(6,14),s(8,9),s(8,12),s(8,14),s(8,16),s(9,12),s(9,14),s(9,16),s(12,14),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 3).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 3).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_35
namespace N1_36
def s:Finset (Fin 17):={0,3,4,5,10,11,13,15,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,11),s(0,13),s(4,5),s(4,10),s(4,13),s(10,11),s(15,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (88,196,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,2,3,0,0,0,0,4,5,0,6,0,7,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,4),s(0,10),s(0,15),s(0,16),s(3,4),s(3,5),s(3,10),s(3,11),s(3,13),s(3,15),s(3,16),s(4,11),s(4,15),s(4,16),s(5,10),s(5,11),s(5,13),s(5,15),s(5,16),s(10,13),s(10,15),s(10,16),s(11,13),s(11,15),s(11,16),s(13,15),s(13,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_36
namespace N1_37
def s:Finset (Fin 17):={0,3,4,6,8,9,12,13,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(0,13),s(3,9),s(3,12),s(4,12),s(4,13),s(6,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 89107200),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 35286455280),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 2964061900803),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 2964151008003),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 2999348356084),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 2999437463284),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 26464838404),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 497769),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 89604969),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 2999348833453),by decide +kernel,by decide +kernel⟩
def a11:OrbitAction s b:=⟨(pe 2999437940653),by decide +kernel,by decide +kernel⟩
def a12:OrbitAction s b:=⟨(pe 538572),by decide +kernel,by decide +kernel⟩
def a13:OrbitAction s b:=⟨(pe 89645772),by decide +kernel,by decide +kernel⟩
def a14:OrbitAction s b:=⟨(pe 326412),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,3)} (88,202,3) (by decide +kernel)
def p1:=mk {s(0,6)} (76,154,0) (by decide +kernel)
def p2:=mk {s(0,8)} (70,134,0) (by decide +kernel)
def p3:=mk {s(0,12)} (88,200,0) (by decide +kernel)
def p4:=mk {s(6,8)} (58,108,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,2,0,3,0,4,5,0,0,6,7,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 13638104349986987039761821637666530946284744288430183313982785341440 else 188381257)) >>> (7*(k%32)))%128
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨(if (c/8)<7 then (if (c/8)<3 then (if (c/8)<1 then a0 else (if (c/8)<2 then a1 else a2)) else (if (c/8)<5 then (if (c/8)<4 then a3 else a4) else (if (c/8)<6 then a5 else a6))) else (if (c/8)<11 then (if (c/8)<9 then (if (c/8)<8 then a7 else a8) else (if (c/8)<10 then a9 else a10)) else (if (c/8)<13 then (if (c/8)<12 then a11 else a12) else (if (c/8)<14 then a13 else a14)))),(if (c%8)<2 then (if (c%8)<1 then p0 else p1) else (if (c%8)<3 then p2 else (if (c%8)<4 then p3 else p4)))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,4),s(0,6),s(0,8),s(0,12),s(0,16),s(3,4),s(3,6),s(3,8),s(3,13),s(3,16),s(4,6),s(4,8),s(4,9),s(4,16),s(6,8),s(6,9),s(6,12),s(6,13),s(8,9),s(8,12),s(8,13),s(8,16),s(9,12),s(9,13),s(9,16),s(12,13),s(12,16),s(13,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_37
namespace N1_38
def s:Finset (Fin 17):={0,3,4,6,8,10,13,14,15}
def b:Finset (Sym2 (Fin 17)):={s(0,13),s(3,14),s(4,10),s(4,13),s(6,10),s(8,10),s(8,15),s(13,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (82,144,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,2,0,3,0,4,0,5,0,0,6,7,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,4),s(0,6),s(0,8),s(0,10),s(0,14),s(0,15),s(3,4),s(3,6),s(3,8),s(3,10),s(3,13),s(3,15),s(4,6),s(4,8),s(4,14),s(4,15),s(6,8),s(6,13),s(6,14),s(6,15),s(8,13),s(8,14),s(10,13),s(10,14),s(10,15),s(13,15),s(14,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_38
namespace N1_39
def s:Finset (Fin 17):={0,3,5,6,7,10,12,13,15}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,7),s(0,13),s(3,7),s(3,12),s(5,6),s(6,10),s(12,15)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (70,126,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,0,2,3,4,0,0,5,0,6,7,0,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,6),s(0,10),s(0,12),s(0,15),s(3,5),s(3,6),s(3,10),s(3,13),s(3,15),s(5,7),s(5,10),s(5,12),s(5,13),s(5,15),s(6,7),s(6,12),s(6,13),s(6,15),s(7,10),s(7,12),s(7,13),s(7,15),s(10,12),s(10,13),s(10,15),s(12,13),s(13,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_39
namespace N1_40
def s:Finset (Fin 17):={0,3,5,6,8,10,12,13,16}
def b:Finset (Sym2 (Fin 17)):={s(0,5),s(0,13),s(3,12),s(5,6),s(5,8),s(6,10),s(6,16),s(8,10)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (82,166,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,0,2,3,0,4,0,5,0,6,7,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,6),s(0,8),s(0,10),s(0,12),s(0,16),s(3,5),s(3,6),s(3,8),s(3,10),s(3,13),s(3,16),s(5,10),s(5,12),s(5,13),s(5,16),s(6,8),s(6,12),s(6,13),s(8,12),s(8,13),s(8,16),s(10,12),s(10,13),s(10,16),s(12,13),s(12,16),s(13,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_40
namespace N1_41
def s:Finset (Fin 17):={0,3,6,7,10,12,13,14,15}
def b:Finset (Sym2 (Fin 17)):={s(0,7),s(0,13),s(3,7),s(3,12),s(3,14),s(6,10),s(12,15),s(13,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (70,140,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,0,0,2,3,0,0,4,0,5,6,7,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,6),s(0,10),s(0,12),s(0,14),s(0,15),s(3,6),s(3,10),s(3,13),s(3,15),s(6,7),s(6,12),s(6,13),s(6,14),s(6,15),s(7,10),s(7,12),s(7,13),s(7,14),s(7,15),s(10,12),s(10,13),s(10,14),s(10,15),s(12,13),s(12,14),s(13,15),s(14,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_41
namespace N1_42
def s:Finset (Fin 17):={0,3,6,8,10,12,13,14,15}
def b:Finset (Sym2 (Fin 17)):={s(0,13),s(3,12),s(3,14),s(6,10),s(8,10),s(8,15),s(12,15),s(13,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (58,106,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,0,0,2,0,3,0,4,0,5,6,7,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,6),s(0,8),s(0,10),s(0,12),s(0,14),s(0,15),s(3,6),s(3,8),s(3,10),s(3,13),s(3,15),s(6,8),s(6,12),s(6,13),s(6,14),s(6,15),s(8,12),s(8,13),s(8,14),s(10,12),s(10,13),s(10,14),s(10,15),s(12,13),s(12,14),s(13,15),s(14,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_42
namespace N1_43
def s:Finset (Fin 17):={0,3,6,8,10,12,13,14,16}
def b:Finset (Sym2 (Fin 17)):={s(0,13),s(3,12),s(3,14),s(6,10),s(6,16),s(8,10),s(13,14),s(14,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 1 v):OrbitPoint s b (AP 1):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (70,130,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,0,0,2,0,3,0,4,0,5,6,7,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 1):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,6),s(0,8),s(0,10),s(0,12),s(0,14),s(0,16),s(3,6),s(3,8),s(3,10),s(3,13),s(3,16),s(6,8),s(6,12),s(6,13),s(6,14),s(8,12),s(8,13),s(8,14),s(8,16),s(10,12),s(10,13),s(10,14),s(10,16),s(12,13),s(12,14),s(12,16),s(13,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 1 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 1) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 1) 8 (AP 1):=⟨s,b,by decide +kernel,f⟩
end N1_43
namespace N2_0
def s:Finset (Fin 17):={0,1,3,4,6,8,9,12,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(1,4),s(1,6),s(1,8),s(1,16),s(3,9),s(9,12),s(9,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (142,210,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,0,2,3,0,4,0,5,6,0,0,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,3),s(0,4),s(0,6),s(0,8),s(0,12),s(0,16),s(1,3),s(1,9),s(1,12),s(3,4),s(3,6),s(3,8),s(3,12),s(3,16),s(4,6),s(4,8),s(4,9),s(4,12),s(4,16),s(6,8),s(6,9),s(6,12),s(6,16),s(8,9),s(8,12),s(8,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_0
namespace N2_1
def s:Finset (Fin 17):={0,1,3,4,6,8,10,12,16}
def b:Finset (Sym2 (Fin 17)):={s(1,4),s(1,6),s(1,8),s(1,16),s(4,10),s(6,10),s(8,10)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 36720),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 17821440),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 114240),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 18049920),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 17935680),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 3),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 36732),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 114243),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 150972),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 18049923),by decide +kernel,by decide +kernel⟩
def a11:OrbitAction s b:=⟨(pe 18086652),by decide +kernel,by decide +kernel⟩
def a12:OrbitAction s b:=⟨(pe 36723),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (178,342,0) (by decide +kernel)
def p1:=mk {s(0,3)} (118,250,0) (by decide +kernel)
def p2:=mk {s(0,4)} (136,300,0) (by decide +kernel)
def p3:=mk {s(0,10)} (154,322,0) (by decide +kernel)
def p4:=mk {s(0,16)} (124,276,0) (by decide +kernel)
def p5:=mk {s(1,10)} (214,510,9) (by decide +kernel)
def p6:=mk {s(4,6)} (154,410,6) (by decide +kernel)
def p7:=mk {s(4,16)} (142,358,3) (by decide +kernel)
def p8:=mk {s(10,16)} (160,384,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,0,2,3,0,4,0,5,0,6,0,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 80512070580058094327595375092760098887429099120294849952928764860068863803648 else 1946710855)) >>> (8*(k%32)))%256
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨(if (c/16)<6 then (if (c/16)<3 then (if (c/16)<1 then a0 else (if (c/16)<2 then a1 else a2)) else (if (c/16)<4 then a3 else (if (c/16)<5 then a4 else a5))) else (if (c/16)<9 then (if (c/16)<7 then a6 else (if (c/16)<8 then a7 else a8)) else (if (c/16)<11 then (if (c/16)<10 then a9 else a10) else (if (c/16)<12 then a11 else a12)))),(if (c%16)<4 then (if (c%16)<2 then (if (c%16)<1 then p0 else p1) else (if (c%16)<3 then p2 else p3)) else (if (c%16)<6 then (if (c%16)<5 then p4 else p5) else (if (c%16)<7 then p6 else (if (c%16)<8 then p7 else p8))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,3),s(0,4),s(0,6),s(0,8),s(0,10),s(0,12),s(0,16),s(1,3),s(1,10),s(1,12),s(3,4),s(3,6),s(3,8),s(3,10),s(3,12),s(3,16),s(4,6),s(4,8),s(4,12),s(4,16),s(6,8),s(6,12),s(6,16),s(8,12),s(8,16),s(10,12),s(10,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_1
namespace N2_2
def s:Finset (Fin 17):={0,1,3,4,6,8,11,12,16}
def b:Finset (Sym2 (Fin 17)):={s(0,11),s(1,4),s(1,6),s(1,8),s(1,11),s(1,16),s(3,11),s(11,12)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (196,276,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,0,2,3,0,4,0,5,0,0,6,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,3),s(0,4),s(0,6),s(0,8),s(0,12),s(0,16),s(1,3),s(1,12),s(3,4),s(3,6),s(3,8),s(3,12),s(3,16),s(4,6),s(4,8),s(4,11),s(4,12),s(4,16),s(6,8),s(6,11),s(6,12),s(6,16),s(8,11),s(8,12),s(8,16),s(11,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_2
namespace N2_3
def s:Finset (Fin 17):={0,1,3,4,6,10,12,13,16}
def b:Finset (Sym2 (Fin 17)):={s(1,4),s(1,6),s(1,16),s(4,10),s(4,13),s(6,10),s(6,13)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 36720),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 211718707200),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 114240),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 3),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 36732),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 211718707203),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 211718743932),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 114243),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 150972),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 36723),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,1)} (136,296,0) (by decide +kernel)
def p1:=mk {s(0,3)} (100,230,0) (by decide +kernel)
def p2:=mk {s(0,4)} (136,300,0) (by decide +kernel)
def p3:=mk {s(0,10)} (118,280,0) (by decide +kernel)
def p4:=mk {s(0,16)} (106,254,0) (by decide +kernel)
def p5:=mk {s(1,10)} (154,414,6) (by decide +kernel)
def p6:=mk {s(4,6)} (172,460,9) (by decide +kernel)
def p7:=mk {s(4,16)} (142,358,3) (by decide +kernel)
def p8:=mk {s(10,13)} (136,382,6) (by decide +kernel)
def p9:=mk {s(10,16)} (124,328,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,1,0,2,3,0,4,0,0,0,5,0,6,7,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 3765530706467416321536611450917004277249333075658146559423015235192187126016 else 693400329)) >>> (8*(k%32)))%256
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨(if (c/16)<5 then (if (c/16)<2 then (if (c/16)<1 then a0 else a1) else (if (c/16)<3 then a2 else (if (c/16)<4 then a3 else a4))) else (if (c/16)<8 then (if (c/16)<6 then a5 else (if (c/16)<7 then a6 else a7)) else (if (c/16)<9 then a8 else (if (c/16)<10 then a9 else a10)))),(if (c%16)<5 then (if (c%16)<2 then (if (c%16)<1 then p0 else p1) else (if (c%16)<3 then p2 else (if (c%16)<4 then p3 else p4))) else (if (c%16)<7 then (if (c%16)<6 then p5 else p6) else (if (c%16)<8 then p7 else (if (c%16)<9 then p8 else p9))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,1),s(0,3),s(0,4),s(0,6),s(0,10),s(0,12),s(0,13),s(0,16),s(1,3),s(1,10),s(1,12),s(1,13),s(3,4),s(3,6),s(3,10),s(3,12),s(3,13),s(3,16),s(4,6),s(4,12),s(4,16),s(6,12),s(6,16),s(10,12),s(10,13),s(10,16),s(12,13),s(12,16),s(13,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_3
namespace N2_4
def s:Finset (Fin 17):={0,3,4,6,8,9,11,14,15}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(0,11),s(0,14),s(0,15),s(3,9),s(3,11),s(3,14),s(3,15)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (160,384,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,2,0,3,0,4,5,0,6,0,0,7,8,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,4),s(0,6),s(0,8),s(3,4),s(3,6),s(3,8),s(4,6),s(4,8),s(4,9),s(4,11),s(4,14),s(4,15),s(6,8),s(6,9),s(6,11),s(6,14),s(6,15),s(8,9),s(8,11),s(8,14),s(8,15),s(9,11),s(9,14),s(9,15),s(11,14),s(11,15),s(14,15)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_4
namespace N2_5
def s:Finset (Fin 17):={0,3,4,6,8,10,11,12,16}
def b:Finset (Sym2 (Fin 17)):={s(0,11),s(3,11),s(4,10),s(6,10),s(8,10),s(10,11),s(11,12)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 114240),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 18049920),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 36720),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 3),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 114243),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 18049923),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 36732),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 150972),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 18086652),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 74493631444),by decide +kernel,by decide +kernel⟩
def a11:OrbitAction s b:=⟨(pe 74511461044),by decide +kernel,by decide +kernel⟩
def a12:OrbitAction s b:=⟨(pe 74493737526),by decide +kernel,by decide +kernel⟩
def a13:OrbitAction s b:=⟨(pe 74511673208),by decide +kernel,by decide +kernel⟩
def a14:OrbitAction s b:=⟨(pe 74511575286),by decide +kernel,by decide +kernel⟩
def a15:OrbitAction s b:=⟨(pe 36723),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,3)} (148,266,3) (by decide +kernel)
def p1:=mk {s(0,4)} (148,264,0) (by decide +kernel)
def p2:=mk {s(0,10)} (202,350,3) (by decide +kernel)
def p3:=mk {s(0,16)} (142,222,0) (by decide +kernel)
def p4:=mk {s(10,16)} (196,276,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,2,0,3,0,4,0,5,6,7,0,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<32 then 12217608787349710042092225139085034141900133758505116624082658541696 else 125108228)) >>> (7*(k%32)))%128
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨(if (c/8)<8 then (if (c/8)<4 then (if (c/8)<2 then (if (c/8)<1 then a0 else a1) else (if (c/8)<3 then a2 else a3)) else (if (c/8)<6 then (if (c/8)<5 then a4 else a5) else (if (c/8)<7 then a6 else a7))) else (if (c/8)<12 then (if (c/8)<10 then (if (c/8)<9 then a8 else a9) else (if (c/8)<11 then a10 else a11)) else (if (c/8)<14 then (if (c/8)<13 then a12 else a13) else (if (c/8)<15 then a14 else a15)))),(if (c%8)<2 then (if (c%8)<1 then p0 else p1) else (if (c%8)<3 then p2 else (if (c%8)<4 then p3 else p4)))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,4),s(0,6),s(0,8),s(0,10),s(0,12),s(0,16),s(3,4),s(3,6),s(3,8),s(3,10),s(3,12),s(3,16),s(4,6),s(4,8),s(4,11),s(4,12),s(4,16),s(6,8),s(6,11),s(6,12),s(6,16),s(8,11),s(8,12),s(8,16),s(10,12),s(10,16),s(11,16),s(12,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 1).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 1).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_5
namespace N2_6
def s:Finset (Fin 17):={0,3,4,6,8,10,12,13,16}
def b:Finset (Sym2 (Fin 17)):={s(4,10),s(4,13),s(6,10),s(6,13),s(8,10),s(8,13)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 11856247603200),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 17821440),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 211718707200),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 12067966310400),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 211736528640),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 114240),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 11856247717440),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 18049920),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 11856265653120),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 211718821440),by decide +kernel,by decide +kernel⟩
def a11:OrbitAction s b:=⟨(pe 211736757120),by decide +kernel,by decide +kernel⟩
def a12:OrbitAction s b:=⟨(pe 17935680),by decide +kernel,by decide +kernel⟩
def a13:OrbitAction s b:=⟨(pe 228480),by decide +kernel,by decide +kernel⟩
def a14:OrbitAction s b:=⟨(pe 211736642880),by decide +kernel,by decide +kernel⟩
def a15:OrbitAction s b:=⟨(pe 36720),by decide +kernel,by decide +kernel⟩
def a16:OrbitAction s b:=⟨(pe 11856247656240),by decide +kernel,by decide +kernel⟩
def a17:OrbitAction s b:=⟨(pe 17858160),by decide +kernel,by decide +kernel⟩
def a18:OrbitAction s b:=⟨(pe 11856265477680),by decide +kernel,by decide +kernel⟩
def a19:OrbitAction s b:=⟨(pe 211718743920),by decide +kernel,by decide +kernel⟩
def a20:OrbitAction s b:=⟨(pe 12067966363440),by decide +kernel,by decide +kernel⟩
def a21:OrbitAction s b:=⟨(pe 150960),by decide +kernel,by decide +kernel⟩
def a22:OrbitAction s b:=⟨(pe 11856247770480),by decide +kernel,by decide +kernel⟩
def a23:OrbitAction s b:=⟨(pe 18086640),by decide +kernel,by decide +kernel⟩
def a24:OrbitAction s b:=⟨(pe 11856265706160),by decide +kernel,by decide +kernel⟩
def a25:OrbitAction s b:=⟨(pe 211718858160),by decide +kernel,by decide +kernel⟩
def a26:OrbitAction s b:=⟨(pe 12067966477680),by decide +kernel,by decide +kernel⟩
def a27:OrbitAction s b:=⟨(pe 211736793840),by decide +kernel,by decide +kernel⟩
def a28:OrbitAction s b:=⟨(pe 12067984413360),by decide +kernel,by decide +kernel⟩
def a29:OrbitAction s b:=⟨(pe 17972400),by decide +kernel,by decide +kernel⟩
def a30:OrbitAction s b:=⟨(pe 11856265591920),by decide +kernel,by decide +kernel⟩
def a31:OrbitAction s b:=⟨(pe 265200),by decide +kernel,by decide +kernel⟩
def a32:OrbitAction s b:=⟨(pe 11856247884720),by decide +kernel,by decide +kernel⟩
def a33:OrbitAction s b:=⟨(pe 11856247639920),by decide +kernel,by decide +kernel⟩
def a34:OrbitAction s b:=⟨(pe 53040),by decide +kernel,by decide +kernel⟩
def a35:OrbitAction s b:=⟨(pe 12067966347120),by decide +kernel,by decide +kernel⟩
def a36:OrbitAction s b:=⟨(pe 211718760240),by decide +kernel,by decide +kernel⟩
def a37:OrbitAction s b:=⟨(pe 11856247754160),by decide +kernel,by decide +kernel⟩
def a38:OrbitAction s b:=⟨(pe 167280),by decide +kernel,by decide +kernel⟩
def a39:OrbitAction s b:=⟨(pe 11856265689840),by decide +kernel,by decide +kernel⟩
def a40:OrbitAction s b:=⟨(pe 18102960),by decide +kernel,by decide +kernel⟩
def a41:OrbitAction s b:=⟨(pe 3),by decide +kernel,by decide +kernel⟩
def a42:OrbitAction s b:=⟨(pe 11856247603203),by decide +kernel,by decide +kernel⟩
def a43:OrbitAction s b:=⟨(pe 17821443),by decide +kernel,by decide +kernel⟩
def a44:OrbitAction s b:=⟨(pe 211718707203),by decide +kernel,by decide +kernel⟩
def a45:OrbitAction s b:=⟨(pe 211736528643),by decide +kernel,by decide +kernel⟩
def a46:OrbitAction s b:=⟨(pe 114243),by decide +kernel,by decide +kernel⟩
def a47:OrbitAction s b:=⟨(pe 18049923),by decide +kernel,by decide +kernel⟩
def a48:OrbitAction s b:=⟨(pe 211718821443),by decide +kernel,by decide +kernel⟩
def a49:OrbitAction s b:=⟨(pe 211736757123),by decide +kernel,by decide +kernel⟩
def a50:OrbitAction s b:=⟨(pe 17935683),by decide +kernel,by decide +kernel⟩
def a51:OrbitAction s b:=⟨(pe 228483),by decide +kernel,by decide +kernel⟩
def a52:OrbitAction s b:=⟨(pe 211736642883),by decide +kernel,by decide +kernel⟩
def a53:OrbitAction s b:=⟨(pe 36732),by decide +kernel,by decide +kernel⟩
def a54:OrbitAction s b:=⟨(pe 11856247656256),by decide +kernel,by decide +kernel⟩
def a55:OrbitAction s b:=⟨(pe 17858172),by decide +kernel,by decide +kernel⟩
def a56:OrbitAction s b:=⟨(pe 11856265477696),by decide +kernel,by decide +kernel⟩
def a57:OrbitAction s b:=⟨(pe 211718743932),by decide +kernel,by decide +kernel⟩
def a58:OrbitAction s b:=⟨(pe 12067966363456),by decide +kernel,by decide +kernel⟩
def a59:OrbitAction s b:=⟨(pe 211736565372),by decide +kernel,by decide +kernel⟩
def a60:OrbitAction s b:=⟨(pe 12067984184896),by decide +kernel,by decide +kernel⟩
def a61:OrbitAction s b:=⟨(pe 150972),by decide +kernel,by decide +kernel⟩
def a62:OrbitAction s b:=⟨(pe 11856247770496),by decide +kernel,by decide +kernel⟩
def a63:OrbitAction s b:=⟨(pe 18086652),by decide +kernel,by decide +kernel⟩
def a64:OrbitAction s b:=⟨(pe 11856265706176),by decide +kernel,by decide +kernel⟩
def a65:OrbitAction s b:=⟨(pe 211718858172),by decide +kernel,by decide +kernel⟩
def a66:OrbitAction s b:=⟨(pe 12067966477696),by decide +kernel,by decide +kernel⟩
def a67:OrbitAction s b:=⟨(pe 211736793852),by decide +kernel,by decide +kernel⟩
def a68:OrbitAction s b:=⟨(pe 12067984413376),by decide +kernel,by decide +kernel⟩
def a69:OrbitAction s b:=⟨(pe 17972412),by decide +kernel,by decide +kernel⟩
def a70:OrbitAction s b:=⟨(pe 11856265591936),by decide +kernel,by decide +kernel⟩
def a71:OrbitAction s b:=⟨(pe 265212),by decide +kernel,by decide +kernel⟩
def a72:OrbitAction s b:=⟨(pe 11856247884736),by decide +kernel,by decide +kernel⟩
def a73:OrbitAction s b:=⟨(pe 211736679612),by decide +kernel,by decide +kernel⟩
def a74:OrbitAction s b:=⟨(pe 12067984299136),by decide +kernel,by decide +kernel⟩
def a75:OrbitAction s b:=⟨(pe 11856247639932),by decide +kernel,by decide +kernel⟩
def a76:OrbitAction s b:=⟨(pe 53056),by decide +kernel,by decide +kernel⟩
def a77:OrbitAction s b:=⟨(pe 36723),by decide +kernel,by decide +kernel⟩
def a78:OrbitAction s b:=⟨(pe 11856247656243),by decide +kernel,by decide +kernel⟩
def a79:OrbitAction s b:=⟨(pe 17858163),by decide +kernel,by decide +kernel⟩
def a80:OrbitAction s b:=⟨(pe 11856265477683),by decide +kernel,by decide +kernel⟩
def a81:OrbitAction s b:=⟨(pe 211718743923),by decide +kernel,by decide +kernel⟩
def a82:OrbitAction s b:=⟨(pe 12067966363443),by decide +kernel,by decide +kernel⟩
def a83:OrbitAction s b:=⟨(pe 150963),by decide +kernel,by decide +kernel⟩
def a84:OrbitAction s b:=⟨(pe 11856247770483),by decide +kernel,by decide +kernel⟩
def a85:OrbitAction s b:=⟨(pe 18086643),by decide +kernel,by decide +kernel⟩
def a86:OrbitAction s b:=⟨(pe 11856265706163),by decide +kernel,by decide +kernel⟩
def a87:OrbitAction s b:=⟨(pe 211718858163),by decide +kernel,by decide +kernel⟩
def a88:OrbitAction s b:=⟨(pe 12067966477683),by decide +kernel,by decide +kernel⟩
def a89:OrbitAction s b:=⟨(pe 211736793843),by decide +kernel,by decide +kernel⟩
def a90:OrbitAction s b:=⟨(pe 12067984413363),by decide +kernel,by decide +kernel⟩
def a91:OrbitAction s b:=⟨(pe 17972403),by decide +kernel,by decide +kernel⟩
def a92:OrbitAction s b:=⟨(pe 11856265591923),by decide +kernel,by decide +kernel⟩
def a93:OrbitAction s b:=⟨(pe 265203),by decide +kernel,by decide +kernel⟩
def a94:OrbitAction s b:=⟨(pe 11856247884723),by decide +kernel,by decide +kernel⟩
def a95:OrbitAction s b:=⟨(pe 12),by decide +kernel,by decide +kernel⟩
def a96:OrbitAction s b:=⟨(pe 11856247603216),by decide +kernel,by decide +kernel⟩
def a97:OrbitAction s b:=⟨(pe 211718707212),by decide +kernel,by decide +kernel⟩
def a98:OrbitAction s b:=⟨(pe 12067966310416),by decide +kernel,by decide +kernel⟩
def a99:OrbitAction s b:=⟨(pe 114252),by decide +kernel,by decide +kernel⟩
def a100:OrbitAction s b:=⟨(pe 11856247717456),by decide +kernel,by decide +kernel⟩
def a101:OrbitAction s b:=⟨(pe 18049932),by decide +kernel,by decide +kernel⟩
def a102:OrbitAction s b:=⟨(pe 11856265653136),by decide +kernel,by decide +kernel⟩
def a103:OrbitAction s b:=⟨(pe 211718821452),by decide +kernel,by decide +kernel⟩
def a104:OrbitAction s b:=⟨(pe 12067966424656),by decide +kernel,by decide +kernel⟩
def a105:OrbitAction s b:=⟨(pe 211736757132),by decide +kernel,by decide +kernel⟩
def a106:OrbitAction s b:=⟨(pe 12067984360336),by decide +kernel,by decide +kernel⟩
def a107:OrbitAction s b:=⟨(pe 53052),by decide +kernel,by decide +kernel⟩
def a108:OrbitAction s b:=⟨(pe 11856247639936),by decide +kernel,by decide +kernel⟩
def a109:OrbitAction s b:=⟨(pe 17874492),by decide +kernel,by decide +kernel⟩
def a110:OrbitAction s b:=⟨(pe 11856265461376),by decide +kernel,by decide +kernel⟩
def a111:OrbitAction s b:=⟨(pe 211718760252),by decide +kernel,by decide +kernel⟩
def a112:OrbitAction s b:=⟨(pe 12067966347136),by decide +kernel,by decide +kernel⟩
def a113:OrbitAction s b:=⟨(pe 167292),by decide +kernel,by decide +kernel⟩
def a114:OrbitAction s b:=⟨(pe 11856247754176),by decide +kernel,by decide +kernel⟩
def a115:OrbitAction s b:=⟨(pe 18102972),by decide +kernel,by decide +kernel⟩
def a116:OrbitAction s b:=⟨(pe 11856265689856),by decide +kernel,by decide +kernel⟩
def a117:OrbitAction s b:=⟨(pe 211718874492),by decide +kernel,by decide +kernel⟩
def a118:OrbitAction s b:=⟨(pe 12067966461376),by decide +kernel,by decide +kernel⟩
def a119:OrbitAction s b:=⟨(pe 211736810172),by decide +kernel,by decide +kernel⟩
def a120:OrbitAction s b:=⟨(pe 12067984397056),by decide +kernel,by decide +kernel⟩
def a121:OrbitAction s b:=⟨(pe 17988732),by decide +kernel,by decide +kernel⟩
def a122:OrbitAction s b:=⟨(pe 11856265575616),by decide +kernel,by decide +kernel⟩
def a123:OrbitAction s b:=⟨(pe 11856247639923),by decide +kernel,by decide +kernel⟩
def a124:OrbitAction s b:=⟨(pe 53043),by decide +kernel,by decide +kernel⟩
def a125:OrbitAction s b:=⟨(pe 12067966347123),by decide +kernel,by decide +kernel⟩
def a126:OrbitAction s b:=⟨(pe 211718760243),by decide +kernel,by decide +kernel⟩
def a127:OrbitAction s b:=⟨(pe 11856247754163),by decide +kernel,by decide +kernel⟩
def a128:OrbitAction s b:=⟨(pe 167283),by decide +kernel,by decide +kernel⟩
def a129:OrbitAction s b:=⟨(pe 11856265689843),by decide +kernel,by decide +kernel⟩
def a130:OrbitAction s b:=⟨(pe 18102963),by decide +kernel,by decide +kernel⟩
def a131:OrbitAction s b:=⟨(pe 11856247603212),by decide +kernel,by decide +kernel⟩
def a132:OrbitAction s b:=⟨(pe 16),by decide +kernel,by decide +kernel⟩
def a133:OrbitAction s b:=⟨(pe 11856247656252),by decide +kernel,by decide +kernel⟩
def a134:OrbitAction s b:=⟨(pe 12067966363452),by decide +kernel,by decide +kernel⟩
def a135:OrbitAction s b:=⟨(pe 11856247770492),by decide +kernel,by decide +kernel⟩
def a136:OrbitAction s b:=⟨(pe 11856265706172),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,3),s(0,4)} (106,254,0) (by decide +kernel)
def p1:=mk {s(0,3),s(0,10)} (124,276,0) (by decide +kernel)
def p2:=mk {s(0,3),s(0,12)} (88,192,0) (by decide +kernel)
def p3:=mk {s(0,3),s(4,6)} (118,328,6) (by decide +kernel)
def p4:=mk {s(0,3),s(4,12)} (100,230,0) (by decide +kernel)
def p5:=mk {s(0,3),s(10,12)} (118,250,0) (by decide +kernel)
def p6:=mk {s(0,3),s(10,13)} (154,394,9) (by decide +kernel)
def p7:=mk {s(0,3),s(12,16)} (82,184,0) (by decide +kernel)
def p8:=mk {s(0,4),s(0,6)} (124,328,0) (by decide +kernel)
def p9:=mk {s(0,4),s(0,10)} (142,358,3) (by decide +kernel)
def p10:=mk {s(0,4),s(3,4)} (136,296,0) (by decide +kernel)
def p11:=mk {s(0,4),s(3,6)} (118,280,0) (by decide +kernel)
def p12:=mk {s(0,4),s(3,10)} (136,300,0) (by decide +kernel)
def p13:=mk {s(0,4),s(4,6)} (154,414,6) (by decide +kernel)
def p14:=mk {s(0,4),s(6,8)} (136,382,6) (by decide +kernel)
def p15:=mk {s(0,4),s(10,13)} (172,460,9) (by decide +kernel)
def p16:=mk {s(0,10),s(0,13)} (160,384,0) (by decide +kernel)
def p17:=mk {s(0,10),s(3,10)} (178,342,0) (by decide +kernel)
def p18:=mk {s(0,10),s(3,13)} (154,322,0) (by decide +kernel)
def p19:=mk {s(0,10),s(4,6)} (154,410,6) (by decide +kernel)
def p20:=mk {s(0,10),s(10,13)} (214,510,9) (by decide +kernel)
def p21:=mk {s(4,6),s(4,8)} (172,544,12) (by decide +kernel)
def p22:=mk {s(4,6),s(10,13)} (190,594,15) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,1,2,0,3,0,4,0,5,0,6,7,0,0,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<320 then (if k<160 then (if k<64 then (if k<32 then 5516197653585725585427549530616137398419364014464853626180736807005308145541544774727172753535604686079056374461728426557440 else 27290520480314112813247117478104282173379885370265089520287889267554256075267350626838279947887956285761799563873661711320364) else (if k<96 then 51672606272991202602439633240458363649327106655153574895117560887256596515860195945744555633846549223467399223054587794367945 else (if k<128 then 11961432993066677435912136903165945888880116645813566764216210170508335673437466322977838696238648600691792258719763940286951 else 37932363586499687904499381704857851281006870336562147347878054069387474829626089531258949237604423372994348689042923790648685))) else (if k<224 then (if k<192 then 10783566273113206763283223553192968318087058294574116541969956425781747851685290358346942318594345821080471616550374953272388 else 34774763695273770395225117854164950446650128677241397328822150128997225217905417542199983964860838931391973834230232548205259) else (if k<256 then 14089993563819210753506507952806819852607994270431429350100386266753532718536094548850701878127321241183113632072813814393731 else (if k<288 then 61326798311859814548419491522820094464896799015509909592015698738816582635 else 8662137117302733621637711132487304565656402726706319213892058664060271286557017195971506684984247748631954253835961106432)))) else (if k<480 then (if k<384 then (if k<352 then 5371079746420769866484311877766264698605788049084784906687771461604547053795029684829662334822686689386678599696729385838280 else 32665583266260682566806132718516417973225293807374974978365698601238614507031331100358716142477867) else (if k<416 then 61050871112196421257776904385628245791901215736075392040118718318593467095496852080479358630587365500054461157805399002316800 else (if k<448 then 62827232283337036168221758647391720541199215584347848267482813354343451129266786725289794352077352416402894164866187461757642 else 51689915348323510643852349928662499355656106073133825898814337717253837625209719518232176400820855579925795361875568733760050))) else (if k<544 then (if k<512 then 36097274380935427121272840163405473280061282668372735602747531245278834851681001433917896736277632883750003006663025400397846 else 38082873223290721701679778634970285613970929699206276465084169602037766358319612446050729499760381765271402607585069335840531) else (if k<576 then 87311530949560170876282292021740576266645681046964579607064026079811791686236435559949471049666513301063203718890652814018419 else (if k<608 then 82741626609438882745640654140329258365674704796946430697940240717515482517479919891764252085276867512891355957853892533054819 else 54416518668973341467745476766349114849750792123254166316764391978760447996698160540241)))))) >>> (13*(k%32)))%8192
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨(if (c/32)<68 then (if (c/32)<34 then (if (c/32)<17 then (if (c/32)<8 then (if (c/32)<4 then (if (c/32)<2 then (if (c/32)<1 then a0 else a1) else (if (c/32)<3 then a2 else a3)) else (if (c/32)<6 then (if (c/32)<5 then a4 else a5) else (if (c/32)<7 then a6 else a7))) else (if (c/32)<12 then (if (c/32)<10 then (if (c/32)<9 then a8 else a9) else (if (c/32)<11 then a10 else a11)) else (if (c/32)<14 then (if (c/32)<13 then a12 else a13) else (if (c/32)<15 then a14 else (if (c/32)<16 then a15 else a16))))) else (if (c/32)<25 then (if (c/32)<21 then (if (c/32)<19 then (if (c/32)<18 then a17 else a18) else (if (c/32)<20 then a19 else a20)) else (if (c/32)<23 then (if (c/32)<22 then a21 else a22) else (if (c/32)<24 then a23 else a24))) else (if (c/32)<29 then (if (c/32)<27 then (if (c/32)<26 then a25 else a26) else (if (c/32)<28 then a27 else a28)) else (if (c/32)<31 then (if (c/32)<30 then a29 else a30) else (if (c/32)<32 then a31 else (if (c/32)<33 then a32 else a33)))))) else (if (c/32)<51 then (if (c/32)<42 then (if (c/32)<38 then (if (c/32)<36 then (if (c/32)<35 then a34 else a35) else (if (c/32)<37 then a36 else a37)) else (if (c/32)<40 then (if (c/32)<39 then a38 else a39) else (if (c/32)<41 then a40 else a41))) else (if (c/32)<46 then (if (c/32)<44 then (if (c/32)<43 then a42 else a43) else (if (c/32)<45 then a44 else a45)) else (if (c/32)<48 then (if (c/32)<47 then a46 else a47) else (if (c/32)<49 then a48 else (if (c/32)<50 then a49 else a50))))) else (if (c/32)<59 then (if (c/32)<55 then (if (c/32)<53 then (if (c/32)<52 then a51 else a52) else (if (c/32)<54 then a53 else a54)) else (if (c/32)<57 then (if (c/32)<56 then a55 else a56) else (if (c/32)<58 then a57 else a58))) else (if (c/32)<63 then (if (c/32)<61 then (if (c/32)<60 then a59 else a60) else (if (c/32)<62 then a61 else a62)) else (if (c/32)<65 then (if (c/32)<64 then a63 else a64) else (if (c/32)<66 then a65 else (if (c/32)<67 then a66 else a67))))))) else (if (c/32)<102 then (if (c/32)<85 then (if (c/32)<76 then (if (c/32)<72 then (if (c/32)<70 then (if (c/32)<69 then a68 else a69) else (if (c/32)<71 then a70 else a71)) else (if (c/32)<74 then (if (c/32)<73 then a72 else a73) else (if (c/32)<75 then a74 else a75))) else (if (c/32)<80 then (if (c/32)<78 then (if (c/32)<77 then a76 else a77) else (if (c/32)<79 then a78 else a79)) else (if (c/32)<82 then (if (c/32)<81 then a80 else a81) else (if (c/32)<83 then a82 else (if (c/32)<84 then a83 else a84))))) else (if (c/32)<93 then (if (c/32)<89 then (if (c/32)<87 then (if (c/32)<86 then a85 else a86) else (if (c/32)<88 then a87 else a88)) else (if (c/32)<91 then (if (c/32)<90 then a89 else a90) else (if (c/32)<92 then a91 else a92))) else (if (c/32)<97 then (if (c/32)<95 then (if (c/32)<94 then a93 else a94) else (if (c/32)<96 then a95 else a96)) else (if (c/32)<99 then (if (c/32)<98 then a97 else a98) else (if (c/32)<100 then a99 else (if (c/32)<101 then a100 else a101)))))) else (if (c/32)<119 then (if (c/32)<110 then (if (c/32)<106 then (if (c/32)<104 then (if (c/32)<103 then a102 else a103) else (if (c/32)<105 then a104 else a105)) else (if (c/32)<108 then (if (c/32)<107 then a106 else a107) else (if (c/32)<109 then a108 else a109))) else (if (c/32)<114 then (if (c/32)<112 then (if (c/32)<111 then a110 else a111) else (if (c/32)<113 then a112 else a113)) else (if (c/32)<116 then (if (c/32)<115 then a114 else a115) else (if (c/32)<117 then a116 else (if (c/32)<118 then a117 else a118))))) else (if (c/32)<128 then (if (c/32)<123 then (if (c/32)<121 then (if (c/32)<120 then a119 else a120) else (if (c/32)<122 then a121 else a122)) else (if (c/32)<125 then (if (c/32)<124 then a123 else a124) else (if (c/32)<126 then a125 else (if (c/32)<127 then a126 else a127)))) else (if (c/32)<132 then (if (c/32)<130 then (if (c/32)<129 then a128 else a129) else (if (c/32)<131 then a130 else a131)) else (if (c/32)<134 then (if (c/32)<133 then a132 else a133) else (if (c/32)<135 then a134 else (if (c/32)<136 then a135 else a136)))))))),(if (c%32)<11 then (if (c%32)<5 then (if (c%32)<2 then (if (c%32)<1 then p0 else p1) else (if (c%32)<3 then p2 else (if (c%32)<4 then p3 else p4))) else (if (c%32)<8 then (if (c%32)<6 then p5 else (if (c%32)<7 then p6 else p7)) else (if (c%32)<9 then p8 else (if (c%32)<10 then p9 else p10)))) else (if (c%32)<17 then (if (c%32)<14 then (if (c%32)<12 then p11 else (if (c%32)<13 then p12 else p13)) else (if (c%32)<15 then p14 else (if (c%32)<16 then p15 else p16))) else (if (c%32)<20 then (if (c%32)<18 then p17 else (if (c%32)<19 then p18 else p19)) else (if (c%32)<21 then p20 else (if (c%32)<22 then p21 else p22)))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,3),s(0,4),s(0,6),s(0,8),s(0,10),s(0,12),s(0,13),s(0,16),s(3,4),s(3,6),s(3,8),s(3,10),s(3,12),s(3,13),s(3,16),s(4,6),s(4,8),s(4,12),s(4,16),s(6,8),s(6,12),s(6,16),s(8,12),s(8,16),s(10,12),s(10,13),s(10,16),s(12,13),s(12,16),s(13,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 2).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 2).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_6
namespace N2_7
def s:Finset (Fin 17):={0,4,6,8,9,11,14,15,16}
def b:Finset (Sym2 (Fin 17)):={s(0,9),s(0,11),s(0,14),s(0,15),s(9,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def a1:OrbitAction s b:=⟨(pe 17821440),by decide +kernel,by decide +kernel⟩
def a2:OrbitAction s b:=⟨(pe 114240),by decide +kernel,by decide +kernel⟩
def a3:OrbitAction s b:=⟨(pe 18049920),by decide +kernel,by decide +kernel⟩
def a4:OrbitAction s b:=⟨(pe 17935680),by decide +kernel,by decide +kernel⟩
def a5:OrbitAction s b:=⟨(pe 228480),by decide +kernel,by decide +kernel⟩
def a6:OrbitAction s b:=⟨(pe 59281238016000),by decide +kernel,by decide +kernel⟩
def a7:OrbitAction s b:=⟨(pe 59281255837440),by decide +kernel,by decide +kernel⟩
def a8:OrbitAction s b:=⟨(pe 59281238130240),by decide +kernel,by decide +kernel⟩
def a9:OrbitAction s b:=⟨(pe 59281256065920),by decide +kernel,by decide +kernel⟩
def a10:OrbitAction s b:=⟨(pe 59281255951680),by decide +kernel,by decide +kernel⟩
def a11:OrbitAction s b:=⟨(pe 59281238244480),by decide +kernel,by decide +kernel⟩
def a12:OrbitAction s b:=⟨(pe 1482030950400),by decide +kernel,by decide +kernel⟩
def a13:OrbitAction s b:=⟨(pe 1482048771840),by decide +kernel,by decide +kernel⟩
def a14:OrbitAction s b:=⟨(pe 1482031064640),by decide +kernel,by decide +kernel⟩
def a15:OrbitAction s b:=⟨(pe 1482049000320),by decide +kernel,by decide +kernel⟩
def a16:OrbitAction s b:=⟨(pe 1482048886080),by decide +kernel,by decide +kernel⟩
def a17:OrbitAction s b:=⟨(pe 1482031178880),by decide +kernel,by decide +kernel⟩
def a18:OrbitAction s b:=⟨(pe 61257279283200),by decide +kernel,by decide +kernel⟩
def a19:OrbitAction s b:=⟨(pe 61257297104640),by decide +kernel,by decide +kernel⟩
def a20:OrbitAction s b:=⟨(pe 61257279397440),by decide +kernel,by decide +kernel⟩
def a21:OrbitAction s b:=⟨(pe 61257297333120),by decide +kernel,by decide +kernel⟩
def a22:OrbitAction s b:=⟨(pe 61257297218880),by decide +kernel,by decide +kernel⟩
def a23:OrbitAction s b:=⟨(pe 61257279511680),by decide +kernel,by decide +kernel⟩
def a24:OrbitAction s b:=⟨(pe 60763268966400),by decide +kernel,by decide +kernel⟩
def a25:OrbitAction s b:=⟨(pe 60763286787840),by decide +kernel,by decide +kernel⟩
def a26:OrbitAction s b:=⟨(pe 60763269080640),by decide +kernel,by decide +kernel⟩
def a27:OrbitAction s b:=⟨(pe 60763287016320),by decide +kernel,by decide +kernel⟩
def a28:OrbitAction s b:=⟨(pe 60763286902080),by decide +kernel,by decide +kernel⟩
def a29:OrbitAction s b:=⟨(pe 60763269194880),by decide +kernel,by decide +kernel⟩
def a30:OrbitAction s b:=⟨(pe 1976041267200),by decide +kernel,by decide +kernel⟩
def a31:OrbitAction s b:=⟨(pe 1976059088640),by decide +kernel,by decide +kernel⟩
def a32:OrbitAction s b:=⟨(pe 1976041381440),by decide +kernel,by decide +kernel⟩
def a33:OrbitAction s b:=⟨(pe 1976059317120),by decide +kernel,by decide +kernel⟩
def a34:OrbitAction s b:=⟨(pe 1976059202880),by decide +kernel,by decide +kernel⟩
def a35:OrbitAction s b:=⟨(pe 1976041495680),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk {s(0,4),s(0,6),s(0,8)} (358,426,0) (by decide +kernel)
def p1:=mk {s(0,4),s(0,6),s(0,16)} (364,488,3) (by decide +kernel)
def p2:=mk {s(0,4),s(0,6),s(4,6)} (244,370,3) (by decide +kernel)
def p3:=mk {s(0,4),s(0,6),s(4,8)} (238,314,0) (by decide +kernel)
def p4:=mk {s(0,4),s(0,6),s(4,9)} (256,396,3) (by decide +kernel)
def p5:=mk {s(0,4),s(0,6),s(4,11)} (244,370,3) (by decide +kernel)
def p6:=mk {s(0,4),s(0,6),s(4,16)} (244,352,0) (by decide +kernel)
def p7:=mk {s(0,4),s(0,6),s(8,9)} (250,326,0) (by decide +kernel)
def p8:=mk {s(0,4),s(0,6),s(8,11)} (238,314,0) (by decide +kernel)
def p9:=mk {s(0,4),s(0,6),s(8,16)} (238,306,0) (by decide +kernel)
def p10:=mk {s(0,4),s(0,6),s(9,11)} (256,396,3) (by decide +kernel)
def p11:=mk {s(0,4),s(0,6),s(11,14)} (244,370,3) (by decide +kernel)
def p12:=mk {s(0,4),s(0,6),s(11,16)} (244,352,0) (by decide +kernel)
def p13:=mk {s(0,4),s(0,16),s(4,6)} (244,370,3) (by decide +kernel)
def p14:=mk {s(0,4),s(0,16),s(4,9)} (262,470,6) (by decide +kernel)
def p15:=mk {s(0,4),s(0,16),s(4,11)} (250,428,6) (by decide +kernel)
def p16:=mk {s(0,4),s(0,16),s(4,16)} (262,470,6) (by decide +kernel)
def p17:=mk {s(0,4),s(0,16),s(6,8)} (238,338,3) (by decide +kernel)
def p18:=mk {s(0,4),s(0,16),s(6,9)} (256,396,3) (by decide +kernel)
def p19:=mk {s(0,4),s(0,16),s(6,11)} (244,370,3) (by decide +kernel)
def p20:=mk {s(0,4),s(0,16),s(6,16)} (256,396,3) (by decide +kernel)
def p21:=mk {s(0,4),s(0,16),s(9,11)} (262,470,6) (by decide +kernel)
def p22:=mk {s(0,4),s(0,16),s(11,14)} (250,428,6) (by decide +kernel)
def p23:=mk {s(0,4),s(0,16),s(11,16)} (262,470,6) (by decide +kernel)
def p24:=mk {s(0,4),s(4,6),s(4,8)} (166,246,0) (by decide +kernel)
def p25:=mk {s(0,4),s(4,6),s(4,9)} (184,336,3) (by decide +kernel)
def p26:=mk {s(0,4),s(4,6),s(4,11)} (172,308,3) (by decide +kernel)
def p27:=mk {s(0,4),s(4,6),s(4,16)} (172,286,0) (by decide +kernel)
def p28:=mk {s(0,4),s(4,6),s(6,8)} (154,226,0) (by decide +kernel)
def p29:=mk {s(0,4),s(4,6),s(6,9)} (172,286,0) (by decide +kernel)
def p30:=mk {s(0,4),s(4,6),s(6,11)} (160,268,0) (by decide +kernel)
def p31:=mk {s(0,4),s(4,6),s(6,16)} (160,254,0) (by decide +kernel)
def p32:=mk {s(0,4),s(4,6),s(8,9)} (166,246,0) (by decide +kernel)
def p33:=mk {s(0,4),s(4,6),s(8,11)} (154,234,0) (by decide +kernel)
def p34:=mk {s(0,4),s(4,6),s(8,16)} (154,226,0) (by decide +kernel)
def p35:=mk {s(0,4),s(4,6),s(9,11)} (172,308,3) (by decide +kernel)
def p36:=mk {s(0,4),s(4,6),s(11,14)} (160,284,3) (by decide +kernel)
def p37:=mk {s(0,4),s(4,6),s(11,16)} (160,268,0) (by decide +kernel)
def p38:=mk {s(0,4),s(4,9),s(4,11)} (190,404,6) (by decide +kernel)
def p39:=mk {s(0,4),s(4,9),s(4,16)} (190,392,6) (by decide +kernel)
def p40:=mk {s(0,4),s(4,9),s(6,8)} (166,278,3) (by decide +kernel)
def p41:=mk {s(0,4),s(4,9),s(6,9)} (202,350,3) (by decide +kernel)
def p42:=mk {s(0,4),s(4,9),s(6,11)} (172,308,3) (by decide +kernel)
def p43:=mk {s(0,4),s(4,9),s(6,16)} (172,304,3) (by decide +kernel)
def p44:=mk {s(0,4),s(4,9),s(9,11)} (208,428,6) (by decide +kernel)
def p45:=mk {s(0,4),s(4,9),s(11,14)} (178,360,6) (by decide +kernel)
def p46:=mk {s(0,4),s(4,9),s(11,16)} (178,350,3) (by decide +kernel)
def p47:=mk {s(0,4),s(4,11),s(4,14)} (178,374,6) (by decide +kernel)
def p48:=mk {s(0,4),s(4,11),s(4,16)} (178,350,3) (by decide +kernel)
def p49:=mk {s(0,4),s(4,11),s(6,8)} (154,254,3) (by decide +kernel)
def p50:=mk {s(0,4),s(4,11),s(6,9)} (172,296,3) (by decide +kernel)
def p51:=mk {s(0,4),s(4,11),s(6,11)} (172,308,3) (by decide +kernel)
def p52:=mk {s(0,4),s(4,11),s(6,14)} (160,284,3) (by decide +kernel)
def p53:=mk {s(0,4),s(4,11),s(6,16)} (160,274,3) (by decide +kernel)
def p54:=mk {s(0,4),s(4,11),s(9,11)} (190,404,6) (by decide +kernel)
def p55:=mk {s(0,4),s(4,11),s(9,14)} (178,360,6) (by decide +kernel)
def p56:=mk {s(0,4),s(4,11),s(11,14)} (178,374,6) (by decide +kernel)
def p57:=mk {s(0,4),s(4,11),s(11,16)} (178,350,3) (by decide +kernel)
def p58:=mk {s(0,4),s(4,11),s(14,15)} (166,336,6) (by decide +kernel)
def p59:=mk {s(0,4),s(4,11),s(14,16)} (166,318,3) (by decide +kernel)
def p60:=mk {s(0,4),s(4,16),s(6,8)} (154,240,0) (by decide +kernel)
def p61:=mk {s(0,4),s(4,16),s(6,9)} (172,286,0) (by decide +kernel)
def p62:=mk {s(0,4),s(4,16),s(6,11)} (160,268,0) (by decide +kernel)
def p63:=mk {s(0,4),s(4,16),s(6,16)} (172,286,0) (by decide +kernel)
def p64:=mk {s(0,4),s(4,16),s(9,11)} (178,350,3) (by decide +kernel)
def p65:=mk {s(0,4),s(4,16),s(11,14)} (166,318,3) (by decide +kernel)
def p66:=mk {s(0,4),s(4,16),s(11,16)} (178,342,0) (by decide +kernel)
def p67:=mk {s(0,4),s(6,8),s(6,9)} (166,242,0) (by decide +kernel)
def p68:=mk {s(0,4),s(6,8),s(6,11)} (154,226,0) (by decide +kernel)
def p69:=mk {s(0,4),s(6,8),s(6,16)} (154,214,0) (by decide +kernel)
def p70:=mk {s(0,4),s(6,8),s(9,11)} (166,278,3) (by decide +kernel)
def p71:=mk {s(0,4),s(6,8),s(11,14)} (154,254,3) (by decide +kernel)
def p72:=mk {s(0,4),s(6,8),s(11,16)} (154,240,0) (by decide +kernel)
def p73:=mk {s(0,4),s(6,9),s(6,11)} (172,286,0) (by decide +kernel)
def p74:=mk {s(0,4),s(6,9),s(6,16)} (172,280,3) (by decide +kernel)
def p75:=mk {s(0,4),s(6,9),s(8,9)} (196,276,0) (by decide +kernel)
def p76:=mk {s(0,4),s(6,9),s(8,11)} (166,246,0) (by decide +kernel)
def p77:=mk {s(0,4),s(6,9),s(8,16)} (166,242,0) (by decide +kernel)
def p78:=mk {s(0,4),s(6,9),s(9,11)} (202,350,3) (by decide +kernel)
def p79:=mk {s(0,4),s(6,9),s(11,14)} (172,296,3) (by decide +kernel)
def p80:=mk {s(0,4),s(6,9),s(11,16)} (172,286,0) (by decide +kernel)
def p81:=mk {s(0,4),s(6,11),s(6,14)} (160,268,0) (by decide +kernel)
def p82:=mk {s(0,4),s(6,11),s(6,16)} (160,254,0) (by decide +kernel)
def p83:=mk {s(0,4),s(6,11),s(8,11)} (166,246,0) (by decide +kernel)
def p84:=mk {s(0,4),s(6,11),s(8,14)} (154,234,0) (by decide +kernel)
def p85:=mk {s(0,4),s(6,11),s(8,16)} (154,226,0) (by decide +kernel)
def p86:=mk {s(0,4),s(6,11),s(9,11)} (184,336,3) (by decide +kernel)
def p87:=mk {s(0,4),s(6,11),s(9,14)} (172,308,3) (by decide +kernel)
def p88:=mk {s(0,4),s(6,11),s(11,14)} (172,308,3) (by decide +kernel)
def p89:=mk {s(0,4),s(6,11),s(11,16)} (172,286,0) (by decide +kernel)
def p90:=mk {s(0,4),s(6,11),s(14,15)} (160,284,3) (by decide +kernel)
def p91:=mk {s(0,4),s(6,11),s(14,16)} (160,268,0) (by decide +kernel)
def p92:=mk {s(0,4),s(6,16),s(8,16)} (166,234,0) (by decide +kernel)
def p93:=mk {s(0,4),s(6,16),s(9,11)} (172,304,3) (by decide +kernel)
def p94:=mk {s(0,4),s(6,16),s(11,14)} (160,274,3) (by decide +kernel)
def p95:=mk {s(0,4),s(6,16),s(11,16)} (172,286,0) (by decide +kernel)
def p96:=mk {s(0,4),s(9,11),s(9,14)} (208,428,6) (by decide +kernel)
def p97:=mk {s(0,4),s(9,11),s(11,14)} (190,404,6) (by decide +kernel)
def p98:=mk {s(0,4),s(9,11),s(11,16)} (190,392,6) (by decide +kernel)
def p99:=mk {s(0,4),s(9,11),s(14,15)} (178,360,6) (by decide +kernel)
def p100:=mk {s(0,4),s(9,11),s(14,16)} (178,350,3) (by decide +kernel)
def p101:=mk {s(0,4),s(11,14),s(11,15)} (178,374,6) (by decide +kernel)
def p102:=mk {s(0,4),s(11,14),s(11,16)} (178,350,3) (by decide +kernel)
def p103:=mk {s(0,4),s(11,14),s(15,16)} (166,318,3) (by decide +kernel)
def p104:=mk {s(0,4),s(11,16),s(14,16)} (178,342,0) (by decide +kernel)
def p105:=mk {s(0,16),s(4,6),s(4,8)} (154,234,3) (by decide +kernel)
def p106:=mk {s(0,16),s(4,6),s(4,9)} (172,304,3) (by decide +kernel)
def p107:=mk {s(0,16),s(4,6),s(4,11)} (160,274,3) (by decide +kernel)
def p108:=mk {s(0,16),s(4,6),s(4,16)} (172,304,3) (by decide +kernel)
def p109:=mk {s(0,16),s(4,6),s(8,9)} (166,278,3) (by decide +kernel)
def p110:=mk {s(0,16),s(4,6),s(8,11)} (154,254,3) (by decide +kernel)
def p111:=mk {s(0,16),s(4,6),s(8,16)} (166,278,3) (by decide +kernel)
def p112:=mk {s(0,16),s(4,6),s(9,11)} (172,342,6) (by decide +kernel)
def p113:=mk {s(0,16),s(4,6),s(11,14)} (160,304,6) (by decide +kernel)
def p114:=mk {s(0,16),s(4,6),s(11,16)} (172,342,6) (by decide +kernel)
def p115:=mk {s(0,16),s(4,9),s(4,11)} (178,350,3) (by decide +kernel)
def p116:=mk {s(0,16),s(4,9),s(4,16)} (190,392,6) (by decide +kernel)
def p117:=mk {s(0,16),s(4,9),s(6,9)} (202,350,3) (by decide +kernel)
def p118:=mk {s(0,16),s(4,9),s(6,11)} (172,308,3) (by decide +kernel)
def p119:=mk {s(0,16),s(4,9),s(6,16)} (184,336,3) (by decide +kernel)
def p120:=mk {s(0,16),s(4,9),s(9,11)} (208,428,6) (by decide +kernel)
def p121:=mk {s(0,16),s(4,9),s(11,14)} (178,360,6) (by decide +kernel)
def p122:=mk {s(0,16),s(4,9),s(11,16)} (190,404,6) (by decide +kernel)
def p123:=mk {s(0,16),s(4,11),s(4,14)} (166,318,3) (by decide +kernel)
def p124:=mk {s(0,16),s(4,11),s(4,16)} (178,350,3) (by decide +kernel)
def p125:=mk {s(0,16),s(4,11),s(6,11)} (172,296,3) (by decide +kernel)
def p126:=mk {s(0,16),s(4,11),s(6,14)} (160,284,3) (by decide +kernel)
def p127:=mk {s(0,16),s(4,11),s(6,16)} (172,308,3) (by decide +kernel)
def p128:=mk {s(0,16),s(4,11),s(9,11)} (190,404,6) (by decide +kernel)
def p129:=mk {s(0,16),s(4,11),s(9,14)} (178,374,6) (by decide +kernel)
def p130:=mk {s(0,16),s(4,11),s(11,14)} (178,360,6) (by decide +kernel)
def p131:=mk {s(0,16),s(4,11),s(11,16)} (190,404,6) (by decide +kernel)
def p132:=mk {s(0,16),s(4,11),s(14,15)} (166,336,6) (by decide +kernel)
def p133:=mk {s(0,16),s(4,11),s(14,16)} (178,374,6) (by decide +kernel)
def p134:=mk {s(0,16),s(4,16),s(6,16)} (202,350,3) (by decide +kernel)
def p135:=mk {s(0,16),s(4,16),s(9,11)} (190,404,6) (by decide +kernel)
def p136:=mk {s(0,16),s(4,16),s(11,14)} (178,360,6) (by decide +kernel)
def p137:=mk {s(0,16),s(4,16),s(11,16)} (208,428,6) (by decide +kernel)
def p138:=mk {s(0,16),s(9,11),s(9,14)} (214,510,9) (by decide +kernel)
def p139:=mk {s(0,16),s(9,11),s(11,14)} (196,474,9) (by decide +kernel)
def p140:=mk {s(0,16),s(9,11),s(11,16)} (208,534,12) (by decide +kernel)
def p141:=mk {s(0,16),s(9,11),s(14,15)} (184,428,9) (by decide +kernel)
def p142:=mk {s(0,16),s(9,11),s(14,16)} (196,474,9) (by decide +kernel)
def p143:=mk {s(0,16),s(11,14),s(11,15)} (184,428,9) (by decide +kernel)
def p144:=mk {s(0,16),s(11,14),s(11,16)} (196,474,9) (by decide +kernel)
def p145:=mk {s(0,16),s(11,14),s(15,16)} (184,428,9) (by decide +kernel)
def p146:=mk {s(0,16),s(11,16),s(14,16)} (214,510,9) (by decide +kernel)
def p147:=mk {s(4,6),s(4,8),s(4,9)} (124,200,0) (by decide +kernel)
def p148:=mk {s(4,6),s(4,8),s(4,11)} (112,180,0) (by decide +kernel)
def p149:=mk {s(4,6),s(4,8),s(4,16)} (112,168,0) (by decide +kernel)
def p150:=mk {s(4,6),s(4,8),s(6,8)} (100,150,3) (by decide +kernel)
def p151:=mk {s(4,6),s(4,8),s(6,9)} (112,180,0) (by decide +kernel)
def p152:=mk {s(4,6),s(4,8),s(6,11)} (100,162,0) (by decide +kernel)
def p153:=mk {s(4,6),s(4,8),s(6,16)} (100,154,0) (by decide +kernel)
def p154:=mk {s(4,6),s(4,8),s(9,11)} (112,200,3) (by decide +kernel)
def p155:=mk {s(4,6),s(4,8),s(11,14)} (100,178,3) (by decide +kernel)
def p156:=mk {s(4,6),s(4,8),s(11,16)} (100,168,0) (by decide +kernel)
def p157:=mk {s(4,6),s(4,9),s(4,11)} (130,248,0) (by decide +kernel)
def p158:=mk {s(4,6),s(4,9),s(4,16)} (130,246,3) (by decide +kernel)
def p159:=mk {s(4,6),s(4,9),s(6,9)} (148,266,3) (by decide +kernel)
def p160:=mk {s(4,6),s(4,9),s(6,11)} (118,216,0) (by decide +kernel)
def p161:=mk {s(4,6),s(4,9),s(6,16)} (118,214,0) (by decide +kernel)
def p162:=mk {s(4,6),s(4,9),s(8,9)} (142,222,0) (by decide +kernel)
def p163:=mk {s(4,6),s(4,9),s(8,11)} (112,188,0) (by decide +kernel)
def p164:=mk {s(4,6),s(4,9),s(8,16)} (112,188,0) (by decide +kernel)
def p165:=mk {s(4,6),s(4,9),s(9,11)} (148,286,3) (by decide +kernel)
def p166:=mk {s(4,6),s(4,9),s(11,14)} (118,230,3) (by decide +kernel)
def p167:=mk {s(4,6),s(4,9),s(11,16)} (118,226,0) (by decide +kernel)
def p168:=mk {s(4,6),s(4,11),s(4,14)} (118,226,0) (by decide +kernel)
def p169:=mk {s(4,6),s(4,11),s(4,16)} (118,212,0) (by decide +kernel)
def p170:=mk {s(4,6),s(4,11),s(6,11)} (118,224,3) (by decide +kernel)
def p171:=mk {s(4,6),s(4,11),s(6,14)} (106,198,0) (by decide +kernel)
def p172:=mk {s(4,6),s(4,11),s(6,16)} (106,188,0) (by decide +kernel)
def p173:=mk {s(4,6),s(4,11),s(8,9)} (112,184,0) (by decide +kernel)
def p174:=mk {s(4,6),s(4,11),s(8,11)} (112,188,0) (by decide +kernel)
def p175:=mk {s(4,6),s(4,11),s(8,14)} (100,172,0) (by decide +kernel)
def p176:=mk {s(4,6),s(4,11),s(8,16)} (100,166,0) (by decide +kernel)
def p177:=mk {s(4,6),s(4,11),s(9,11)} (130,270,3) (by decide +kernel)
def p178:=mk {s(4,6),s(4,11),s(9,14)} (118,236,3) (by decide +kernel)
def p179:=mk {s(4,6),s(4,11),s(11,14)} (118,242,3) (by decide +kernel)
def p180:=mk {s(4,6),s(4,11),s(11,16)} (118,226,0) (by decide +kernel)
def p181:=mk {s(4,6),s(4,11),s(14,15)} (106,214,3) (by decide +kernel)
def p182:=mk {s(4,6),s(4,11),s(14,16)} (106,202,0) (by decide +kernel)
def p183:=mk {s(4,6),s(4,16),s(6,16)} (118,208,3) (by decide +kernel)
def p184:=mk {s(4,6),s(4,16),s(8,9)} (112,180,0) (by decide +kernel)
def p185:=mk {s(4,6),s(4,16),s(8,11)} (100,162,0) (by decide +kernel)
def p186:=mk {s(4,6),s(4,16),s(8,16)} (112,176,0) (by decide +kernel)
def p187:=mk {s(4,6),s(4,16),s(9,11)} (118,232,3) (by decide +kernel)
def p188:=mk {s(4,6),s(4,16),s(11,14)} (106,202,3) (by decide +kernel)
def p189:=mk {s(4,6),s(4,16),s(11,16)} (118,222,0) (by decide +kernel)
def p190:=mk {s(4,6),s(8,9),s(8,11)} (112,202,0) (by decide +kernel)
def p191:=mk {s(4,6),s(8,9),s(8,16)} (112,200,3) (by decide +kernel)
def p192:=mk {s(4,6),s(8,9),s(9,11)} (142,258,3) (by decide +kernel)
def p193:=mk {s(4,6),s(8,9),s(11,14)} (112,208,3) (by decide +kernel)
def p194:=mk {s(4,6),s(8,9),s(11,16)} (112,202,0) (by decide +kernel)
def p195:=mk {s(4,6),s(8,11),s(8,14)} (100,184,0) (by decide +kernel)
def p196:=mk {s(4,6),s(8,11),s(8,16)} (100,174,0) (by decide +kernel)
def p197:=mk {s(4,6),s(8,11),s(9,11)} (124,244,3) (by decide +kernel)
def p198:=mk {s(4,6),s(8,11),s(9,14)} (112,218,3) (by decide +kernel)
def p199:=mk {s(4,6),s(8,11),s(11,14)} (112,218,3) (by decide +kernel)
def p200:=mk {s(4,6),s(8,11),s(11,16)} (112,202,0) (by decide +kernel)
def p201:=mk {s(4,6),s(8,11),s(14,15)} (100,196,3) (by decide +kernel)
def p202:=mk {s(4,6),s(8,11),s(14,16)} (100,184,0) (by decide +kernel)
def p203:=mk {s(4,6),s(8,16),s(9,11)} (112,216,3) (by decide +kernel)
def p204:=mk {s(4,6),s(8,16),s(11,14)} (100,188,3) (by decide +kernel)
def p205:=mk {s(4,6),s(8,16),s(11,16)} (112,202,0) (by decide +kernel)
def p206:=mk {s(4,6),s(9,11),s(9,14)} (148,324,6) (by decide +kernel)
def p207:=mk {s(4,6),s(9,11),s(11,14)} (130,302,6) (by decide +kernel)
def p208:=mk {s(4,6),s(9,11),s(11,16)} (130,296,6) (by decide +kernel)
def p209:=mk {s(4,6),s(9,11),s(14,15)} (118,262,6) (by decide +kernel)
def p210:=mk {s(4,6),s(9,11),s(14,16)} (118,256,3) (by decide +kernel)
def p211:=mk {s(4,6),s(11,14),s(11,15)} (118,274,6) (by decide +kernel)
def p212:=mk {s(4,6),s(11,14),s(11,16)} (118,256,3) (by decide +kernel)
def p213:=mk {s(4,6),s(11,14),s(15,16)} (106,226,3) (by decide +kernel)
def p214:=mk {s(4,6),s(11,16),s(14,16)} (118,250,0) (by decide +kernel)
def p215:=mk {s(4,9),s(4,11),s(4,14)} (136,300,0) (by decide +kernel)
def p216:=mk {s(4,9),s(4,11),s(4,16)} (136,296,3) (by decide +kernel)
def p217:=mk {s(4,9),s(4,11),s(6,9)} (148,264,0) (by decide +kernel)
def p218:=mk {s(4,9),s(4,11),s(6,11)} (130,248,0) (by decide +kernel)
def p219:=mk {s(4,9),s(4,11),s(6,14)} (118,228,0) (by decide +kernel)
def p220:=mk {s(4,9),s(4,11),s(6,16)} (118,226,0) (by decide +kernel)
def p221:=mk {s(4,9),s(4,11),s(9,11)} (166,378,6) (by decide +kernel)
def p222:=mk {s(4,9),s(4,11),s(9,14)} (154,330,3) (by decide +kernel)
def p223:=mk {s(4,9),s(4,11),s(11,14)} (136,304,3) (by decide +kernel)
def p224:=mk {s(4,9),s(4,11),s(11,16)} (136,296,0) (by decide +kernel)
def p225:=mk {s(4,9),s(4,11),s(14,15)} (124,272,3) (by decide +kernel)
def p226:=mk {s(4,9),s(4,11),s(14,16)} (124,266,0) (by decide +kernel)
def p227:=mk {s(4,9),s(4,16),s(6,9)} (148,266,3) (by decide +kernel)
def p228:=mk {s(4,9),s(4,16),s(6,11)} (118,224,3) (by decide +kernel)
def p229:=mk {s(4,9),s(4,16),s(6,16)} (130,246,3) (by decide +kernel)
def p230:=mk {s(4,9),s(4,16),s(9,11)} (154,332,6) (by decide +kernel)
def p231:=mk {s(4,9),s(4,16),s(11,14)} (124,266,6) (by decide +kernel)
def p232:=mk {s(4,9),s(4,16),s(11,16)} (136,296,3) (by decide +kernel)
def p233:=mk {s(4,9),s(6,9),s(8,9)} (196,276,0) (by decide +kernel)
def p234:=mk {s(4,9),s(6,9),s(8,11)} (142,222,0) (by decide +kernel)
def p235:=mk {s(4,9),s(6,9),s(8,16)} (142,222,0) (by decide +kernel)
def p236:=mk {s(4,9),s(6,9),s(9,11)} (202,350,3) (by decide +kernel)
def p237:=mk {s(4,9),s(6,9),s(11,14)} (148,266,3) (by decide +kernel)
def p238:=mk {s(4,9),s(6,9),s(11,16)} (148,264,0) (by decide +kernel)
def p239:=mk {s(4,9),s(6,11),s(6,14)} (118,222,0) (by decide +kernel)
def p240:=mk {s(4,9),s(6,11),s(6,16)} (118,216,0) (by decide +kernel)
def p241:=mk {s(4,9),s(6,11),s(8,11)} (124,204,0) (by decide +kernel)
def p242:=mk {s(4,9),s(6,11),s(8,14)} (112,192,0) (by decide +kernel)
def p243:=mk {s(4,9),s(6,11),s(8,16)} (112,188,0) (by decide +kernel)
def p244:=mk {s(4,9),s(6,11),s(9,11)} (160,316,3) (by decide +kernel)
def p245:=mk {s(4,9),s(6,11),s(9,14)} (148,286,3) (by decide +kernel)
def p246:=mk {s(4,9),s(6,11),s(11,14)} (130,258,3) (by decide +kernel)
def p247:=mk {s(4,9),s(6,11),s(11,16)} (130,248,0) (by decide +kernel)
def p248:=mk {s(4,9),s(6,11),s(14,15)} (118,236,3) (by decide +kernel)
def p249:=mk {s(4,9),s(6,11),s(14,16)} (118,228,0) (by decide +kernel)
def p250:=mk {s(4,9),s(6,16),s(8,16)} (124,200,0) (by decide +kernel)
def p251:=mk {s(4,9),s(6,16),s(9,11)} (148,286,3) (by decide +kernel)
def p252:=mk {s(4,9),s(6,16),s(11,14)} (118,230,3) (by decide +kernel)
def p253:=mk {s(4,9),s(6,16),s(11,16)} (130,248,0) (by decide +kernel)
def p254:=mk {s(4,9),s(9,11),s(9,14)} (208,428,6) (by decide +kernel)
def p255:=mk {s(4,9),s(9,11),s(11,14)} (166,378,6) (by decide +kernel)
def p256:=mk {s(4,9),s(9,11),s(11,16)} (166,378,6) (by decide +kernel)
def p257:=mk {s(4,9),s(9,11),s(14,15)} (154,332,6) (by decide +kernel)
def p258:=mk {s(4,9),s(9,11),s(14,16)} (154,330,3) (by decide +kernel)
def p259:=mk {s(4,9),s(11,14),s(11,15)} (136,316,6) (by decide +kernel)
def p260:=mk {s(4,9),s(11,14),s(11,16)} (136,304,3) (by decide +kernel)
def p261:=mk {s(4,9),s(11,14),s(15,16)} (124,272,3) (by decide +kernel)
def p262:=mk {s(4,9),s(11,16),s(14,16)} (136,300,0) (by decide +kernel)
def p263:=mk {s(4,11),s(4,14),s(4,15)} (124,276,0) (by decide +kernel)
def p264:=mk {s(4,11),s(4,14),s(4,16)} (124,260,0) (by decide +kernel)
def p265:=mk {s(4,11),s(4,14),s(6,11)} (118,228,0) (by decide +kernel)
def p266:=mk {s(4,11),s(4,14),s(6,15)} (106,210,0) (by decide +kernel)
def p267:=mk {s(4,11),s(4,14),s(6,16)} (106,202,0) (by decide +kernel)
def p268:=mk {s(4,11),s(4,14),s(9,11)} (136,312,3) (by decide +kernel)
def p269:=mk {s(4,11),s(4,14),s(9,15)} (124,276,3) (by decide +kernel)
def p270:=mk {s(4,11),s(4,14),s(11,14)} (136,324,6) (by decide +kernel)
def p271:=mk {s(4,11),s(4,14),s(11,15)} (124,284,3) (by decide +kernel)
def p272:=mk {s(4,11),s(4,14),s(11,16)} (124,266,0) (by decide +kernel)
def p273:=mk {s(4,11),s(4,14),s(15,16)} (112,240,0) (by decide +kernel)
def p274:=mk {s(4,11),s(4,16),s(6,11)} (118,216,0) (by decide +kernel)
def p275:=mk {s(4,11),s(4,16),s(6,14)} (106,198,0) (by decide +kernel)
def p276:=mk {s(4,11),s(4,16),s(6,16)} (118,212,0) (by decide +kernel)
def p277:=mk {s(4,11),s(4,16),s(9,11)} (136,308,3) (by decide +kernel)
def p278:=mk {s(4,11),s(4,16),s(9,14)} (124,270,3) (by decide +kernel)
def p279:=mk {s(4,11),s(4,16),s(11,14)} (124,270,3) (by decide +kernel)
def p280:=mk {s(4,11),s(4,16),s(11,16)} (136,296,3) (by decide +kernel)
def p281:=mk {s(4,11),s(4,16),s(14,15)} (112,240,3) (by decide +kernel)
def p282:=mk {s(4,11),s(4,16),s(14,16)} (124,260,0) (by decide +kernel)
def p283:=mk {s(4,11),s(6,11),s(8,11)} (142,222,0) (by decide +kernel)
def p284:=mk {s(4,11),s(6,11),s(8,14)} (112,192,0) (by decide +kernel)
def p285:=mk {s(4,11),s(6,11),s(8,16)} (112,184,0) (by decide +kernel)
def p286:=mk {s(4,11),s(6,11),s(9,11)} (160,316,3) (by decide +kernel)
def p287:=mk {s(4,11),s(6,11),s(9,14)} (130,258,3) (by decide +kernel)
def p288:=mk {s(4,11),s(6,11),s(11,14)} (148,286,3) (by decide +kernel)
def p289:=mk {s(4,11),s(6,11),s(11,16)} (148,264,0) (by decide +kernel)
def p290:=mk {s(4,11),s(6,11),s(14,15)} (118,236,3) (by decide +kernel)
def p291:=mk {s(4,11),s(6,11),s(14,16)} (118,222,0) (by decide +kernel)
def p292:=mk {s(4,11),s(6,14),s(8,15)} (100,180,0) (by decide +kernel)
def p293:=mk {s(4,11),s(6,14),s(8,16)} (100,172,0) (by decide +kernel)
def p294:=mk {s(4,11),s(6,14),s(9,11)} (130,272,3) (by decide +kernel)
def p295:=mk {s(4,11),s(6,14),s(9,15)} (118,246,3) (by decide +kernel)
def p296:=mk {s(4,11),s(6,14),s(11,14)} (130,272,3) (by decide +kernel)
def p297:=mk {s(4,11),s(6,14),s(11,15)} (118,246,3) (by decide +kernel)
def p298:=mk {s(4,11),s(6,14),s(11,16)} (118,228,0) (by decide +kernel)
def p299:=mk {s(4,11),s(6,14),s(15,16)} (106,210,0) (by decide +kernel)
def p300:=mk {s(4,11),s(6,16),s(8,16)} (112,180,0) (by decide +kernel)
def p301:=mk {s(4,11),s(6,16),s(9,11)} (130,270,3) (by decide +kernel)
def p302:=mk {s(4,11),s(6,16),s(9,14)} (118,242,3) (by decide +kernel)
def p303:=mk {s(4,11),s(6,16),s(11,14)} (118,236,3) (by decide +kernel)
def p304:=mk {s(4,11),s(6,16),s(11,16)} (130,248,0) (by decide +kernel)
def p305:=mk {s(4,11),s(6,16),s(14,15)} (106,214,3) (by decide +kernel)
def p306:=mk {s(4,11),s(6,16),s(14,16)} (118,226,0) (by decide +kernel)
def p307:=mk {s(4,11),s(9,11),s(9,14)} (166,386,6) (by decide +kernel)
def p308:=mk {s(4,11),s(9,11),s(11,14)} (166,386,6) (by decide +kernel)
def p309:=mk {s(4,11),s(9,11),s(11,16)} (166,378,6) (by decide +kernel)
def p310:=mk {s(4,11),s(9,11),s(14,15)} (136,318,6) (by decide +kernel)
def p311:=mk {s(4,11),s(9,11),s(14,16)} (136,312,3) (by decide +kernel)
def p312:=mk {s(4,11),s(9,14),s(9,15)} (154,354,6) (by decide +kernel)
def p313:=mk {s(4,11),s(9,14),s(11,14)} (148,362,6) (by decide +kernel)
def p314:=mk {s(4,11),s(9,14),s(11,15)} (136,314,6) (by decide +kernel)
def p315:=mk {s(4,11),s(9,14),s(11,16)} (136,304,3) (by decide +kernel)
def p316:=mk {s(4,11),s(9,14),s(14,15)} (136,332,6) (by decide +kernel)
def p317:=mk {s(4,11),s(9,14),s(14,16)} (136,324,6) (by decide +kernel)
def p318:=mk {s(4,11),s(9,14),s(15,16)} (124,284,3) (by decide +kernel)
def p319:=mk {s(4,11),s(11,14),s(11,15)} (154,354,6) (by decide +kernel)
def p320:=mk {s(4,11),s(11,14),s(11,16)} (154,330,3) (by decide +kernel)
def p321:=mk {s(4,11),s(11,14),s(14,15)} (136,332,6) (by decide +kernel)
def p322:=mk {s(4,11),s(11,14),s(14,16)} (136,312,3) (by decide +kernel)
def p323:=mk {s(4,11),s(11,14),s(15,16)} (124,276,3) (by decide +kernel)
def p324:=mk {s(4,11),s(11,16),s(14,15)} (124,272,3) (by decide +kernel)
def p325:=mk {s(4,11),s(11,16),s(14,16)} (136,300,0) (by decide +kernel)
def p326:=mk {s(4,11),s(14,15),s(14,16)} (124,284,3) (by decide +kernel)
def p327:=mk {s(4,11),s(14,16),s(15,16)} (124,276,0) (by decide +kernel)
def p328:=mk {s(4,16),s(6,16),s(8,16)} (142,210,0) (by decide +kernel)
def p329:=mk {s(4,16),s(6,16),s(9,11)} (130,254,3) (by decide +kernel)
def p330:=mk {s(4,16),s(6,16),s(11,14)} (118,220,3) (by decide +kernel)
def p331:=mk {s(4,16),s(6,16),s(11,16)} (148,264,0) (by decide +kernel)
def p332:=mk {s(4,16),s(9,11),s(9,14)} (154,354,6) (by decide +kernel)
def p333:=mk {s(4,16),s(9,11),s(11,14)} (136,328,6) (by decide +kernel)
def p334:=mk {s(4,16),s(9,11),s(11,16)} (148,354,6) (by decide +kernel)
def p335:=mk {s(4,16),s(9,11),s(14,15)} (124,286,6) (by decide +kernel)
def p336:=mk {s(4,16),s(9,11),s(14,16)} (136,304,3) (by decide +kernel)
def p337:=mk {s(4,16),s(11,14),s(11,15)} (124,292,6) (by decide +kernel)
def p338:=mk {s(4,16),s(11,14),s(11,16)} (136,304,3) (by decide +kernel)
def p339:=mk {s(4,16),s(11,14),s(15,16)} (124,268,3) (by decide +kernel)
def p340:=mk {s(4,16),s(11,16),s(14,16)} (154,322,0) (by decide +kernel)
def p341:=mk {s(9,11),s(9,14),s(9,15)} (214,510,9) (by decide +kernel)
def p342:=mk {s(9,11),s(9,14),s(11,14)} (184,516,12) (by decide +kernel)
def p343:=mk {s(9,11),s(9,14),s(11,15)} (172,450,9) (by decide +kernel)
def p344:=mk {s(9,11),s(9,14),s(11,16)} (172,450,9) (by decide +kernel)
def p345:=mk {s(9,11),s(9,14),s(15,16)} (160,400,6) (by decide +kernel)
def p346:=mk {s(9,11),s(11,14),s(11,15)} (172,460,9) (by decide +kernel)
def p347:=mk {s(9,11),s(11,14),s(11,16)} (172,450,9) (by decide +kernel)
def p348:=mk {s(9,11),s(11,14),s(14,15)} (154,424,9) (by decide +kernel)
def p349:=mk {s(9,11),s(11,14),s(14,16)} (154,414,6) (by decide +kernel)
def p350:=mk {s(9,11),s(11,14),s(15,16)} (142,372,6) (by decide +kernel)
def p351:=mk {s(9,11),s(11,16),s(14,15)} (142,370,9) (by decide +kernel)
def p352:=mk {s(9,11),s(11,16),s(14,16)} (154,410,6) (by decide +kernel)
def p353:=mk {s(9,11),s(14,15),s(14,16)} (142,362,6) (by decide +kernel)
def p354:=mk {s(9,11),s(14,16),s(15,16)} (142,358,3) (by decide +kernel)
def p355:=mk {s(11,14),s(11,15),s(11,16)} (160,400,6) (by decide +kernel)
def p356:=mk {s(11,14),s(11,15),s(14,15)} (154,450,12) (by decide +kernel)
def p357:=mk {s(11,14),s(11,15),s(14,16)} (142,372,6) (by decide +kernel)
def p358:=mk {s(11,14),s(11,16),s(14,16)} (154,410,6) (by decide +kernel)
def p359:=mk {s(11,14),s(11,16),s(15,16)} (142,358,3) (by decide +kernel)
def p360:=mk {s(11,16),s(14,16),s(15,16)} (160,384,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,0,1,0,2,0,3,4,0,5,0,0,6,7,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=(((if k<3584 then (if k<1792 then (if k<896 then (if k<448 then (if k<224 then (if k<96 then (if k<32 then 0 else (if k<64 then 5172104574245548455964257499648631014096357788531495509849525943459260915780921773823991303089939596426390109677051445248 else 5605957916916735149713925136397507984196979240451721615153727911543388406935389764985103877022689525760)) else (if k<160 then (if k<128 then 5182191564793573405683449529274694411990279396400360324186654497069280331751715419340065018767161365583371891183106129920 else 4550107214988896017983259996090724524390211530408206268080782993229424335713410455772220451866428243113732740385621772738795309825750204416) else (if k<192 then 4210536746106111550942082189149040579578716876624155102228938943653281580328721455729810415499821944867322683689668293996266389504 else 23840901173636159122113793498504192123077848244663461319942158913050980826649285150162074546366641418296927941554495334709942672087252271104))) else (if k<320 then (if k<256 then 595521551148232038524383683297568718153854166926918616531244397228914832411639181064632004576838384778105650359780447667015548532846944516571136 else (if k<288 then 927272250639999290523155547559619047802898329747143648555706115795820035695212115949827945538474656416377741258991692431187079429816852175526426 else 29298003039049514710074110242008041459624938681726460827286385409491512636904736611372400408181731487515689504132332007691934247944)) else (if k<384 then (if k<352 then 313157499408415409168039484489764737313377971042900840586260816624395581527392885930072981981121376956650665888116374758417433542817200427335680 else 3384828886728519562206274808582914737472670139153337585357455667247) else (if k<416 then 133040282579818638239938515721507497635195429178388390936315403746152106743324378679316798264378792522794581972362501449842688 else 29335914929443118218669490504016691808033271143192528444283814241267826047432673334695009985887369061684114561292843201615595765876)))) else (if k<672 then (if k<544 then (if k<480 then 7480807013608083422734062136797835038953023837137204137156031603297668913680131247549615857970674864204964421605217933984525657240065933312 else (if k<512 then 198253277778761293825938925217415551246151098272218533914759207377696941897488169647208246071015416349385581811365405736550681092763555190538240 else 1091233725892452694109322515138138375198004830607580674183038601710251098475125922124013232172057876346256126246541488791022185868540857697700385)) else (if k<608 then (if k<576 then 3892956384675808697947310478638866989483626297501662047135112711555409855343258342595 else 153480175027981320658695634593745897522843858803586306174692431848956053172637393017474680118146127235934650757285749020674727130670484005322752) else (if k<640 then 979574626257679006215342666367271285185464051062357081515423020150146592737715650951727165808317291390550636770727146660348116823827978007871488 else 213939465447891026045981115924082559839506397654324025712867282203484638429966570937635819027246369614398441187555047699918412))) else (if k<768 then (if k<704 then 245699722137007450733753400434762810083622207649017396299705758006056703719849664668332078085237245192553378969035121611895019540006003404277866 else (if k<736 then 4860640947566549583624468186119935628581510648840029565506895925385084169558331234443491029889643199483696245814317233963721887506633783771136 else 943453442855408150076982314017906666788882851084247872571002728372890427036221537649137609036385609367367407411299672279437087057673486068188211)) else (if k<832 then (if k<800 then 211891883163846529835446122805313026039453782702515673628995178554789425527019421107590105871334759922786207265970437560962545084781777668842715 else 15551222657671205138715322815389035278674418125279206416907710985222712769369263505481) else (if k<864 then 738921185917417509191434019176196617980631649552156247442396727254461895537831900723968328848822749784103754912349144454166005162932127418810368 else 1273209103962291165548773628544942938963814064674042473773137686448428330946784315834553628311779901717396154513329486881408012200243176153284608))))) else (if k<1344 then (if k<1120 then (if k<992 then (if k<928 then 721728577968810787202848673419524263933681014232210735431075436314084017754834759980572630837650452523417582814266871380982356 else (if k<960 then 109272631445692232952725532726295043925996623457106561135435774193392610673998395931663246123833109450247187865554380930275081934027071238578283 else 977002294475286158820657240884040301388837950301087396464591580381691472488053654595976484932785002248928190963285595113719633891917836924847272)) else (if k<1056 then (if k<1024 then 942325078521891768906159986346762019774379010054081617662077119401602010094867399198469874924149483817039022243126633057612050788213175936364051 else 894214532274515939812806471573014095287201371475177521854507065365699171123222992957592487311041963813803608895626862852571040512829763196947508) else (if k<1088 then 1089728852924372691962936196847938379295977279659237860985442273619865840153942518110923465837549797426329573781474053301944887041900831543469742 else 415685721747049366354979292669035256699373563267393922930929376765326889941751365211685073315785050451506876644427150224715609550480143016045744))) else (if k<1216 then (if k<1152 then 4492647767341462168141996590751645167261577577727137110290780008333530286806233720313321646359950628008 else (if k<1184 then 59352091883754368901088403598895669490179593615436579214646811700149466902981937085036633836548713968141864549271842494853408663226044957851648 else 650890741820537485469504185665716545850973822388183941763566914933830815147291153955282948424998730604910270892492501796275048507682812799058073)) else (if k<1280 then (if k<1248 then 246845952624393390554471804053171201499584570720386841667732925547043546008789420510518080975101750058644483633966832174876771502396108855154908 else 7681326752239373219451640552759932428935186826202334683763957355181457477837648090335128082509816747258237966407090518702175592881284186112) else (if k<1312 then 885807517936863252780062820723450401892178497679171988623893303591631372032074134418583146895666443471467212782201171993107974823993944041324544 else 5223055978058697176657118885971728408066743382615278267756429986362299103214836782009995044912)))) else (if k<1568 then (if k<1440 then (if k<1376 then 52685245236777192213376609279995961376918779061121538853198902146617274533345204385924106617645835986299293549722303260297656969390728086028288 else (if k<1408 then 169121047301633783563335698980896847300849932581117086087555153229449150235886044489469292433423067767956631309975075308335963190312103650296907 else 229360861007805888784168441968602379739118017324850002470886491935126366715038617171319262185828398652419176330723720303217270552143410)) else (if k<1504 then (if k<1472 then 7045570379135722585355948952617901221160176342250607476306496261822631461113780332163191657218596720106838666256279129567443025920 else 1125912544574364826468259031589181253841840585417421181155834245144487822341319645999667885241567280091056614296199038238640960489931167718113280) else (if k<1536 then 259229980053451498812657319428368773540470106212891166001587538223902919086066861242886814088187597053233698731698210841993208344156514251964416 else 128167438402669345774757419903807460748974885021876252941775470080554970738775472847717285855904519981652433463098829711083747))) else (if k<1664 then (if k<1600 then 140810255200324688744567170159710369834292432163764665289046856957879693044166627113533444318493606909579966671358902648528765746970657 else (if k<1632 then 54721937666099253593624158465599388311047654859243998053642328284289605548957364916966466891141863213735119337833731721752403014630168804196352 else 7588381718001288912078491934383875155908531457744419848204147500930319287949049911606106577687067812852200758608810975859356566546537941077)) else (if k<1728 then (if k<1696 then 248864520454181194104458422053176448344797752177784160914454360695282401806740346789096488492801757593216936027681328996584341153135634197512192 else 1093981673031635935543212317845939716744200842480908147335472269065454127707948915113609760406421655283088473592442506671462491649086760020869120) else (if k<1760 then 161289624067505470245258790607056095661409241818513215059126276931775694469811219337900782725230821130610140055963066429547373326858454812661001 else 437350009623813402868790885779005131077547005137484533436581593)))))) else (if k<2688 then (if k<2240 then (if k<2016 then (if k<1888 then (if k<1824 then 645346822504899028789659985297139529780980649394266804663929524033422391767472006327858026059027056714451737122615679079279999220717992213584403 else (if k<1856 then 1146637942415644936517525179481338904303395036142740438215883433988171364103575487550919182892112446841466121419978796839213219 else 845912203884075898835139403598039016162786611234597562712973305113207932311577505101959648715696121198856542812178804934119743825513927281194622)) else (if k<1952 then (if k<1920 then 661162170290147700212486767649662137832602258156829875857023923971718840153536931361763286689074938700739897253160125401099570427425609796264622 else 1333707749805279171037260540741047760236592198876618178679496747330480928792208474386401123937391264478840545823134101989908527572308590677100836) else (if k<1984 then 735304038165910396468928947110747421877305369940429594102612838352808018844386442505009205556878751782661145205200037482131968889278864781619954 else 171696404992569210828241152729212853785780725282279981693469829430531901848256120101640533795983238900081941998611193054031918759640910648049664))) else (if k<2112 then (if k<2048 then 1025785570701609735322700715622138441140269600746892790764334426905522856816183561755950009751873424920155814721101890728665751065409666512324363 else (if k<2080 then 346423943122302896867762767681538092822377778853439363952626233664732451898730346183676090768663308538521371551729201254374135546654440929886208 else 942991996707804944244610917087805981273970611453830356790649429583102283142887162603871445145850250177687706882511419952225651576025571439284308)) else (if k<2176 then (if k<2144 then 1138680333894023844778666676494688589804880320088652426401267499370429064005057204557639307570186676054564594625412284801695899277980793080948442 else 504079812488574222973311656690470224533226004739522414013023414274867086998361485614494648563432930696162661522534038368714176515289642859570252) else (if k<2208 then 1685518662625757669463854030858678272920078390734081737409031020038232511945970647234996124911365595773161451049730271109271397357320114262381787 else 29216860651354940500005134578312095212705323912039607992659134921901415722942570458442691799949105885459068283326887225182628259099)))) else (if k<2464 then (if k<2336 then (if k<2272 then 510559175137582582426803451332627774628709067293400552540368126359972529242188127181393646046731374932579619461558107413861911132649231499231232 else (if k<2304 then 7460409480808013679684864240792688199107991876890603608809216598002841006904031188258717496971083144916172432066646978653331321300858509065 else 10574770785066990285751012446313671101175605977859127575541736197543112787481894119043622154037343232647416121894501257522279084129915875885056)) else (if k<2400 then (if k<2368 then 690999798338601636348016612865147201743748958105649179030628443079139764027297405416455439888898449559017508500928984243893752744949870779073055 else 17721764331646104110808240023210870579644333656293666917776699514736841771957533412546253610128942724225064886460742775455101507513120196664894) else (if k<2432 then 120705499459208882059713710810126457354240442398859758819413293177436091585874460596213996733691231149298214668483550760238570903278549900362423 else 608500894062959297971363780034736270343517621296739638307792887156427762028960744705776327734360866859382987191296618019704879819515028622122227))) else (if k<2560 then (if k<2496 then 7102432842313310575098294548071501058652372468583843926057135166363007596802727763874014501655042243195580629320731409805673922853 else (if k<2528 then 265615859334455063079579851963086657779970196986219890829277114692051358892508291107674473277567313582882057587856143780372521045094507506499584 else 638600931150674033492393128901611898344590943250442360985548450125520585742219446544477702033376988231435154478357075155100388)) else (if k<2624 then (if k<2592 then 1138010775248726593949072845910021437644933923677978538521180604010518960117447747129585488240403141864573071452332890721845285150706919649975932 else 148335633794481275030783754278805763909526098496005652609409033001113537415777438110034653259761212558579608107397008291756916642206754229824752) else (if k<2656 then 5146451378532597873983662198401957207294688622918304386545217217129764766992542197213100764246947480401038340529959054016501438523222674898944 else 943754153934319004717557847280860263295046152300024398936141303292901413328852979774871285762057376567744327435356295789492808181244528706651222))))) else (if k<3136 then (if k<2912 then (if k<2784 then (if k<2720 then 214482054910980836492796605879288293126942274602969682348732623800447775570655512538654166056374482469928587594799381406860226787593842353120478 else (if k<2752 then 211975609362441148746132588991671128402757871963608696705600366324104166683211013360033608708159682205492557706659687728663959721131763675037774 else 1198769613919446942374031711370729294506396002817475792806413797360274892269469460052563745910540860969940026808548820392292705102196329736275165)) else (if k<2848 then (if k<2816 then 4278318369212811267075479424517450475162184565720142015642803635728511211279419864004180999113664677419788806355543459950130308383 else 218362684074198195160462367673978609029448343017484569694592681612094448715496038489002959537600000316631418377177913189227367361426201450905600) else (if k<2880 then 31420791522784909355275680890098512337027153536024354267356667431140039405611664082033614500348847122766323154078559409602012333597600712990 else 77455269349881404554578476311182019238681156236218025015522612535288608052736249898855543220363746383187165910285389761537623388547232657571840))) else (if k<3008 then (if k<2944 then 442261934370369374785750287264440824285094649002251010432146430632598318 else (if k<2976 then 21006820922311642168213024180934246424198091804249666518096506065402699302781660929826865829107248205274505097032862865040697458688 else 1506868580845632473382505347294769825088673363158710514890026768347193171573774747898975071341449264575217183994464547614729717921087488)) else (if k<3072 then (if k<3040 then 746352408481358384543152619737246611284219072421068250287326350164352567447113657848836204204038691922736834251199454542942127755431296341377024 else 23342774619992166257053154606150462254543214977487017660444655570227869571181364746701239027157870648033759430565578237509382769487117000319168) else (if k<3104 then 1573163873637938834131036470073980341850481224299276851111399719699213631716162927948937245890353810600997324001849599246139672871628766432133407 else 641584537301925284888227264297004342503987172653525241769664035291353615451530875069554084501318037976689222833742541932753883573256617594142898)))) else (if k<3360 then (if k<3232 then (if k<3168 then 76121497031161246040171142064903102232524452238411053379481717577803574494786756873150290805307354303558310927442669896143855137264742564241486 else (if k<3200 then 752740271919526334542549363647892512183548269378687832832642329344559396496810407394995201349440406451331781786124013411676817790524525924031270 else 639923070828142401590664147599578715027169518944502245134446566349668642708969738786164772065750412032138601793153452609347340)) else (if k<3296 then (if k<3264 then 907734215194566555146425430056976972960607208606751704727900706403627252334457252224640661005085807156310378286163218627758436239106408083463815 else 18551907404711761721775328484220191796684042794103635351649047216460) else (if k<3328 then 894930537656039070310146826750672271268097198295139515058658990906351756756704741982150711301389195691193104184892676758994944 else 29346746000978892816447628296361900299253186901838409850507028398296234128433965703112727657900612916435731994783690089798575498360))) else (if k<3456 then (if k<3392 then 1091424268117881692322688029953753372484713415198465205533035327144536961838552243753179295804755248165422148425450619491240116849629590827565056 else (if k<3424 then 320015545536630152546166124840900769265874636546516220829963262046878640561946489849499191425447196633643634978147012769727000761238920724944070 else 992439037762266219901094328496320712547744257689144304133675804420222944878516710824874892782478992830537225898049146743602048773524476864431399)) else (if k<3520 then (if k<3488 then 1080560494637534403100206100929313254425844634297255648341312226183817498437199371514852163687909776685246456853468724368095575460737636319766213 else 174447338561519527531791014866398696906191329016497133389079066226161747325563755863498334683564699883318975666224749530511170651270034650835500) else (if k<3552 then 171999948565051209116242421053865229559456747593998043692320360367247106671566301978656785768335010827902440839415975252777764386978677021681446 else 1037184950784002912080454797884156226259205425890046520995944680495222915458972518052064111357390928125762986329729374124763935203021555831088726))))))) else (if k<5376 then (if k<4480 then (if k<4032 then (if k<3808 then (if k<3680 then (if k<3616 then 324320658055560764011686936378098538126812724822259177942161426578357447870788419010904325740527360798078883594470633290225269222391412592321739 else (if k<3648 then 1299887920584746065612015353342580783772455507430997225930291086772866181022640525168369569187073851748761402516834248217014074196245445970171086 else 12898937127379532819216126)) else (if k<3744 then (if k<3712 then 0 else 0) else (if k<3776 then 0 else 0))) else (if k<3904 then (if k<3840 then 0 else (if k<3872 then 0 else 0)) else (if k<3968 then (if k<3936 then 0 else 0) else (if k<4000 then 0 else 0)))) else (if k<4256 then (if k<4128 then (if k<4064 then 5986290136728403694251534226979768659704175490802153635540193988214095479324036358794879934687717009903990977762607961159768561156532207616 else (if k<4096 then 10765307195608737858467202125774945207332403865248795161963719033717027808996979438307741904154704857527978378700376427551799245618438373113856 else 691284123065610366827665214502053939753542729127398893393470950483909105351902637978207240989908639338926443488748078431419246913861524826325540)) else (if k<4192 then (if k<4160 then 17910817991190288645467681345323445115501595370376512921272742392103586477062902363097364467835251699528096334392516851847489502376457077268056 else 120991309799674991449519607792814781446272822087228014682207238872825492912790323852257226385045830694748441223709219179335223222793548590187196) else (if k<4224 then 608783762250589176822597425583229625666669366528143583554148362212005339367992251033763727483800278140525794413864281576796812415475521129553142 else 7186286635111373185153629484750107776682143613330514534460945385710498950095840490117987596268733929819583560326141320452960682280))) else (if k<4352 then (if k<4288 then 267329227537882271375497408093797045408481872688728068944105370766509865838949347010131797723318196582436994497686686813530146084454532460576768 else (if k<4320 then 639262002250296420208672326523055853180068644976871368340578153355913318083876611180997518579097801399989596504884607918547702 else 1139154077935822832322018869583096325995607163558014204323681740260224288501503265564831710444864341393794720270903183745142379267639870713208450)) else (if k<4416 then (if k<4384 then 758244922756807126745870306078175913241390682404274053477138456628857419823029205092525981086806983589207650925845546794237497641933301632773368 else 690037342606721388524036067241288802671738527586632073991198463543474511890798561640370603435281079204246325763908938146441687727123225) else (if k<4448 then 946707558426782609912455178377662973077821322697910696344360519717254586752078721888749576972717086223667870187885670857186276393428118753247232 else 731290973958824711058832314908630095356487758991916135869094138486829980386665729))))) else (if k<4928 then (if k<4704 then (if k<4576 then (if k<4512 then 297070956919767608800487058968220813416191588197956767402768048865079641856016384 else (if k<4544 then 13627142840205294106188066275558477274347305639169704918742914488219434913919306691565792049014230685354539190229617220204718378073439862784 else 1032737373120312867466885019533908522723881533232857695308865285504408560292443619984330700292046477976122288461124952760513288762620109022822400)) else (if k<4640 then (if k<4608 then 498538518182482524011852010335198995364774659599255481699570921807080301096231120672113614262803071301615063288204937304341691050734809230868480 else 407283864014780929619673993590400245326363567615137373973446169634985919257784209269410635777595011213213415932870576838653590447497483480043675) else (if k<4672 then 32124828586721972140508421925656622977072788536189536190168528938438244626540640733828204527260552710130007447073613317631274323655 else 709665581124343316903109583136620312384283138872760787451253903072984161256019630003162804451539379755213297303256391933507661201203161538297856))) else (if k<4800 then (if k<4736 then 456058409009922587360511017198620096244640150520656628234882557678472309611899861615322043951916468276501114169097604892303283959748970836109591 else (if k<4768 then 1686748234713142276264932014969320928136876313392396867832436167678226332442984451310647627466309379214206782255460336432273780060446427687423734 else 414628053554897874951015129592175764325452233079327673304404053794806039071936686774611601073788768120733499745041172976467152768901937)) else (if k<4864 then (if k<4832 then 322016206921663308525257473788375084780918352006135116007199638495342060716700552174371205743199760308448525120556184387160886307466252168200192 else 127490446507940589269561595532849452148988235262929472757635929621623832103492851435158259019806301543946539036078301803909057620940701780711740) else (if k<4896 then 468846840331445725068471180922086799842061383722575998503431272677379371896597282184816768635527671359309816180200585109223733361116636698713398 else 18104446518190419883836)))) else (if k<5152 then (if k<5024 then (if k<4960 then 27806518243082686532934568100877044842730130910437433652014615042172269599195977507933554963656196885449789720878922685896099364975266496512 else (if k<4992 then 4675120812450982664101462894322497598379253632865439152620132448359767834530361612943725703922691482650585680698538419074179596498437013516 else 17148657812248812442465222597282518152722566344278044875160005024907639247605652023858094916089279133562945588633385394322066834867124139196416)) else (if k<5088 then (if k<5056 then 144714206580831653057786381550591000640361962825384524660329441118359982144861777123623933222693661779723558723102679894705626657325748 else 109177363240421359166367449234342190997625670569219182873660485506507385670714976688691524481215769188787276925667957491542886246476171941249024) else (if k<5120 then 726766630699731655861070087176420549613221477566306490459785496876751416076120062229844088955871698179756535681534951193380007 else 103842621149314456923146621745312987668023063365464522781789658086547587034002032185325423384939865119873883473536436892856940866721992603802757))) else (if k<5248 then (if k<5184 then 1048068578760061756165805529917430168865148636224496181067673580673364430929811492877819240611659053846371810863634281305346849873687139321907807 else (if k<5216 then 737304722810540838074856480657085802644961196920827675509803575153636116227179146964920438450149025835351762773571302553232105276294356612122365 else 369860180511490583537518532285615896974792965690381544468779388572874240910846868655666590067716630393733408023535055315686632461691888158638080)) else (if k<5312 then (if k<5280 then 1102277841894614406901642898016372423896387887314444162229826585740477019106307777047735155667580971960699224057046194561492221304155385105593131 else 594860111447117093685934602540188135607389325132693678674711859168584028320354858706950433134568133096805285216315835785506008832641183083923787) else (if k<5344 then 29384654751417151482507365090516043840480844392608626695504932911513141239523954102882101616986055533596804776664529263820725689444 else 843254591228857936585878083873300453236913927093718916617328751158613184146592124031396867423535104)))))) else (if k<6272 then (if k<5824 then (if k<5600 then (if k<5472 then (if k<5408 then 616005145658107573204894653399090947895366144071523373103489579552642646715784348229664391192568602078719370735636229972565888819633241571983360 else (if k<5440 then 324892310898751655689619013466085339351191460993884959764138407859418469602501856877230364800509410880059949398779267875256598067463582565082438 else 27218974732608993887038232916956749012958779373713312479906964462528392405537817498836)) else (if k<5536 then (if k<5504 then 1324552791364670845221399302117774065811049133516748741318304716318154442033258077446704272805751830597213867829552329149729392574877111362256896 else 1569302697574135484925381355398468693488937627394851069953875613938519526366490524087014232257290582461162580903500837076659597519107980502499328) else (if k<5568 then 1229930873165921840112809385350319332487066905869964613955844588785910645401560965417864653087210220928436492791663342699692632 else 110130045293130097029948284154024630876927051080697855140252114227688768203903734654582630143003348998730516066057036761163918948881280879409265))) else (if k<5696 then (if k<5632 then 1597812062877281953904194326966409763900834047873566464718130926148559374239706089759113857558759719073714018608818219860091893925053621 else (if k<5664 then 124364383474545148077671434850835985825313144820937719360958789122783547904931702216837800766374459356220125636164505640256580754327964387115008 else 19153758727414131347148020210767579692780295663593808961832812876878533948392613520139645666828435178378018920587061478901322031611836103374103)) else (if k<5760 then (if k<5728 then 1393228404276522703634096548352051381534476668266718447016377806178678428055361737471558199582555906007949270103053130026479097791235527347537589 else 40381532509838751871816820627128607348561757184374514890671066494608320937533813678968968197996333598604981049563657147967295897026254322472) else (if k<5792 then 24486024976039428322199154603643835773158984394670311472563131865994997387911576976059041884493165519521322945235545022716854533943309600030720 else 1292546023692060476859811204738543124728580525808354102635090622795069432043797311573267005360473328226969236721017791799617456374160045545161014)))) else (if k<6048 then (if k<5920 then (if k<5856 then 1633993592333614282141593076914809414656987233988387669920883579145390886688300198710030919655380615873117602705963847302414338322922635381048636 else (if k<5888 then 477158930812021509078160188 else 1496491837159066308716673719748960188452572840954645027851872503956782346270744998479080962383603813615848286215959679235846112627513307015675904)) else (if k<5984 then (if k<5952 then 33915481924857846222765441470785606209152395182176292000627356794234658390767047877195583565765667570909789601492862823940513261484784399581184 else 912021429772303878547043694674615203734559376004488769469985031226099218401952356128283652995096860666441753764029166809826849341854631683403879) else (if k<6016 then 22538454446419057476134445947304938508086759821064057098590517680366305105572838884536392651580953356134555534521152972203664067127761311756 else 17339200037500354380036508932321893101359056158428840199243653675701382026779552326376274694302694531624644828126416628750550877446050446049280))) else (if k<6144 then (if k<6080 then 689859886328392527368210622306869615438343137562686796816311145764311091647431841722631789790912446249197599233155419638302293575664310 else (if k<6112 then 694505216424669902550432423792667899019753243551047228222332187290974865653689288837670718187622002469084474310413194879024865030480471982604288 else 726601361663923391183362616829016723068147037595897551506467196624543699354980731884431045452451876791631042305733215125576871)) else (if k<6208 then (if k<6176 then 689188337121962566927318102605804026897373549057470950953318758007660022853391819424050418437152640493224779713309258152312382745643380840733827 else 1633396426129794592571294821152232396885207171635849110742675976938040618564846727404274612325584972215329615216342796986528703115944167680778847) else (if k<6240 then 737114180585111850692397225448251882163128800512018186637388536010167957829284819426449691985576351118615461277456636853213091500239578325032701 else 369973312050395425906379630269727299500748695976084695529442599910899736499644101150340523941290062901509984755007954329603849498754813513433088))))) else (if k<6720 then (if k<6496 then (if k<6368 then (if k<6304 then 1687605689264347243307132189251174647219518039720192593317409888836896461696125855603525528986742826975863838094419711248911054666669586889421610 else (if k<6336 then 594669580851373860493080203776081864013909601693135247408483739436750319622530809319787438869113217679824743232878442094290412139484241783431499 else 46021180622620043643492956381175423825657363854894966593342643525897522608217284868389639523728192260705319175185468505930616347746)) else (if k<6432 then (if k<6400 then 843187844052977286056185138761166581467407075399013178765547021321044848440878655215428548380000256 else 615814615607421299744609986184716189786465969701572084921638786164758196760203026891312698290337780629888869332197299846186397169889567664242688) else (if k<6464 then 324987582011199983921119303494993969882897121378956389283728747670313614928440461827135310306096856834139123222158642385884680822025882079673670 else 215497669670105843321914698061541151004450174543116710368315918992004074126091786566496232420671702972225317777972211762240815576235647583818965))) else (if k<6592 then (if k<6528 then 1385998559935030004372824589758926964831723450420256334968671079352847916492198663918587351334206913253155078048103328392051223804581925408113926 else (if k<6560 then 700995580374008543217722399068831099319893363234094766721775320304578811564602421210723588 else 983194807148036559843297981452611339956997968395704483048481723504210593028643483320938805051101377762197549271495399814890462229206413002932224)) else (if k<6656 then (if k<6624 then 883422862295044737572845374857952420921793163685368526533379043793770709888697004428959915518388480649636240992523313450312167098558199665535568 else 31986819684181927126687475730197128458549898473241504233139000331819647889692893119566260407157709496814238128607448714696075290713) else (if k<6688 then 472913391698253811760906874856879459203983132688757348653290351025512822270339585110514611554132422027348902158745398232547328 else 34496679486019513052463621015761612573825376692822616859795018339521441304631001918904584356858403190467254631456337466804160030050375897221)))) else (if k<6944 then (if k<6816 then (if k<6752 then 997681944379315181521617595313464160967305613156160718565479875582822873207384924188447799263663786959167934329185089078328767426791528483258368 else (if k<6784 then 451666561189212621123673648776739623618733583327476386095756816860313687290013449866141871604505792374358622304400793040050001489132441368858906 else 223636882875497659301506757723365175348757521692103041050684827645372389708271784702977107874112348885221185117516026981030337003017585284549834)) else (if k<6880 then (if k<6848 then 1030644470136186103438862692532734715908026411522419066290544286506677284472440755742958914699165599232082133144684668487233368975540208843176227 else 361457113021631230870755898940483589033377534002921022868051178421552874266423870452156518011355700154058256297072583924098615904945108972208128) else (if k<6912 then 1385808017709157360053941946399370631605001178935289354918298719022432846980928218518345473504196700803426529302674669255833104828775598185483522 else 1007396673430280632618559053260681462215926470820161504657228558516438675677089754733987875051673359196196974628915858557607408524247129105839362))) else (if k<7040 then (if k<6976 then 19440971556307898697076914957056 else (if k<7008 then 618672742769658555089390707545909772159643205691938233263810753908903682477780107521769587971715516578638873896255168404820715686978774783492096 else 27804156469182770627083593437419342764253960672499993320495866739588441181008464114810317529525272656671869064279134253518826656627502884191)) else (if k<7104 then (if k<7072 then 34201286541186200391372686985018368142346238327545360814596176043815991830405999009980810380694304144341598873066782461168624935639322985762149 else 1204666457043843578137253422240119951016274598989384923696172629747091899441724087374107738360755367765839927174416121448255243076953657322966374) else (if k<7136 then 45681481634927870865309181501663382988691765023772496757823557812598357903502816336027189099381614683653722224480571425746829282871040255331 else 444941956296186215))))))))) >>> (15*(k%32)))%32768
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨(if (c/512)<18 then (if (c/512)<9 then (if (c/512)<4 then (if (c/512)<2 then (if (c/512)<1 then a0 else a1) else (if (c/512)<3 then a2 else a3)) else (if (c/512)<6 then (if (c/512)<5 then a4 else a5) else (if (c/512)<7 then a6 else (if (c/512)<8 then a7 else a8)))) else (if (c/512)<13 then (if (c/512)<11 then (if (c/512)<10 then a9 else a10) else (if (c/512)<12 then a11 else a12)) else (if (c/512)<15 then (if (c/512)<14 then a13 else a14) else (if (c/512)<16 then a15 else (if (c/512)<17 then a16 else a17))))) else (if (c/512)<27 then (if (c/512)<22 then (if (c/512)<20 then (if (c/512)<19 then a18 else a19) else (if (c/512)<21 then a20 else a21)) else (if (c/512)<24 then (if (c/512)<23 then a22 else a23) else (if (c/512)<25 then a24 else (if (c/512)<26 then a25 else a26)))) else (if (c/512)<31 then (if (c/512)<29 then (if (c/512)<28 then a27 else a28) else (if (c/512)<30 then a29 else a30)) else (if (c/512)<33 then (if (c/512)<32 then a31 else a32) else (if (c/512)<34 then a33 else (if (c/512)<35 then a34 else a35)))))),(if (c%512)<180 then (if (c%512)<90 then (if (c%512)<45 then (if (c%512)<22 then (if (c%512)<11 then (if (c%512)<5 then (if (c%512)<2 then (if (c%512)<1 then p0 else p1) else (if (c%512)<3 then p2 else (if (c%512)<4 then p3 else p4))) else (if (c%512)<8 then (if (c%512)<6 then p5 else (if (c%512)<7 then p6 else p7)) else (if (c%512)<9 then p8 else (if (c%512)<10 then p9 else p10)))) else (if (c%512)<16 then (if (c%512)<13 then (if (c%512)<12 then p11 else p12) else (if (c%512)<14 then p13 else (if (c%512)<15 then p14 else p15))) else (if (c%512)<19 then (if (c%512)<17 then p16 else (if (c%512)<18 then p17 else p18)) else (if (c%512)<20 then p19 else (if (c%512)<21 then p20 else p21))))) else (if (c%512)<33 then (if (c%512)<27 then (if (c%512)<24 then (if (c%512)<23 then p22 else p23) else (if (c%512)<25 then p24 else (if (c%512)<26 then p25 else p26))) else (if (c%512)<30 then (if (c%512)<28 then p27 else (if (c%512)<29 then p28 else p29)) else (if (c%512)<31 then p30 else (if (c%512)<32 then p31 else p32)))) else (if (c%512)<39 then (if (c%512)<36 then (if (c%512)<34 then p33 else (if (c%512)<35 then p34 else p35)) else (if (c%512)<37 then p36 else (if (c%512)<38 then p37 else p38))) else (if (c%512)<42 then (if (c%512)<40 then p39 else (if (c%512)<41 then p40 else p41)) else (if (c%512)<43 then p42 else (if (c%512)<44 then p43 else p44)))))) else (if (c%512)<67 then (if (c%512)<56 then (if (c%512)<50 then (if (c%512)<47 then (if (c%512)<46 then p45 else p46) else (if (c%512)<48 then p47 else (if (c%512)<49 then p48 else p49))) else (if (c%512)<53 then (if (c%512)<51 then p50 else (if (c%512)<52 then p51 else p52)) else (if (c%512)<54 then p53 else (if (c%512)<55 then p54 else p55)))) else (if (c%512)<61 then (if (c%512)<58 then (if (c%512)<57 then p56 else p57) else (if (c%512)<59 then p58 else (if (c%512)<60 then p59 else p60))) else (if (c%512)<64 then (if (c%512)<62 then p61 else (if (c%512)<63 then p62 else p63)) else (if (c%512)<65 then p64 else (if (c%512)<66 then p65 else p66))))) else (if (c%512)<78 then (if (c%512)<72 then (if (c%512)<69 then (if (c%512)<68 then p67 else p68) else (if (c%512)<70 then p69 else (if (c%512)<71 then p70 else p71))) else (if (c%512)<75 then (if (c%512)<73 then p72 else (if (c%512)<74 then p73 else p74)) else (if (c%512)<76 then p75 else (if (c%512)<77 then p76 else p77)))) else (if (c%512)<84 then (if (c%512)<81 then (if (c%512)<79 then p78 else (if (c%512)<80 then p79 else p80)) else (if (c%512)<82 then p81 else (if (c%512)<83 then p82 else p83))) else (if (c%512)<87 then (if (c%512)<85 then p84 else (if (c%512)<86 then p85 else p86)) else (if (c%512)<88 then p87 else (if (c%512)<89 then p88 else p89))))))) else (if (c%512)<135 then (if (c%512)<112 then (if (c%512)<101 then (if (c%512)<95 then (if (c%512)<92 then (if (c%512)<91 then p90 else p91) else (if (c%512)<93 then p92 else (if (c%512)<94 then p93 else p94))) else (if (c%512)<98 then (if (c%512)<96 then p95 else (if (c%512)<97 then p96 else p97)) else (if (c%512)<99 then p98 else (if (c%512)<100 then p99 else p100)))) else (if (c%512)<106 then (if (c%512)<103 then (if (c%512)<102 then p101 else p102) else (if (c%512)<104 then p103 else (if (c%512)<105 then p104 else p105))) else (if (c%512)<109 then (if (c%512)<107 then p106 else (if (c%512)<108 then p107 else p108)) else (if (c%512)<110 then p109 else (if (c%512)<111 then p110 else p111))))) else (if (c%512)<123 then (if (c%512)<117 then (if (c%512)<114 then (if (c%512)<113 then p112 else p113) else (if (c%512)<115 then p114 else (if (c%512)<116 then p115 else p116))) else (if (c%512)<120 then (if (c%512)<118 then p117 else (if (c%512)<119 then p118 else p119)) else (if (c%512)<121 then p120 else (if (c%512)<122 then p121 else p122)))) else (if (c%512)<129 then (if (c%512)<126 then (if (c%512)<124 then p123 else (if (c%512)<125 then p124 else p125)) else (if (c%512)<127 then p126 else (if (c%512)<128 then p127 else p128))) else (if (c%512)<132 then (if (c%512)<130 then p129 else (if (c%512)<131 then p130 else p131)) else (if (c%512)<133 then p132 else (if (c%512)<134 then p133 else p134)))))) else (if (c%512)<157 then (if (c%512)<146 then (if (c%512)<140 then (if (c%512)<137 then (if (c%512)<136 then p135 else p136) else (if (c%512)<138 then p137 else (if (c%512)<139 then p138 else p139))) else (if (c%512)<143 then (if (c%512)<141 then p140 else (if (c%512)<142 then p141 else p142)) else (if (c%512)<144 then p143 else (if (c%512)<145 then p144 else p145)))) else (if (c%512)<151 then (if (c%512)<148 then (if (c%512)<147 then p146 else p147) else (if (c%512)<149 then p148 else (if (c%512)<150 then p149 else p150))) else (if (c%512)<154 then (if (c%512)<152 then p151 else (if (c%512)<153 then p152 else p153)) else (if (c%512)<155 then p154 else (if (c%512)<156 then p155 else p156))))) else (if (c%512)<168 then (if (c%512)<162 then (if (c%512)<159 then (if (c%512)<158 then p157 else p158) else (if (c%512)<160 then p159 else (if (c%512)<161 then p160 else p161))) else (if (c%512)<165 then (if (c%512)<163 then p162 else (if (c%512)<164 then p163 else p164)) else (if (c%512)<166 then p165 else (if (c%512)<167 then p166 else p167)))) else (if (c%512)<174 then (if (c%512)<171 then (if (c%512)<169 then p168 else (if (c%512)<170 then p169 else p170)) else (if (c%512)<172 then p171 else (if (c%512)<173 then p172 else p173))) else (if (c%512)<177 then (if (c%512)<175 then p174 else (if (c%512)<176 then p175 else p176)) else (if (c%512)<178 then p177 else (if (c%512)<179 then p178 else p179)))))))) else (if (c%512)<270 then (if (c%512)<225 then (if (c%512)<202 then (if (c%512)<191 then (if (c%512)<185 then (if (c%512)<182 then (if (c%512)<181 then p180 else p181) else (if (c%512)<183 then p182 else (if (c%512)<184 then p183 else p184))) else (if (c%512)<188 then (if (c%512)<186 then p185 else (if (c%512)<187 then p186 else p187)) else (if (c%512)<189 then p188 else (if (c%512)<190 then p189 else p190)))) else (if (c%512)<196 then (if (c%512)<193 then (if (c%512)<192 then p191 else p192) else (if (c%512)<194 then p193 else (if (c%512)<195 then p194 else p195))) else (if (c%512)<199 then (if (c%512)<197 then p196 else (if (c%512)<198 then p197 else p198)) else (if (c%512)<200 then p199 else (if (c%512)<201 then p200 else p201))))) else (if (c%512)<213 then (if (c%512)<207 then (if (c%512)<204 then (if (c%512)<203 then p202 else p203) else (if (c%512)<205 then p204 else (if (c%512)<206 then p205 else p206))) else (if (c%512)<210 then (if (c%512)<208 then p207 else (if (c%512)<209 then p208 else p209)) else (if (c%512)<211 then p210 else (if (c%512)<212 then p211 else p212)))) else (if (c%512)<219 then (if (c%512)<216 then (if (c%512)<214 then p213 else (if (c%512)<215 then p214 else p215)) else (if (c%512)<217 then p216 else (if (c%512)<218 then p217 else p218))) else (if (c%512)<222 then (if (c%512)<220 then p219 else (if (c%512)<221 then p220 else p221)) else (if (c%512)<223 then p222 else (if (c%512)<224 then p223 else p224)))))) else (if (c%512)<247 then (if (c%512)<236 then (if (c%512)<230 then (if (c%512)<227 then (if (c%512)<226 then p225 else p226) else (if (c%512)<228 then p227 else (if (c%512)<229 then p228 else p229))) else (if (c%512)<233 then (if (c%512)<231 then p230 else (if (c%512)<232 then p231 else p232)) else (if (c%512)<234 then p233 else (if (c%512)<235 then p234 else p235)))) else (if (c%512)<241 then (if (c%512)<238 then (if (c%512)<237 then p236 else p237) else (if (c%512)<239 then p238 else (if (c%512)<240 then p239 else p240))) else (if (c%512)<244 then (if (c%512)<242 then p241 else (if (c%512)<243 then p242 else p243)) else (if (c%512)<245 then p244 else (if (c%512)<246 then p245 else p246))))) else (if (c%512)<258 then (if (c%512)<252 then (if (c%512)<249 then (if (c%512)<248 then p247 else p248) else (if (c%512)<250 then p249 else (if (c%512)<251 then p250 else p251))) else (if (c%512)<255 then (if (c%512)<253 then p252 else (if (c%512)<254 then p253 else p254)) else (if (c%512)<256 then p255 else (if (c%512)<257 then p256 else p257)))) else (if (c%512)<264 then (if (c%512)<261 then (if (c%512)<259 then p258 else (if (c%512)<260 then p259 else p260)) else (if (c%512)<262 then p261 else (if (c%512)<263 then p262 else p263))) else (if (c%512)<267 then (if (c%512)<265 then p264 else (if (c%512)<266 then p265 else p266)) else (if (c%512)<268 then p267 else (if (c%512)<269 then p268 else p269))))))) else (if (c%512)<315 then (if (c%512)<292 then (if (c%512)<281 then (if (c%512)<275 then (if (c%512)<272 then (if (c%512)<271 then p270 else p271) else (if (c%512)<273 then p272 else (if (c%512)<274 then p273 else p274))) else (if (c%512)<278 then (if (c%512)<276 then p275 else (if (c%512)<277 then p276 else p277)) else (if (c%512)<279 then p278 else (if (c%512)<280 then p279 else p280)))) else (if (c%512)<286 then (if (c%512)<283 then (if (c%512)<282 then p281 else p282) else (if (c%512)<284 then p283 else (if (c%512)<285 then p284 else p285))) else (if (c%512)<289 then (if (c%512)<287 then p286 else (if (c%512)<288 then p287 else p288)) else (if (c%512)<290 then p289 else (if (c%512)<291 then p290 else p291))))) else (if (c%512)<303 then (if (c%512)<297 then (if (c%512)<294 then (if (c%512)<293 then p292 else p293) else (if (c%512)<295 then p294 else (if (c%512)<296 then p295 else p296))) else (if (c%512)<300 then (if (c%512)<298 then p297 else (if (c%512)<299 then p298 else p299)) else (if (c%512)<301 then p300 else (if (c%512)<302 then p301 else p302)))) else (if (c%512)<309 then (if (c%512)<306 then (if (c%512)<304 then p303 else (if (c%512)<305 then p304 else p305)) else (if (c%512)<307 then p306 else (if (c%512)<308 then p307 else p308))) else (if (c%512)<312 then (if (c%512)<310 then p309 else (if (c%512)<311 then p310 else p311)) else (if (c%512)<313 then p312 else (if (c%512)<314 then p313 else p314)))))) else (if (c%512)<338 then (if (c%512)<326 then (if (c%512)<320 then (if (c%512)<317 then (if (c%512)<316 then p315 else p316) else (if (c%512)<318 then p317 else (if (c%512)<319 then p318 else p319))) else (if (c%512)<323 then (if (c%512)<321 then p320 else (if (c%512)<322 then p321 else p322)) else (if (c%512)<324 then p323 else (if (c%512)<325 then p324 else p325)))) else (if (c%512)<332 then (if (c%512)<329 then (if (c%512)<327 then p326 else (if (c%512)<328 then p327 else p328)) else (if (c%512)<330 then p329 else (if (c%512)<331 then p330 else p331))) else (if (c%512)<335 then (if (c%512)<333 then p332 else (if (c%512)<334 then p333 else p334)) else (if (c%512)<336 then p335 else (if (c%512)<337 then p336 else p337))))) else (if (c%512)<349 then (if (c%512)<343 then (if (c%512)<340 then (if (c%512)<339 then p338 else p339) else (if (c%512)<341 then p340 else (if (c%512)<342 then p341 else p342))) else (if (c%512)<346 then (if (c%512)<344 then p343 else (if (c%512)<345 then p344 else p345)) else (if (c%512)<347 then p346 else (if (c%512)<348 then p347 else p348)))) else (if (c%512)<355 then (if (c%512)<352 then (if (c%512)<350 then p349 else (if (c%512)<351 then p350 else p351)) else (if (c%512)<353 then p352 else (if (c%512)<354 then p353 else p354))) else (if (c%512)<358 then (if (c%512)<356 then p355 else (if (c%512)<357 then p356 else p357)) else (if (c%512)<359 then p358 else (if (c%512)<360 then p359 else p360)))))))))⟩
def r:Finset (Sym2 (Fin 17)):={s(0,4),s(0,6),s(0,8),s(0,16),s(4,6),s(4,8),s(4,9),s(4,11),s(4,14),s(4,15),s(4,16),s(6,8),s(6,9),s(6,11),s(6,14),s(6,15),s(6,16),s(8,9),s(8,11),s(8,14),s(8,15),s(8,16),s(9,11),s(9,14),s(9,15),s(11,14),s(11,15),s(11,16),s(14,15),s(14,16),s(15,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 3).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 3).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_7
namespace N2_8
def s:Finset (Fin 17):={1,2,5,7,9,10,11,13,14}
def b:Finset (Sym2 (Fin 17)):={s(1,11),s(1,14),s(9,10),s(9,13),s(10,11),s(10,14),s(11,13),s(13,14)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (124,328,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,1,0,0,2,0,3,0,4,5,6,0,7,8,0,0]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(1,2),s(1,5),s(1,7),s(1,9),s(1,10),s(1,13),s(2,5),s(2,7),s(2,9),s(2,10),s(2,11),s(2,13),s(2,14),s(5,7),s(5,9),s(5,10),s(5,11),s(5,13),s(5,14),s(7,9),s(7,10),s(7,11),s(7,13),s(7,14),s(9,11),s(9,14),s(10,13),s(11,14)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_8
namespace N2_9
def s:Finset (Fin 17):={1,4,6,8,9,11,14,15,16}
def b:Finset (Sym2 (Fin 17)):={s(1,4),s(1,6),s(1,8),s(1,11),s(1,14),s(1,15),s(1,16),s(9,16)}
def a0:OrbitAction s b:=⟨(pe 0),by decide +kernel,by decide +kernel⟩
def mk (R:Finset (Sym2 (Fin 17)))(v:ℕ×ℕ×ℕ)(h:b∪R⊆s.sym2∧sparseFastSignature s (b∪R)=v∧AP 2 v):OrbitPoint s b (AP 2):=pointFromValue _ _ R _ v h
def p0:=mk ∅ (358,426,0) (by decide +kernel)
def idx:Fin 17→ℕ:=![0,0,0,0,1,0,2,0,3,4,0,5,0,0,6,7,8]
def e:Sym2 (Fin 17)→ℕ:=Sym2.lift ⟨fun i j=>let a:=min (idx i) (idx j);let b:=max (idx i) (idx j);a*(17-a)/2+b-a-1,by intro i j;simp only[min_comm,max_comm]⟩
def t (k:ℕ):ℕ:=((0) >>> (2*(k%32)))%4
def l (k:ℕ):OrbitWitness s b (AP 2):=let c:=t k;⟨a0,p0⟩
def r:Finset (Sym2 (Fin 17)):={s(1,9),s(4,6),s(4,8),s(4,9),s(4,11),s(4,14),s(4,15),s(4,16),s(6,8),s(6,9),s(6,11),s(6,14),s(6,15),s(6,16),s(8,9),s(8,11),s(8,14),s(8,15),s(8,16),s(9,11),s(9,14),s(9,15),s(11,14),s(11,15),s(11,16),s(14,15),s(14,16),s(15,16)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c:((r.powersetCard 0).filter fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra)=∅:=by decide +kernel
def f:∀F:Finset (Sym2 (Fin 17)),b⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩s.sym2→F.card=8→AP 2 (sparseSignature s (fromEdgeSet (F:Set (Sym2 (Fin 17))))) :=
 orbitCertificate_sound s b r 8 (AP 2) (extensionKey e) l (by decide +kernel) (by
  intro R hr;by_contra hn
  have hc: R∈(r.powersetCard 0).filter (fun R=>R.map (l (extensionKey e R)).action.perm.sym2Map≠(l (extensionKey e R)).point.extra):=mem_filter.mpr ⟨hr,hn⟩
  rw [c] at hc;exact notMem_empty _ hc)
def z:BasePoint (CH 2) 8 (AP 2):=⟨s,b,by decide +kernel,f⟩
end N2_9
def look0 (k:ℕ):BaseWitness (CH 0) 8 (AP 0):=(if k<91818 then (if k<54105 then (if k<35828 then (if k<29839 then (if k<23385 then (if k<13487 then (if k<13407 then ⟨(pe 0),N0_0.z⟩ else (if k<13471 then ⟨(pe 3175781391905),N0_0.z⟩ else ⟨(pe 211729103040),N0_0.z⟩)) else (if k<13659 then (if k<13599 then ⟨(pe 0),N0_3.z⟩ else ⟨(pe 3175898716385),N0_0.z⟩) else (if k<21851 then ⟨(pe 3175879409825),N0_3.z⟩ else ⟨(pe 2964160690385),N0_4.z⟩))) else (if k<29019 then (if k<25775 then ⟨(pe 1000204558675),N0_6.z⟩ else (if k<28326 then ⟨(pe 0),N0_4.z⟩ else ⟨(pe 3469285244898),N0_6.z⟩)) else (if k<29743 then (if k<29727 then ⟨(pe 4163900043425),N0_4.z⟩ else ⟨(pe 0),N0_2.z⟩) else (if k<29787 then ⟨(pe 524885969762),N0_4.z⟩ else ⟨(pe 3992897357639),N0_4.z⟩)))) else (if k<35511 then (if k<29870 then (if k<29863 then ⟨(pe 524896373762),N0_4.z⟩ else (if k<29867 then ⟨(pe 524449830000),N0_4.z⟩ else ⟨(pe 0),N0_6.z⟩)) else (if k<30027 then (if k<29979 then ⟨(pe 490097762),N0_6.z⟩ else ⟨(pe 3989956828199),N0_4.z⟩) else (if k<30041 then ⟨(pe 2964160689841),N0_6.z⟩ else ⟨(pe 2969590272839),N0_6.z⟩))) else (if k<35677 then (if k<35574 then ⟨(pe 514817484482),N0_1.z⟩ else (if k<35671 then ⟨(pe 98317740375664),N0_0.z⟩ else ⟨(pe 497175006119),N0_1.z⟩)) else (if k<35766 then (if k<35701 then ⟨(pe 89778813503762),N0_0.z⟩ else ⟨(pe 98324600262722),N0_0.z⟩) else (if k<35797 then ⟨(pe 98323916989744),N0_0.z⟩ else ⟨(pe 98324601747842),N0_0.z⟩))))) else (if k<45403 then (if k<39769 then (if k<37723 then (if k<36534 then ⟨(pe 89496367536682),N0_3.z⟩ else (if k<37215 then ⟨(pe 89475938241632),N0_0.z⟩ else ⟨(pe 0),N0_1.z⟩)) else (if k<39259 then (if k<38235 then ⟨(pe 89284802534147),N0_0.z⟩ else ⟨(pe 98169246200999),N0_0.z⟩) else (if k<39765 then ⟨(pe 91254180067907),N0_0.z⟩ else ⟨(pe 100147151309042),N0_0.z⟩))) else (if k<42663 then (if k<42159 then ⟨(pe 91269861449987),N0_3.z⟩ else (if k<42167 then ⟨(pe 68174288694722),N0_0.z⟩ else ⟨(pe 2975177310545),N0_1.z⟩)) else (if k<44199 then (if k<43702 then ⟨(pe 91897524312914),N0_0.z⟩ else ⟨(pe 93145731394112),N0_0.z⟩) else (if k<44710 then ⟨(pe 91968098700434),N0_0.z⟩ else ⟨(pe 93878074404434),N0_3.z⟩)))) else (if k<52084 then (if k<51894 then (if k<46111 then ⟨(pe 64579781477639),N0_0.z⟩ else (if k<46247 then ⟨(pe 3612290709073),N0_1.z⟩ else ⟨(pe 68698663032482),N0_0.z⟩)) else (if k<52053 then (if k<51956 then ⟨(pe 30496545671456),N0_2.z⟩ else ⟨(pe 32029395927362),N0_4.z⟩) else (if k<52057 then ⟨(pe 30151130518386),N0_2.z⟩ else ⟨(pe 31988623433987),N0_4.z⟩))) else (if k<52196 then (if k<52148 then ⟨(pe 32029494684304),N0_4.z⟩ else (if k<52180 then ⟨(pe 32022534681122),N0_4.z⟩ else ⟨(pe 32022633438064),N0_4.z⟩)) else (if k<52902 then (if k<52208 then ⟨(pe 39042597291600),N0_6.z⟩ else ⟨(pe 39042578732226),N0_6.z⟩) else (if k<53595 then ⟨(pe 31632774487634),N0_4.z⟩ else ⟨(pe 30003372937667),N0_2.z⟩)))))) else (if k<84968 then (if k<78879 then (if k<60582 then (if k<56152 then (if k<55641 then ⟨(pe 40889728791602),N0_4.z⟩ else (if k<56145 then ⟨(pe 39409659692882),N0_4.z⟩ else ⟨(pe 38890065217907),N0_4.z⟩)) else (if k<59046 then (if k<58535 then ⟨(pe 40889728791602),N0_6.z⟩ else ⟨(pe 8893050678738),N0_2.z⟩) else (if k<60070 then ⟨(pe 10875707429312),N0_4.z⟩ else ⟨(pe 34835046678434),N0_4.z⟩))) else (if k<72537 then (if k<61092 then ⟨(pe 10893368484512),N0_4.z⟩ else (if k<71003 then ⟨(pe 10875707432848),N0_6.z⟩ else ⟨(pe 299370350770385),N0_4.z⟩)) else (if k<77478 then (if k<74927 then ⟨(pe 297406394638675),N0_6.z⟩ else ⟨(pe 296406190080000),N0_4.z⟩) else (if k<78171 then ⟨(pe 299875475324898),N0_6.z⟩ else ⟨(pe 300570090123425),N0_4.z⟩)))) else (if k<79131 then (if k<78991 then (if k<78895 then ⟨(pe 296406190080000),N0_2.z⟩ else (if k<78939 then ⟨(pe 296931076049762),N0_4.z⟩ else ⟨(pe 300399087437639),N0_4.z⟩)) else (if k<79019 then (if k<79015 then ⟨(pe 296931086453762),N0_4.z⟩ else ⟨(pe 296930639910000),N0_4.z⟩) else (if k<79022 then ⟨(pe 296406190080000),N0_6.z⟩ else ⟨(pe 296406680177762),N0_6.z⟩))) else (if k<84825 then (if k<79179 then ⟨(pe 300396146908199),N0_4.z⟩ else (if k<79193 then ⟨(pe 299370350769841),N0_6.z⟩ else ⟨(pe 299375780352839),N0_6.z⟩)) else (if k<84952 then (if k<84856 then ⟨(pe 201550559398008),N0_1.z⟩ else ⟨(pe 312153963731917),N0_2.z⟩) else (if k<84964 then ⟨(pe 312152983552717),N0_2.z⟩ else ⟨(pe 125648282171387),N0_5.z⟩))))) else (if k<88913 then (if k<86873 then (if k<85732 then (if k<84976 then ⟨(pe 48723952987597),N0_5.z⟩ else (if k<85670 then ⟨(pe 7086599993709),N0_5.z⟩ else ⟨(pe 200503782132502),N0_1.z⟩)) else (if k<85984 then (if k<85924 then ⟨(pe 317660307141467),N0_2.z⟩ else ⟨(pe 318136674232667),N0_2.z⟩) else (if k<86363 then ⟨(pe 48722980921323),N0_5.z⟩ else ⟨(pe 122604940012195),N0_5.z⟩))) else (if k<87881 then (if k<87371 then ⟨(pe 119640702854995),N0_7.z⟩ else (if k<87385 then ⟨(pe 349474652556069),N0_1.z⟩ else ⟨(pe 122533221339719),N0_7.z⟩)) else (if k<88409 then (if k<87896 then ⟨(pe 317591191884702),N0_2.z⟩ else ⟨(pe 317578275739149),N0_2.z⟩) else (if k<88905 then ⟨(pe 119630920369555),N0_7.z⟩ else ⟨(pe 51535826102622),N0_5.z⟩)))) else (if k<89417 then (if k<88944 then (if k<88920 then ⟨(pe 207279469174265),N0_1.z⟩ else (if k<88936 then ⟨(pe 119563239008039),N0_8.z⟩ else ⟨(pe 170231887724435),N0_5.z⟩)) else (if k<89040 then (if k<89032 then ⟨(pe 317824594943469),N0_2.z⟩ else ⟨(pe 48707274507699),N0_5.z⟩) else (if k<89056 then ⟨(pe 231196357247469),N0_2.z⟩ else ⟨(pe 167270772887005),N0_5.z⟩))) else (if k<91303 then (if k<89432 then ⟨(pe 320061243468702),N0_2.z⟩ else (if k<89928 then ⟨(pe 317596115114829),N0_2.z⟩ else ⟨(pe 45744318108206),N0_5.z⟩)) else (if k<91310 then (if k<91307 then ⟨(pe 119075207836818),N0_5.z⟩ else ⟨(pe 346651837503146),N0_1.z⟩) else (if k<91814 then ⟨(pe 119075207779682),N0_7.z⟩ else ⟨(pe 122109097415778),N0_7.z⟩))))))) else (if k<97444 then (if k<95395 then (if k<94539 then (if k<93354 then (if k<92900 then (if k<91820 then ⟨(pe 346836378731606),N0_2.z⟩ else (if k<92838 then ⟨(pe 302335499346107),N0_2.z⟩ else ⟨(pe 230144401140502),N0_1.z⟩)) else (if k<93152 then (if k<93092 then ⟨(pe 303575132208827),N0_2.z⟩ else ⟨(pe 349756275216827),N0_2.z⟩) else (if k<93350 then ⟨(pe 163809768243099),N0_5.z⟩ else ⟨(pe 122091455675298),N0_7.z⟩))) else (if k<93860 then (if k<93356 then ⟨(pe 347824399365206),N0_2.z⟩ else (if k<93858 then ⟨(pe 302355299080187),N0_2.z⟩ else ⟨(pe 125266311081206),N0_5.z⟩)) else (if k<93920 then (if k<93864 then ⟨(pe 119077292945299),N0_8.z⟩ else ⟨(pe 169768380339846),N0_5.z⟩) else (if k<94112 then ⟨(pe 45238607439667),N0_5.z⟩ else ⟨(pe 45238625261651),N0_5.z⟩)))) else (if k<95278 then (if k<95064 then (if k<94553 then ⟨(pe 319834033548069),N0_1.z⟩ else (if k<95049 then ⟨(pe 121748126760359),N0_7.z⟩ else ⟨(pe 201525526500222),N0_2.z⟩)) else (if k<95259 then (if k<95247 then ⟨(pe 201485851291149),N0_2.z⟩ else ⟨(pe 0),N0_5.z⟩) else (if k<95275 then ⟨(pe 121526537961904),N0_5.z⟩ else ⟨(pe 0),N0_7.z⟩))) else (if k<95337 then (if k<95307 then ⟨(pe 224066706024010),N0_1.z⟩ else (if k<95321 then ⟨(pe 121526538703921),N0_7.z⟩ else ⟨(pe 182446238787701),N0_1.z⟩)) else (if k<95371 then (if k<95338 then ⟨(pe 186312458790942),N0_2.z⟩ else ⟨(pe 201496778578166),N0_2.z⟩) else (if k<95374 then ⟨(pe 118562486427840),N0_7.z⟩ else ⟨(pe 224225495054410),N0_1.z⟩))))) else (if k<95576 then (if k<95464 then (if k<95402 then (if k<95398 then ⟨(pe 191646984940586),N0_1.z⟩ else (if k<95401 then ⟨(pe 118563024849122),N0_7.z⟩ else ⟨(pe 124491152066142),N0_5.z⟩)) else (if k<95433 then (if k<95404 then ⟨(pe 121530593081521),N0_8.z⟩ else ⟨(pe 124490610339707),N0_5.z⟩) else (if k<95434 then ⟨(pe 302859686387742),N0_2.z⟩ else ⟨(pe 201496484638646),N0_2.z⟩))) else (if k<95529 then (if k<95499 then ⟨(pe 166270057678638),N0_5.z⟩ else (if k<95513 then ⟨(pe 121526656028401),N0_7.z⟩ else ⟨(pe 344763914307701),N0_1.z⟩)) else (if k<95561 then (if k<95530 then ⟨(pe 186311674761822),N0_2.z⟩ else ⟨(pe 201499719115766),N0_2.z⟩) else (if k<95562 then ⟨(pe 0),N0_8.z⟩ else ⟨(pe 139739877737846),N0_5.z⟩)))) else (if k<95908 then (if k<95626 then (if k<95592 then ⟨(pe 139734447165549),N0_5.z⟩ else (if k<95625 then ⟨(pe 163308019225030),N0_5.z⟩ else ⟨(pe 186307754045022),N0_2.z⟩)) else (if k<95688 then (if k<95656 then ⟨(pe 318603394558646),N0_2.z⟩ else ⟨(pe 166270075500622),N0_5.z⟩) else (if k<95906 then ⟨(pe 44748430266854),N0_5.z⟩ else ⟨(pe 347329408640726),N0_2.z⟩))) else (if k<96585 then (if k<95912 then ⟨(pe 186305512313147),N0_2.z⟩ else (if k<96072 then ⟨(pe 47708290506571),N0_5.z⟩ else ⟨(pe 44743445233549),N0_5.z⟩)) else (if k<97096 then (if k<96600 then ⟨(pe 200043495549822),N0_2.z⟩ else ⟨(pe 199033639082829),N0_2.z⟩) else (if k<97442 then ⟨(pe 164827590082142),N0_5.z⟩ else ⟨(pe 228766932608726),N0_2.z⟩)))))) else (if k<117585 then (if k<102747 then (if k<101209 then (if k<97952 then (if k<97448 then ⟨(pe 183837421201787),N0_2.z⟩ else (if k<97608 then ⟨(pe 47727911912555),N0_5.z⟩ else ⟨(pe 44761302316973),N0_5.z⟩)) else (if k<101108 then (if k<101046 then ⟨(pe 167780862067734),N0_5.z⟩ else ⟨(pe 149059021703456),N0_2.z⟩) else (if k<101205 then ⟨(pe 150591871959362),N0_4.z⟩ else ⟨(pe 148713606550386),N0_2.z⟩))) else (if k<101332 then (if k<101236 then ⟨(pe 150551099465987),N0_4.z⟩ else (if k<101300 then ⟨(pe 150591970716304),N0_4.z⟩ else ⟨(pe 150585010713122),N0_4.z⟩)) else (if k<101360 then (if k<101348 then ⟨(pe 150585109470064),N0_4.z⟩ else ⟨(pe 157605073323600),N0_6.z⟩) else (if k<102054 then ⟨(pe 157605054764226),N0_6.z⟩ else ⟨(pe 150195250519634),N0_4.z⟩)))) else (if k<109222 then (if k<105297 then (if k<103257 then ⟨(pe 157458035309635),N0_2.z⟩ else (if k<104793 then ⟨(pe 159452204823602),N0_4.z⟩ else ⟨(pe 157972135724882),N0_4.z⟩)) else (if k<107687 then (if k<105304 then ⟨(pe 157452541249907),N0_4.z⟩ else ⟨(pe 159452204823602),N0_6.z⟩) else (if k<108198 then ⟨(pe 127455526710738),N0_2.z⟩ else ⟨(pe 129438183461312),N0_4.z⟩))) else (if k<117414 then (if k<109734 then ⟨(pe 153397522710434),N0_4.z⟩ else (if k<110244 then ⟨(pe 129455844516512),N0_4.z⟩ else ⟨(pe 129438183464848),N0_6.z⟩)) else (if k<117476 then (if k<117428 then ⟨(pe 148706794936256),N0_5.z⟩ else ⟨(pe 157598984446384),N0_5.z⟩) else (if k<117488 then ⟨(pe 157598898194640),N0_7.z⟩ else ⟨(pe 50831339324558),N0_1.z⟩))))) else (if k<118688 then (if k<117680 then (if k<117604 then (if k<117588 then ⟨(pe 148713607178706),N0_5.z⟩ else (if k<117592 then ⟨(pe 157605765507842),N0_5.z⟩ else ⟨(pe 149060050891442),N0_7.z⟩)) else (if k<117616 then (if k<117608 then ⟨(pe 52991627548637),N0_1.z⟩ else ⟨(pe 145175565692435),N0_2.z⟩) else (if k<117668 then ⟨(pe 157605838907586),N0_7.z⟩ else ⟨(pe 157598917501200),N0_7.z⟩))) else (if k<117712 then (if k<117700 then ⟨(pe 50830261127472),N0_1.z⟩ else (if k<117704 then ⟨(pe 52991431512831),N0_1.z⟩ else ⟨(pe 145175369657139),N0_2.z⟩)) else (if k<118436 then (if k<117728 then ⟨(pe 157605840392706),N0_7.z⟩ else ⟨(pe 148713602726349),N0_8.z⟩) else (if k<118496 then ⟨(pe 148698900780688),N0_7.z⟩ else ⟨(pe 144728800009267),N0_2.z⟩)))) else (if k<121792 then (if k<121176 then (if k<119129 then ⟨(pe 142752464688851),N0_2.z⟩ else (if k<119640 then ⟨(pe 148565848969667),N0_5.z⟩ else ⟨(pe 46425395728553),N0_1.z⟩)) else (if k<121680 then (if k<121672 then ⟨(pe 328011276304553),N0_1.z⟩ else ⟨(pe 156463346188435),N0_5.z⟩) else (if k<121696 then ⟨(pe 159428388696722),N0_7.z⟩ else ⟨(pe 263293040367635),N0_2.z⟩))) else (if k<125664 then (if k<124580 then (if k<124070 then ⟨(pe 263292844332339),N0_2.z⟩ else ⟨(pe 151168025653874),N0_5.z⟩) else (if k<125604 then ⟨(pe 139185339674838),N0_1.z⟩ else ⟨(pe 152368693933168),N0_7.z⟩)) else (if k<126116 then (if k<125856 then ⟨(pe 204010038025267),N0_2.z⟩ else ⟨(pe 202033702704851),N0_2.z⟩) else (if k<126624 then ⟨(pe 257747815706838),N0_1.z⟩ else ⟨(pe 111771781510675),N0_5.z⟩))))))))
def look1 (k:ℕ):BaseWitness (CH 1) 8 (AP 1):=(if k<79840 then (if k<54950 then (if k<44206 then (if k<29649 then (if k<21719 then (if k<19287 then (if k<16038 then (if k<15316 then (if k<15193 then (if k<14308 then ⟨(pe 18288380317628),N1_28.z⟩ else ⟨(pe 18004935871766),N1_28.z⟩) else (if k<15224 then ⟨(pe 255547915416645),N1_17.z⟩ else ⟨(pe 333175260591362),N1_6.z⟩)) else (if k<15332 then (if k<15320 then ⟨(pe 252125189186312),N1_2.z⟩ else ⟨(pe 253181902834954),N1_15.z⟩) else (if k<15336 then ⟨(pe 255150940401505),N1_4.z⟩ else (if k<15344 then ⟨(pe 252531810753393),N1_4.z⟩ else ⟨(pe 252528577444751),N1_1.z⟩)))) else (if k<16352 then (if k<16104 then (if k<16100 then ⟨(pe 255513457270418),N1_17.z⟩ else ⟨(pe 256043712076566),N1_15.z⟩) else (if k<16292 then ⟨(pe 251958423628595),N1_2.z⟩ else ⟨(pe 155368421289261),N1_6.z⟩)) else (if k<17367 then (if k<17247 then ⟨(pe 254940983521010),N1_1.z⟩ else ⟨(pe 0),N1_13.z⟩) else (if k<17759 then ⟨(pe 237124953561504),N1_2.z⟩ else (if k<18783 then ⟨(pe 59281356426033),N1_0.z⟩ else ⟨(pe 61048971566758),N1_0.z⟩))))) else (if k<21341 then (if k<19414 then (if k<19293 then (if k<19291 then ⟨(pe 0),N1_21.z⟩ else ⟨(pe 61057791123235),N1_9.z⟩) else (if k<19413 then ⟨(pe 151662292476775),N1_14.z⟩ else ⟨(pe 151661391751580),N1_6.z⟩)) else (if k<20951 then (if k<20831 then ⟨(pe 63261756942993),N1_39.z⟩ else ⟨(pe 661620960004),N1_13.z⟩) else (if k<21207 then ⟨(pe 237786574750035),N1_2.z⟩ else (if k<21335 then ⟨(pe 267826233840495),N1_18.z⟩ else ⟨(pe 0),N1_23.z⟩)))) else (if k<21462 then (if k<21399 then (if k<21365 then ⟨(pe 5881076322),N1_23.z⟩ else ⟨(pe 0),N1_34.z⟩) else (if k<21447 then ⟨(pe 237124962459840),N1_17.z⟩ else (if k<21461 then ⟨(pe 237786672767955),N1_7.z⟩ else ⟨(pe 208543231518255),N1_26.z⟩))) else (if k<21492 then (if k<21477 then ⟨(pe 237760225522464),N1_7.z⟩ else ⟨(pe 237790548931155),N1_1.z⟩) else (if k<21679 then ⟨(pe 237761107683744),N1_1.z⟩ else (if k<21687 then ⟨(pe 237927729318504),N1_7.z⟩ else ⟨(pe 237931694588904),N1_1.z⟩)))))) else (if k<22421 then (if k<22167 then (if k<21853 then (if k<21791 then (if k<21735 then ⟨(pe 237772860529893),N1_2.z⟩ else ⟨(pe 269901468400429),N1_5.z⟩) else (if k<21847 then ⟨(pe 59775366787713),N1_9.z⟩ else ⟨(pe 329023944342179),N1_14.z⟩)) else (if k<21927 then (if k<21911 then ⟨(pe 661674912715),N1_21.z⟩ else ⟨(pe 329182422244242),N1_14.z⟩) else (if k<21959 then ⟨(pe 237927871892744),N1_1.z⟩ else (if k<21973 then ⟨(pe 0),N1_28.z⟩ else ⟨(pe 1969273253),N1_28.z⟩)))) else (if k<22245 then (if k<22198 then (if k<22183 then ⟨(pe 237127138160691),N1_17.z⟩ else ⟨(pe 237126138972018),N1_11.z⟩) else (if k<22215 then ⟨(pe 237762303375856),N1_7.z⟩ else (if k<22229 then ⟨(pe 980179207),N1_28.z⟩ else ⟨(pe 237772905083493),N1_8.z⟩))) else (if k<22295 then (if k<22246 then ⟨(pe 7596618722651),N1_13.z⟩ else ⟨(pe 237770242827376),N1_1.z⟩) else (if k<22357 then ⟨(pe 329023848564997),N1_14.z⟩ else (if k<22407 then ⟨(pe 351719273),N1_23.z⟩ else ⟨(pe 329185081370659),N1_14.z⟩))))) else (if k<23505 then (if k<22484 then (if k<22438 then (if k<22437 then ⟨(pe 151353897280643),N1_14.z⟩ else ⟨(pe 151337444273034),N1_14.z⟩) else (if k<22469 then ⟨(pe 237805333642491),N1_1.z⟩ else ⟨(pe 237787118305043),N1_10.z⟩)) else (if k<23381 then (if k<22500 then ⟨(pe 237810410697589),N1_1.z⟩ else ⟨(pe 243059280898854),N1_15.z⟩) else (if k<23385 then ⟨(pe 103315491998),N1_23.z⟩ else (if k<23493 then ⟨(pe 151821472088331),N1_14.z⟩ else ⟨(pe 269844318983809),N1_5.z⟩)))) else (if k<27604 then (if k<23524 then (if k<23508 then ⟨(pe 565074943631),N1_13.z⟩ else ⟨(pe 244636613875937),N1_4.z⟩) else (if k<24230 then ⟨(pe 243853664438179),N1_2.z⟩ else (if k<27481 then ⟨(pe 237779456431803),N1_7.z⟩ else ⟨(pe 327248190464552),N1_14.z⟩))) else (if k<29525 then (if k<27608 then ⟨(pe 80348893587190),N1_0.z⟩ else ⟨(pe 4705611762054),N1_13.z⟩) else (if k<29529 then ⟨(pe 1206214963874),N1_23.z⟩ else (if k<29637 then ⟨(pe 238331166529122),N1_17.z⟩ else ⟨(pe 256713862868014),N1_11.z⟩))))))) else (if k<36015 then (if k<31576 then (if k<30533 then (if k<30149 then (if k<29668 then (if k<29652 then ⟨(pe 256719476667567),N1_15.z⟩ else ⟨(pe 256704524433505),N1_11.z⟩) else (if k<29863 then ⟨(pe 244359853534894),N1_10.z⟩ else ⟨(pe 256618400167447),N1_1.z⟩)) else (if k<30374 then (if k<30373 then ⟨(pe 211689797571682),N1_29.z⟩ else ⟨(pe 240620037725728),N1_1.z⟩) else (if k<30405 then ⟨(pe 238162256203168),N1_11.z⟩ else (if k<30436 then ⟨(pe 244259192811554),N1_22.z⟩ else ⟨(pe 244297945630920),N1_10.z⟩)))) else (if k<30660 then (if k<30628 then (if k<30597 then ⟨(pe 988514921673),N1_21.z⟩ else ⟨(pe 75595102649826),N1_9.z⟩) else (if k<30657 then ⟨(pe 256640536236253),N1_4.z⟩ else ⟨(pe 256603772033775),N1_2.z⟩)) else (if k<31460 then (if k<30688 then ⟨(pe 244367500219180),N1_4.z⟩ else ⟨(pe 6953136075476),N1_28.z⟩) else (if k<31569 then ⟨(pe 327702404852523),N1_14.z⟩ else (if k<31572 then ⟨(pe 149336835159545),N1_14.z⟩ else ⟨(pe 149371729582859),N1_14.z⟩))))) else (if k<32704 then (if k<31688 then (if k<31681 then (if k<31652 then ⟨(pe 327181028900489),N1_14.z⟩ else ⟨(pe 62388177038741),N1_0.z⟩) else (if k<31684 then ⟨(pe 258050412834050),N1_1.z⟩ else ⟨(pe 253236649685153),N1_3.z⟩)) else (if k<31712 then (if k<31696 then ⟨(pe 244777269587329),N1_1.z⟩ else ⟨(pe 244777759680737),N1_10.z⟩) else (if k<32420 then ⟨(pe 243780968170611),N1_11.z⟩ else (if k<32480 then ⟨(pe 256615260622888),N1_1.z⟩ else ⟨(pe 6586569033721),N1_13.z⟩)))) else (if k<35291 then (if k<35067 then (if k<33983 then ⟨(pe 273999297614380),N1_5.z⟩ else ⟨(pe 0),N1_0.z⟩) else (if k<35167 then ⟨(pe 59785062234513),N1_28.z⟩ else (if k<35195 then ⟨(pe 180191292503208),N1_7.z⟩ else ⟨(pe 180175997975848),N1_1.z⟩))) else (if k<35675 then (if k<35578 then ⟨(pe 196125037826221),N1_5.z⟩ else ⟨(pe 257033668489950),N1_29.z⟩) else (if k<35903 then ⟨(pe 177914529818994),N1_1.z⟩ else (if k<35963 then ⟨(pe 0),N1_9.z⟩ else ⟨(pe 314775729839205),N1_14.z⟩)))))) else (if k<43498 then (if k<42219 then (if k<36075 then (if k<36030 then (if k<36027 then ⟨(pe 59300854566675),N1_13.z⟩ else ⟨(pe 314776594921994),N1_14.z⟩) else (if k<36059 then ⟨(pe 59292154393062),N1_21.z⟩ else ⟨(pe 177926095268622),N1_2.z⟩)) else (if k<36187 then (if k<36090 then ⟨(pe 177863719773567),N1_2.z⟩ else ⟨(pe 59777211263932),N1_28.z⟩) else (if k<38063 then ⟨(pe 180184680748968),N1_1.z⟩ else (if k<42159 then ⟨(pe 524457235355),N1_0.z⟩ else ⟨(pe 63270580326513),N1_13.z⟩)))) else (if k<43355 then (if k<43227 then (if k<43131 then ⟨(pe 182021541864961),N1_2.z⟩ else ⟨(pe 312466493763635),N1_14.z⟩) else (if k<43243 then ⟨(pe 63449951349483),N1_28.z⟩ else (if k<43258 then ⟨(pe 181037540023167),N1_7.z⟩ else ⟨(pe 181019495799935),N1_10.z⟩))) else (if k<43386 then (if k<43385 then ⟨(pe 217579675898432),N1_11.z⟩ else ⟨(pe 181909129083814),N1_1.z⟩) else (if k<43481 then ⟨(pe 312466612362486),N1_14.z⟩ else (if k<43482 then ⟨(pe 181908523154905),N1_1.z⟩ else ⟨(pe 99195577508239),N1_13.z⟩))))) else (if k<43866 then (if k<43738 then (if k<43642 then (if k<43512 then ⟨(pe 181037237058687),N1_1.z⟩ else ⟨(pe 183195298810070),N1_15.z⟩) else (if k<43706 then ⟨(pe 3176956874080),N1_9.z⟩ else ⟨(pe 63342134211924),N1_21.z⟩)) else (if k<43762 then (if k<43754 then ⟨(pe 181056184949796),N1_22.z⟩ else ⟨(pe 217636050402883),N1_11.z⟩) else (if k<43768 then ⟨(pe 183038531831794),N1_2.z⟩ else (if k<43865 then ⟨(pe 183000452235436),N1_4.z⟩ else ⟨(pe 180918720403910),N1_11.z⟩)))) else (if k<44091 then (if k<43992 then (if k<43896 then ⟨(pe 181073822157842),N1_1.z⟩ else ⟨(pe 182996141968516),N1_4.z⟩) else (if k<44008 then ⟨(pe 217724919280952),N1_10.z⟩ else (if k<44016 then ⟨(pe 216732725831793),N1_10.z⟩ else ⟨(pe 64575058239549),N1_28.z⟩))) else (if k<44139 then (if k<44123 then ⟨(pe 135486140860348),N1_14.z⟩ else ⟨(pe 180827448191465),N1_17.z⟩) else (if k<44154 then ⟨(pe 181833080120433),N1_17.z⟩ else (if k<44203 then ⟨(pe 134596546557859),N1_14.z⟩ else ⟨(pe 63270580326513),N1_23.z⟩)))))))) else (if k<51419 then (if k<48360 then (if k<46314 then (if k<44520 then (if k<44265 then (if k<44235 then (if k<44218 then ⟨(pe 63628345751938),N1_23.z⟩ else ⟨(pe 63342134211924),N1_23.z⟩) else (if k<44250 then ⟨(pe 196131376851152),N1_18.z⟩ else ⟨(pe 181878525321102),N1_8.z⟩)) else (if k<44280 then (if k<44266 then ⟨(pe 180915659137921),N1_7.z⟩ else ⟨(pe 196137947005712),N1_26.z⟩) else (if k<44377 then ⟨(pe 218439110951075),N1_1.z⟩ else (if k<44458 then ⟨(pe 218437645544665),N1_7.z⟩ else ⟨(pe 63268645078609),N1_34.z⟩)))) else (if k<44776 then (if k<44714 then (if k<44710 then ⟨(pe 180918635318401),N1_1.z⟩ else ⟨(pe 218606750546274),N1_17.z⟩) else (if k<44770 then ⟨(pe 99885586539615),N1_23.z⟩ else ⟨(pe 182171544482693),N1_15.z⟩)) else (if k<46251 then (if k<46247 then ⟨(pe 218439601025443),N1_11.z⟩ else ⟨(pe 1019249633210),N1_9.z⟩) else (if k<46254 then ⟨(pe 62776570009713),N1_21.z⟩ else (if k<46313 then ⟨(pe 311963942219797),N1_14.z⟩ else ⟨(pe 0),N1_39.z⟩))))) else (if k<47848 then (if k<47338 then (if k<46820 then (if k<46758 then ⟨(pe 315404024436481),N1_6.z⟩ else ⟨(pe 137701829543286),N1_14.z⟩) else (if k<46824 then ⟨(pe 90911457622827),N1_13.z⟩ else ⟨(pe 34991699063627),N1_0.z⟩)) else (if k<47592 then (if k<47449 then ⟨(pe 262940472137009),N1_5.z⟩ else ⟨(pe 178933857523910),N1_7.z⟩) else (if k<47842 then ⟨(pe 207867668926805),N1_2.z⟩ else (if k<47844 then ⟨(pe 216947997859887),N1_1.z⟩ else ⟨(pe 209553051650609),N1_1.z⟩)))) else (if k<48080 then (if k<47960 then (if k<47856 then ⟨(pe 207859163534193),N1_3.z⟩ else ⟨(pe 262183248728236),N1_5.z⟩) else (if k<47976 then ⟨(pe 208867939799000),N1_1.z⟩ else (if k<48072 then ⟨(pe 39138388858389),N1_0.z⟩ else ⟨(pe 136585076828108),N1_14.z⟩))) else (if k<48294 then (if k<48096 then ⟨(pe 70392562958174),N1_13.z⟩ else ⟨(pe 216547266242830),N1_11.z⟩) else (if k<48298 then ⟨(pe 312369736251653),N1_14.z⟩ else (if k<48354 then ⟨(pe 99947266486386),N1_23.z⟩ else ⟨(pe 62400602096066),N1_13.z⟩)))))) else (if k<50359 then (if k<49879 then (if k<48864 then (if k<48804 then (if k<48802 then ⟨(pe 209834853166801),N1_4.z⟩ else ⟨(pe 315217130107614),N1_14.z⟩) else (if k<48808 then ⟨(pe 138572130665421),N1_14.z⟩ else ⟨(pe 315402384292750),N1_14.z⟩)) else (if k<49503 then (if k<49375 then ⟨(pe 207608850438479),N1_10.z⟩ else ⟨(pe 296412179615149),N1_6.z⟩) else (if k<49623 then ⟨(pe 200436845624283),N1_10.z⟩ else (if k<49627 then ⟨(pe 100153508669182),N1_9.z⟩ else ⟨(pe 177849596654509),N1_5.z⟩)))) else (if k<50239 then (if k<50011 then (if k<50007 then ⟨(pe 118935043463166),N1_19.z⟩ else ⟨(pe 296457932980565),N1_14.z⟩) else (if k<50013 then ⟨(pe 200356739466210),N1_1.z⟩ else (if k<50133 then ⟨(pe 198592235093422),N1_15.z⟩ else ⟨(pe 278039816496992),N1_2.z⟩))) else (if k<50299 then (if k<50271 then ⟨(pe 277966079410727),N1_4.z⟩ else ⟨(pe 198945051339026),N1_11.z⟩) else (if k<50335 then ⟨(pe 277997813736754),N1_1.z⟩ else (if k<50351 then ⟨(pe 275657767394327),N1_11.z⟩ else ⟨(pe 277916100153127),N1_10.z⟩))))) else (if k<50519 then (if k<50391 then (if k<50366 then (if k<50363 then ⟨(pe 277694455018311),N1_3.z⟩ else ⟨(pe 118894773774579),N1_14.z⟩) else (if k<50383 then ⟨(pe 277688701095764),N1_2.z⟩ else ⟨(pe 118573588835679),N1_6.z⟩)) else (if k<50407 then (if k<50395 then ⟨(pe 277644911110488),N1_4.z⟩ else ⟨(pe 200406460584113),N1_4.z⟩) else (if k<50411 then ⟨(pe 237136109421279),N1_5.z⟩ else (if k<50463 then ⟨(pe 100073161910286),N1_9.z⟩ else ⟨(pe 200085078387458),N1_4.z⟩)))) else (if k<50855 then (if k<50525 then (if k<50523 then ⟨(pe 118896430345953),N1_14.z⟩ else ⟨(pe 277995853378354),N1_3.z⟩) else (if k<50583 then ⟨(pe 200118664334548),N1_2.z⟩ else (if k<50839 then ⟨(pe 277686907638471),N1_1.z⟩ else ⟨(pe 277640741026560),N1_7.z⟩))) else (if k<51295 then (if k<50870 then ⟨(pe 178203763924722),N1_5.z⟩ else ⟨(pe 62757061473393),N1_38.z⟩) else (if k<51323 then ⟨(pe 198895493179558),N1_1.z⟩ else (if k<51415 then ⟨(pe 276031682360334),N1_1.z⟩ else ⟨(pe 0),N1_20.z⟩))))))) else (if k<52569 then (if k<52177 then (if k<51803 then (if k<51547 then (if k<51487 then (if k<51450 then ⟨(pe 178692763716231),N1_27.z⟩ else ⟨(pe 198918548171135),N1_8.z⟩) else (if k<51543 then ⟨(pe 99699103765206),N1_0.z⟩ else ⟨(pe 98167007727225),N1_9.z⟩)) else (if k<51667 then (if k<51549 then ⟨(pe 298173921574435),N1_12.z⟩ else ⟨(pe 277542791081046),N1_1.z⟩) else (if k<51673 then ⟨(pe 394892677),N1_20.z⟩ else (if k<51674 then ⟨(pe 277761101638067),N1_7.z⟩ else ⟨(pe 1482719705080),N1_20.z⟩)))) else (if k<51954 then (if k<51923 then (if k<51894 then ⟨(pe 276013958972526),N1_7.z⟩ else ⟨(pe 63260090695473),N1_42.z⟩) else (if k<51926 then ⟨(pe 237672710982471),N1_25.z⟩ else (if k<51930 then ⟨(pe 63261863871633),N1_41.z⟩ else ⟨(pe 243600834567814),N1_25.z⟩))) else (if k<52053 then (if k<52051 then ⟨(pe 256072121808349),N1_43.z⟩ else ⟨(pe 99920690695794),N1_0.z⟩) else (if k<52057 then ⟨(pe 38886095485812),N1_13.z⟩ else (if k<52058 then ⟨(pe 277761101638067),N1_10.z⟩ else ⟨(pe 99699205791330),N1_0.z⟩))))) else (if k<52391 then (if k<52255 then (if k<52180 then (if k<52178 then ⟨(pe 277758161100467),N1_8.z⟩ else ⟨(pe 199101950126509),N1_40.z⟩) else (if k<52184 then ⟨(pe 2020200588469),N1_20.z⟩ else ⟨(pe 198899360443190),N1_8.z⟩)) else (if k<52315 then (if k<52283 then ⟨(pe 278006697594078),N1_1.z⟩ else ⟨(pe 297935054178676),N1_14.z⟩) else (if k<52375 then ⟨(pe 200124925984833),N1_11.z⟩ else (if k<52379 then ⟨(pe 277658384255917),N1_7.z⟩ else ⟨(pe 200191810239101),N1_17.z⟩)))) else (if k<52427 then (if k<52398 then (if k<52395 then ⟨(pe 277269644271070),N1_1.z⟩ else ⟨(pe 120449201356643),N1_14.z⟩) else (if k<52406 then ⟨(pe 277544486558215),N1_15.z⟩ else (if k<52410 then ⟨(pe 277659124017047),N1_2.z⟩ else ⟨(pe 198898406972758),N1_17.z⟩))) else (if k<52442 then (if k<52435 then ⟨(pe 296688519191294),N1_19.z⟩ else ⟨(pe 200094086196391),N1_8.z⟩) else (if k<52458 then ⟨(pe 243556286165734),N1_18.z⟩ else (if k<52507 then ⟨(pe 198708789822335),N1_2.z⟩ else ⟨(pe 297934461615796),N1_6.z⟩)))))) else (if k<54423 then (if k<54105 then (if k<53595 then (if k<53463 then (if k<52902 then ⟨(pe 179617628415154),N1_5.z⟩ else ⟨(pe 275753558998203),N1_2.z⟩) else (if k<53591 then ⟨(pe 119419251414046),N1_19.z⟩ else ⟨(pe 304150379342977),N1_14.z⟩)) else (if k<53717 then (if k<53597 then ⟨(pe 199395478353277),N1_1.z⟩ else ⟨(pe 199253856053426),N1_15.z⟩) else (if k<53973 then ⟨(pe 268936233101843),N1_2.z⟩ else (if k<54101 then ⟨(pe 177844515004335),N1_18.z⟩ else ⟨(pe 31970316406446),N1_23.z⟩)))) else (if k<54319 then (if k<54225 then (if k<54213 then ⟨(pe 269095339709422),N1_15.z⟩ else ⟨(pe 276558106561043),N1_7.z⟩) else (if k<54228 then ⟨(pe 269095262529966),N1_17.z⟩ else (if k<54303 then ⟨(pe 268935903176672),N1_7.z⟩ else ⟨(pe 194457300760589),N1_1.z⟩))) else (if k<54359 then (if k<54327 then ⟨(pe 21291219921371),N1_0.z⟩ else ⟨(pe 129772670326889),N1_6.z⟩) else (if k<54363 then ⟨(pe 268939609623069),N1_17.z⟩ else (if k<54415 then ⟨(pe 194179158915983),N1_7.z⟩ else ⟨(pe 268774999795355),N1_1.z⟩))))) else (if k<54499 then (if k<54454 then (if k<54443 then (if k<54439 then ⟨(pe 268801485000960),N1_11.z⟩ else ⟨(pe 129491292831770),N1_12.z⟩) else (if k<54446 then ⟨(pe 91210630514400),N1_9.z⟩ else ⟨(pe 276209391735131),N1_1.z⟩)) else (if k<54475 then (if k<54471 then ⟨(pe 248048866227588),N1_5.z⟩ else ⟨(pe 178180101785194),N1_27.z⟩) else (if k<54483 then ⟨(pe 59786043270513),N1_20.z⟩ else (if k<54485 then ⟨(pe 269128588622770),N1_8.z⟩ else ⟨(pe 246344104518411),N1_18.z⟩)))) else (if k<54617 then (if k<54502 then (if k<54501 then ⟨(pe 60188403413719),N1_20.z⟩ else ⟨(pe 70321791359000),N1_20.z⟩) else (if k<54551 then ⟨(pe 274968242187898),N1_7.z⟩ else (if k<54613 then ⟨(pe 119438621714627),N1_14.z⟩ else ⟨(pe 269104126161515),N1_17.z⟩))) else (if k<54725 then (if k<54663 then ⟨(pe 194173289493266),N1_2.z⟩ else ⟨(pe 269057342816286),N1_1.z⟩) else (if k<54919 then ⟨(pe 276346387853843),N1_8.z⟩ else (if k<54949 then ⟨(pe 203212985296702),N1_1.z⟩ else ⟨(pe 119084661063131),N1_6.z⟩))))))))) else (if k<72533 then (if k<66367 then (if k<60648 then (if k<59610 then (if k<58459 then (if k<56145 then (if k<55012 then (if k<54981 then ⟨(pe 268769831607131),N1_3.z⟩ else ⟨(pe 269151873953844),N1_8.z⟩) else (if k<55641 then ⟨(pe 199484483659259),N1_2.z⟩ else ⟨(pe 273585174989560),N1_1.z⟩)) else (if k<56486 then (if k<56272 then ⟨(pe 31713928357266),N1_13.z⟩ else ⟨(pe 274582754740628),N1_8.z⟩) else (if k<57691 then ⟨(pe 200671587633320),N1_1.z⟩ else (if k<58201 then ⟨(pe 182049357084450),N1_5.z⟩ else ⟨(pe 197327900391106),N1_2.z⟩)))) else (if k<58571 then (if k<58539 then (if k<58535 then ⟨(pe 197152042471233),N1_7.z⟩ else ⟨(pe 262590676607863),N1_1.z⟩) else (if k<58542 then ⟨(pe 141197636119356),N1_14.z⟩ else ⟨(pe 185154879828594),N1_15.z⟩)) else (if k<58713 then (if k<58602 then ⟨(pe 122796932538654),N1_19.z⟩ else ⟨(pe 184808868530049),N1_2.z⟩) else (if k<59046 then ⟨(pe 0),N1_38.z⟩ else (if k<59483 then ⟨(pe 247048022321874),N1_2.z⟩ else ⟨(pe 270121317657966),N1_1.z⟩))))) else (if k<60144 then (if k<59864 then (if k<59737 then (if k<59626 then ⟨(pe 184877546933383),N1_8.z⟩ else ⟨(pe 184030606302335),N1_7.z⟩) else (if k<59738 then ⟨(pe 214802500668246),N1_3.z⟩ else ⟨(pe 301113195946326),N1_6.z⟩)) else (if k<60120 then (if k<60114 then ⟨(pe 215270313441590),N1_2.z⟩ else ⟨(pe 259095732367059),N1_25.z⟩) else (if k<60130 then ⟨(pe 261171166285197),N1_8.z⟩ else (if k<60136 then ⟨(pe 184025577712594),N1_2.z⟩ else ⟨(pe 241842018224912),N1_5.z⟩)))) else (if k<60384 then (if k<60248 then (if k<60241 then ⟨(pe 267622423156301),N1_33.z⟩ else ⟨(pe 7629134010512),N1_0.z⟩) else (if k<60360 then ⟨(pe 263154027719990),N1_4.z⟩ else (if k<60368 then ⟨(pe 35980429876316),N1_9.z⟩ else ⟨(pe 269842181357527),N1_32.z⟩))) else (if k<60586 then (if k<60582 then ⟨(pe 336339134538512),N1_6.z⟩ else ⟨(pe 248317984076754),N1_15.z⟩) else (if k<60618 then ⟨(pe 67011298401022),N1_23.z⟩ else (if k<60642 then ⟨(pe 218156219543792),N1_18.z⟩ else ⟨(pe 185295732494302),N1_17.z⟩)))))) else (if k<62690 then (if k<62432 then (if k<62180 then (if k<61152 then (if k<61090 then ⟨(pe 195748256509569),N1_7.z⟩ else ⟨(pe 78373903084078),N1_21.z⟩) else (if k<61785 then ⟨(pe 197972137770512),N1_2.z⟩ else ⟨(pe 179569993824710),N1_2.z⟩)) else (if k<62401 then (if k<62289 then ⟨(pe 67442210634524),N1_9.z⟩ else ⟨(pe 39662809663022),N1_21.z⟩) else (if k<62404 then ⟨(pe 246723569753295),N1_2.z⟩ else (if k<62416 then ⟨(pe 209636841238095),N1_5.z⟩ else ⟨(pe 202826582717298),N1_2.z⟩)))) else (if k<62634 then (if k<62627 then (if k<62599 then ⟨(pe 122276409679695),N1_6.z⟩ else ⟨(pe 179718677980222),N1_7.z⟩) else (if k<62629 then ⟨(pe 18536811025687),N1_0.z⟩ else (if k<62630 then ⟨(pe 24963828239863),N1_0.z⟩ else ⟨(pe 276961899948487),N1_10.z⟩))) else (if k<62661 then (if k<62659 then ⟨(pe 24258118289346),N1_13.z⟩ else ⟨(pe 238437285711514),N1_25.z⟩) else (if k<62665 then ⟨(pe 247329177188811),N1_25.z⟩ else (if k<62689 then ⟨(pe 0),N1_41.z⟩ else ⟨(pe 188480129130486),N1_40.z⟩))))) else (if k<63200 then (if k<62913 then (if k<62696 then (if k<62692 then ⟨(pe 268119926153338),N1_8.z⟩ else ⟨(pe 202736718244859),N1_8.z⟩) else (if k<62793 then ⟨(pe 25563624866915),N1_20.z⟩ else ⟨(pe 0),N1_42.z⟩)) else (if k<63140 then (if k<63138 then ⟨(pe 178062106076646),N1_43.z⟩ else ⟨(pe 15849558883698),N1_0.z⟩) else (if k<63169 then ⟨(pe 273877144401659),N1_4.z⟩ else (if k<63172 then ⟨(pe 216883469408702),N1_25.z⟩ else ⟨(pe 212267159643805),N1_8.z⟩)))) else (if k<64448 then (if k<64208 then (if k<63424 then ⟨(pe 179544155821515),N1_32.z⟩ else ⟨(pe 192952083532875),N1_33.z⟩) else (if k<64224 then ⟨(pe 201773870256498),N1_8.z⟩ else (if k<64336 then ⟨(pe 255815452900112),N1_4.z⟩ else ⟨(pe 18409509502105),N1_9.z⟩))) else (if k<64736 then (if k<64674 then ⟨(pe 272949582864498),N1_4.z⟩ else ⟨(pe 30936081235269),N1_13.z⟩) else (if k<65184 then ⟨(pe 217059361978423),N1_8.z⟩ else (if k<65216 then ⟨(pe 38679870843376),N1_9.z⟩ else ⟨(pe 255419460503312),N1_8.z⟩))))))) else (if k<70431 then (if k<68445 then (if k<67963 then (if k<66911 then (if k<66751 then (if k<66399 then ⟨(pe 0),N1_2.z⟩ else ⟨(pe 296414058270605),N1_13.z⟩) else (if k<66879 then ⟨(pe 0),N1_1.z⟩ else ⟨(pe 0),N1_3.z⟩)) else (if k<67359 then (if k<67135 then ⟨(pe 118410033),N1_1.z⟩ else ⟨(pe 0),N1_7.z⟩) else (if k<67903 then ⟨(pe 216427936),N1_1.z⟩ else (if k<67935 then ⟨(pe 0),N1_4.z⟩ else ⟨(pe 927298815567),N1_11.z⟩)))) else (if k<68411 then (if k<68286 then (if k<68159 then ⟨(pe 2893633934730),N1_1.z⟩ else ⟨(pe 0),N1_8.z⟩) else (if k<68383 then ⟨(pe 146370268010883),N1_25.z⟩ else (if k<68407 then ⟨(pe 82776154435),N1_10.z⟩ else ⟨(pe 17763541315),N1_8.z⟩))) else (if k<68414 then (if k<68413 then ⟨(pe 299325280287775),N1_13.z⟩ else ⟨(pe 177931921327560),N1_9.z⟩) else (if k<68439 then ⟨(pe 3978852679473),N1_32.z⟩ else (if k<68443 then ⟨(pe 0),N1_22.z⟩ else ⟨(pe 929695817618),N1_11.z⟩))))) else (if k<68895 then (if k<68476 then (if k<68473 then (if k<68446 then ⟨(pe 2550715131302),N1_10.z⟩ else ⟨(pe 299300596140288),N1_13.z⟩) else (if k<68474 then ⟨(pe 136848984583731),N1_5.z⟩ else ⟨(pe 308766456224312),N1_28.z⟩)) else (if k<68671 then (if k<68534 then ⟨(pe 255465985311411),N1_6.z⟩ else ⟨(pe 3978852679473),N1_40.z⟩) else (if k<68783 then ⟨(pe 0),N1_10.z⟩ else (if k<68798 then ⟨(pe 296855550468107),N1_13.z⟩ else ⟨(pe 16770919800),N1_22.z⟩)))) else (if k<69182 then (if k<68923 then (if k<68911 then ⟨(pe 494128726833),N1_11.z⟩ else ⟨(pe 17975493075),N1_2.z⟩) else (if k<68926 then ⟨(pe 77650895157349),N1_14.z⟩ else (if k<68955 then ⟨(pe 180746336795779),N1_0.z⟩ else ⟨(pe 2905567627914),N1_1.z⟩))) else (if k<69302 then (if k<69294 then ⟨(pe 2290112170),N1_8.z⟩ else ⟨(pe 2880364131),N1_8.z⟩) else (if k<69951 then ⟨(pe 137476347371290),N1_25.z⟩ else (if k<69983 then ⟨(pe 661620960004),N1_2.z⟩ else ⟨(pe 297075706203485),N1_13.z⟩)))))) else (if k<71342 then (if k<70839 then (if k<70493 then (if k<70461 then (if k<70455 then ⟨(pe 0),N1_15.z⟩ else ⟨(pe 0),N1_17.z⟩) else (if k<70487 then ⟨(pe 296908096723298),N1_21.z⟩ else ⟨(pe 0),N1_24.z⟩)) else (if k<70613 then (if k<70517 then ⟨(pe 0),N1_31.z⟩ else ⟨(pe 469005),N1_24.z⟩) else (if k<70719 then ⟨(pe 15879286659391),N1_30.z⟩ else (if k<70831 then ⟨(pe 0),N1_11.z⟩ else ⟨(pe 11998370613952),N1_11.z⟩)))) else (if k<71005 then (if k<70959 then (if k<70943 then ⟨(pe 947886958822),N1_1.z⟩ else ⟨(pe 494128726833),N1_10.z⟩) else (if k<70967 then ⟨(pe 503164196913),N1_4.z⟩ else (if k<70973 then ⟨(pe 255080971362578),N1_14.z⟩ else ⟨(pe 192239795405577),N1_0.z⟩))) else (if k<71215 then (if k<71079 then ⟨(pe 510709133192),N1_22.z⟩ else ⟨(pe 944064262662),N1_1.z⟩) else (if k<71223 then ⟨(pe 14475577506112),N1_1.z⟩ else (if k<71335 then ⟨(pe 1963328691),N1_17.z⟩ else ⟨(pe 1185431568),N1_11.z⟩))))) else (if k<71590 then (if k<71463 then (if k<71447 then (if k<71350 then ⟨(pe 521509104528),N1_1.z⟩ else ⟨(pe 637155170446),N1_7.z⟩) else (if k<71453 then ⟨(pe 254922301159237),N1_14.z⟩ else ⟨(pe 297049539580658),N1_13.z⟩)) else (if k<71477 then (if k<71469 then ⟨(pe 77493882365539),N1_14.z⟩ else ⟨(pe 192239793312527),N1_9.z⟩) else (if k<71509 then ⟨(pe 77270074782083),N1_14.z⟩ else (if k<71589 then ⟨(pe 298256041),N1_24.z⟩ else ⟨(pe 255362080633738),N1_14.z⟩)))) else (if k<72471 then (if k<72027 then (if k<71967 then ⟨(pe 697044747835),N1_1.z⟩ else ⟨(pe 12800670766290),N1_1.z⟩) else (if k<72029 then ⟨(pe 137011993345205),N1_5.z⟩ else (if k<72374 then ⟨(pe 308337476431930),N1_28.z⟩ else ⟨(pe 134388672457965),N1_25.z⟩))) else (if k<72501 then (if k<72477 then ⟨(pe 296574224701028),N1_13.z⟩ else ⟨(pe 254998665267567),N1_14.z⟩) else (if k<72502 then ⟨(pe 308686356997357),N1_13.z⟩ else (if k<72508 then ⟨(pe 145222537684),N1_8.z⟩ else ⟨(pe 178434316574762),N1_0.z⟩)))))))) else (if k<77370 then (if k<76590 then (if k<75055 then (if k<72751 then (if k<72568 then (if k<72540 then (if k<72537 then ⟨(pe 97434586084),N1_31.z⟩ else ⟨(pe 15907348287590),N1_27.z⟩) else (if k<72564 then ⟨(pe 296511613547394),N1_28.z⟩ else ⟨(pe 572817785920),N1_22.z⟩)) else (if k<72628 then (if k<72614 then ⟨(pe 347941118714479),N1_38.z⟩ else ⟨(pe 316678662741819),N1_20.z⟩) else (if k<72660 then ⟨(pe 190644874659789),N1_0.z⟩ else (if k<72676 then ⟨(pe 138878678830796),N1_29.z⟩ else ⟨(pe 257811761237421),N1_19.z⟩)))) else (if k<73636 then (if k<72878 then (if k<72871 then ⟨(pe 939457675793),N1_1.z⟩ else ⟨(pe 136995053670690),N1_5.z⟩) else (if k<73382 then ⟨(pe 298945879738779),N1_28.z⟩ else ⟨(pe 18931511117291),N1_27.z⟩)) else (if k<74815 then (if k<74589 then ⟨(pe 79740728371018),N1_6.z⟩ else ⟨(pe 3996183142117),N1_8.z⟩) else (if k<74927 then ⟨(pe 3992857989647),N1_1.z⟩ else (if k<75039 then ⟨(pe 355634172818987),N1_13.z⟩ else ⟨(pe 3987487395633),N1_7.z⟩))))) else (if k<76350 then (if k<76094 then (if k<76063 then (if k<75438 then ⟨(pe 3987701252913),N1_2.z⟩ else ⟨(pe 3954962899228),N1_8.z⟩) else (if k<76091 then ⟨(pe 57767498551887),N1_1.z⟩ else ⟨(pe 75337228968275),N1_14.z⟩)) else (if k<76125 then (if k<76123 then ⟨(pe 235581163198336),N1_9.z⟩ else ⟨(pe 4167227943698),N1_11.z⟩) else (if k<76153 then ⟨(pe 5711428987538),N1_1.z⟩ else (if k<76154 then ⟨(pe 4066377385686),N1_1.z⟩ else ⟨(pe 254906382642662),N1_14.z⟩)))) else (if k<76522 then (if k<76462 then (if k<76410 then ⟨(pe 3181332045767),N1_8.z⟩ else ⟨(pe 57791653811360),N1_8.z⟩) else (if k<76470 then ⟨(pe 3199271479901),N1_8.z⟩ else (if k<76474 then ⟨(pe 136876584225669),N1_25.z⟩ else ⟨(pe 4060896195924),N1_22.z⟩))) else (if k<76571 then (if k<76536 then ⟨(pe 3181082147491),N1_22.z⟩ else ⟨(pe 5651330401299),N1_8.z⟩) else (if k<76573 then ⟨(pe 3037693409509),N1_15.z⟩ else (if k<76574 then ⟨(pe 77032256545834),N1_14.z⟩ else ⟨(pe 302088226470516),N1_13.z⟩)))))) else (if k<76756 then (if k<76649 then (if k<76604 then (if k<76601 then (if k<76598 then ⟨(pe 3176235475925),N1_2.z⟩ else ⟨(pe 3180842318165),N1_8.z⟩) else (if k<76602 then ⟨(pe 57792042928860),N1_1.z⟩ else ⟨(pe 3175994467362),N1_10.z⟩)) else (if k<76633 then (if k<76629 then ⟨(pe 3211325891285),N1_4.z⟩ else ⟨(pe 299504528177484),N1_28.z⟩) else (if k<76634 then ⟨(pe 18281342309989),N1_26.z⟩ else (if k<76636 then ⟨(pe 302264631312451),N1_23.z⟩ else ⟨(pe 353961621329525),N1_23.z⟩)))) else (if k<76710 then (if k<76652 then (if k<76650 then ⟨(pe 136313428311613),N1_5.z⟩ else ⟨(pe 56742003741090),N1_1.z⟩) else (if k<76660 then ⟨(pe 16055578637139),N1_5.z⟩ else (if k<76664 then ⟨(pe 354173318105377),N1_13.z⟩ else ⟨(pe 15376116392769),N1_26.z⟩))) else (if k<76716 then (if k<76714 then ⟨(pe 313717248242860),N1_20.z⟩ else ⟨(pe 300469060012597),N1_13.z⟩) else (if k<76724 then ⟨(pe 74207650214739),N1_6.z⟩ else (if k<76728 then ⟨(pe 235608635103021),N1_0.z⟩ else ⟨(pe 3178738969122),N1_1.z⟩))))) else (if k<76974 then (if k<76784 then (if k<76772 then (if k<76760 then ⟨(pe 354173255729509),N1_21.z⟩ else ⟨(pe 302325690318092),N1_23.z⟩) else (if k<76776 then ⟨(pe 234587484404301),N1_9.z⟩ else ⟨(pe 56742003741090),N1_10.z⟩)) else (if k<76859 then (if k<76847 then ⟨(pe 75326997699518),N1_14.z⟩ else ⟨(pe 3989333399793),N1_15.z⟩) else (if k<76862 then ⟨(pe 254551555807708),N1_14.z⟩ else (if k<76971 then ⟨(pe 301954445381794),N1_13.z⟩ else ⟨(pe 3989342367089),N1_24.z⟩)))) else (if k<77102 then (if k<77034 then (if k<76986 then ⟨(pe 3989342310513),N1_31.z⟩ else ⟨(pe 57771779534660),N1_24.z⟩) else (if k<77083 then ⟨(pe 145746959579664),N1_30.z⟩ else (if k<77099 then ⟨(pe 3196040958185),N1_17.z⟩ else ⟨(pe 3987701252913),N1_17.z⟩))) else (if k<77145 then (if k<77114 then ⟨(pe 299478517202434),N1_21.z⟩ else ⟨(pe 252973786599619),N1_14.z⟩) else (if k<77226 then ⟨(pe 58872429049771),N1_7.z⟩ else (if k<77358 then ⟨(pe 4176165412722),N1_24.z⟩ else ⟨(pe 3988682183394),N1_17.z⟩))))))) else (if k<79022 then (if k<78681 then (if k<77672 then (if k<77544 then (if k<77482 then (if k<77478 then ⟨(pe 355417848339006),N1_13.z⟩ else ⟨(pe 495983670273),N1_37.z⟩) else (if k<77484 then ⟨(pe 4174203561093),N1_31.z⟩ else ⟨(pe 56405046930703),N1_8.z⟩)) else (if k<77612 then (if k<77610 then ⟨(pe 59002773336124),N1_22.z⟩ else ⟨(pe 3039878107491),N1_15.z⟩) else (if k<77624 then ⟨(pe 3184843345683),N1_2.z⟩ else (if k<77656 then ⟨(pe 5653985525815),N1_1.z⟩ else ⟨(pe 353746899879447),N1_34.z⟩)))) else (if k<78637 then (if k<77736 then (if k<77732 then ⟨(pe 57733847073604),N1_1.z⟩ else ⟨(pe 192772939088618),N1_20.z⟩) else (if k<78173 then ⟨(pe 354204453153931),N1_13.z⟩ else (if k<78621 then ⟨(pe 50146512860739),N1_8.z⟩ else ⟨(pe 1200395765506),N1_17.z⟩))) else (if k<78652 then (if k<78645 then ⟨(pe 3670343856405),N1_2.z⟩ else ⟨(pe 1236127243779),N1_15.z⟩) else (if k<78669 then ⟨(pe 1129808305848),N1_2.z⟩ else (if k<78677 then ⟨(pe 13272563446269),N1_8.z⟩ else ⟨(pe 1200333886569),N1_31.z⟩))))) else (if k<78764 then (if k<78700 then (if k<78693 then (if k<78684 then ⟨(pe 0),N1_37.z⟩ else ⟨(pe 1163759318842),N1_8.z⟩) else (if k<78697 then ⟨(pe 297536989877167),N1_13.z⟩ else ⟨(pe 207056877417960),N1_20.z⟩)) else (if k<78712 then (if k<78708 then ⟨(pe 78292431145749),N1_6.z⟩ else ⟨(pe 300106627496459),N1_13.z⟩) else (if k<78757 then ⟨(pe 193192838721963),N1_20.z⟩ else (if k<78758 then ⟨(pe 57274965115872),N1_1.z⟩ else ⟨(pe 15486866737434),N1_5.z⟩)))) else (if k<78824 then (if k<78789 then (if k<78772 then ⟨(pe 15482548009749),N1_5.z⟩ else ⟨(pe 13303992543021),N1_1.z⟩) else (if k<78804 then ⟨(pe 57271398159107),N1_22.z⟩ else (if k<78820 then ⟨(pe 50146862256741),N1_22.z⟩ else ⟨(pe 13272822844461),N1_10.z⟩))) else (if k<79015 then (if k<78895 then ⟨(pe 191113005946564),N1_9.z⟩ else ⟨(pe 1018955008250),N1_10.z⟩) else (if k<79019 then ⟨(pe 1452242947728),N1_11.z⟩ else (if k<79021 then ⟨(pe 3495331993713),N1_22.z⟩ else ⟨(pe 346529978770351),N1_13.z⟩)))))) else (if k<79532 then (if k<79209 then (if k<79147 then (if k<79133 then (if k<79119 then ⟨(pe 50076978219110),N1_10.z⟩ else ⟨(pe 3495455258673),N1_8.z⟩) else (if k<79143 then ⟨(pe 3493674485607),N1_8.z⟩ else ⟨(pe 346524683961091),N1_13.z⟩)) else (if k<79150 then (if k<79149 then ⟨(pe 1140479407610),N1_8.z⟩ else ⟨(pe 0),N1_32.z⟩) else (if k<79181 then ⟨(pe 225016950127179),N1_9.z⟩ else (if k<79193 then ⟨(pe 145490454815745),N1_25.z⟩ else ⟨(pe 133629926588643),N1_25.z⟩)))) else (if k<79405 then (if k<79270 then (if k<79269 then ⟨(pe 0),N1_40.z⟩ else ⟨(pe 309473566599240),N1_28.z⟩) else (if k<79276 then ⟨(pe 137560917826820),N1_5.z⟩ else (if k<79399 then ⟨(pe 88868849762180),N1_6.z⟩ else ⟨(pe 3497614662339),N1_15.z⟩))) else (if k<79525 then (if k<79406 then ⟨(pe 346515860077123),N1_13.z⟩ else ⟨(pe 256335422545686),N1_14.z⟩) else (if k<79526 then ⟨(pe 346344671493827),N1_23.z⟩ else (if k<79530 then ⟨(pe 17965054425938),N1_26.z⟩ else ⟨(pe 343486190657304),N1_28.z⟩))))) else (if k<79660 then (if k<79629 then (if k<79588 then (if k<79540 then ⟨(pe 353433964902156),N1_23.z⟩ else ⟨(pe 309525955118989),N1_34.z⟩) else (if k<79592 then ⟨(pe 309740611339404),N1_23.z⟩ else ⟨(pe 346576895385676),N1_21.z⟩)) else (if k<79653 then (if k<79637 then ⟨(pe 1166568715508),N1_8.z⟩ else ⟨(pe 346363602648005),N1_13.z⟩) else (if k<79654 then ⟨(pe 3628287405424),N1_10.z⟩ else (if k<79657 then ⟨(pe 12885368459784),N1_1.z⟩ else ⟨(pe 1203820917525),N1_8.z⟩)))) else (if k<79720 then (if k<79685 then (if k<79668 then ⟨(pe 3626298167445),N1_4.z⟩ else ⟨(pe 50150203075460),N1_1.z⟩) else (if k<79689 then ⟨(pe 988514921673),N1_22.z⟩ else (if k<79716 then ⟨(pe 133595130761620),N1_25.z⟩ else ⟨(pe 1239064962544),N1_1.z⟩))) else (if k<79780 then (if k<79749 then ⟨(pe 191116632609604),N1_0.z⟩ else ⟨(pe 13066962346351),N1_8.z⟩) else (if k<79784 then ⟨(pe 145248766585888),N1_26.z⟩ else (if k<79812 then ⟨(pe 297424729723746),N1_13.z⟩ else ⟨(pe 50115780373742),N1_8.z⟩)))))))))) else (if k<98655 then (if k<86919 then (if k<82743 then (if k<80808 then (if k<80678 then (if k<80564 then (if k<80360 then (if k<80233 then (if k<80217 then ⟨(pe 255914030709010),N1_14.z⟩ else ⟨(pe 17882409379686),N1_27.z⟩) else (if k<80248 then ⟨(pe 192839966457962),N1_20.z⟩ else ⟨(pe 79812754406015),N1_6.z⟩)) else (if k<80550 then (if k<80504 then ⟨(pe 265218028643284),N1_19.z⟩ else ⟨(pe 195279368092301),N1_20.z⟩) else (if k<80554 then ⟨(pe 19010801404852),N1_27.z⟩ else (if k<80556 then ⟨(pe 355368929831115),N1_28.z⟩ else ⟨(pe 770479476528),N1_1.z⟩)))) else (if k<80624 then (if k<80612 then (if k<80610 then ⟨(pe 770871548208),N1_7.z⟩ else ⟨(pe 137118280223379),N1_5.z⟩) else (if k<80616 then ⟨(pe 44923198251411),N1_11.z⟩ else ⟨(pe 47023518218225),N1_4.z⟩)) else (if k<80665 then (if k<80661 then ⟨(pe 771010426097),N1_7.z⟩ else ⟨(pe 257657033057051),N1_14.z⟩) else (if k<80668 then ⟨(pe 3532098768229),N1_17.z⟩ else (if k<80677 then ⟨(pe 76753870819531),N1_14.z⟩ else ⟨(pe 5593582367500),N1_1.z⟩))))) else (if k<80721 then (if k<80692 then (if k<80682 then (if k<80681 then ⟨(pe 708825577684),N1_7.z⟩ else ⟨(pe 1062675112725),N1_7.z⟩) else (if k<80684 then ⟨(pe 56909135772360),N1_1.z⟩ else ⟨(pe 3555727504149),N1_3.z⟩)) else (if k<80709 then (if k<80696 then ⟨(pe 238437579604),N1_10.z⟩ else ⟨(pe 213108781602),N1_11.z⟩) else (if k<80713 then ⟨(pe 299107559934410),N1_28.z⟩ else (if k<80716 then ⟨(pe 17890384951541),N1_27.z⟩ else ⟨(pe 56900334603218),N1_1.z⟩)))) else (if k<80744 then (if k<80728 then (if k<80724 then ⟨(pe 16020193678451),N1_27.z⟩ else ⟨(pe 12102420406098),N1_10.z⟩) else (if k<80737 then ⟨(pe 18422981713348),N1_26.z⟩ else (if k<80740 then ⟨(pe 20496486198164),N1_5.z⟩ else ⟨(pe 45893576401972),N1_11.z⟩))) else (if k<80788 then (if k<80752 then ⟨(pe 265214553466564),N1_12.z⟩ else ⟨(pe 2707402736018),N1_11.z⟩) else (if k<80802 then ⟨(pe 178081171595828),N1_9.z⟩ else (if k<80804 then ⟨(pe 20532727585587),N1_5.z⟩ else ⟨(pe 87374370364461),N1_12.z⟩)))))) else (if k<81320 then (if k<81062 then (if k<80840 then (if k<80833 then (if k<80816 then ⟨(pe 44887522759629),N1_11.z⟩ else ⟨(pe 45397019907789),N1_1.z⟩) else (if k<80836 then ⟨(pe 20531380615764),N1_5.z⟩ else ⟨(pe 2702846165153),N1_4.z⟩)) else (if k<80864 then (if k<80848 then ⟨(pe 47004697950670),N1_11.z⟩ else ⟨(pe 49995616761618),N1_11.z⟩) else (if k<80939 then ⟨(pe 154789180879029),N1_16.z⟩ else (if k<80942 then ⟨(pe 346533503341619),N1_13.z⟩ else ⟨(pe 75545307644453),N1_14.z⟩)))) else (if k<81194 then (if k<81068 then (if k<81066 then ⟨(pe 17943493931163),N1_27.z⟩ else ⟨(pe 3691957634595),N1_31.z⟩) else (if k<81128 then ⟨(pe 346467911205169),N1_28.z⟩ else (if k<81193 then ⟨(pe 146506050428892),N1_29.z⟩ else ⟨(pe 1221468941207),N1_8.z⟩))) else (if k<81225 then (if k<81196 then ⟨(pe 311196548408580),N1_13.z⟩ else ⟨(pe 223080413814939),N1_0.z⟩) else (if k<81256 then ⟨(pe 134115605925005),N1_25.z⟩ else (if k<81316 then ⟨(pe 235604025970612),N1_0.z⟩ else ⟨(pe 228832011935689),N1_38.z⟩))))) else (if k<81700 then (if k<81512 then (if k<81450 then (if k<81446 then ⟨(pe 714954394002),N1_22.z⟩ else ⟨(pe 3074185385618),N1_17.z⟩) else (if k<81452 then ⟨(pe 266760011511294),N1_14.z⟩ else ⟨(pe 257655064545261),N1_14.z⟩)) else (if k<81572 then (if k<81570 then ⟨(pe 180906417387941),N1_9.z⟩ else ⟨(pe 15954831726725),N1_27.z⟩) else (if k<81576 then ⟨(pe 15327681984995),N1_26.z⟩ else (if k<81632 then ⟨(pe 58948302041037),N1_10.z⟩ else ⟨(pe 56762390736463),N1_11.z⟩)))) else (if k<81824 then (if k<81736 then (if k<81704 then ⟨(pe 3966315568624),N1_11.z⟩ else ⟨(pe 97653047445),N1_10.z⟩) else (if k<81760 then ⟨(pe 45042300743376),N1_7.z⟩ else (if k<81796 then ⟨(pe 47880105586612),N1_1.z⟩ else ⟨(pe 315452103317780),N1_20.z⟩))) else (if k<82239 then (if k<81856 then ⟨(pe 56413684031088),N1_11.z⟩ else ⟨(pe 44615021057262),N1_7.z⟩) else (if k<82271 then ⟨(pe 0),N1_5.z⟩ else (if k<82719 then ⟨(pe 177782963578339),N1_10.z⟩ else ⟨(pe 21189513537353),N1_11.z⟩))))))) else (if k<84821 then (if k<83487 then (if k<83119 then (if k<82839 then (if k<82779 then (if k<82775 then ⟨(pe 22519397370979),N1_7.z⟩ else ⟨(pe 174889742680001),N1_11.z⟩) else (if k<82781 then ⟨(pe 177355611552038),N1_22.z⟩ else ⟨(pe 22530391634917),N1_10.z⟩)) else (if k<83007 then (if k<82901 then ⟨(pe 177781270748835),N1_7.z⟩ else ⟨(pe 118562700525980),N1_5.z⟩) else (if k<83039 then ⟨(pe 21171877980515),N1_11.z⟩ else (if k<83103 then ⟨(pe 177782002714386),N1_7.z⟩ else ⟨(pe 22280531370272),N1_1.z⟩)))) else (if k<83255 then (if k<83231 then (if k<83127 then ⟨(pe 59292032953713),N1_14.z⟩ else ⟨(pe 237618315640366),N1_14.z⟩) else (if k<83247 then ⟨(pe 59281356426033),N1_12.z⟩ else ⟨(pe 59290391896113),N1_6.z⟩)) else (if k<83291 then (if k<83287 then ⟨(pe 177788213163109),N1_1.z⟩ else ⟨(pe 177412428915985),N1_1.z⟩) else (if k<83293 then ⟨(pe 200119046405905),N1_0.z⟩ else (if k<83351 then ⟨(pe 355623465297635),N1_9.z⟩ else ⟨(pe 177695800093605),N1_1.z⟩))))) else (if k<84311 then (if k<83638 then (if k<83607 then (if k<83511 then ⟨(pe 2186145379),N1_5.z⟩ else ⟨(pe 22515476654179),N1_2.z⟩) else (if k<83623 then ⟨(pe 177775389673635),N1_2.z⟩ else ⟨(pe 200499512185926),N1_9.z⟩)) else (if k<83741 then (if k<83735 then ⟨(pe 239895703273238),N1_19.z⟩ else ⟨(pe 177413703548835),N1_3.z⟩) else (if k<83797 then ⟨(pe 237126248116039),N1_6.z⟩ else (if k<84255 then ⟨(pe 118996619218759),N1_5.z⟩ else ⟨(pe 21054691006543),N1_3.z⟩)))) else (if k<84763 then (if k<84317 then (if k<84315 then ⟨(pe 177488394916049),N1_2.z⟩ else ⟨(pe 23548607269439),N1_4.z⟩) else (if k<84662 then ⟨(pe 59377733180537),N1_14.z⟩ else (if k<84759 then ⟨(pe 300527944021047),N1_41.z⟩ else ⟨(pe 22351441355983),N1_4.z⟩))) else (if k<84766 then (if k<84765 then ⟨(pe 22304689013029),N1_2.z⟩ else ⟨(pe 237214293455239),N1_14.z⟩) else (if k<84790 then ⟨(pe 354676155534837),N1_0.z⟩ else (if k<84819 then ⟨(pe 177891495865609),N1_20.z⟩ else ⟨(pe 0),N1_29.z⟩)))))) else (if k<86615 then (if k<85275 then (if k<84828 then (if k<84825 then (if k<84822 then ⟨(pe 21038852944373),N1_10.z⟩ else ⟨(pe 354649592674437),N1_9.z⟩) else (if k<84826 then ⟨(pe 22364653889062),N1_10.z⟩ else ⟨(pe 236067248861251),N1_21.z⟩)) else (if k<84948 then (if k<84886 then ⟨(pe 62244544986601),N1_14.z⟩ else ⟨(pe 341378685357261),N1_39.z⟩) else (if k<85023 then ⟨(pe 201347629011182),N1_9.z⟩ else (if k<85271 then ⟨(pe 177793176757266),N1_1.z⟩ else ⟨(pe 1603008050383),N1_5.z⟩)))) else (if k<86363 then (if k<86303 then (if k<85670 then ⟨(pe 59584824705829),N1_6.z⟩ else ⟨(pe 178330171990336),N1_20.z⟩) else (if k<86327 then ⟨(pe 21392410803113),N1_11.z⟩ else (if k<86359 then ⟨(pe 21557843803463),N1_7.z⟩ else ⟨(pe 175519314007845),N1_11.z⟩))) else (if k<86423 then (if k<86365 then ⟨(pe 165667001895449),N1_22.z⟩ else ⟨(pe 171708337244739),N1_10.z⟩) else (if k<86485 then ⟨(pe 175831990601479),N1_7.z⟩ else (if k<86583 then ⟨(pe 119224642271947),N1_5.z⟩ else ⟨(pe 0),N1_18.z⟩))))) else (if k<86838 then (if k<86741 then (if k<86695 then (if k<86679 then ⟨(pe 0),N1_25.z⟩ else ⟨(pe 118562486427840),N1_18.z⟩) else (if k<86710 then ⟨(pe 244968344482086),N1_19.z⟩ else ⟨(pe 251743129264182),N1_19.z⟩)) else (if k<86813 then (if k<86807 then ⟨(pe 91068975),N1_25.z⟩ else ⟨(pe 0),N1_26.z⟩) else (if k<86823 then ⟨(pe 317798165180738),N1_23.z⟩ else (if k<86837 then ⟨(pe 21526279520015),N1_2.z⟩ else ⟨(pe 231127227324877),N1_23.z⟩)))) else (if k<86870 then (if k<86861 then (if k<86855 then ⟨(pe 16448114227467),N1_2.z⟩ else ⟨(pe 119199194270671),N1_5.z⟩) else (if k<86867 then ⟨(pe 171708729334269),N1_7.z⟩ else (if k<86869 then ⟨(pe 0),N1_30.z⟩ else ⟨(pe 0),N1_35.z⟩))) else (if k<86876 then (if k<86873 then ⟨(pe 133317036645323),N1_5.z⟩ else ⟨(pe 16585413982944),N1_31.z⟩) else (if k<86885 then ⟨(pe 21559328112442),N1_7.z⟩ else (if k<86900 then ⟨(pe 165667891801385),N1_1.z⟩ else ⟨(pe 165680651912390),N1_1.z⟩)))))))) else (if k<88980 then (if k<87591 then (if k<87222 then (if k<87012 then (if k<86950 then (if k<86934 then (if k<86933 then ⟨(pe 165662628888271),N1_2.z⟩ else ⟨(pe 225198222627375),N1_23.z⟩) else (if k<86949 then ⟨(pe 175863675179723),N1_2.z⟩ else ⟨(pe 67008265135903),N1_14.z⟩)) else (if k<86981 then (if k<86964 then ⟨(pe 349599809799382),N1_9.z⟩ else ⟨(pe 59951416560527),N1_14.z⟩) else (if k<86993 then ⟨(pe 28510687702185),N1_11.z⟩ else (if k<86996 then ⟨(pe 165916983866639),N1_24.z⟩ else ⟨(pe 28475338856361),N1_11.z⟩)))) else (if k<87127 then (if k<87087 then (if k<87071 then ⟨(pe 237821952023039),N1_14.z⟩ else ⟨(pe 21696815849515),N1_11.z⟩) else (if k<87095 then ⟨(pe 16776525027137),N1_11.z⟩ else ⟨(pe 16353092251409),N1_11.z⟩)) else (if k<87191 then (if k<87183 then ⟨(pe 175439918921442),N1_7.z⟩ else ⟨(pe 165810561388503),N1_1.z⟩) else (if k<87207 then ⟨(pe 165563633302225),N1_11.z⟩ else (if k<87214 then ⟨(pe 32746156761275),N1_16.z⟩ else ⟨(pe 16758631561136),N1_1.z⟩))))) else (if k<87367 then (if k<87323 then (if k<87311 then (if k<87239 then ⟨(pe 28367935010094),N1_7.z⟩ else ⟨(pe 119210678549469),N1_5.z⟩) else (if k<87319 then ⟨(pe 171471884915739),N1_4.z⟩ else ⟨(pe 151590713013857),N1_16.z⟩)) else (if k<87335 then (if k<87325 then ⟨(pe 59775366742833),N1_19.z⟩ else ⟨(pe 28508701750363),N1_4.z⟩) else (if k<87341 then ⟨(pe 16352504372567),N1_11.z⟩ else (if k<87349 then ⟨(pe 251660612817809),N1_6.z⟩ else ⟨(pe 175582827556073),N1_1.z⟩)))) else (if k<87445 then (if k<87381 then (if k<87373 then ⟨(pe 165646357799347),N1_1.z⟩ else ⟨(pe 175441878225809),N1_2.z⟩) else (if k<87385 then ⟨(pe 171486249136493),N1_11.z⟩ else (if k<87431 then ⟨(pe 661621447861),N1_29.z⟩ else ⟨(pe 165559320742423),N1_11.z⟩))) else (if k<87462 then (if k<87461 then ⟨(pe 16460224360489),N1_1.z⟩ else ⟨(pe 60092218724335),N1_14.z⟩) else (if k<87493 then ⟨(pe 28228553520238),N1_7.z⟩ else (if k<87575 then ⟨(pe 234857834434851),N1_13.z⟩ else ⟨(pe 0),N1_27.z⟩)))))) else (if k<87877 then (if k<87732 then (if k<87687 then (if k<87606 then (if k<87605 then ⟨(pe 165559514664811),N1_4.z⟩ else ⟨(pe 16368367378016),N1_8.z⟩) else (if k<87637 then ⟨(pe 59927508862203),N1_19.z⟩ else ⟨(pe 2258610633),N1_25.z⟩)) else (if k<87702 then (if k<87701 then ⟨(pe 16588921482155),N1_4.z⟩ else ⟨(pe 175567114054498),N1_8.z⟩) else (if k<87717 then ⟨(pe 237771125007067),N1_19.z⟩ else (if k<87718 then ⟨(pe 28166757676086),N1_10.z⟩ else ⟨(pe 73801201286182),N1_12.z⟩)))) else (if k<87829 then (if k<87780 then (if k<87749 then ⟨(pe 16507766681696),N1_7.z⟩ else ⟨(pe 21698725720591),N1_22.z⟩) else (if k<87815 then ⟨(pe 165789254877536),N1_1.z⟩ else (if k<87821 then ⟨(pe 165638909180011),N1_3.z⟩ else ⟨(pe 119495209848209),N1_5.z⟩))) else (if k<87845 then (if k<87830 then ⟨(pe 333895113),N1_26.z⟩ else ⟨(pe 62757071869233),N1_36.z⟩) else (if k<87846 then ⟨(pe 28205613296321),N1_10.z⟩ else (if k<87860 then ⟨(pe 199272528932091),N1_0.z⟩ else ⟨(pe 313149360986691),N1_28.z⟩))))) else (if k<88405 then (if k<87942 then (if k<87892 then (if k<87889 then ⟨(pe 171424497104321),N1_11.z⟩ else ⟨(pe 298254409),N1_30.z⟩) else (if k<87941 then ⟨(pe 119119729783539),N1_5.z⟩ else ⟨(pe 28161327010305),N1_10.z⟩)) else (if k<87972 then (if k<87956 then ⟨(pe 343540204607035),N1_0.z⟩ else ⟨(pe 225251005590049),N1_28.z⟩) else (if k<88004 then ⟨(pe 171484684133078),N1_10.z⟩ else (if k<88343 then ⟨(pe 317717159854289),N1_13.z⟩ else ⟨(pe 133027466404047),N1_5.z⟩)))) else (if k<88884 then (if k<88742 then (if k<88409 then ⟨(pe 15622676751683),N1_7.z⟩ else ⟨(pe 224913835070160),N1_28.z⟩) else (if k<88853 then ⟨(pe 190186225165218),N1_20.z⟩ else (if k<88854 then ⟨(pe 228684135147998),N1_23.z⟩ else ⟨(pe 239740973464523),N1_6.z⟩))) else (if k<88913 then (if k<88901 then ⟨(pe 324680376486644),N1_13.z⟩ else ⟨(pe 15622347044333),N1_7.z⟩) else (if k<88916 then ⟨(pe 15129554135428),N1_31.z⟩ else (if k<88920 then ⟨(pe 26993307905961),N1_10.z⟩ else ⟨(pe 224878549455224),N1_28.z⟩))))))) else (if k<95495 then (if k<95013 then (if k<92505 then (if k<89254 then (if k<89028 then (if k<88996 then ⟨(pe 317753784947422),N1_21.z⟩ else ⟨(pe 348703867587549),N1_9.z⟩) else (if k<89040 then ⟨(pe 15659125061571),N1_2.z⟩ else ⟨(pe 175489537043370),N1_22.z⟩)) else (if k<90965 then (if k<89764 then ⟨(pe 12787333588482),N1_5.z⟩ else ⟨(pe 2675118950218),N1_5.z⟩) else (if k<90969 then ⟨(pe 7241850527077),N1_7.z⟩ else (if k<91814 then ⟨(pe 19521453312289),N1_8.z⟩ else ⟨(pe 181859795220967),N1_20.z⟩)))) else (if k<94549 then (if k<93012 then (if k<93009 then ⟨(pe 7640225655378),N1_1.z⟩ else ⟨(pe 227851384903874),N1_28.z⟩) else (if k<93016 then ⟨(pe 117018366615805),N1_14.z⟩ else (if k<93136 then ⟨(pe 205829013226529),N1_23.z⟩ else ⟨(pe 191455490406700),N1_13.z⟩))) else (if k<94886 then (if k<94553 then ⟨(pe 139139334858819),N1_7.z⟩ else ⟨(pe 4630936205595),N1_8.z⟩) else (if k<94948 then ⟨(pe 60441805566234),N1_6.z⟩ else (if k<94997 then ⟨(pe 60477942248634),N1_14.z⟩ else ⟨(pe 229648829010773),N1_23.z⟩))))) else (if k<95124 then (if k<95057 then (if k<95045 then (if k<95028 then ⟨(pe 27983313729827),N1_15.z⟩ else ⟨(pe 57980272430661),N1_15.z⟩) else (if k<95049 then ⟨(pe 28016677383481),N1_10.z⟩ else ⟨(pe 170367655010505),N1_8.z⟩)) else (if k<95064 then (if k<95060 then ⟨(pe 16091306145993),N1_31.z⟩ else ⟨(pe 16156482344105),N1_10.z⟩) else (if k<95076 then ⟨(pe 164467484147014),N1_8.z⟩ else (if k<95109 then ⟨(pe 60450791285882),N1_14.z⟩ else ⟨(pe 235290735802575),N1_13.z⟩)))) else (if k<95200 then (if k<95169 then (if k<95140 then ⟨(pe 190405785310098),N1_13.z⟩ else ⟨(pe 49335575973853),N1_10.z⟩) else (if k<95172 then ⟨(pe 347758529609551),N1_13.z⟩ else (if k<95184 then ⟨(pe 139134675138542),N1_10.z⟩ else ⟨(pe 195420548442923),N1_13.z⟩))) else (if k<95367 then (if k<95271 then ⟨(pe 62995229583375),N1_14.z⟩ else ⟨(pe 170378313434633),N1_1.z⟩) else (if k<95397 then ⟨(pe 131239091282017),N1_7.z⟩ else (if k<95398 then ⟨(pe 106247150120384),N1_14.z⟩ else ⟨(pe 4902383958344),N1_11.z⟩)))))) else (if k<96065 then (if k<95782 then (if k<95557 then (if k<95509 then (if k<95501 then ⟨(pe 138152655704431),N1_5.z⟩ else ⟨(pe 0),N1_33.z⟩) else (if k<95525 then ⟨(pe 50360036297967),N1_5.z⟩ else ⟨(pe 309785803852311),N1_28.z⟩)) else (if k<95621 then (if k<95561 then ⟨(pe 170289862313969),N1_2.z⟩ else ⟨(pe 0),N1_43.z⟩) else (if k<95652 then ⟨(pe 27714760311151),N1_2.z⟩ else (if k<95781 then ⟨(pe 27929148539780),N1_2.z⟩ else ⟨(pe 310002529584182),N1_28.z⟩)))) else (if k<95940 then (if k<95878 then (if k<95877 then ⟨(pe 256740670952886),N1_6.z⟩ else ⟨(pe 13588022664705),N1_8.z⟩) else (if k<95906 then ⟨(pe 191023139187063),N1_20.z⟩ else (if k<95908 then ⟨(pe 311960317213033),N1_38.z⟩ else ⟨(pe 28340961747183),N1_26.z⟩))) else (if k<96005 then (if k<95968 then ⟨(pe 28155651566380),N1_8.z⟩ else ⟨(pe 198316108812376),N1_28.z⟩) else (if k<96020 then ⟨(pe 27891192567151),N1_4.z⟩ else (if k<96036 then ⟨(pe 284119175594739),N1_6.z⟩ else ⟨(pe 170368260024278),N1_4.z⟩))))) else (if k<97089 then (if k<96192 then (if k<96132 then (if k<96068 then ⟨(pe 988514923849),N1_29.z⟩ else ⟨(pe 302308381310125),N1_9.z⟩) else (if k<96160 then ⟨(pe 169950395768653),N1_32.z⟩ else ⟨(pe 139310007671851),N1_2.z⟩)) else (if k<96992 then (if k<96932 then ⟨(pe 13611752596780),N1_2.z⟩ else ⟨(pe 166192094158389),N1_1.z⟩) else (if k<97044 then ⟨(pe 56627600331341),N1_1.z⟩ else (if k<97060 then ⟨(pe 294637227604523),N1_14.z⟩ else ⟨(pe 17927248526741),N1_1.z⟩)))) else (if k<97156 then (if k<97096 then (if k<97092 then ⟨(pe 222523129279360),N1_28.z⟩ else ⟨(pe 118244356969821),N1_14.z⟩) else (if k<97104 then ⟨(pe 135941789864658),N1_1.z⟩ else (if k<97120 then ⟨(pe 164742786646418),N1_10.z⟩ else ⟨(pe 145408400029432),N1_1.z⟩))) else (if k<97216 then (if k<97184 then ⟨(pe 183976465563189),N1_0.z⟩ else ⟨(pe 121998612491569),N1_7.z⟩) else (if k<97952 then ⟨(pe 8561493267892),N1_11.z⟩ else (if k<98623 then ⟨(pe 169947468926251),N1_5.z⟩ else ⟨(pe 0),N1_6.z⟩))))))))) else (if k<109688 then (if k<107567 then (if k<101240 then (if k<100571 then (if k<99615 then (if k<99487 then (if k<99423 then (if k<99391 then ⟨(pe 0),N1_14.z⟩ else ⟨(pe 0),N1_12.z⟩) else (if k<99451 then ⟨(pe 99850746719615),N1_1.z⟩ else ⟨(pe 99850739378380),N1_1.z⟩)) else (if k<99511 then (if k<99503 then ⟨(pe 355626010850453),N1_7.z⟩ else ⟨(pe 100214386384595),N1_10.z⟩) else (if k<99515 then ⟨(pe 177419385618176),N1_0.z⟩ else (if k<99518 then ⟨(pe 99849955177856),N1_1.z⟩ else ⟨(pe 278058107858467),N1_9.z⟩)))) else (if k<100415 then (if k<99643 then (if k<99631 then ⟨(pe 98245213818067),N1_11.z⟩ else ⟨(pe 59290391896113),N1_5.z⟩) else (if k<99675 then ⟨(pe 355263197737452),N1_1.z⟩ else ⟨(pe 177860692688894),N1_14.z⟩)) else (if k<100475 then (if k<100447 then ⟨(pe 98226698174762),N1_4.z⟩ else ⟨(pe 355183517377202),N1_1.z⟩) else (if k<100539 then ⟨(pe 97884700394347),N1_11.z⟩ else (if k<100542 then ⟨(pe 99920528080260),N1_1.z⟩ else ⟨(pe 98191848748674),N1_2.z⟩))))) else (if k<100923 then (if k<100670 then (if k<100639 then (if k<100602 then ⟨(pe 296497392799181),N1_5.z⟩ else ⟨(pe 159987289492964),N1_13.z⟩) else (if k<100667 then ⟨(pe 97887997956943),N1_11.z⟩ else ⟨(pe 352802756364939),N1_11.z⟩)) else (if k<100701 then (if k<100699 then ⟨(pe 95514412674),N1_6.z⟩ else ⟨(pe 314764947365638),N1_16.z⟩) else (if k<100729 then ⟨(pe 355184489157305),N1_1.z⟩ else (if k<100730 then ⟨(pe 355329163588185),N1_7.z⟩ else ⟨(pe 177940186363057),N1_14.z⟩)))) else (if k<101050 then (if k<100955 then (if k<100926 then ⟨(pe 298742182917920),N1_5.z⟩ else ⟨(pe 63260098863633),N1_33.z⟩) else (if k<100986 then ⟨(pe 98170285831763),N1_7.z⟩ else (if k<101046 then ⟨(pe 355191745600160),N1_2.z⟩ else ⟨(pe 63260090695473),N1_43.z⟩))) else (if k<101178 then (if k<101147 then ⟨(pe 355129994935074),N1_2.z⟩ else ⟨(pe 353164690287220),N1_1.z⟩) else (if k<101209 then ⟨(pe 295771257473554),N1_28.z⟩ else (if k<101210 then ⟨(pe 355642740735688),N1_11.z⟩ else ⟨(pe 96258454633),N1_14.z⟩)))))) else (if k<101721 then (if k<101531 then (if k<101435 then (if k<101423 then (if k<101407 then ⟨(pe 100690788506935),N1_2.z⟩ else ⟨(pe 352805054930886),N1_11.z⟩) else (if k<101431 then ⟨(pe 352744387036327),N1_11.z⟩ else ⟨(pe 0),N1_19.z⟩)) else (if k<101467 then (if k<101438 then ⟨(pe 77983057788787),N1_16.z⟩ else ⟨(pe 100167889676970),N1_4.z⟩) else (if k<101483 then ⟨(pe 97835103612416),N1_11.z⟩ else (if k<101498 then ⟨(pe 97870385665381),N1_7.z⟩ else ⟨(pe 99876673571975),N1_1.z⟩)))) else (if k<101562 then (if k<101547 then (if k<101543 then ⟨(pe 99815065596450),N1_7.z⟩ else ⟨(pe 100339853542185),N1_22.z⟩) else (if k<101550 then ⟨(pe 99920826932140),N1_11.z⟩ else (if k<101558 then ⟨(pe 98178609215331),N1_10.z⟩ else ⟨(pe 59290167302510),N1_29.z⟩))) else (if k<101659 then (if k<101610 then ⟨(pe 97835458955981),N1_11.z⟩ else ⟨(pe 296425839034043),N1_5.z⟩) else (if k<101675 then ⟨(pe 352749336884128),N1_11.z⟩ else (if k<101690 then ⟨(pe 352793440549893),N1_7.z⟩ else ⟨(pe 355280791497127),N1_1.z⟩))))) else (if k<103595 then (if k<103455 then (if k<102054 then (if k<101946 then ⟨(pe 355140381093305),N1_7.z⟩ else ⟨(pe 298874569424032),N1_5.z⟩) else (if k<102058 then ⟨(pe 98169250217583),N1_8.z⟩ else ⟨(pe 355060543324131),N1_7.z⟩)) else (if k<103479 then (if k<103471 then ⟨(pe 343789562867093),N1_1.z⟩ else ⟨(pe 91355210619584),N1_3.z⟩) else (if k<103483 then ⟨(pe 188910809675858),N1_6.z⟩ else (if k<103591 then ⟨(pe 311154942858944),N1_5.z⟩ else ⟨(pe 352428322557584),N1_4.z⟩)))) else (if k<105638 then (if k<104102 then (if k<103598 then ⟨(pe 102964845753234),N1_2.z⟩ else ⟨(pe 14766702974347),N1_14.z⟩) else (if k<104793 then ⟨(pe 353226055893360),N1_1.z⟩ else (if k<105515 then ⟨(pe 72085315246965),N1_5.z⟩ else ⟨(pe 61714984353472),N1_5.z⟩))) else (if k<106843 then (if k<105642 then ⟨(pe 150204569177250),N1_28.z⟩ else ⟨(pe 353110877791939),N1_7.z⟩) else (if k<107353 then ⟨(pe 131838976464872),N1_9.z⟩ else (if k<107551 then ⟨(pe 122557390928181),N1_20.z⟩ else ⟨(pe 300396176242681),N1_5.z⟩))))))) else (if k<109016 then (if k<108665 then (if k<107754 then (if k<107627 then (if k<107582 then (if k<107579 then ⟨(pe 309644161225447),N1_11.z⟩ else ⟨(pe 69428923774170),N1_3.z⟩) else (if k<107611 then ⟨(pe 4177857559141),N1_6.z⟩ else ⟨(pe 69428727738330),N1_2.z⟩)) else (if k<107691 then (if k<107687 then ⟨(pe 69428433684570),N1_7.z⟩ else ⟨(pe 115374821491339),N1_22.z⟩) else (if k<107694 then ⟨(pe 340151576637091),N1_11.z⟩ else (if k<107706 then ⟨(pe 309673808805783),N1_10.z⟩ else ⟨(pe 63459585664741),N1_5.z⟩)))) else (if k<108202 then (if k<107819 then (if k<107803 then ⟨(pe 300583714932481),N1_5.z⟩ else ⟨(pe 309685361253242),N1_2.z⟩) else (if k<107865 then ⟨(pe 309532159244282),N1_7.z⟩ else (if k<108198 then ⟨(pe 237063191750024),N1_19.z⟩ else ⟨(pe 69516651843880),N1_8.z⟩))) else (if k<108606 then (if k<108603 then ⟨(pe 340240429856668),N1_7.z⟩ else ⟨(pe 68441882977067),N1_3.z⟩) else (if k<108635 then ⟨(pe 98191848748674),N1_5.z⟩ else (if k<108651 then ⟨(pe 346410715176139),N1_4.z⟩ else ⟨(pe 69290320551781),N1_2.z⟩))))) else (if k<108843 then (if k<108730 then (if k<108715 then (if k<108666 then ⟨(pe 168571812880086),N1_0.z⟩ else ⟨(pe 310520758731843),N1_10.z⟩) else (if k<108718 then ⟨(pe 64491363188581),N1_5.z⟩ else ⟨(pe 93250294942301),N1_7.z⟩)) else (if k<108778 then (if k<108762 then ⟨(pe 70925665980451),N1_11.z⟩ else ⟨(pe 93251714441840),N1_22.z⟩) else (if k<108792 then ⟨(pe 94779026944023),N1_11.z⟩ else (if k<108827 then ⟨(pe 280737932410434),N1_13.z⟩ else ⟨(pe 68441686941227),N1_4.z⟩)))) else (if k<108890 then (if k<108858 then (if k<108857 then ⟨(pe 344295286885893),N1_2.z⟩ else ⟨(pe 247136134127014),N1_0.z⟩) else (if k<108875 then ⟨(pe 70916844367651),N1_10.z⟩ else (if k<108889 then ⟨(pe 57737446794872),N1_19.z⟩ else ⟨(pe 218481771430054),N1_12.z⟩))) else (if k<108906 then (if k<108905 then ⟨(pe 346274383970312),N1_10.z⟩ else ⟨(pe 162907208674728),N1_9.z⟩) else (if k<108920 then ⟨(pe 216755676279297),N1_14.z⟩ else (if k<108970 then ⟨(pe 94751579671784),N1_10.z⟩ else ⟨(pe 93972907031337),N1_1.z⟩)))))) else (if k<109385 then (if k<109234 then (if k<109146 then (if k<109114 then (if k<109032 then ⟨(pe 93970786022930),N1_1.z⟩ else ⟨(pe 181037552745599),N1_14.z⟩) else (if k<109145 then ⟨(pe 114114711001760),N1_4.z⟩ else ⟨(pe 278550237498242),N1_20.z⟩)) else (if k<109176 then (if k<109162 then ⟨(pe 346236528421443),N1_8.z⟩ else ⟨(pe 153281302914994),N1_13.z⟩) else (if k<109222 then ⟨(pe 113893962841227),N1_32.z⟩ else (if k<109226 then ⟨(pe 92262004245353),N1_8.z⟩ else ⟨(pe 339287134308887),N1_10.z⟩)))) else (if k<109296 then (if k<109272 then (if k<109240 then ⟨(pe 63342134212196),N1_29.z⟩ else ⟨(pe 290908787358477),N1_9.z⟩) else (if k<109282 then ⟨(pe 310512944542636),N1_8.z⟩ else (if k<109288 then ⟨(pe 284979092119141),N1_13.z⟩ else ⟨(pe 340729314602225),N1_10.z⟩))) else (if k<109338 then (if k<109337 then ⟨(pe 346297326776236),N1_2.z⟩ else ⟨(pe 57783229352074),N1_6.z⟩) else (if k<109354 then ⟨(pe 280017282674268),N1_28.z⟩ else (if k<109368 then ⟨(pe 346236440856451),N1_15.z⟩ else ⟨(pe 346294004724586),N1_4.z⟩))))) else (if k<109595 then (if k<109424 then (if k<109400 then (if k<109393 then ⟨(pe 58894954378813),N1_6.z⟩ else ⟨(pe 149425816168088),N1_38.z⟩) else (if k<109416 then ⟨(pe 117928156149889),N1_26.z⟩ else ⟨(pe 115035221100642),N1_10.z⟩)) else (if k<109512 then (if k<109480 then ⟨(pe 310511092325725),N1_2.z⟩ else ⟨(pe 3177166748877),N1_14.z⟩) else (if k<109520 then ⟨(pe 3238525973053),N1_14.z⟩ else (if k<109536 then ⟨(pe 173371142235612),N1_28.z⟩ else ⟨(pe 217770748471455),N1_14.z⟩)))) else (if k<109643 then (if k<109614 then (if k<109611 then ⟨(pe 63268607344593),N1_27.z⟩ else ⟨(pe 63270571415793),N1_26.z⟩) else (if k<109625 then ⟨(pe 127562926956034),N1_23.z⟩ else (if k<109626 then ⟨(pe 0),N1_36.z⟩ else ⟨(pe 63342125301204),N1_26.z⟩))) else (if k<109658 then (if k<109657 then ⟨(pe 300395850206193),N1_18.z⟩ else ⟨(pe 180919130247526),N1_19.z⟩) else (if k<109673 then ⟨(pe 308491416348048),N1_8.z⟩ else (if k<109674 then ⟨(pe 70373766200254),N1_2.z⟩ else ⟨(pe 279977217077488),N1_23.z⟩)))))))) else (if k<114336 then (if k<111779 then (if k<109880 then (if k<109752 then (if k<109734 then (if k<109722 then (if k<109707 then ⟨(pe 285814317605080),N1_28.z⟩ else ⟨(pe 63270874380273),N1_25.z⟩) else (if k<109731 then ⟨(pe 63342526283604),N1_25.z⟩ else ⟨(pe 63270580326241),N1_30.z⟩)) else (if k<109738 then (if k<109737 then ⟨(pe 70615441087377),N1_31.z⟩ else ⟨(pe 62284347262654),N1_5.z⟩) else (if k<109740 then ⟨(pe 63270580326513),N1_35.z⟩ else (if k<109746 then ⟨(pe 338273219116303),N1_7.z⟩ else ⟨(pe 63342134212196),N1_30.z⟩)))) else (if k<109835 then (if k<109794 then (if k<109770 then ⟨(pe 99069133060431),N1_5.z⟩ else ⟨(pe 117943687968272),N1_25.z⟩) else (if k<109800 then ⟨(pe 308486401752976),N1_24.z⟩ else ⟨(pe 113051946414119),N1_11.z⟩)) else (if k<109850 then (if k<109849 then ⟨(pe 63270703591473),N1_18.z⟩ else ⟨(pe 3070533125510),N1_19.z⟩) else (if k<109865 then ⟨(pe 92255080351250),N1_8.z⟩ else (if k<109866 then ⟨(pe 309483679158366),N1_2.z⟩ else ⟨(pe 130151061178802),N1_23.z⟩))))) else (if k<110244 then (if k<109992 then (if k<109912 then (if k<109897 then ⟨(pe 129652069447241),N1_28.z⟩ else ⟨(pe 219331616363128),N1_19.z⟩) else (if k<109928 then ⟨(pe 310958331358608),N1_7.z⟩ else ⟨(pe 183013005938897),N1_14.z⟩)) else (if k<110136 then (if k<110122 then ⟨(pe 69184175058747),N1_1.z⟩ else ⟨(pe 174398319535939),N1_23.z⟩) else (if k<110184 then ⟨(pe 3231131601231),N1_6.z⟩ else (if k<110242 then ⟨(pe 250334823229232),N1_13.z⟩ else ⟨(pe 340600802960517),N1_31.z⟩)))) else (if k<111655 then (if k<110304 then (if k<110248 then ⟨(pe 69385601888155),N1_8.z⟩ else ⟨(pe 340789731194247),N1_10.z⟩) else (if k<110376 then ⟨(pe 286940582268964),N1_13.z⟩ else (if k<110937 then ⟨(pe 114967123887004),N1_15.z⟩ else ⟨(pe 122275099318585),N1_20.z⟩))) else (if k<111661 then (if k<111659 then ⟨(pe 299269283821778),N1_2.z⟩ else ⟨(pe 350957667740864),N1_4.z⟩) else (if k<111662 then ⟨(pe 173343360779468),N1_0.z⟩ else (if k<111721 then ⟨(pe 1019734285381),N1_14.z⟩ else ⟨(pe 121314721256646),N1_39.z⟩)))))) else (if k<113314 then (if k<112290 then (if k<111786 then (if k<111782 then (if k<111781 then ⟨(pe 62776570009441),N1_29.z⟩ else ⟨(pe 132438204319427),N1_21.z⟩) else (if k<111785 then ⟨(pe 108890162811398),N1_10.z⟩ else ⟨(pe 291411728444108),N1_9.z⟩)) else (if k<111848 then (if k<111788 then ⟨(pe 309152504984087),N1_10.z⟩ else ⟨(pe 50123486509067),N1_14.z⟩) else (if k<111913 then ⟨(pe 124381417247859),N1_9.z⟩ else (if k<111945 then ⟨(pe 238498048494935),N1_20.z⟩ else ⟨(pe 118782918383046),N1_41.z⟩)))) else (if k<112872 then (if k<112296 then (if k<112292 then ⟨(pe 149375320096095),N1_28.z⟩ else ⟨(pe 294495890982117),N1_23.z⟩) else (if k<112352 then ⟨(pe 13063864565131),N1_14.z⟩ else (if k<112810 then ⟨(pe 168450988521196),N1_13.z⟩ else ⟨(pe 115986219782685),N1_7.z⟩))) else (if k<112984 then (if k<112969 then ⟨(pe 112844196386613),N1_2.z⟩ else ⟨(pe 157718183668832),N1_20.z⟩) else (if k<113000 then ⟨(pe 116792955263615),N1_5.z⟩ else (if k<113256 then ⟨(pe 123957008215732),N1_9.z⟩ else ⟨(pe 246587441436581),N1_0.z⟩))))) else (if k<113600 then (if k<113448 then (if k<113320 then (if k<113316 then ⟨(pe 148951909413906),N1_28.z⟩ else ⟨(pe 91175151114480),N1_1.z⟩) else (if k<113376 then ⟨(pe 12102317685547),N1_14.z⟩ else ⟨(pe 115275152498349),N1_11.z⟩)) else (if k<113488 then (if k<113480 then ⟨(pe 92491503072789),N1_1.z⟩ else ⟨(pe 338473360361381),N1_1.z⟩) else (if k<113504 then ⟨(pe 310493449100125),N1_5.z⟩ else (if k<113568 then ⟨(pe 327020341044432),N1_7.z⟩ else ⟨(pe 107576522382748),N1_1.z⟩)))) else (if k<113828 then (if k<113706 then (if k<113705 then ⟨(pe 101507181947540),N1_1.z⟩ else ⟨(pe 10907274315454),N1_6.z⟩) else (if k<113768 then ⟨(pe 278289500030469),N1_23.z⟩ else (if k<113826 then ⟨(pe 132627055295925),N1_21.z⟩ else ⟨(pe 331717732936899),N1_31.z⟩))) else (if k<113888 then (if k<113832 then ⟨(pe 151324914174040),N1_28.z⟩ else ⟨(pe 335850599290919),N1_10.z⟩) else (if k<113960 then ⟨(pe 344413301301872),N1_22.z⟩ else (if k<114216 then ⟨(pe 167106973473543),N1_13.z⟩ else ⟨(pe 34848632454334),N1_14.z⟩))))))) else (if k<117082 then (if k<115867 then (if k<115545 then (if k<115031 then (if k<114783 then (if k<114751 then ⟨(pe 337073169827565),N1_10.z⟩ else ⟨(pe 147144502133139),N1_9.z⟩) else (if k<114975 then ⟨(pe 200406459053922),N1_14.z⟩ else ⟨(pe 162458939985091),N1_10.z⟩)) else (if k<115037 then (if k<115035 then ⟨(pe 22557556786768),N1_14.z⟩ else ⟨(pe 293307621835195),N1_10.z⟩) else (if k<115479 then ⟨(pe 200406639518850),N1_14.z⟩ else (if k<115541 then ⟨(pe 162522429356363),N1_1.z⟩ else ⟨(pe 37890681858293),N1_1.z⟩)))) else (if k<115774 then (if k<115759 then (if k<115743 then ⟨(pe 221799145607575),N1_13.z⟩ else ⟨(pe 0),N1_16.z⟩) else (if k<115767 then ⟨(pe 84959857487379),N1_10.z⟩ else (if k<115771 then ⟨(pe 293290085187703),N1_4.z⟩ else ⟨(pe 37605439461580),N1_11.z⟩))) else (if k<115803 then (if k<115799 then ⟨(pe 22653902299539),N1_19.z⟩ else ⟨(pe 37843096390403),N1_1.z⟩) else (if k<115855 then ⟨(pe 324968414419027),N1_11.z⟩ else (if k<115863 then ⟨(pe 278002652458498),N1_14.z⟩ else ⟨(pe 293300883563075),N1_11.z⟩))))) else (if k<116057 then (if k<115894 then (if k<115883 then (if k<115879 then ⟨(pe 84843374390419),N1_1.z⟩ else ⟨(pe 293290282194423),N1_10.z⟩) else (if k<115886 then ⟨(pe 355633829768129),N1_14.z⟩ else ⟨(pe 200478384511122),N1_14.z⟩)) else (if k<115991 then (if k<115983 then ⟨(pe 162452757229188),N1_2.z⟩ else ⟨(pe 215862096803011),N1_9.z⟩) else (if k<115995 then ⟨(pe 84775105987365),N1_11.z⟩ else (if k<115997 then ⟨(pe 230749057902690),N1_4.z⟩ else ⟨(pe 278057354116291),N1_19.z⟩)))) else (if k<116827 then (if k<116390 then (if k<116247 then ⟨(pe 324627299507316),N1_2.z⟩ else ⟨(pe 296399616995235),N1_5.z⟩) else (if k<116767 then ⟨(pe 277932043164402),N1_6.z⟩ else (if k<116795 then ⟨(pe 353172724945727),N1_14.z⟩ else ⟨(pe 37667097188587),N1_1.z⟩))) else (if k<117019 then (if k<117015 then ⟨(pe 160433268229134),N1_11.z⟩ else ⟨(pe 83335250642385),N1_2.z⟩) else (if k<117075 then ⟨(pe 85273361232703),N1_4.z⟩ else (if k<117081 then ⟨(pe 278480844678441),N1_19.z⟩ else ⟨(pe 160432894013557),N1_11.z⟩)))))) else (if k<119943 then (if k<119063 then (if k<117787 then (if k<117592 then (if k<117585 then ⟨(pe 216280169602521),N1_9.z⟩ else ⟨(pe 83276904818062),N1_22.z⟩) else (if k<117783 then ⟨(pe 112135227953971),N1_13.z⟩ else ⟨(pe 37847507196803),N1_7.z⟩)) else (if k<117818 then (if k<117803 then ⟨(pe 37631418265894),N1_11.z⟩ else ⟨(pe 37107410752741),N1_1.z⟩) else (if k<117926 then ⟨(pe 85087239712775),N1_7.z⟩ else (if k<117930 then ⟨(pe 144721971508100),N1_13.z⟩ else ⟨(pe 290895375322819),N1_1.z⟩)))) else (if k<119823 then (if k<119129 then (if k<119125 then ⟨(pe 295621942532431),N1_1.z⟩ else ⟨(pe 88282674722243),N1_1.z⟩) else (if k<119573 then ⟨(pe 54329942506855),N1_13.z⟩ else (if k<119633 then ⟨(pe 46867169405193),N1_34.z⟩ else ⟨(pe 283986233301006),N1_24.z⟩))) else (if k<119835 then (if k<119831 then ⟨(pe 171473898870061),N1_14.z⟩ else ⟨(pe 159882515116011),N1_11.z⟩) else (if k<119847 then ⟨(pe 40396854512659),N1_7.z⟩ else (if k<119851 then ⟨(pe 224206090815952),N1_4.z⟩ else ⟨(pe 322781793511250),N1_2.z⟩))))) else (if k<123947 then (if k<120071 then (if k<119973 then (if k<119971 then ⟨(pe 159882868040897),N1_11.z⟩ else ⟨(pe 174727806162576),N1_19.z⟩) else (if k<119974 then ⟨(pe 145043818680336),N1_9.z⟩ else ⟨(pe 88126652421799),N1_11.z⟩)) else (if k<120484 then (if k<120085 then ⟨(pe 159592675898263),N1_1.z⟩ else ⟨(pe 43175890617769),N1_7.z⟩) else (if k<123225 then ⟨(pe 156293876335451),N1_5.z⟩ else (if k<123931 then ⟨(pe 247399998367650),N1_6.z⟩ else ⟨(pe 10147489722329),N1_5.z⟩)))) else (if k<125994 then (if k<124074 then (if k<124070 then ⟨(pe 34145309324734),N1_1.z⟩ else ⟨(pe 138372566351780),N1_13.z⟩) else (if k<125272 then ⟨(pe 173320937754172),N1_1.z⟩ else (if k<125776 then ⟨(pe 314513519843286),N1_5.z⟩ else ⟨(pe 310493449100125),N1_6.z⟩))) else (if k<128162 then (if k<126114 then ⟨(pe 211876220336517),N1_34.z⟩ else ⟨(pe 207032267372542),N1_24.z⟩) else (if k<128164 then ⟨(pe 279158759747198),N1_22.z⟩ else (if k<128672 then ⟨(pe 198025373974308),N1_13.z⟩ else ⟨(pe 169947468926251),N1_6.z⟩)))))))))))
def look2 (k:ℕ):BaseWitness (CH 2) 8 (AP 2):=(if k<88920 then (if k<56272 then (if k<52177 then (if k<52057 then (if k<51942 then (if k<44710 then ⟨(pe 0),N2_8.z⟩ else (if k<51894 then ⟨(pe 61257279283200),N2_8.z⟩ else ⟨(pe 200653608162051),N2_5.z⟩)) else (if k<51956 then ⟨(pe 198959865187491),N2_5.z⟩ else (if k<52053 then ⟨(pe 199095126630369),N2_6.z⟩ else ⟨(pe 198616109320679),N2_2.z⟩))) else (if k<52084 then (if k<52060 then ⟨(pe 0),N2_4.z⟩ else (if k<52081 then ⟨(pe 198616109320662),N2_2.z⟩ else ⟨(pe 198616111548359),N2_2.z⟩)) else (if k<52134 then (if k<52088 then ⟨(pe 199094983773249),N2_6.z⟩ else ⟨(pe 198598270059222),N2_2.z⟩) else (if k<52148 then ⟨(pe 200442190191651),N2_5.z⟩ else ⟨(pe 199098361221729),N2_6.z⟩)))) else (if k<52916 then (if k<52196 then (if k<52180 then ⟨(pe 198598468322759),N2_2.z⟩ else (if k<52184 then ⟨(pe 199095375844929),N2_6.z⟩ else ⟨(pe 198615913284822),N2_2.z⟩)) else (if k<52208 then ⟨(pe 199166777729889),N2_6.z⟩ else (if k<52902 then ⟨(pe 199095374359809),N2_6.z⟩ else ⟨(pe 277164141359195),N2_1.z⟩))) else (if k<56145 then (if k<52964 then ⟨(pe 198898305878075),N2_2.z⟩ else (if k<53156 then ⟨(pe 198880662652475),N2_2.z⟩ else ⟨(pe 200150974895675),N2_2.z⟩)) else (if k<56152 then (if k<56148 then ⟨(pe 61451850089040),N2_4.z⟩ else ⟨(pe 199189518608175),N2_2.z⟩) else (if k<56176 then ⟨(pe 61451850089349),N2_4.z⟩ else ⟨(pe 199180500959535),N2_2.z⟩))))) else (if k<78171 then (if k<61092 then (if k<60084 then (if k<59046 then ⟨(pe 198757063545135),N2_2.z⟩ else (if k<60070 then ⟨(pe 10868226969600),N2_8.z⟩ else ⟨(pe 247735241058446),N2_1.z⟩)) else (if k<60132 then ⟨(pe 195934540258766),N2_2.z⟩ else (if k<60324 then ⟨(pe 195916897033166),N2_2.z⟩ else ⟨(pe 197187209276366),N2_2.z⟩))) else (if k<71513 then (if k<70491 then ⟨(pe 64488312681539),N2_4.z⟩ else (if k<71003 then ⟨(pe 0),N2_0.z⟩ else ⟨(pe 0),N2_1.z⟩)) else (if k<72537 then (if k<72027 then ⟨(pe 74692639564),N2_2.z⟩ else ⟨(pe 0),N2_2.z⟩) else (if k<73049 then ⟨(pe 74692639564),N2_1.z⟩ else ⟨(pe 0),N2_5.z⟩)))) else (if k<80217 then (if k<79131 then (if k<78681 then ⟨(pe 1199739340800),N2_1.z⟩ else (if k<78939 then ⟨(pe 992140370764),N2_2.z⟩ else ⟨(pe 0),N2_3.z⟩)) else (if k<79179 then ⟨(pe 115839360),N2_3.z⟩ else (if k<79193 then ⟨(pe 116696160),N2_3.z⟩ else ⟨(pe 0),N2_6.z⟩))) else (if k<86873 then (if k<84825 then ⟨(pe 211718707200),N2_5.z⟩ else (if k<86363 then ⟨(pe 15394893535564),N2_3.z⟩ else ⟨(pe 16302340454400),N2_2.z⟩)) else (if k<88409 then (if k<87385 then ⟨(pe 16588751801164),N2_1.z⟩ else ⟨(pe 16302340454400),N2_5.z⟩) else (if k<88913 then ⟨(pe 14894803135444),N2_6.z⟩ else ⟨(pe 14918873962444),N2_3.z⟩)))))) else (if k<117488 then (if k<117084 then (if k<104793 then (if k<102747 then (if k<94553 then ⟨(pe 14918874075324),N2_3.z⟩ else (if k<101209 then ⟨(pe 1693749657600),N2_5.z⟩ else ⟨(pe 89496441055564),N2_3.z⟩)) else (if k<103257 then ⟨(pe 90897898291200),N2_2.z⟩ else (if k<103769 then ⟨(pe 91254882540364),N2_1.z⟩ else ⟨(pe 90897898291200),N2_5.z⟩))) else (if k<110937 then (if k<105297 then ⟨(pe 88996350655444),N2_6.z⟩ else (if k<105304 then ⟨(pe 89020421482444),N2_3.z⟩ else ⟨(pe 89020421595324),N2_3.z⟩)) else (if k<117077 then (if k<115545 then ⟨(pe 61468997990400),N2_5.z⟩ else ⟨(pe 35861035231564),N2_3.z⟩) else (if k<117081 then ⟨(pe 83320825749388),N2_2.z⟩ else ⟨(pe 83071239077044),N2_6.z⟩)))) else (if k<117208 then (if k<117112 then (if k<117105 then ⟨(pe 84564376875196),N2_2.z⟩ else (if k<117108 then ⟨(pe 83320819067215),N2_2.z⟩ else ⟨(pe 56809297767379),N2_4.z⟩)) else (if k<117201 then ⟨(pe 84564372419887),N2_2.z⟩ else (if k<117204 then ⟨(pe 83320820552913),N2_2.z⟩ else ⟨(pe 56809299260659),N2_4.z⟩))) else (if k<117414 then (if k<117232 then ⟨(pe 84564373905041),N2_2.z⟩ else (if k<117364 then ⟨(pe 58882376784409),N2_4.z⟩ else ⟨(pe 290599412168234),N2_3.z⟩)) else (if k<117460 then (if k<117428 then ⟨(pe 293066209854314),N2_2.z⟩ else ⟨(pe 84614753288234),N2_1.z⟩) else (if k<117476 then ⟨(pe 83134602499754),N2_3.z⟩ else ⟨(pe 292407842792234),N2_1.z⟩))))) else (if k<117728 then (if k<117604 then (if k<117586 then (if k<117556 then ⟨(pe 293421953671274),N2_3.z⟩ else (if k<117585 then ⟨(pe 290601372526634),N2_3.z⟩ else ⟨(pe 0),N2_7.z⟩)) else (if k<117588 then ⟨(pe 0),N2_9.z⟩ else (if k<117592 then ⟨(pe 68684229619),N2_7.z⟩ else ⟨(pe 309),N2_7.z⟩))) else (if k<117668 then (if k<117616 then ⟨(pe 293419387726634),N2_3.z⟩ else (if k<117652 then ⟨(pe 68684238649),N2_7.z⟩ else ⟨(pe 290601292330154),N2_3.z⟩)) else (if k<117700 then (if k<117680 then ⟨(pe 85770384565034),N2_1.z⟩ else ⟨(pe 85911155776874),N2_3.z⟩) else (if k<117712 then ⟨(pe 84823451261354),N2_3.z⟩ else ⟨(pe 68685732509),N2_7.z⟩)))) else (if k<121172 then (if k<119129 then (if k<118436 then ⟨(pe 83132347744874),N2_3.z⟩ else (if k<118608 then ⟨(pe 37190328666875),N2_0.z⟩ else ⟨(pe 62049087049),N2_9.z⟩)) else (if k<119640 then (if k<119633 then ⟨(pe 31408862297044),N2_6.z⟩ else ⟨(pe 31432933124044),N2_3.z⟩) else (if k<121169 then ⟨(pe 31432933236924),N2_3.z⟩ else ⟨(pe 40137136447444),N2_6.z⟩))) else (if k<121296 then (if k<121176 then ⟨(pe 39327440490556),N2_2.z⟩ else (if k<121200 then ⟨(pe 38840069025479),N2_6.z⟩ else ⟨(pe 83602816624687),N2_2.z⟩)) else (if k<125604 then (if k<121680 then ⟨(pe 83602818109841),N2_2.z⟩ else ⟨(pe 141641131959),N2_7.z⟩) else (if k<125776 then ⟨(pe 34226563047566),N2_0.z⟩ else ⟨(pe 3238125989596),N2_9.z⟩)))))))

def vertexKey (S:Finset (Fin 17)):ℕ:=∑i∈S,2^i.val
def firstFive:Finset (Fin 17):={0,1,2,3,4}
def tailTwelve:Finset (Fin 17):={5,6,7,8,9,10,11,12,13,14,15,16}
def tail_eq:tailTwelve=univ\firstFive:=by decide +kernel
def five_power:firstFive.powerset={∅,{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_0:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain (∅:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_1:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_2:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({1}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_3:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,1}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_4:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_5:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_6:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({1,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_7:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,1,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_8:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_9:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_10:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({1,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_11:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,1,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_12:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_13:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_14:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({1,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_15:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,1,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_16:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_17:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_18:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({1,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_19:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,1,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_20:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_21:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_22:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({1,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_23:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,1,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_24:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_25:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_26:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({1,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_27:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,1,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_28:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_29:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_30:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({1,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d0_31:baseDomain (CH 0) 8 (AP 0) vertexKey look0 (partDomain ({0,1,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
def places0:∀S:Finset (Fin 17),S.card=9→(baseEdges S (CH 0)).card≤8→
  S.map (look0 (vertexKey S)).perm=(look0 (vertexKey S)).point.vertices∧
  (baseEdges S (CH 0)).map (look0 (vertexKey S)).perm.sym2Map=(look0 (vertexKey S)).point.base:=by
 apply property_of_domains 9 firstFive
 intro I hi
 have hm:I∈firstFive.powerset:=mem_powerset.mpr hi
 rw[five_power] at hm
 simp only[mem_insert,mem_singleton] at hm
 rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_0)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_1)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_2)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_3)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_4)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_5)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_6)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_7)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_8)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_9)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_10)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_11)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_12)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_13)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_14)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_15)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_16)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_17)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_18)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_19)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_20)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_21)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_22)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_23)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_24)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_25)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_26)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_27)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_28)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_29)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_30)
 · simpa only[tail_eq] using (baseDomain_sound (CH 0) 8 (AP 0) vertexKey look0 _ d0_31)
def data0:∀S:Finset (Fin 17),S.card=9→∀F:Finset (Sym2 (Fin 17)),
 (CH 0).edgeFinset∩S.sym2⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩S.sym2→F.card=8→
 AP 0 (sparseSignature S (fromEdgeSet (F:Set (Sym2 (Fin 17))))):=baseCertificate_sound (CH 0) 9 8 (AP 0) vertexKey look0 places0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_0:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain (∅:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_1:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_2:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({1}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_3:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,1}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_4:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_5:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_6:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({1,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_7:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,1,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_8:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_9:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_10:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({1,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_11:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,1,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_12:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_13:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_14:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({1,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_15:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,1,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_16:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_17:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_18:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({1,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_19:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,1,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_20:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_21:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_22:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({1,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_23:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,1,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_24:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_25:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_26:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({1,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_27:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,1,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_28:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_29:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_30:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({1,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d1_31:baseDomain (CH 1) 8 (AP 1) vertexKey look1 (partDomain ({0,1,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
def places1:∀S:Finset (Fin 17),S.card=9→(baseEdges S (CH 1)).card≤8→
  S.map (look1 (vertexKey S)).perm=(look1 (vertexKey S)).point.vertices∧
  (baseEdges S (CH 1)).map (look1 (vertexKey S)).perm.sym2Map=(look1 (vertexKey S)).point.base:=by
 apply property_of_domains 9 firstFive
 intro I hi
 have hm:I∈firstFive.powerset:=mem_powerset.mpr hi
 rw[five_power] at hm
 simp only[mem_insert,mem_singleton] at hm
 rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_0)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_1)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_2)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_3)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_4)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_5)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_6)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_7)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_8)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_9)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_10)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_11)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_12)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_13)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_14)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_15)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_16)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_17)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_18)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_19)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_20)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_21)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_22)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_23)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_24)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_25)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_26)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_27)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_28)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_29)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_30)
 · simpa only[tail_eq] using (baseDomain_sound (CH 1) 8 (AP 1) vertexKey look1 _ d1_31)
def data1:∀S:Finset (Fin 17),S.card=9→∀F:Finset (Sym2 (Fin 17)),
 (CH 1).edgeFinset∩S.sym2⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩S.sym2→F.card=8→
 AP 1 (sparseSignature S (fromEdgeSet (F:Set (Sym2 (Fin 17))))):=baseCertificate_sound (CH 1) 9 8 (AP 1) vertexKey look1 places1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_0:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain (∅:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_1:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_2:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({1}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_3:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,1}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_4:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_5:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_6:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({1,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_7:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,1,2}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_8:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_9:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_10:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({1,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_11:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,1,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_12:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_13:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_14:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({1,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_15:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,1,2,3}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_16:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_17:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_18:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({1,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_19:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,1,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_20:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_21:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_22:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({1,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_23:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,1,2,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_24:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_25:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_26:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({1,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_27:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,1,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_28:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_29:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_30:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({1,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d2_31:baseDomain (CH 2) 8 (AP 2) vertexKey look2 (partDomain ({0,1,2,3,4}:Finset (Fin 17)) tailTwelve 9 (by decide +kernel)):=by unfold baseDomain; decide +kernel
def places2:∀S:Finset (Fin 17),S.card=9→(baseEdges S (CH 2)).card≤8→
  S.map (look2 (vertexKey S)).perm=(look2 (vertexKey S)).point.vertices∧
  (baseEdges S (CH 2)).map (look2 (vertexKey S)).perm.sym2Map=(look2 (vertexKey S)).point.base:=by
 apply property_of_domains 9 firstFive
 intro I hi
 have hm:I∈firstFive.powerset:=mem_powerset.mpr hi
 rw[five_power] at hm
 simp only[mem_insert,mem_singleton] at hm
 rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_0)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_1)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_2)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_3)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_4)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_5)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_6)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_7)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_8)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_9)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_10)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_11)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_12)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_13)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_14)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_15)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_16)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_17)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_18)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_19)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_20)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_21)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_22)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_23)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_24)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_25)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_26)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_27)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_28)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_29)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_30)
 · simpa only[tail_eq] using (baseDomain_sound (CH 2) 8 (AP 2) vertexKey look2 _ d2_31)
def data2:∀S:Finset (Fin 17),S.card=9→∀F:Finset (Sym2 (Fin 17)),
 (CH 2).edgeFinset∩S.sym2⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩S.sym2→F.card=8→
 AP 2 (sparseSignature S (fromEdgeSet (F:Set (Sym2 (Fin 17))))):=baseCertificate_sound (CH 2) 9 8 (AP 2) vertexKey look2 places2
theorem sparse_bound (data0:∀S:Finset (Fin 17),S.card=9→∀F:Finset (Sym2 (Fin 17)),
 (CH 0).edgeFinset∩S.sym2⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩S.sym2→F.card=8→
 AP 0 (sparseSignature S (fromEdgeSet (F:Set (Sym2 (Fin 17))))))
(data1:∀S:Finset (Fin 17),S.card=9→∀F:Finset (Sym2 (Fin 17)),
 (CH 1).edgeFinset∩S.sym2⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩S.sym2→F.card=8→
 AP 1 (sparseSignature S (fromEdgeSet (F:Set (Sym2 (Fin 17))))))
(data2:∀S:Finset (Fin 17),S.card=9→∀F:Finset (Sym2 (Fin 17)),
 (CH 2).edgeFinset∩S.sym2⊆F→F⊆(⊤:SimpleGraph (Fin 17)).edgeFinset∩S.sym2→F.card=8→
 AP 2 (sparseSignature S (fromEdgeSet (F:Set (Sym2 (Fin 17)))))) :
 let C (a:Fin 3):SimpleGraph (Fin 17):=host (masks a)
 ∀f:Fin 3→Fin 9↪Fin 17,let D:=⨅a,(C a)ᶜ.comap (f a)
 D.Connected→D.edgeSet.ncard≤27:=by
 intro C f D _
 classical
 by_contra hg
 have hg:27<D.edgeSet.ncard:=Nat.lt_of_not_ge hg
 have hge:28≤D.edgeFinset.card:=by
  rw[←coe_edgeFinset,Set.ncard_coe_finset] at hg
  exact hg
 obtain ⟨E,hED,hE⟩:=edge_subset_small D hge
 have hec:E.edgeFinset.card=28:=by
  rw[←coe_edgeFinset,Set.ncard_coe_finset] at hE
  exact hE
 have hcc:Eᶜ.edgeFinset.card=8:=by
  rw[complement_edge_count,hec]
  decide
 have h0:(CH 0).comap (f 0)≤Eᶜ:=by
  rw[CH_eq]
  exact complement_lower E _ (f 0) (hED.trans (iInf_le (fun a=>(C a)ᶜ.comap (f a)) 0))
 have h1:(CH 1).comap (f 1)≤Eᶜ:=by
  rw[CH_eq]
  exact complement_lower E _ (f 1) (hED.trans (iInf_le (fun a=>(C a)ᶜ.comap (f a)) 1))
 have h2:(CH 2).comap (f 2)≤Eᶜ:=by
  rw[CH_eq]
  exact complement_lower E _ (f 2) (hED.trans (iInf_le (fun a=>(C a)ᶜ.comap (f a)) 2))
 have a:=sparse_invariants_of_supergraph Eᶜ (CH 0) (f 0) 8 (AP 0) data0 h0 hcc
 have b:=sparse_invariants_of_supergraph Eᶜ (CH 1) (f 1) 8 (AP 1) data1 h1 hcc
 have c:=sparse_invariants_of_supergraph Eᶜ (CH 2) (f 2) 8 (AP 2) data2 h2 hcc
 exact c ⟨a,b⟩
end Problem14

theorem OMA.solution:OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1.H2:=Problem14.sparse_bound Problem14.data0 Problem14.data1 Problem14.data2
