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

def pairCache {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] (v : V) : Finset (Finset V) :=
  ((S.filter (B.Adj v)).powersetCard 2).filter (fun T => B.IsClique (T : Set V))

def Survive {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset (Sym2 V)) (v : V) (T : Finset V) : Prop :=
  (∀ w ∈ T, s(v,w) ∉ R) ∧ (fromEdgeSet (R : Set (Sym2 V)))ᶜ.IsClique (T : Set V)

instance {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset (Sym2 V)) (v : V) (T : Finset V) : Decidable (Survive R v T) := by
  unfold Survive
  infer_instance

lemma neighbors_delete_cache {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj]
    (R : Finset (Sym2 V)) (v : V) :
    S.filter ((B.deleteEdges (R : Set (Sym2 V))).Adj v) =
      (S.filter (B.Adj v)).filter (fun w => s(v,w) ∉ R) := by
  ext w
  simp only [mem_filter, deleteEdges_adj, Finset.mem_coe]
  exact and_assoc.symm

lemma pairs_delete_cache {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj]
    (R : Finset (Sym2 V)) (v : V) :
    ((S.filter ((B.deleteEdges (R : Set (Sym2 V))).Adj v)).powersetCard 2).filter
        (fun (T : Finset V) => (B.deleteEdges (R : Set (Sym2 V))).IsClique (T : Set V)) =
      (pairCache S B v).filter (Survive R v) := by
  ext T
  simp only [mem_filter, mem_powersetCard, pairCache, Survive]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hc⟩
    refine ⟨⟨⟨?_, hcard⟩, ?_⟩, ?_, ?_⟩
    · intro w hw
      have h := mem_filter.mp (hsub hw)
      exact mem_filter.mpr ⟨h.1, (deleteEdges_adj.mp h.2).1⟩
    · intro i hi j hj hij
      exact (deleteEdges_adj.mp (hc hi hj hij)).1
    · intro w hw
      exact (deleteEdges_adj.mp (mem_filter.mp (hsub hw)).2).2
    · intro i hi j hj hij
      refine (compl_adj _ _ _).mpr ⟨hij, ?_⟩
      intro hr
      exact (deleteEdges_adj.mp (hc hi hj hij)).2 ((fromEdgeSet_adj _).mp hr).1
  · rintro ⟨⟨⟨hsub, hcard⟩, hc⟩, hn, hr⟩
    refine ⟨⟨?_, hcard⟩, ?_⟩
    · intro w hw
      have h := mem_filter.mp (hsub hw)
      exact mem_filter.mpr ⟨h.1, deleteEdges_adj.mpr ⟨h.2, hn w hw⟩⟩
    · intro i hi j hj hij
      refine deleteEdges_adj.mpr ⟨hc hi hj hij, ?_⟩
      intro he
      exact ((compl_adj _ _ _).mp (hr hi hj hij)).2 ((fromEdgeSet_adj _).mpr ⟨he, hij⟩)

def cacheEmbedding {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] :
    V ↪ V × Finset V × Finset (Finset V) where
  toFun v := (v, S.filter (B.Adj v), pairCache S B v)
  inj' := fun _ _ h => congrArg Prod.fst h

def cachedData {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] :
    Finset (V × Finset V × Finset (Finset V)) := S.map (cacheEmbedding S B)

def cachedSignature {V : Type*} [Fintype V] [DecidableEq V]
    (data : Finset (V × Finset V × Finset (Finset V))) (R : Finset (Sym2 V)) : ℕ × ℕ :=
  (∑ d ∈ data, ((d.2.1.filter (fun w => s(d.1,w) ∉ R)).card)^3,
    ∑ d ∈ data, ((d.2.2.filter (Survive R d.1)).card)^2)

lemma cachedSignature_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] (R : Finset (Sym2 V)) :
    cachedSignature (cachedData S B) R =
      (degreeCube S (B.deleteEdges (R : Set (Sym2 V))),
        triangleMoment S (B.deleteEdges (R : Set (Sym2 V)))) := by
  dsimp only [cachedSignature, cachedData]
  rw [sum_map, sum_map]
  apply Prod.ext
  · apply sum_congr rfl
    intro v _
    change ((S.filter (B.Adj v)).filter (fun w => s(v,w) ∉ R)).card ^ 3 =
      (S.filter ((B.deleteEdges (R : Set (Sym2 V))).Adj v)).card ^ 3
    rw [neighbors_delete_cache]
  · apply sum_congr rfl
    intro v _
    change ((pairCache S B v).filter (Survive R v)).card ^ 2 =
      (((S.filter ((B.deleteEdges (R : Set (Sym2 V))).Adj v)).powersetCard 2).filter
        (fun (T : Finset V) => (B.deleteEdges (R : Set (Sym2 V))).IsClique (T : Set V))).card ^ 2
    rw [pairs_delete_cache]

def inducedEdges {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] : Finset (Sym2 V) :=
  S.sym2.filter (fun e => e ∈ B.edgeSet)

lemma inducedEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] :
    inducedEdges S B = B.edgeFinset ∩ S.sym2 := by
  ext e
  simp only [inducedEdges, mem_filter, mem_inter, mem_edgeFinset]
  exact and_comm

def edgeInside {V : Type*} [DecidableEq V] (T : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨(fun i j => decide (i ∈ T) && decide (j ∈ T)),
    fun i j => Bool.and_comm _ _⟩

def survives {V : Type*} [DecidableEq V] (R : Finset (Sym2 V)) (T : Finset V) : Prop :=
  ∀ e ∈ R, edgeInside T e = false

instance {V : Type*} [DecidableEq V] (R : Finset (Sym2 V)) (T : Finset V) :
    Decidable (survives R T) := by unfold survives; infer_instance

lemma survives_iff {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (R : Finset (Sym2 V))
    (hR : R ⊆ B.edgeFinset) (T : Finset V) :
    (fromEdgeSet (R : Set (Sym2 V)))ᶜ.IsClique (T : Set V) ↔ survives R T := by
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := (B.ne_of_adj (show B.Adj i j from mem_edgeFinset.mp (hR he)))
      cases hi : edgeInside T s(i,j) with
      | false => rfl
      | true =>
        have hit : i ∈ T ∧ j ∈ T := by simpa [edgeInside] using hi
        exact False.elim ((h hit.1 hit.2 hij).2 ⟨he,hij⟩)
  · intro h i hi j hj hij
    refine ⟨hij, ?_⟩
    intro hr
    have bad := h s(i,j) hr.1
    have hb : ¬ (i ∈ T ∧ j ∈ T) := by simpa [edgeInside] using bad
    exact hb ⟨hi,hj⟩

lemma survive_insert_iff {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset (Sym2 V)) (v : V) (T : Finset V) (hv : v ∉ T) :
    Survive R v T ↔ (fromEdgeSet (R : Set (Sym2 V)))ᶜ.IsClique ((insert v T : Finset V) : Set V) := by
  rw [Finset.coe_insert, isClique_insert_of_notMem hv]
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨hc, ?_⟩
    intro w hw
    have hne : v ≠ w := fun h => hv (h.symm ▸ hw)
    exact ⟨hne, fun h => hn w hw h.1⟩
  · rintro ⟨hc, hn⟩
    refine ⟨?_, hc⟩
    intro w hw hr
    exact (hn w hw).2 ⟨hr, (hn w hw).1⟩

lemma pairCache_survivors {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj]
    (R : Finset (Sym2 V)) (hR : R ⊆ B.edgeFinset) (v : V) :
    (pairCache S B v).filter (Survive R v) =
      (pairCache S B v).filter (fun T => survives R (insert v T)) := by
  apply filter_congr
  intro T hT
  have hv : v ∉ T := by
    intro hv
    have hN := (mem_powersetCard.mp (mem_filter.mp hT).1).1 hv
    exact B.ne_of_adj (mem_filter.mp hN).2 rfl
  rw [survive_insert_iff R v T hv, survives_iff B R hR]

def endpointSignature {V : Type*} [Fintype V] [DecidableEq V]
    (data : Finset (V × Finset V × Finset (Finset V))) (R : Finset (Sym2 V)) : ℕ × ℕ :=
  (∑ d ∈ data, ((d.2.1.filter (fun w => s(d.1,w) ∉ R)).card)^3,
    ∑ d ∈ data, ((d.2.2.filter (fun T => survives R (insert d.1 T))).card)^2)

lemma endpointSignature_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] (R : Finset (Sym2 V))
    (hR : R ⊆ B.edgeFinset) :
    endpointSignature (cachedData S B) R =
      (degreeCube S (B.deleteEdges (R : Set (Sym2 V))),
        triangleMoment S (B.deleteEdges (R : Set (Sym2 V)))) := by
  rw [← cachedSignature_eq]
  apply Prod.ext
  · rfl
  · dsimp only [endpointSignature, cachedSignature, cachedData]
    rw [sum_map, sum_map]
    apply sum_congr rfl
    intro v _
    change ((pairCache S B v).filter (fun T => survives R (insert v T))).card ^ 2 =
      ((pairCache S B v).filter (Survive R v)).card ^ 2
    rw [pairCache_survivors S B R hR]

lemma cachedBad_iff {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (q ≤ (inducedEdges S B).card ∧
      (((inducedEdges S B).powersetCard ((inducedEdges S B).card - q)).filter
        (fun (R : Finset (Sym2 V)) => P (endpointSignature (cachedData S B) R))).Nonempty) ↔
    (q ≤ (B.edgeFinset ∩ S.sym2).card ∧
      (((B.edgeFinset ∩ S.sym2).powersetCard ((B.edgeFinset ∩ S.sym2).card - q)).filter
        (fun (R : Finset (Sym2 V)) => P (degreeCube S (B.deleteEdges (R : Set (Sym2 V))),
          triangleMoment S (B.deleteEdges (R : Set (Sym2 V)))))).Nonempty) := by
  rw [inducedEdges_eq]
  apply and_congr_right
  intro _
  simp only [filter_nonempty_iff]
  apply exists_congr
  intro R
  apply and_congr_right
  intro hR
  rw [endpointSignature_eq S B R ((mem_powersetCard.mp hR).1.trans inter_subset_left)]

def quickBad {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] : Prop :=
  q ≤ (inducedEdges S B).card ∧
    (((inducedEdges S B).powersetCard ((inducedEdges S B).card - q)).filter
      (fun (R : Finset (Sym2 V)) => P (endpointSignature (cachedData S B) R))).Nonempty

lemma quickBad_graph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B D : SimpleGraph V) [dB : DecidableRel B.Adj]
    [dD : DecidableRel D.Adj] (q : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (h : B = D) : quickBad S B q P ↔ quickBad S D q P := by
  cases h
  have hd : dB = dD := Subsingleton.elim _ _
  cases hd
  rfl

end Problem14



namespace Problem14
open SimpleGraph Finset
def host (mask : ℕ) : SimpleGraph (Fin 17) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val * 17 + (max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

instance (mask : ℕ) : DecidableRel (host mask).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def host0 : ℕ := 3794289654249960540213394811365649999491732653694874493236865398263569676450744992
def host1 : ℕ := 3794304128205901233965105136443933563551981921148588106415553686027566907782081184
def host2 : ℕ := 165643176072884037276740330230205787895060569518802011647374886495636132

def spectrum0 : List (ℕ × ℕ) := [(2198, 1176), (2198, 1255), (2234, 1334), (2234, 1350), (2234, 1364), (2234, 1378), (2240, 1368), (2270, 1309), (2270, 1443), (2270, 1459), (2270, 1479), (2270, 1507), (2276, 1414), (2276, 1418), (2276, 1463), (2300, 1584), (2300, 1644), (2312, 1436), (2312, 1491), (2312, 1556), (2312, 1558), (2312, 1566), (2312, 1576), (2312, 1590), (2342, 1667), (2348, 1523), (2348, 1579), (2348, 1669), (2348, 1685), (2354, 1486), (2354, 1596), (2354, 1659), (2354, 1675), (2372, 1766), (2378, 1638), (2378, 1760), (2378, 1792), (2384, 1754), (2390, 1622), (2390, 1677), (2390, 1746), (2390, 1758), (2390, 1772), (2420, 1721), (2420, 1784), (2426, 1587), (2426, 1733), (2456, 1814), (2456, 1891), (2456, 1952), (2468, 1938)]

def spectrum1 : List (ℕ × ℕ) := [(2198, 1176), (2198, 1192), (2198, 1239), (2198, 1255), (2198, 1257), (2234, 1226), (2234, 1273), (2234, 1287), (2234, 1291), (2234, 1297), (2234, 1305), (2234, 1332), (2234, 1334), (2234, 1346), (2234, 1348), (2234, 1350), (2234, 1362), (2234, 1364), (2234, 1366), (2234, 1378), (2234, 1380), (2234, 1398), (2240, 1305), (2240, 1368), (2270, 1309), (2270, 1344), (2270, 1356), (2270, 1364), (2270, 1374), (2270, 1390), (2270, 1400), (2270, 1404), (2270, 1419), (2270, 1427), (2270, 1428), (2270, 1439), (2270, 1441), (2270, 1443), (2270, 1445), (2270, 1455), (2270, 1457), (2270, 1459), (2270, 1471), (2270, 1473), (2270, 1487), (2276, 1402), (2276, 1418), (2276, 1461), (2276, 1463), (2276, 1477), (2300, 1376), (2300, 1443), (2300, 1479), (2300, 1493), (2300, 1512), (2300, 1525), (2300, 1534), (2300, 1546), (2300, 1566), (2300, 1578), (2306, 1376), (2306, 1459), (2306, 1483), (2306, 1491), (2306, 1538), (2306, 1564), (2312, 1404), (2312, 1436), (2312, 1468), (2312, 1473), (2312, 1479), (2312, 1487), (2312, 1491), (2312, 1503), (2312, 1511), (2312, 1530), (2312, 1542), (2312, 1546), (2312, 1556), (2312, 1558), (2312, 1570), (2312, 1572), (2312, 1586), (2336, 1491), (2336, 1564), (2336, 1570), (2336, 1582), (2336, 1639), (2336, 1645), (2336, 1655), (2342, 1564), (2342, 1576), (2342, 1608), (2342, 1633), (2342, 1663), (2348, 1491), (2348, 1562), (2348, 1570), (2348, 1574), (2348, 1590), (2348, 1596), (2348, 1629), (2348, 1653), (2348, 1665), (2354, 1659), (2354, 1673), (2372, 1669), (2378, 1588), (2378, 1594), (2378, 1663), (2378, 1669), (2378, 1679), (2378, 1685), (2378, 1744), (2384, 1440), (2384, 1594), (2384, 1693), (2384, 1748), (2390, 1677), (2390, 1685), (2390, 1691), (2390, 1756), (2390, 1776), (2390, 1839), (2414, 1693), (2414, 1768), (2420, 1768), (2426, 1685), (2432, 1796), (2432, 1859), (2456, 1717)]

def Allowed (side : ℕ) (s : ℕ × ℕ) : Prop :=
  if side = 0 then s ∈ spectrum0
  else if side = 1 then s ∈ spectrum1
  else ¬ (s ∈ spectrum0 ∧ s ∈ spectrum1)

instance (side : ℕ) (s : ℕ × ℕ) : Decidable (Allowed side s) := by
  unfold Allowed
  infer_instance

def signature (S : Finset (Fin 17)) (F : Finset (Sym2 (Fin 17))) : ℕ × ℕ :=
  let G := fromEdgeSet (F : Set (Sym2 (Fin 17)))
  (degreeCube S G, triangleMoment S G)

def signatureFast (mask : ℕ) (S : Finset (Fin 17)) (R : Finset (Sym2 (Fin 17))) : ℕ × ℕ :=
  let G := (host mask)ᶜ.deleteEdges (R : Set (Sym2 (Fin 17)))
  (degreeCube S G, triangleMoment S G)

lemma signature_fast (mask : ℕ) (S : Finset (Fin 17)) (R : Finset (Sym2 (Fin 17))) :
    signature S (((host mask)ᶜ.edgeFinset ∩ S.sym2) \ R) = signatureFast mask S R := by
  dsimp only [signature, signatureFast]
  rw [degreeCube_delete, triangleMoment_delete]

def check (mask : ℕ) (side : ℕ) : Prop :=
  ((univ : Finset (Fin 17)).powersetCard 9 |>.filter fun S =>
    let Es := (host mask)ᶜ.edgeFinset ∩ S.sym2
    28 ≤ Es.card ∧ ((Es.powersetCard (Es.card - 28)).filter fun R =>
      ¬ Allowed side (signatureFast mask S R)).Nonempty) = ∅







def rowMasks : Fin 3 → Fin 17 → ℕ := ![![46430,46269,44723,95571,39759,126598,121625,126502,121433,117236,94383,115700,91483,87215,81896,3063,32744],
![120158,117949,87987,109939,117583,114318,64409,65126,96861,96756,127151,107514,92133,106472,38871,27899,16191],
![79194,13997,61090,79187,121673,61062,121625,60966,121433,51702,77999,115700,75099,70831,101364,84980,64857]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows_symmetric : ∀ a : Fin 3, ∀ i j : Fin 17,
    (rowMasks a i).testBit j.val = (rowMasks a j).testBit i.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows_loopless : ∀ a : Fin 3, ∀ i : Fin 17,
    (rowMasks a i).testBit i.val = false := by decide +kernel

def fastHost (a : Fin 3) : SimpleGraph (Fin 17) where
  Adj i j := (rowMasks a i).testBit j.val = true
  symm := ⟨fun i j h => (rows_symmetric a j i).trans h⟩
  loopless := ⟨fun i h => Bool.false_ne_true ((rows_loopless a i).symm.trans h)⟩

instance (a : Fin 3) : DecidableRel (fastHost a).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fastHost_eq : ∀ a : Fin 3,
    fastHost a = (host ((![host0,host1,host2] : Fin 3 → ℕ) a))ᶜ := by
  have h : ∀ a : Fin 3, ∀ i j : Fin 17,
      (fastHost a).Adj i j ↔ ((host ((![host0,host1,host2] : Fin 3 → ℕ) a))ᶜ).Adj i j := by
    decide +kernel
  intro a
  ext i j
  exact h a i j


def quickCheck (a : Fin 3) : Prop :=
  ((univ : Finset (Fin 17)).powersetCard 9 |>.filter fun S =>
    let Es := inducedEdges S (fastHost a)
    let data := cachedData S (fastHost a)
    28 ≤ Es.card ∧ ((Es.powersetCard (Es.card - 28)).filter fun R =>
      ¬ Allowed a.val (endpointSignature data R)).Nonempty) = ∅

lemma quickCheck_iff (a : Fin 3) :
    quickCheck a ↔ check ((![host0,host1,host2] : Fin 3 → ℕ) a) a.val := by
  dsimp only [quickCheck, check]
  apply Iff.of_eq
  apply congrArg (fun (T : Finset (Finset (Fin 17))) => T = ∅)
  apply filter_congr
  intro S _
  exact (quickBad_graph_iff S (fastHost a) _ 28 (fun s => ¬ Allowed a.val s)
    (fastHost_eq a)).trans (cachedBad_iff S _ 28 (fun s => ¬ Allowed a.val s))

lemma extract_check (mask : ℕ) (side : ℕ) (hc : check mask side)
    (S : Finset (Fin 17)) (hs : S ∈ (univ : Finset (Fin 17)).powersetCard 9)
    (F : Finset (Sym2 (Fin 17)))
    (hf : F ⊆ (host mask)ᶜ.edgeFinset ∩ S.sym2) (hcard : F.card = 28) :
    Allowed side (signature S F) := by
  let Es := (host mask)ᶜ.edgeFinset ∩ S.sym2
  have hb : 28 ≤ Es.card := by simpa [hcard] using card_le_card hf
  have hr : Es \ F ∈ Es.powersetCard (Es.card - 28) := by
    apply mem_powersetCard.mpr
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hf, hcard]⟩
  by_contra hn
  have hn' : ¬ Allowed side (signatureFast mask S (Es \ F)) := by
    rw [← signature_fast, Finset.sdiff_sdiff_eq_self hf]
    exact hn
  have bad : S ∈ ((univ : Finset (Fin 17)).powersetCard 9 |>.filter fun S =>
      let E := (host mask)ᶜ.edgeFinset ∩ S.sym2
      28 ≤ E.card ∧ ((E.powersetCard (E.card - 28)).filter fun R =>
        ¬ Allowed side (signatureFast mask S R)).Nonempty) :=
    mem_filter.mpr ⟨hs, hb, ⟨Es \ F, mem_filter.mpr ⟨hr, hn'⟩⟩⟩
  change _ = ∅ at hc
  rw [hc] at bad
  exact notMem_empty _ bad

set_option maxHeartbeats 0 in
lemma invariant_of_embeds (mask : ℕ) (side : ℕ) (hc : check mask side)
    (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj] (f : Fin 9 ↪ Fin 17)
    (hsub : G ≤ (host mask)ᶜ.comap f) (hcard : G.edgeSet.ncard = 28) :
    Allowed side (degreeCube univ G, triangleMoment univ G) := by
  apply invariants_of_embedding G (host mask)ᶜ f 28 (Allowed side) ?_ hsub hcard
  intro S hS F hF hFc
  apply extract_check mask side hc S ?_ F hF hFc
  exact mem_powersetCard.mpr ⟨subset_univ S, by simpa using hS⟩

theorem common_bound (check0 : check host0 0) (check1 : check host1 1) (check2 : check host2 2) :
  let C (a : Fin 3) : SimpleGraph (Fin 17) := host ((![host0, host1, host2] : Fin 3 → ℕ) a)
  ∀ f : Fin 3 → Fin 9 ↪ Fin 17,
    let D := ⨅ a, (C a)ᶜ.comap (f a)
    D.Connected → D.edgeSet.ncard ≤ 27 := by
  intro C f D _
  classical
  by_contra! hg
  have hge : 28 ≤ D.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset] at hg
    omega
  obtain ⟨E, hED, hE⟩ := edge_subset_small D hge
  have h0 : E ≤ (host host0)ᶜ.comap (f 0) :=
    hED.trans (iInf_le (fun a => (C a)ᶜ.comap (f a)) 0)
  have h1 : E ≤ (host host1)ᶜ.comap (f 1) :=
    hED.trans (iInf_le (fun a => (C a)ᶜ.comap (f a)) 1)
  have h2 : E ≤ (host host2)ᶜ.comap (f 2) :=
    hED.trans (iInf_le (fun a => (C a)ᶜ.comap (f a)) 2)
  have a := invariant_of_embeds host0 0 check0 E (f 0) h0 hE
  have b := invariant_of_embeds host1 1 check1 E (f 1) h1 hE
  have c := invariant_of_embeds host2 2 check2 E (f 2) h2 hE
  change (degreeCube univ E, triangleMoment univ E) ∈ spectrum0 at a
  change (degreeCube univ E, triangleMoment univ E) ∈ spectrum1 at b
  change ¬ ((degreeCube univ E, triangleMoment univ E) ∈ spectrum0 ∧
    (degreeCube univ E, triangleMoment univ E) ∈ spectrum1) at c
  exact c ⟨a, b⟩


end Problem14

namespace Problem14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quickCheck0 : quickCheck 0 := by unfold quickCheck; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quickCheck1 : quickCheck 1 := by unfold quickCheck; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quickCheck2 : quickCheck 2 := by unfold quickCheck; decide +kernel

end Problem14

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1.H2 := by
  exact Problem14.common_bound ((Problem14.quickCheck_iff 0).mp Problem14.quickCheck0)
    ((Problem14.quickCheck_iff 1).mp Problem14.quickCheck1)
    ((Problem14.quickCheck_iff 2).mp Problem14.quickCheck2)
