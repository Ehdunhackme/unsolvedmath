import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation

namespace Problem12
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
  rw [eq, cliqueFinset_map _ _ (Nat.ne_of_gt hk), card_map]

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

lemma smallCliques_congr {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ha : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j ↔ H.Adj i j) (k : ℕ) :
    smallCliques S G k = smallCliques S H k := by
  unfold smallCliques
  congr 1
  apply filter_congr
  intro T hT
  have ht := (mem_powersetCard.mp hT).1
  constructor
  · intro h i hi j hj hij
    exact (ha i (ht hi) j (ht hj)).mp (h hi hj hij)
  · intro h i hi j hj hij
    exact (ha i (ht hi) j (ht hj)).mpr (h hi hj hij)

lemma smallCliques_delete {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V)
    (R : Finset (Sym2 V)) (k : ℕ) :
    smallCliques S (fromEdgeSet ((((B.edgeFinset ∩ S.sym2) \ R) : Finset (Sym2 V)) : Set (Sym2 V))) k =
      smallCliques S (B.deleteEdges (R : Set (Sym2 V))) k := by
  apply smallCliques_congr
  intro i hi j hj
  simp only [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_inter,
    Finset.mk_mem_sym2_iff, hi, hj, and_self, and_true, deleteEdges_adj,
    mem_edgeFinset, mem_edgeSet]
  exact and_iff_left_of_imp (fun h => h.1.ne)

def host (mask : ℕ) : SimpleGraph (Fin 15) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val * 15 + (max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

instance (mask : ℕ) : DecidableRel (host mask).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def host0 : ℕ := 822777387642256703234551838076830900798754331299012273175546532
def host1 : ℕ := 822764833055638660808762661315316885505752648441781026290401700

def Allowed (b : ℕ) : Prop := b = 14 ∨ b = 17 ∨ b = 11

instance (b : ℕ) : Decidable (Allowed b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def signature (S : Finset (Fin 15)) (F : Finset (Sym2 (Fin 15))) : Prop :=
  Allowed (smallCliques S (fromEdgeSet (F : Set (Sym2 (Fin 15)))) 4)

instance (S : Finset (Fin 15)) (F : Finset (Sym2 (Fin 15))) : Decidable (signature S F) :=
  inferInstanceAs (Decidable (Allowed _))

def Wanted (side : Bool) (S : Finset (Fin 15)) (F : Finset (Sym2 (Fin 15))) : Prop :=
  if side then signature S F else ¬ signature S F

instance (side : Bool) (S : Finset (Fin 15)) (F : Finset (Sym2 (Fin 15))) :
    Decidable (Wanted side S F) := by unfold Wanted; infer_instance

def WantedFast (mask : ℕ) (side : Bool) (S : Finset (Fin 15))
    (R : Finset (Sym2 (Fin 15))) : Prop :=
  if side then Allowed (smallCliques S ((host mask)ᶜ.deleteEdges (R : Set (Sym2 (Fin 15)))) 4)
  else ¬ Allowed (smallCliques S ((host mask)ᶜ.deleteEdges (R : Set (Sym2 (Fin 15)))) 4)

instance (mask : ℕ) (side : Bool) (S : Finset (Fin 15))
    (R : Finset (Sym2 (Fin 15))) : Decidable (WantedFast mask side S R) := by
  unfold WantedFast
  infer_instance

lemma wanted_fast_iff (mask : ℕ) (side : Bool) (S : Finset (Fin 15))
    (R : Finset (Sym2 (Fin 15))) :
    Wanted side S (((host mask)ᶜ.edgeFinset ∩ S.sym2) \ R) ↔ WantedFast mask side S R := by
  unfold Wanted WantedFast signature
  rw [smallCliques_delete]

def check (mask : ℕ) (side : Bool) : Prop :=
  ((univ : Finset (Fin 15)).powersetCard 8 |>.filter fun S =>
    let Es := (host mask)ᶜ.edgeFinset ∩ S.sym2
    21 ≤ Es.card ∧ ((Es.powersetCard (Es.card - 21)).filter fun R =>
      ¬ WantedFast mask side S R).Nonempty) = ∅

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check0 : check host0 true := by unfold check; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check1 : check host1 false := by unfold check; decide +kernel

lemma extract_check (mask : ℕ) (side : Bool) (hc : check mask side)
    (S : Finset (Fin 15)) (hs : S ∈ (univ : Finset (Fin 15)).powersetCard 8)
    (F : Finset (Sym2 (Fin 15)))
    (hf : F ⊆ (host mask)ᶜ.edgeFinset ∩ S.sym2) (hcard : F.card = 21) :
    Wanted side S F := by
  let Es := (host mask)ᶜ.edgeFinset ∩ S.sym2
  have hb : 21 ≤ Es.card := by simpa [hcard] using card_le_card hf
  have hr : Es \ F ∈ Es.powersetCard (Es.card - 21) := by
    apply mem_powersetCard.mpr
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hf, hcard]⟩
  by_contra hn
  have hn' : ¬ WantedFast mask side S (Es \ F) := by
    rw [← wanted_fast_iff, Finset.sdiff_sdiff_eq_self hf]
    exact hn
  have bad : S ∈ ((univ : Finset (Fin 15)).powersetCard 8 |>.filter fun S =>
      let E := (host mask)ᶜ.edgeFinset ∩ S.sym2
      21 ≤ E.card ∧ ((E.powersetCard (E.card - 21)).filter fun R =>
        ¬ WantedFast mask side S R).Nonempty) :=
    mem_filter.mpr ⟨hs, hb, ⟨Es \ F, mem_filter.mpr ⟨hr, hn'⟩⟩⟩
  change _ = ∅ at hc
  rw [hc] at bad
  exact notMem_empty _ bad

lemma clique_invariant_of_embeds {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : SimpleGraph W) [DecidableRel B.Adj] (f : V ↪ W) (q : ℕ) (P : ℕ → Prop)
    (hd : ∀ S : Finset W, S.card = Fintype.card V →
      ∀ F : Finset (Sym2 W), F ⊆ B.edgeFinset ∩ S.sym2 → F.card = q →
        P (smallCliques S (fromEdgeSet (F : Set (Sym2 W))) 4))
    (hsub : G ≤ B.comap f) (hcard : G.edgeSet.ncard = q) :
    P (G.cliqueFinset 4).card := by
  have hgc : G.edgeFinset.card = q := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset] at hcard
    exact hcard
  have key := hd (univ.map f) (by simp) (G.map f).edgeFinset
    (mapEdge_mem G B f hsub) (by rw [card_edgeFinset_map, hgc])
  simp only [coe_edgeFinset, fromEdgeSet_edgeSet] at key
  rw [smallCliques_map G f (by decide : 1 < 4)] at key
  exact key

lemma invariant_of_embeds (mask : ℕ) (side : Bool) (hc : check mask side)
    (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (f : Fin 8 ↪ Fin 15)
    (hsub : G ≤ (host mask)ᶜ.comap f) (hcard : G.edgeSet.ncard = 21) :
    if side then Allowed (G.cliqueFinset 4).card
    else ¬ Allowed (G.cliqueFinset 4).card := by
  apply clique_invariant_of_embeds G (host mask)ᶜ f 21
    (fun b => if side then Allowed b else ¬ Allowed b) ?_ hsub hcard
  intro S hs F hf hF
  exact extract_check mask side hc S
    (mem_powersetCard.mpr ⟨subset_univ _, by simpa using hs⟩) F hf hF

set_option maxHeartbeats 8000000 in
theorem common_bound :
  let C (a : Fin 2) : SimpleGraph (Fin 15) := host ((![host0, host1] : Fin 2 → ℕ) a)
  ∀ f : Fin 2 → Fin 8 ↪ Fin 15,
    let D := ⨅ a, (C a)ᶜ.comap (f a)
    D.Connected → D.edgeSet.ncard ≤ 20 := by
  intro C f D _
  classical
  by_contra hg
  have hg : 20 < D.edgeSet.ncard := Nat.lt_of_not_ge hg
  have hge : 21 ≤ D.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset] at hg
    exact hg
  obtain ⟨E, hED, hE⟩ := edge_subset_small D hge
  have h0 : E ≤ (host host0)ᶜ.comap (f 0) :=
    hED.trans (iInf_le (fun a => (C a)ᶜ.comap (f a)) 0)
  have h1 : E ≤ (host host1)ᶜ.comap (f 1) :=
    hED.trans (iInf_le (fun a => (C a)ᶜ.comap (f a)) 1)
  have left := invariant_of_embeds host0 true check0 E (f 0) h0 hE
  have right := invariant_of_embeds host1 false check1 E (f 1) h1 hE
  exact right left

end Problem12

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1.H1 := by
  exact Problem12.common_bound
