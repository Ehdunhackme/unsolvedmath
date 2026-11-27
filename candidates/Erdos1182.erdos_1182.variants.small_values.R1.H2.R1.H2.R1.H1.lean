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

lemma smallCliques_delete_cached {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V)
    (R : Finset (Sym2 V)) (k : ℕ) :
    smallCliques S (B.deleteEdges (R : Set (Sym2 V))) k =
      (((S.powersetCard k).filter fun (T : Finset V) => B.IsClique (T : Set V)).filter fun (T : Finset V) =>
        (fromEdgeSet (R : Set (Sym2 V)))ᶜ.IsClique (T : Set V)).card := by
  have hc (T : Finset V) : (B.deleteEdges (R : Set (Sym2 V))).IsClique (T : Set V) ↔
      B.IsClique (T : Set V) ∧ (fromEdgeSet (R : Set (Sym2 V)))ᶜ.IsClique (T : Set V) := by
    constructor
    · intro h
      constructor
      · intro i hi j hj hij
        exact (deleteEdges_adj.mp (h hi hj hij)).1
      · intro i hi j hj hij
        refine ⟨hij, ?_⟩
        intro hr
        exact (deleteEdges_adj.mp (h hi hj hij)).2 hr.1
    · rintro ⟨hB,hR⟩ i hi j hj hij
      apply deleteEdges_adj.mpr
      refine ⟨hB hi hj hij, ?_⟩
      intro hr
      exact (hR hi hj hij).2 ⟨hr,hij⟩
  unfold smallCliques
  rw [Finset.filter_filter]
  congr 1
  apply filter_congr
  intro T _
  exact hc T

def edgeInside {V : Type*} [DecidableEq V] (T : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨(fun i j => decide (i ∈ T) && decide (j ∈ T)),
    fun _ _ => Bool.and_comm _ _⟩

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

lemma smallCliques_delete_survivors {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V)
    (R : Finset (Sym2 V)) (hR : R ⊆ B.edgeFinset) (k : ℕ) :
    smallCliques S (B.deleteEdges (R : Set (Sym2 V))) k =
      (((S.powersetCard k).filter fun (T : Finset V) => B.IsClique (T : Set V)).filter
        (survives R)).card := by
  rw [smallCliques_delete_cached]
  congr 1
  apply filter_congr
  intro T _
  exact survives_iff B R hR T

lemma fastEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V) :
    (S.sym2.filter fun e => e ∈ B.edgeSet) = B.edgeFinset ∩ S.sym2 := by
  ext e
  simp only [mem_filter, mem_inter, mem_edgeFinset]
  exact and_comm

lemma candidateFilter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S : Finset V) (q : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    (((B.edgeFinset ∩ S.sym2).powersetCard ((B.edgeFinset ∩ S.sym2).card - q)).filter
      fun (R : Finset (Sym2 V)) => P (smallCliques S (B.deleteEdges (R : Set (Sym2 V))) 4)) =
    (((B.edgeFinset ∩ S.sym2).powersetCard ((B.edgeFinset ∩ S.sym2).card - q)).filter
      fun (R : Finset (Sym2 V)) => P ((((S.powersetCard 4).filter fun (T : Finset V) =>
        B.IsClique (T : Set V)).filter (survives R)).card)) := by
  apply filter_congr
  intro R hR
  rw [smallCliques_delete_survivors B S R
    ((mem_powersetCard.mp hR).1.trans inter_subset_left)]

lemma certificate_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (n q : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    (((univ : Finset V).powersetCard n).filter (fun S =>
      let Es := B.edgeFinset ∩ S.sym2
      q ≤ Es.card ∧ ((Es.powersetCard (Es.card - q)).filter fun (R : Finset (Sym2 V)) =>
        P (smallCliques S (B.deleteEdges (R : Set (Sym2 V))) 4)).Nonempty)) = ∅ ↔
    (((univ : Finset V).powersetCard n).filter (fun S =>
      let Es := S.sym2.filter fun e => e ∈ B.edgeSet
      let Ks := (S.powersetCard 4).filter fun (T : Finset V) => B.IsClique (T : Set V)
      q ≤ Es.card ∧ ((Es.powersetCard (Es.card - q)).filter fun R =>
        P ((Ks.filter (survives R)).card)).Nonempty)) = ∅ := by
  simp only [fastEdges_eq, candidateFilter_eq]

def quickCheck {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (n q : ℕ)
    (P : ℕ → Prop) [DecidablePred P] : Prop :=
  (((univ : Finset V).powersetCard n).filter (fun S =>
    let Es := S.sym2.filter fun e => e ∈ B.edgeSet
    let Ks := (S.powersetCard 4).filter fun (T : Finset V) => B.IsClique (T : Set V)
    q ≤ Es.card ∧ ((Es.powersetCard (Es.card - q)).filter fun R =>
      ¬ P ((Ks.filter (survives R)).card)).Nonempty)) = ∅

lemma quickCheck_sound {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (n q : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hc : quickCheck B n q P)
    (S : Finset V) (hs : S ∈ (univ : Finset V).powersetCard n)
    (F : Finset (Sym2 V)) (hf : F ⊆ B.edgeFinset ∩ S.sym2) (hcard : F.card = q) :
    P (smallCliques S (fromEdgeSet (F : Set (Sym2 V))) 4) := by
  have hc' := (certificate_equiv B n q (fun k => ¬ P k)).mpr hc
  let Es := B.edgeFinset ∩ S.sym2
  have hb : q ≤ Es.card := by simpa [hcard] using card_le_card hf
  have hr : Es \ F ∈ Es.powersetCard (Es.card - q) := by
    apply mem_powersetCard.mpr
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hf, hcard]⟩
  by_contra hn
  have hn' : ¬ P (smallCliques S (B.deleteEdges (((Es \ F) : Finset (Sym2 V)) : Set (Sym2 V))) 4) := by
    rw [← smallCliques_delete, Finset.sdiff_sdiff_eq_self hf]
    exact hn
  have bad : S ∈ (((univ : Finset V).powersetCard n).filter (fun S =>
      let E := B.edgeFinset ∩ S.sym2
      q ≤ E.card ∧ ((E.powersetCard (E.card - q)).filter fun (R : Finset (Sym2 V)) =>
        ¬ P (smallCliques S (B.deleteEdges (R : Set (Sym2 V))) 4)).Nonempty)) :=
    mem_filter.mpr ⟨hs, hb, ⟨Es \ F, mem_filter.mpr ⟨hr, hn'⟩⟩⟩
  rw [hc'] at bad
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

def host (mask : ℕ) : SimpleGraph (Fin 15) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val * 15 + (max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

instance (mask : ℕ) : DecidableRel (host mask).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def host0 : ℕ := 822777387642256703234551838076830900798754331299012273175546532
def host1 : ℕ := 822764833055638660808762661315316885505752648441781026290401700

def Allowed (b : ℕ) : Prop := b = 14 ∨ b = 17 ∨ b = 11

instance (b : ℕ) : Decidable (Allowed b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def rowMasks : Fin 2 → Fin 15 → ℕ := ![![13658,13485,28322,13651,23369,28294,23321,28198,23129,18932,12463,17396,9563,5295,3060],![32346,32421,28074,27989,23401,23446,14233,14182,21756,14579,29135,25151,18419,3791,7487]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows_symmetric : ∀ a : Fin 2, ∀ i j : Fin 15,
    (rowMasks a i).testBit j.val = (rowMasks a j).testBit i.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows_loopless : ∀ a : Fin 2, ∀ i : Fin 15,
    (rowMasks a i).testBit i.val = false := by decide +kernel

def fastHost (a : Fin 2) : SimpleGraph (Fin 15) where
  Adj i j := (rowMasks a i).testBit j.val = true
  symm := ⟨fun i j h => (rows_symmetric a j i).trans h⟩
  loopless := ⟨fun i h => Bool.false_ne_true ((rows_loopless a i).symm.trans h)⟩

instance (a : Fin 2) : DecidableRel (fastHost a).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fastHost_eq : ∀ a : Fin 2,
    fastHost a = (host ((![host0,host1] : Fin 2 → ℕ) a))ᶜ := by
  have h : ∀ a : Fin 2, ∀ i j : Fin 15,
      (fastHost a).Adj i j ↔ ((host ((![host0,host1] : Fin 2 → ℕ) a))ᶜ).Adj i j := by
    decide +kernel
  intro a
  ext i j
  exact h a i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_check0 : quickCheck (fastHost 0) 8 21 Allowed := by
  unfold quickCheck
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_check1 : quickCheck (fastHost 1) 8 21 (fun k => ¬ Allowed k) := by
  unfold quickCheck
  decide +kernel

theorem optimized_bound (hcheck0 : quickCheck (fastHost 0) 8 21 Allowed)
    (hcheck1 : quickCheck (fastHost 1) 8 21 (fun k => ¬ Allowed k)) :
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
  have h0 : E ≤ (fastHost 0).comap (f 0) := by
    rw [fastHost_eq]
    exact hED.trans (iInf_le (fun a => (C a)ᶜ.comap (f a)) 0)
  have h1 : E ≤ (fastHost 1).comap (f 1) := by
    rw [fastHost_eq]
    exact hED.trans (iInf_le (fun a => (C a)ᶜ.comap (f a)) 1)
  have left := clique_invariant_of_embeds E (fastHost 0) (f 0) 21 Allowed
    (fun S hs F hf hF => quickCheck_sound (fastHost 0) 8 21 Allowed hcheck0 S
      (mem_powersetCard.mpr ⟨subset_univ _, by simpa using hs⟩) F hf hF) h0 hE
  have right := clique_invariant_of_embeds E (fastHost 1) (f 1) 21 (fun k => ¬ Allowed k)
    (fun S hs F hf hF => quickCheck_sound (fastHost 1) 8 21 (fun k => ¬ Allowed k) hcheck1 S
      (mem_powersetCard.mpr ⟨subset_univ _, by simpa using hs⟩) F hf hF) h1 hE
  exact right left

end Problem12

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1.H1 := by
  exact Problem12.optimized_bound Problem12.row_check0 Problem12.row_check1
