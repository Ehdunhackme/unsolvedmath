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

lemma smallCliques_map_general {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ W) (k : ℕ) :
    smallCliques (S.map f) (G.map f) k = smallCliques S G k := by
  unfold smallCliques
  rw [powersetCard_map, filter_map, card_map]
  congr 1
  apply filter_congr
  intro T _
  change (G.map f).IsClique (T.map f : Set W) ↔ G.IsClique (T : Set V)
  simp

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

lemma transport_clique_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (S T : Finset V) (p : V ↪ V)
    (hst : S.map p = T)
    (hbase : (B.edgeFinset ∩ S.sym2).map p.sym2Map = B.edgeFinset ∩ T.sym2)
    (q : ℕ) (P : ℕ → Prop)
    (hcert : ∀ F : Finset (Sym2 V), F ⊆ B.edgeFinset ∩ T.sym2 → F.card = q →
      P (smallCliques T (fromEdgeSet (F : Set (Sym2 V))) 4)) :
    ∀ F : Finset (Sym2 V), F ⊆ B.edgeFinset ∩ S.sym2 → F.card = q →
      P (smallCliques S (fromEdgeSet (F : Set (Sym2 V))) 4) := by
  intro F hu hc
  let G := fromEdgeSet (F : Set (Sym2 V))
  have he : ∀ i : Fintype G.edgeSet, @SimpleGraph.edgeFinset V G i = F := by
    intro i
    exact fromEdgeSet_finite_exact F
      ((hu.trans inter_subset_left).trans (edgeFinset_mono le_top))
  have hu' : (G.map p).edgeFinset ⊆ B.edgeFinset ∩ T.sym2 := by
    rw [← hbase, edgeFinset_map, he]
    exact map_subset_map.mpr hu
  have hc' : (G.map p).edgeFinset.card = q := by rw [card_edgeFinset_map, he, hc]
  have key := hcert (G.map p).edgeFinset hu' hc'
  simp only [coe_edgeFinset, fromEdgeSet_edgeSet] at key
  have hm := smallCliques_map_general G S p 4
  rw [hst] at hm
  rwa [hm] at key

lemma smallCliques_graph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (G H : SimpleGraph V) (dG : DecidableRel G.Adj)
    (dH : DecidableRel H.Adj) (h : G = H) :
    @smallCliques V _ _ S G dG 4 = @smallCliques V _ _ S H dH 4 := by
  cases h
  have hd : dG = dH := Subsingleton.elim _ _
  cases hd
  rfl

structure DeleteAction {V : Type*} [DecidableEq V]
    (S : Finset V) (B : Finset (Sym2 V)) where
  perm : V ↪ V
  vertices : S.map perm = S
  base : B.map perm.sym2Map = B

structure DeletePoint {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : Finset (Sym2 V)) (P : ℕ → Prop) where
  removed : Finset (Sym2 V)
  bound : P (smallCliques S (fromEdgeSet ((B \ removed : Finset (Sym2 V)) : Set (Sym2 V))) 4)

structure DeleteWitness {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : Finset (Sym2 V)) (P : ℕ → Prop) where
  action : DeleteAction S B
  point : DeletePoint S B P

lemma deleteWitness_sound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B R : Finset (Sym2 V)) (P : ℕ → Prop)
    (w : DeleteWitness S B P)
    (hR : R.map w.action.perm.sym2Map = w.point.removed)
    (hB : B ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    P (smallCliques S (fromEdgeSet ((B \ R : Finset (Sym2 V)) : Set (Sym2 V))) 4) := by
  let G := fromEdgeSet ((B \ R : Finset (Sym2 V)) : Set (Sym2 V))
  have he : ∀ i : Fintype G.edgeSet, @SimpleGraph.edgeFinset V G i = B \ R := by
    intro i
    exact fromEdgeSet_finite_exact _ (sdiff_subset.trans hB)
  have hg : G.map w.action.perm =
      fromEdgeSet ((B \ w.point.removed : Finset (Sym2 V)) : Set (Sym2 V)) := by
    conv_lhs => rw [← fromEdgeSet_edgeSet (G.map w.action.perm), ← coe_edgeFinset]
    rw [edgeFinset_map, he, Finset.map_sdiff, w.action.base, hR]
  have hm := smallCliques_map_general G S w.action.perm 4
  rw [w.action.vertices] at hm
  have hg' := smallCliques_graph_eq S _ _ inferInstance inferInstance hg
  rw [hg'] at hm
  rw [← hm]
  exact w.point.bound

lemma deleteCertificate_sound {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : Finset (Sym2 V)) (q : ℕ)
    (P : ℕ → Prop) (key : Finset (Sym2 V) → ℕ)
    (lookup : ℕ → DeleteWitness S B P)
    (hB : B ⊆ (⊤ : SimpleGraph V).edgeFinset)
    (hcheck : ∀ R ∈ B.powersetCard (B.card-q),
      R.map (lookup (key R)).action.perm.sym2Map = (lookup (key R)).point.removed) :
    ∀ F : Finset (Sym2 V), F ⊆ B → F.card = q →
      P (smallCliques S (fromEdgeSet (F : Set (Sym2 V))) 4) := by
  intro F hu hc
  let R := B \ F
  have hBR : B \ R = F := Finset.sdiff_sdiff_eq_self hu
  have hR : R ∈ B.powersetCard (B.card-q) := by
    apply mem_powersetCard.mpr
    refine ⟨sdiff_subset, ?_⟩
    dsimp [R]
    rw [card_sdiff_of_subset hu, hc]
  have h := deleteWitness_sound S B R P (lookup (key R)) (hcheck R hR) hB
  rwa [hBR] at h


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

def checkDomain {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (sets : Finset (Finset V)) : Prop :=
  (sets.filter (fun S =>
    let Es := S.sym2.filter fun e => e ∈ B.edgeSet
    let Ks := (S.powersetCard 4).filter fun (T : Finset V) => B.IsClique (T : Set V)
    q ≤ Es.card ∧ ((Es.powersetCard (Es.card-q)).filter fun R =>
      ¬ P ((Ks.filter (survives R)).card)).Nonempty)) = ∅

lemma disjoint_subset_sdiff {V : Type*} [DecidableEq V]
    (I A U : Finset V) (hi : I ⊆ A) : Disjoint I (U \ A) := by
  apply Finset.disjoint_left.mpr
  intro x hx hu
  exact (mem_sdiff.mp hu).2 (hi hx)

lemma quickCheck_of_domains {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (n q : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (A : Finset V)
    (hc : ∀ I (hi : I ⊆ A), checkDomain B q P
      (partDomain I (univ \ A) n (disjoint_subset_sdiff I A univ hi))) :
    quickCheck B n q P := by
  rw [quickCheck, filter_eq_empty_iff]
  intro S hs hbad
  let I := S ∩ A
  let T := S \ A
  have hi : I ⊆ A := inter_subset_right
  have ht : T ∈ (univ \ A).powersetCard (n-I.card) := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · dsimp [T, I]
      rw [card_sdiff, (mem_powersetCard.mp hs).2]
      rw [inter_comm]
  have heq : I ∪ T = S := by
    ext x
    by_cases hx : x ∈ A <;> simp [I, T, hx]
  have hm : S ∈ partDomain I (univ \ A) n (disjoint_subset_sdiff I A univ hi) := by
    apply mem_map.mpr
    refine ⟨⟨T, ht⟩, mem_attach _ _, ?_⟩
    exact heq
  have hh := hc I hi
  rw [checkDomain, filter_eq_empty_iff] at hh
  exact hh hm hbad

def firstFour : Finset (Fin 15) := {0,1,2,3}
def tailEleven : Finset (Fin 15) := {4,5,6,7,8,9,10,11,12,13,14}

lemma tailEleven_eq : tailEleven = univ \ firstFour := by decide +kernel

structure BasePoint {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ) (P : ℕ → Prop) where
  vertices : Finset V
  bound : ∀ F : Finset (Sym2 V), F ⊆ B.edgeFinset ∩ vertices.sym2 → F.card = q →
    P (smallCliques vertices (fromEdgeSet (F : Set (Sym2 V))) 4)

structure BaseWitness {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ) (P : ℕ → Prop) where
  perm : V ↪ V
  point : BasePoint B q P

def baseCorrect {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ) (P : ℕ → Prop)
    (S : Finset V) (w : BaseWitness B q P) : Prop :=
  S.map w.perm = w.point.vertices ∧
    ((S.sym2.filter fun e => e ∈ B.edgeSet).map w.perm.sym2Map) =
      (w.point.vertices.sym2.filter fun e => e ∈ B.edgeSet)

instance {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ) (P : ℕ → Prop)
    (S : Finset V) (w : BaseWitness B q P) : Decidable (baseCorrect B q P S w) := by
  unfold baseCorrect
  infer_instance

lemma base_cover_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (n q : ℕ) (P : ℕ → Prop)
    (key : Finset V → ℕ) (lookup : ℕ → BaseWitness B q P)
    (hcover : ∀ S : Finset V, S.card = n → q ≤ (S.sym2.filter fun e => e ∈ B.edgeSet).card →
      baseCorrect B q P S (lookup (key S))) :
    ∀ S : Finset V, S.card = n → ∀ F : Finset (Sym2 V),
      F ⊆ B.edgeFinset ∩ S.sym2 → F.card = q →
      P (smallCliques S (fromEdgeSet (F : Set (Sym2 V))) 4) := by
  intro S hs F hu hc
  have hq : q ≤ (S.sym2.filter fun e => e ∈ B.edgeSet).card := by
    rw [fastEdges_eq, ← hc]
    exact card_le_card hu
  have hw := hcover S hs hq
  apply transport_clique_certificate B S (lookup (key S)).point.vertices
    (lookup (key S)).perm hw.1 _ q P (lookup (key S)).point.bound F hu hc
  simpa only [fastEdges_eq] using hw.2

lemma forall_of_partDomains {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (A : Finset V) (R : Finset V → Prop)
    (hc : ∀ I (hi : I ⊆ A), ∀ S ∈
      partDomain I (univ \ A) n (disjoint_subset_sdiff I A univ hi), R S) :
    ∀ S : Finset V, S.card = n → R S := by
  intro S hs
  let I := S ∩ A
  let T := S \ A
  have hi : I ⊆ A := inter_subset_right
  have ht : T ∈ (univ \ A).powersetCard (n-I.card) := by
    apply mem_powersetCard.mpr
    constructor
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · dsimp [T,I]
      rw [card_sdiff, hs, inter_comm]
  have heq : I ∪ T = S := by
    ext x
    by_cases hx : x ∈ A <;> simp [I,T,hx]
  apply hc I hi S
  apply mem_map.mpr
  exact ⟨⟨T,ht⟩,mem_attach _ _,heq⟩

def baseChecks {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ) (P : ℕ → Prop)
    (key : Finset V → ℕ) (lookup : ℕ → BaseWitness B q P)
    (sets : Finset (Finset V)) : Prop :=
  (sets.filter fun S => q ≤ (S.sym2.filter fun e => e ∈ B.edgeSet).card ∧
    ¬ baseCorrect B q P S (lookup (key S))) = ∅

lemma baseChecks_sound {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (q : ℕ) (P : ℕ → Prop)
    (key : Finset V → ℕ) (lookup : ℕ → BaseWitness B q P)
    (sets : Finset (Finset V)) (hc : baseChecks B q P key lookup sets)
    (S : Finset V) (hS : S ∈ sets)
    (hq : q ≤ (S.sym2.filter fun e => e ∈ B.edgeSet).card) :
    baseCorrect B q P S (lookup (key S)) := by
  by_contra h
  have hm : S ∈ sets.filter (fun S => q ≤ (S.sym2.filter fun e => e ∈ B.edgeSet).card ∧
    ¬ baseCorrect B q P S (lookup (key S))) := mem_filter.mpr ⟨hS,hq,h⟩
  rw [hc] at hm
  exact notMem_empty _ hm

abbrev N (k:ℕ):Prop:=¬Allowed k
def deleteEdgeCode : Sym2 (Fin 15) → ℕ :=
  Sym2.lift ⟨fun i j => 15*min i.val j.val+max i.val j.val+1,
    by intro i j; simp only [min_comm,max_comm]⟩
def deleteKey (R:Finset (Sym2 (Fin 15))):ℕ:=
  ∑ e ∈ R, ((deleteEdgeCode e)^3+100000000*(deleteEdgeCode e)^2+10000000000000000*deleteEdgeCode e)
def vertexKey (S:Finset (Fin 15)):ℕ:=∑ v ∈ S, 2^v.val
def p0:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1:Equiv.Perm (Fin 15):=⟨![4,2,5,6,0,7,3,10,12,1,9,11,8,13,14],![4,9,1,6,0,2,3,5,12,10,7,11,8,13,14],by decide +kernel,by decide +kernel⟩
def p2:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,10,11,9,12,13,14],![0,1,2,3,4,5,6,7,8,11,9,10,12,13,14],by decide +kernel,by decide +kernel⟩
def p3:Equiv.Perm (Fin 15):=⟨![4,2,5,6,0,7,3,9,12,1,11,10,8,13,14],![4,9,1,6,0,2,3,5,12,7,11,10,8,13,14],by decide +kernel,by decide +kernel⟩
def p4:Equiv.Perm (Fin 15):=⟨![0,2,5,3,4,7,6,10,8,11,1,9,12,13,14],![0,10,1,3,4,2,6,5,8,11,7,9,12,13,14],by decide +kernel,by decide +kernel⟩
def p5:Equiv.Perm (Fin 15):=⟨![1,0,4,10,2,6,5,8,7,9,3,11,13,12,14],![1,0,4,10,2,6,5,8,7,9,3,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p6:Equiv.Perm (Fin 15):=⟨![1,0,4,2,5,6,7,8,10,9,3,11,13,12,14],![1,0,3,10,2,4,5,6,7,9,8,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p7:Equiv.Perm (Fin 15):=⟨![2,0,4,1,5,6,7,8,10,9,3,11,13,12,14],![1,3,0,10,2,4,5,6,7,9,8,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p8:Equiv.Perm (Fin 15):=⟨![1,0,4,2,5,6,7,8,10,11,3,9,13,12,14],![1,0,3,10,2,4,5,6,7,11,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p9:Equiv.Perm (Fin 15):=⟨![2,0,4,1,5,6,7,8,10,11,3,9,13,12,14],![1,3,0,10,2,4,5,6,7,11,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p10:Equiv.Perm (Fin 15):=⟨![2,4,0,5,7,3,9,12,11,1,6,10,13,8,14],![2,9,0,5,1,3,10,4,13,6,11,8,7,12,14],by decide +kernel,by decide +kernel⟩
def p11:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,9,11,13,12,10,14],![0,1,2,3,4,5,6,7,8,9,13,10,12,11,14],by decide +kernel,by decide +kernel⟩
def p12:Equiv.Perm (Fin 15):=⟨![4,2,5,6,0,7,3,10,12,1,11,13,8,9,14],![4,9,1,6,0,2,3,5,12,13,7,10,8,11,14],by decide +kernel,by decide +kernel⟩
def p13:Equiv.Perm (Fin 15):=⟨![4,0,1,6,9,2,5,7,10,11,3,13,8,12,14],![1,2,5,10,0,6,3,7,12,4,8,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p14:Equiv.Perm (Fin 15):=⟨![4,0,1,6,2,10,5,7,9,11,3,13,8,12,14],![1,2,4,10,0,6,3,7,12,8,5,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p15:Equiv.Perm (Fin 15):=⟨![0,4,2,3,1,9,5,7,10,11,6,13,12,8,14],![0,4,2,3,1,6,10,7,13,5,8,9,12,11,14],by decide +kernel,by decide +kernel⟩
def p16:Equiv.Perm (Fin 15):=⟨![4,0,1,6,2,5,9,7,10,11,3,13,8,12,14],![1,2,4,10,0,5,3,7,12,6,8,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p17:Equiv.Perm (Fin 15):=⟨![0,4,2,3,1,5,10,7,9,11,6,13,12,8,14],![0,4,2,3,1,5,10,7,13,8,6,9,12,11,14],by decide +kernel,by decide +kernel⟩
def p18:Equiv.Perm (Fin 15):=⟨![4,0,2,6,5,1,9,7,10,11,3,13,8,12,14],![1,5,2,10,0,4,3,7,12,6,8,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p19:Equiv.Perm (Fin 15):=⟨![4,0,1,6,2,5,7,10,9,11,3,13,8,12,14],![1,2,4,10,0,5,3,6,12,8,7,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p20:Equiv.Perm (Fin 15):=⟨![0,4,2,3,1,5,7,9,10,11,6,13,12,8,14],![0,4,2,3,1,5,10,6,13,7,8,9,12,11,14],by decide +kernel,by decide +kernel⟩
def p21:Equiv.Perm (Fin 15):=⟨![1,0,4,2,5,6,7,8,9,11,3,13,10,12,14],![1,0,3,10,2,4,5,6,7,8,12,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p22:Equiv.Perm (Fin 15):=⟨![4,0,2,6,5,1,7,10,9,11,3,13,8,12,14],![1,5,2,10,0,4,3,6,12,8,7,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p23:Equiv.Perm (Fin 15):=⟨![2,0,4,1,5,6,7,8,9,11,3,13,10,12,14],![1,3,0,10,2,4,5,6,7,8,12,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p24:Equiv.Perm (Fin 15):=⟨![0,4,2,3,5,7,1,9,10,11,6,13,12,8,14],![0,6,2,3,1,4,10,5,13,7,8,9,12,11,14],by decide +kernel,by decide +kernel⟩
def p25:Equiv.Perm (Fin 15):=⟨![0,2,5,3,4,7,6,9,8,11,1,13,12,10,14],![0,10,1,3,4,2,6,5,8,7,13,9,12,11,14],by decide +kernel,by decide +kernel⟩
def p26:Equiv.Perm (Fin 15):=⟨![4,0,2,6,5,7,10,1,9,11,3,13,8,12,14],![1,7,2,10,0,4,3,5,12,8,6,9,13,11,14],by decide +kernel,by decide +kernel⟩
def p27:Equiv.Perm (Fin 15):=⟨![2,4,0,5,7,3,10,12,11,1,6,13,9,8,14],![2,9,0,5,1,3,10,4,13,12,6,8,7,11,14],by decide +kernel,by decide +kernel⟩
def p28:Equiv.Perm (Fin 15):=⟨![4,2,5,6,0,7,3,10,12,11,13,1,8,9,14],![4,11,1,6,0,2,3,5,12,13,7,9,8,10,14],by decide +kernel,by decide +kernel⟩
def p29:Equiv.Perm (Fin 15):=⟨![2,4,0,5,7,3,10,12,11,13,6,1,9,8,14],![2,11,0,5,1,3,10,4,13,12,6,8,7,9,14],by decide +kernel,by decide +kernel⟩
def p30:Equiv.Perm (Fin 15):=⟨![2,1,0,5,9,3,7,12,10,4,11,6,13,14,8],![2,1,0,5,9,3,11,6,14,4,8,10,7,12,13],by decide +kernel,by decide +kernel⟩
def p31:Equiv.Perm (Fin 15):=⟨![2,1,0,5,7,3,9,12,10,4,11,6,13,14,8],![2,1,0,5,9,3,11,4,14,6,8,10,7,12,13],by decide +kernel,by decide +kernel⟩
def p32:Equiv.Perm (Fin 15):=⟨![2,5,4,7,1,6,10,8,9,0,11,3,13,14,12],![9,4,0,11,2,1,5,3,7,8,6,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p33:Equiv.Perm (Fin 15):=⟨![1,2,9,5,0,7,3,10,12,4,11,6,13,14,8],![4,0,1,6,9,3,11,5,14,2,7,10,8,12,13],by decide +kernel,by decide +kernel⟩
def p34:Equiv.Perm (Fin 15):=⟨![1,2,5,10,0,7,3,9,12,4,11,6,13,14,8],![4,0,1,6,9,2,11,5,14,7,3,10,8,12,13],by decide +kernel,by decide +kernel⟩
def p35:Equiv.Perm (Fin 15):=⟨![2,5,1,9,4,7,6,10,8,0,11,3,13,14,12],![9,2,0,11,4,1,6,5,8,3,7,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p36:Equiv.Perm (Fin 15):=⟨![1,2,5,7,0,9,3,10,12,4,11,6,13,14,8],![4,0,1,6,9,2,11,3,14,5,7,10,8,12,13],by decide +kernel,by decide +kernel⟩
def p37:Equiv.Perm (Fin 15):=⟨![2,5,1,7,4,10,6,9,8,0,11,3,13,14,12],![9,2,0,11,4,1,6,3,8,7,5,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p38:Equiv.Perm (Fin 15):=⟨![2,5,7,1,0,9,3,10,12,4,11,6,13,14,8],![4,3,0,6,9,1,11,2,14,5,7,10,8,12,13],by decide +kernel,by decide +kernel⟩
def p39:Equiv.Perm (Fin 15):=⟨![2,1,0,5,7,3,10,12,9,4,11,6,13,14,8],![2,1,0,5,9,3,11,4,14,8,6,10,7,12,13],by decide +kernel,by decide +kernel⟩
def p40:Equiv.Perm (Fin 15):=⟨![2,5,4,7,1,6,9,8,10,0,11,3,13,14,12],![9,4,0,11,2,1,5,3,7,6,8,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p41:Equiv.Perm (Fin 15):=⟨![1,2,5,7,0,10,3,9,12,4,11,6,13,14,8],![4,0,1,6,9,2,11,3,14,7,5,10,8,12,13],by decide +kernel,by decide +kernel⟩
def p42:Equiv.Perm (Fin 15):=⟨![2,5,1,7,4,9,6,10,8,0,11,3,13,14,12],![9,2,0,11,4,1,6,3,8,5,7,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p43:Equiv.Perm (Fin 15):=⟨![2,5,7,1,0,10,3,9,12,4,11,6,13,14,8],![4,3,0,6,9,1,11,2,14,7,5,10,8,12,13],by decide +kernel,by decide +kernel⟩
def p44:Equiv.Perm (Fin 15):=⟨![2,5,4,7,9,6,1,8,10,0,11,3,13,14,12],![9,6,0,11,2,1,5,3,7,4,8,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p45:Equiv.Perm (Fin 15):=⟨![2,5,7,9,4,1,6,10,8,0,11,3,13,14,12],![9,5,0,11,4,1,6,2,8,3,7,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p46:Equiv.Perm (Fin 15):=⟨![2,1,0,5,7,3,9,12,11,4,10,6,13,14,8],![2,1,0,5,9,3,11,4,14,6,10,8,7,12,13],by decide +kernel,by decide +kernel⟩
def p47:Equiv.Perm (Fin 15):=⟨![2,5,4,7,1,6,10,8,11,0,9,3,13,14,12],![9,4,0,11,2,1,5,3,7,10,6,8,14,12,13],by decide +kernel,by decide +kernel⟩
def p48:Equiv.Perm (Fin 15):=⟨![2,5,4,7,10,6,1,8,11,0,9,3,13,14,12],![9,6,0,11,2,1,5,3,7,10,4,8,14,12,13],by decide +kernel,by decide +kernel⟩
def p49:Equiv.Perm (Fin 15):=⟨![2,5,4,7,10,6,11,8,1,0,9,3,13,14,12],![9,8,0,11,2,1,5,3,7,10,4,6,14,12,13],by decide +kernel,by decide +kernel⟩
def p50:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,10,11,13,12,14,9],![0,1,2,3,4,5,6,7,8,14,9,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p51:Equiv.Perm (Fin 15):=⟨![4,2,5,6,0,7,3,9,12,1,11,13,8,14,10],![4,9,1,6,0,2,3,5,12,7,14,10,8,11,13],by decide +kernel,by decide +kernel⟩
def p52:Equiv.Perm (Fin 15):=⟨![0,2,5,3,4,7,6,10,8,11,1,13,12,14,9],![0,10,1,3,4,2,6,5,8,14,7,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p53:Equiv.Perm (Fin 15):=⟨![4,2,5,6,0,7,3,9,12,11,13,1,8,14,10],![4,11,1,6,0,2,3,5,12,7,14,9,8,10,13],by decide +kernel,by decide +kernel⟩
def p54:Equiv.Perm (Fin 15):=⟨![1,2,5,7,0,9,3,11,12,4,13,6,10,14,8],![4,0,1,6,9,2,11,3,14,5,12,7,8,10,13],by decide +kernel,by decide +kernel⟩
def p55:Equiv.Perm (Fin 15):=⟨![2,5,1,7,4,10,6,11,8,0,13,3,9,14,12],![9,2,0,11,4,1,6,3,8,12,5,7,14,10,13],by decide +kernel,by decide +kernel⟩
def p56:Equiv.Perm (Fin 15):=⟨![2,5,7,1,0,9,3,11,12,4,13,6,10,14,8],![4,3,0,6,9,1,11,2,14,5,12,7,8,10,13],by decide +kernel,by decide +kernel⟩
def p57:Equiv.Perm (Fin 15):=⟨![2,5,7,10,4,1,6,11,8,0,13,3,9,14,12],![9,5,0,11,4,1,6,2,8,12,3,7,14,10,13],by decide +kernel,by decide +kernel⟩
def p58:Equiv.Perm (Fin 15):=⟨![2,5,7,10,4,11,6,1,8,0,13,3,9,14,12],![9,7,0,11,4,1,6,2,8,12,3,5,14,10,13],by decide +kernel,by decide +kernel⟩
def p59:Equiv.Perm (Fin 15):=⟨![1,0,4,2,5,6,7,8,10,11,3,13,14,12,9],![1,0,3,10,2,4,5,6,7,14,8,9,13,11,12],by decide +kernel,by decide +kernel⟩
def p60:Equiv.Perm (Fin 15):=⟨![2,0,4,1,5,6,7,8,10,11,3,13,14,12,9],![1,3,0,10,2,4,5,6,7,14,8,9,13,11,12],by decide +kernel,by decide +kernel⟩
def p61:Equiv.Perm (Fin 15):=⟨![2,4,0,5,7,3,9,12,11,1,6,13,14,8,10],![2,9,0,5,1,3,10,4,13,6,14,8,7,11,12],by decide +kernel,by decide +kernel⟩
def p62:Equiv.Perm (Fin 15):=⟨![2,1,0,5,7,3,9,12,11,4,13,6,14,10,8],![2,1,0,5,9,3,11,4,14,6,13,8,7,10,12],by decide +kernel,by decide +kernel⟩
def p63:Equiv.Perm (Fin 15):=⟨![2,5,4,7,1,6,10,8,11,0,13,3,14,9,12],![9,4,0,11,2,1,5,3,7,13,6,8,14,10,12],by decide +kernel,by decide +kernel⟩
def p64:Equiv.Perm (Fin 15):=⟨![2,5,4,7,10,6,1,8,11,0,13,3,14,9,12],![9,6,0,11,2,1,5,3,7,13,4,8,14,10,12],by decide +kernel,by decide +kernel⟩
def p65:Equiv.Perm (Fin 15):=⟨![2,5,4,7,10,6,11,8,1,0,13,3,14,9,12],![9,8,0,11,2,1,5,3,7,13,4,6,14,10,12],by decide +kernel,by decide +kernel⟩
def p66:Equiv.Perm (Fin 15):=⟨![2,4,0,5,7,3,9,12,11,13,6,1,14,8,10],![2,11,0,5,1,3,10,4,13,6,14,8,7,9,12],by decide +kernel,by decide +kernel⟩
def p67:Equiv.Perm (Fin 15):=⟨![2,5,0,7,9,3,11,12,13,4,1,6,14,10,8],![2,10,0,5,9,1,11,3,14,4,13,6,7,8,12],by decide +kernel,by decide +kernel⟩
def p68:Equiv.Perm (Fin 15):=⟨![0,2,5,3,4,7,6,10,8,11,13,14,12,1,9],![0,13,1,3,4,2,6,5,8,14,7,9,12,10,11],by decide +kernel,by decide +kernel⟩
def p69:Equiv.Perm (Fin 15):=⟨![2,0,4,5,7,6,10,8,11,13,3,14,1,12,9],![1,12,0,10,2,3,5,4,7,14,6,8,13,9,11],by decide +kernel,by decide +kernel⟩
def p70:Equiv.Perm (Fin 15):=⟨![6,2,3,8,12,1,4,7,5,0,10,11,9,13,14],![9,5,1,2,6,8,0,7,3,12,10,11,4,13,14],by decide +kernel,by decide +kernel⟩
def p71:Equiv.Perm (Fin 15):=⟨![1,0,2,3,5,4,7,6,8,9,10,11,12,13,14],![1,0,2,3,5,4,7,6,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p72:Equiv.Perm (Fin 15):=⟨![2,6,8,3,1,12,7,4,5,0,10,11,9,13,14],![9,4,0,3,7,8,1,6,2,12,10,11,5,13,14],by decide +kernel,by decide +kernel⟩
def p73:Equiv.Perm (Fin 15):=⟨![0,1,2,3,6,7,4,5,8,9,10,11,12,13,14],![0,1,2,3,6,7,4,5,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p74:Equiv.Perm (Fin 15):=⟨![6,2,3,8,4,7,12,1,5,0,10,11,9,13,14],![9,7,1,2,4,8,0,5,3,12,10,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p75:Equiv.Perm (Fin 15):=⟨![1,0,2,3,7,6,5,4,8,9,10,11,12,13,14],![1,0,2,3,7,6,5,4,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p76:Equiv.Perm (Fin 15):=⟨![2,6,8,3,7,4,1,12,5,0,10,11,9,13,14],![9,6,0,3,5,8,1,4,2,12,10,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p77:Equiv.Perm (Fin 15):=⟨![0,1,3,2,5,4,7,6,8,9,10,11,12,13,14],![0,1,3,2,5,4,7,6,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p78:Equiv.Perm (Fin 15):=⟨![5,2,0,9,4,1,12,3,6,10,7,11,8,13,14],![2,5,1,7,4,0,8,10,12,3,9,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p79:Equiv.Perm (Fin 15):=⟨![4,0,2,5,9,1,12,3,7,10,8,11,6,13,14],![1,5,2,7,0,3,12,8,10,4,9,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p80:Equiv.Perm (Fin 15):=⟨![4,0,1,9,5,2,12,3,7,10,6,11,8,13,14],![1,2,5,7,0,4,10,8,12,3,9,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p81:Equiv.Perm (Fin 15):=⟨![2,5,9,0,1,4,3,12,6,10,7,11,8,13,14],![3,4,0,6,5,1,8,10,12,2,9,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p82:Equiv.Perm (Fin 15):=⟨![0,4,5,2,1,9,3,12,7,10,8,11,6,13,14],![0,4,3,6,1,2,12,8,10,5,9,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p83:Equiv.Perm (Fin 15):=⟨![0,4,9,1,2,5,3,12,7,10,6,11,8,13,14],![0,3,4,6,1,5,10,8,12,2,9,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p84:Equiv.Perm (Fin 15):=⟨![1,5,8,2,3,7,0,4,6,10,12,11,9,13,14],![6,0,3,4,7,1,8,5,2,12,9,11,10,13,14],by decide +kernel,by decide +kernel⟩
def p85:Equiv.Perm (Fin 15):=⟨![5,1,2,8,3,7,4,0,6,10,12,11,9,13,14],![7,1,2,4,6,0,8,5,3,12,9,11,10,13,14],by decide +kernel,by decide +kernel⟩
def p86:Equiv.Perm (Fin 15):=⟨![8,2,1,5,3,7,4,0,9,10,12,11,6,13,14],![7,2,1,4,6,3,12,5,0,8,9,11,10,13,14],by decide +kernel,by decide +kernel⟩
def p87:Equiv.Perm (Fin 15):=⟨![2,8,5,1,3,7,0,4,9,10,12,11,6,13,14],![6,3,0,4,7,2,12,5,1,8,9,11,10,13,14],by decide +kernel,by decide +kernel⟩
def p88:Equiv.Perm (Fin 15):=⟨![5,1,2,3,8,7,4,0,6,10,9,11,12,13,14],![7,1,2,3,6,0,8,5,4,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p89:Equiv.Perm (Fin 15):=⟨![7,1,2,8,5,3,12,0,4,10,6,11,9,13,14],![7,1,2,5,8,4,10,0,3,12,9,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p90:Equiv.Perm (Fin 15):=⟨![2,3,1,5,8,7,4,0,12,10,9,11,6,13,14],![7,2,0,1,6,3,12,5,4,10,9,11,8,13,14],by decide +kernel,by decide +kernel⟩
def p91:Equiv.Perm (Fin 15):=⟨![1,5,2,3,7,8,0,4,6,10,9,11,12,13,14],![6,0,2,3,7,1,8,4,5,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p92:Equiv.Perm (Fin 15):=⟨![1,7,8,2,3,5,0,12,4,10,6,11,9,13,14],![6,0,3,4,8,5,10,1,2,12,9,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p93:Equiv.Perm (Fin 15):=⟨![2,3,5,1,7,8,0,4,12,10,9,11,6,13,14],![6,3,0,1,7,2,12,4,5,10,9,11,8,13,14],by decide +kernel,by decide +kernel⟩
def p94:Equiv.Perm (Fin 15):=⟨![8,2,3,7,5,1,4,0,9,10,6,11,12,13,14],![7,5,1,2,6,4,10,3,0,8,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p95:Equiv.Perm (Fin 15):=⟨![2,8,3,7,1,5,0,4,9,10,6,11,12,13,14],![6,4,0,2,7,5,10,3,1,8,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p96:Equiv.Perm (Fin 15):=⟨![2,3,8,7,1,5,0,4,12,10,6,11,9,13,14],![6,4,0,1,7,5,10,3,2,12,9,11,8,13,14],by decide +kernel,by decide +kernel⟩
def p97:Equiv.Perm (Fin 15):=⟨![2,3,7,8,5,1,4,0,12,10,6,11,9,13,14],![7,5,0,1,6,4,10,2,3,12,9,11,8,13,14],by decide +kernel,by decide +kernel⟩
def p98:Equiv.Perm (Fin 15):=⟨![12,1,2,8,6,3,4,7,10,0,5,11,9,13,14],![9,1,2,5,6,10,4,7,3,12,8,11,0,13,14],by decide +kernel,by decide +kernel⟩
def p99:Equiv.Perm (Fin 15):=⟨![4,5,2,3,0,1,6,7,10,9,8,11,12,13,14],![4,5,2,3,0,1,6,7,10,9,8,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p100:Equiv.Perm (Fin 15):=⟨![1,12,8,2,3,6,7,4,10,0,5,11,9,13,14],![9,0,3,4,7,10,5,6,2,12,8,11,1,13,14],by decide +kernel,by decide +kernel⟩
def p101:Equiv.Perm (Fin 15):=⟨![5,4,2,3,1,0,7,6,10,9,8,11,12,13,14],![5,4,2,3,1,0,7,6,10,9,8,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p102:Equiv.Perm (Fin 15):=⟨![4,5,2,0,1,3,6,7,10,9,8,11,12,13,14],![3,4,2,5,0,1,6,7,10,9,8,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p103:Equiv.Perm (Fin 15):=⟨![5,4,0,2,1,3,7,6,10,9,8,11,12,13,14],![2,4,3,5,1,0,7,6,10,9,8,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p104:Equiv.Perm (Fin 15):=⟨![4,5,1,2,0,3,6,7,10,9,8,11,12,13,14],![4,2,3,5,0,1,6,7,10,9,8,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p105:Equiv.Perm (Fin 15):=⟨![4,2,3,8,6,7,12,1,10,0,5,11,9,13,14],![9,7,1,2,0,10,4,5,3,12,8,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p106:Equiv.Perm (Fin 15):=⟨![5,4,1,2,3,0,7,6,10,9,8,11,12,13,14],![5,2,3,4,1,0,7,6,10,9,8,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p107:Equiv.Perm (Fin 15):=⟨![2,4,8,3,7,6,1,12,10,0,5,11,9,13,14],![9,6,0,3,1,10,5,4,2,12,8,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p108:Equiv.Perm (Fin 15):=⟨![6,2,3,7,0,1,4,5,10,9,8,11,12,13,14],![4,5,1,2,6,7,0,3,10,9,8,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p109:Equiv.Perm (Fin 15):=⟨![2,6,3,7,1,0,5,4,10,9,8,11,12,13,14],![5,4,0,2,7,6,1,3,10,9,8,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p110:Equiv.Perm (Fin 15):=⟨![4,8,2,3,0,7,9,10,1,6,5,11,12,13,14],![4,8,2,3,0,10,9,5,1,6,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p111:Equiv.Perm (Fin 15):=⟨![4,1,2,8,6,3,12,10,7,0,5,11,9,13,14],![9,1,2,5,0,10,4,8,3,12,7,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p112:Equiv.Perm (Fin 15):=⟨![0,2,3,7,4,8,9,10,5,6,1,11,12,13,14],![0,10,1,2,4,8,9,3,5,6,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p113:Equiv.Perm (Fin 15):=⟨![8,4,2,3,7,0,10,9,1,6,5,11,12,13,14],![5,8,2,3,1,10,9,4,0,7,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p114:Equiv.Perm (Fin 15):=⟨![1,4,8,2,3,6,10,12,7,0,5,11,9,13,14],![9,0,3,4,1,10,5,8,2,12,6,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p115:Equiv.Perm (Fin 15):=⟨![2,0,3,7,8,4,10,9,5,6,1,11,12,13,14],![1,10,0,2,5,8,9,3,4,7,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p116:Equiv.Perm (Fin 15):=⟨![5,7,1,2,3,10,4,6,0,8,9,11,12,13,14],![8,2,3,4,6,0,7,1,9,10,5,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p117:Equiv.Perm (Fin 15):=⟨![2,5,8,3,7,10,0,12,6,1,4,11,9,13,14],![6,9,0,3,10,1,8,4,2,12,5,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p118:Equiv.Perm (Fin 15):=⟨![5,2,3,8,7,10,12,0,6,1,4,11,9,13,14],![7,9,1,2,10,0,8,4,3,12,5,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p119:Equiv.Perm (Fin 15):=⟨![0,2,3,8,4,10,9,7,5,6,1,11,12,13,14],![0,10,1,2,4,8,9,7,3,6,5,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p120:Equiv.Perm (Fin 15):=⟨![2,1,3,7,8,10,4,9,6,5,0,11,12,13,14],![10,1,0,2,6,9,8,3,4,7,5,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p121:Equiv.Perm (Fin 15):=⟨![2,3,7,8,5,10,12,0,4,1,6,11,9,13,14],![7,9,0,1,8,4,10,2,3,12,5,11,6,13,14],by decide +kernel,by decide +kernel⟩
def p122:Equiv.Perm (Fin 15):=⟨![8,2,3,7,10,1,4,9,0,5,6,11,12,13,14],![8,5,1,2,6,9,10,3,0,7,4,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p123:Equiv.Perm (Fin 15):=⟨![2,0,3,8,10,4,7,9,5,6,1,11,12,13,14],![1,10,0,2,5,8,9,6,3,7,4,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p124:Equiv.Perm (Fin 15):=⟨![2,3,8,7,10,5,0,12,4,1,6,11,9,13,14],![6,9,0,1,8,5,10,3,2,12,4,11,7,13,14],by decide +kernel,by decide +kernel⟩
def p125:Equiv.Perm (Fin 15):=⟨![1,2,3,10,5,7,4,6,9,8,0,11,12,13,14],![10,0,1,2,6,4,7,5,9,8,3,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p126:Equiv.Perm (Fin 15):=⟨![4,5,2,0,6,7,1,3,10,12,11,8,9,13,14],![3,6,2,7,0,1,4,5,11,12,8,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p127:Equiv.Perm (Fin 15):=⟨![5,4,0,2,7,6,1,3,10,12,11,8,9,13,14],![2,6,3,7,1,0,5,4,11,12,8,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p128:Equiv.Perm (Fin 15):=⟨![12,1,2,8,4,3,6,7,10,9,11,5,0,13,14],![12,1,2,5,4,11,6,7,3,9,8,10,0,13,14],by decide +kernel,by decide +kernel⟩
def p129:Equiv.Perm (Fin 15):=⟨![4,5,1,2,6,7,0,3,10,12,11,8,9,13,14],![6,2,3,7,0,1,4,5,11,12,8,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p130:Equiv.Perm (Fin 15):=⟨![4,2,3,8,12,1,6,7,10,9,11,5,0,13,14],![12,5,1,2,0,11,6,7,3,9,8,10,4,13,14],by decide +kernel,by decide +kernel⟩
def p131:Equiv.Perm (Fin 15):=⟨![1,12,8,2,3,4,7,6,10,9,11,5,0,13,14],![12,0,3,4,5,11,7,6,2,9,8,10,1,13,14],by decide +kernel,by decide +kernel⟩
def p132:Equiv.Perm (Fin 15):=⟨![5,4,1,2,7,6,3,0,10,12,11,8,9,13,14],![7,2,3,6,1,0,5,4,11,12,8,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p133:Equiv.Perm (Fin 15):=⟨![2,4,8,3,1,12,7,6,10,9,11,5,0,13,14],![12,4,0,3,1,11,7,6,2,9,8,10,5,13,14],by decide +kernel,by decide +kernel⟩
def p134:Equiv.Perm (Fin 15):=⟨![4,5,2,3,6,7,0,1,10,12,11,8,9,13,14],![6,7,2,3,0,1,4,5,11,12,8,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p135:Equiv.Perm (Fin 15):=⟨![5,4,2,3,7,6,1,0,10,12,11,8,9,13,14],![7,6,2,3,1,0,5,4,11,12,8,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p136:Equiv.Perm (Fin 15):=⟨![6,2,3,7,4,5,0,1,10,12,11,8,9,13,14],![6,7,1,2,4,5,0,3,11,12,8,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p137:Equiv.Perm (Fin 15):=⟨![2,6,3,7,5,4,1,0,10,12,11,8,9,13,14],![7,6,0,2,5,4,1,3,11,12,8,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p138:Equiv.Perm (Fin 15):=⟨![4,6,0,1,5,7,3,10,2,12,11,9,8,13,14],![2,3,8,6,0,4,1,5,12,11,7,10,9,13,14],by decide +kernel,by decide +kernel⟩
def p139:Equiv.Perm (Fin 15):=⟨![4,2,3,5,12,7,9,10,1,6,11,8,0,13,14],![12,8,1,2,0,3,9,5,11,6,7,10,4,13,14],by decide +kernel,by decide +kernel⟩
def p140:Equiv.Perm (Fin 15):=⟨![6,2,3,7,12,5,0,10,1,4,11,8,9,13,14],![6,8,1,2,9,5,0,3,11,12,7,10,4,13,14],by decide +kernel,by decide +kernel⟩
def p141:Equiv.Perm (Fin 15):=⟨![2,4,5,3,7,12,10,9,1,6,11,8,0,13,14],![12,8,0,3,1,2,9,4,11,7,6,10,5,13,14],by decide +kernel,by decide +kernel⟩
def p142:Equiv.Perm (Fin 15):=⟨![2,6,3,7,5,12,10,0,1,4,11,8,9,13,14],![7,8,0,2,9,4,1,3,11,12,6,10,5,13,14],by decide +kernel,by decide +kernel⟩
def p143:Equiv.Perm (Fin 15):=⟨![0,1,3,10,5,7,4,6,9,8,11,2,12,13,14],![0,1,11,2,6,4,7,5,9,8,3,10,12,13,14],by decide +kernel,by decide +kernel⟩
def p144:Equiv.Perm (Fin 15):=⟨![5,0,1,7,8,3,12,10,6,11,9,2,4,13,14],![1,2,11,5,12,0,8,3,4,10,7,9,6,13,14],by decide +kernel,by decide +kernel⟩
def p145:Equiv.Perm (Fin 15):=⟨![0,5,7,1,3,8,10,12,6,11,9,2,4,13,14],![0,3,11,4,12,1,8,2,5,10,6,9,7,13,14],by decide +kernel,by decide +kernel⟩
def p146:Equiv.Perm (Fin 15):=⟨![5,7,0,1,4,6,3,10,11,12,2,9,8,13,14],![2,3,10,6,4,0,5,1,12,11,7,8,9,13,14],by decide +kernel,by decide +kernel⟩
def p147:Equiv.Perm (Fin 15):=⟨![12,5,2,3,6,7,0,10,11,4,1,8,9,13,14],![6,10,2,3,9,1,4,5,11,12,7,8,0,13,14],by decide +kernel,by decide +kernel⟩
def p148:Equiv.Perm (Fin 15):=⟨![12,2,3,5,4,7,9,10,11,6,1,8,0,13,14],![12,10,1,2,4,3,9,5,11,6,7,8,0,13,14],by decide +kernel,by decide +kernel⟩
def p149:Equiv.Perm (Fin 15):=⟨![5,12,2,3,7,6,10,0,11,4,1,8,9,13,14],![7,10,2,3,9,0,5,4,11,12,6,8,1,13,14],by decide +kernel,by decide +kernel⟩
def p150:Equiv.Perm (Fin 15):=⟨![2,12,5,3,7,4,10,9,11,6,1,8,0,13,14],![12,10,0,3,5,2,9,4,11,7,6,8,1,13,14],by decide +kernel,by decide +kernel⟩
def p151:Equiv.Perm (Fin 15):=⟨![5,7,0,1,3,10,4,6,11,8,9,2,12,13,14],![2,3,11,4,6,0,7,1,9,10,5,8,12,13,14],by decide +kernel,by decide +kernel⟩
def p152:Equiv.Perm (Fin 15):=⟨![0,1,5,4,2,3,6,7,8,10,9,11,13,12,14],![0,1,4,5,3,2,6,7,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p153:Equiv.Perm (Fin 15):=⟨![0,1,5,4,2,3,6,7,8,10,12,11,13,9,14],![0,1,4,5,3,2,6,7,8,13,9,11,10,12,14],by decide +kernel,by decide +kernel⟩
def p154:Equiv.Perm (Fin 15):=⟨![6,2,1,12,8,3,4,7,5,10,9,11,13,0,14],![13,2,1,5,6,8,0,7,4,10,9,11,3,12,14],by decide +kernel,by decide +kernel⟩
def p155:Equiv.Perm (Fin 15):=⟨![1,0,4,5,2,3,7,6,8,10,12,11,13,9,14],![1,0,4,5,2,3,7,6,8,13,9,11,10,12,14],by decide +kernel,by decide +kernel⟩
def p156:Equiv.Perm (Fin 15):=⟨![2,6,12,1,3,8,7,4,5,10,9,11,13,0,14],![13,3,0,4,7,8,1,6,5,10,9,11,2,12,14],by decide +kernel,by decide +kernel⟩
def p157:Equiv.Perm (Fin 15):=⟨![1,0,6,2,3,7,5,4,8,10,12,11,13,9,14],![1,0,3,4,7,6,2,5,8,13,9,11,10,12,14],by decide +kernel,by decide +kernel⟩
def p158:Equiv.Perm (Fin 15):=⟨![0,1,2,6,3,7,4,5,8,10,12,11,13,9,14],![0,1,2,4,6,7,3,5,8,13,9,11,10,12,14],by decide +kernel,by decide +kernel⟩
def p159:Equiv.Perm (Fin 15):=⟨![6,2,3,4,8,7,12,1,5,10,9,11,13,0,14],![13,7,1,2,3,8,0,5,4,10,9,11,6,12,14],by decide +kernel,by decide +kernel⟩
def p160:Equiv.Perm (Fin 15):=⟨![0,1,4,5,2,3,7,6,8,10,12,11,13,9,14],![0,1,4,5,2,3,7,6,8,13,9,11,10,12,14],by decide +kernel,by decide +kernel⟩
def p161:Equiv.Perm (Fin 15):=⟨![2,6,4,3,7,8,1,12,5,10,9,11,13,0,14],![13,6,0,3,2,8,1,4,5,10,9,11,7,12,14],by decide +kernel,by decide +kernel⟩
def p162:Equiv.Perm (Fin 15):=⟨![0,1,5,4,3,2,6,7,8,10,12,11,13,9,14],![0,1,5,4,3,2,6,7,8,13,9,11,10,12,14],by decide +kernel,by decide +kernel⟩
def p163:Equiv.Perm (Fin 15):=⟨![4,5,1,0,2,3,6,7,10,8,9,11,13,12,14],![3,2,4,5,0,1,6,7,9,10,8,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p164:Equiv.Perm (Fin 15):=⟨![12,1,2,6,8,3,4,7,10,5,0,11,13,9,14],![10,1,2,5,6,9,3,7,4,13,8,11,0,12,14],by decide +kernel,by decide +kernel⟩
def p165:Equiv.Perm (Fin 15):=⟨![5,4,0,1,2,3,7,6,10,8,9,11,13,12,14],![2,3,4,5,1,0,7,6,9,10,8,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p166:Equiv.Perm (Fin 15):=⟨![1,12,6,2,3,8,7,4,10,5,0,11,13,9,14],![10,0,3,4,7,9,2,6,5,13,8,11,1,12,14],by decide +kernel,by decide +kernel⟩
def p167:Equiv.Perm (Fin 15):=⟨![6,2,1,0,3,7,4,5,10,8,9,11,13,12,14],![3,2,1,4,6,7,0,5,9,10,8,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p168:Equiv.Perm (Fin 15):=⟨![2,6,0,1,3,7,5,4,10,8,9,11,13,12,14],![2,3,0,4,7,6,1,5,9,10,8,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p169:Equiv.Perm (Fin 15):=⟨![4,2,3,6,8,7,12,1,10,5,0,11,13,9,14],![10,7,1,2,0,9,3,5,4,13,8,11,6,12,14],by decide +kernel,by decide +kernel⟩
def p170:Equiv.Perm (Fin 15):=⟨![4,5,0,1,3,2,6,7,10,8,9,11,13,12,14],![2,3,5,4,0,1,6,7,9,10,8,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p171:Equiv.Perm (Fin 15):=⟨![2,4,6,3,7,8,1,12,10,5,0,11,13,9,14],![10,6,0,3,1,9,2,4,5,13,8,11,7,12,14],by decide +kernel,by decide +kernel⟩
def p172:Equiv.Perm (Fin 15):=⟨![4,2,3,9,5,7,12,10,1,8,0,11,13,6,14],![10,8,1,2,0,4,13,5,9,3,7,11,6,12,14],by decide +kernel,by decide +kernel⟩
def p173:Equiv.Perm (Fin 15):=⟨![2,4,9,3,7,5,10,12,1,8,0,11,13,6,14],![10,8,0,3,1,5,13,4,9,2,6,11,7,12,14],by decide +kernel,by decide +kernel⟩
def p174:Equiv.Perm (Fin 15):=⟨![4,6,0,1,3,10,5,7,2,9,8,11,13,12,14],![2,3,8,4,0,6,1,7,10,9,5,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p175:Equiv.Perm (Fin 15):=⟨![2,0,6,3,7,10,5,12,8,1,4,11,13,9,14],![1,9,0,3,10,6,2,4,8,13,5,11,7,12,14],by decide +kernel,by decide +kernel⟩
def p176:Equiv.Perm (Fin 15):=⟨![0,2,3,6,7,10,12,5,8,1,4,11,13,9,14],![0,9,1,2,10,7,3,4,8,13,5,11,6,12,14],by decide +kernel,by decide +kernel⟩
def p177:Equiv.Perm (Fin 15):=⟨![0,1,6,4,3,10,5,7,9,2,12,11,13,8,14],![0,1,9,4,3,6,2,7,13,8,5,11,10,12,14],by decide +kernel,by decide +kernel⟩
def p178:Equiv.Perm (Fin 15):=⟨![4,0,1,5,8,2,3,7,10,6,11,12,13,9,14],![1,2,5,6,0,3,9,7,4,13,8,10,11,12,14],by decide +kernel,by decide +kernel⟩
def p179:Equiv.Perm (Fin 15):=⟨![0,4,5,1,2,8,3,7,10,6,11,12,13,9,14],![0,3,4,6,1,2,9,7,5,13,8,10,11,12,14],by decide +kernel,by decide +kernel⟩
def p180:Equiv.Perm (Fin 15):=⟨![0,4,8,2,1,5,3,7,10,9,11,12,13,6,14],![0,4,3,6,1,5,13,7,2,9,8,10,11,12,14],by decide +kernel,by decide +kernel⟩
def p181:Equiv.Perm (Fin 15):=⟨![4,0,2,8,5,1,3,7,10,9,11,12,13,6,14],![1,5,2,6,0,4,13,7,3,9,8,10,11,12,14],by decide +kernel,by decide +kernel⟩
def p182:Equiv.Perm (Fin 15):=⟨![4,0,1,5,2,3,8,7,10,6,11,9,13,12,14],![1,2,4,5,0,3,9,7,6,11,8,10,13,12,14],by decide +kernel,by decide +kernel⟩
def p183:Equiv.Perm (Fin 15):=⟨![12,0,1,7,8,2,5,3,10,4,11,6,13,9,14],![1,2,5,7,9,6,11,3,4,13,8,10,0,12,14],by decide +kernel,by decide +kernel⟩
def p184:Equiv.Perm (Fin 15):=⟨![12,0,2,5,9,1,4,3,10,6,11,7,13,8,14],![1,5,2,7,6,3,9,11,13,4,8,10,0,12,14],by decide +kernel,by decide +kernel⟩
def p185:Equiv.Perm (Fin 15):=⟨![4,0,2,3,5,1,8,7,10,12,11,9,13,6,14],![1,5,2,3,0,4,13,7,6,11,8,10,9,12,14],by decide +kernel,by decide +kernel⟩
def p186:Equiv.Perm (Fin 15):=⟨![12,0,1,4,5,2,9,3,10,7,11,8,13,6,14],![1,2,5,7,3,4,13,9,11,6,8,10,0,12,14],by decide +kernel,by decide +kernel⟩
def p187:Equiv.Perm (Fin 15):=⟨![0,4,5,1,2,3,7,8,10,6,11,9,13,12,14],![0,3,4,5,1,2,9,6,7,11,8,10,13,12,14],by decide +kernel,by decide +kernel⟩
def p188:Equiv.Perm (Fin 15):=⟨![0,12,7,1,2,8,3,5,10,4,11,6,13,9,14],![0,3,4,6,9,7,11,2,5,13,8,10,1,12,14],by decide +kernel,by decide +kernel⟩
def p189:Equiv.Perm (Fin 15):=⟨![0,12,5,2,1,9,3,4,10,6,11,7,13,8,14],![0,4,3,6,7,2,9,11,13,5,8,10,1,12,14],by decide +kernel,by decide +kernel⟩
def p190:Equiv.Perm (Fin 15):=⟨![0,4,2,3,1,5,7,8,10,12,11,9,13,6,14],![0,4,2,3,1,5,13,6,7,11,8,10,9,12,14],by decide +kernel,by decide +kernel⟩
def p191:Equiv.Perm (Fin 15):=⟨![0,12,4,1,2,5,3,9,10,7,11,8,13,6,14],![0,3,4,6,2,5,13,9,11,7,8,10,1,12,14],by decide +kernel,by decide +kernel⟩
def p192:Equiv.Perm (Fin 15):=⟨![0,4,8,2,3,7,1,5,10,9,11,6,13,12,14],![0,6,3,4,1,7,11,5,2,9,8,10,13,12,14],by decide +kernel,by decide +kernel⟩
def p193:Equiv.Perm (Fin 15):=⟨![4,0,2,8,3,7,5,1,10,9,11,6,13,12,14],![1,7,2,4,0,6,11,5,3,9,8,10,13,12,14],by decide +kernel,by decide +kernel⟩
def p194:Equiv.Perm (Fin 15):=⟨![4,0,2,3,8,7,5,1,10,12,11,6,13,9,14],![1,7,2,3,0,6,11,5,4,13,8,10,9,12,14],by decide +kernel,by decide +kernel⟩
def p195:Equiv.Perm (Fin 15):=⟨![12,0,1,4,9,3,5,2,10,7,11,6,13,8,14],![1,2,7,5,3,6,11,9,13,4,8,10,0,12,14],by decide +kernel,by decide +kernel⟩
def p196:Equiv.Perm (Fin 15):=⟨![0,4,2,3,7,8,1,5,10,12,11,6,13,9,14],![0,6,2,3,1,7,11,4,5,13,8,10,9,12,14],by decide +kernel,by decide +kernel⟩
def p197:Equiv.Perm (Fin 15):=⟨![0,12,4,1,3,9,2,5,10,7,11,6,13,8,14],![0,3,6,4,2,7,11,9,13,5,8,10,1,12,14],by decide +kernel,by decide +kernel⟩
def p198:Equiv.Perm (Fin 15):=⟨![12,0,1,5,7,3,8,10,2,6,11,9,13,4,14],![1,2,8,5,13,3,9,4,6,11,7,10,0,12,14],by decide +kernel,by decide +kernel⟩
def p199:Equiv.Perm (Fin 15):=⟨![0,12,5,1,3,7,10,8,2,6,11,9,13,4,14],![0,3,8,4,13,2,9,5,7,11,6,10,1,12,14],by decide +kernel,by decide +kernel⟩
def p200:Equiv.Perm (Fin 15):=⟨![5,4,6,7,2,0,1,3,10,11,9,8,13,12,14],![5,6,4,7,1,0,2,3,11,10,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p201:Equiv.Perm (Fin 15):=⟨![4,5,7,6,0,2,1,3,10,11,9,8,13,12,14],![4,6,5,7,0,1,3,2,11,10,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p202:Equiv.Perm (Fin 15):=⟨![4,5,7,6,1,2,0,3,10,11,9,8,13,12,14],![6,4,5,7,0,1,3,2,11,10,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p203:Equiv.Perm (Fin 15):=⟨![12,1,2,4,8,3,6,7,10,11,0,5,13,9,14],![10,1,2,5,3,11,6,7,4,13,8,9,0,12,14],by decide +kernel,by decide +kernel⟩
def p204:Equiv.Perm (Fin 15):=⟨![4,2,1,12,8,3,6,7,10,11,0,5,13,9,14],![10,2,1,5,0,11,6,7,4,13,8,9,3,12,14],by decide +kernel,by decide +kernel⟩
def p205:Equiv.Perm (Fin 15):=⟨![5,4,6,7,1,2,3,0,10,11,9,8,13,12,14],![7,4,5,6,1,0,2,3,11,10,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p206:Equiv.Perm (Fin 15):=⟨![1,12,4,2,3,8,7,6,10,11,0,5,13,9,14],![10,0,3,4,2,11,7,6,5,13,8,9,1,12,14],by decide +kernel,by decide +kernel⟩
def p207:Equiv.Perm (Fin 15):=⟨![2,4,12,1,3,8,7,6,10,11,0,5,13,9,14],![10,3,0,4,1,11,7,6,5,13,8,9,2,12,14],by decide +kernel,by decide +kernel⟩
def p208:Equiv.Perm (Fin 15):=⟨![5,4,6,2,3,7,1,0,10,11,9,8,13,12,14],![7,6,3,4,1,0,2,5,11,10,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p209:Equiv.Perm (Fin 15):=⟨![4,5,2,6,3,7,0,1,10,11,9,8,13,12,14],![6,7,2,4,0,1,3,5,11,10,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p210:Equiv.Perm (Fin 15):=⟨![6,2,5,4,3,7,0,1,10,11,9,8,13,12,14],![6,7,1,4,3,2,0,5,11,10,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p211:Equiv.Perm (Fin 15):=⟨![2,6,4,5,3,7,1,0,10,11,9,8,13,12,14],![7,6,0,4,2,3,1,5,11,10,8,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p212:Equiv.Perm (Fin 15):=⟨![6,4,5,7,0,1,3,10,2,11,8,9,13,12,14],![4,5,8,6,1,2,0,3,10,11,7,9,13,12,14],by decide +kernel,by decide +kernel⟩
def p213:Equiv.Perm (Fin 15):=⟨![0,2,5,12,3,7,6,10,8,11,4,1,13,9,14],![0,11,1,4,10,2,6,5,8,13,7,9,3,12,14],by decide +kernel,by decide +kernel⟩
def p214:Equiv.Perm (Fin 15):=⟨![4,2,3,12,5,7,9,10,1,11,0,8,13,6,14],![10,8,1,2,0,4,13,5,11,6,7,9,3,12,14],by decide +kernel,by decide +kernel⟩
def p215:Equiv.Perm (Fin 15):=⟨![2,0,12,5,3,7,10,6,8,11,4,1,13,9,14],![1,11,0,4,10,3,7,5,8,13,6,9,2,12,14],by decide +kernel,by decide +kernel⟩
def p216:Equiv.Perm (Fin 15):=⟨![2,4,12,3,7,5,10,9,1,11,0,8,13,6,14],![10,8,0,3,1,5,13,4,11,7,6,9,2,12,14],by decide +kernel,by decide +kernel⟩
def p217:Equiv.Perm (Fin 15):=⟨![0,1,5,7,3,10,6,4,9,11,12,2,13,8,14],![0,1,11,4,7,2,6,3,13,8,5,9,10,12,14],by decide +kernel,by decide +kernel⟩
def p218:Equiv.Perm (Fin 15):=⟨![4,6,7,5,1,2,3,10,11,0,8,9,13,12,14],![9,4,5,6,0,3,1,2,10,11,7,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p219:Equiv.Perm (Fin 15):=⟨![12,0,2,5,8,3,7,10,11,6,1,4,13,9,14],![1,10,2,5,11,3,9,6,4,13,7,8,0,12,14],by decide +kernel,by decide +kernel⟩
def p220:Equiv.Perm (Fin 15):=⟨![0,12,5,2,3,8,7,10,11,6,1,4,13,9,14],![0,10,3,4,11,2,9,6,5,13,7,8,1,12,14],by decide +kernel,by decide +kernel⟩
def p221:Equiv.Perm (Fin 15):=⟨![4,9,1,2,3,7,8,10,11,6,5,0,13,12,14],![11,2,3,4,0,10,9,5,6,1,7,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p222:Equiv.Perm (Fin 15):=⟨![9,0,2,7,3,8,5,10,11,4,1,6,13,12,14],![1,10,2,4,9,6,11,3,5,0,7,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p223:Equiv.Perm (Fin 15):=⟨![4,2,1,9,3,7,6,10,11,8,0,5,13,12,14],![10,2,1,4,0,11,6,5,9,3,7,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p224:Equiv.Perm (Fin 15):=⟨![12,0,2,3,8,7,5,10,11,4,1,6,13,9,14],![1,10,2,3,9,6,11,5,4,13,7,8,0,12,14],by decide +kernel,by decide +kernel⟩
def p225:Equiv.Perm (Fin 15):=⟨![12,1,2,4,8,3,6,10,11,7,0,5,13,9,14],![10,1,2,5,3,11,6,9,4,13,7,8,0,12,14],by decide +kernel,by decide +kernel⟩
def p226:Equiv.Perm (Fin 15):=⟨![0,9,7,2,3,8,10,5,11,4,1,6,13,12,14],![0,10,3,4,9,7,11,2,5,1,6,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p227:Equiv.Perm (Fin 15):=⟨![4,9,2,8,3,7,10,1,11,0,5,6,13,12,14],![9,7,2,4,0,10,11,5,3,1,6,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p228:Equiv.Perm (Fin 15):=⟨![2,4,9,1,3,7,10,6,11,8,0,5,13,12,14],![10,3,0,4,1,11,7,5,9,2,6,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p229:Equiv.Perm (Fin 15):=⟨![0,12,2,3,7,8,10,5,11,4,1,6,13,9,14],![0,10,2,3,9,7,11,4,5,13,6,8,1,12,14],by decide +kernel,by decide +kernel⟩
def p230:Equiv.Perm (Fin 15):=⟨![1,12,4,2,3,8,10,6,11,7,0,5,13,9,14],![10,0,3,4,2,11,7,9,5,13,6,8,1,12,14],by decide +kernel,by decide +kernel⟩
def p231:Equiv.Perm (Fin 15):=⟨![4,6,1,2,3,10,5,7,11,9,8,0,13,12,14],![11,2,3,4,0,6,1,7,10,9,5,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p232:Equiv.Perm (Fin 15):=⟨![2,4,6,3,7,10,1,9,11,5,0,8,13,12,14],![10,6,0,3,1,9,2,4,11,7,5,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p233:Equiv.Perm (Fin 15):=⟨![4,2,3,6,7,10,9,1,11,5,0,8,13,12,14],![10,7,1,2,0,9,3,4,11,6,5,8,13,12,14],by decide +kernel,by decide +kernel⟩
def p234:Equiv.Perm (Fin 15):=⟨![12,1,2,8,6,3,4,7,10,9,11,13,0,5,14],![12,1,2,5,6,13,4,7,3,9,8,10,0,11,14],by decide +kernel,by decide +kernel⟩
def p235:Equiv.Perm (Fin 15):=⟨![4,5,2,3,0,1,6,7,10,12,11,13,9,8,14],![4,5,2,3,0,1,6,7,13,12,8,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p236:Equiv.Perm (Fin 15):=⟨![1,12,8,2,3,6,7,4,10,9,11,13,0,5,14],![12,0,3,4,7,13,5,6,2,9,8,10,1,11,14],by decide +kernel,by decide +kernel⟩
def p237:Equiv.Perm (Fin 15):=⟨![5,4,2,3,1,0,7,6,10,12,11,13,9,8,14],![5,4,2,3,1,0,7,6,13,12,8,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p238:Equiv.Perm (Fin 15):=⟨![4,5,2,0,1,3,6,7,10,12,11,13,9,8,14],![3,4,2,5,0,1,6,7,13,12,8,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p239:Equiv.Perm (Fin 15):=⟨![5,4,0,2,1,3,7,6,10,12,11,13,9,8,14],![2,4,3,5,1,0,7,6,13,12,8,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p240:Equiv.Perm (Fin 15):=⟨![4,5,1,2,0,3,6,7,10,12,11,13,9,8,14],![4,2,3,5,0,1,6,7,13,12,8,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p241:Equiv.Perm (Fin 15):=⟨![4,2,3,8,6,7,12,1,10,9,11,13,0,5,14],![12,7,1,2,0,13,4,5,3,9,8,10,6,11,14],by decide +kernel,by decide +kernel⟩
def p242:Equiv.Perm (Fin 15):=⟨![5,4,1,2,3,0,7,6,10,12,11,13,9,8,14],![5,2,3,4,1,0,7,6,13,12,8,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p243:Equiv.Perm (Fin 15):=⟨![2,4,8,3,7,6,1,12,10,9,11,13,0,5,14],![12,6,0,3,1,13,5,4,2,9,8,10,7,11,14],by decide +kernel,by decide +kernel⟩
def p244:Equiv.Perm (Fin 15):=⟨![6,2,3,7,0,1,4,5,10,12,11,13,9,8,14],![4,5,1,2,6,7,0,3,13,12,8,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p245:Equiv.Perm (Fin 15):=⟨![2,6,3,7,1,0,5,4,10,12,11,13,9,8,14],![5,4,0,2,7,6,1,3,13,12,8,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p246:Equiv.Perm (Fin 15):=⟨![4,2,3,5,9,7,12,10,1,6,11,13,0,8,14],![12,8,1,2,0,3,9,5,13,4,7,10,6,11,14],by decide +kernel,by decide +kernel⟩
def p247:Equiv.Perm (Fin 15):=⟨![2,4,5,3,7,9,10,12,1,6,11,13,0,8,14],![12,8,0,3,1,2,9,4,13,5,6,10,7,11,14],by decide +kernel,by decide +kernel⟩
def p248:Equiv.Perm (Fin 15):=⟨![4,6,0,1,3,10,5,7,2,12,11,13,8,9,14],![2,3,8,4,0,6,1,7,12,13,5,10,9,11,14],by decide +kernel,by decide +kernel⟩
def p249:Equiv.Perm (Fin 15):=⟨![6,2,3,7,0,10,12,5,1,4,11,13,9,8,14],![4,8,1,2,9,7,0,3,13,12,5,10,6,11,14],by decide +kernel,by decide +kernel⟩
def p250:Equiv.Perm (Fin 15):=⟨![2,6,3,7,10,0,5,12,1,4,11,13,9,8,14],![5,8,0,2,9,6,1,3,13,12,4,10,7,11,14],by decide +kernel,by decide +kernel⟩
def p251:Equiv.Perm (Fin 15):=⟨![0,1,3,10,4,6,5,7,9,8,11,13,12,2,14],![0,1,13,2,4,6,5,7,9,8,3,10,12,11,14],by decide +kernel,by decide +kernel⟩
def p252:Equiv.Perm (Fin 15):=⟨![4,5,1,0,2,3,6,7,10,11,12,13,8,9,14],![3,2,4,5,0,1,6,7,12,13,8,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p253:Equiv.Perm (Fin 15):=⟨![12,1,2,6,8,3,4,7,10,11,9,13,5,0,14],![13,1,2,5,6,12,3,7,4,10,8,9,0,11,14],by decide +kernel,by decide +kernel⟩
def p254:Equiv.Perm (Fin 15):=⟨![5,4,0,1,2,3,7,6,10,11,12,13,8,9,14],![2,3,4,5,1,0,7,6,12,13,8,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p255:Equiv.Perm (Fin 15):=⟨![1,12,6,2,3,8,7,4,10,11,9,13,5,0,14],![13,0,3,4,7,12,2,6,5,10,8,9,1,11,14],by decide +kernel,by decide +kernel⟩
def p256:Equiv.Perm (Fin 15):=⟨![6,2,1,0,3,7,4,5,10,11,12,13,8,9,14],![3,2,1,4,6,7,0,5,12,13,8,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p257:Equiv.Perm (Fin 15):=⟨![2,6,0,1,3,7,5,4,10,11,12,13,8,9,14],![2,3,0,4,7,6,1,5,12,13,8,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p258:Equiv.Perm (Fin 15):=⟨![4,2,3,6,8,7,12,1,10,11,9,13,5,0,14],![13,7,1,2,0,12,3,5,4,10,8,9,6,11,14],by decide +kernel,by decide +kernel⟩
def p259:Equiv.Perm (Fin 15):=⟨![4,5,0,1,3,2,6,7,10,11,12,13,8,9,14],![2,3,5,4,0,1,6,7,12,13,8,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p260:Equiv.Perm (Fin 15):=⟨![2,4,6,3,7,8,1,12,10,11,9,13,5,0,14],![13,6,0,3,1,12,2,4,5,10,8,9,7,11,14],by decide +kernel,by decide +kernel⟩
def p261:Equiv.Perm (Fin 15):=⟨![4,8,2,0,3,7,9,10,1,11,12,13,5,6,14],![3,8,2,4,0,12,13,5,1,6,7,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p262:Equiv.Perm (Fin 15):=⟨![0,2,8,4,3,7,9,10,5,11,12,13,1,6,14],![0,12,1,4,3,8,13,5,2,6,7,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p263:Equiv.Perm (Fin 15):=⟨![4,1,2,6,8,3,12,10,7,11,9,13,5,0,14],![13,1,2,5,0,12,3,8,4,10,7,9,6,11,14],by decide +kernel,by decide +kernel⟩
def p264:Equiv.Perm (Fin 15):=⟨![8,4,0,2,3,7,10,9,1,11,12,13,5,6,14],![2,8,3,4,1,12,13,5,0,7,6,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p265:Equiv.Perm (Fin 15):=⟨![2,0,4,8,3,7,10,9,5,11,12,13,1,6,14],![1,12,0,4,2,8,13,5,3,7,6,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p266:Equiv.Perm (Fin 15):=⟨![1,4,6,2,3,8,10,12,7,11,9,13,5,0,14],![13,0,3,4,1,12,2,8,5,10,6,9,7,11,14],by decide +kernel,by decide +kernel⟩
def p267:Equiv.Perm (Fin 15):=⟨![5,7,1,2,3,10,4,6,0,11,12,13,9,8,14],![8,2,3,4,6,0,7,1,13,12,5,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p268:Equiv.Perm (Fin 15):=⟨![8,2,1,3,7,10,4,9,0,11,12,13,6,5,14],![8,2,1,3,6,13,12,4,0,7,5,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p269:Equiv.Perm (Fin 15):=⟨![2,0,4,3,8,10,7,9,5,11,12,13,1,6,14],![1,12,0,3,2,8,13,6,4,7,5,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p270:Equiv.Perm (Fin 15):=⟨![0,2,3,4,8,10,9,7,5,11,12,13,1,6,14],![0,12,1,2,3,8,13,7,4,6,5,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p271:Equiv.Perm (Fin 15):=⟨![2,1,3,8,7,10,4,9,6,11,12,13,0,5,14],![12,1,0,2,6,13,8,4,3,7,5,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p272:Equiv.Perm (Fin 15):=⟨![1,2,7,5,3,10,4,6,9,11,12,13,0,8,14],![12,0,1,4,6,3,7,2,13,8,5,9,10,11,14],by decide +kernel,by decide +kernel⟩
def p273:Equiv.Perm (Fin 15):=⟨![5,2,3,7,1,10,12,6,0,11,4,13,9,8,14],![8,4,1,2,10,0,7,3,13,12,5,9,6,11,14],by decide +kernel,by decide +kernel⟩
def p274:Equiv.Perm (Fin 15):=⟨![2,3,7,5,8,10,12,0,4,11,9,13,6,1,14],![7,13,0,1,8,3,12,2,4,10,5,9,6,11,14],by decide +kernel,by decide +kernel⟩
def p275:Equiv.Perm (Fin 15):=⟨![2,5,3,7,10,1,6,12,0,11,4,13,9,8,14],![8,5,0,2,10,1,6,3,13,12,4,9,7,11,14],by decide +kernel,by decide +kernel⟩
def p276:Equiv.Perm (Fin 15):=⟨![2,3,5,7,10,8,0,12,4,11,9,13,6,1,14],![6,13,0,1,8,2,12,3,5,10,4,9,7,11,14],by decide +kernel,by decide +kernel⟩
def p277:Equiv.Perm (Fin 15):=⟨![12,5,2,0,1,3,6,10,11,4,7,13,9,8,14],![3,4,2,5,9,1,6,10,13,12,7,8,0,11,14],by decide +kernel,by decide +kernel⟩
def p278:Equiv.Perm (Fin 15):=⟨![12,7,1,0,2,3,4,10,11,5,6,13,8,9,14],![3,2,4,5,6,9,10,1,12,13,7,8,0,11,14],by decide +kernel,by decide +kernel⟩
def p279:Equiv.Perm (Fin 15):=⟨![12,7,1,2,0,3,4,10,11,6,5,13,9,8,14],![4,2,3,5,6,10,9,1,13,12,7,8,0,11,14],by decide +kernel,by decide +kernel⟩
def p280:Equiv.Perm (Fin 15):=⟨![9,2,3,0,1,8,12,10,11,5,6,13,7,4,14],![3,4,1,2,13,9,10,12,5,0,7,8,6,11,14],by decide +kernel,by decide +kernel⟩
def p281:Equiv.Perm (Fin 15):=⟨![12,5,0,1,3,2,6,10,11,7,4,13,8,9,14],![2,3,5,4,10,1,6,9,12,13,7,8,0,11,14],by decide +kernel,by decide +kernel⟩
def p282:Equiv.Perm (Fin 15):=⟨![7,12,0,1,2,3,10,4,11,5,6,13,8,9,14],![2,3,4,5,7,9,10,0,12,13,6,8,1,11,14],by decide +kernel,by decide +kernel⟩
def p283:Equiv.Perm (Fin 15):=⟨![5,12,0,2,1,3,10,6,11,4,7,13,9,8,14],![2,4,3,5,9,0,7,10,13,12,6,8,1,11,14],by decide +kernel,by decide +kernel⟩
def p284:Equiv.Perm (Fin 15):=⟨![5,12,0,1,2,3,10,6,11,7,4,13,8,9,14],![2,3,4,5,10,0,7,9,12,13,6,8,1,11,14],by decide +kernel,by decide +kernel⟩
def p285:Equiv.Perm (Fin 15):=⟨![7,12,1,2,3,0,10,4,11,6,5,13,9,8,14],![5,2,3,4,7,10,9,0,13,12,6,8,1,11,14],by decide +kernel,by decide +kernel⟩
def p286:Equiv.Perm (Fin 15):=⟨![2,9,0,3,8,1,10,12,11,5,6,13,7,4,14],![2,5,0,3,13,9,10,12,4,1,6,8,7,11,14],by decide +kernel,by decide +kernel⟩
def p287:Equiv.Perm (Fin 15):=⟨![6,0,2,1,3,10,12,5,11,4,7,13,9,8,14],![1,3,2,4,9,7,0,10,13,12,5,8,6,11,14],by decide +kernel,by decide +kernel⟩
def p288:Equiv.Perm (Fin 15):=⟨![1,4,0,2,3,10,7,12,11,5,6,13,8,9,14],![2,0,3,4,1,9,10,6,12,13,5,8,7,11,14],by decide +kernel,by decide +kernel⟩
def p289:Equiv.Perm (Fin 15):=⟨![4,1,2,0,3,10,12,7,11,5,6,13,8,9,14],![3,1,2,4,0,9,10,7,12,13,5,8,6,11,14],by decide +kernel,by decide +kernel⟩
def p290:Equiv.Perm (Fin 15):=⟨![0,6,1,2,3,10,5,12,11,4,7,13,9,8,14],![0,2,3,4,9,6,1,10,13,12,5,8,7,11,14],by decide +kernel,by decide +kernel⟩
def p291:Equiv.Perm (Fin 15):=⟨![4,1,2,3,0,10,12,7,11,6,5,13,9,8,14],![4,1,2,3,0,10,9,7,13,12,5,8,6,11,14],by decide +kernel,by decide +kernel⟩
def p292:Equiv.Perm (Fin 15):=⟨![0,6,1,3,2,10,5,12,11,7,4,13,8,9,14],![0,2,4,3,10,6,1,9,12,13,5,8,7,11,14],by decide +kernel,by decide +kernel⟩
def p293:Equiv.Perm (Fin 15):=⟨![6,0,1,3,10,2,12,5,11,7,4,13,8,9,14],![1,2,5,3,10,7,0,9,12,13,4,8,6,11,14],by decide +kernel,by decide +kernel⟩
def p294:Equiv.Perm (Fin 15):=⟨![1,4,2,3,10,0,7,12,11,6,5,13,9,8,14],![5,0,2,3,1,10,9,6,13,12,4,8,7,11,14],by decide +kernel,by decide +kernel⟩
def p295:Equiv.Perm (Fin 15):=⟨![12,6,0,1,3,10,5,11,2,4,7,13,8,9,14],![2,3,8,4,9,6,1,10,12,13,5,7,0,11,14],by decide +kernel,by decide +kernel⟩
def p296:Equiv.Perm (Fin 15):=⟨![4,2,3,0,7,10,12,11,1,8,9,13,5,6,14],![3,8,1,2,0,12,13,4,9,10,5,7,6,11,14],by decide +kernel,by decide +kernel⟩
def p297:Equiv.Perm (Fin 15):=⟨![4,2,3,7,0,10,12,11,1,6,5,13,9,8,14],![4,8,1,2,0,10,9,3,13,12,5,7,6,11,14],by decide +kernel,by decide +kernel⟩
def p298:Equiv.Perm (Fin 15):=⟨![6,12,0,1,3,10,11,5,2,4,7,13,8,9,14],![2,3,8,4,9,7,0,10,12,13,5,6,1,11,14],by decide +kernel,by decide +kernel⟩
def p299:Equiv.Perm (Fin 15):=⟨![2,4,0,3,7,10,11,12,1,8,9,13,5,6,14],![2,8,0,3,1,12,13,4,9,10,5,6,7,11,14],by decide +kernel,by decide +kernel⟩
def p300:Equiv.Perm (Fin 15):=⟨![2,4,3,7,10,0,11,12,1,6,5,13,9,8,14],![5,8,0,2,1,10,9,3,13,12,4,6,7,11,14],by decide +kernel,by decide +kernel⟩
def p301:Equiv.Perm (Fin 15):=⟨![7,1,2,3,10,11,12,4,0,5,6,13,9,8,14],![8,1,2,3,7,9,10,0,13,12,4,5,6,11,14],by decide +kernel,by decide +kernel⟩
def p302:Equiv.Perm (Fin 15):=⟨![1,7,2,3,10,11,4,12,0,5,6,13,9,8,14],![8,0,2,3,6,9,10,1,13,12,4,5,7,11,14],by decide +kernel,by decide +kernel⟩
def p303:Equiv.Perm (Fin 15):=⟨![2,3,1,7,10,11,4,12,0,8,9,13,6,5,14],![8,2,0,1,6,13,12,3,9,10,4,5,7,11,14],by decide +kernel,by decide +kernel⟩
def p304:Equiv.Perm (Fin 15):=⟨![2,3,7,1,10,11,12,4,0,8,9,13,6,5,14],![8,3,0,1,7,13,12,2,9,10,4,5,6,11,14],by decide +kernel,by decide +kernel⟩
def p305:Equiv.Perm (Fin 15):=⟨![2,3,7,10,1,11,12,4,0,5,6,13,9,8,14],![8,4,0,1,7,9,10,2,13,12,3,5,6,11,14],by decide +kernel,by decide +kernel⟩
def p306:Equiv.Perm (Fin 15):=⟨![2,3,7,10,11,1,4,12,0,5,6,13,9,8,14],![8,5,0,1,6,9,10,2,13,12,3,4,7,11,14],by decide +kernel,by decide +kernel⟩
def p307:Equiv.Perm (Fin 15):=⟨![12,6,2,1,5,3,7,10,11,4,13,9,8,0,14],![13,3,2,5,9,4,1,6,12,11,7,8,0,10,14],by decide +kernel,by decide +kernel⟩
def p308:Equiv.Perm (Fin 15):=⟨![6,12,1,2,3,5,7,10,11,4,13,9,8,0,14],![13,2,3,4,9,5,0,6,12,11,7,8,1,10,14],by decide +kernel,by decide +kernel⟩
def p309:Equiv.Perm (Fin 15):=⟨![4,6,1,2,5,7,3,10,11,12,13,9,8,0,14],![13,2,3,6,0,4,1,5,12,11,7,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p310:Equiv.Perm (Fin 15):=⟨![12,6,2,1,3,7,5,10,11,4,13,0,8,9,14],![11,3,2,4,9,6,1,5,12,13,7,8,0,10,14],by decide +kernel,by decide +kernel⟩
def p311:Equiv.Perm (Fin 15):=⟨![9,0,2,3,5,8,7,10,11,12,13,4,1,6,14],![1,12,2,3,11,4,13,6,5,0,7,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p312:Equiv.Perm (Fin 15):=⟨![12,1,2,8,4,3,6,10,11,9,13,5,0,7,14],![12,1,2,5,4,11,6,13,3,9,7,8,0,10,14],by decide +kernel,by decide +kernel⟩
def p313:Equiv.Perm (Fin 15):=⟨![4,9,2,3,7,1,8,10,11,12,13,0,5,6,14],![11,5,2,3,0,12,13,4,6,1,7,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p314:Equiv.Perm (Fin 15):=⟨![4,2,3,7,9,1,6,10,11,12,13,5,0,8,14],![12,5,1,2,0,11,6,3,13,4,7,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p315:Equiv.Perm (Fin 15):=⟨![6,12,1,2,3,7,10,5,11,4,13,0,8,9,14],![11,2,3,4,9,7,0,5,12,13,6,8,1,10,14],by decide +kernel,by decide +kernel⟩
def p316:Equiv.Perm (Fin 15):=⟨![4,9,2,3,8,7,10,1,11,12,13,6,5,0,14],![13,7,2,3,0,12,11,5,4,1,6,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p317:Equiv.Perm (Fin 15):=⟨![0,9,2,3,8,5,10,7,11,12,13,4,1,6,14],![0,12,2,3,11,5,13,7,4,1,6,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p318:Equiv.Perm (Fin 15):=⟨![1,12,8,2,3,4,10,6,11,9,13,5,0,7,14],![12,0,3,4,5,11,7,13,2,9,6,8,1,10,14],by decide +kernel,by decide +kernel⟩
def p319:Equiv.Perm (Fin 15):=⟨![2,4,3,7,1,9,10,6,11,12,13,5,0,8,14],![12,4,0,2,1,11,7,3,13,5,6,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p320:Equiv.Perm (Fin 15):=⟨![4,6,1,2,3,10,5,7,11,12,13,0,8,9,14],![11,2,3,4,0,6,1,7,12,13,5,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p321:Equiv.Perm (Fin 15):=⟨![4,2,3,7,6,10,9,1,11,12,13,8,0,5,14],![12,7,1,2,0,13,4,3,11,6,5,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p322:Equiv.Perm (Fin 15):=⟨![2,4,3,7,10,6,1,9,11,12,13,8,0,5,14],![12,6,0,2,1,13,5,3,11,7,4,8,9,10,14],by decide +kernel,by decide +kernel⟩
def p323:Equiv.Perm (Fin 15):=⟨![5,7,6,4,0,1,3,10,11,13,8,9,2,12,14],![4,5,12,6,3,0,2,1,10,11,7,8,13,9,14],by decide +kernel,by decide +kernel⟩
def p324:Equiv.Perm (Fin 15):=⟨![12,5,2,0,3,7,6,10,11,13,4,1,8,9,14],![3,11,2,4,10,1,6,5,12,13,7,8,0,9,14],by decide +kernel,by decide +kernel⟩
def p325:Equiv.Perm (Fin 15):=⟨![12,2,3,4,5,7,9,10,11,13,0,8,1,6,14],![10,12,1,2,3,4,13,5,11,6,7,8,0,9,14],by decide +kernel,by decide +kernel⟩
def p326:Equiv.Perm (Fin 15):=⟨![5,12,0,2,3,7,10,6,11,13,4,1,8,9,14],![2,11,3,4,10,0,7,5,12,13,6,8,1,9,14],by decide +kernel,by decide +kernel⟩
def p327:Equiv.Perm (Fin 15):=⟨![2,12,4,3,7,5,10,9,11,13,0,8,1,6,14],![10,12,0,3,2,5,13,4,11,7,6,8,1,9,14],by decide +kernel,by decide +kernel⟩
def p328:Equiv.Perm (Fin 15):=⟨![5,7,0,1,3,10,4,6,11,13,12,2,9,8,14],![2,3,11,4,6,0,7,1,13,12,5,8,10,9,14],by decide +kernel,by decide +kernel⟩
def p329:Equiv.Perm (Fin 15):=⟨![4,12,1,2,3,7,10,11,13,6,5,0,8,9,14],![11,2,3,4,0,10,9,5,12,13,6,7,1,8,14],by decide +kernel,by decide +kernel⟩
def p330:Equiv.Perm (Fin 15):=⟨![12,4,2,1,3,7,10,11,13,6,5,0,8,9,14],![11,3,2,4,1,10,9,5,12,13,6,7,0,8,14],by decide +kernel,by decide +kernel⟩
def p331:Equiv.Perm (Fin 15):=⟨![12,4,2,3,1,7,10,11,13,9,8,0,5,6,14],![11,4,2,3,1,12,13,5,10,9,6,7,0,8,14],by decide +kernel,by decide +kernel⟩
def p332:Equiv.Perm (Fin 15):=⟨![4,12,2,3,7,1,10,11,13,9,8,0,5,6,14],![11,5,2,3,0,12,13,4,10,9,6,7,1,8,14],by decide +kernel,by decide +kernel⟩
def p333:Equiv.Perm (Fin 15):=⟨![12,4,1,2,3,10,7,11,13,6,5,0,8,9,14],![11,2,3,4,1,10,9,6,12,13,5,7,0,8,14],by decide +kernel,by decide +kernel⟩
def p334:Equiv.Perm (Fin 15):=⟨![12,2,3,0,7,10,4,11,13,5,6,1,8,9,14],![3,11,1,2,6,9,10,4,12,13,5,7,0,8,14],by decide +kernel,by decide +kernel⟩
def p335:Equiv.Perm (Fin 15):=⟨![12,2,3,7,0,10,4,11,13,9,8,1,6,5,14],![4,11,1,2,6,13,12,3,10,9,5,7,0,8,14],by decide +kernel,by decide +kernel⟩
def p336:Equiv.Perm (Fin 15):=⟨![4,12,1,2,3,10,11,7,13,6,5,0,8,9,14],![11,2,3,4,0,10,9,7,12,13,5,6,1,8,14],by decide +kernel,by decide +kernel⟩
def p337:Equiv.Perm (Fin 15):=⟨![2,12,0,3,7,10,11,4,13,5,6,1,8,9,14],![2,11,0,3,7,9,10,4,12,13,5,6,1,8,14],by decide +kernel,by decide +kernel⟩
def p338:Equiv.Perm (Fin 15):=⟨![2,12,3,7,10,0,11,4,13,9,8,1,6,5,14],![5,11,0,2,7,13,12,3,10,9,4,6,1,8,14],by decide +kernel,by decide +kernel⟩
def p339:Equiv.Perm (Fin 15):=⟨![5,0,1,3,10,11,12,6,13,7,4,2,9,8,14],![1,2,11,3,10,0,7,9,13,12,4,5,6,8,14],by decide +kernel,by decide +kernel⟩
def p340:Equiv.Perm (Fin 15):=⟨![0,5,1,3,10,11,6,12,13,7,4,2,9,8,14],![0,2,11,3,10,1,6,9,13,12,4,5,7,8,14],by decide +kernel,by decide +kernel⟩
def p341:Equiv.Perm (Fin 15):=⟨![5,1,0,4,8,2,3,7,6,10,9,11,13,14,12],![2,1,5,6,3,0,8,7,4,10,9,11,14,12,13],by decide +kernel,by decide +kernel⟩
def p342:Equiv.Perm (Fin 15):=⟨![1,5,4,0,2,8,3,7,6,10,9,11,13,14,12],![3,0,4,6,2,1,8,7,5,10,9,11,14,12,13],by decide +kernel,by decide +kernel⟩
def p343:Equiv.Perm (Fin 15):=⟨![8,2,0,4,5,1,3,7,9,10,6,11,13,14,12],![2,5,1,6,3,4,10,7,0,8,9,11,14,12,13],by decide +kernel,by decide +kernel⟩
def p344:Equiv.Perm (Fin 15):=⟨![2,8,4,0,1,5,3,7,9,10,6,11,13,14,12],![3,4,0,6,2,5,10,7,1,8,9,11,14,12,13],by decide +kernel,by decide +kernel⟩
def p345:Equiv.Perm (Fin 15):=⟨![5,1,0,4,2,3,8,7,6,10,12,11,13,14,9],![2,1,4,5,3,0,8,7,6,14,9,11,10,12,13],by decide +kernel,by decide +kernel⟩
def p346:Equiv.Perm (Fin 15):=⟨![5,2,0,12,4,1,9,3,6,10,7,11,13,14,8],![2,5,1,7,4,0,8,10,14,6,9,11,3,12,13],by decide +kernel,by decide +kernel⟩
def p347:Equiv.Perm (Fin 15):=⟨![7,1,0,12,5,2,8,3,4,10,6,11,13,14,9],![2,1,5,7,8,4,10,0,6,14,9,11,3,12,13],by decide +kernel,by decide +kernel⟩
def p348:Equiv.Perm (Fin 15):=⟨![4,0,1,12,5,2,9,3,7,10,6,11,13,14,8],![1,2,5,7,0,4,10,8,14,6,9,11,3,12,13],by decide +kernel,by decide +kernel⟩
def p349:Equiv.Perm (Fin 15):=⟨![2,3,0,4,5,1,8,7,12,10,6,11,13,14,9],![2,5,0,1,3,4,10,7,6,14,9,11,8,12,13],by decide +kernel,by decide +kernel⟩
def p350:Equiv.Perm (Fin 15):=⟨![1,5,4,0,2,3,7,8,6,10,12,11,13,14,9],![3,0,4,5,2,1,8,6,7,14,9,11,10,12,13],by decide +kernel,by decide +kernel⟩
def p351:Equiv.Perm (Fin 15):=⟨![2,5,12,0,1,4,3,9,6,10,7,11,13,14,8],![3,4,0,6,5,1,8,10,14,7,9,11,2,12,13],by decide +kernel,by decide +kernel⟩
def p352:Equiv.Perm (Fin 15):=⟨![1,7,12,0,2,5,3,8,4,10,6,11,13,14,9],![3,0,4,6,8,5,10,1,7,14,9,11,2,12,13],by decide +kernel,by decide +kernel⟩
def p353:Equiv.Perm (Fin 15):=⟨![0,4,12,1,2,5,3,9,7,10,6,11,13,14,8],![0,3,4,6,1,5,10,8,14,7,9,11,2,12,13],by decide +kernel,by decide +kernel⟩
def p354:Equiv.Perm (Fin 15):=⟨![2,3,4,0,1,5,7,8,12,10,6,11,13,14,9],![3,4,0,1,2,5,10,6,7,14,9,11,8,12,13],by decide +kernel,by decide +kernel⟩
def p355:Equiv.Perm (Fin 15):=⟨![8,2,0,4,3,7,5,1,9,10,12,11,13,14,6],![2,7,1,4,3,6,14,5,0,8,9,11,10,12,13],by decide +kernel,by decide +kernel⟩
def p356:Equiv.Perm (Fin 15):=⟨![2,8,4,0,3,7,1,5,9,10,12,11,13,14,6],![3,6,0,4,2,7,14,5,1,8,9,11,10,12,13],by decide +kernel,by decide +kernel⟩
def p357:Equiv.Perm (Fin 15):=⟨![4,0,1,12,9,3,5,2,7,10,8,11,13,14,6],![1,2,7,5,0,6,14,8,10,4,9,11,3,12,13],by decide +kernel,by decide +kernel⟩
def p358:Equiv.Perm (Fin 15):=⟨![2,3,0,4,8,7,5,1,12,10,9,11,13,14,6],![2,7,0,1,3,6,14,5,4,10,9,11,8,12,13],by decide +kernel,by decide +kernel⟩
def p359:Equiv.Perm (Fin 15):=⟨![0,4,12,1,3,9,2,5,7,10,8,11,13,14,6],![0,3,6,4,1,7,14,8,10,5,9,11,2,12,13],by decide +kernel,by decide +kernel⟩
def p360:Equiv.Perm (Fin 15):=⟨![2,3,4,0,7,8,1,5,12,10,9,11,13,14,6],![3,6,0,1,2,7,14,4,5,10,9,11,8,12,13],by decide +kernel,by decide +kernel⟩
def p361:Equiv.Perm (Fin 15):=⟨![5,0,1,12,7,3,8,10,6,2,4,11,13,14,9],![1,2,9,5,10,0,8,4,6,14,7,11,3,12,13],by decide +kernel,by decide +kernel⟩
def p362:Equiv.Perm (Fin 15):=⟨![0,5,12,1,3,7,10,8,6,2,4,11,13,14,9],![0,3,9,4,10,1,8,5,7,14,6,11,2,12,13],by decide +kernel,by decide +kernel⟩
def p363:Equiv.Perm (Fin 15):=⟨![0,1,5,4,6,7,2,3,8,10,11,9,13,14,12],![0,1,6,7,3,2,4,5,8,11,9,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p364:Equiv.Perm (Fin 15):=⟨![0,1,5,4,6,2,3,7,8,10,11,9,13,14,12],![0,1,5,6,3,2,4,7,8,11,9,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p365:Equiv.Perm (Fin 15):=⟨![1,0,4,5,2,6,3,7,8,10,11,9,13,14,12],![1,0,4,6,2,3,5,7,8,11,9,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p366:Equiv.Perm (Fin 15):=⟨![1,0,6,2,5,4,3,7,8,10,11,9,13,14,12],![1,0,3,6,5,4,2,7,8,11,9,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p367:Equiv.Perm (Fin 15):=⟨![0,1,2,6,4,5,3,7,8,10,11,9,13,14,12],![0,1,2,6,4,5,3,7,8,11,9,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p368:Equiv.Perm (Fin 15):=⟨![1,0,4,5,7,6,2,3,8,10,11,9,13,14,12],![1,0,6,7,2,3,5,4,8,11,9,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p369:Equiv.Perm (Fin 15):=⟨![6,2,1,12,4,3,8,7,5,10,11,0,13,14,9],![11,2,1,5,4,8,0,7,6,14,9,10,3,12,13],by decide +kernel,by decide +kernel⟩
def p370:Equiv.Perm (Fin 15):=⟨![6,2,3,4,12,1,8,7,5,10,11,0,13,14,9],![11,5,1,2,3,8,0,7,6,14,9,10,4,12,13],by decide +kernel,by decide +kernel⟩
def p371:Equiv.Perm (Fin 15):=⟨![0,1,4,5,7,6,2,3,8,10,11,9,13,14,12],![0,1,6,7,2,3,5,4,8,11,9,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p372:Equiv.Perm (Fin 15):=⟨![2,6,12,1,3,4,7,8,5,10,11,0,13,14,9],![11,3,0,4,5,8,1,6,7,14,9,10,2,12,13],by decide +kernel,by decide +kernel⟩
def p373:Equiv.Perm (Fin 15):=⟨![2,6,4,3,1,12,7,8,5,10,11,0,13,14,9],![11,4,0,3,2,8,1,6,7,14,9,10,5,12,13],by decide +kernel,by decide +kernel⟩
def p374:Equiv.Perm (Fin 15):=⟨![0,1,5,4,6,7,3,2,8,10,11,9,13,14,12],![0,1,7,6,3,2,4,5,8,11,9,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p375:Equiv.Perm (Fin 15):=⟨![4,5,1,0,6,2,3,7,10,8,11,12,13,14,9],![3,2,5,6,0,1,4,7,9,14,8,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p376:Equiv.Perm (Fin 15):=⟨![5,4,0,1,2,6,3,7,10,8,11,12,13,14,9],![2,3,4,6,1,0,5,7,9,14,8,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p377:Equiv.Perm (Fin 15):=⟨![5,4,0,1,7,6,2,3,10,8,11,12,13,14,9],![2,3,6,7,1,0,5,4,9,14,8,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p378:Equiv.Perm (Fin 15):=⟨![4,5,1,0,6,7,2,3,10,8,11,12,13,14,9],![3,2,6,7,0,1,4,5,9,14,8,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p379:Equiv.Perm (Fin 15):=⟨![6,2,1,0,4,5,3,7,10,8,11,12,13,14,9],![3,2,1,6,4,5,0,7,9,14,8,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p380:Equiv.Perm (Fin 15):=⟨![2,6,0,1,5,4,3,7,10,8,11,12,13,14,9],![2,3,0,6,5,4,1,7,9,14,8,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p381:Equiv.Perm (Fin 15):=⟨![12,1,2,6,4,3,8,7,10,5,11,9,13,14,0],![14,1,2,5,4,9,3,7,6,11,8,10,0,12,13],by decide +kernel,by decide +kernel⟩
def p382:Equiv.Perm (Fin 15):=⟨![4,2,3,6,12,1,8,7,10,5,11,9,13,14,0],![14,5,1,2,0,9,3,7,6,11,8,10,4,12,13],by decide +kernel,by decide +kernel⟩
def p383:Equiv.Perm (Fin 15):=⟨![1,12,6,2,3,4,7,8,10,5,11,9,13,14,0],![14,0,3,4,5,9,2,6,7,11,8,10,1,12,13],by decide +kernel,by decide +kernel⟩
def p384:Equiv.Perm (Fin 15):=⟨![4,5,0,1,6,7,3,2,10,8,11,12,13,14,9],![2,3,7,6,0,1,4,5,9,14,8,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p385:Equiv.Perm (Fin 15):=⟨![2,4,6,3,1,12,7,8,10,5,11,9,13,14,0],![14,4,0,3,1,9,2,6,7,11,8,10,5,12,13],by decide +kernel,by decide +kernel⟩
def p386:Equiv.Perm (Fin 15):=⟨![4,6,0,1,5,7,3,10,2,9,11,12,13,14,8],![2,3,8,6,0,4,1,5,14,9,7,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p387:Equiv.Perm (Fin 15):=⟨![2,6,0,3,5,12,7,10,1,8,11,4,13,14,9],![2,8,0,3,11,4,1,6,9,14,7,10,5,12,13],by decide +kernel,by decide +kernel⟩
def p388:Equiv.Perm (Fin 15):=⟨![6,2,3,0,12,5,7,10,1,8,11,4,13,14,9],![3,8,1,2,11,5,0,6,9,14,7,10,4,12,13],by decide +kernel,by decide +kernel⟩
def p389:Equiv.Perm (Fin 15):=⟨![0,1,6,4,5,7,3,10,9,2,11,8,13,14,12],![0,1,9,6,3,4,2,5,11,8,7,10,14,12,13],by decide +kernel,by decide +kernel⟩
def p390:Equiv.Perm (Fin 15):=⟨![4,2,3,9,12,7,5,10,1,8,11,6,13,14,0],![14,8,1,2,0,6,11,5,9,3,7,10,4,12,13],by decide +kernel,by decide +kernel⟩
def p391:Equiv.Perm (Fin 15):=⟨![2,4,9,3,7,12,10,5,1,8,11,6,13,14,0],![14,8,0,3,1,7,11,4,9,2,6,10,5,12,13],by decide +kernel,by decide +kernel⟩
def p392:Equiv.Perm (Fin 15):=⟨![4,5,7,6,0,1,2,3,10,11,8,9,13,14,12],![4,5,6,7,0,1,3,2,10,11,8,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p393:Equiv.Perm (Fin 15):=⟨![5,4,6,7,1,0,2,3,10,11,8,9,13,14,12],![5,4,6,7,1,0,2,3,10,11,8,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p394:Equiv.Perm (Fin 15):=⟨![5,4,6,2,1,0,3,7,10,11,8,9,13,14,12],![5,4,3,6,1,0,2,7,10,11,8,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p395:Equiv.Perm (Fin 15):=⟨![4,5,2,6,0,1,3,7,10,11,8,9,13,14,12],![4,5,2,6,0,1,3,7,10,11,8,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p396:Equiv.Perm (Fin 15):=⟨![6,2,5,4,0,1,3,7,10,11,8,9,13,14,12],![4,5,1,6,3,2,0,7,10,11,8,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p397:Equiv.Perm (Fin 15):=⟨![2,6,4,5,1,0,3,7,10,11,8,9,13,14,12],![5,4,0,6,2,3,1,7,10,11,8,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p398:Equiv.Perm (Fin 15):=⟨![5,4,6,7,0,1,2,3,10,11,8,9,13,14,12],![4,5,6,7,1,0,2,3,10,11,8,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p399:Equiv.Perm (Fin 15):=⟨![12,1,2,4,6,3,8,7,10,11,5,0,13,14,9],![11,1,2,5,3,10,4,7,6,14,8,9,0,12,13],by decide +kernel,by decide +kernel⟩
def p400:Equiv.Perm (Fin 15):=⟨![4,2,1,12,6,3,8,7,10,11,5,0,13,14,9],![11,2,1,5,0,10,4,7,6,14,8,9,3,12,13],by decide +kernel,by decide +kernel⟩
def p401:Equiv.Perm (Fin 15):=⟨![4,5,7,6,0,1,3,2,10,11,8,9,13,14,12],![4,5,7,6,0,1,3,2,10,11,8,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p402:Equiv.Perm (Fin 15):=⟨![1,12,4,2,3,6,7,8,10,11,5,0,13,14,9],![11,0,3,4,2,10,5,6,7,14,8,9,1,12,13],by decide +kernel,by decide +kernel⟩
def p403:Equiv.Perm (Fin 15):=⟨![2,4,12,1,3,6,7,8,10,11,5,0,13,14,9],![11,3,0,4,1,10,5,6,7,14,8,9,2,12,13],by decide +kernel,by decide +kernel⟩
def p404:Equiv.Perm (Fin 15):=⟨![7,5,4,6,1,2,3,10,0,11,9,8,13,14,12],![8,4,5,6,2,1,3,0,11,10,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p405:Equiv.Perm (Fin 15):=⟨![4,8,2,9,0,3,7,10,1,11,5,6,13,14,12],![4,8,2,5,0,10,11,6,1,3,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p406:Equiv.Perm (Fin 15):=⟨![0,2,7,9,4,3,8,10,5,11,1,6,13,14,12],![0,10,1,5,4,8,11,2,6,3,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p407:Equiv.Perm (Fin 15):=⟨![2,8,4,9,1,3,7,10,0,11,6,5,13,14,12],![8,4,0,5,2,11,10,6,1,3,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p408:Equiv.Perm (Fin 15):=⟨![8,4,9,2,3,0,7,10,1,11,5,6,13,14,12],![5,8,3,4,1,10,11,6,0,2,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p409:Equiv.Perm (Fin 15):=⟨![1,2,4,9,3,8,7,10,6,11,0,5,13,14,12],![10,0,1,4,2,11,8,6,5,3,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p410:Equiv.Perm (Fin 15):=⟨![2,0,9,7,3,4,8,10,5,11,1,6,13,14,12],![1,10,0,4,5,8,11,3,6,2,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p411:Equiv.Perm (Fin 15):=⟨![2,6,4,3,1,9,7,10,5,11,8,0,13,14,12],![11,4,0,3,2,8,1,6,10,5,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p412:Equiv.Perm (Fin 15):=⟨![6,2,3,4,9,1,7,10,5,11,8,0,13,14,12],![11,5,1,2,3,8,0,6,10,4,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p413:Equiv.Perm (Fin 15):=⟨![1,2,4,6,7,5,3,10,9,11,0,8,13,14,12],![10,0,1,6,2,5,3,4,11,8,7,9,14,12,13],by decide +kernel,by decide +kernel⟩
def p414:Equiv.Perm (Fin 15):=⟨![5,2,0,12,3,7,8,10,6,11,4,1,13,14,9],![2,11,1,4,10,0,8,5,6,14,7,9,3,12,13],by decide +kernel,by decide +kernel⟩
def p415:Equiv.Perm (Fin 15):=⟨![4,1,2,12,6,3,8,10,7,11,5,0,13,14,9],![11,1,2,5,0,10,4,8,6,14,7,9,3,12,13],by decide +kernel,by decide +kernel⟩
def p416:Equiv.Perm (Fin 15):=⟨![2,3,0,12,5,7,8,10,4,11,6,1,13,14,9],![2,11,0,1,8,4,10,5,6,14,7,9,3,12,13],by decide +kernel,by decide +kernel⟩
def p417:Equiv.Perm (Fin 15):=⟨![2,5,12,0,3,7,10,8,6,11,4,1,13,14,9],![3,11,0,4,10,1,8,5,7,14,6,9,2,12,13],by decide +kernel,by decide +kernel⟩
def p418:Equiv.Perm (Fin 15):=⟨![1,4,12,2,3,6,10,8,7,11,5,0,13,14,9],![11,0,3,4,1,10,5,8,7,14,6,9,2,12,13],by decide +kernel,by decide +kernel⟩
def p419:Equiv.Perm (Fin 15):=⟨![2,3,12,0,7,5,10,8,4,11,6,1,13,14,9],![3,11,0,1,8,5,10,4,7,14,6,9,2,12,13],by decide +kernel,by decide +kernel⟩
def p420:Equiv.Perm (Fin 15):=⟨![5,7,6,4,0,1,3,10,11,2,9,8,13,14,12],![4,5,9,6,3,0,2,1,11,10,7,8,14,12,13],by decide +kernel,by decide +kernel⟩
def p421:Equiv.Perm (Fin 15):=⟨![12,5,2,0,6,3,7,10,11,8,1,4,13,14,9],![3,10,2,5,11,1,4,6,9,14,7,8,0,12,13],by decide +kernel,by decide +kernel⟩
def p422:Equiv.Perm (Fin 15):=⟨![5,12,0,2,3,6,7,10,11,8,1,4,13,14,9],![2,10,3,4,11,0,5,6,9,14,7,8,1,12,13],by decide +kernel,by decide +kernel⟩
def p423:Equiv.Perm (Fin 15):=⟨![5,7,0,1,4,6,3,10,11,9,2,12,13,14,8],![2,3,10,6,4,0,5,1,14,9,7,8,11,12,13],by decide +kernel,by decide +kernel⟩
def p424:Equiv.Perm (Fin 15):=⟨![12,2,3,4,9,7,5,10,11,1,8,0,13,14,6],![11,9,1,2,3,6,14,5,10,4,7,8,0,12,13],by decide +kernel,by decide +kernel⟩
def p425:Equiv.Perm (Fin 15):=⟨![2,12,4,3,7,9,10,5,11,1,8,0,13,14,6],![11,9,0,3,2,7,14,4,10,5,6,8,1,12,13],by decide +kernel,by decide +kernel⟩
def p426:Equiv.Perm (Fin 15):=⟨![1,5,8,2,0,4,3,7,6,10,11,13,9,14,12],![4,0,3,6,5,1,8,7,2,12,9,10,14,11,13],by decide +kernel,by decide +kernel⟩
def p427:Equiv.Perm (Fin 15):=⟨![5,1,2,8,4,0,3,7,6,10,11,13,9,14,12],![5,1,2,6,4,0,8,7,3,12,9,10,14,11,13],by decide +kernel,by decide +kernel⟩
def p428:Equiv.Perm (Fin 15):=⟨![8,2,1,5,4,0,3,7,9,10,11,13,6,14,12],![5,2,1,6,4,3,12,7,0,8,9,10,14,11,13],by decide +kernel,by decide +kernel⟩
def p429:Equiv.Perm (Fin 15):=⟨![2,8,5,1,0,4,3,7,9,10,11,13,6,14,12],![4,3,0,6,5,2,12,7,1,8,9,10,14,11,13],by decide +kernel,by decide +kernel⟩
def p430:Equiv.Perm (Fin 15):=⟨![5,2,0,4,12,1,9,3,6,10,11,13,7,14,8],![2,5,1,7,3,0,8,12,14,6,9,10,4,11,13],by decide +kernel,by decide +kernel⟩
def p431:Equiv.Perm (Fin 15):=⟨![4,0,2,5,12,1,9,3,7,10,11,13,6,14,8],![1,5,2,7,0,3,12,8,14,6,9,10,4,11,13],by decide +kernel,by decide +kernel⟩
def p432:Equiv.Perm (Fin 15):=⟨![5,1,2,3,4,0,8,7,6,10,11,13,12,14,9],![5,1,2,3,4,0,8,7,6,14,9,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p433:Equiv.Perm (Fin 15):=⟨![7,1,2,5,12,0,8,3,4,10,11,13,6,14,9],![5,1,2,7,8,3,12,0,6,14,9,10,4,11,13],by decide +kernel,by decide +kernel⟩
def p434:Equiv.Perm (Fin 15):=⟨![2,3,1,5,4,0,8,7,12,10,11,13,6,14,9],![5,2,0,1,4,3,12,7,6,14,9,10,8,11,13],by decide +kernel,by decide +kernel⟩
def p435:Equiv.Perm (Fin 15):=⟨![2,5,4,0,1,12,3,9,6,10,11,13,7,14,8],![3,4,0,6,2,1,8,12,14,7,9,10,5,11,13],by decide +kernel,by decide +kernel⟩
def p436:Equiv.Perm (Fin 15):=⟨![0,4,5,2,1,12,3,9,7,10,11,13,6,14,8],![0,4,3,6,1,2,12,8,14,7,9,10,5,11,13],by decide +kernel,by decide +kernel⟩
def p437:Equiv.Perm (Fin 15):=⟨![1,5,2,3,0,4,7,8,6,10,11,13,12,14,9],![4,0,2,3,5,1,8,6,7,14,9,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p438:Equiv.Perm (Fin 15):=⟨![1,7,5,2,0,12,3,8,4,10,11,13,6,14,9],![4,0,3,6,8,2,12,1,7,14,9,10,5,11,13],by decide +kernel,by decide +kernel⟩
def p439:Equiv.Perm (Fin 15):=⟨![2,3,5,1,0,4,7,8,12,10,11,13,6,14,9],![4,3,0,1,5,2,12,6,7,14,9,10,8,11,13],by decide +kernel,by decide +kernel⟩
def p440:Equiv.Perm (Fin 15):=⟨![4,0,1,9,12,3,5,2,7,10,11,13,8,14,6],![1,2,7,5,0,6,14,8,12,3,9,10,4,11,13],by decide +kernel,by decide +kernel⟩
def p441:Equiv.Perm (Fin 15):=⟨![0,4,9,1,3,12,2,5,7,10,11,13,8,14,6],![0,3,6,4,1,7,14,8,12,2,9,10,5,11,13],by decide +kernel,by decide +kernel⟩
def p442:Equiv.Perm (Fin 15):=⟨![8,2,3,7,4,0,5,1,9,10,11,13,12,14,6],![5,7,1,2,4,6,14,3,0,8,9,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p443:Equiv.Perm (Fin 15):=⟨![2,8,3,7,0,4,1,5,9,10,11,13,12,14,6],![4,6,0,2,5,7,14,3,1,8,9,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p444:Equiv.Perm (Fin 15):=⟨![2,3,8,7,0,4,1,5,12,10,11,13,9,14,6],![4,6,0,1,5,7,14,3,2,12,9,10,8,11,13],by decide +kernel,by decide +kernel⟩
def p445:Equiv.Perm (Fin 15):=⟨![2,3,7,8,4,0,5,1,12,10,11,13,9,14,6],![5,7,0,1,4,6,14,2,3,12,9,10,8,11,13],by decide +kernel,by decide +kernel⟩
def p446:Equiv.Perm (Fin 15):=⟨![4,5,2,0,6,7,1,3,10,9,11,13,12,14,8],![3,6,2,7,0,1,4,5,14,9,8,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p447:Equiv.Perm (Fin 15):=⟨![5,4,0,2,7,6,1,3,10,9,11,13,12,14,8],![2,6,3,7,1,0,5,4,14,9,8,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p448:Equiv.Perm (Fin 15):=⟨![12,1,2,8,4,3,6,7,10,0,11,13,9,14,5],![9,1,2,5,4,14,6,7,3,12,8,10,0,11,13],by decide +kernel,by decide +kernel⟩
def p449:Equiv.Perm (Fin 15):=⟨![4,5,1,2,6,7,0,3,10,9,11,13,12,14,8],![6,2,3,7,0,1,4,5,14,9,8,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p450:Equiv.Perm (Fin 15):=⟨![4,2,3,8,12,1,6,7,10,0,11,13,9,14,5],![9,5,1,2,0,14,6,7,3,12,8,10,4,11,13],by decide +kernel,by decide +kernel⟩
def p451:Equiv.Perm (Fin 15):=⟨![1,12,8,2,3,4,7,6,10,0,11,13,9,14,5],![9,0,3,4,5,14,7,6,2,12,8,10,1,11,13],by decide +kernel,by decide +kernel⟩
def p452:Equiv.Perm (Fin 15):=⟨![5,4,1,2,7,6,3,0,10,9,11,13,12,14,8],![7,2,3,6,1,0,5,4,14,9,8,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p453:Equiv.Perm (Fin 15):=⟨![2,4,8,3,1,12,7,6,10,0,11,13,9,14,5],![9,4,0,3,1,14,7,6,2,12,8,10,5,11,13],by decide +kernel,by decide +kernel⟩
def p454:Equiv.Perm (Fin 15):=⟨![4,5,2,3,6,7,0,1,10,9,11,13,12,14,8],![6,7,2,3,0,1,4,5,14,9,8,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p455:Equiv.Perm (Fin 15):=⟨![5,4,2,3,7,6,1,0,10,9,11,13,12,14,8],![7,6,2,3,1,0,5,4,14,9,8,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p456:Equiv.Perm (Fin 15):=⟨![6,2,3,7,4,5,0,1,10,9,11,13,12,14,8],![6,7,1,2,4,5,0,3,14,9,8,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p457:Equiv.Perm (Fin 15):=⟨![2,6,3,7,5,4,1,0,10,9,11,13,12,14,8],![7,6,0,2,5,4,1,3,14,9,8,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p458:Equiv.Perm (Fin 15):=⟨![5,7,1,2,4,6,3,10,0,8,11,13,12,14,9],![8,2,3,6,4,0,5,1,9,14,7,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p459:Equiv.Perm (Fin 15):=⟨![2,5,1,3,6,12,7,10,0,8,11,13,4,14,9],![8,2,0,3,12,1,4,6,9,14,7,10,5,11,13],by decide +kernel,by decide +kernel⟩
def p460:Equiv.Perm (Fin 15):=⟨![5,2,3,1,12,6,7,10,0,8,11,13,4,14,9],![8,3,1,2,12,0,5,6,9,14,7,10,4,11,13],by decide +kernel,by decide +kernel⟩
def p461:Equiv.Perm (Fin 15):=⟨![4,8,2,3,9,7,0,10,1,6,11,13,12,14,5],![6,8,2,3,0,14,9,5,1,4,7,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p462:Equiv.Perm (Fin 15):=⟨![4,1,2,8,12,3,6,10,7,0,11,13,9,14,5],![9,1,2,5,0,14,6,8,3,12,7,10,4,11,13],by decide +kernel,by decide +kernel⟩
def p463:Equiv.Perm (Fin 15):=⟨![0,2,3,8,9,7,4,10,5,6,11,13,12,14,1],![0,14,1,2,6,8,9,5,3,4,7,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p464:Equiv.Perm (Fin 15):=⟨![2,1,3,7,4,9,8,10,6,5,11,13,12,14,0],![14,1,0,2,4,9,8,3,6,5,7,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p465:Equiv.Perm (Fin 15):=⟨![2,3,7,8,12,0,5,10,4,1,11,13,9,14,6],![5,9,0,1,8,6,14,2,3,12,7,10,4,11,13],by decide +kernel,by decide +kernel⟩
def p466:Equiv.Perm (Fin 15):=⟨![8,4,2,3,7,9,10,0,1,6,11,13,12,14,5],![7,8,2,3,1,14,9,4,0,5,6,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p467:Equiv.Perm (Fin 15):=⟨![1,4,8,2,3,12,10,6,7,0,11,13,9,14,5],![9,0,3,4,1,14,7,8,2,12,6,10,5,11,13],by decide +kernel,by decide +kernel⟩
def p468:Equiv.Perm (Fin 15):=⟨![8,2,3,7,4,9,10,1,0,5,11,13,12,14,6],![8,7,1,2,4,9,14,3,0,5,6,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p469:Equiv.Perm (Fin 15):=⟨![2,0,3,8,7,9,10,4,5,6,11,13,12,14,1],![1,14,0,2,7,8,9,4,3,5,6,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p470:Equiv.Perm (Fin 15):=⟨![2,3,8,7,0,12,10,5,4,1,11,13,9,14,6],![4,9,0,1,8,7,14,3,2,12,6,10,5,11,13],by decide +kernel,by decide +kernel⟩
def p471:Equiv.Perm (Fin 15):=⟨![6,2,3,7,4,10,9,1,5,0,11,13,12,14,8],![9,7,1,2,4,8,0,3,14,6,5,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p472:Equiv.Perm (Fin 15):=⟨![2,6,3,7,10,4,1,9,5,0,11,13,12,14,8],![9,6,0,2,5,8,1,3,14,7,4,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p473:Equiv.Perm (Fin 15):=⟨![1,2,3,10,4,6,5,7,9,8,11,13,12,14,0],![14,0,1,2,4,6,5,7,9,8,3,10,12,11,13],by decide +kernel,by decide +kernel⟩
def p474:Equiv.Perm (Fin 15):=⟨![4,0,1,5,8,2,3,7,10,11,9,13,6,14,12],![1,2,5,6,0,3,12,7,4,10,8,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p475:Equiv.Perm (Fin 15):=⟨![0,4,5,1,2,8,3,7,10,11,9,13,6,14,12],![0,3,4,6,1,2,12,7,5,10,8,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p476:Equiv.Perm (Fin 15):=⟨![0,4,8,2,1,5,3,7,10,11,6,13,9,14,12],![0,4,3,6,1,5,10,7,2,12,8,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p477:Equiv.Perm (Fin 15):=⟨![4,0,2,8,5,1,3,7,10,11,6,13,9,14,12],![1,5,2,6,0,4,10,7,3,12,8,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p478:Equiv.Perm (Fin 15):=⟨![4,0,1,5,2,3,8,7,10,11,12,13,6,14,9],![1,2,4,5,0,3,12,7,6,14,8,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p479:Equiv.Perm (Fin 15):=⟨![12,0,1,5,7,2,8,3,10,11,4,13,6,14,9],![1,2,5,7,10,3,12,4,6,14,8,9,0,11,13],by decide +kernel,by decide +kernel⟩
def p480:Equiv.Perm (Fin 15):=⟨![12,0,2,5,4,1,9,3,10,11,7,13,6,14,8],![1,5,2,7,4,3,12,10,14,6,8,9,0,11,13],by decide +kernel,by decide +kernel⟩
def p481:Equiv.Perm (Fin 15):=⟨![4,0,2,3,5,1,8,7,10,11,6,13,12,14,9],![1,5,2,3,0,4,10,7,6,14,8,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p482:Equiv.Perm (Fin 15):=⟨![12,0,1,4,5,2,9,3,10,11,6,13,7,14,8],![1,2,5,7,3,4,10,12,14,6,8,9,0,11,13],by decide +kernel,by decide +kernel⟩
def p483:Equiv.Perm (Fin 15):=⟨![0,4,5,1,2,3,7,8,10,11,12,13,6,14,9],![0,3,4,5,1,2,12,6,7,14,8,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p484:Equiv.Perm (Fin 15):=⟨![0,12,5,1,2,7,3,8,10,11,4,13,6,14,9],![0,3,4,6,10,2,12,5,7,14,8,9,1,11,13],by decide +kernel,by decide +kernel⟩
def p485:Equiv.Perm (Fin 15):=⟨![0,12,5,2,1,4,3,9,10,11,7,13,6,14,8],![0,4,3,6,5,2,12,10,14,7,8,9,1,11,13],by decide +kernel,by decide +kernel⟩
def p486:Equiv.Perm (Fin 15):=⟨![0,4,2,3,1,5,7,8,10,11,6,13,12,14,9],![0,4,2,3,1,5,10,6,7,14,8,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p487:Equiv.Perm (Fin 15):=⟨![0,12,4,1,2,5,3,9,10,11,6,13,7,14,8],![0,3,4,6,2,5,10,12,14,7,8,9,1,11,13],by decide +kernel,by decide +kernel⟩
def p488:Equiv.Perm (Fin 15):=⟨![0,4,8,2,3,7,1,5,10,11,12,13,9,14,6],![0,6,3,4,1,7,14,5,2,12,8,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p489:Equiv.Perm (Fin 15):=⟨![4,0,2,8,3,7,5,1,10,11,12,13,9,14,6],![1,7,2,4,0,6,14,5,3,12,8,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p490:Equiv.Perm (Fin 15):=⟨![4,0,2,3,8,7,5,1,10,11,9,13,12,14,6],![1,7,2,3,0,6,14,5,4,10,8,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p491:Equiv.Perm (Fin 15):=⟨![12,0,1,9,4,3,5,2,10,11,7,13,8,14,6],![1,2,7,5,4,6,14,10,12,3,8,9,0,11,13],by decide +kernel,by decide +kernel⟩
def p492:Equiv.Perm (Fin 15):=⟨![0,4,2,3,7,8,1,5,10,11,9,13,12,14,6],![0,6,2,3,1,7,14,4,5,10,8,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p493:Equiv.Perm (Fin 15):=⟨![0,12,9,1,3,4,2,5,10,11,7,13,8,14,6],![0,3,6,4,5,7,14,10,12,2,8,9,1,11,13],by decide +kernel,by decide +kernel⟩
def p494:Equiv.Perm (Fin 15):=⟨![0,4,5,1,2,3,8,10,7,11,9,13,6,14,12],![0,3,4,5,1,2,12,8,6,10,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p495:Equiv.Perm (Fin 15):=⟨![0,6,8,2,1,3,7,10,5,11,4,13,9,14,12],![0,4,3,5,10,8,1,6,2,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p496:Equiv.Perm (Fin 15):=⟨![4,0,1,8,5,2,3,10,7,11,6,13,9,14,12],![1,2,5,6,0,4,10,8,3,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p497:Equiv.Perm (Fin 15):=⟨![5,1,0,4,8,2,3,10,6,11,9,13,7,14,12],![2,1,5,6,3,0,8,12,4,10,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p498:Equiv.Perm (Fin 15):=⟨![2,1,0,6,8,3,7,10,4,11,9,13,5,14,12],![2,1,0,5,8,12,3,6,4,10,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p499:Equiv.Perm (Fin 15):=⟨![0,4,8,1,2,5,3,10,7,11,6,13,9,14,12],![0,3,4,6,1,5,10,8,2,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p500:Equiv.Perm (Fin 15):=⟨![6,0,2,8,3,1,7,10,5,11,4,13,9,14,12],![1,5,2,4,10,8,0,6,3,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p501:Equiv.Perm (Fin 15):=⟨![1,2,6,0,3,8,7,10,4,11,9,13,5,14,12],![3,0,1,4,8,12,2,6,5,10,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p502:Equiv.Perm (Fin 15):=⟨![1,5,4,0,2,8,3,10,6,11,9,13,7,14,12],![3,0,4,6,2,1,8,12,5,10,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p503:Equiv.Perm (Fin 15):=⟨![0,4,2,3,1,5,8,10,7,11,6,13,9,14,12],![0,4,2,3,1,5,10,8,6,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p504:Equiv.Perm (Fin 15):=⟨![1,2,8,3,0,6,7,10,4,11,5,13,9,14,12],![4,0,1,3,8,10,5,6,2,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p505:Equiv.Perm (Fin 15):=⟨![1,5,8,2,0,4,3,10,6,11,7,13,9,14,12],![4,0,3,6,5,1,8,10,2,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p506:Equiv.Perm (Fin 15):=⟨![5,1,2,8,4,0,3,10,6,11,7,13,9,14,12],![5,1,2,6,4,0,8,10,3,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p507:Equiv.Perm (Fin 15):=⟨![2,1,3,8,6,0,7,10,4,11,5,13,9,14,12],![5,1,0,2,8,10,4,6,3,12,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p508:Equiv.Perm (Fin 15):=⟨![2,3,0,4,5,1,8,10,9,11,6,13,7,14,12],![2,5,0,1,3,4,10,12,6,8,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p509:Equiv.Perm (Fin 15):=⟨![6,0,1,2,3,7,8,10,5,11,12,13,4,14,9],![1,2,3,4,12,8,0,5,6,14,7,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p510:Equiv.Perm (Fin 15):=⟨![4,0,1,5,2,3,8,10,7,11,12,13,6,14,9],![1,2,4,5,0,3,12,8,6,14,7,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p511:Equiv.Perm (Fin 15):=⟨![5,1,0,4,2,3,8,10,6,11,12,13,7,14,9],![2,1,4,5,3,0,8,12,6,14,7,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p512:Equiv.Perm (Fin 15):=⟨![2,1,0,6,3,7,8,10,4,11,12,13,5,14,9],![2,1,0,4,8,12,3,5,6,14,7,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p513:Equiv.Perm (Fin 15):=⟨![4,0,1,2,5,3,8,10,7,11,6,13,12,14,9],![1,2,3,5,0,4,10,8,6,14,7,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p514:Equiv.Perm (Fin 15):=⟨![6,0,2,1,4,3,9,10,5,11,7,13,12,14,8],![1,3,2,5,4,8,0,10,14,6,7,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p515:Equiv.Perm (Fin 15):=⟨![0,2,3,1,9,4,12,5,7,8,10,11,6,14,13],![0,3,1,2,5,7,12,8,9,4,10,11,6,14,13],by decide +kernel,by decide +kernel⟩
def p516:Equiv.Perm (Fin 15):=⟨![0,2,1,4,6,3,9,10,12,11,5,13,7,14,8],![0,2,1,5,3,10,4,12,14,6,7,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p517:Equiv.Perm (Fin 15):=⟨![1,2,0,4,5,3,8,10,12,11,6,13,7,14,9],![2,0,1,5,3,4,10,12,6,14,7,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p518:Equiv.Perm (Fin 15):=⟨![6,0,2,3,7,1,8,10,5,11,4,13,12,14,9],![1,5,2,3,10,8,0,4,6,14,7,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p519:Equiv.Perm (Fin 15):=⟨![0,6,9,1,3,4,2,10,5,11,7,13,8,14,12],![0,3,6,4,5,8,1,10,12,2,7,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p520:Equiv.Perm (Fin 15):=⟨![6,0,1,4,3,2,9,10,5,11,12,13,7,14,8],![1,2,5,4,3,8,0,12,14,6,7,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p521:Equiv.Perm (Fin 15):=⟨![2,3,0,6,7,1,8,10,12,11,4,13,5,14,9],![2,5,0,1,10,12,3,4,6,14,7,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p522:Equiv.Perm (Fin 15):=⟨![5,1,2,3,4,0,8,10,6,11,7,13,12,14,9],![5,1,2,3,4,0,8,10,6,14,7,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p523:Equiv.Perm (Fin 15):=⟨![2,1,3,7,6,0,8,10,4,11,5,13,12,14,9],![5,1,0,2,8,10,4,3,6,14,7,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p524:Equiv.Perm (Fin 15):=⟨![2,3,1,7,6,0,8,10,12,11,5,13,4,14,9],![5,2,0,1,12,10,4,3,6,14,7,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p525:Equiv.Perm (Fin 15):=⟨![1,2,3,5,4,0,8,10,12,11,7,13,6,14,9],![5,0,1,2,4,3,12,10,6,14,7,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p526:Equiv.Perm (Fin 15):=⟨![0,4,5,1,2,3,10,8,7,11,12,13,6,14,9],![0,3,4,5,1,2,12,8,7,14,6,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p527:Equiv.Perm (Fin 15):=⟨![0,6,2,1,3,7,10,8,5,11,12,13,4,14,9],![0,3,2,4,12,8,1,5,7,14,6,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p528:Equiv.Perm (Fin 15):=⟨![1,2,6,0,3,7,10,8,4,11,12,13,5,14,9],![3,0,1,4,8,12,2,5,7,14,6,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p529:Equiv.Perm (Fin 15):=⟨![1,5,4,0,2,3,10,8,6,11,12,13,7,14,9],![3,0,4,5,2,1,8,12,7,14,6,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p530:Equiv.Perm (Fin 15):=⟨![0,6,2,3,1,7,10,8,5,11,4,13,12,14,9],![0,4,2,3,10,8,1,5,7,14,6,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p531:Equiv.Perm (Fin 15):=⟨![0,6,4,1,2,3,10,9,5,11,12,13,7,14,8],![0,3,4,5,2,8,1,12,14,7,6,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p532:Equiv.Perm (Fin 15):=⟨![6,0,1,9,4,3,10,2,5,11,7,13,8,14,12],![1,2,7,5,4,8,0,10,12,3,6,9,14,11,13],by decide +kernel,by decide +kernel⟩
def p533:Equiv.Perm (Fin 15):=⟨![2,3,6,0,1,7,10,8,12,11,4,13,5,14,9],![3,4,0,1,10,12,2,5,7,14,6,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p534:Equiv.Perm (Fin 15):=⟨![0,4,1,2,3,5,10,8,7,11,6,13,12,14,9],![0,2,3,4,1,5,10,8,7,14,6,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p535:Equiv.Perm (Fin 15):=⟨![2,0,4,1,3,6,10,9,12,11,5,13,7,14,8],![1,3,0,4,2,10,5,12,14,7,6,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p536:Equiv.Perm (Fin 15):=⟨![2,0,1,3,4,9,5,12,7,8,10,11,6,14,13],![1,2,0,3,4,6,12,8,9,5,10,11,7,14,13],by decide +kernel,by decide +kernel⟩
def p537:Equiv.Perm (Fin 15):=⟨![0,6,1,2,3,4,10,9,5,11,7,13,12,14,8],![0,2,3,4,5,8,1,10,14,7,6,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p538:Equiv.Perm (Fin 15):=⟨![1,2,4,0,3,5,10,8,12,11,6,13,7,14,9],![3,0,1,4,2,5,10,12,7,14,6,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p539:Equiv.Perm (Fin 15):=⟨![1,2,3,7,0,6,10,8,4,11,5,13,12,14,9],![4,0,1,2,8,10,5,3,7,14,6,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p540:Equiv.Perm (Fin 15):=⟨![1,5,2,3,0,4,10,8,6,11,7,13,12,14,9],![4,0,2,3,5,1,8,10,7,14,6,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p541:Equiv.Perm (Fin 15):=⟨![1,2,5,3,0,4,10,8,12,11,7,13,6,14,9],![4,0,1,3,5,2,12,10,7,14,6,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p542:Equiv.Perm (Fin 15):=⟨![2,3,7,1,0,6,10,8,12,11,5,13,4,14,9],![4,3,0,1,12,10,5,2,7,14,6,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p543:Equiv.Perm (Fin 15):=⟨![0,4,2,3,8,10,1,5,7,11,9,13,12,14,6],![0,6,2,3,1,7,14,8,4,10,5,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p544:Equiv.Perm (Fin 15):=⟨![1,2,8,3,7,10,0,6,4,11,12,13,9,14,5],![6,0,1,3,8,14,7,4,2,12,5,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p545:Equiv.Perm (Fin 15):=⟨![1,5,8,2,3,10,0,4,6,11,12,13,9,14,7],![6,0,3,4,7,1,8,14,2,12,5,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p546:Equiv.Perm (Fin 15):=⟨![5,1,2,8,3,10,4,0,6,11,12,13,9,14,7],![7,1,2,4,6,0,8,14,3,12,5,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p547:Equiv.Perm (Fin 15):=⟨![2,1,3,8,7,10,6,0,4,11,12,13,9,14,5],![7,1,0,2,8,14,6,4,3,12,5,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p548:Equiv.Perm (Fin 15):=⟨![2,3,0,4,8,10,5,1,9,11,12,13,7,14,6],![2,7,0,1,3,6,14,12,4,8,5,9,10,11,13],by decide +kernel,by decide +kernel⟩
def p549:Equiv.Perm (Fin 15):=⟨![5,1,2,3,8,10,4,0,6,11,9,13,12,14,7],![7,1,2,3,6,0,8,14,4,10,5,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p550:Equiv.Perm (Fin 15):=⟨![2,1,3,7,8,10,6,0,4,11,9,13,12,14,5],![7,1,0,2,8,14,6,3,4,10,5,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p551:Equiv.Perm (Fin 15):=⟨![2,3,8,7,1,10,0,6,12,11,4,13,9,14,5],![6,4,0,1,10,14,7,3,2,12,5,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p552:Equiv.Perm (Fin 15):=⟨![1,2,3,8,5,10,4,0,12,11,6,13,9,14,7],![7,0,1,2,6,4,10,14,3,12,5,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p553:Equiv.Perm (Fin 15):=⟨![1,2,3,7,10,8,0,6,4,11,9,13,12,14,5],![6,0,1,2,8,14,7,3,5,10,4,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p554:Equiv.Perm (Fin 15):=⟨![1,5,2,3,10,8,0,4,6,11,9,13,12,14,7],![6,0,2,3,7,1,8,14,5,10,4,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p555:Equiv.Perm (Fin 15):=⟨![1,2,8,3,10,5,0,4,12,11,6,13,9,14,7],![6,0,1,3,7,5,10,14,2,12,4,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p556:Equiv.Perm (Fin 15):=⟨![2,3,7,8,10,1,6,0,12,11,4,13,9,14,5],![7,5,0,1,10,14,6,2,3,12,4,9,8,11,13],by decide +kernel,by decide +kernel⟩
def p557:Equiv.Perm (Fin 15):=⟨![2,3,8,10,0,4,1,5,9,11,7,13,12,14,6],![4,6,0,1,5,7,14,10,2,8,3,9,12,11,13],by decide +kernel,by decide +kernel⟩
def p558:Equiv.Perm (Fin 15):=⟨![12,6,2,1,5,3,7,10,11,8,0,13,4,14,9],![10,3,2,5,12,4,1,6,9,14,7,8,0,11,13],by decide +kernel,by decide +kernel⟩
def p559:Equiv.Perm (Fin 15):=⟨![6,12,1,2,3,5,7,10,11,8,0,13,4,14,9],![10,2,3,4,12,5,0,6,9,14,7,8,1,11,13],by decide +kernel,by decide +kernel⟩
def p560:Equiv.Perm (Fin 15):=⟨![4,6,1,2,5,7,3,10,11,8,0,13,12,14,9],![10,2,3,6,0,4,1,5,9,14,7,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p561:Equiv.Perm (Fin 15):=⟨![12,0,2,8,3,7,5,10,11,1,4,13,9,14,6],![1,9,2,4,10,6,14,5,3,12,7,8,0,11,13],by decide +kernel,by decide +kernel⟩
def p562:Equiv.Perm (Fin 15):=⟨![9,0,2,3,5,8,7,10,11,1,6,13,12,14,4],![1,9,2,3,14,4,10,6,5,0,7,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p563:Equiv.Perm (Fin 15):=⟨![12,1,2,8,4,3,6,10,11,0,7,13,9,14,5],![9,1,2,5,4,14,6,10,3,12,7,8,0,11,13],by decide +kernel,by decide +kernel⟩
def p564:Equiv.Perm (Fin 15):=⟨![4,9,2,3,7,1,8,10,11,5,6,13,12,14,0],![14,5,2,3,0,9,10,4,6,1,7,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p565:Equiv.Perm (Fin 15):=⟨![4,2,3,7,9,1,6,10,11,0,8,13,12,14,5],![9,5,1,2,0,14,6,3,10,4,7,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p566:Equiv.Perm (Fin 15):=⟨![0,12,8,2,3,7,10,5,11,1,4,13,9,14,6],![0,9,3,4,10,7,14,5,2,12,6,8,1,11,13],by decide +kernel,by decide +kernel⟩
def p567:Equiv.Perm (Fin 15):=⟨![4,9,2,3,8,7,10,1,11,5,0,13,12,14,6],![10,7,2,3,0,9,14,5,4,1,6,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p568:Equiv.Perm (Fin 15):=⟨![0,9,2,3,8,5,10,7,11,1,6,13,12,14,4],![0,9,2,3,14,5,10,7,4,1,6,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p569:Equiv.Perm (Fin 15):=⟨![1,12,8,2,3,4,10,6,11,0,7,13,9,14,5],![9,0,3,4,5,14,7,10,2,12,6,8,1,11,13],by decide +kernel,by decide +kernel⟩
def p570:Equiv.Perm (Fin 15):=⟨![2,4,3,7,1,9,10,6,11,0,8,13,12,14,5],![9,4,0,2,1,14,7,3,10,5,6,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p571:Equiv.Perm (Fin 15):=⟨![4,6,1,2,3,10,5,7,11,8,9,13,12,14,0],![14,2,3,4,0,6,1,7,9,10,5,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p572:Equiv.Perm (Fin 15):=⟨![4,2,3,7,6,10,9,1,11,0,5,13,12,14,8],![9,7,1,2,0,10,4,3,14,6,5,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p573:Equiv.Perm (Fin 15):=⟨![2,4,3,7,10,6,1,9,11,0,5,13,12,14,8],![9,6,0,2,1,10,5,3,14,7,4,8,12,11,13],by decide +kernel,by decide +kernel⟩
def p574:Equiv.Perm (Fin 15):=⟨![4,6,2,3,5,7,10,11,1,8,0,13,12,14,9],![10,8,2,3,0,4,1,5,9,14,6,7,12,11,13],by decide +kernel,by decide +kernel⟩
def p575:Equiv.Perm (Fin 15):=⟨![5,0,1,9,7,3,10,11,6,2,4,13,8,14,12],![1,2,9,5,10,0,8,4,12,3,6,7,14,11,13],by decide +kernel,by decide +kernel⟩
def p576:Equiv.Perm (Fin 15):=⟨![6,4,2,3,7,5,10,11,1,8,0,13,12,14,9],![10,8,2,3,1,5,0,4,9,14,6,7,12,11,13],by decide +kernel,by decide +kernel⟩
def p577:Equiv.Perm (Fin 15):=⟨![0,5,9,1,3,7,10,11,6,2,4,13,8,14,12],![0,3,9,4,10,1,8,5,12,2,6,7,14,11,13],by decide +kernel,by decide +kernel⟩
def p578:Equiv.Perm (Fin 15):=⟨![5,2,3,7,4,6,10,11,0,8,1,13,12,14,9],![8,10,1,2,4,0,5,3,9,14,6,7,12,11,13],by decide +kernel,by decide +kernel⟩
def p579:Equiv.Perm (Fin 15):=⟨![2,5,3,7,6,4,10,11,0,8,1,13,12,14,9],![8,10,0,2,5,1,4,3,9,14,6,7,12,11,13],by decide +kernel,by decide +kernel⟩
def p580:Equiv.Perm (Fin 15):=⟨![4,6,2,3,7,10,5,11,1,8,9,13,12,14,0],![14,8,2,3,0,6,1,4,9,10,5,7,12,11,13],by decide +kernel,by decide +kernel⟩
def p581:Equiv.Perm (Fin 15):=⟨![5,0,1,9,3,10,7,11,6,2,12,13,8,14,4],![1,2,9,4,14,0,8,6,12,3,5,7,10,11,13],by decide +kernel,by decide +kernel⟩
def p582:Equiv.Perm (Fin 15):=⟨![4,1,2,3,6,10,9,11,7,0,5,13,12,14,8],![9,1,2,3,0,10,4,8,14,6,5,7,12,11,13],by decide +kernel,by decide +kernel⟩
def p583:Equiv.Perm (Fin 15):=⟨![0,1,3,9,5,10,7,11,12,2,6,13,8,14,4],![0,1,9,2,14,4,10,6,12,3,5,7,8,11,13],by decide +kernel,by decide +kernel⟩
def p584:Equiv.Perm (Fin 15):=⟨![2,3,7,10,4,6,5,11,9,8,1,13,12,14,0],![14,10,0,1,4,6,5,2,9,8,3,7,12,11,13],by decide +kernel,by decide +kernel⟩
def p585:Equiv.Perm (Fin 15):=⟨![6,4,2,3,7,10,11,5,1,8,9,13,12,14,0],![14,8,2,3,1,7,0,4,9,10,5,6,12,11,13],by decide +kernel,by decide +kernel⟩
def p586:Equiv.Perm (Fin 15):=⟨![0,5,9,1,3,10,11,7,6,2,12,13,8,14,4],![0,3,9,4,14,1,8,7,12,2,5,6,10,11,13],by decide +kernel,by decide +kernel⟩
def p587:Equiv.Perm (Fin 15):=⟨![1,4,2,3,10,6,11,9,7,0,5,13,12,14,8],![9,0,2,3,1,10,5,8,14,7,4,6,12,11,13],by decide +kernel,by decide +kernel⟩
def p588:Equiv.Perm (Fin 15):=⟨![0,1,9,3,10,5,11,7,12,2,6,13,8,14,4],![0,1,9,3,14,5,10,7,12,2,4,6,8,11,13],by decide +kernel,by decide +kernel⟩
def p589:Equiv.Perm (Fin 15):=⟨![2,3,7,10,6,4,11,5,9,8,1,13,12,14,0],![14,10,0,1,5,7,4,2,9,8,3,6,12,11,13],by decide +kernel,by decide +kernel⟩
def p590:Equiv.Perm (Fin 15):=⟨![5,2,3,7,10,11,4,6,0,8,9,13,12,14,1],![8,14,1,2,6,0,7,3,9,10,4,5,12,11,13],by decide +kernel,by decide +kernel⟩
def p591:Equiv.Perm (Fin 15):=⟨![2,5,3,7,10,11,6,4,0,8,9,13,12,14,1],![8,14,0,2,7,1,6,3,9,10,4,5,12,11,13],by decide +kernel,by decide +kernel⟩
def p592:Equiv.Perm (Fin 15):=⟨![2,3,7,10,5,11,4,6,9,8,0,13,12,14,1],![10,14,0,1,6,4,7,2,9,8,3,5,12,11,13],by decide +kernel,by decide +kernel⟩
def p593:Equiv.Perm (Fin 15):=⟨![2,3,7,10,11,5,6,4,9,8,0,13,12,14,1],![10,14,0,1,7,5,6,2,9,8,3,4,12,11,13],by decide +kernel,by decide +kernel⟩
def p594:Equiv.Perm (Fin 15):=⟨![4,5,1,0,6,2,3,7,10,11,13,9,8,14,12],![3,2,5,6,0,1,4,7,12,11,8,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p595:Equiv.Perm (Fin 15):=⟨![5,4,0,1,2,6,3,7,10,11,13,9,8,14,12],![2,3,4,6,1,0,5,7,12,11,8,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p596:Equiv.Perm (Fin 15):=⟨![5,4,0,1,7,6,2,3,10,11,13,9,8,14,12],![2,3,6,7,1,0,5,4,12,11,8,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p597:Equiv.Perm (Fin 15):=⟨![4,5,1,0,6,7,2,3,10,11,13,9,8,14,12],![3,2,6,7,0,1,4,5,12,11,8,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p598:Equiv.Perm (Fin 15):=⟨![6,2,1,0,4,5,3,7,10,11,13,9,8,14,12],![3,2,1,6,4,5,0,7,12,11,8,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p599:Equiv.Perm (Fin 15):=⟨![2,6,0,1,5,4,3,7,10,11,13,9,8,14,12],![2,3,0,6,5,4,1,7,12,11,8,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p600:Equiv.Perm (Fin 15):=⟨![12,1,2,6,4,3,8,7,10,11,13,0,5,14,9],![11,1,2,5,4,12,3,7,6,14,8,9,0,10,13],by decide +kernel,by decide +kernel⟩
def p601:Equiv.Perm (Fin 15):=⟨![4,2,3,6,12,1,8,7,10,11,13,0,5,14,9],![11,5,1,2,0,12,3,7,6,14,8,9,4,10,13],by decide +kernel,by decide +kernel⟩
def p602:Equiv.Perm (Fin 15):=⟨![1,12,6,2,3,4,7,8,10,11,13,0,5,14,9],![11,0,3,4,5,12,2,6,7,14,8,9,1,10,13],by decide +kernel,by decide +kernel⟩
def p603:Equiv.Perm (Fin 15):=⟨![4,5,0,1,6,7,3,2,10,11,13,9,8,14,12],![2,3,7,6,0,1,4,5,12,11,8,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p604:Equiv.Perm (Fin 15):=⟨![2,4,6,3,1,12,7,8,10,11,13,0,5,14,9],![11,4,0,3,1,12,2,6,7,14,8,9,5,10,13],by decide +kernel,by decide +kernel⟩
def p605:Equiv.Perm (Fin 15):=⟨![4,8,2,0,9,3,7,10,1,11,13,6,5,14,12],![3,8,2,5,0,12,11,6,1,4,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p606:Equiv.Perm (Fin 15):=⟨![0,2,8,4,9,3,7,10,5,11,13,6,1,14,12],![0,12,1,5,3,8,11,6,2,4,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p607:Equiv.Perm (Fin 15):=⟨![8,4,0,2,3,9,7,10,1,11,13,6,5,14,12],![2,8,3,4,1,12,11,6,0,5,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p608:Equiv.Perm (Fin 15):=⟨![2,0,4,8,3,9,7,10,5,11,13,6,1,14,12],![1,12,0,4,2,8,11,6,3,5,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p609:Equiv.Perm (Fin 15):=⟨![5,7,1,2,4,6,3,10,0,11,13,8,9,14,12],![8,2,3,6,4,0,5,1,11,12,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p610:Equiv.Perm (Fin 15):=⟨![8,2,1,3,4,9,7,10,0,11,13,5,6,14,12],![8,2,1,3,4,11,12,6,0,5,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p611:Equiv.Perm (Fin 15):=⟨![2,0,4,3,7,9,8,10,5,11,13,6,1,14,12],![1,12,0,3,2,8,11,4,6,5,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p612:Equiv.Perm (Fin 15):=⟨![0,2,3,4,9,7,8,10,5,11,13,6,1,14,12],![0,12,1,2,3,8,11,5,6,4,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p613:Equiv.Perm (Fin 15):=⟨![2,1,3,8,4,9,7,10,6,11,13,5,0,14,12],![12,1,0,2,4,11,8,6,3,5,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p614:Equiv.Perm (Fin 15):=⟨![1,2,7,5,4,6,3,10,9,11,13,8,0,14,12],![12,0,1,6,4,3,5,2,11,8,7,9,14,10,13],by decide +kernel,by decide +kernel⟩
def p615:Equiv.Perm (Fin 15):=⟨![4,1,2,6,12,3,8,10,7,11,13,0,5,14,9],![11,1,2,5,0,12,3,8,6,14,7,9,4,10,13],by decide +kernel,by decide +kernel⟩
def p616:Equiv.Perm (Fin 15):=⟨![5,2,3,7,12,0,8,10,6,11,13,1,4,14,9],![5,11,1,2,12,0,8,3,6,14,7,9,4,10,13],by decide +kernel,by decide +kernel⟩
def p617:Equiv.Perm (Fin 15):=⟨![2,3,7,5,12,0,8,10,4,11,13,1,6,14,9],![5,11,0,1,8,3,12,2,6,14,7,9,4,10,13],by decide +kernel,by decide +kernel⟩
def p618:Equiv.Perm (Fin 15):=⟨![1,4,6,2,3,12,10,8,7,11,13,0,5,14,9],![11,0,3,4,1,12,2,8,7,14,6,9,5,10,13],by decide +kernel,by decide +kernel⟩
def p619:Equiv.Perm (Fin 15):=⟨![2,5,3,7,0,12,10,8,6,11,13,1,4,14,9],![4,11,0,2,12,1,8,3,7,14,6,9,5,10,13],by decide +kernel,by decide +kernel⟩
def p620:Equiv.Perm (Fin 15):=⟨![2,3,5,7,0,12,10,8,4,11,13,1,6,14,9],![4,11,0,1,8,2,12,3,7,14,6,9,5,10,13],by decide +kernel,by decide +kernel⟩
def p621:Equiv.Perm (Fin 15):=⟨![12,5,2,0,6,1,3,10,11,9,13,7,4,14,8],![3,5,2,6,12,1,4,11,14,9,7,8,0,10,13],by decide +kernel,by decide +kernel⟩
def p622:Equiv.Perm (Fin 15):=⟨![12,7,1,0,4,2,3,10,11,8,13,6,5,14,9],![3,2,5,6,4,12,11,1,9,14,7,8,0,10,13],by decide +kernel,by decide +kernel⟩
def p623:Equiv.Perm (Fin 15):=⟨![7,12,0,1,2,4,3,10,11,8,13,6,5,14,9],![2,3,4,6,5,12,11,0,9,14,7,8,1,10,13],by decide +kernel,by decide +kernel⟩
def p624:Equiv.Perm (Fin 15):=⟨![5,12,0,2,1,6,3,10,11,9,13,7,4,14,8],![2,4,3,6,12,0,5,11,14,9,7,8,1,10,13],by decide +kernel,by decide +kernel⟩
def p625:Equiv.Perm (Fin 15):=⟨![0,1,2,3,6,7,4,5,8,9,11,12,13,14,10],![0,1,2,3,6,7,4,5,8,9,14,10,11,12,13],by decide +kernel,by decide +kernel⟩
def p626:Equiv.Perm (Fin 15):=⟨![6,0,2,1,12,5,3,10,11,9,13,7,4,14,8],![1,3,2,6,12,5,0,11,14,9,7,8,4,10,13],by decide +kernel,by decide +kernel⟩
def p627:Equiv.Perm (Fin 15):=⟨![1,4,0,2,7,12,3,10,11,8,13,6,5,14,9],![2,0,3,6,1,12,11,4,9,14,7,8,5,10,13],by decide +kernel,by decide +kernel⟩
def p628:Equiv.Perm (Fin 15):=⟨![4,1,2,0,12,7,3,10,11,8,13,6,5,14,9],![3,1,2,6,0,12,11,5,9,14,7,8,4,10,13],by decide +kernel,by decide +kernel⟩
def p629:Equiv.Perm (Fin 15):=⟨![0,6,1,2,5,12,3,10,11,9,13,7,4,14,8],![0,2,3,6,12,4,1,11,14,9,7,8,5,10,13],by decide +kernel,by decide +kernel⟩
def p630:Equiv.Perm (Fin 15):=⟨![12,7,1,2,4,3,0,10,11,6,13,8,9,14,5],![6,2,3,5,4,14,9,1,11,12,7,8,0,10,13],by decide +kernel,by decide +kernel⟩
def p631:Equiv.Perm (Fin 15):=⟨![9,2,3,0,12,8,1,10,11,5,13,4,7,14,6],![3,6,1,2,11,9,14,12,5,0,7,8,4,10,13],by decide +kernel,by decide +kernel⟩
def p632:Equiv.Perm (Fin 15):=⟨![5,12,0,1,3,6,2,10,11,7,13,9,8,14,4],![2,3,6,4,14,0,5,9,12,11,7,8,1,10,13],by decide +kernel,by decide +kernel⟩
def p633:Equiv.Perm (Fin 15):=⟨![4,1,2,3,12,7,0,10,11,6,13,8,9,14,5],![6,1,2,3,0,14,9,5,11,12,7,8,4,10,13],by decide +kernel,by decide +kernel⟩
def p634:Equiv.Perm (Fin 15):=⟨![0,6,1,3,5,12,2,10,11,7,13,9,8,14,4],![0,2,6,3,14,4,1,9,12,11,7,8,5,10,13],by decide +kernel,by decide +kernel⟩
def p635:Equiv.Perm (Fin 15):=⟨![12,5,0,1,6,3,10,2,11,7,13,9,8,14,4],![2,3,7,5,14,1,4,9,12,11,6,8,0,10,13],by decide +kernel,by decide +kernel⟩
def p636:Equiv.Perm (Fin 15):=⟨![7,12,1,2,3,4,10,0,11,6,13,8,9,14,5],![7,2,3,4,5,14,9,0,11,12,6,8,1,10,13],by decide +kernel,by decide +kernel⟩
def p637:Equiv.Perm (Fin 15):=⟨![2,9,0,3,8,12,10,1,11,5,13,4,7,14,6],![2,7,0,3,11,9,14,12,4,1,6,8,5,10,13],by decide +kernel,by decide +kernel⟩
def p638:Equiv.Perm (Fin 15):=⟨![6,0,1,3,12,5,10,2,11,7,13,9,8,14,4],![1,2,7,3,14,5,0,9,12,11,6,8,4,10,13],by decide +kernel,by decide +kernel⟩
def p639:Equiv.Perm (Fin 15):=⟨![1,4,2,3,7,12,10,0,11,6,13,8,9,14,5],![7,0,2,3,1,14,9,4,11,12,6,8,5,10,13],by decide +kernel,by decide +kernel⟩
def p640:Equiv.Perm (Fin 15):=⟨![12,6,0,1,5,3,10,11,2,9,13,4,7,14,8],![2,3,8,5,11,4,1,12,14,9,6,7,0,10,13],by decide +kernel,by decide +kernel⟩
def p641:Equiv.Perm (Fin 15):=⟨![4,2,3,0,12,7,10,11,1,8,13,6,5,14,9],![3,8,1,2,0,12,11,5,9,14,6,7,4,10,13],by decide +kernel,by decide +kernel⟩
def p642:Equiv.Perm (Fin 15):=⟨![6,12,0,1,3,5,10,11,2,9,13,4,7,14,8],![2,3,8,4,11,5,0,12,14,9,6,7,1,10,13],by decide +kernel,by decide +kernel⟩
def p643:Equiv.Perm (Fin 15):=⟨![2,4,0,3,7,12,10,11,1,8,13,6,5,14,9],![2,8,0,3,1,12,11,4,9,14,6,7,5,10,13],by decide +kernel,by decide +kernel⟩
def p644:Equiv.Perm (Fin 15):=⟨![7,1,2,3,12,4,10,11,0,8,13,5,6,14,9],![8,1,2,3,5,11,12,0,9,14,6,7,4,10,13],by decide +kernel,by decide +kernel⟩
def p645:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,12,10,11,0,8,13,5,6,14,9],![8,0,2,3,4,11,12,1,9,14,6,7,5,10,13],by decide +kernel,by decide +kernel⟩
def p646:Equiv.Perm (Fin 15):=⟨![2,3,1,7,4,12,10,11,0,8,13,5,6,14,9],![8,2,0,1,4,11,12,3,9,14,6,7,5,10,13],by decide +kernel,by decide +kernel⟩
def p647:Equiv.Perm (Fin 15):=⟨![2,3,7,1,12,4,10,11,0,8,13,5,6,14,9],![8,3,0,1,5,11,12,2,9,14,6,7,4,10,13],by decide +kernel,by decide +kernel⟩
def p648:Equiv.Perm (Fin 15):=⟨![4,2,3,7,12,10,0,11,1,6,13,8,9,14,5],![6,8,1,2,0,14,9,3,11,12,5,7,4,10,13],by decide +kernel,by decide +kernel⟩
def p649:Equiv.Perm (Fin 15):=⟨![2,3,7,10,12,4,1,11,0,5,13,8,9,14,6],![8,6,0,1,5,9,14,2,11,12,3,7,4,10,13],by decide +kernel,by decide +kernel⟩
def p650:Equiv.Perm (Fin 15):=⟨![2,4,3,7,10,12,11,0,1,6,13,8,9,14,5],![7,8,0,2,1,14,9,3,11,12,4,6,5,10,13],by decide +kernel,by decide +kernel⟩
def p651:Equiv.Perm (Fin 15):=⟨![2,3,7,10,4,12,11,1,0,5,13,8,9,14,6],![8,7,0,1,4,9,14,2,11,12,3,6,5,10,13],by decide +kernel,by decide +kernel⟩
def p652:Equiv.Perm (Fin 15):=⟨![4,6,7,5,1,2,3,10,11,13,9,8,0,14,12],![12,4,5,6,0,3,1,2,11,10,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p653:Equiv.Perm (Fin 15):=⟨![4,9,1,2,8,3,7,10,11,13,0,5,6,14,12],![10,2,3,5,0,11,12,6,4,1,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p654:Equiv.Perm (Fin 15):=⟨![9,0,2,5,7,3,8,10,11,13,4,1,6,14,12],![1,11,2,5,10,3,12,4,6,0,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p655:Equiv.Perm (Fin 15):=⟨![4,2,1,9,6,3,7,10,11,13,5,0,8,14,12],![11,2,1,5,0,10,4,6,12,3,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p656:Equiv.Perm (Fin 15):=⟨![0,9,5,2,3,7,8,10,11,13,4,1,6,14,12],![0,11,3,4,10,2,12,5,6,1,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p657:Equiv.Perm (Fin 15):=⟨![4,9,2,8,3,1,7,10,11,13,6,5,0,14,12],![12,5,2,4,0,11,10,6,3,1,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p658:Equiv.Perm (Fin 15):=⟨![2,4,9,1,3,6,7,10,11,13,5,0,8,14,12],![11,3,0,4,1,10,5,6,12,2,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p659:Equiv.Perm (Fin 15):=⟨![4,6,1,2,5,7,3,10,11,13,0,8,9,14,12],![10,2,3,6,0,4,1,5,11,12,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p660:Equiv.Perm (Fin 15):=⟨![2,4,6,3,1,9,7,10,11,13,8,0,5,14,12],![11,4,0,3,1,12,2,6,10,5,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p661:Equiv.Perm (Fin 15):=⟨![4,2,3,6,9,1,7,10,11,13,8,0,5,14,12],![11,5,1,2,0,12,3,6,10,4,7,8,14,9,13],by decide +kernel,by decide +kernel⟩
def p662:Equiv.Perm (Fin 15):=⟨![12,0,2,5,3,7,8,10,11,13,4,1,6,14,9],![1,11,2,4,10,3,12,5,6,14,7,8,0,9,13],by decide +kernel,by decide +kernel⟩
def p663:Equiv.Perm (Fin 15):=⟨![12,0,2,3,5,7,8,10,11,13,6,1,4,14,9],![1,11,2,3,12,4,10,5,6,14,7,8,0,9,13],by decide +kernel,by decide +kernel⟩
def p664:Equiv.Perm (Fin 15):=⟨![12,1,2,4,6,3,8,10,11,13,5,0,7,14,9],![11,1,2,5,3,10,4,12,6,14,7,8,0,9,13],by decide +kernel,by decide +kernel⟩
def p665:Equiv.Perm (Fin 15):=⟨![0,12,5,2,3,7,10,8,11,13,4,1,6,14,9],![0,11,3,4,10,2,12,5,7,14,6,8,1,9,13],by decide +kernel,by decide +kernel⟩
def p666:Equiv.Perm (Fin 15):=⟨![0,12,2,3,7,5,10,8,11,13,6,1,4,14,9],![0,11,2,3,12,5,10,4,7,14,6,8,1,9,13],by decide +kernel,by decide +kernel⟩
def p667:Equiv.Perm (Fin 15):=⟨![1,12,4,2,3,6,10,8,11,13,5,0,7,14,9],![11,0,3,4,2,10,5,12,7,14,6,8,1,9,13],by decide +kernel,by decide +kernel⟩
def p668:Equiv.Perm (Fin 15):=⟨![6,4,5,2,3,7,10,11,1,13,9,8,0,14,12],![12,8,3,4,1,2,0,5,11,10,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p669:Equiv.Perm (Fin 15):=⟨![4,6,2,5,3,7,10,11,1,13,9,8,0,14,12],![12,8,2,4,0,3,1,5,11,10,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p670:Equiv.Perm (Fin 15):=⟨![5,2,6,4,3,7,10,11,0,13,9,8,1,14,12],![8,12,1,4,3,0,2,5,11,10,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p671:Equiv.Perm (Fin 15):=⟨![2,5,4,6,3,7,10,11,0,13,9,8,1,14,12],![8,12,0,4,2,1,3,5,11,10,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p672:Equiv.Perm (Fin 15):=⟨![4,6,2,3,5,7,10,11,1,13,0,8,9,14,12],![10,8,2,3,0,4,1,5,11,12,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p673:Equiv.Perm (Fin 15):=⟨![4,1,2,6,9,3,10,11,7,13,8,0,5,14,12],![11,1,2,5,0,12,3,8,10,4,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p674:Equiv.Perm (Fin 15):=⟨![2,3,6,4,5,7,10,11,9,13,0,8,1,14,12],![10,12,0,1,3,4,2,5,11,8,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p675:Equiv.Perm (Fin 15):=⟨![6,4,2,3,7,5,10,11,1,13,0,8,9,14,12],![10,8,2,3,1,5,0,4,11,12,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p676:Equiv.Perm (Fin 15):=⟨![1,4,6,2,3,9,10,11,7,13,8,0,5,14,12],![11,0,3,4,1,12,2,8,10,5,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p677:Equiv.Perm (Fin 15):=⟨![2,3,4,6,7,5,10,11,9,13,0,8,1,14,12],![10,12,0,1,2,5,3,4,11,8,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p678:Equiv.Perm (Fin 15):=⟨![5,2,3,7,4,6,10,11,0,13,1,8,9,14,12],![8,10,1,2,4,0,5,3,11,12,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p679:Equiv.Perm (Fin 15):=⟨![2,5,3,7,6,4,10,11,0,13,1,8,9,14,12],![8,10,0,2,5,1,4,3,11,12,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p680:Equiv.Perm (Fin 15):=⟨![2,3,5,7,6,4,10,11,9,13,1,8,0,14,12],![12,10,0,1,5,2,4,3,11,8,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p681:Equiv.Perm (Fin 15):=⟨![2,3,7,5,4,6,10,11,9,13,1,8,0,14,12],![12,10,0,1,4,3,5,2,11,8,6,7,14,9,13],by decide +kernel,by decide +kernel⟩
def p682:Equiv.Perm (Fin 15):=⟨![5,0,1,7,3,10,9,11,6,13,12,2,4,14,8],![1,2,11,4,12,0,8,3,14,6,5,7,10,9,13],by decide +kernel,by decide +kernel⟩
def p683:Equiv.Perm (Fin 15):=⟨![5,0,1,3,7,10,9,11,6,13,4,2,12,14,8],![1,2,11,3,10,0,8,4,14,6,5,7,12,9,13],by decide +kernel,by decide +kernel⟩
def p684:Equiv.Perm (Fin 15):=⟨![0,1,3,5,7,10,9,11,12,13,4,2,6,14,8],![0,1,11,2,10,3,12,4,14,6,5,7,8,9,13],by decide +kernel,by decide +kernel⟩
def p685:Equiv.Perm (Fin 15):=⟨![0,5,7,1,3,10,11,9,6,13,12,2,4,14,8],![0,3,11,4,12,1,8,2,14,7,5,6,10,9,13],by decide +kernel,by decide +kernel⟩
def p686:Equiv.Perm (Fin 15):=⟨![0,5,1,3,10,7,11,9,6,13,4,2,12,14,8],![0,2,11,3,10,1,8,5,14,7,4,6,12,9,13],by decide +kernel,by decide +kernel⟩
def p687:Equiv.Perm (Fin 15):=⟨![0,1,5,3,10,7,11,9,12,13,4,2,6,14,8],![0,1,11,3,10,2,12,5,14,7,4,6,8,9,13],by decide +kernel,by decide +kernel⟩
def p688:Equiv.Perm (Fin 15):=⟨![4,12,1,2,3,7,10,11,13,8,0,5,6,14,9],![10,2,3,4,0,11,12,5,9,14,6,7,1,8,13],by decide +kernel,by decide +kernel⟩
def p689:Equiv.Perm (Fin 15):=⟨![12,4,2,1,3,7,10,11,13,8,0,5,6,14,9],![10,3,2,4,1,11,12,5,9,14,6,7,0,8,13],by decide +kernel,by decide +kernel⟩
def p690:Equiv.Perm (Fin 15):=⟨![12,4,1,2,7,3,10,11,13,8,0,5,6,14,9],![10,2,3,5,1,11,12,4,9,14,6,7,0,8,13],by decide +kernel,by decide +kernel⟩
def p691:Equiv.Perm (Fin 15):=⟨![12,2,3,0,4,7,10,11,13,8,1,6,5,14,9],![3,10,1,2,4,12,11,5,9,14,6,7,0,8,13],by decide +kernel,by decide +kernel⟩
def p692:Equiv.Perm (Fin 15):=⟨![2,12,0,3,7,4,10,11,13,8,1,6,5,14,9],![2,10,0,3,5,12,11,4,9,14,6,7,1,8,13],by decide +kernel,by decide +kernel⟩
def p693:Equiv.Perm (Fin 15):=⟨![5,0,1,3,12,6,10,11,13,9,2,4,7,14,8],![1,2,10,3,11,0,5,12,14,9,6,7,4,8,13],by decide +kernel,by decide +kernel⟩
def p694:Equiv.Perm (Fin 15):=⟨![0,5,1,3,6,12,10,11,13,9,2,4,7,14,8],![0,2,10,3,11,1,4,12,14,9,6,7,5,8,13],by decide +kernel,by decide +kernel⟩
def p695:Equiv.Perm (Fin 15):=⟨![12,4,2,3,7,10,1,11,13,5,0,8,9,14,6],![10,6,2,3,1,9,14,4,11,12,5,7,0,8,13],by decide +kernel,by decide +kernel⟩
def p696:Equiv.Perm (Fin 15):=⟨![12,2,3,7,4,10,0,11,13,6,1,8,9,14,5],![6,10,1,2,4,14,9,3,11,12,5,7,0,8,13],by decide +kernel,by decide +kernel⟩
def p697:Equiv.Perm (Fin 15):=⟨![4,12,2,3,7,10,11,1,13,5,0,8,9,14,6],![10,7,2,3,0,9,14,4,11,12,5,6,1,8,13],by decide +kernel,by decide +kernel⟩
def p698:Equiv.Perm (Fin 15):=⟨![2,12,3,7,10,4,11,0,13,6,1,8,9,14,5],![7,10,0,2,5,14,9,3,11,12,4,6,1,8,13],by decide +kernel,by decide +kernel⟩
def p699:Equiv.Perm (Fin 15):=⟨![5,4,6,7,2,0,1,3,10,11,12,13,14,9,8],![5,6,4,7,1,0,2,3,14,13,8,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p700:Equiv.Perm (Fin 15):=⟨![4,5,7,6,0,2,1,3,10,11,12,13,14,9,8],![4,6,5,7,0,1,3,2,14,13,8,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p701:Equiv.Perm (Fin 15):=⟨![4,5,7,6,1,2,0,3,10,11,12,13,14,9,8],![6,4,5,7,0,1,3,2,14,13,8,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p702:Equiv.Perm (Fin 15):=⟨![12,1,2,4,8,3,6,7,10,11,9,13,14,0,5],![13,1,2,5,3,14,6,7,4,10,8,9,0,11,12],by decide +kernel,by decide +kernel⟩
def p703:Equiv.Perm (Fin 15):=⟨![4,2,1,12,8,3,6,7,10,11,9,13,14,0,5],![13,2,1,5,0,14,6,7,4,10,8,9,3,11,12],by decide +kernel,by decide +kernel⟩
def p704:Equiv.Perm (Fin 15):=⟨![5,4,6,7,1,2,3,0,10,11,12,13,14,9,8],![7,4,5,6,1,0,2,3,14,13,8,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p705:Equiv.Perm (Fin 15):=⟨![1,12,4,2,3,8,7,6,10,11,9,13,14,0,5],![13,0,3,4,2,14,7,6,5,10,8,9,1,11,12],by decide +kernel,by decide +kernel⟩
def p706:Equiv.Perm (Fin 15):=⟨![2,4,12,1,3,8,7,6,10,11,9,13,14,0,5],![13,3,0,4,1,14,7,6,5,10,8,9,2,11,12],by decide +kernel,by decide +kernel⟩
def p707:Equiv.Perm (Fin 15):=⟨![5,4,6,2,3,7,1,0,10,11,12,13,14,9,8],![7,6,3,4,1,0,2,5,14,13,8,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p708:Equiv.Perm (Fin 15):=⟨![4,5,2,6,3,7,0,1,10,11,12,13,14,9,8],![6,7,2,4,0,1,3,5,14,13,8,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p709:Equiv.Perm (Fin 15):=⟨![6,2,5,4,3,7,0,1,10,11,12,13,14,9,8],![6,7,1,4,3,2,0,5,14,13,8,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p710:Equiv.Perm (Fin 15):=⟨![2,6,4,5,3,7,1,0,10,11,12,13,14,9,8],![7,6,0,4,2,3,1,5,14,13,8,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p711:Equiv.Perm (Fin 15):=⟨![7,5,4,6,1,2,3,10,0,11,12,13,14,8,9],![8,4,5,6,2,1,3,0,13,14,7,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p712:Equiv.Perm (Fin 15):=⟨![5,2,6,12,1,3,7,10,0,11,4,13,14,8,9],![8,4,1,5,10,0,2,6,13,14,7,9,3,11,12],by decide +kernel,by decide +kernel⟩
def p713:Equiv.Perm (Fin 15):=⟨![2,5,12,6,3,1,7,10,0,11,4,13,14,8,9],![8,5,0,4,10,1,3,6,13,14,7,9,2,11,12],by decide +kernel,by decide +kernel⟩
def p714:Equiv.Perm (Fin 15):=⟨![4,8,2,9,3,7,0,10,1,11,12,13,14,6,5],![6,8,2,4,0,14,13,5,1,3,7,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p715:Equiv.Perm (Fin 15):=⟨![0,2,7,9,3,8,4,10,5,11,12,13,14,6,1],![0,14,1,4,6,8,13,2,5,3,7,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p716:Equiv.Perm (Fin 15):=⟨![2,8,4,9,3,7,1,10,0,11,12,13,14,5,6],![8,6,0,4,2,13,14,5,1,3,7,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p717:Equiv.Perm (Fin 15):=⟨![4,1,2,12,8,3,6,10,7,11,9,13,14,0,5],![13,1,2,5,0,14,6,8,4,10,7,9,3,11,12],by decide +kernel,by decide +kernel⟩
def p718:Equiv.Perm (Fin 15):=⟨![2,3,0,12,8,7,5,10,4,11,9,13,14,1,6],![2,13,0,1,8,6,14,5,4,10,7,9,3,11,12],by decide +kernel,by decide +kernel⟩
def p719:Equiv.Perm (Fin 15):=⟨![8,4,9,2,3,7,10,0,1,11,12,13,14,6,5],![7,8,3,4,1,14,13,5,0,2,6,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p720:Equiv.Perm (Fin 15):=⟨![1,2,4,9,3,7,10,8,6,11,12,13,14,5,0],![14,0,1,4,2,13,8,5,7,3,6,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p721:Equiv.Perm (Fin 15):=⟨![2,0,9,7,3,8,10,4,5,11,12,13,14,6,1],![1,14,0,4,7,8,13,3,5,2,6,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p722:Equiv.Perm (Fin 15):=⟨![1,4,12,2,3,8,10,6,7,11,9,13,14,0,5],![13,0,3,4,1,14,7,8,5,10,6,9,2,11,12],by decide +kernel,by decide +kernel⟩
def p723:Equiv.Perm (Fin 15):=⟨![2,3,12,0,7,8,10,5,4,11,9,13,14,1,6],![3,13,0,1,8,7,14,4,5,10,6,9,2,11,12],by decide +kernel,by decide +kernel⟩
def p724:Equiv.Perm (Fin 15):=⟨![2,6,4,3,7,10,1,9,5,11,12,13,14,0,8],![13,6,0,3,2,8,1,4,14,7,5,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p725:Equiv.Perm (Fin 15):=⟨![6,2,3,4,7,10,9,1,5,11,12,13,14,0,8],![13,7,1,2,3,8,0,4,14,6,5,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p726:Equiv.Perm (Fin 15):=⟨![1,2,4,6,3,10,7,5,9,11,12,13,14,8,0],![14,0,1,4,2,7,3,6,13,8,5,9,10,11,12],by decide +kernel,by decide +kernel⟩
def p727:Equiv.Perm (Fin 15):=⟨![5,7,6,4,0,1,3,10,11,2,12,13,14,8,9],![4,5,9,6,3,0,2,1,13,14,7,8,10,11,12],by decide +kernel,by decide +kernel⟩
def p728:Equiv.Perm (Fin 15):=⟨![12,5,2,6,3,7,0,10,11,1,4,13,14,9,8],![6,9,2,4,10,1,3,5,14,13,7,8,0,11,12],by decide +kernel,by decide +kernel⟩
def p729:Equiv.Perm (Fin 15):=⟨![12,2,3,4,5,7,9,10,11,1,6,13,14,0,8],![13,9,1,2,3,4,10,5,14,6,7,8,0,11,12],by decide +kernel,by decide +kernel⟩
def p730:Equiv.Perm (Fin 15):=⟨![5,12,6,2,3,7,10,0,11,1,4,13,14,9,8],![7,9,3,4,10,0,2,5,14,13,6,8,1,11,12],by decide +kernel,by decide +kernel⟩
def p731:Equiv.Perm (Fin 15):=⟨![2,12,4,3,7,5,10,9,11,1,6,13,14,0,8],![13,9,0,3,2,5,10,4,14,7,6,8,1,11,12],by decide +kernel,by decide +kernel⟩
def p732:Equiv.Perm (Fin 15):=⟨![5,7,0,1,3,10,4,6,11,9,8,13,14,12,2],![2,3,14,4,6,0,7,1,10,9,5,8,13,11,12],by decide +kernel,by decide +kernel⟩
def p733:Equiv.Perm (Fin 15):=⟨![4,5,7,6,0,1,2,3,10,11,13,12,14,8,9],![4,5,6,7,0,1,3,2,13,14,8,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p734:Equiv.Perm (Fin 15):=⟨![5,4,6,7,1,0,2,3,10,11,13,12,14,8,9],![5,4,6,7,1,0,2,3,13,14,8,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p735:Equiv.Perm (Fin 15):=⟨![5,4,6,2,1,0,3,7,10,11,13,12,14,8,9],![5,4,3,6,1,0,2,7,13,14,8,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p736:Equiv.Perm (Fin 15):=⟨![4,5,2,6,0,1,3,7,10,11,13,12,14,8,9],![4,5,2,6,0,1,3,7,13,14,8,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p737:Equiv.Perm (Fin 15):=⟨![6,2,5,4,0,1,3,7,10,11,13,12,14,8,9],![4,5,1,6,3,2,0,7,13,14,8,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p738:Equiv.Perm (Fin 15):=⟨![2,6,4,5,1,0,3,7,10,11,13,12,14,8,9],![5,4,0,6,2,3,1,7,13,14,8,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p739:Equiv.Perm (Fin 15):=⟨![5,4,6,7,0,1,2,3,10,11,13,12,14,8,9],![4,5,6,7,1,0,2,3,13,14,8,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p740:Equiv.Perm (Fin 15):=⟨![12,1,2,4,6,3,8,7,10,11,13,9,14,5,0],![14,1,2,5,3,13,4,7,6,11,8,9,0,10,12],by decide +kernel,by decide +kernel⟩
def p741:Equiv.Perm (Fin 15):=⟨![4,2,1,12,6,3,8,7,10,11,13,9,14,5,0],![14,2,1,5,0,13,4,7,6,11,8,9,3,10,12],by decide +kernel,by decide +kernel⟩
def p742:Equiv.Perm (Fin 15):=⟨![4,5,7,6,0,1,3,2,10,11,13,12,14,8,9],![4,5,7,6,0,1,3,2,13,14,8,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p743:Equiv.Perm (Fin 15):=⟨![1,12,4,2,3,6,7,8,10,11,13,9,14,5,0],![14,0,3,4,2,13,5,6,7,11,8,9,1,10,12],by decide +kernel,by decide +kernel⟩
def p744:Equiv.Perm (Fin 15):=⟨![2,4,12,1,3,6,7,8,10,11,13,9,14,5,0],![14,3,0,4,1,13,5,6,7,11,8,9,2,10,12],by decide +kernel,by decide +kernel⟩
def p745:Equiv.Perm (Fin 15):=⟨![6,4,5,7,0,1,3,10,2,11,13,12,14,9,8],![4,5,8,6,1,2,0,3,14,13,7,9,11,10,12],by decide +kernel,by decide +kernel⟩
def p746:Equiv.Perm (Fin 15):=⟨![6,2,5,12,0,3,7,10,1,11,13,4,14,8,9],![4,8,1,5,11,2,0,6,13,14,7,9,3,10,12],by decide +kernel,by decide +kernel⟩
def p747:Equiv.Perm (Fin 15):=⟨![2,6,12,5,3,0,7,10,1,11,13,4,14,8,9],![5,8,0,4,11,3,1,6,13,14,7,9,2,10,12],by decide +kernel,by decide +kernel⟩
def p748:Equiv.Perm (Fin 15):=⟨![0,1,5,7,6,4,3,10,9,11,13,8,14,2,12],![0,1,13,6,5,2,4,3,11,8,7,9,14,10,12],by decide +kernel,by decide +kernel⟩
def p749:Equiv.Perm (Fin 15):=⟨![4,2,3,12,9,7,5,10,1,11,13,6,14,8,0],![14,8,1,2,0,6,11,5,13,4,7,9,3,10,12],by decide +kernel,by decide +kernel⟩
def p750:Equiv.Perm (Fin 15):=⟨![2,4,12,3,7,9,10,5,1,11,13,6,14,8,0],![14,8,0,3,1,7,11,4,13,5,6,9,2,10,12],by decide +kernel,by decide +kernel⟩
def p751:Equiv.Perm (Fin 15):=⟨![4,6,7,5,1,2,3,10,11,0,13,12,14,9,8],![9,4,5,6,0,3,1,2,14,13,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p752:Equiv.Perm (Fin 15):=⟨![4,9,1,2,8,3,7,10,11,6,13,12,14,0,5],![13,2,3,5,0,14,9,6,4,1,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p753:Equiv.Perm (Fin 15):=⟨![9,0,2,7,5,3,8,10,11,4,13,12,14,6,1],![1,14,2,5,9,4,13,3,6,0,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p754:Equiv.Perm (Fin 15):=⟨![4,2,1,9,6,3,7,10,11,8,13,12,14,5,0],![14,2,1,5,0,13,4,6,9,3,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p755:Equiv.Perm (Fin 15):=⟨![0,9,7,2,3,5,8,10,11,4,13,12,14,6,1],![0,14,3,4,9,5,13,2,6,1,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p756:Equiv.Perm (Fin 15):=⟨![4,9,2,8,3,1,7,10,11,0,13,12,14,6,5],![9,5,2,4,0,14,13,6,3,1,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p757:Equiv.Perm (Fin 15):=⟨![2,4,9,1,3,6,7,10,11,8,13,12,14,5,0],![14,3,0,4,1,13,5,6,9,2,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p758:Equiv.Perm (Fin 15):=⟨![4,6,1,2,5,7,3,10,11,9,13,12,14,0,8],![13,2,3,6,0,4,1,5,14,9,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p759:Equiv.Perm (Fin 15):=⟨![2,4,6,3,1,9,7,10,11,5,13,12,14,8,0],![14,4,0,3,1,9,2,6,13,5,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p760:Equiv.Perm (Fin 15):=⟨![4,2,3,6,9,1,7,10,11,5,13,12,14,8,0],![14,5,1,2,0,9,3,6,13,4,7,8,11,10,12],by decide +kernel,by decide +kernel⟩
def p761:Equiv.Perm (Fin 15):=⟨![12,6,2,5,3,7,1,10,11,0,13,4,14,9,8],![9,6,2,4,11,3,1,5,14,13,7,8,0,10,12],by decide +kernel,by decide +kernel⟩
def p762:Equiv.Perm (Fin 15):=⟨![12,0,2,3,5,7,8,10,11,4,13,9,14,6,1],![1,14,2,3,9,4,13,5,6,11,7,8,0,10,12],by decide +kernel,by decide +kernel⟩
def p763:Equiv.Perm (Fin 15):=⟨![12,1,2,4,6,3,8,10,11,7,13,9,14,5,0],![14,1,2,5,3,13,4,9,6,11,7,8,0,10,12],by decide +kernel,by decide +kernel⟩
def p764:Equiv.Perm (Fin 15):=⟨![6,12,5,2,3,7,10,1,11,0,13,4,14,9,8],![9,7,3,4,11,2,0,5,14,13,6,8,1,10,12],by decide +kernel,by decide +kernel⟩
def p765:Equiv.Perm (Fin 15):=⟨![0,12,2,3,7,5,10,8,11,4,13,9,14,6,1],![0,14,2,3,9,5,13,4,7,11,6,8,1,10,12],by decide +kernel,by decide +kernel⟩
def p766:Equiv.Perm (Fin 15):=⟨![1,12,4,2,3,6,10,8,11,7,13,9,14,5,0],![14,0,3,4,2,13,5,9,7,11,6,8,1,10,12],by decide +kernel,by decide +kernel⟩
def p767:Equiv.Perm (Fin 15):=⟨![0,1,7,6,2,3,4,5,8,11,9,10,14,12,13],![0,1,4,5,6,7,3,2,8,10,11,9,13,14,12],by decide +kernel,by decide +kernel⟩
def p768:Equiv.Perm (Fin 15):=⟨![5,12,6,0,2,1,3,10,11,13,4,7,14,9,8],![3,5,4,6,10,0,2,11,14,13,7,8,1,9,12],by decide +kernel,by decide +kernel⟩
def p769:Equiv.Perm (Fin 15):=⟨![12,7,1,4,0,2,3,10,11,13,5,6,14,8,9],![4,2,5,6,3,10,11,1,13,14,7,8,0,9,12],by decide +kernel,by decide +kernel⟩
def p770:Equiv.Perm (Fin 15):=⟨![4,1,7,12,0,2,3,10,11,13,5,6,14,8,9],![4,1,5,6,0,10,11,2,13,14,7,8,3,9,12],by decide +kernel,by decide +kernel⟩
def p771:Equiv.Perm (Fin 15):=⟨![0,6,12,5,2,1,3,10,11,13,4,7,14,9,8],![0,5,4,6,10,3,1,11,14,13,7,8,2,9,12],by decide +kernel,by decide +kernel⟩
def p772:Equiv.Perm (Fin 15):=⟨![7,12,4,1,2,0,3,10,11,13,5,6,14,8,9],![5,3,4,6,2,10,11,0,13,14,7,8,1,9,12],by decide +kernel,by decide +kernel⟩
def p773:Equiv.Perm (Fin 15):=⟨![12,5,0,6,1,2,3,10,11,13,4,7,14,9,8],![2,4,5,6,10,1,3,11,14,13,7,8,0,9,12],by decide +kernel,by decide +kernel⟩
def p774:Equiv.Perm (Fin 15):=⟨![6,0,5,12,1,2,3,10,11,13,4,7,14,9,8],![1,4,5,6,10,2,0,11,14,13,7,8,3,9,12],by decide +kernel,by decide +kernel⟩
def p775:Equiv.Perm (Fin 15):=⟨![1,4,12,7,2,0,3,10,11,13,5,6,14,8,9],![5,0,4,6,1,10,11,3,13,14,7,8,2,9,12],by decide +kernel,by decide +kernel⟩
def p776:Equiv.Perm (Fin 15):=⟨![5,12,6,0,1,3,2,10,11,13,7,4,14,8,9],![3,4,6,5,11,0,2,10,13,14,7,8,1,9,12],by decide +kernel,by decide +kernel⟩
def p777:Equiv.Perm (Fin 15):=⟨![12,7,1,4,2,3,0,10,11,13,6,5,14,9,8],![6,2,4,5,3,11,10,1,14,13,7,8,0,9,12],by decide +kernel,by decide +kernel⟩
def p778:Equiv.Perm (Fin 15):=⟨![4,1,7,12,2,3,0,10,11,13,6,5,14,9,8],![6,1,4,5,0,11,10,2,14,13,7,8,3,9,12],by decide +kernel,by decide +kernel⟩
def p779:Equiv.Perm (Fin 15):=⟨![0,6,12,5,1,3,2,10,11,13,7,4,14,8,9],![0,4,6,5,11,3,1,10,13,14,7,8,2,9,12],by decide +kernel,by decide +kernel⟩
def p780:Equiv.Perm (Fin 15):=⟨![9,2,3,12,0,8,1,10,11,13,5,6,14,7,4],![4,6,1,2,14,10,11,13,5,0,7,8,3,9,12],by decide +kernel,by decide +kernel⟩
def p781:Equiv.Perm (Fin 15):=⟨![7,12,4,1,2,3,10,0,11,13,6,5,14,9,8],![7,3,4,5,2,11,10,0,14,13,6,8,1,9,12],by decide +kernel,by decide +kernel⟩
def p782:Equiv.Perm (Fin 15):=⟨![12,5,0,6,1,3,10,2,11,13,7,4,14,8,9],![2,4,7,5,11,1,3,10,13,14,6,8,0,9,12],by decide +kernel,by decide +kernel⟩
def p783:Equiv.Perm (Fin 15):=⟨![6,0,5,12,1,3,10,2,11,13,7,4,14,8,9],![1,4,7,5,11,2,0,10,13,14,6,8,3,9,12],by decide +kernel,by decide +kernel⟩
def p784:Equiv.Perm (Fin 15):=⟨![1,4,12,7,2,3,10,0,11,13,6,5,14,9,8],![7,0,4,5,1,11,10,3,14,13,6,8,2,9,12],by decide +kernel,by decide +kernel⟩
def p785:Equiv.Perm (Fin 15):=⟨![2,9,12,3,8,0,10,1,11,13,5,6,14,7,4],![5,7,0,3,14,10,11,13,4,1,6,8,2,9,12],by decide +kernel,by decide +kernel⟩
def p786:Equiv.Perm (Fin 15):=⟨![6,12,5,0,1,3,10,11,2,13,7,4,14,9,8],![3,4,8,5,11,2,0,10,14,13,6,7,1,9,12],by decide +kernel,by decide +kernel⟩
def p787:Equiv.Perm (Fin 15):=⟨![12,6,0,5,1,3,10,11,2,13,7,4,14,9,8],![2,4,8,5,11,3,1,10,14,13,6,7,0,9,12],by decide +kernel,by decide +kernel⟩
def p788:Equiv.Perm (Fin 15):=⟨![7,1,4,12,2,3,10,11,0,13,6,5,14,8,9],![8,1,4,5,2,11,10,0,13,14,6,7,3,9,12],by decide +kernel,by decide +kernel⟩
def p789:Equiv.Perm (Fin 15):=⟨![1,7,12,4,2,3,10,11,0,13,6,5,14,8,9],![8,0,4,5,3,11,10,1,13,14,6,7,2,9,12],by decide +kernel,by decide +kernel⟩
def p790:Equiv.Perm (Fin 15):=⟨![4,2,3,12,0,7,10,11,1,13,5,6,14,8,9],![4,8,1,2,0,10,11,5,13,14,6,7,3,9,12],by decide +kernel,by decide +kernel⟩
def p791:Equiv.Perm (Fin 15):=⟨![2,3,4,12,1,7,10,11,0,13,6,5,14,8,9],![8,4,0,1,2,11,10,5,13,14,6,7,3,9,12],by decide +kernel,by decide +kernel⟩
def p792:Equiv.Perm (Fin 15):=⟨![2,4,12,3,7,0,10,11,1,13,5,6,14,8,9],![5,8,0,3,1,10,11,4,13,14,6,7,2,9,12],by decide +kernel,by decide +kernel⟩
def p793:Equiv.Perm (Fin 15):=⟨![2,3,12,4,7,1,10,11,0,13,6,5,14,8,9],![8,5,0,1,3,11,10,4,13,14,6,7,2,9,12],by decide +kernel,by decide +kernel⟩
def p794:Equiv.Perm (Fin 15):=⟨![4,2,3,12,7,10,0,11,1,13,9,8,14,6,5],![6,8,1,2,0,14,13,4,11,10,5,7,3,9,12],by decide +kernel,by decide +kernel⟩
def p795:Equiv.Perm (Fin 15):=⟨![2,3,4,12,7,10,1,11,0,13,9,8,14,5,6],![8,6,0,1,2,13,14,4,11,10,5,7,3,9,12],by decide +kernel,by decide +kernel⟩
def p796:Equiv.Perm (Fin 15):=⟨![2,4,12,3,7,10,11,0,1,13,9,8,14,6,5],![7,8,0,3,1,14,13,4,11,10,5,6,2,9,12],by decide +kernel,by decide +kernel⟩
def p797:Equiv.Perm (Fin 15):=⟨![2,3,12,4,7,10,11,1,0,13,9,8,14,5,6],![8,7,0,1,3,13,14,4,11,10,5,6,2,9,12],by decide +kernel,by decide +kernel⟩
def p798:Equiv.Perm (Fin 15):=⟨![4,12,7,1,2,3,10,11,13,0,5,6,14,9,8],![9,3,4,5,0,10,11,2,14,13,6,7,1,8,12],by decide +kernel,by decide +kernel⟩
def p799:Equiv.Perm (Fin 15):=⟨![12,4,1,7,2,3,10,11,13,0,5,6,14,9,8],![9,2,4,5,1,10,11,3,14,13,6,7,0,8,12],by decide +kernel,by decide +kernel⟩
def p800:Equiv.Perm (Fin 15):=⟨![5,0,6,12,1,3,10,11,13,2,4,7,14,8,9],![1,4,9,5,10,0,2,11,13,14,6,7,3,8,12],by decide +kernel,by decide +kernel⟩
def p801:Equiv.Perm (Fin 15):=⟨![0,5,12,6,1,3,10,11,13,2,4,7,14,8,9],![0,4,9,5,10,1,3,11,13,14,6,7,2,8,12],by decide +kernel,by decide +kernel⟩
def p802:Equiv.Perm (Fin 15):=⟨![12,4,2,3,1,7,10,11,13,0,8,9,14,6,5],![9,4,2,3,1,14,13,5,10,11,6,7,0,8,12],by decide +kernel,by decide +kernel⟩
def p803:Equiv.Perm (Fin 15):=⟨![12,2,3,4,0,7,10,11,13,1,8,9,14,5,6],![4,9,1,2,3,13,14,5,10,11,6,7,0,8,12],by decide +kernel,by decide +kernel⟩
def p804:Equiv.Perm (Fin 15):=⟨![4,12,2,3,7,1,10,11,13,0,8,9,14,6,5],![9,5,2,3,0,14,13,4,10,11,6,7,1,8,12],by decide +kernel,by decide +kernel⟩
def p805:Equiv.Perm (Fin 15):=⟨![2,12,4,3,7,0,10,11,13,1,8,9,14,5,6],![5,9,0,3,2,13,14,4,10,11,6,7,1,8,12],by decide +kernel,by decide +kernel⟩
def p806:Equiv.Perm (Fin 15):=⟨![12,4,2,3,7,10,1,11,13,0,5,6,14,9,8],![9,6,2,3,1,10,11,4,14,13,5,7,0,8,12],by decide +kernel,by decide +kernel⟩
def p807:Equiv.Perm (Fin 15):=⟨![12,2,3,4,7,10,0,11,13,1,6,5,14,9,8],![6,9,1,2,3,11,10,4,14,13,5,7,0,8,12],by decide +kernel,by decide +kernel⟩
def p808:Equiv.Perm (Fin 15):=⟨![4,12,2,3,7,10,11,1,13,0,5,6,14,9,8],![9,7,2,3,0,10,11,4,14,13,5,6,1,8,12],by decide +kernel,by decide +kernel⟩
def p809:Equiv.Perm (Fin 15):=⟨![2,12,4,3,7,10,11,0,13,1,6,5,14,9,8],![7,9,0,3,2,11,10,4,14,13,5,6,1,8,12],by decide +kernel,by decide +kernel⟩
def p810:Equiv.Perm (Fin 15):=⟨![5,0,1,7,12,3,8,10,6,11,13,14,4,2,9],![1,2,13,5,12,0,8,3,6,14,7,9,4,10,11],by decide +kernel,by decide +kernel⟩
def p811:Equiv.Perm (Fin 15):=⟨![0,5,7,1,3,12,10,8,6,11,13,14,4,2,9],![0,3,13,4,12,1,8,2,7,14,6,9,5,10,11],by decide +kernel,by decide +kernel⟩
def p812:Equiv.Perm (Fin 15):=⟨![5,7,0,1,4,6,3,10,11,8,13,14,12,2,9],![2,3,13,6,4,0,5,1,9,14,7,8,12,10,11],by decide +kernel,by decide +kernel⟩
def p813:Equiv.Perm (Fin 15):=⟨![12,5,2,3,0,7,6,10,11,4,13,14,9,8,1],![4,14,2,3,9,1,6,5,13,12,7,8,0,10,11],by decide +kernel,by decide +kernel⟩
def p814:Equiv.Perm (Fin 15):=⟨![12,2,3,5,4,7,9,10,11,0,13,14,6,1,8],![9,13,1,2,4,3,12,5,14,6,7,8,0,10,11],by decide +kernel,by decide +kernel⟩
def p815:Equiv.Perm (Fin 15):=⟨![5,12,2,3,7,0,10,6,11,4,13,14,9,8,1],![5,14,2,3,9,0,7,4,13,12,6,8,1,10,11],by decide +kernel,by decide +kernel⟩
def p816:Equiv.Perm (Fin 15):=⟨![2,12,5,3,7,4,10,9,11,0,13,14,6,1,8],![9,13,0,3,5,2,12,4,14,7,6,8,1,10,11],by decide +kernel,by decide +kernel⟩
def p817:Equiv.Perm (Fin 15):=⟨![5,7,0,1,3,10,4,6,11,12,13,14,8,9,2],![2,3,14,4,6,0,7,1,12,13,5,8,9,10,11],by decide +kernel,by decide +kernel⟩
def p818:Equiv.Perm (Fin 15):=⟨![4,6,7,5,1,2,3,10,11,13,12,14,0,8,9],![12,4,5,6,0,3,1,2,13,14,7,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p819:Equiv.Perm (Fin 15):=⟨![12,6,2,5,1,3,7,10,11,13,4,14,0,8,9],![12,4,2,5,10,3,1,6,13,14,7,8,0,9,11],by decide +kernel,by decide +kernel⟩
def p820:Equiv.Perm (Fin 15):=⟨![6,12,5,2,3,1,7,10,11,13,4,14,0,8,9],![12,5,3,4,10,2,0,6,13,14,7,8,1,9,11],by decide +kernel,by decide +kernel⟩
def p821:Equiv.Perm (Fin 15):=⟨![4,9,1,2,3,7,8,10,11,13,12,14,6,5,0],![14,2,3,4,0,13,12,5,6,1,7,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p822:Equiv.Perm (Fin 15):=⟨![9,0,2,7,3,8,5,10,11,13,12,14,4,1,6],![1,13,2,4,12,6,14,3,5,0,7,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p823:Equiv.Perm (Fin 15):=⟨![4,2,1,9,3,7,6,10,11,13,12,14,8,0,5],![13,2,1,4,0,14,6,5,12,3,7,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p824:Equiv.Perm (Fin 15):=⟨![12,6,2,3,1,7,5,10,11,13,4,14,9,8,0],![14,4,2,3,10,6,1,5,13,12,7,8,0,9,11],by decide +kernel,by decide +kernel⟩
def p825:Equiv.Perm (Fin 15):=⟨![12,1,2,4,8,3,6,10,11,13,9,14,7,0,5],![13,1,2,5,3,14,6,12,4,10,7,8,0,9,11],by decide +kernel,by decide +kernel⟩
def p826:Equiv.Perm (Fin 15):=⟨![0,9,7,2,3,8,10,5,11,13,12,14,4,1,6],![0,13,3,4,12,7,14,2,5,1,6,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p827:Equiv.Perm (Fin 15):=⟨![4,9,2,8,3,7,10,1,11,13,12,14,0,5,6],![12,7,2,4,0,13,14,5,3,1,6,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p828:Equiv.Perm (Fin 15):=⟨![2,4,9,1,3,7,10,6,11,13,12,14,8,0,5],![13,3,0,4,1,14,7,5,12,2,6,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p829:Equiv.Perm (Fin 15):=⟨![6,12,2,3,7,1,10,5,11,13,4,14,9,8,0],![14,5,2,3,10,7,0,4,13,12,6,8,1,9,11],by decide +kernel,by decide +kernel⟩
def p830:Equiv.Perm (Fin 15):=⟨![1,12,4,2,3,8,10,6,11,13,9,14,7,0,5],![13,0,3,4,2,14,7,12,5,10,6,8,1,9,11],by decide +kernel,by decide +kernel⟩
def p831:Equiv.Perm (Fin 15):=⟨![4,6,1,2,3,10,5,7,11,13,12,14,9,8,0],![14,2,3,4,0,6,1,7,13,12,5,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p832:Equiv.Perm (Fin 15):=⟨![2,4,6,3,7,10,1,9,11,13,12,14,5,0,8],![13,6,0,3,1,12,2,4,14,7,5,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p833:Equiv.Perm (Fin 15):=⟨![4,2,3,6,7,10,9,1,11,13,12,14,5,0,8],![13,7,1,2,0,12,3,4,14,6,5,8,10,9,11],by decide +kernel,by decide +kernel⟩
def p834:Equiv.Perm (Fin 15):=⟨![6,4,5,2,3,7,10,11,1,13,12,14,0,8,9],![12,8,3,4,1,2,0,5,13,14,6,7,10,9,11],by decide +kernel,by decide +kernel⟩
def p835:Equiv.Perm (Fin 15):=⟨![4,6,2,5,3,7,10,11,1,13,12,14,0,8,9],![12,8,2,4,0,3,1,5,13,14,6,7,10,9,11],by decide +kernel,by decide +kernel⟩
def p836:Equiv.Perm (Fin 15):=⟨![5,2,6,4,3,7,10,11,0,13,12,14,1,8,9],![8,12,1,4,3,0,2,5,13,14,6,7,10,9,11],by decide +kernel,by decide +kernel⟩
def p837:Equiv.Perm (Fin 15):=⟨![2,5,4,6,3,7,10,11,0,13,12,14,1,8,9],![8,12,0,4,2,1,3,5,13,14,6,7,10,9,11],by decide +kernel,by decide +kernel⟩
def p838:Equiv.Perm (Fin 15):=⟨![5,0,1,7,9,3,10,11,6,13,8,14,4,2,12],![1,2,13,5,12,0,8,3,10,4,6,7,14,9,11],by decide +kernel,by decide +kernel⟩
def p839:Equiv.Perm (Fin 15):=⟨![0,5,7,1,3,9,10,11,6,13,8,14,4,2,12],![0,3,13,4,12,1,8,2,10,5,6,7,14,9,11],by decide +kernel,by decide +kernel⟩
def p840:Equiv.Perm (Fin 15):=⟨![4,6,2,3,7,10,5,11,1,13,12,14,9,8,0],![14,8,2,3,0,6,1,4,13,12,5,7,10,9,11],by decide +kernel,by decide +kernel⟩
def p841:Equiv.Perm (Fin 15):=⟨![4,1,2,6,3,10,9,11,7,13,12,14,5,0,8],![13,1,2,4,0,12,3,8,14,6,5,7,10,9,11],by decide +kernel,by decide +kernel⟩
def p842:Equiv.Perm (Fin 15):=⟨![2,3,6,4,7,10,5,11,9,13,12,14,1,8,0],![14,12,0,1,3,6,2,4,13,8,5,7,10,9,11],by decide +kernel,by decide +kernel⟩
def p843:Equiv.Perm (Fin 15):=⟨![5,0,1,3,9,10,7,11,6,13,8,14,12,2,4],![1,2,13,3,14,0,8,6,10,4,5,7,12,9,11],by decide +kernel,by decide +kernel⟩
def p844:Equiv.Perm (Fin 15):=⟨![0,1,3,5,9,10,7,11,12,13,8,14,6,2,4],![0,1,13,2,14,3,12,6,10,4,5,7,8,9,11],by decide +kernel,by decide +kernel⟩
def p845:Equiv.Perm (Fin 15):=⟨![6,4,2,3,7,10,11,5,1,13,12,14,9,8,0],![14,8,2,3,1,7,0,4,13,12,5,6,10,9,11],by decide +kernel,by decide +kernel⟩
def p846:Equiv.Perm (Fin 15):=⟨![1,4,6,2,3,10,11,9,7,13,12,14,5,0,8],![13,0,3,4,1,12,2,8,14,7,5,6,10,9,11],by decide +kernel,by decide +kernel⟩
def p847:Equiv.Perm (Fin 15):=⟨![2,3,4,6,7,10,11,5,9,13,12,14,1,8,0],![14,12,0,1,2,7,3,4,13,8,5,6,10,9,11],by decide +kernel,by decide +kernel⟩
def p848:Equiv.Perm (Fin 15):=⟨![0,5,1,3,10,9,11,7,6,13,8,14,12,2,4],![0,2,13,3,14,1,8,7,10,5,4,6,12,9,11],by decide +kernel,by decide +kernel⟩
def p849:Equiv.Perm (Fin 15):=⟨![0,1,5,3,10,9,11,7,12,13,8,14,6,2,4],![0,1,13,3,14,2,12,7,10,5,4,6,8,9,11],by decide +kernel,by decide +kernel⟩
def p850:Equiv.Perm (Fin 15):=⟨![5,2,3,7,10,11,4,6,0,13,12,14,9,8,1],![8,14,1,2,6,0,7,3,13,12,4,5,10,9,11],by decide +kernel,by decide +kernel⟩
def p851:Equiv.Perm (Fin 15):=⟨![2,5,3,7,10,11,6,4,0,13,12,14,9,8,1],![8,14,0,2,7,1,6,3,13,12,4,5,10,9,11],by decide +kernel,by decide +kernel⟩
def p852:Equiv.Perm (Fin 15):=⟨![2,3,5,7,10,11,6,4,9,13,12,14,0,8,1],![12,14,0,1,7,2,6,3,13,8,4,5,10,9,11],by decide +kernel,by decide +kernel⟩
def p853:Equiv.Perm (Fin 15):=⟨![2,3,7,5,10,11,4,6,9,13,12,14,0,8,1],![12,14,0,1,6,3,7,2,13,8,4,5,10,9,11],by decide +kernel,by decide +kernel⟩
def p854:Equiv.Perm (Fin 15):=⟨![4,12,1,2,3,7,10,11,13,8,9,14,6,5,0],![14,2,3,4,0,13,12,5,9,10,6,7,1,8,11],by decide +kernel,by decide +kernel⟩
def p855:Equiv.Perm (Fin 15):=⟨![12,4,2,1,3,7,10,11,13,8,9,14,6,5,0],![14,3,2,4,1,13,12,5,9,10,6,7,0,8,11],by decide +kernel,by decide +kernel⟩
def p856:Equiv.Perm (Fin 15):=⟨![12,4,2,3,1,7,10,11,13,5,6,14,9,8,0],![14,4,2,3,1,9,10,5,13,12,6,7,0,8,11],by decide +kernel,by decide +kernel⟩
def p857:Equiv.Perm (Fin 15):=⟨![4,12,2,3,7,1,10,11,13,5,6,14,9,8,0],![14,5,2,3,0,9,10,4,13,12,6,7,1,8,11],by decide +kernel,by decide +kernel⟩
def p858:Equiv.Perm (Fin 15):=⟨![12,4,1,2,3,10,7,11,13,5,6,14,9,8,0],![14,2,3,4,1,9,10,6,13,12,5,7,0,8,11],by decide +kernel,by decide +kernel⟩
def p859:Equiv.Perm (Fin 15):=⟨![12,2,3,0,7,10,4,11,13,8,9,14,5,6,1],![3,14,1,2,6,12,13,4,9,10,5,7,0,8,11],by decide +kernel,by decide +kernel⟩
def p860:Equiv.Perm (Fin 15):=⟨![12,2,3,7,0,10,4,11,13,6,5,14,9,8,1],![4,14,1,2,6,10,9,3,13,12,5,7,0,8,11],by decide +kernel,by decide +kernel⟩
def p861:Equiv.Perm (Fin 15):=⟨![4,12,1,2,3,10,11,7,13,5,6,14,9,8,0],![14,2,3,4,0,9,10,7,13,12,5,6,1,8,11],by decide +kernel,by decide +kernel⟩
def p862:Equiv.Perm (Fin 15):=⟨![2,12,0,3,7,10,11,4,13,8,9,14,5,6,1],![2,14,0,3,7,12,13,4,9,10,5,6,1,8,11],by decide +kernel,by decide +kernel⟩
def p863:Equiv.Perm (Fin 15):=⟨![2,12,3,7,10,0,11,4,13,6,5,14,9,8,1],![5,14,0,2,7,10,9,3,13,12,4,6,1,8,11],by decide +kernel,by decide +kernel⟩
def p864:Equiv.Perm (Fin 15):=⟨![5,0,1,3,10,11,12,6,13,4,7,14,8,9,2],![1,2,14,3,9,0,7,10,12,13,4,5,6,8,11],by decide +kernel,by decide +kernel⟩
def p865:Equiv.Perm (Fin 15):=⟨![0,5,1,3,10,11,6,12,13,4,7,14,8,9,2],![0,2,14,3,9,1,6,10,12,13,4,5,7,8,11],by decide +kernel,by decide +kernel⟩
def p866:Equiv.Perm (Fin 15):=⟨![5,7,6,4,0,1,3,10,11,13,14,12,2,9,8],![4,5,12,6,3,0,2,1,14,13,7,8,11,9,10],by decide +kernel,by decide +kernel⟩
def p867:Equiv.Perm (Fin 15):=⟨![12,5,2,6,0,3,7,10,11,13,14,4,1,8,9],![4,12,2,5,11,1,3,6,13,14,7,8,0,9,10],by decide +kernel,by decide +kernel⟩
def p868:Equiv.Perm (Fin 15):=⟨![5,12,6,2,3,0,7,10,11,13,14,4,1,8,9],![5,12,3,4,11,0,2,6,13,14,7,8,1,9,10],by decide +kernel,by decide +kernel⟩
def p869:Equiv.Perm (Fin 15):=⟨![5,7,0,1,4,6,3,10,11,13,14,8,9,2,12],![2,3,13,6,4,0,5,1,11,12,7,8,14,9,10],by decide +kernel,by decide +kernel⟩
def p870:Equiv.Perm (Fin 15):=⟨![12,2,3,4,9,7,5,10,11,13,14,6,1,8,0],![14,12,1,2,3,6,11,5,13,4,7,8,0,9,10],by decide +kernel,by decide +kernel⟩
def p871:Equiv.Perm (Fin 15):=⟨![2,12,4,3,7,9,10,5,11,13,14,6,1,8,0],![14,12,0,3,2,7,11,4,13,5,6,8,1,9,10],by decide +kernel,by decide +kernel⟩
def p872:Equiv.Perm (Fin 15):=⟨![4,12,1,2,3,7,10,11,13,6,14,9,8,0,5],![13,2,3,4,0,14,9,5,12,11,6,7,1,8,10],by decide +kernel,by decide +kernel⟩
def p873:Equiv.Perm (Fin 15):=⟨![12,4,2,1,3,7,10,11,13,6,14,9,8,0,5],![13,3,2,4,1,14,9,5,12,11,6,7,0,8,10],by decide +kernel,by decide +kernel⟩
def p874:Equiv.Perm (Fin 15):=⟨![12,4,1,2,7,3,10,11,13,6,14,9,8,0,5],![13,2,3,5,1,14,9,4,12,11,6,7,0,8,10],by decide +kernel,by decide +kernel⟩
def p875:Equiv.Perm (Fin 15):=⟨![12,2,3,0,4,7,10,11,13,5,14,9,8,1,6],![3,13,1,2,4,9,14,5,12,11,6,7,0,8,10],by decide +kernel,by decide +kernel⟩
def p876:Equiv.Perm (Fin 15):=⟨![2,12,0,3,7,4,10,11,13,5,14,9,8,1,6],![2,13,0,3,5,9,14,4,12,11,6,7,1,8,10],by decide +kernel,by decide +kernel⟩
def p877:Equiv.Perm (Fin 15):=⟨![5,0,1,3,12,6,10,11,13,7,14,8,9,2,4],![1,2,13,3,14,0,5,9,11,12,6,7,4,8,10],by decide +kernel,by decide +kernel⟩
def p878:Equiv.Perm (Fin 15):=⟨![0,5,1,3,6,12,10,11,13,7,14,8,9,2,4],![0,2,13,3,14,1,4,9,11,12,6,7,5,8,10],by decide +kernel,by decide +kernel⟩
def p879:Equiv.Perm (Fin 15):=⟨![12,4,2,3,7,10,1,11,13,9,14,6,5,0,8],![13,6,2,3,1,12,11,4,14,9,5,7,0,8,10],by decide +kernel,by decide +kernel⟩
def p880:Equiv.Perm (Fin 15):=⟨![12,2,3,7,4,10,0,11,13,9,14,5,6,1,8],![6,13,1,2,4,11,12,3,14,9,5,7,0,8,10],by decide +kernel,by decide +kernel⟩
def p881:Equiv.Perm (Fin 15):=⟨![4,12,2,3,7,10,11,1,13,9,14,6,5,0,8],![13,7,2,3,0,12,11,4,14,9,5,6,1,8,10],by decide +kernel,by decide +kernel⟩
def p882:Equiv.Perm (Fin 15):=⟨![2,12,3,7,10,4,11,0,13,9,14,5,6,1,8],![7,13,0,2,5,11,12,3,14,9,4,6,1,8,10],by decide +kernel,by decide +kernel⟩
def p883:Equiv.Perm (Fin 15):=⟨![4,12,7,1,2,3,10,11,13,14,6,5,0,8,9],![12,3,4,5,0,11,10,2,13,14,6,7,1,8,9],by decide +kernel,by decide +kernel⟩
def p884:Equiv.Perm (Fin 15):=⟨![12,4,1,7,2,3,10,11,13,14,6,5,0,8,9],![12,2,4,5,1,11,10,3,13,14,6,7,0,8,9],by decide +kernel,by decide +kernel⟩
def p885:Equiv.Perm (Fin 15):=⟨![5,0,6,12,1,3,10,11,13,14,7,4,2,9,8],![1,4,12,5,11,0,2,10,14,13,6,7,3,8,9],by decide +kernel,by decide +kernel⟩
def p886:Equiv.Perm (Fin 15):=⟨![0,5,12,6,1,3,10,11,13,14,7,4,2,9,8],![0,4,12,5,11,1,3,10,14,13,6,7,2,8,9],by decide +kernel,by decide +kernel⟩
def p887:Equiv.Perm (Fin 15):=⟨![12,4,2,3,1,7,10,11,13,14,6,5,0,8,9],![12,4,2,3,1,11,10,5,13,14,6,7,0,8,9],by decide +kernel,by decide +kernel⟩
def p888:Equiv.Perm (Fin 15):=⟨![12,2,3,4,0,7,10,11,13,14,5,6,1,8,9],![4,12,1,2,3,10,11,5,13,14,6,7,0,8,9],by decide +kernel,by decide +kernel⟩
def p889:Equiv.Perm (Fin 15):=⟨![4,12,2,3,7,1,10,11,13,14,6,5,0,8,9],![12,5,2,3,0,11,10,4,13,14,6,7,1,8,9],by decide +kernel,by decide +kernel⟩
def p890:Equiv.Perm (Fin 15):=⟨![2,12,4,3,7,0,10,11,13,14,5,6,1,8,9],![5,12,0,3,2,10,11,4,13,14,6,7,1,8,9],by decide +kernel,by decide +kernel⟩
def p891:Equiv.Perm (Fin 15):=⟨![12,4,2,3,7,10,1,11,13,14,9,8,0,5,6],![12,6,2,3,1,13,14,4,11,10,5,7,0,8,9],by decide +kernel,by decide +kernel⟩
def p892:Equiv.Perm (Fin 15):=⟨![12,2,3,4,7,10,0,11,13,14,9,8,1,6,5],![6,12,1,2,3,14,13,4,11,10,5,7,0,8,9],by decide +kernel,by decide +kernel⟩
def p893:Equiv.Perm (Fin 15):=⟨![4,12,2,3,7,10,11,1,13,14,9,8,0,5,6],![12,7,2,3,0,13,14,4,11,10,5,6,1,8,9],by decide +kernel,by decide +kernel⟩
def p894:Equiv.Perm (Fin 15):=⟨![2,12,4,3,7,10,11,0,13,14,9,8,1,6,5],![7,12,0,3,2,14,13,4,11,10,5,6,1,8,9],by decide +kernel,by decide +kernel⟩
def p895:Equiv.Perm (Fin 15):=⟨![9,12,2,3,8,10,11,13,14,0,7,4,1,6,5],![9,12,2,3,11,14,13,10,4,0,5,6,1,7,8],by decide +kernel,by decide +kernel⟩
def p896:Equiv.Perm (Fin 15):=⟨![0,1,2,3,6,5,4,7,8,9,10,11,12,13,14],![0,1,2,3,6,5,4,7,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p897:Equiv.Perm (Fin 15):=⟨![0,1,2,3,6,5,8,7,4,9,10,11,12,13,14],![0,1,2,3,8,5,4,7,6,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p898:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,6,7,8,9,1,11,12,13,14],![0,10,2,3,4,5,6,7,8,9,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p899:Equiv.Perm (Fin 15):=⟨![0,1,2,12,4,5,6,7,8,9,10,11,3,13,14],![0,1,2,12,4,5,6,7,8,9,10,11,3,13,14],by decide +kernel,by decide +kernel⟩
def p900:Equiv.Perm (Fin 15):=⟨![3,1,2,0,4,5,6,7,8,9,10,11,12,13,14],![3,1,2,0,4,5,6,7,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p901:Equiv.Perm (Fin 15):=⟨![3,1,2,12,4,5,6,7,8,9,10,11,0,13,14],![12,1,2,0,4,5,6,7,8,9,10,11,3,13,14],by decide +kernel,by decide +kernel⟩
def p902:Equiv.Perm (Fin 15):=⟨![3,1,2,0,6,5,4,7,8,9,10,11,12,13,14],![3,1,2,0,6,5,4,7,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p903:Equiv.Perm (Fin 15):=⟨![3,1,2,0,6,5,8,7,4,9,10,11,12,13,14],![3,1,2,0,8,5,4,7,6,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p904:Equiv.Perm (Fin 15):=⟨![3,10,2,0,4,5,6,7,8,9,1,11,12,13,14],![3,10,2,0,4,5,6,7,8,9,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p905:Equiv.Perm (Fin 15):=⟨![12,1,2,0,4,5,6,7,8,9,10,11,3,13,14],![3,1,2,12,4,5,6,7,8,9,10,11,0,13,14],by decide +kernel,by decide +kernel⟩
def p906:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,8,7,6,9,10,11,12,13,14],![0,1,2,3,4,5,8,7,6,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p907:Equiv.Perm (Fin 15):=⟨![0,1,2,3,8,5,4,7,6,9,10,11,12,13,14],![0,1,2,3,6,5,8,7,4,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p908:Equiv.Perm (Fin 15):=⟨![3,1,2,12,6,5,4,7,8,9,10,11,0,13,14],![12,1,2,0,6,5,4,7,8,9,10,11,3,13,14],by decide +kernel,by decide +kernel⟩
def p909:Equiv.Perm (Fin 15):=⟨![3,1,2,12,6,5,8,7,4,9,10,11,0,13,14],![12,1,2,0,8,5,4,7,6,9,10,11,3,13,14],by decide +kernel,by decide +kernel⟩
def p910:Equiv.Perm (Fin 15):=⟨![3,10,2,12,4,5,6,7,8,9,1,11,0,13,14],![12,10,2,0,4,5,6,7,8,9,1,11,3,13,14],by decide +kernel,by decide +kernel⟩
def p911:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,12,10,11,9,13,14],![0,1,2,3,4,5,6,7,8,12,10,11,9,13,14],by decide +kernel,by decide +kernel⟩
def p912:Equiv.Perm (Fin 15):=⟨![1,0,2,3,5,4,7,6,8,12,10,11,9,13,14],![1,0,2,3,5,4,7,6,8,12,10,11,9,13,14],by decide +kernel,by decide +kernel⟩
def p913:Equiv.Perm (Fin 15):=⟨![4,5,2,3,0,1,6,7,8,9,10,11,12,13,14],![4,5,2,3,0,1,6,7,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p914:Equiv.Perm (Fin 15):=⟨![6,7,2,3,0,1,4,5,8,9,10,11,12,13,14],![4,5,2,3,6,7,0,1,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p915:Equiv.Perm (Fin 15):=⟨![4,5,2,3,0,1,6,7,8,12,10,11,9,13,14],![4,5,2,3,0,1,6,7,8,12,10,11,9,13,14],by decide +kernel,by decide +kernel⟩
def p916:Equiv.Perm (Fin 15):=⟨![7,6,2,3,1,0,5,4,8,9,10,11,12,13,14],![5,4,2,3,7,6,1,0,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p917:Equiv.Perm (Fin 15):=⟨![5,4,2,3,1,0,7,6,8,9,10,11,12,13,14],![5,4,2,3,1,0,7,6,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p918:Equiv.Perm (Fin 15):=⟨![5,4,2,3,1,0,7,6,8,12,10,11,9,13,14],![5,4,2,3,1,0,7,6,8,12,10,11,9,13,14],by decide +kernel,by decide +kernel⟩
def p919:Equiv.Perm (Fin 15):=⟨![4,5,2,3,6,7,0,1,8,9,10,11,12,13,14],![6,7,2,3,0,1,4,5,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p920:Equiv.Perm (Fin 15):=⟨![4,5,2,3,6,7,0,1,8,12,10,11,9,13,14],![6,7,2,3,0,1,4,5,8,12,10,11,9,13,14],by decide +kernel,by decide +kernel⟩
def p921:Equiv.Perm (Fin 15):=⟨![5,4,2,3,7,6,1,0,8,9,10,11,12,13,14],![7,6,2,3,1,0,5,4,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p922:Equiv.Perm (Fin 15):=⟨![5,4,2,3,7,6,1,0,8,12,10,11,9,13,14],![7,6,2,3,1,0,5,4,8,12,10,11,9,13,14],by decide +kernel,by decide +kernel⟩
def p923:Equiv.Perm (Fin 15):=⟨![0,1,2,3,9,5,6,8,7,4,10,11,12,13,14],![0,1,2,3,9,5,6,8,7,4,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p924:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,8,9,7,5,6,10,11,12,13,14],![0,1,2,3,4,8,9,7,5,6,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p925:Equiv.Perm (Fin 15):=⟨![0,1,2,3,9,7,4,8,5,6,10,11,12,13,14],![0,1,2,3,6,8,9,5,7,4,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p926:Equiv.Perm (Fin 15):=⟨![0,1,2,3,6,8,9,5,7,4,10,11,12,13,14],![0,1,2,3,9,7,4,8,5,6,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p927:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,10,9,11,12,13,14],![0,1,2,3,4,5,6,7,8,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p928:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,12,13,11,9,10,14],![0,1,2,3,4,5,6,7,8,12,13,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p929:Equiv.Perm (Fin 15):=⟨![0,9,2,3,4,5,10,7,8,1,6,11,12,13,14],![0,9,2,3,4,5,10,7,8,1,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p930:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,12,13,11,10,9,14],![0,1,2,3,4,5,6,7,8,13,12,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p931:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,9,10,11,13,12,14],![0,1,2,3,4,5,6,7,8,9,10,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p932:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,10,9,11,13,12,14],![0,1,2,3,4,5,6,7,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p933:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,9,7,8,1,6,11,12,13,14],![0,9,2,3,4,5,10,7,8,6,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p934:Equiv.Perm (Fin 15):=⟨![0,9,2,3,4,5,10,7,8,12,13,11,1,6,14],![0,12,2,3,4,5,13,7,8,1,6,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p935:Equiv.Perm (Fin 15):=⟨![0,6,2,3,4,5,1,7,8,9,10,11,12,13,14],![0,6,2,3,4,5,1,7,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p936:Equiv.Perm (Fin 15):=⟨![0,6,2,3,4,5,1,7,8,10,9,11,12,13,14],![0,6,2,3,4,5,1,7,8,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p937:Equiv.Perm (Fin 15):=⟨![0,6,2,3,4,5,1,7,8,9,10,11,13,12,14],![0,6,2,3,4,5,1,7,8,9,10,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p938:Equiv.Perm (Fin 15):=⟨![0,6,2,3,4,5,1,7,8,10,9,11,13,12,14],![0,6,2,3,4,5,1,7,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p939:Equiv.Perm (Fin 15):=⟨![0,12,2,3,4,5,13,7,8,1,6,11,9,10,14],![0,9,2,3,4,5,10,7,8,12,13,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p940:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,9,7,8,12,13,11,1,6,14],![0,12,2,3,4,5,13,7,8,6,1,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p941:Equiv.Perm (Fin 15):=⟨![1,0,2,3,4,5,7,6,8,9,10,11,12,13,14],![1,0,2,3,4,5,7,6,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p942:Equiv.Perm (Fin 15):=⟨![0,12,2,3,4,5,13,7,8,1,6,11,10,9,14],![0,9,2,3,4,5,10,7,8,13,12,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p943:Equiv.Perm (Fin 15):=⟨![1,0,2,3,4,5,7,6,8,10,9,11,12,13,14],![1,0,2,3,4,5,7,6,8,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p944:Equiv.Perm (Fin 15):=⟨![0,12,2,3,4,5,13,7,8,9,10,11,1,6,14],![0,12,2,3,4,5,13,7,8,9,10,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p945:Equiv.Perm (Fin 15):=⟨![1,0,2,3,4,5,7,6,8,12,13,11,9,10,14],![1,0,2,3,4,5,7,6,8,12,13,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p946:Equiv.Perm (Fin 15):=⟨![0,12,2,3,4,5,13,7,8,10,9,11,1,6,14],![0,12,2,3,4,5,13,7,8,10,9,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p947:Equiv.Perm (Fin 15):=⟨![0,9,2,3,4,5,10,7,8,6,1,11,12,13,14],![0,10,2,3,4,5,9,7,8,1,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p948:Equiv.Perm (Fin 15):=⟨![1,0,2,3,4,5,7,6,8,12,13,11,10,9,14],![1,0,2,3,4,5,7,6,8,13,12,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p949:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,13,12,11,9,10,14],![0,1,2,3,4,5,6,7,8,12,13,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p950:Equiv.Perm (Fin 15):=⟨![0,1,2,3,4,5,6,7,8,13,12,11,10,9,14],![0,1,2,3,4,5,6,7,8,13,12,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p951:Equiv.Perm (Fin 15):=⟨![0,9,2,3,4,5,10,7,8,12,13,11,6,1,14],![0,13,2,3,4,5,12,7,8,1,6,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p952:Equiv.Perm (Fin 15):=⟨![1,9,2,3,4,5,10,6,8,0,7,11,12,13,14],![9,0,2,3,4,5,7,10,8,1,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p953:Equiv.Perm (Fin 15):=⟨![1,9,2,3,4,5,10,6,8,7,0,11,12,13,14],![10,0,2,3,4,5,7,9,8,1,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p954:Equiv.Perm (Fin 15):=⟨![0,9,2,3,4,5,10,7,8,1,6,11,13,12,14],![0,9,2,3,4,5,10,7,8,1,6,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p955:Equiv.Perm (Fin 15):=⟨![0,9,2,3,4,5,10,7,8,6,1,11,13,12,14],![0,10,2,3,4,5,9,7,8,1,6,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p956:Equiv.Perm (Fin 15):=⟨![0,9,2,3,4,5,10,7,8,13,12,11,1,6,14],![0,12,2,3,4,5,13,7,8,1,6,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p957:Equiv.Perm (Fin 15):=⟨![0,9,2,3,4,5,10,7,8,13,12,11,6,1,14],![0,13,2,3,4,5,12,7,8,1,6,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p958:Equiv.Perm (Fin 15):=⟨![9,0,2,3,4,5,7,10,8,1,6,11,12,13,14],![1,9,2,3,4,5,10,6,8,0,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p959:Equiv.Perm (Fin 15):=⟨![1,9,2,3,4,5,10,6,8,12,13,11,0,7,14],![12,0,2,3,4,5,7,13,8,1,6,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p960:Equiv.Perm (Fin 15):=⟨![1,9,2,3,4,5,10,6,8,12,13,11,7,0,14],![13,0,2,3,4,5,7,12,8,1,6,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p961:Equiv.Perm (Fin 15):=⟨![1,0,2,3,4,5,7,6,8,9,10,11,13,12,14],![1,0,2,3,4,5,7,6,8,9,10,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p962:Equiv.Perm (Fin 15):=⟨![1,0,2,3,4,5,7,6,8,10,9,11,13,12,14],![1,0,2,3,4,5,7,6,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p963:Equiv.Perm (Fin 15):=⟨![9,0,2,3,4,5,7,10,8,12,13,11,1,6,14],![1,12,2,3,4,5,13,6,8,0,7,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p964:Equiv.Perm (Fin 15):=⟨![9,1,2,3,4,5,6,10,8,0,7,11,12,13,14],![9,1,2,3,4,5,6,10,8,0,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p965:Equiv.Perm (Fin 15):=⟨![1,0,2,3,4,5,7,6,8,13,12,11,9,10,14],![1,0,2,3,4,5,7,6,8,12,13,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p966:Equiv.Perm (Fin 15):=⟨![9,1,2,3,4,5,6,10,8,7,0,11,12,13,14],![10,1,2,3,4,5,6,9,8,0,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p967:Equiv.Perm (Fin 15):=⟨![1,0,2,3,4,5,7,6,8,13,12,11,10,9,14],![1,0,2,3,4,5,7,6,8,13,12,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p968:Equiv.Perm (Fin 15):=⟨![9,0,2,3,4,5,7,10,8,6,1,11,12,13,14],![1,10,2,3,4,5,9,6,8,0,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p969:Equiv.Perm (Fin 15):=⟨![9,0,2,3,4,5,7,10,8,1,6,11,13,12,14],![1,9,2,3,4,5,10,6,8,0,7,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p970:Equiv.Perm (Fin 15):=⟨![9,0,2,3,4,5,7,10,8,6,1,11,13,12,14],![1,10,2,3,4,5,9,6,8,0,7,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p971:Equiv.Perm (Fin 15):=⟨![9,0,2,3,4,5,7,10,8,12,13,11,6,1,14],![1,13,2,3,4,5,12,6,8,0,7,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p972:Equiv.Perm (Fin 15):=⟨![9,0,2,3,4,5,7,10,8,13,12,11,1,6,14],![1,12,2,3,4,5,13,6,8,0,7,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p973:Equiv.Perm (Fin 15):=⟨![9,0,2,3,4,5,7,10,8,13,12,11,6,1,14],![1,13,2,3,4,5,12,6,8,0,7,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p974:Equiv.Perm (Fin 15):=⟨![9,1,2,3,4,5,6,10,8,12,13,11,0,7,14],![12,1,2,3,4,5,6,13,8,0,7,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p975:Equiv.Perm (Fin 15):=⟨![9,1,2,3,4,5,6,10,8,12,13,11,7,0,14],![13,1,2,3,4,5,6,12,8,0,7,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p976:Equiv.Perm (Fin 15):=⟨![10,0,2,3,4,5,7,9,8,1,6,11,12,13,14],![1,9,2,3,4,5,10,6,8,7,0,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p977:Equiv.Perm (Fin 15):=⟨![6,0,2,3,4,5,7,1,8,9,10,11,12,13,14],![1,7,2,3,4,5,0,6,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p978:Equiv.Perm (Fin 15):=⟨![6,0,2,3,4,5,7,1,8,10,9,11,12,13,14],![1,7,2,3,4,5,0,6,8,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p979:Equiv.Perm (Fin 15):=⟨![6,0,2,3,4,5,7,1,8,9,10,11,13,12,14],![1,7,2,3,4,5,0,6,8,9,10,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p980:Equiv.Perm (Fin 15):=⟨![6,0,2,3,4,5,7,1,8,10,9,11,13,12,14],![1,7,2,3,4,5,0,6,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p981:Equiv.Perm (Fin 15):=⟨![12,0,2,3,4,5,7,13,8,1,6,11,9,10,14],![1,9,2,3,4,5,10,6,8,12,13,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p982:Equiv.Perm (Fin 15):=⟨![12,0,2,3,4,5,7,13,8,1,6,11,10,9,14],![1,9,2,3,4,5,10,6,8,13,12,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p983:Equiv.Perm (Fin 15):=⟨![10,0,2,3,4,5,7,9,8,12,13,11,1,6,14],![1,12,2,3,4,5,13,6,8,7,0,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p984:Equiv.Perm (Fin 15):=⟨![12,0,2,3,4,5,7,13,8,9,10,11,1,6,14],![1,12,2,3,4,5,13,6,8,9,10,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p985:Equiv.Perm (Fin 15):=⟨![12,0,2,3,4,5,7,13,8,10,9,11,1,6,14],![1,12,2,3,4,5,13,6,8,10,9,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p986:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,5,0,6,8,9,10,11,12,13,14],![6,0,2,3,4,5,7,1,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p987:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,5,0,6,8,10,9,11,12,13,14],![6,0,2,3,4,5,7,1,8,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p988:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,5,0,6,8,12,13,11,9,10,14],![6,0,2,3,4,5,7,1,8,12,13,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p989:Equiv.Perm (Fin 15):=⟨![0,6,2,3,4,5,1,7,8,12,13,11,9,10,14],![0,6,2,3,4,5,1,7,8,12,13,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p990:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,5,0,6,8,12,13,11,10,9,14],![6,0,2,3,4,5,7,1,8,13,12,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p991:Equiv.Perm (Fin 15):=⟨![0,6,2,3,4,5,1,7,8,12,13,11,10,9,14],![0,6,2,3,4,5,1,7,8,13,12,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p992:Equiv.Perm (Fin 15):=⟨![0,6,2,3,4,5,1,7,8,13,12,11,9,10,14],![0,6,2,3,4,5,1,7,8,12,13,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p993:Equiv.Perm (Fin 15):=⟨![0,6,2,3,4,5,1,7,8,13,12,11,10,9,14],![0,6,2,3,4,5,1,7,8,13,12,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p994:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,9,7,8,6,1,11,12,13,14],![0,10,2,3,4,5,9,7,8,6,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p995:Equiv.Perm (Fin 15):=⟨![1,10,2,3,4,5,9,6,8,0,7,11,12,13,14],![9,0,2,3,4,5,7,10,8,6,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p996:Equiv.Perm (Fin 15):=⟨![1,10,2,3,4,5,9,6,8,7,0,11,12,13,14],![10,0,2,3,4,5,7,9,8,6,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p997:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,9,7,8,1,6,11,13,12,14],![0,9,2,3,4,5,10,7,8,6,1,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p998:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,9,7,8,12,13,11,6,1,14],![0,13,2,3,4,5,12,7,8,6,1,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p999:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,9,7,8,6,1,11,13,12,14],![0,10,2,3,4,5,9,7,8,6,1,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1000:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,9,7,8,13,12,11,1,6,14],![0,12,2,3,4,5,13,7,8,6,1,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1001:Equiv.Perm (Fin 15):=⟨![6,7,2,3,4,5,0,1,8,9,10,11,12,13,14],![6,7,2,3,4,5,0,1,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1002:Equiv.Perm (Fin 15):=⟨![6,0,2,3,4,5,7,1,8,12,13,11,9,10,14],![1,7,2,3,4,5,0,6,8,12,13,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1003:Equiv.Perm (Fin 15):=⟨![0,10,2,3,4,5,9,7,8,13,12,11,6,1,14],![0,13,2,3,4,5,12,7,8,6,1,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1004:Equiv.Perm (Fin 15):=⟨![6,0,2,3,4,5,7,1,8,12,13,11,10,9,14],![1,7,2,3,4,5,0,6,8,13,12,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1005:Equiv.Perm (Fin 15):=⟨![9,7,2,3,4,5,0,10,8,1,6,11,12,13,14],![6,9,2,3,4,5,10,1,8,0,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1006:Equiv.Perm (Fin 15):=⟨![1,10,2,3,4,5,9,6,8,12,13,11,0,7,14],![12,0,2,3,4,5,7,13,8,6,1,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1007:Equiv.Perm (Fin 15):=⟨![7,9,2,3,4,5,10,0,8,1,6,11,12,13,14],![7,9,2,3,4,5,10,0,8,1,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1008:Equiv.Perm (Fin 15):=⟨![9,7,2,3,4,5,0,10,8,6,1,11,12,13,14],![6,10,2,3,4,5,9,1,8,0,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1009:Equiv.Perm (Fin 15):=⟨![6,7,2,3,4,5,0,1,8,10,9,11,12,13,14],![6,7,2,3,4,5,0,1,8,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1010:Equiv.Perm (Fin 15):=⟨![1,10,2,3,4,5,9,6,8,12,13,11,7,0,14],![13,0,2,3,4,5,7,12,8,6,1,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1011:Equiv.Perm (Fin 15):=⟨![7,9,2,3,4,5,10,0,8,6,1,11,12,13,14],![7,10,2,3,4,5,9,0,8,1,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1012:Equiv.Perm (Fin 15):=⟨![10,6,2,3,4,5,1,9,8,0,7,11,12,13,14],![9,6,2,3,4,5,1,10,8,7,0,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1013:Equiv.Perm (Fin 15):=⟨![9,7,2,3,4,5,0,10,8,12,13,11,1,6,14],![6,12,2,3,4,5,13,1,8,0,7,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1014:Equiv.Perm (Fin 15):=⟨![10,1,2,3,4,5,6,9,8,0,7,11,12,13,14],![9,1,2,3,4,5,6,10,8,7,0,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1015:Equiv.Perm (Fin 15):=⟨![6,7,2,3,4,5,0,1,8,12,13,11,9,10,14],![6,7,2,3,4,5,0,1,8,12,13,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1016:Equiv.Perm (Fin 15):=⟨![7,9,2,3,4,5,10,0,8,12,13,11,1,6,14],![7,12,2,3,4,5,13,0,8,1,6,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1017:Equiv.Perm (Fin 15):=⟨![9,7,2,3,4,5,0,10,8,12,13,11,6,1,14],![6,13,2,3,4,5,12,1,8,0,7,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1018:Equiv.Perm (Fin 15):=⟨![6,7,2,3,4,5,0,1,8,12,13,11,10,9,14],![6,7,2,3,4,5,0,1,8,13,12,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1019:Equiv.Perm (Fin 15):=⟨![7,9,2,3,4,5,10,0,8,12,13,11,6,1,14],![7,13,2,3,4,5,12,0,8,1,6,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1020:Equiv.Perm (Fin 15):=⟨![10,6,2,3,4,5,1,9,8,7,0,11,12,13,14],![10,6,2,3,4,5,1,9,8,7,0,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1021:Equiv.Perm (Fin 15):=⟨![10,1,2,3,4,5,6,9,8,7,0,11,12,13,14],![10,1,2,3,4,5,6,9,8,7,0,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1022:Equiv.Perm (Fin 15):=⟨![9,6,2,3,4,5,1,10,8,0,7,11,12,13,14],![9,6,2,3,4,5,1,10,8,0,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1023:Equiv.Perm (Fin 15):=⟨![9,7,2,3,4,5,0,10,8,13,12,11,1,6,14],![6,12,2,3,4,5,13,1,8,0,7,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1024:Equiv.Perm (Fin 15):=⟨![9,7,2,3,4,5,0,10,8,1,6,11,13,12,14],![6,9,2,3,4,5,10,1,8,0,7,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1025:Equiv.Perm (Fin 15):=⟨![9,6,2,3,4,5,1,10,8,7,0,11,12,13,14],![10,6,2,3,4,5,1,9,8,0,7,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1026:Equiv.Perm (Fin 15):=⟨![9,7,2,3,4,5,0,10,8,13,12,11,6,1,14],![6,13,2,3,4,5,12,1,8,0,7,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1027:Equiv.Perm (Fin 15):=⟨![9,7,2,3,4,5,0,10,8,6,1,11,13,12,14],![6,10,2,3,4,5,9,1,8,0,7,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1028:Equiv.Perm (Fin 15):=⟨![1,12,2,3,4,5,13,6,8,0,7,11,9,10,14],![9,0,2,3,4,5,7,10,8,12,13,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1029:Equiv.Perm (Fin 15):=⟨![12,1,2,3,4,5,6,13,8,0,7,11,9,10,14],![9,1,2,3,4,5,6,10,8,12,13,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1030:Equiv.Perm (Fin 15):=⟨![12,6,2,3,4,5,1,13,8,0,7,11,9,10,14],![9,6,2,3,4,5,1,10,8,12,13,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1031:Equiv.Perm (Fin 15):=⟨![10,6,2,3,4,5,1,9,8,12,13,11,0,7,14],![12,6,2,3,4,5,1,13,8,7,0,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1032:Equiv.Perm (Fin 15):=⟨![1,12,2,3,4,5,13,6,8,0,7,11,10,9,14],![9,0,2,3,4,5,7,10,8,13,12,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1033:Equiv.Perm (Fin 15):=⟨![12,1,2,3,4,5,6,13,8,0,7,11,10,9,14],![9,1,2,3,4,5,6,10,8,13,12,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1034:Equiv.Perm (Fin 15):=⟨![10,1,2,3,4,5,6,9,8,12,13,11,0,7,14],![12,1,2,3,4,5,6,13,8,7,0,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1035:Equiv.Perm (Fin 15):=⟨![12,6,2,3,4,5,1,13,8,0,7,11,10,9,14],![9,6,2,3,4,5,1,10,8,13,12,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1036:Equiv.Perm (Fin 15):=⟨![0,12,2,3,4,5,13,7,8,6,1,11,9,10,14],![0,10,2,3,4,5,9,7,8,12,13,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1037:Equiv.Perm (Fin 15):=⟨![1,12,2,3,4,5,13,6,8,7,0,11,9,10,14],![10,0,2,3,4,5,7,9,8,12,13,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1038:Equiv.Perm (Fin 15):=⟨![12,1,2,3,4,5,6,13,8,7,0,11,9,10,14],![10,1,2,3,4,5,6,9,8,12,13,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1039:Equiv.Perm (Fin 15):=⟨![12,6,2,3,4,5,1,13,8,7,0,11,9,10,14],![10,6,2,3,4,5,1,9,8,12,13,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1040:Equiv.Perm (Fin 15):=⟨![0,12,2,3,4,5,13,7,8,6,1,11,10,9,14],![0,10,2,3,4,5,9,7,8,13,12,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1041:Equiv.Perm (Fin 15):=⟨![7,1,2,3,4,5,6,0,8,9,10,11,12,13,14],![7,1,2,3,4,5,6,0,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1042:Equiv.Perm (Fin 15):=⟨![0,12,2,3,4,5,13,7,8,9,10,11,6,1,14],![0,13,2,3,4,5,12,7,8,9,10,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1043:Equiv.Perm (Fin 15):=⟨![10,6,2,3,4,5,1,9,8,12,13,11,7,0,14],![13,6,2,3,4,5,1,12,8,7,0,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1044:Equiv.Perm (Fin 15):=⟨![12,6,2,3,4,5,1,13,8,9,10,11,0,7,14],![12,6,2,3,4,5,1,13,8,9,10,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1045:Equiv.Perm (Fin 15):=⟨![1,12,2,3,4,5,13,6,8,7,0,11,10,9,14],![10,0,2,3,4,5,7,9,8,13,12,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1046:Equiv.Perm (Fin 15):=⟨![12,1,2,3,4,5,6,13,8,7,0,11,10,9,14],![10,1,2,3,4,5,6,9,8,13,12,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1047:Equiv.Perm (Fin 15):=⟨![12,1,2,3,4,5,6,13,8,9,10,11,0,7,14],![12,1,2,3,4,5,6,13,8,9,10,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1048:Equiv.Perm (Fin 15):=⟨![1,12,2,3,4,5,13,6,8,9,10,11,0,7,14],![12,0,2,3,4,5,7,13,8,9,10,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1049:Equiv.Perm (Fin 15):=⟨![10,1,2,3,4,5,6,9,8,12,13,11,7,0,14],![13,1,2,3,4,5,6,12,8,7,0,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1050:Equiv.Perm (Fin 15):=⟨![12,6,2,3,4,5,1,13,8,7,0,11,10,9,14],![10,6,2,3,4,5,1,9,8,13,12,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1051:Equiv.Perm (Fin 15):=⟨![7,1,2,3,4,5,6,0,8,10,9,11,12,13,14],![7,1,2,3,4,5,6,0,8,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1052:Equiv.Perm (Fin 15):=⟨![12,6,2,3,4,5,1,13,8,10,9,11,0,7,14],![12,6,2,3,4,5,1,13,8,10,9,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1053:Equiv.Perm (Fin 15):=⟨![12,1,2,3,4,5,6,13,8,10,9,11,0,7,14],![12,1,2,3,4,5,6,13,8,10,9,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1054:Equiv.Perm (Fin 15):=⟨![1,12,2,3,4,5,13,6,8,10,9,11,0,7,14],![12,0,2,3,4,5,7,13,8,10,9,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1055:Equiv.Perm (Fin 15):=⟨![12,6,2,3,4,5,1,13,8,9,10,11,7,0,14],![13,6,2,3,4,5,1,12,8,9,10,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1056:Equiv.Perm (Fin 15):=⟨![12,1,2,3,4,5,6,13,8,9,10,11,7,0,14],![13,1,2,3,4,5,6,12,8,9,10,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1057:Equiv.Perm (Fin 15):=⟨![1,12,2,3,4,5,13,6,8,9,10,11,7,0,14],![13,0,2,3,4,5,7,12,8,9,10,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1058:Equiv.Perm (Fin 15):=⟨![0,12,2,3,4,5,13,7,8,10,9,11,6,1,14],![0,13,2,3,4,5,12,7,8,10,9,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1059:Equiv.Perm (Fin 15):=⟨![7,1,2,3,4,5,6,0,8,12,13,11,9,10,14],![7,1,2,3,4,5,6,0,8,12,13,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1060:Equiv.Perm (Fin 15):=⟨![12,6,2,3,4,5,1,13,8,10,9,11,7,0,14],![13,6,2,3,4,5,1,12,8,10,9,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1061:Equiv.Perm (Fin 15):=⟨![12,1,2,3,4,5,6,13,8,10,9,11,7,0,14],![13,1,2,3,4,5,6,12,8,10,9,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1062:Equiv.Perm (Fin 15):=⟨![1,12,2,3,4,5,13,6,8,10,9,11,7,0,14],![13,0,2,3,4,5,7,12,8,10,9,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1063:Equiv.Perm (Fin 15):=⟨![7,1,2,3,4,5,6,0,8,12,13,11,10,9,14],![7,1,2,3,4,5,6,0,8,13,12,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1064:Equiv.Perm (Fin 15):=⟨![9,6,2,3,4,5,1,10,8,12,13,11,0,7,14],![12,6,2,3,4,5,1,13,8,0,7,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1065:Equiv.Perm (Fin 15):=⟨![7,6,2,3,4,5,1,0,8,9,10,11,12,13,14],![7,6,2,3,4,5,1,0,8,9,10,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1066:Equiv.Perm (Fin 15):=⟨![9,6,2,3,4,5,1,10,8,12,13,11,7,0,14],![13,6,2,3,4,5,1,12,8,0,7,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1067:Equiv.Perm (Fin 15):=⟨![7,6,2,3,4,5,1,0,8,10,9,11,12,13,14],![7,6,2,3,4,5,1,0,8,10,9,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1068:Equiv.Perm (Fin 15):=⟨![6,0,2,3,4,5,7,1,8,13,12,11,9,10,14],![1,7,2,3,4,5,0,6,8,12,13,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1069:Equiv.Perm (Fin 15):=⟨![6,0,2,3,4,5,7,1,8,13,12,11,10,9,14],![1,7,2,3,4,5,0,6,8,13,12,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1070:Equiv.Perm (Fin 15):=⟨![7,6,2,3,4,5,1,0,8,12,13,11,9,10,14],![7,6,2,3,4,5,1,0,8,12,13,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1071:Equiv.Perm (Fin 15):=⟨![10,0,2,3,4,5,7,9,8,6,1,11,12,13,14],![1,10,2,3,4,5,9,6,8,7,0,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1072:Equiv.Perm (Fin 15):=⟨![7,6,2,3,4,5,1,0,8,12,13,11,10,9,14],![7,6,2,3,4,5,1,0,8,13,12,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1073:Equiv.Perm (Fin 15):=⟨![6,9,2,3,4,5,10,1,8,0,7,11,12,13,14],![9,7,2,3,4,5,0,10,8,1,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1074:Equiv.Perm (Fin 15):=⟨![10,0,2,3,4,5,7,9,8,1,6,11,13,12,14],![1,9,2,3,4,5,10,6,8,7,0,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1075:Equiv.Perm (Fin 15):=⟨![10,0,2,3,4,5,7,9,8,13,12,11,1,6,14],![1,12,2,3,4,5,13,6,8,7,0,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1076:Equiv.Perm (Fin 15):=⟨![10,0,2,3,4,5,7,9,8,12,13,11,6,1,14],![1,13,2,3,4,5,12,6,8,7,0,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1077:Equiv.Perm (Fin 15):=⟨![6,9,2,3,4,5,10,1,8,7,0,11,12,13,14],![10,7,2,3,4,5,0,9,8,1,6,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1078:Equiv.Perm (Fin 15):=⟨![7,9,2,3,4,5,10,0,8,13,12,11,1,6,14],![7,12,2,3,4,5,13,0,8,1,6,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1079:Equiv.Perm (Fin 15):=⟨![7,9,2,3,4,5,10,0,8,1,6,11,13,12,14],![7,9,2,3,4,5,10,0,8,1,6,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1080:Equiv.Perm (Fin 15):=⟨![10,0,2,3,4,5,7,9,8,6,1,11,13,12,14],![1,10,2,3,4,5,9,6,8,7,0,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1081:Equiv.Perm (Fin 15):=⟨![10,0,2,3,4,5,7,9,8,13,12,11,6,1,14],![1,13,2,3,4,5,12,6,8,7,0,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1082:Equiv.Perm (Fin 15):=⟨![7,9,2,3,4,5,10,0,8,13,12,11,6,1,14],![7,13,2,3,4,5,12,0,8,1,6,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1083:Equiv.Perm (Fin 15):=⟨![6,12,2,3,4,5,13,1,8,0,7,11,9,10,14],![9,7,2,3,4,5,0,10,8,12,13,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1084:Equiv.Perm (Fin 15):=⟨![7,9,2,3,4,5,10,0,8,6,1,11,13,12,14],![7,10,2,3,4,5,9,0,8,1,6,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1085:Equiv.Perm (Fin 15):=⟨![12,0,2,3,4,5,7,13,8,6,1,11,9,10,14],![1,10,2,3,4,5,9,6,8,12,13,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1086:Equiv.Perm (Fin 15):=⟨![6,12,2,3,4,5,13,1,8,0,7,11,10,9,14],![9,7,2,3,4,5,0,10,8,13,12,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1087:Equiv.Perm (Fin 15):=⟨![12,0,2,3,4,5,7,13,8,6,1,11,10,9,14],![1,10,2,3,4,5,9,6,8,13,12,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1088:Equiv.Perm (Fin 15):=⟨![12,0,2,3,4,5,7,13,8,9,10,11,6,1,14],![1,13,2,3,4,5,12,6,8,9,10,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1089:Equiv.Perm (Fin 15):=⟨![6,12,2,3,4,5,13,1,8,7,0,11,9,10,14],![10,7,2,3,4,5,0,9,8,12,13,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1090:Equiv.Perm (Fin 15):=⟨![6,12,2,3,4,5,13,1,8,9,10,11,0,7,14],![12,7,2,3,4,5,0,13,8,9,10,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1091:Equiv.Perm (Fin 15):=⟨![6,12,2,3,4,5,13,1,8,7,0,11,10,9,14],![10,7,2,3,4,5,0,9,8,13,12,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1092:Equiv.Perm (Fin 15):=⟨![6,12,2,3,4,5,13,1,8,10,9,11,0,7,14],![12,7,2,3,4,5,0,13,8,10,9,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1093:Equiv.Perm (Fin 15):=⟨![12,0,2,3,4,5,7,13,8,10,9,11,6,1,14],![1,13,2,3,4,5,12,6,8,10,9,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1094:Equiv.Perm (Fin 15):=⟨![6,12,2,3,4,5,13,1,8,9,10,11,7,0,14],![13,7,2,3,4,5,0,12,8,9,10,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1095:Equiv.Perm (Fin 15):=⟨![6,12,2,3,4,5,13,1,8,10,9,11,7,0,14],![13,7,2,3,4,5,0,12,8,10,9,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1096:Equiv.Perm (Fin 15):=⟨![6,9,2,3,4,5,10,1,8,12,13,11,0,7,14],![12,7,2,3,4,5,0,13,8,1,6,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1097:Equiv.Perm (Fin 15):=⟨![6,9,2,3,4,5,10,1,8,12,13,11,7,0,14],![13,7,2,3,4,5,0,12,8,1,6,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1098:Equiv.Perm (Fin 15):=⟨![0,13,2,3,4,5,12,7,8,1,6,11,9,10,14],![0,9,2,3,4,5,10,7,8,12,13,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1099:Equiv.Perm (Fin 15):=⟨![0,13,2,3,4,5,12,7,8,1,6,11,10,9,14],![0,9,2,3,4,5,10,7,8,13,12,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1100:Equiv.Perm (Fin 15):=⟨![0,13,2,3,4,5,12,7,8,9,10,11,1,6,14],![0,12,2,3,4,5,13,7,8,9,10,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1101:Equiv.Perm (Fin 15):=⟨![0,13,2,3,4,5,12,7,8,9,10,11,6,1,14],![0,13,2,3,4,5,12,7,8,9,10,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1102:Equiv.Perm (Fin 15):=⟨![1,9,2,3,4,5,10,6,8,0,7,11,13,12,14],![9,0,2,3,4,5,7,10,8,1,6,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1103:Equiv.Perm (Fin 15):=⟨![0,13,2,3,4,5,12,7,8,6,1,11,9,10,14],![0,10,2,3,4,5,9,7,8,12,13,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1104:Equiv.Perm (Fin 15):=⟨![12,7,2,3,4,5,0,13,8,1,6,11,9,10,14],![6,9,2,3,4,5,10,1,8,12,13,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1105:Equiv.Perm (Fin 15):=⟨![9,6,2,3,4,5,1,10,8,0,7,11,13,12,14],![9,6,2,3,4,5,1,10,8,0,7,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1106:Equiv.Perm (Fin 15):=⟨![0,13,2,3,4,5,12,7,8,6,1,11,10,9,14],![0,10,2,3,4,5,9,7,8,13,12,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1107:Equiv.Perm (Fin 15):=⟨![7,12,2,3,4,5,13,0,8,1,6,11,9,10,14],![7,9,2,3,4,5,10,0,8,12,13,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1108:Equiv.Perm (Fin 15):=⟨![6,9,2,3,4,5,10,1,8,0,7,11,13,12,14],![9,7,2,3,4,5,0,10,8,1,6,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1109:Equiv.Perm (Fin 15):=⟨![12,7,2,3,4,5,0,13,8,1,6,11,10,9,14],![6,9,2,3,4,5,10,1,8,13,12,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1110:Equiv.Perm (Fin 15):=⟨![7,12,2,3,4,5,13,0,8,1,6,11,10,9,14],![7,9,2,3,4,5,10,0,8,13,12,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1111:Equiv.Perm (Fin 15):=⟨![0,13,2,3,4,5,12,7,8,10,9,11,1,6,14],![0,12,2,3,4,5,13,7,8,10,9,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1112:Equiv.Perm (Fin 15):=⟨![12,7,2,3,4,5,0,13,8,9,10,11,1,6,14],![6,12,2,3,4,5,13,1,8,9,10,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1113:Equiv.Perm (Fin 15):=⟨![12,7,2,3,4,5,0,13,8,9,10,11,6,1,14],![6,13,2,3,4,5,12,1,8,9,10,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1114:Equiv.Perm (Fin 15):=⟨![0,13,2,3,4,5,12,7,8,10,9,11,6,1,14],![0,13,2,3,4,5,12,7,8,10,9,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1115:Equiv.Perm (Fin 15):=⟨![7,12,2,3,4,5,13,0,8,9,10,11,1,6,14],![7,12,2,3,4,5,13,0,8,9,10,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1116:Equiv.Perm (Fin 15):=⟨![9,12,2,3,4,5,13,10,8,7,0,11,1,6,14],![10,12,2,3,4,5,13,9,8,0,7,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1117:Equiv.Perm (Fin 15):=⟨![7,12,2,3,4,5,13,0,8,9,10,11,6,1,14],![7,13,2,3,4,5,12,0,8,9,10,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1118:Equiv.Perm (Fin 15):=⟨![9,1,2,3,4,5,6,10,8,0,7,11,13,12,14],![9,1,2,3,4,5,6,10,8,0,7,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1119:Equiv.Perm (Fin 15):=⟨![9,12,2,3,4,5,13,10,8,0,7,11,1,6,14],![9,12,2,3,4,5,13,10,8,0,7,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1120:Equiv.Perm (Fin 15):=⟨![12,9,2,3,4,5,10,13,8,0,7,11,1,6,14],![9,12,2,3,4,5,13,10,8,1,6,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1121:Equiv.Perm (Fin 15):=⟨![9,12,2,3,4,5,13,10,8,7,0,11,6,1,14],![10,13,2,3,4,5,12,9,8,0,7,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1122:Equiv.Perm (Fin 15):=⟨![9,12,2,3,4,5,13,10,8,0,7,11,6,1,14],![9,13,2,3,4,5,12,10,8,0,7,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1123:Equiv.Perm (Fin 15):=⟨![12,9,2,3,4,5,10,13,8,6,1,11,0,7,14],![12,10,2,3,4,5,9,13,8,1,6,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1124:Equiv.Perm (Fin 15):=⟨![9,12,2,3,4,5,13,10,8,6,1,11,0,7,14],![12,10,2,3,4,5,9,13,8,0,7,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1125:Equiv.Perm (Fin 15):=⟨![12,9,2,3,4,5,10,13,8,0,7,11,6,1,14],![9,13,2,3,4,5,12,10,8,1,6,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1126:Equiv.Perm (Fin 15):=⟨![12,9,2,3,4,5,10,13,8,7,0,11,6,1,14],![10,13,2,3,4,5,12,9,8,1,6,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1127:Equiv.Perm (Fin 15):=⟨![12,9,2,3,4,5,10,13,8,7,0,11,1,6,14],![10,12,2,3,4,5,13,9,8,1,6,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1128:Equiv.Perm (Fin 15):=⟨![12,9,2,3,4,5,10,13,8,6,1,11,7,0,14],![13,10,2,3,4,5,9,12,8,1,6,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1129:Equiv.Perm (Fin 15):=⟨![9,12,2,3,4,5,13,10,8,6,1,11,7,0,14],![13,10,2,3,4,5,9,12,8,0,7,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1130:Equiv.Perm (Fin 15):=⟨![9,12,2,3,4,5,13,10,8,1,6,11,0,7,14],![12,9,2,3,4,5,10,13,8,0,7,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1131:Equiv.Perm (Fin 15):=⟨![9,12,2,3,4,5,13,10,8,1,6,11,7,0,14],![13,9,2,3,4,5,10,12,8,0,7,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1132:Equiv.Perm (Fin 15):=⟨![1,9,2,3,4,5,10,6,8,7,0,11,13,12,14],![10,0,2,3,4,5,7,9,8,1,6,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1133:Equiv.Perm (Fin 15):=⟨![12,7,2,3,4,5,0,13,8,6,1,11,9,10,14],![6,10,2,3,4,5,9,1,8,12,13,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1134:Equiv.Perm (Fin 15):=⟨![13,0,2,3,4,5,7,12,8,1,6,11,9,10,14],![1,9,2,3,4,5,10,6,8,12,13,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1135:Equiv.Perm (Fin 15):=⟨![7,12,2,3,4,5,13,0,8,6,1,11,9,10,14],![7,10,2,3,4,5,9,0,8,12,13,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1136:Equiv.Perm (Fin 15):=⟨![12,7,2,3,4,5,0,13,8,6,1,11,10,9,14],![6,10,2,3,4,5,9,1,8,13,12,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1137:Equiv.Perm (Fin 15):=⟨![13,0,2,3,4,5,7,12,8,1,6,11,10,9,14],![1,9,2,3,4,5,10,6,8,13,12,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1138:Equiv.Perm (Fin 15):=⟨![7,12,2,3,4,5,13,0,8,6,1,11,10,9,14],![7,10,2,3,4,5,9,0,8,13,12,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1139:Equiv.Perm (Fin 15):=⟨![9,6,2,3,4,5,1,10,8,7,0,11,13,12,14],![10,6,2,3,4,5,1,9,8,0,7,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1140:Equiv.Perm (Fin 15):=⟨![9,6,2,3,4,5,1,10,8,13,12,11,0,7,14],![12,6,2,3,4,5,1,13,8,0,7,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1141:Equiv.Perm (Fin 15):=⟨![6,9,2,3,4,5,10,1,8,7,0,11,13,12,14],![10,7,2,3,4,5,0,9,8,1,6,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1142:Equiv.Perm (Fin 15):=⟨![13,0,2,3,4,5,7,12,8,9,10,11,1,6,14],![1,12,2,3,4,5,13,6,8,9,10,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1143:Equiv.Perm (Fin 15):=⟨![6,9,2,3,4,5,10,1,8,13,12,11,0,7,14],![12,7,2,3,4,5,0,13,8,1,6,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1144:Equiv.Perm (Fin 15):=⟨![12,7,2,3,4,5,0,13,8,10,9,11,1,6,14],![6,12,2,3,4,5,13,1,8,10,9,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1145:Equiv.Perm (Fin 15):=⟨![12,7,2,3,4,5,0,13,8,10,9,11,6,1,14],![6,13,2,3,4,5,12,1,8,10,9,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1146:Equiv.Perm (Fin 15):=⟨![13,0,2,3,4,5,7,12,8,9,10,11,6,1,14],![1,13,2,3,4,5,12,6,8,9,10,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1147:Equiv.Perm (Fin 15):=⟨![7,12,2,3,4,5,13,0,8,10,9,11,1,6,14],![7,12,2,3,4,5,13,0,8,10,9,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1148:Equiv.Perm (Fin 15):=⟨![7,12,2,3,4,5,13,0,8,10,9,11,6,1,14],![7,13,2,3,4,5,12,0,8,10,9,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1149:Equiv.Perm (Fin 15):=⟨![9,1,2,3,4,5,6,10,8,7,0,11,13,12,14],![10,1,2,3,4,5,6,9,8,0,7,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1150:Equiv.Perm (Fin 15):=⟨![9,6,2,3,4,5,1,10,8,13,12,11,7,0,14],![13,6,2,3,4,5,1,12,8,0,7,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1151:Equiv.Perm (Fin 15):=⟨![12,9,2,3,4,5,10,13,8,1,6,11,0,7,14],![12,9,2,3,4,5,10,13,8,1,6,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1152:Equiv.Perm (Fin 15):=⟨![6,9,2,3,4,5,10,1,8,13,12,11,7,0,14],![13,7,2,3,4,5,0,12,8,1,6,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1153:Equiv.Perm (Fin 15):=⟨![12,9,2,3,4,5,10,13,8,1,6,11,7,0,14],![13,9,2,3,4,5,10,12,8,1,6,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1154:Equiv.Perm (Fin 15):=⟨![1,9,2,3,4,5,10,6,8,13,12,11,0,7,14],![12,0,2,3,4,5,7,13,8,1,6,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1155:Equiv.Perm (Fin 15):=⟨![9,1,2,3,4,5,6,10,8,13,12,11,0,7,14],![12,1,2,3,4,5,6,13,8,0,7,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1156:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,5,0,6,8,9,10,11,13,12,14],![6,0,2,3,4,5,7,1,8,9,10,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1157:Equiv.Perm (Fin 15):=⟨![9,1,2,3,4,5,6,10,8,13,12,11,7,0,14],![13,1,2,3,4,5,6,12,8,0,7,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1158:Equiv.Perm (Fin 15):=⟨![1,9,2,3,4,5,10,6,8,13,12,11,7,0,14],![13,0,2,3,4,5,7,12,8,1,6,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1159:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,5,0,6,8,10,9,11,13,12,14],![6,0,2,3,4,5,7,1,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1160:Equiv.Perm (Fin 15):=⟨![13,0,2,3,4,5,7,12,8,6,1,11,9,10,14],![1,10,2,3,4,5,9,6,8,12,13,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1161:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,5,0,6,8,13,12,11,9,10,14],![6,0,2,3,4,5,7,1,8,12,13,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1162:Equiv.Perm (Fin 15):=⟨![13,0,2,3,4,5,7,12,8,6,1,11,10,9,14],![1,10,2,3,4,5,9,6,8,13,12,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1163:Equiv.Perm (Fin 15):=⟨![1,7,2,3,4,5,0,6,8,13,12,11,10,9,14],![6,0,2,3,4,5,7,1,8,13,12,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1164:Equiv.Perm (Fin 15):=⟨![13,0,2,3,4,5,7,12,8,10,9,11,1,6,14],![1,12,2,3,4,5,13,6,8,10,9,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1165:Equiv.Perm (Fin 15):=⟨![13,0,2,3,4,5,7,12,8,10,9,11,6,1,14],![1,13,2,3,4,5,12,6,8,10,9,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1166:Equiv.Perm (Fin 15):=⟨![6,7,2,3,4,5,0,1,8,9,10,11,13,12,14],![6,7,2,3,4,5,0,1,8,9,10,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1167:Equiv.Perm (Fin 15):=⟨![6,7,2,3,4,5,0,1,8,13,12,11,9,10,14],![6,7,2,3,4,5,0,1,8,12,13,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1168:Equiv.Perm (Fin 15):=⟨![6,7,2,3,4,5,0,1,8,10,9,11,13,12,14],![6,7,2,3,4,5,0,1,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1169:Equiv.Perm (Fin 15):=⟨![6,7,2,3,4,5,0,1,8,13,12,11,10,9,14],![6,7,2,3,4,5,0,1,8,13,12,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1170:Equiv.Perm (Fin 15):=⟨![10,7,2,3,4,5,0,9,8,1,6,11,12,13,14],![6,9,2,3,4,5,10,1,8,7,0,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1171:Equiv.Perm (Fin 15):=⟨![7,10,2,3,4,5,9,0,8,1,6,11,12,13,14],![7,9,2,3,4,5,10,0,8,6,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1172:Equiv.Perm (Fin 15):=⟨![10,7,2,3,4,5,0,9,8,6,1,11,12,13,14],![6,10,2,3,4,5,9,1,8,7,0,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1173:Equiv.Perm (Fin 15):=⟨![7,10,2,3,4,5,9,0,8,6,1,11,12,13,14],![7,10,2,3,4,5,9,0,8,6,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1174:Equiv.Perm (Fin 15):=⟨![10,7,2,3,4,5,0,9,8,12,13,11,1,6,14],![6,12,2,3,4,5,13,1,8,7,0,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1175:Equiv.Perm (Fin 15):=⟨![7,10,2,3,4,5,9,0,8,12,13,11,1,6,14],![7,12,2,3,4,5,13,0,8,6,1,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1176:Equiv.Perm (Fin 15):=⟨![6,10,2,3,4,5,9,1,8,0,7,11,12,13,14],![9,7,2,3,4,5,0,10,8,6,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1177:Equiv.Perm (Fin 15):=⟨![10,7,2,3,4,5,0,9,8,12,13,11,6,1,14],![6,13,2,3,4,5,12,1,8,7,0,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1178:Equiv.Perm (Fin 15):=⟨![10,7,2,3,4,5,0,9,8,13,12,11,1,6,14],![6,12,2,3,4,5,13,1,8,7,0,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1179:Equiv.Perm (Fin 15):=⟨![10,7,2,3,4,5,0,9,8,1,6,11,13,12,14],![6,9,2,3,4,5,10,1,8,7,0,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1180:Equiv.Perm (Fin 15):=⟨![7,10,2,3,4,5,9,0,8,12,13,11,6,1,14],![7,13,2,3,4,5,12,0,8,6,1,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1181:Equiv.Perm (Fin 15):=⟨![7,10,2,3,4,5,9,0,8,13,12,11,1,6,14],![7,12,2,3,4,5,13,0,8,6,1,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1182:Equiv.Perm (Fin 15):=⟨![6,10,2,3,4,5,9,1,8,7,0,11,12,13,14],![10,7,2,3,4,5,0,9,8,6,1,11,12,13,14],by decide +kernel,by decide +kernel⟩
def p1183:Equiv.Perm (Fin 15):=⟨![7,10,2,3,4,5,9,0,8,1,6,11,13,12,14],![7,9,2,3,4,5,10,0,8,6,1,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1184:Equiv.Perm (Fin 15):=⟨![10,7,2,3,4,5,0,9,8,13,12,11,6,1,14],![6,13,2,3,4,5,12,1,8,7,0,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1185:Equiv.Perm (Fin 15):=⟨![10,7,2,3,4,5,0,9,8,6,1,11,13,12,14],![6,10,2,3,4,5,9,1,8,7,0,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1186:Equiv.Perm (Fin 15):=⟨![7,10,2,3,4,5,9,0,8,13,12,11,6,1,14],![7,13,2,3,4,5,12,0,8,6,1,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1187:Equiv.Perm (Fin 15):=⟨![1,13,2,3,4,5,12,6,8,0,7,11,9,10,14],![9,0,2,3,4,5,7,10,8,12,13,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1188:Equiv.Perm (Fin 15):=⟨![7,10,2,3,4,5,9,0,8,6,1,11,13,12,14],![7,10,2,3,4,5,9,0,8,6,1,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1189:Equiv.Perm (Fin 15):=⟨![6,13,2,3,4,5,12,1,8,0,7,11,9,10,14],![9,7,2,3,4,5,0,10,8,12,13,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1190:Equiv.Perm (Fin 15):=⟨![1,13,2,3,4,5,12,6,8,0,7,11,10,9,14],![9,0,2,3,4,5,7,10,8,13,12,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1191:Equiv.Perm (Fin 15):=⟨![6,13,2,3,4,5,12,1,8,0,7,11,10,9,14],![9,7,2,3,4,5,0,10,8,13,12,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1192:Equiv.Perm (Fin 15):=⟨![1,13,2,3,4,5,12,6,8,7,0,11,9,10,14],![10,0,2,3,4,5,7,9,8,12,13,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1193:Equiv.Perm (Fin 15):=⟨![6,13,2,3,4,5,12,1,8,7,0,11,9,10,14],![10,7,2,3,4,5,0,9,8,12,13,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1194:Equiv.Perm (Fin 15):=⟨![1,13,2,3,4,5,12,6,8,7,0,11,10,9,14],![10,0,2,3,4,5,7,9,8,13,12,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1195:Equiv.Perm (Fin 15):=⟨![6,13,2,3,4,5,12,1,8,9,10,11,0,7,14],![12,7,2,3,4,5,0,13,8,9,10,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1196:Equiv.Perm (Fin 15):=⟨![6,13,2,3,4,5,12,1,8,7,0,11,10,9,14],![10,7,2,3,4,5,0,9,8,13,12,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1197:Equiv.Perm (Fin 15):=⟨![1,13,2,3,4,5,12,6,8,9,10,11,0,7,14],![12,0,2,3,4,5,7,13,8,9,10,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1198:Equiv.Perm (Fin 15):=⟨![6,13,2,3,4,5,12,1,8,10,9,11,0,7,14],![12,7,2,3,4,5,0,13,8,10,9,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1199:Equiv.Perm (Fin 15):=⟨![1,13,2,3,4,5,12,6,8,10,9,11,0,7,14],![12,0,2,3,4,5,7,13,8,10,9,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1200:Equiv.Perm (Fin 15):=⟨![6,13,2,3,4,5,12,1,8,9,10,11,7,0,14],![13,7,2,3,4,5,0,12,8,9,10,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1201:Equiv.Perm (Fin 15):=⟨![1,13,2,3,4,5,12,6,8,9,10,11,7,0,14],![13,0,2,3,4,5,7,12,8,9,10,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1202:Equiv.Perm (Fin 15):=⟨![6,13,2,3,4,5,12,1,8,10,9,11,7,0,14],![13,7,2,3,4,5,0,12,8,10,9,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1203:Equiv.Perm (Fin 15):=⟨![1,13,2,3,4,5,12,6,8,10,9,11,7,0,14],![13,0,2,3,4,5,7,12,8,10,9,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1204:Equiv.Perm (Fin 15):=⟨![6,10,2,3,4,5,9,1,8,12,13,11,0,7,14],![12,7,2,3,4,5,0,13,8,6,1,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1205:Equiv.Perm (Fin 15):=⟨![6,10,2,3,4,5,9,1,8,12,13,11,7,0,14],![13,7,2,3,4,5,0,12,8,6,1,11,9,10,14],by decide +kernel,by decide +kernel⟩
def p1206:Equiv.Perm (Fin 15):=⟨![7,1,2,3,4,5,6,0,8,9,10,11,13,12,14],![7,1,2,3,4,5,6,0,8,9,10,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1207:Equiv.Perm (Fin 15):=⟨![7,1,2,3,4,5,6,0,8,10,9,11,13,12,14],![7,1,2,3,4,5,6,0,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1208:Equiv.Perm (Fin 15):=⟨![7,6,2,3,4,5,1,0,8,9,10,11,13,12,14],![7,6,2,3,4,5,1,0,8,9,10,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1209:Equiv.Perm (Fin 15):=⟨![7,1,2,3,4,5,6,0,8,13,12,11,9,10,14],![7,1,2,3,4,5,6,0,8,12,13,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1210:Equiv.Perm (Fin 15):=⟨![7,6,2,3,4,5,1,0,8,13,12,11,9,10,14],![7,6,2,3,4,5,1,0,8,12,13,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1211:Equiv.Perm (Fin 15):=⟨![7,6,2,3,4,5,1,0,8,10,9,11,13,12,14],![7,6,2,3,4,5,1,0,8,10,9,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1212:Equiv.Perm (Fin 15):=⟨![7,1,2,3,4,5,6,0,8,13,12,11,10,9,14],![7,1,2,3,4,5,6,0,8,13,12,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1213:Equiv.Perm (Fin 15):=⟨![13,1,2,3,4,5,6,12,8,0,7,11,9,10,14],![9,1,2,3,4,5,6,10,8,12,13,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1214:Equiv.Perm (Fin 15):=⟨![13,6,2,3,4,5,1,12,8,0,7,11,9,10,14],![9,6,2,3,4,5,1,10,8,12,13,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1215:Equiv.Perm (Fin 15):=⟨![7,6,2,3,4,5,1,0,8,13,12,11,10,9,14],![7,6,2,3,4,5,1,0,8,13,12,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1216:Equiv.Perm (Fin 15):=⟨![13,1,2,3,4,5,6,12,8,0,7,11,10,9,14],![9,1,2,3,4,5,6,10,8,13,12,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1217:Equiv.Perm (Fin 15):=⟨![13,6,2,3,4,5,1,12,8,0,7,11,10,9,14],![9,6,2,3,4,5,1,10,8,13,12,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1218:Equiv.Perm (Fin 15):=⟨![13,1,2,3,4,5,6,12,8,7,0,11,9,10,14],![10,1,2,3,4,5,6,9,8,12,13,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1219:Equiv.Perm (Fin 15):=⟨![13,6,2,3,4,5,1,12,8,7,0,11,9,10,14],![10,6,2,3,4,5,1,9,8,12,13,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1220:Equiv.Perm (Fin 15):=⟨![13,1,2,3,4,5,6,12,8,7,0,11,10,9,14],![10,1,2,3,4,5,6,9,8,13,12,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1221:Equiv.Perm (Fin 15):=⟨![13,6,2,3,4,5,1,12,8,9,10,11,0,7,14],![12,6,2,3,4,5,1,13,8,9,10,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1222:Equiv.Perm (Fin 15):=⟨![13,6,2,3,4,5,1,12,8,7,0,11,10,9,14],![10,6,2,3,4,5,1,9,8,13,12,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1223:Equiv.Perm (Fin 15):=⟨![13,1,2,3,4,5,6,12,8,9,10,11,0,7,14],![12,1,2,3,4,5,6,13,8,9,10,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1224:Equiv.Perm (Fin 15):=⟨![13,6,2,3,4,5,1,12,8,10,9,11,0,7,14],![12,6,2,3,4,5,1,13,8,10,9,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1225:Equiv.Perm (Fin 15):=⟨![13,1,2,3,4,5,6,12,8,10,9,11,0,7,14],![12,1,2,3,4,5,6,13,8,10,9,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1226:Equiv.Perm (Fin 15):=⟨![13,6,2,3,4,5,1,12,8,9,10,11,7,0,14],![13,6,2,3,4,5,1,12,8,9,10,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1227:Equiv.Perm (Fin 15):=⟨![13,1,2,3,4,5,6,12,8,9,10,11,7,0,14],![13,1,2,3,4,5,6,12,8,9,10,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1228:Equiv.Perm (Fin 15):=⟨![13,6,2,3,4,5,1,12,8,10,9,11,7,0,14],![13,6,2,3,4,5,1,12,8,10,9,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1229:Equiv.Perm (Fin 15):=⟨![13,1,2,3,4,5,6,12,8,10,9,11,7,0,14],![13,1,2,3,4,5,6,12,8,10,9,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1230:Equiv.Perm (Fin 15):=⟨![1,10,2,3,4,5,9,6,8,0,7,11,13,12,14],![9,0,2,3,4,5,7,10,8,6,1,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1231:Equiv.Perm (Fin 15):=⟨![7,13,2,3,4,5,12,0,8,1,6,11,9,10,14],![7,9,2,3,4,5,10,0,8,12,13,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1232:Equiv.Perm (Fin 15):=⟨![6,10,2,3,4,5,9,1,8,0,7,11,13,12,14],![9,7,2,3,4,5,0,10,8,6,1,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1233:Equiv.Perm (Fin 15):=⟨![7,13,2,3,4,5,12,0,8,1,6,11,10,9,14],![7,9,2,3,4,5,10,0,8,13,12,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1234:Equiv.Perm (Fin 15):=⟨![7,13,2,3,4,5,12,0,8,9,10,11,1,6,14],![7,12,2,3,4,5,13,0,8,9,10,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1235:Equiv.Perm (Fin 15):=⟨![7,13,2,3,4,5,12,0,8,9,10,11,6,1,14],![7,13,2,3,4,5,12,0,8,9,10,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1236:Equiv.Perm (Fin 15):=⟨![9,13,2,3,4,5,12,10,8,7,0,11,1,6,14],![10,12,2,3,4,5,13,9,8,0,7,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1237:Equiv.Perm (Fin 15):=⟨![9,13,2,3,4,5,12,10,8,0,7,11,1,6,14],![9,12,2,3,4,5,13,10,8,0,7,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1238:Equiv.Perm (Fin 15):=⟨![9,13,2,3,4,5,12,10,8,7,0,11,6,1,14],![10,13,2,3,4,5,12,9,8,0,7,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1239:Equiv.Perm (Fin 15):=⟨![12,10,2,3,4,5,9,13,8,0,7,11,1,6,14],![9,12,2,3,4,5,13,10,8,6,1,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1240:Equiv.Perm (Fin 15):=⟨![9,13,2,3,4,5,12,10,8,0,7,11,6,1,14],![9,13,2,3,4,5,12,10,8,0,7,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1241:Equiv.Perm (Fin 15):=⟨![12,10,2,3,4,5,9,13,8,6,1,11,0,7,14],![12,10,2,3,4,5,9,13,8,6,1,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1242:Equiv.Perm (Fin 15):=⟨![9,13,2,3,4,5,12,10,8,6,1,11,0,7,14],![12,10,2,3,4,5,9,13,8,0,7,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1243:Equiv.Perm (Fin 15):=⟨![12,10,2,3,4,5,9,13,8,0,7,11,6,1,14],![9,13,2,3,4,5,12,10,8,6,1,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1244:Equiv.Perm (Fin 15):=⟨![12,10,2,3,4,5,9,13,8,7,0,11,6,1,14],![10,13,2,3,4,5,12,9,8,6,1,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1245:Equiv.Perm (Fin 15):=⟨![12,10,2,3,4,5,9,13,8,7,0,11,1,6,14],![10,12,2,3,4,5,13,9,8,6,1,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1246:Equiv.Perm (Fin 15):=⟨![12,10,2,3,4,5,9,13,8,6,1,11,7,0,14],![13,10,2,3,4,5,9,12,8,6,1,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1247:Equiv.Perm (Fin 15):=⟨![9,13,2,3,4,5,12,10,8,6,1,11,7,0,14],![13,10,2,3,4,5,9,12,8,0,7,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1248:Equiv.Perm (Fin 15):=⟨![1,10,2,3,4,5,9,6,8,7,0,11,13,12,14],![10,0,2,3,4,5,7,9,8,6,1,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1249:Equiv.Perm (Fin 15):=⟨![9,13,2,3,4,5,12,10,8,1,6,11,0,7,14],![12,9,2,3,4,5,10,13,8,0,7,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1250:Equiv.Perm (Fin 15):=⟨![9,13,2,3,4,5,12,10,8,1,6,11,7,0,14],![13,9,2,3,4,5,10,12,8,0,7,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1251:Equiv.Perm (Fin 15):=⟨![7,13,2,3,4,5,12,0,8,6,1,11,9,10,14],![7,10,2,3,4,5,9,0,8,12,13,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1252:Equiv.Perm (Fin 15):=⟨![13,7,2,3,4,5,0,12,8,1,6,11,9,10,14],![6,9,2,3,4,5,10,1,8,12,13,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1253:Equiv.Perm (Fin 15):=⟨![10,6,2,3,4,5,1,9,8,0,7,11,13,12,14],![9,6,2,3,4,5,1,10,8,7,0,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1254:Equiv.Perm (Fin 15):=⟨![10,1,2,3,4,5,6,9,8,0,7,11,13,12,14],![9,1,2,3,4,5,6,10,8,7,0,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1255:Equiv.Perm (Fin 15):=⟨![7,13,2,3,4,5,12,0,8,6,1,11,10,9,14],![7,10,2,3,4,5,9,0,8,13,12,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1256:Equiv.Perm (Fin 15):=⟨![13,7,2,3,4,5,0,12,8,1,6,11,10,9,14],![6,9,2,3,4,5,10,1,8,13,12,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1257:Equiv.Perm (Fin 15):=⟨![6,10,2,3,4,5,9,1,8,7,0,11,13,12,14],![10,7,2,3,4,5,0,9,8,6,1,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1258:Equiv.Perm (Fin 15):=⟨![6,10,2,3,4,5,9,1,8,13,12,11,0,7,14],![12,7,2,3,4,5,0,13,8,6,1,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1259:Equiv.Perm (Fin 15):=⟨![13,7,2,3,4,5,0,12,8,9,10,11,1,6,14],![6,12,2,3,4,5,13,1,8,9,10,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1260:Equiv.Perm (Fin 15):=⟨![13,7,2,3,4,5,0,12,8,9,10,11,6,1,14],![6,13,2,3,4,5,12,1,8,9,10,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1261:Equiv.Perm (Fin 15):=⟨![7,13,2,3,4,5,12,0,8,10,9,11,1,6,14],![7,12,2,3,4,5,13,0,8,10,9,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1262:Equiv.Perm (Fin 15):=⟨![7,13,2,3,4,5,12,0,8,10,9,11,6,1,14],![7,13,2,3,4,5,12,0,8,10,9,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1263:Equiv.Perm (Fin 15):=⟨![6,10,2,3,4,5,9,1,8,13,12,11,7,0,14],![13,7,2,3,4,5,0,12,8,6,1,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1264:Equiv.Perm (Fin 15):=⟨![12,10,2,3,4,5,9,13,8,1,6,11,0,7,14],![12,9,2,3,4,5,10,13,8,6,1,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1265:Equiv.Perm (Fin 15):=⟨![12,10,2,3,4,5,9,13,8,1,6,11,7,0,14],![13,9,2,3,4,5,10,12,8,6,1,11,0,7,14],by decide +kernel,by decide +kernel⟩
def p1266:Equiv.Perm (Fin 15):=⟨![1,10,2,3,4,5,9,6,8,13,12,11,0,7,14],![12,0,2,3,4,5,7,13,8,6,1,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1267:Equiv.Perm (Fin 15):=⟨![1,10,2,3,4,5,9,6,8,13,12,11,7,0,14],![13,0,2,3,4,5,7,12,8,6,1,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1268:Equiv.Perm (Fin 15):=⟨![13,7,2,3,4,5,0,12,8,6,1,11,9,10,14],![6,10,2,3,4,5,9,1,8,12,13,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1269:Equiv.Perm (Fin 15):=⟨![13,7,2,3,4,5,0,12,8,6,1,11,10,9,14],![6,10,2,3,4,5,9,1,8,13,12,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1270:Equiv.Perm (Fin 15):=⟨![10,6,2,3,4,5,1,9,8,7,0,11,13,12,14],![10,6,2,3,4,5,1,9,8,7,0,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1271:Equiv.Perm (Fin 15):=⟨![10,1,2,3,4,5,6,9,8,7,0,11,13,12,14],![10,1,2,3,4,5,6,9,8,7,0,11,13,12,14],by decide +kernel,by decide +kernel⟩
def p1272:Equiv.Perm (Fin 15):=⟨![10,6,2,3,4,5,1,9,8,13,12,11,0,7,14],![12,6,2,3,4,5,1,13,8,7,0,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1273:Equiv.Perm (Fin 15):=⟨![10,1,2,3,4,5,6,9,8,13,12,11,0,7,14],![12,1,2,3,4,5,6,13,8,7,0,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1274:Equiv.Perm (Fin 15):=⟨![13,9,2,3,4,5,10,12,8,7,0,11,1,6,14],![10,12,2,3,4,5,13,9,8,1,6,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1275:Equiv.Perm (Fin 15):=⟨![13,7,2,3,4,5,0,12,8,10,9,11,1,6,14],![6,12,2,3,4,5,13,1,8,10,9,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1276:Equiv.Perm (Fin 15):=⟨![13,7,2,3,4,5,0,12,8,10,9,11,6,1,14],![6,13,2,3,4,5,12,1,8,10,9,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1277:Equiv.Perm (Fin 15):=⟨![13,9,2,3,4,5,10,12,8,0,7,11,1,6,14],![9,12,2,3,4,5,13,10,8,1,6,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1278:Equiv.Perm (Fin 15):=⟨![13,9,2,3,4,5,10,12,8,7,0,11,6,1,14],![10,13,2,3,4,5,12,9,8,1,6,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1279:Equiv.Perm (Fin 15):=⟨![10,12,2,3,4,5,13,9,8,0,7,11,1,6,14],![9,12,2,3,4,5,13,10,8,7,0,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1280:Equiv.Perm (Fin 15):=⟨![10,6,2,3,4,5,1,9,8,13,12,11,7,0,14],![13,6,2,3,4,5,1,12,8,7,0,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1281:Equiv.Perm (Fin 15):=⟨![10,1,2,3,4,5,6,9,8,13,12,11,7,0,14],![13,1,2,3,4,5,6,12,8,7,0,11,10,9,14],by decide +kernel,by decide +kernel⟩
def p1282:Equiv.Perm (Fin 15):=⟨![13,9,2,3,4,5,10,12,8,0,7,11,6,1,14],![9,13,2,3,4,5,12,10,8,1,6,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1283:Equiv.Perm (Fin 15):=⟨![10,12,2,3,4,5,13,9,8,6,1,11,0,7,14],![12,10,2,3,4,5,9,13,8,7,0,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1284:Equiv.Perm (Fin 15):=⟨![13,9,2,3,4,5,10,12,8,6,1,11,0,7,14],![12,10,2,3,4,5,9,13,8,1,6,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1285:Equiv.Perm (Fin 15):=⟨![10,12,2,3,4,5,13,9,8,0,7,11,6,1,14],![9,13,2,3,4,5,12,10,8,7,0,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1286:Equiv.Perm (Fin 15):=⟨![10,12,2,3,4,5,13,9,8,7,0,11,6,1,14],![10,13,2,3,4,5,12,9,8,7,0,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1287:Equiv.Perm (Fin 15):=⟨![10,12,2,3,4,5,13,9,8,7,0,11,1,6,14],![10,12,2,3,4,5,13,9,8,7,0,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1288:Equiv.Perm (Fin 15):=⟨![10,12,2,3,4,5,13,9,8,6,1,11,7,0,14],![13,10,2,3,4,5,9,12,8,7,0,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1289:Equiv.Perm (Fin 15):=⟨![13,9,2,3,4,5,10,12,8,6,1,11,7,0,14],![13,10,2,3,4,5,9,12,8,1,6,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1290:Equiv.Perm (Fin 15):=⟨![13,9,2,3,4,5,10,12,8,1,6,11,0,7,14],![12,9,2,3,4,5,10,13,8,1,6,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1291:Equiv.Perm (Fin 15):=⟨![13,9,2,3,4,5,10,12,8,1,6,11,7,0,14],![13,9,2,3,4,5,10,12,8,1,6,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1292:Equiv.Perm (Fin 15):=⟨![10,12,2,3,4,5,13,9,8,1,6,11,0,7,14],![12,9,2,3,4,5,10,13,8,7,0,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1293:Equiv.Perm (Fin 15):=⟨![10,12,2,3,4,5,13,9,8,1,6,11,7,0,14],![13,9,2,3,4,5,10,12,8,7,0,11,1,6,14],by decide +kernel,by decide +kernel⟩
def p1294:Equiv.Perm (Fin 15):=⟨![13,10,2,3,4,5,9,12,8,7,0,11,1,6,14],![10,12,2,3,4,5,13,9,8,6,1,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1295:Equiv.Perm (Fin 15):=⟨![13,10,2,3,4,5,9,12,8,0,7,11,1,6,14],![9,12,2,3,4,5,13,10,8,6,1,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1296:Equiv.Perm (Fin 15):=⟨![10,13,2,3,4,5,12,9,8,0,7,11,1,6,14],![9,12,2,3,4,5,13,10,8,7,0,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1297:Equiv.Perm (Fin 15):=⟨![13,10,2,3,4,5,9,12,8,7,0,11,6,1,14],![10,13,2,3,4,5,12,9,8,6,1,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1298:Equiv.Perm (Fin 15):=⟨![13,10,2,3,4,5,9,12,8,0,7,11,6,1,14],![9,13,2,3,4,5,12,10,8,6,1,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1299:Equiv.Perm (Fin 15):=⟨![10,13,2,3,4,5,12,9,8,6,1,11,0,7,14],![12,10,2,3,4,5,9,13,8,7,0,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1300:Equiv.Perm (Fin 15):=⟨![13,10,2,3,4,5,9,12,8,6,1,11,0,7,14],![12,10,2,3,4,5,9,13,8,6,1,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1301:Equiv.Perm (Fin 15):=⟨![10,13,2,3,4,5,12,9,8,0,7,11,6,1,14],![9,13,2,3,4,5,12,10,8,7,0,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1302:Equiv.Perm (Fin 15):=⟨![10,13,2,3,4,5,12,9,8,7,0,11,6,1,14],![10,13,2,3,4,5,12,9,8,7,0,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1303:Equiv.Perm (Fin 15):=⟨![10,13,2,3,4,5,12,9,8,7,0,11,1,6,14],![10,12,2,3,4,5,13,9,8,7,0,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1304:Equiv.Perm (Fin 15):=⟨![10,13,2,3,4,5,12,9,8,6,1,11,7,0,14],![13,10,2,3,4,5,9,12,8,7,0,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1305:Equiv.Perm (Fin 15):=⟨![13,10,2,3,4,5,9,12,8,6,1,11,7,0,14],![13,10,2,3,4,5,9,12,8,6,1,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1306:Equiv.Perm (Fin 15):=⟨![13,10,2,3,4,5,9,12,8,1,6,11,0,7,14],![12,9,2,3,4,5,10,13,8,6,1,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1307:Equiv.Perm (Fin 15):=⟨![13,10,2,3,4,5,9,12,8,1,6,11,7,0,14],![13,9,2,3,4,5,10,12,8,6,1,11,7,0,14],by decide +kernel,by decide +kernel⟩
def p1308:Equiv.Perm (Fin 15):=⟨![10,13,2,3,4,5,12,9,8,1,6,11,0,7,14],![12,9,2,3,4,5,10,13,8,7,0,11,6,1,14],by decide +kernel,by decide +kernel⟩
def p1309:Equiv.Perm (Fin 15):=⟨![10,13,2,3,4,5,12,9,8,1,6,11,7,0,14],![13,9,2,3,4,5,10,12,8,7,0,11,6,1,14],by decide +kernel,by decide +kernel⟩
def s0:Finset (Fin 15):={0,1,3,4,6,8,9,12}
def b0:Finset (Sym2 (Fin 15)):={s(0,1),s(0,3),s(0,4),s(0,6),s(0,8),s(0,12),s(1,3),s(1,12),s(3,4),s(3,6),s(3,8),s(3,12),s(4,6),s(4,8),s(4,9),s(4,12),s(6,8),s(6,9),s(6,12),s(8,9),s(8,12)}
def a0_0:DeleteAction s0 b0:=⟨p0.toEmbedding,by decide +kernel,by decide +kernel⟩
def r0_0:Finset (Sym2 (Fin 15)):=∅
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v0_0:smallCliques s0 (fromEdgeSet ((b0\r0_0:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=17:=by decide +kernel
def t0_0:DeletePoint s0 b0 Allowed:=⟨r0_0,by rw [v0_0]; decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l0 (k:ℕ):DeleteWitness s0 b0 Allowed:=⟨a0_0,t0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z0:((b0.powersetCard 0).filter fun R =>
  R.map (l0 (deleteKey R)).action.perm.sym2Map ≠ (l0 (deleteKey R)).point.removed)=∅:=by decide +kernel
def d0:∀F:Finset (Sym2 (Fin 15)), F⊆b0→F.card=21→
  Allowed (smallCliques s0 (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  deleteCertificate_sound s0 b0 21 Allowed deleteKey l0 (by decide +kernel) (by
    intro R hR
    by_contra h
    have hr:R∈(b0.powersetCard 0).filter (fun R=>
      R.map (l0 (deleteKey R)).action.perm.sym2Map ≠ (l0 (deleteKey R)).point.removed):=mem_filter.mpr ⟨hR,h⟩
    rw [z0] at hr
    exact notMem_empty _ hr)
def e0:b0=(s0.sym2.filter fun e=>e∈(fastHost 0).edgeSet):=by decide +kernel
def bp0:BasePoint (fastHost 0) 21 Allowed where
  vertices:=s0
  bound:=by
    intro F hF hc
    apply d0 F ?_ hc
    rw [←fastEdges_eq,←e0] at hF
    exact hF
def s1:Finset (Fin 15):={0,1,3,4,6,8,10,12}
def b1:Finset (Sym2 (Fin 15)):={s(0,1),s(0,3),s(0,4),s(0,6),s(0,8),s(0,10),s(0,12),s(1,3),s(1,10),s(1,12),s(3,4),s(3,6),s(3,8),s(3,10),s(3,12),s(4,6),s(4,8),s(4,12),s(6,8),s(6,12),s(8,12),s(10,12)}
def a1_0:DeleteAction s1 b1:=⟨p0.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_896:DeleteAction s1 b1:=⟨p896.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_897:DeleteAction s1 b1:=⟨p897.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_898:DeleteAction s1 b1:=⟨p898.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_899:DeleteAction s1 b1:=⟨p899.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_900:DeleteAction s1 b1:=⟨p900.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_901:DeleteAction s1 b1:=⟨p901.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_902:DeleteAction s1 b1:=⟨p902.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_903:DeleteAction s1 b1:=⟨p903.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_904:DeleteAction s1 b1:=⟨p904.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_905:DeleteAction s1 b1:=⟨p905.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_906:DeleteAction s1 b1:=⟨p906.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_907:DeleteAction s1 b1:=⟨p907.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_908:DeleteAction s1 b1:=⟨p908.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_909:DeleteAction s1 b1:=⟨p909.toEmbedding,by decide +kernel,by decide +kernel⟩
def a1_910:DeleteAction s1 b1:=⟨p910.toEmbedding,by decide +kernel,by decide +kernel⟩
def r1_0:Finset (Sym2 (Fin 15)):={s(0,1)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1_0:smallCliques s1 (fromEdgeSet ((b1\r1_0:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=17:=by decide +kernel
def t1_0:DeletePoint s1 b1 Allowed:=⟨r1_0,by rw [v1_0]; decide +kernel⟩
def r1_1:Finset (Sym2 (Fin 15)):={s(0,3)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1_1:smallCliques s1 (fromEdgeSet ((b1\r1_1:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=11:=by decide +kernel
def t1_1:DeletePoint s1 b1 Allowed:=⟨r1_1,by rw [v1_1]; decide +kernel⟩
def r1_2:Finset (Sym2 (Fin 15)):={s(0,4)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1_2:smallCliques s1 (fromEdgeSet ((b1\r1_2:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=14:=by decide +kernel
def t1_2:DeletePoint s1 b1 Allowed:=⟨r1_2,by rw [v1_2]; decide +kernel⟩
def r1_3:Finset (Sym2 (Fin 15)):={s(1,10)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1_3:smallCliques s1 (fromEdgeSet ((b1\r1_3:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=17:=by decide +kernel
def t1_3:DeletePoint s1 b1 Allowed:=⟨r1_3,by rw [v1_3]; decide +kernel⟩
def r1_4:Finset (Sym2 (Fin 15)):={s(4,6)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v1_4:smallCliques s1 (fromEdgeSet ((b1\r1_4:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=14:=by decide +kernel
def t1_4:DeletePoint s1 b1 Allowed:=⟨r1_4,by rw [v1_4]; decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l1 (k:ℕ):DeleteWitness s1 b1 Allowed:=(if k<520000270400140608 then (if k<110000012100001331 then (if k<50000002500000125 then (if k<40000001600000064 then ⟨a1_0,t1_0⟩ else ⟨a1_0,t1_1⟩) else (if k<70000004900000343 then ⟨a1_0,t1_2⟩ else (if k<90000008100000729 then ⟨a1_896,t1_2⟩ else ⟨a1_897,t1_2⟩))) else (if k<260000067600017576 then (if k<130000016900002197 then ⟨a1_898,t1_0⟩ else (if k<190000036100006859 then ⟨a1_899,t1_1⟩ else ⟨a1_900,t1_0⟩)) else (if k<280000078400021952 then ⟨a1_0,t1_3⟩ else (if k<500000250000125000 then ⟨a1_901,t1_0⟩ else ⟨a1_900,t1_2⟩)))) else (if k<690000476100328509 then (if k<560000313600175616 then (if k<540000291600157464 then ⟨a1_902,t1_2⟩ else ⟨a1_903,t1_2⟩) else (if k<580000336400195112 then ⟨a1_904,t1_0⟩ else (if k<670000448900300763 then ⟨a1_905,t1_1⟩ else ⟨a1_0,t1_4⟩))) else (if k<1030001060901092727 then (if k<730000532900389017 then ⟨a1_906,t1_4⟩ else (if k<990000980100970299 then ⟨a1_901,t1_2⟩ else ⟨a1_907,t1_4⟩)) else (if k<1330001768902352637 then ⟨a1_908,t1_2⟩ else (if k<1630002656904330747 then ⟨a1_909,t1_2⟩ else ⟨a1_910,t1_0⟩)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z1:((b1.powersetCard 1).filter fun R =>
  R.map (l1 (deleteKey R)).action.perm.sym2Map ≠ (l1 (deleteKey R)).point.removed)=∅:=by decide +kernel
def d1:∀F:Finset (Sym2 (Fin 15)), F⊆b1→F.card=21→
  Allowed (smallCliques s1 (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  deleteCertificate_sound s1 b1 21 Allowed deleteKey l1 (by decide +kernel) (by
    intro R hR
    by_contra h
    have hr:R∈(b1.powersetCard 1).filter (fun R=>
      R.map (l1 (deleteKey R)).action.perm.sym2Map ≠ (l1 (deleteKey R)).point.removed):=mem_filter.mpr ⟨hR,h⟩
    rw [z1] at hr
    exact notMem_empty _ hr)
def e1:b1=(s1.sym2.filter fun e=>e∈(fastHost 0).edgeSet):=by decide +kernel
def bp1:BasePoint (fastHost 0) 21 Allowed where
  vertices:=s1
  bound:=by
    intro F hF hc
    apply d1 F ?_ hc
    rw [←fastEdges_eq,←e1] at hF
    exact hF
def s2:Finset (Fin 15):={0,1,4,5,6,7,9,12}
def b2:Finset (Sym2 (Fin 15)):={s(0,1),s(0,4),s(0,6),s(0,9),s(0,12),s(1,5),s(1,7),s(1,9),s(1,12),s(4,5),s(4,6),s(4,9),s(4,12),s(5,7),s(5,9),s(5,12),s(6,7),s(6,9),s(6,12),s(7,9),s(7,12),s(9,12)}
def a2_0:DeleteAction s2 b2:=⟨p0.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_71:DeleteAction s2 b2:=⟨p71.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_73:DeleteAction s2 b2:=⟨p73.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_75:DeleteAction s2 b2:=⟨p75.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_911:DeleteAction s2 b2:=⟨p911.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_912:DeleteAction s2 b2:=⟨p912.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_913:DeleteAction s2 b2:=⟨p913.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_914:DeleteAction s2 b2:=⟨p914.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_915:DeleteAction s2 b2:=⟨p915.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_916:DeleteAction s2 b2:=⟨p916.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_917:DeleteAction s2 b2:=⟨p917.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_918:DeleteAction s2 b2:=⟨p918.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_919:DeleteAction s2 b2:=⟨p919.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_920:DeleteAction s2 b2:=⟨p920.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_921:DeleteAction s2 b2:=⟨p921.toEmbedding,by decide +kernel,by decide +kernel⟩
def a2_922:DeleteAction s2 b2:=⟨p922.toEmbedding,by decide +kernel,by decide +kernel⟩
def r2_0:Finset (Sym2 (Fin 15)):={s(0,1)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v2_0:smallCliques s2 (fromEdgeSet ((b2\r2_0:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=12:=by decide +kernel
def t2_0:DeletePoint s2 b2 N:=⟨r2_0,by rw [v2_0]; decide +kernel⟩
def r2_1:Finset (Sym2 (Fin 15)):={s(0,4)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v2_1:smallCliques s2 (fromEdgeSet ((b2\r2_1:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=10:=by decide +kernel
def t2_1:DeletePoint s2 b2 N:=⟨r2_1,by rw [v2_1]; decide +kernel⟩
def r2_2:Finset (Sym2 (Fin 15)):={s(0,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v2_2:smallCliques s2 (fromEdgeSet ((b2\r2_2:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=9:=by decide +kernel
def t2_2:DeletePoint s2 b2 N:=⟨r2_2,by rw [v2_2]; decide +kernel⟩
def r2_3:Finset (Sym2 (Fin 15)):={s(9,12)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v2_3:smallCliques s2 (fromEdgeSet ((b2\r2_3:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=4:=by decide +kernel
def t2_3:DeletePoint s2 b2 N:=⟨r2_3,by rw [v2_3]; decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l2 (k:ℕ):DeleteWitness s2 b2 N:=(if k<700000490000343000 then (if k<210000044100009261 then (if k<70000004900000343 then (if k<50000002500000125 then ⟨a2_0,t2_0⟩ else ⟨a2_0,t2_1⟩) else (if k<100000010000001000 then ⟨a2_73,t2_1⟩ else (if k<130000016900002197 then ⟨a2_0,t2_2⟩ else ⟨a2_911,t2_2⟩))) else (if k<280000078400021952 then (if k<230000052900012167 then ⟨a2_71,t2_1⟩ else (if k<250000062500015625 then ⟨a2_75,t2_1⟩ else ⟨a2_71,t2_2⟩)) else (if k<660000435600287496 then ⟨a2_912,t2_2⟩ else (if k<670000448900300763 then ⟨a2_913,t2_0⟩ else ⟨a2_914,t2_1⟩)))) else (if k<980000960400941192 then (if k<830000688900571787 then (if k<730000532900389017 then ⟨a2_913,t2_2⟩ else ⟨a2_915,t2_2⟩) else (if k<850000722500614125 then ⟨a2_916,t2_1⟩ else (if k<880000774400681472 then ⟨a2_917,t2_2⟩ else ⟨a2_918,t2_2⟩))) else (if k<1150001322501520875 then (if k<1000001000001000000 then ⟨a2_919,t2_0⟩ else (if k<1030001060901092727 then ⟨a2_919,t2_2⟩ else ⟨a2_920,t2_2⟩)) else (if k<1180001392401643032 then ⟨a2_921,t2_2⟩ else (if k<1480002190403241792 then ⟨a2_922,t2_2⟩ else ⟨a2_0,t2_3⟩)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z2:((b2.powersetCard 1).filter fun R =>
  R.map (l2 (deleteKey R)).action.perm.sym2Map ≠ (l2 (deleteKey R)).point.removed)=∅:=by decide +kernel
def d2:∀F:Finset (Sym2 (Fin 15)), F⊆b2→F.card=21→
  N (smallCliques s2 (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  deleteCertificate_sound s2 b2 21 N deleteKey l2 (by decide +kernel) (by
    intro R hR
    by_contra h
    have hr:R∈(b2.powersetCard 1).filter (fun R=>
      R.map (l2 (deleteKey R)).action.perm.sym2Map ≠ (l2 (deleteKey R)).point.removed):=mem_filter.mpr ⟨hR,h⟩
    rw [z2] at hr
    exact notMem_empty _ hr)
def e2:b2=(s2.sym2.filter fun e=>e∈(fastHost 1).edgeSet):=by decide +kernel
def bp2:BasePoint (fastHost 1) 21 N where
  vertices:=s2
  bound:=by
    intro F hF hc
    apply d2 F ?_ hc
    rw [←fastEdges_eq,←e2] at hF
    exact hF
def s3:Finset (Fin 15):={0,1,4,5,6,8,9,12}
def b3:Finset (Sym2 (Fin 15)):={s(0,1),s(0,4),s(0,6),s(0,9),s(0,12),s(1,5),s(1,9),s(1,12),s(4,5),s(4,6),s(4,8),s(4,9),s(4,12),s(5,8),s(5,9),s(5,12),s(6,8),s(6,9),s(6,12),s(8,12),s(9,12)}
def a3_0:DeleteAction s3 b3:=⟨p0.toEmbedding,by decide +kernel,by decide +kernel⟩
def r3_0:Finset (Sym2 (Fin 15)):=∅
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v3_0:smallCliques s3 (fromEdgeSet ((b3\r3_0:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=10:=by decide +kernel
def t3_0:DeletePoint s3 b3 N:=⟨r3_0,by rw [v3_0]; decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l3 (k:ℕ):DeleteWitness s3 b3 N:=⟨a3_0,t3_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z3:((b3.powersetCard 0).filter fun R =>
  R.map (l3 (deleteKey R)).action.perm.sym2Map ≠ (l3 (deleteKey R)).point.removed)=∅:=by decide +kernel
def d3:∀F:Finset (Sym2 (Fin 15)), F⊆b3→F.card=21→
  N (smallCliques s3 (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  deleteCertificate_sound s3 b3 21 N deleteKey l3 (by decide +kernel) (by
    intro R hR
    by_contra h
    have hr:R∈(b3.powersetCard 0).filter (fun R=>
      R.map (l3 (deleteKey R)).action.perm.sym2Map ≠ (l3 (deleteKey R)).point.removed):=mem_filter.mpr ⟨hR,h⟩
    rw [z3] at hr
    exact notMem_empty _ hr)
def e3:b3=(s3.sym2.filter fun e=>e∈(fastHost 1).edgeSet):=by decide +kernel
def bp3:BasePoint (fastHost 1) 21 N where
  vertices:=s3
  bound:=by
    intro F hF hc
    apply d3 F ?_ hc
    rw [←fastEdges_eq,←e3] at hF
    exact hF
def s4:Finset (Fin 15):={0,4,5,6,7,8,9,12}
def b4:Finset (Sym2 (Fin 15)):={s(0,4),s(0,6),s(0,9),s(0,12),s(4,5),s(4,6),s(4,8),s(4,9),s(4,12),s(5,7),s(5,8),s(5,9),s(5,12),s(6,7),s(6,8),s(6,9),s(6,12),s(7,8),s(7,9),s(7,12),s(8,12),s(9,12)}
def a4_0:DeleteAction s4 b4:=⟨p0.toEmbedding,by decide +kernel,by decide +kernel⟩
def a4_73:DeleteAction s4 b4:=⟨p73.toEmbedding,by decide +kernel,by decide +kernel⟩
def a4_923:DeleteAction s4 b4:=⟨p923.toEmbedding,by decide +kernel,by decide +kernel⟩
def a4_924:DeleteAction s4 b4:=⟨p924.toEmbedding,by decide +kernel,by decide +kernel⟩
def a4_925:DeleteAction s4 b4:=⟨p925.toEmbedding,by decide +kernel,by decide +kernel⟩
def a4_926:DeleteAction s4 b4:=⟨p926.toEmbedding,by decide +kernel,by decide +kernel⟩
def r4_0:Finset (Sym2 (Fin 15)):={s(0,4)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v4_0:smallCliques s4 (fromEdgeSet ((b4\r4_0:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=9:=by decide +kernel
def t4_0:DeletePoint s4 b4 N:=⟨r4_0,by rw [v4_0]; decide +kernel⟩
def r4_1:Finset (Sym2 (Fin 15)):={s(0,12)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v4_1:smallCliques s4 (fromEdgeSet ((b4\r4_1:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=9:=by decide +kernel
def t4_1:DeletePoint s4 b4 N:=⟨r4_1,by rw [v4_1]; decide +kernel⟩
def r4_2:Finset (Sym2 (Fin 15)):={s(4,5)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v4_2:smallCliques s4 (fromEdgeSet ((b4\r4_2:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=10:=by decide +kernel
def t4_2:DeletePoint s4 b4 N:=⟨r4_2,by rw [v4_2]; decide +kernel⟩
def r4_3:Finset (Sym2 (Fin 15)):={s(4,6)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v4_3:smallCliques s4 (fromEdgeSet ((b4\r4_3:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=8:=by decide +kernel
def t4_3:DeletePoint s4 b4 N:=⟨r4_3,by rw [v4_3]; decide +kernel⟩
def r4_4:Finset (Sym2 (Fin 15)):={s(4,12)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v4_4:smallCliques s4 (fromEdgeSet ((b4\r4_4:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=6:=by decide +kernel
def t4_4:DeletePoint s4 b4 N:=⟨r4_4,by rw [v4_4]; decide +kernel⟩
def r4_5:Finset (Sym2 (Fin 15)):={s(5,7)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v4_5:smallCliques s4 (fromEdgeSet ((b4\r4_5:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=10:=by decide +kernel
def t4_5:DeletePoint s4 b4 N:=⟨r4_5,by rw [v4_5]; decide +kernel⟩
def r4_6:Finset (Sym2 (Fin 15)):={s(5,12)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v4_6:smallCliques s4 (fromEdgeSet ((b4\r4_6:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=8:=by decide +kernel
def t4_6:DeletePoint s4 b4 N:=⟨r4_6,by rw [v4_6]; decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l4 (k:ℕ):DeleteWitness s4 b4 N:=(if k<850000722500614125 then (if k<670000448900300763 then (if k<100000010000001000 then (if k<70000004900000343 then ⟨a4_0,t4_0⟩ else ⟨a4_73,t4_0⟩) else (if k<130000016900002197 then ⟨a4_923,t4_0⟩ else (if k<660000435600287496 then ⟨a4_0,t4_1⟩ else ⟨a4_0,t4_2⟩))) else (if k<730000532900389017 then (if k<690000476100328509 then ⟨a4_0,t4_3⟩ else (if k<700000490000343000 then ⟨a4_924,t4_2⟩ else ⟨a4_924,t4_3⟩)) else (if k<830000688900571787 then ⟨a4_0,t4_4⟩ else (if k<840000705600592704 then ⟨a4_0,t4_5⟩ else ⟨a4_925,t4_5⟩)))) else (if k<1030001060901092727 then (if k<980000960400941192 then (if k<880000774400681472 then ⟨a4_923,t4_2⟩ else ⟨a4_0,t4_6⟩) else (if k<990000980100970299 then ⟨a4_73,t4_2⟩ else (if k<1000001000001000000 then ⟨a4_925,t4_2⟩ else ⟨a4_925,t4_3⟩))) else (if k<1180001392401643032 then (if k<1140001299601481544 then ⟨a4_73,t4_4⟩ else (if k<1150001322501520875 then ⟨a4_924,t4_5⟩ else ⟨a4_926,t4_2⟩)) else (if k<1330001768902352637 then ⟨a4_73,t4_6⟩ else (if k<1480002190403241792 then ⟨a4_924,t4_6⟩ else ⟨a4_923,t4_4⟩)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4:((b4.powersetCard 1).filter fun R =>
  R.map (l4 (deleteKey R)).action.perm.sym2Map ≠ (l4 (deleteKey R)).point.removed)=∅:=by decide +kernel
def d4:∀F:Finset (Sym2 (Fin 15)), F⊆b4→F.card=21→
  N (smallCliques s4 (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  deleteCertificate_sound s4 b4 21 N deleteKey l4 (by decide +kernel) (by
    intro R hR
    by_contra h
    have hr:R∈(b4.powersetCard 1).filter (fun R=>
      R.map (l4 (deleteKey R)).action.perm.sym2Map ≠ (l4 (deleteKey R)).point.removed):=mem_filter.mpr ⟨hR,h⟩
    rw [z4] at hr
    exact notMem_empty _ hr)
def e4:b4=(s4.sym2.filter fun e=>e∈(fastHost 1).edgeSet):=by decide +kernel
def bp4:BasePoint (fastHost 1) 21 N where
  vertices:=s4
  bound:=by
    intro F hF hc
    apply d4 F ?_ hc
    rw [←fastEdges_eq,←e4] at hF
    exact hF
def s5:Finset (Fin 15):={2,4,5,6,7,8,9,12}
def b5:Finset (Sym2 (Fin 15)):={s(2,5),s(2,7),s(2,8),s(4,5),s(4,6),s(4,8),s(4,9),s(4,12),s(5,7),s(5,8),s(5,9),s(5,12),s(6,7),s(6,8),s(6,9),s(6,12),s(7,8),s(7,9),s(7,12),s(8,12),s(9,12)}
def a5_0:DeleteAction s5 b5:=⟨p0.toEmbedding,by decide +kernel,by decide +kernel⟩
def r5_0:Finset (Sym2 (Fin 15)):=∅
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v5_0:smallCliques s5 (fromEdgeSet ((b5\r5_0:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=9:=by decide +kernel
def t5_0:DeletePoint s5 b5 N:=⟨r5_0,by rw [v5_0]; decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l5 (k:ℕ):DeleteWitness s5 b5 N:=⟨a5_0,t5_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5:((b5.powersetCard 0).filter fun R =>
  R.map (l5 (deleteKey R)).action.perm.sym2Map ≠ (l5 (deleteKey R)).point.removed)=∅:=by decide +kernel
def d5:∀F:Finset (Sym2 (Fin 15)), F⊆b5→F.card=21→
  N (smallCliques s5 (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  deleteCertificate_sound s5 b5 21 N deleteKey l5 (by decide +kernel) (by
    intro R hR
    by_contra h
    have hr:R∈(b5.powersetCard 0).filter (fun R=>
      R.map (l5 (deleteKey R)).action.perm.sym2Map ≠ (l5 (deleteKey R)).point.removed):=mem_filter.mpr ⟨hR,h⟩
    rw [z5] at hr
    exact notMem_empty _ hr)
def e5:b5=(s5.sym2.filter fun e=>e∈(fastHost 1).edgeSet):=by decide +kernel
def bp5:BasePoint (fastHost 1) 21 N where
  vertices:=s5
  bound:=by
    intro F hF hc
    apply d5 F ?_ hc
    rw [←fastEdges_eq,←e5] at hF
    exact hF
def s6:Finset (Fin 15):={0,1,6,7,9,10,12,13}
def b6:Finset (Sym2 (Fin 15)):={s(0,1),s(0,6),s(0,9),s(0,10),s(0,12),s(0,13),s(1,7),s(1,9),s(1,10),s(1,12),s(1,13),s(6,7),s(6,9),s(6,10),s(6,12),s(6,13),s(7,9),s(7,10),s(7,12),s(7,13),s(9,12),s(9,13),s(10,12),s(10,13)}
def a6_0:DeleteAction s6 b6:=⟨p0.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_927:DeleteAction s6 b6:=⟨p927.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_928:DeleteAction s6 b6:=⟨p928.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_929:DeleteAction s6 b6:=⟨p929.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_930:DeleteAction s6 b6:=⟨p930.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_931:DeleteAction s6 b6:=⟨p931.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_932:DeleteAction s6 b6:=⟨p932.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_933:DeleteAction s6 b6:=⟨p933.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_934:DeleteAction s6 b6:=⟨p934.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_935:DeleteAction s6 b6:=⟨p935.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_936:DeleteAction s6 b6:=⟨p936.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_937:DeleteAction s6 b6:=⟨p937.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_938:DeleteAction s6 b6:=⟨p938.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_939:DeleteAction s6 b6:=⟨p939.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_940:DeleteAction s6 b6:=⟨p940.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_941:DeleteAction s6 b6:=⟨p941.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_942:DeleteAction s6 b6:=⟨p942.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_943:DeleteAction s6 b6:=⟨p943.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_944:DeleteAction s6 b6:=⟨p944.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_945:DeleteAction s6 b6:=⟨p945.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_946:DeleteAction s6 b6:=⟨p946.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_947:DeleteAction s6 b6:=⟨p947.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_948:DeleteAction s6 b6:=⟨p948.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_949:DeleteAction s6 b6:=⟨p949.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_950:DeleteAction s6 b6:=⟨p950.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_951:DeleteAction s6 b6:=⟨p951.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_952:DeleteAction s6 b6:=⟨p952.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_953:DeleteAction s6 b6:=⟨p953.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_954:DeleteAction s6 b6:=⟨p954.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_955:DeleteAction s6 b6:=⟨p955.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_956:DeleteAction s6 b6:=⟨p956.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_957:DeleteAction s6 b6:=⟨p957.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_958:DeleteAction s6 b6:=⟨p958.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_959:DeleteAction s6 b6:=⟨p959.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_960:DeleteAction s6 b6:=⟨p960.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_961:DeleteAction s6 b6:=⟨p961.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_962:DeleteAction s6 b6:=⟨p962.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_963:DeleteAction s6 b6:=⟨p963.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_964:DeleteAction s6 b6:=⟨p964.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_965:DeleteAction s6 b6:=⟨p965.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_966:DeleteAction s6 b6:=⟨p966.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_967:DeleteAction s6 b6:=⟨p967.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_968:DeleteAction s6 b6:=⟨p968.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_969:DeleteAction s6 b6:=⟨p969.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_970:DeleteAction s6 b6:=⟨p970.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_971:DeleteAction s6 b6:=⟨p971.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_972:DeleteAction s6 b6:=⟨p972.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_973:DeleteAction s6 b6:=⟨p973.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_974:DeleteAction s6 b6:=⟨p974.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_975:DeleteAction s6 b6:=⟨p975.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_976:DeleteAction s6 b6:=⟨p976.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_977:DeleteAction s6 b6:=⟨p977.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_978:DeleteAction s6 b6:=⟨p978.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_979:DeleteAction s6 b6:=⟨p979.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_980:DeleteAction s6 b6:=⟨p980.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_981:DeleteAction s6 b6:=⟨p981.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_982:DeleteAction s6 b6:=⟨p982.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_983:DeleteAction s6 b6:=⟨p983.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_984:DeleteAction s6 b6:=⟨p984.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_985:DeleteAction s6 b6:=⟨p985.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_986:DeleteAction s6 b6:=⟨p986.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_987:DeleteAction s6 b6:=⟨p987.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_988:DeleteAction s6 b6:=⟨p988.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_989:DeleteAction s6 b6:=⟨p989.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_990:DeleteAction s6 b6:=⟨p990.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_991:DeleteAction s6 b6:=⟨p991.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_992:DeleteAction s6 b6:=⟨p992.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_993:DeleteAction s6 b6:=⟨p993.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_994:DeleteAction s6 b6:=⟨p994.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_995:DeleteAction s6 b6:=⟨p995.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_996:DeleteAction s6 b6:=⟨p996.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_997:DeleteAction s6 b6:=⟨p997.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_998:DeleteAction s6 b6:=⟨p998.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_999:DeleteAction s6 b6:=⟨p999.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1000:DeleteAction s6 b6:=⟨p1000.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1001:DeleteAction s6 b6:=⟨p1001.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1002:DeleteAction s6 b6:=⟨p1002.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1003:DeleteAction s6 b6:=⟨p1003.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1004:DeleteAction s6 b6:=⟨p1004.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1005:DeleteAction s6 b6:=⟨p1005.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1006:DeleteAction s6 b6:=⟨p1006.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1007:DeleteAction s6 b6:=⟨p1007.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1008:DeleteAction s6 b6:=⟨p1008.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1009:DeleteAction s6 b6:=⟨p1009.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1010:DeleteAction s6 b6:=⟨p1010.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1011:DeleteAction s6 b6:=⟨p1011.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1012:DeleteAction s6 b6:=⟨p1012.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1013:DeleteAction s6 b6:=⟨p1013.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1014:DeleteAction s6 b6:=⟨p1014.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1015:DeleteAction s6 b6:=⟨p1015.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1016:DeleteAction s6 b6:=⟨p1016.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1017:DeleteAction s6 b6:=⟨p1017.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1018:DeleteAction s6 b6:=⟨p1018.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1019:DeleteAction s6 b6:=⟨p1019.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1020:DeleteAction s6 b6:=⟨p1020.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1021:DeleteAction s6 b6:=⟨p1021.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1022:DeleteAction s6 b6:=⟨p1022.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1023:DeleteAction s6 b6:=⟨p1023.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1024:DeleteAction s6 b6:=⟨p1024.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1025:DeleteAction s6 b6:=⟨p1025.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1026:DeleteAction s6 b6:=⟨p1026.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1027:DeleteAction s6 b6:=⟨p1027.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1028:DeleteAction s6 b6:=⟨p1028.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1029:DeleteAction s6 b6:=⟨p1029.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1030:DeleteAction s6 b6:=⟨p1030.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1031:DeleteAction s6 b6:=⟨p1031.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1032:DeleteAction s6 b6:=⟨p1032.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1033:DeleteAction s6 b6:=⟨p1033.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1034:DeleteAction s6 b6:=⟨p1034.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1035:DeleteAction s6 b6:=⟨p1035.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1036:DeleteAction s6 b6:=⟨p1036.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1037:DeleteAction s6 b6:=⟨p1037.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1038:DeleteAction s6 b6:=⟨p1038.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1039:DeleteAction s6 b6:=⟨p1039.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1040:DeleteAction s6 b6:=⟨p1040.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1041:DeleteAction s6 b6:=⟨p1041.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1042:DeleteAction s6 b6:=⟨p1042.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1043:DeleteAction s6 b6:=⟨p1043.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1044:DeleteAction s6 b6:=⟨p1044.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1045:DeleteAction s6 b6:=⟨p1045.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1046:DeleteAction s6 b6:=⟨p1046.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1047:DeleteAction s6 b6:=⟨p1047.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1048:DeleteAction s6 b6:=⟨p1048.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1049:DeleteAction s6 b6:=⟨p1049.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1050:DeleteAction s6 b6:=⟨p1050.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1051:DeleteAction s6 b6:=⟨p1051.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1052:DeleteAction s6 b6:=⟨p1052.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1053:DeleteAction s6 b6:=⟨p1053.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1054:DeleteAction s6 b6:=⟨p1054.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1055:DeleteAction s6 b6:=⟨p1055.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1056:DeleteAction s6 b6:=⟨p1056.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1057:DeleteAction s6 b6:=⟨p1057.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1058:DeleteAction s6 b6:=⟨p1058.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1059:DeleteAction s6 b6:=⟨p1059.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1060:DeleteAction s6 b6:=⟨p1060.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1061:DeleteAction s6 b6:=⟨p1061.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1062:DeleteAction s6 b6:=⟨p1062.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1063:DeleteAction s6 b6:=⟨p1063.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1064:DeleteAction s6 b6:=⟨p1064.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1065:DeleteAction s6 b6:=⟨p1065.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1066:DeleteAction s6 b6:=⟨p1066.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1067:DeleteAction s6 b6:=⟨p1067.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1068:DeleteAction s6 b6:=⟨p1068.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1069:DeleteAction s6 b6:=⟨p1069.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1070:DeleteAction s6 b6:=⟨p1070.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1071:DeleteAction s6 b6:=⟨p1071.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1072:DeleteAction s6 b6:=⟨p1072.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1073:DeleteAction s6 b6:=⟨p1073.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1074:DeleteAction s6 b6:=⟨p1074.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1075:DeleteAction s6 b6:=⟨p1075.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1076:DeleteAction s6 b6:=⟨p1076.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1077:DeleteAction s6 b6:=⟨p1077.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1078:DeleteAction s6 b6:=⟨p1078.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1079:DeleteAction s6 b6:=⟨p1079.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1080:DeleteAction s6 b6:=⟨p1080.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1081:DeleteAction s6 b6:=⟨p1081.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1082:DeleteAction s6 b6:=⟨p1082.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1083:DeleteAction s6 b6:=⟨p1083.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1084:DeleteAction s6 b6:=⟨p1084.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1085:DeleteAction s6 b6:=⟨p1085.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1086:DeleteAction s6 b6:=⟨p1086.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1087:DeleteAction s6 b6:=⟨p1087.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1088:DeleteAction s6 b6:=⟨p1088.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1089:DeleteAction s6 b6:=⟨p1089.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1090:DeleteAction s6 b6:=⟨p1090.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1091:DeleteAction s6 b6:=⟨p1091.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1092:DeleteAction s6 b6:=⟨p1092.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1093:DeleteAction s6 b6:=⟨p1093.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1094:DeleteAction s6 b6:=⟨p1094.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1095:DeleteAction s6 b6:=⟨p1095.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1096:DeleteAction s6 b6:=⟨p1096.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1097:DeleteAction s6 b6:=⟨p1097.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1098:DeleteAction s6 b6:=⟨p1098.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1099:DeleteAction s6 b6:=⟨p1099.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1100:DeleteAction s6 b6:=⟨p1100.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1101:DeleteAction s6 b6:=⟨p1101.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1102:DeleteAction s6 b6:=⟨p1102.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1103:DeleteAction s6 b6:=⟨p1103.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1104:DeleteAction s6 b6:=⟨p1104.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1105:DeleteAction s6 b6:=⟨p1105.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1106:DeleteAction s6 b6:=⟨p1106.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1107:DeleteAction s6 b6:=⟨p1107.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1108:DeleteAction s6 b6:=⟨p1108.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1109:DeleteAction s6 b6:=⟨p1109.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1110:DeleteAction s6 b6:=⟨p1110.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1111:DeleteAction s6 b6:=⟨p1111.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1112:DeleteAction s6 b6:=⟨p1112.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1113:DeleteAction s6 b6:=⟨p1113.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1114:DeleteAction s6 b6:=⟨p1114.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1115:DeleteAction s6 b6:=⟨p1115.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1116:DeleteAction s6 b6:=⟨p1116.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1117:DeleteAction s6 b6:=⟨p1117.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1118:DeleteAction s6 b6:=⟨p1118.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1119:DeleteAction s6 b6:=⟨p1119.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1120:DeleteAction s6 b6:=⟨p1120.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1121:DeleteAction s6 b6:=⟨p1121.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1122:DeleteAction s6 b6:=⟨p1122.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1123:DeleteAction s6 b6:=⟨p1123.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1124:DeleteAction s6 b6:=⟨p1124.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1125:DeleteAction s6 b6:=⟨p1125.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1126:DeleteAction s6 b6:=⟨p1126.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1127:DeleteAction s6 b6:=⟨p1127.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1128:DeleteAction s6 b6:=⟨p1128.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1129:DeleteAction s6 b6:=⟨p1129.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1130:DeleteAction s6 b6:=⟨p1130.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1131:DeleteAction s6 b6:=⟨p1131.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1132:DeleteAction s6 b6:=⟨p1132.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1133:DeleteAction s6 b6:=⟨p1133.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1134:DeleteAction s6 b6:=⟨p1134.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1135:DeleteAction s6 b6:=⟨p1135.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1136:DeleteAction s6 b6:=⟨p1136.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1137:DeleteAction s6 b6:=⟨p1137.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1138:DeleteAction s6 b6:=⟨p1138.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1139:DeleteAction s6 b6:=⟨p1139.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1140:DeleteAction s6 b6:=⟨p1140.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1141:DeleteAction s6 b6:=⟨p1141.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1142:DeleteAction s6 b6:=⟨p1142.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1143:DeleteAction s6 b6:=⟨p1143.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1144:DeleteAction s6 b6:=⟨p1144.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1145:DeleteAction s6 b6:=⟨p1145.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1146:DeleteAction s6 b6:=⟨p1146.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1147:DeleteAction s6 b6:=⟨p1147.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1148:DeleteAction s6 b6:=⟨p1148.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1149:DeleteAction s6 b6:=⟨p1149.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1150:DeleteAction s6 b6:=⟨p1150.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1151:DeleteAction s6 b6:=⟨p1151.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1152:DeleteAction s6 b6:=⟨p1152.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1153:DeleteAction s6 b6:=⟨p1153.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1154:DeleteAction s6 b6:=⟨p1154.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1155:DeleteAction s6 b6:=⟨p1155.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1156:DeleteAction s6 b6:=⟨p1156.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1157:DeleteAction s6 b6:=⟨p1157.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1158:DeleteAction s6 b6:=⟨p1158.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1159:DeleteAction s6 b6:=⟨p1159.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1160:DeleteAction s6 b6:=⟨p1160.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1161:DeleteAction s6 b6:=⟨p1161.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1162:DeleteAction s6 b6:=⟨p1162.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1163:DeleteAction s6 b6:=⟨p1163.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1164:DeleteAction s6 b6:=⟨p1164.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1165:DeleteAction s6 b6:=⟨p1165.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1166:DeleteAction s6 b6:=⟨p1166.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1167:DeleteAction s6 b6:=⟨p1167.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1168:DeleteAction s6 b6:=⟨p1168.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1169:DeleteAction s6 b6:=⟨p1169.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1170:DeleteAction s6 b6:=⟨p1170.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1171:DeleteAction s6 b6:=⟨p1171.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1172:DeleteAction s6 b6:=⟨p1172.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1173:DeleteAction s6 b6:=⟨p1173.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1174:DeleteAction s6 b6:=⟨p1174.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1175:DeleteAction s6 b6:=⟨p1175.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1176:DeleteAction s6 b6:=⟨p1176.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1177:DeleteAction s6 b6:=⟨p1177.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1178:DeleteAction s6 b6:=⟨p1178.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1179:DeleteAction s6 b6:=⟨p1179.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1180:DeleteAction s6 b6:=⟨p1180.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1181:DeleteAction s6 b6:=⟨p1181.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1182:DeleteAction s6 b6:=⟨p1182.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1183:DeleteAction s6 b6:=⟨p1183.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1184:DeleteAction s6 b6:=⟨p1184.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1185:DeleteAction s6 b6:=⟨p1185.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1186:DeleteAction s6 b6:=⟨p1186.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1187:DeleteAction s6 b6:=⟨p1187.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1188:DeleteAction s6 b6:=⟨p1188.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1189:DeleteAction s6 b6:=⟨p1189.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1190:DeleteAction s6 b6:=⟨p1190.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1191:DeleteAction s6 b6:=⟨p1191.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1192:DeleteAction s6 b6:=⟨p1192.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1193:DeleteAction s6 b6:=⟨p1193.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1194:DeleteAction s6 b6:=⟨p1194.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1195:DeleteAction s6 b6:=⟨p1195.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1196:DeleteAction s6 b6:=⟨p1196.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1197:DeleteAction s6 b6:=⟨p1197.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1198:DeleteAction s6 b6:=⟨p1198.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1199:DeleteAction s6 b6:=⟨p1199.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1200:DeleteAction s6 b6:=⟨p1200.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1201:DeleteAction s6 b6:=⟨p1201.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1202:DeleteAction s6 b6:=⟨p1202.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1203:DeleteAction s6 b6:=⟨p1203.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1204:DeleteAction s6 b6:=⟨p1204.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1205:DeleteAction s6 b6:=⟨p1205.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1206:DeleteAction s6 b6:=⟨p1206.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1207:DeleteAction s6 b6:=⟨p1207.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1208:DeleteAction s6 b6:=⟨p1208.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1209:DeleteAction s6 b6:=⟨p1209.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1210:DeleteAction s6 b6:=⟨p1210.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1211:DeleteAction s6 b6:=⟨p1211.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1212:DeleteAction s6 b6:=⟨p1212.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1213:DeleteAction s6 b6:=⟨p1213.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1214:DeleteAction s6 b6:=⟨p1214.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1215:DeleteAction s6 b6:=⟨p1215.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1216:DeleteAction s6 b6:=⟨p1216.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1217:DeleteAction s6 b6:=⟨p1217.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1218:DeleteAction s6 b6:=⟨p1218.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1219:DeleteAction s6 b6:=⟨p1219.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1220:DeleteAction s6 b6:=⟨p1220.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1221:DeleteAction s6 b6:=⟨p1221.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1222:DeleteAction s6 b6:=⟨p1222.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1223:DeleteAction s6 b6:=⟨p1223.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1224:DeleteAction s6 b6:=⟨p1224.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1225:DeleteAction s6 b6:=⟨p1225.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1226:DeleteAction s6 b6:=⟨p1226.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1227:DeleteAction s6 b6:=⟨p1227.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1228:DeleteAction s6 b6:=⟨p1228.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1229:DeleteAction s6 b6:=⟨p1229.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1230:DeleteAction s6 b6:=⟨p1230.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1231:DeleteAction s6 b6:=⟨p1231.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1232:DeleteAction s6 b6:=⟨p1232.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1233:DeleteAction s6 b6:=⟨p1233.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1234:DeleteAction s6 b6:=⟨p1234.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1235:DeleteAction s6 b6:=⟨p1235.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1236:DeleteAction s6 b6:=⟨p1236.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1237:DeleteAction s6 b6:=⟨p1237.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1238:DeleteAction s6 b6:=⟨p1238.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1239:DeleteAction s6 b6:=⟨p1239.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1240:DeleteAction s6 b6:=⟨p1240.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1241:DeleteAction s6 b6:=⟨p1241.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1242:DeleteAction s6 b6:=⟨p1242.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1243:DeleteAction s6 b6:=⟨p1243.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1244:DeleteAction s6 b6:=⟨p1244.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1245:DeleteAction s6 b6:=⟨p1245.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1246:DeleteAction s6 b6:=⟨p1246.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1247:DeleteAction s6 b6:=⟨p1247.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1248:DeleteAction s6 b6:=⟨p1248.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1249:DeleteAction s6 b6:=⟨p1249.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1250:DeleteAction s6 b6:=⟨p1250.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1251:DeleteAction s6 b6:=⟨p1251.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1252:DeleteAction s6 b6:=⟨p1252.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1253:DeleteAction s6 b6:=⟨p1253.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1254:DeleteAction s6 b6:=⟨p1254.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1255:DeleteAction s6 b6:=⟨p1255.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1256:DeleteAction s6 b6:=⟨p1256.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1257:DeleteAction s6 b6:=⟨p1257.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1258:DeleteAction s6 b6:=⟨p1258.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1259:DeleteAction s6 b6:=⟨p1259.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1260:DeleteAction s6 b6:=⟨p1260.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1261:DeleteAction s6 b6:=⟨p1261.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1262:DeleteAction s6 b6:=⟨p1262.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1263:DeleteAction s6 b6:=⟨p1263.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1264:DeleteAction s6 b6:=⟨p1264.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1265:DeleteAction s6 b6:=⟨p1265.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1266:DeleteAction s6 b6:=⟨p1266.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1267:DeleteAction s6 b6:=⟨p1267.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1268:DeleteAction s6 b6:=⟨p1268.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1269:DeleteAction s6 b6:=⟨p1269.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1270:DeleteAction s6 b6:=⟨p1270.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1271:DeleteAction s6 b6:=⟨p1271.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1272:DeleteAction s6 b6:=⟨p1272.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1273:DeleteAction s6 b6:=⟨p1273.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1274:DeleteAction s6 b6:=⟨p1274.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1275:DeleteAction s6 b6:=⟨p1275.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1276:DeleteAction s6 b6:=⟨p1276.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1277:DeleteAction s6 b6:=⟨p1277.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1278:DeleteAction s6 b6:=⟨p1278.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1279:DeleteAction s6 b6:=⟨p1279.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1280:DeleteAction s6 b6:=⟨p1280.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1281:DeleteAction s6 b6:=⟨p1281.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1282:DeleteAction s6 b6:=⟨p1282.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1283:DeleteAction s6 b6:=⟨p1283.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1284:DeleteAction s6 b6:=⟨p1284.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1285:DeleteAction s6 b6:=⟨p1285.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1286:DeleteAction s6 b6:=⟨p1286.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1287:DeleteAction s6 b6:=⟨p1287.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1288:DeleteAction s6 b6:=⟨p1288.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1289:DeleteAction s6 b6:=⟨p1289.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1290:DeleteAction s6 b6:=⟨p1290.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1291:DeleteAction s6 b6:=⟨p1291.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1292:DeleteAction s6 b6:=⟨p1292.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1293:DeleteAction s6 b6:=⟨p1293.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1294:DeleteAction s6 b6:=⟨p1294.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1295:DeleteAction s6 b6:=⟨p1295.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1296:DeleteAction s6 b6:=⟨p1296.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1297:DeleteAction s6 b6:=⟨p1297.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1298:DeleteAction s6 b6:=⟨p1298.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1299:DeleteAction s6 b6:=⟨p1299.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1300:DeleteAction s6 b6:=⟨p1300.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1301:DeleteAction s6 b6:=⟨p1301.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1302:DeleteAction s6 b6:=⟨p1302.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1303:DeleteAction s6 b6:=⟨p1303.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1304:DeleteAction s6 b6:=⟨p1304.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1305:DeleteAction s6 b6:=⟨p1305.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1306:DeleteAction s6 b6:=⟨p1306.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1307:DeleteAction s6 b6:=⟨p1307.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1308:DeleteAction s6 b6:=⟨p1308.toEmbedding,by decide +kernel,by decide +kernel⟩
def a6_1309:DeleteAction s6 b6:=⟨p1309.toEmbedding,by decide +kernel,by decide +kernel⟩
def r6_0:Finset (Sym2 (Fin 15)):={s(0,1),s(0,6),s(0,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_0:smallCliques s6 (fromEdgeSet ((b6\r6_0:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=8:=by decide +kernel
def t6_0:DeletePoint s6 b6 N:=⟨r6_0,by rw [v6_0]; decide +kernel⟩
def r6_1:Finset (Sym2 (Fin 15)):={s(0,1),s(0,9),s(0,12)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_1:smallCliques s6 (fromEdgeSet ((b6\r6_1:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=9:=by decide +kernel
def t6_1:DeletePoint s6 b6 N:=⟨r6_1,by rw [v6_1]; decide +kernel⟩
def r6_2:Finset (Sym2 (Fin 15)):={s(0,1),s(0,6),s(1,7)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_2:smallCliques s6 (fromEdgeSet ((b6\r6_2:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=4:=by decide +kernel
def t6_2:DeletePoint s6 b6 N:=⟨r6_2,by rw [v6_2]; decide +kernel⟩
def r6_3:Finset (Sym2 (Fin 15)):={s(0,1),s(0,9),s(1,7)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_3:smallCliques s6 (fromEdgeSet ((b6\r6_3:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=6:=by decide +kernel
def t6_3:DeletePoint s6 b6 N:=⟨r6_3,by rw [v6_3]; decide +kernel⟩
def r6_4:Finset (Sym2 (Fin 15)):={s(0,6),s(0,9),s(1,7)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_4:smallCliques s6 (fromEdgeSet ((b6\r6_4:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=6:=by decide +kernel
def t6_4:DeletePoint s6 b6 N:=⟨r6_4,by rw [v6_4]; decide +kernel⟩
def r6_5:Finset (Sym2 (Fin 15)):={s(0,9),s(0,10),s(1,7)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_5:smallCliques s6 (fromEdgeSet ((b6\r6_5:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=4:=by decide +kernel
def t6_5:DeletePoint s6 b6 N:=⟨r6_5,by rw [v6_5]; decide +kernel⟩
def r6_6:Finset (Sym2 (Fin 15)):={s(0,9),s(0,12),s(1,7)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_6:smallCliques s6 (fromEdgeSet ((b6\r6_6:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=6:=by decide +kernel
def t6_6:DeletePoint s6 b6 N:=⟨r6_6,by rw [v6_6]; decide +kernel⟩
def r6_7:Finset (Sym2 (Fin 15)):={s(0,1),s(0,9),s(1,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_7:smallCliques s6 (fromEdgeSet ((b6\r6_7:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=8:=by decide +kernel
def t6_7:DeletePoint s6 b6 N:=⟨r6_7,by rw [v6_7]; decide +kernel⟩
def r6_8:Finset (Sym2 (Fin 15)):={s(0,6),s(0,9),s(1,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_8:smallCliques s6 (fromEdgeSet ((b6\r6_8:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=8:=by decide +kernel
def t6_8:DeletePoint s6 b6 N:=⟨r6_8,by rw [v6_8]; decide +kernel⟩
def r6_9:Finset (Sym2 (Fin 15)):={s(0,6),s(0,10),s(1,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_9:smallCliques s6 (fromEdgeSet ((b6\r6_9:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=6:=by decide +kernel
def t6_9:DeletePoint s6 b6 N:=⟨r6_9,by rw [v6_9]; decide +kernel⟩
def r6_10:Finset (Sym2 (Fin 15)):={s(0,1),s(0,12),s(1,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_10:smallCliques s6 (fromEdgeSet ((b6\r6_10:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=8:=by decide +kernel
def t6_10:DeletePoint s6 b6 N:=⟨r6_10,by rw [v6_10]; decide +kernel⟩
def r6_11:Finset (Sym2 (Fin 15)):={s(0,6),s(0,12),s(1,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_11:smallCliques s6 (fromEdgeSet ((b6\r6_11:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=7:=by decide +kernel
def t6_11:DeletePoint s6 b6 N:=⟨r6_11,by rw [v6_11]; decide +kernel⟩
def r6_12:Finset (Sym2 (Fin 15)):={s(0,12),s(0,13),s(1,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_12:smallCliques s6 (fromEdgeSet ((b6\r6_12:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=6:=by decide +kernel
def t6_12:DeletePoint s6 b6 N:=⟨r6_12,by rw [v6_12]; decide +kernel⟩
def r6_13:Finset (Sym2 (Fin 15)):={s(0,10),s(1,9),s(6,7)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_13:smallCliques s6 (fromEdgeSet ((b6\r6_13:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=4:=by decide +kernel
def t6_13:DeletePoint s6 b6 N:=⟨r6_13,by rw [v6_13]; decide +kernel⟩
def r6_14:Finset (Sym2 (Fin 15)):={s(0,12),s(1,9),s(6,7)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_14:smallCliques s6 (fromEdgeSet ((b6\r6_14:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=5:=by decide +kernel
def t6_14:DeletePoint s6 b6 N:=⟨r6_14,by rw [v6_14]; decide +kernel⟩
def r6_15:Finset (Sym2 (Fin 15)):={s(0,12),s(1,10),s(6,9)}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def v6_15:smallCliques s6 (fromEdgeSet ((b6\r6_15:Finset (Sym2 (Fin 15))):Set (Sym2 (Fin 15)))) 4=6:=by decide +kernel
def t6_15:DeletePoint s6 b6 N:=⟨r6_15,by rw [v6_15]; decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def l6 (k:ℕ):DeleteWitness s6 b6 N:=(if k<2270002441102715803 then (if k<1510001483501701127 then (if k<1280001356001561904 then (if k<630000140100032487 then (if k<470000082500015911 then (if k<390000072900014919 then (if k<320000058200012518 then (if k<260000030000003752 then (if k<230000022500002339 then (if k<200000017400001682 then ⟨a6_0,t6_0⟩ else (if k<220000022200002548 then ⟨a6_927,t6_0⟩ else ⟨a6_928,t6_0⟩)) else (if k<250000027300003205 then (if k<230000024900003095 then ⟨a6_929,t6_0⟩ else ⟨a6_930,t6_0⟩) else (if k<260000029400003536 then ⟨a6_0,t6_1⟩ else ⟨a6_927,t6_1⟩))) else (if k<300000031800003540 then (if k<280000027000002674 then (if k<270000032100004083 then ⟨a6_931,t6_1⟩ else ⟨a6_932,t6_1⟩) else (if k<290000036900004949 then ⟨a6_933,t6_0⟩ else ⟨a6_934,t6_0⟩)) else (if k<310000034500004087 then (if k<310000033900003871 then ⟨a6_935,t6_1⟩ else ⟨a6_936,t6_1⟩) else (if k<320000036600004418 then ⟨a6_937,t6_1⟩ else ⟨a6_938,t6_1⟩)))) else (if k<370000046500005941 then (if k<350000041700005075 then (if k<340000041400005284 then (if k<340000039000004528 then ⟨a6_0,t6_2⟩ else ⟨a6_939,t6_0⟩) else (if k<340000067800015976 then ⟨a6_940,t6_0⟩ else ⟨a6_941,t6_3⟩)) else (if k<350000072900017927 then (if k<350000063300013175 then ⟨a6_942,t6_0⟩ else ⟨a6_0,t6_3⟩) else (if k<360000065400013506 then ⟨a6_943,t6_3⟩ else ⟨a6_927,t6_3⟩))) else (if k<380000070200014372 then (if k<370000083700022303 then (if k<370000072900016633 then ⟨a6_944,t6_0⟩ else ⟨a6_0,t6_7⟩) else (if k<380000048600006272 then ⟨a6_945,t6_3⟩ else ⟨a6_946,t6_0⟩)) else (if k<380000078000018584 then (if k<380000075000016964 then ⟨a6_928,t6_3⟩ else ⟨a6_929,t6_8⟩) else (if k<380000089400024740 then ⟨a6_947,t6_8⟩ else ⟨a6_948,t6_3⟩))))) else (if k<430000095700024157 then (if k<410000090900023291 then (if k<400000088800022960 then (if k<400000067800013510 then (if k<390000080100018915 then ⟨a6_930,t6_3⟩ else ⟨a6_927,t6_7⟩) else (if k<400000079800017830 then ⟨a6_0,t6_4⟩ else ⟨a6_0,t6_10⟩)) else (if k<410000082500018377 then (if k<410000069900013841 then ⟨a6_928,t6_10⟩ else ⟨a6_927,t6_4⟩) else (if k<410000084900019781 then ⟨a6_931,t6_10⟩ else ⟨a6_927,t6_10⟩))) else (if k<420000096600025728 then (if k<420000077400016968 then (if k<410000094500025397 then ⟨a6_949,t6_10⟩ else ⟨a6_930,t6_10⟩) else (if k<420000087600020328 then ⟨a6_0,t6_8⟩ else ⟨a6_932,t6_10⟩)) else (if k<430000079500017299 then (if k<430000074700014707 then ⟨a6_950,t6_10⟩ else ⟨a6_928,t6_4⟩) else (if k<430000082500018919 then ⟨a6_0,t6_9⟩ else ⟨a6_927,t6_9⟩)))) else (if k<450000104100027141 then (if k<440000098400024704 then (if k<440000077400015254 then (if k<440000075000014498 then ⟨a6_928,t6_7⟩ else ⟨a6_0,t6_5⟩) else (if k<440000084600019250 then ⟨a6_930,t6_4⟩ else ⟨a6_927,t6_8⟩)) else (if k<450000084300018165 then (if k<440000101400026594 then ⟨a6_934,t6_8⟩ else ⟨a6_951,t6_8⟩) else (if k<450000093300023295 then ⟨a6_0,t6_11⟩ else ⟨a6_928,t6_11⟩))) else (if k<460000089400020116 then (if k<460000084600017956 then (if k<460000079800015364 then ⟨a6_930,t6_7⟩ else ⟨a6_0,t6_6⟩) else (if k<460000087000018712 then ⟨a6_952,t6_3⟩ else ⟨a6_931,t6_11⟩)) else (if k<460000099000025732 then (if k<460000095400023626 then ⟨a6_927,t6_11⟩ else ⟨a6_949,t6_11⟩) else (if k<470000081900015695 then ⟨a6_930,t6_11⟩ else ⟨a6_927,t6_6⟩)))))) else (if k<530000130500033209 then (if k<500000096600021104 then (if k<490000091500019153 then (if k<470000101100026063 then (if k<470000089700019907 then ⟨a6_931,t6_6⟩ else (if k<470000092100020663 then ⟨a6_953,t6_3⟩ else ⟨a6_932,t6_11⟩)) else (if k<480000089400018822 then (if k<480000084600016242 then ⟨a6_950,t6_11⟩ else ⟨a6_932,t6_6⟩) else (if k<480000100200024492 then ⟨a6_929,t6_10⟩ else ⟨a6_928,t6_8⟩))) else (if k<490000102900025039 then (if k<490000094500020773 then (if k<490000092100019369 then ⟨a6_929,t6_11⟩ else ⟨a6_954,t6_10⟩) else (if k<490000100500024283 then ⟨a6_947,t6_11⟩ else ⟨a6_928,t6_12⟩)) else (if k<500000089400017108 then (if k<490000105900026929 then ⟨a6_928,t6_9⟩ else ⟨a6_930,t6_9⟩) else (if k<500000094200019700 then ⟨a6_928,t6_5⟩ else ⟨a6_954,t6_11⟩)))) else (if k<520000099000020566 then (if k<500000115800027800 then (if k<500000106200026720 then (if k<500000097200021320 then ⟨a6_947,t6_10⟩ else ⟨a6_955,t6_11⟩) else (if k<500000108600027476 then ⟨a6_930,t6_12⟩ else ⟨a6_930,t6_8⟩)) else (if k<510000105300025149 then (if k<510000099300021651 then ⟨a6_941,t6_0⟩ else ⟨a6_955,t6_10⟩) else (if k<510000120900029751 then ⟨a6_934,t6_10⟩ else ⟨a6_943,t6_0⟩))) else (if k<530000104100022517 then (if k<520000108000025696 then (if k<520000107400025480 then ⟨a6_0,t6_12⟩ else ⟨a6_956,t6_10⟩) else (if k<520000111000027586 then ⟨a6_934,t6_11⟩ else ⟨a6_951,t6_11⟩)) else (if k<530000113100027917 then (if k<530000110100026027 then ⟨a6_927,t6_12⟩ else ⟨a6_956,t6_11⟩) else (if k<530000113700028133 then ⟨a6_957,t6_11⟩ else ⟨a6_951,t6_10⟩))))) else (if k<590000130500030743 then (if k<560000125400030086 then (if k<550000114900026893 then (if k<540000115800028464 then (if k<530000131700034127 then ⟨a6_958,t6_0⟩ else ⟨a6_945,t6_0⟩) else (if k<540000137400036564 then ⟨a6_957,t6_10⟩ else ⟨a6_948,t6_0⟩)) else (if k<550000141300037585 then (if k<550000120300028135 then ⟨a6_959,t6_3⟩ else ⟨a6_941,t6_4⟩) else (if k<560000120600029330 then ⟨a6_941,t6_1⟩ else ⟨a6_960,t6_3⟩))) else (if k<580000125400028792 then (if k<560000147000040022 then (if k<560000146400039536 then ⟨a6_943,t6_4⟩ else ⟨a6_943,t6_1⟩) else (if k<570000152100041973 then ⟨a6_961,t6_1⟩ else ⟨a6_962,t6_1⟩)) else (if k<580000136200034462 then (if k<580000135000033544 then ⟨a6_941,t6_8⟩ else ⟨a6_941,t6_5⟩) else (if k<590000127500029123 then ⟨a6_945,t6_4⟩ else ⟨a6_943,t6_9⟩)))) else (if k<610000150900039871 then (if k<600000145800037920 then (if k<590000162900046349 then (if k<590000141900036899 then ⟨a6_941,t6_9⟩ else ⟨a6_948,t6_4⟩) else (if k<600000132600031074 then ⟨a6_963,t6_0⟩ else ⟨a6_943,t6_8⟩)) else (if k<610000140100034201 then (if k<610000132300029989 then ⟨a6_941,t6_6⟩ else ⟨a6_945,t6_11⟩) else (if k<610000141300035119 then ⟨a6_964,t6_3⟩ else ⟨a6_941,t6_11⟩))) else (if k<620000142200034532 then (if k<620000135000030536 then (if k<610000151500040357 then ⟨a6_943,t6_6⟩ else ⟨a6_961,t6_6⟩) else (if k<620000137400031940 then ⟨a6_948,t6_11⟩ else ⟨a6_965,t6_11⟩)) else (if k<620000147000037556 then (if k<620000143400035450 then ⟨a6_966,t6_3⟩ else ⟨a6_943,t6_11⟩) else (if k<620000156600042308 then ⟨a6_961,t6_11⟩ else ⟨a6_962,t6_6⟩))))))) else (if k<1180000982200943732 then (if k<770000198900051695 then (if k<660000156600039300 then (if k<640000156600041014 then (if k<640000147000035398 then (if k<630000149100037887 then ⟨a6_967,t6_11⟩ else (if k<630000150900038577 then ⟨a6_962,t6_11⟩ else ⟨a6_958,t6_10⟩)) else (if k<640000153000038908 then (if k<640000148200036316 then ⟨a6_945,t6_12⟩ else ⟨a6_945,t6_8⟩) else (if k<640000156000040528 then ⟨a6_968,t6_11⟩ else ⟨a6_958,t6_11⟩))) else (if k<650000153900038753 then (if k<650000149700035945 then (if k<640000167400046684 then ⟨a6_969,t6_10⟩ else ⟨a6_945,t6_5⟩) else (if k<650000150900036863 then ⟨a6_948,t6_12⟩ else ⟨a6_948,t6_9⟩)) else (if k<650000158700041345 then (if k<650000158100040859 then ⟨a6_945,t6_9⟩ else ⟨a6_968,t6_10⟩) else (if k<650000161700042965 then ⟨a6_970,t6_11⟩ else ⟨a6_969,t6_11⟩)))) else (if k<680000166200042758 then (if k<670000162900041725 then (if k<660000163800043296 then (if k<660000157800039774 then ⟨a6_948,t6_8⟩ else ⟨a6_963,t6_10⟩) else (if k<670000160500040321 then ⟨a6_970,t6_10⟩ else ⟨a6_971,t6_11⟩)) else (if k<670000172500047341 then (if k<670000163500042211 then ⟨a6_972,t6_10⟩ else ⟨a6_963,t6_11⟩) else (if k<680000165600042272 then ⟨a6_941,t6_12⟩ else ⟨a6_973,t6_11⟩))) else (if k<700000179400048538 then (if k<680000174600047672 then (if k<680000168600044162 then ⟨a6_971,t6_10⟩ else ⟨a6_972,t6_11⟩) else (if k<690000171300044709 then ⟨a6_943,t6_12⟩ else ⟨a6_973,t6_10⟩)) else (if k<740000183000045368 then (if k<710000182100049085 then ⟨a6_974,t6_3⟩ else ⟨a6_975,t6_3⟩) else (if k<760000193800049744 then ⟨a6_976,t6_0⟩ else ⟨a6_977,t6_1⟩))))) else (if k<1130001012501001339 then (if k<1070000965700941543 then (if k<800000214200057590 then (if k<780000204600054132 then (if k<770000199500052181 then ⟨a6_978,t6_1⟩ else ⟨a6_979,t6_1⟩) else (if k<790000208500055153 then ⟨a6_980,t6_1⟩ else ⟨a6_981,t6_0⟩)) else (if k<820000225000061966 then (if k<800000215400058508 then ⟨a6_982,t6_0⟩ else ⟨a6_983,t6_0⟩) else (if k<830000230100063917 then ⟨a6_984,t6_0⟩ else ⟨a6_985,t6_0⟩))) else (if k<1110000972900942531 then (if k<1100000970800942200 then (if k<1090001005301000351 then ⟨a6_935,t6_2⟩ else ⟨a6_986,t6_3⟩) else (if k<1100001025401030652 then ⟨a6_935,t6_4⟩ else ⟨a6_987,t6_3⟩)) else (if k<1120001066201093078 then (if k<1120001010401001008 then ⟨a6_936,t6_4⟩ else ⟨a6_935,t6_8⟩) else (if k<1130000977700943397 then ⟨a6_988,t6_3⟩ else ⟨a6_989,t6_4⟩)))) else (if k<1160000977400942866 then (if k<1140001032601031640 then (if k<1130001086901125215 then (if k<1130001030501031309 then ⟨a6_935,t6_9⟩ else ⟨a6_936,t6_9⟩) else (if k<1140000980400943944 then ⟨a6_990,t6_3⟩ else ⟨a6_991,t6_4⟩)) else (if k<1150001017301002205 then (if k<1150000975300942535 then ⟨a6_936,t6_8⟩ else ⟨a6_935,t6_3⟩) else (if k<1150001071301093735 then ⟨a6_935,t6_11⟩ else ⟨a6_989,t6_11⟩))) else (if k<1160001092001125872 then (if k<1160001037401032506 then (if k<1160001020001002752 then ⟨a6_936,t6_3⟩ else ⟨a6_937,t6_11⟩) else (if k<1160001073401094066 then ⟨a6_936,t6_11⟩ else ⟨a6_992,t6_11⟩)) else (if k<1170001040101033053 then (if k<1170001014901001343 then ⟨a6_991,t6_11⟩ else ⟨a6_935,t6_7⟩) else (if k<1170001094101126203 then ⟨a6_938,t6_11⟩ else ⟨a6_993,t6_11⟩)))))) else (if k<1240001103401127404 then (if k<1210001077901094401 then (if k<1190001098901127069 then (if k<1190000982500943523 then (if k<1180001035001031644 then (if k<1180001017001001674 then ⟨a6_989,t6_3⟩ else ⟨a6_933,t6_8⟩) else (if k<1180001078201094932 then ⟨a6_994,t6_8⟩ else ⟨a6_989,t6_8⟩)) else (if k<1190001037101031975 then (if k<1190000984900944279 then ⟨a6_935,t6_5⟩ else ⟨a6_991,t6_3⟩) else (if k<1190001080901095479 then ⟨a6_936,t6_7⟩ else ⟨a6_989,t6_9⟩))) else (if k<1210000987300944389 then (if k<1200001075801094070 then (if k<1200001021801002540 then ⟨a6_991,t6_9⟩ else ⟨a6_935,t6_10⟩) else (if k<1200001101601127616 then ⟨a6_989,t6_10⟩ else ⟨a6_991,t6_8⟩)) else (if k<1210001024501003087 then (if k<1210001022101002331 then ⟨a6_935,t6_6⟩ else ⟨a6_995,t6_3⟩) else (if k<1210001041901032841 then ⟨a6_937,t6_10⟩ else ⟨a6_936,t6_10⟩)))) else (if k<1230001013700953367 then (if k<1220001042201032632 then (if k<1220000989400944720 then (if k<1210001096501126207 then ⟨a6_992,t6_10⟩ else ⟨a6_991,t6_10⟩) else (if k<1220000990000944936 then ⟨a6_936,t6_6⟩ else ⟨a6_937,t6_6⟩)) else (if k<1220001098601126538 then (if k<1220001044601033388 then ⟨a6_996,t6_3⟩ else ⟨a6_938,t6_10⟩) else (if k<1230000992100945267 then ⟨a6_993,t6_10⟩ else ⟨a6_938,t6_6⟩))) else (if k<1240001029601003744 then (if k<1230001082701095267 then (if k<1230001026901003197 then ⟨a6_977,t6_2⟩ else ⟨a6_933,t6_10⟩) else (if k<1240001029001003528 then ⟨a6_989,t6_7⟩ else ⟨a6_933,t6_11⟩)) else (if k<1240001083001095058 then (if k<1240001047001033498 then ⟨a6_997,t6_10⟩ else ⟨a6_994,t6_11⟩) else (if k<1240001085401095814 then ⟨a6_989,t6_12⟩ else ⟨a6_940,t6_8⟩))))) else (if k<1270001062901015633 then (if k<1250001103701127195 then (if k<1250001031701004075 then (if k<1250000996900946133 then (if k<1240001327801521226 then ⟨a6_998,t6_8⟩ else ⟨a6_929,t6_5⟩) else (if k<1250001023300956825 then ⟨a6_989,t6_5⟩ else ⟨a6_977,t6_4⟩)) else (if k<1250001049701034045 then (if k<1250001049101033829 then ⟨a6_997,t6_11⟩ else ⟨a6_994,t6_10⟩) else (if k<1250001053301012175 then ⟨a6_999,t6_11⟩ else ⟨a6_958,t6_5⟩))) else (if k<1260001051801034376 then (if k<1250001350901561247 then (if k<1250001106101127951 then ⟨a6_991,t6_12⟩ else ⟨a6_991,t6_7⟩) else (if k<1260001028400958776 then ⟨a6_947,t6_5⟩ else ⟨a6_978,t6_4⟩)) else (if k<1260001087801095924 then (if k<1260001073401042476 then ⟨a6_999,t6_10⟩ else ⟨a6_968,t6_5⟩) else (if k<1270001036501004941 then ⟨a6_940,t6_10⟩ else ⟨a6_935,t6_12⟩)))) else (if k<1280001056601035242 then (if k<1270001332901521883 then (if k<1270001090501096471 then (if k<1270001089901096255 then ⟨a6_958,t6_3⟩ else ⟨a6_1000,t6_10⟩) else (if k<1270001108501128061 then ⟨a6_940,t6_11⟩ else ⟨a6_998,t6_11⟩)) else (if k<1280001018200953702 then (if k<1270001397701643383 then ⟨a6_929,t6_3⟩ else ⟨a6_934,t6_5⟩) else (if k<1280001039200963152 then ⟨a6_1001,t6_2⟩ else ⟨a6_1002,t6_4⟩))) else (if k<1280001110601128392 then (if k<1280001083001045934 then (if k<1280001068001017584 then ⟨a6_936,t6_12⟩ else ⟨a6_958,t6_4⟩) else (if k<1280001092601096802 then ⟨a6_968,t6_4⟩ else ⟨a6_1000,t6_11⟩)) else (if k<1280001114201104902 then (if k<1280001111201128608 then ⟨a6_1003,t6_11⟩ else ⟨a6_998,t6_10⟩) else (if k<1280001335001522214 then ⟨a6_963,t6_5⟩ else ⟨a6_929,t6_4⟩)))))))) else (if k<1390001416901646119 then (if k<1350001344301523415 then (if k<1320001365601563648 then (if k<1310001032900959111 then (if k<1300001027800957160 then (if k<1290001088101047885 then (if k<1280001421401685510 then ⟨a6_947,t6_4⟩ else (if k<1290001044900965589 then ⟨a6_951,t6_5⟩ else ⟨a6_1004,t6_4⟩)) else (if k<1290001134901137039 then (if k<1290001113301128939 then ⟨a6_968,t6_3⟩ else ⟨a6_1003,t6_10⟩) else (if k<1290001358101562235 then ⟨a6_971,t6_5⟩ else ⟨a6_947,t6_3⟩))) else (if k<1300001123801108360 then (if k<1300001078801021960 then (if k<1300001057801012510 then ⟨a6_1005,t6_5⟩ else ⟨a6_1001,t6_4⟩) else (if k<1300001097401097668 then ⟨a6_958,t6_6⟩ else ⟨a6_1006,t6_3⟩)) else (if k<1300001402801644040 then (if k<1300001339801523080 then ⟨a6_963,t6_6⟩ else ⟨a6_929,t6_6⟩) else (if k<1310001023300954359 then ⟨a6_934,t6_6⟩ else ⟨a6_1007,t6_5⟩)))) else (if k<1310001362901563101 then (if k<1310001118101129805 then (if k<1310001084501024397 then (if k<1310001077901042811 then ⟨a6_1008,t6_5⟩ else ⟨a6_1009,t6_4⟩) else (if k<1310001098901052261 then ⟨a6_969,t6_6⟩ else ⟨a6_968,t6_6⟩)) else (if k<1310001144501140497 then (if k<1310001128901110311 then ⟨a6_1010,t6_3⟩ else ⟨a6_972,t6_6⟩) else (if k<1310001342501523627 then ⟨a6_971,t6_6⟩ else ⟨a6_954,t6_6⟩))) else (if k<1320001067401015968 then (if k<1310001426501686167 then (if k<1310001404901644371 then ⟨a6_947,t6_6⟩ else ⟨a6_956,t6_6⟩) else (if k<1320001025400954690 then ⟨a6_951,t6_6⟩ else ⟨a6_1011,t6_5⟩)) else (if k<1320001149601142448 then (if k<1320001104601054698 then ⟨a6_1005,t6_3⟩ else ⟨a6_970,t6_6⟩) else (if k<1320001337401522218 then ⟨a6_973,t6_6⟩ else ⟨a6_933,t6_3⟩))))) else (if k<1340001065001013498 then (if k<1330001139701114687 then (if k<1330001062901013167 then (if k<1330001032900957817 then (if k<1320001428601686498 then ⟨a6_955,t6_6⟩ else ⟨a6_957,t6_6⟩) else (if k<1330001043700963487 then ⟨a6_1012,t6_9⟩ else ⟨a6_1013,t6_5⟩)) else (if k<1330001087501046269 then (if k<1330001072501017919 then ⟨a6_1014,t6_9⟩ else ⟨a6_1008,t6_4⟩) else (if k<1330001118701105237 then ⟨a6_1005,t6_4⟩ else ⟨a6_1015,t6_4⟩))) else (if k<1340001030200955556 then (if k<1330001360501562239 then (if k<1330001339501522549 then ⟨a6_963,t6_3⟩ else ⟨a6_933,t6_4⟩) else (if k<1330001409701645237 then ⟨a6_994,t6_4⟩ else ⟨a6_934,t6_3⟩)) else (if k<1340001038000959768 then (if k<1340001035000958148 then ⟨a6_1016,t6_5⟩ else ⟨a6_0,t6_13⟩) else (if k<1340001049400965924 then ⟨a6_927,t6_13⟩ else ⟨a6_1017,t6_5⟩)))) else (if k<1340001433401687364 then (if k<1340001145401117124 then (if k<1340001092601048220 then (if k<1340001083001043468 then ⟨a6_935,t6_13⟩ else ⟨a6_936,t6_13⟩) else (if k<1340001139401137374 then ⟨a6_1008,t6_3⟩ else ⟨a6_1018,t6_4⟩)) else (if k<1340001362601562570 then (if k<1340001160401146824 then ⟨a6_963,t6_4⟩ else ⟨a6_971,t6_4⟩) else (if k<1340001412401645784 then ⟨a6_994,t6_3⟩ else ⟨a6_934,t6_4⟩))) else (if k<1350001083301022295 then (if k<1350001040100960099 then (if k<1350001032900956103 then ⟨a6_951,t6_4⟩ else ⟨a6_1019,t6_5⟩) else (if k<1350001072501016625 then ⟨a6_1020,t6_9⟩ else ⟨a6_964,t6_0⟩)) else (if k<1350001128301108695 then (if k<1350001085101043799 then ⟨a6_1013,t6_6⟩ else ⟨a6_1021,t6_9⟩) else (if k<1350001166101149261 then ⟨a6_1005,t6_6⟩ else ⟨a6_971,t6_3⟩)))))) else (if k<1370001154101142783 then (if k<1360001347001523962 then (if k<1360001077601018576 then (if k<1360001039800959014 then (if k<1350001407301644375 then ⟨a6_933,t6_6⟩ else (if k<1350001436101687911 then ⟨a6_940,t6_6⟩ else ⟨a6_951,t6_3⟩)) else (if k<1360001069801014364 then (if k<1360001048800964144 then ⟨a6_0,t6_14⟩ else ⟨a6_928,t6_14⟩) else (if k<1360001074601016956 then ⟨a6_935,t6_14⟩ else ⟨a6_952,t6_5⟩))) else (if k<1360001123801105894 then (if k<1360001092601046926 then (if k<1360001089001024732 then ⟨a6_964,t6_4⟩ else ⟨a6_1017,t6_6⟩) else (if k<1360001103401052596 then ⟨a6_1022,t6_4⟩ else ⟨a6_1023,t6_6⟩)) else (if k<1360001149001140832 then (if k<1360001133401110646 then ⟨a6_989,t6_14⟩ else ⟨a6_1008,t6_6⟩) else (if k<1360001344601523206 then ⟨a6_1024,t6_6⟩ else ⟨a6_929,t6_2⟩)))) else (if k<1370001072501014911 then (if k<1370001042500959561 then (if k<1360001409401644706 then (if k<1360001367401563436 then ⟨a6_997,t6_6⟩ else ⟨a6_994,t6_6⟩) else (if k<1360001431001686502 then ⟨a6_1000,t6_6⟩ else ⟨a6_998,t6_6⟩)) else (if k<1370001050900964475 then (if k<1370001044900960965 then ⟨a6_931,t6_14⟩ else ⟨a6_927,t6_14⟩) else (if k<1370001054500966581 then ⟨a6_949,t6_14⟩ else ⟨a6_930,t6_14⟩))) else (if k<1370001097701048877 then (if k<1370001089901044665 then (if k<1370001079701018907 then ⟨a6_937,t6_14⟩ else ⟨a6_1025,t6_4⟩) else (if k<1370001094701047257 then ⟨a6_936,t6_14⟩ else ⟨a6_966,t6_4⟩)) else (if k<1370001125901106225 then (if k<1370001109101055033 then ⟨a6_953,t6_5⟩ else ⟨a6_1026,t6_6⟩) else (if k<1370001144501138031 then ⟨a6_992,t6_14⟩ else ⟨a6_991,t6_14⟩))))) else (if k<1390001082101018369 then (if k<1380001092601045212 then (if k<1380001047600961512 then (if k<1370001370101563983 then (if k<1370001367701563227 then ⟨a6_1027,t6_6⟩ else ⟨a6_947,t6_2⟩) else (if k<1370001433101686833 then ⟨a6_999,t6_6⟩ else ⟨a6_1003,t6_6⟩)) else (if k<1380001079401017822 then (if k<1380001056600966912 then ⟨a6_932,t6_14⟩ else ⟨a6_950,t6_14⟩) else (if k<1380001088401022952 then ⟨a6_1028,t6_12⟩ else ⟨a6_1029,t6_11⟩))) else (if k<1380001146601138362 then (if k<1380001133401109352 then (if k<1380001099801049208 then ⟨a6_938,t6_14⟩ else ⟨a6_966,t6_0⟩) else (if k<1380001144201115022 then ⟨a6_1030,t6_11⟩ else ⟨a6_1013,t6_3⟩)) else (if k<1380001414201645572 then (if k<1380001349401524072 then ⟨a6_993,t6_14⟩ else ⟨a6_939,t6_3⟩) else (if k<1390001055700965341 then ⟨a6_940,t6_3⟩ else ⟨a6_1031,t6_9⟩)))) else (if k<1390001138501111303 then (if k<1390001099501048123 then (if k<1390001090501023283 then (if k<1390001084501019773 then ⟨a6_1032,t6_12⟩ else ⟨a6_0,t6_15⟩) else (if k<1390001094101025389 then ⟨a6_968,t6_14⟩ else ⟨a6_1033,t6_11⟩)) else (if k<1390001130701107091 then (if k<1390001108501053253 then ⟨a6_927,t6_15⟩ else ⟨a6_958,t6_14⟩) else (if k<1390001135501109683 then ⟨a6_1034,t6_9⟩ else ⟨a6_1008,t6_14⟩))) else (if k<1390001351501524403 then (if k<1390001154101141489 then (if k<1390001149901117459 then ⟨a6_1005,t6_14⟩ else ⟨a6_1017,t6_4⟩) else (if k<1390001164901147159 then ⟨a6_1035,t6_11⟩ else ⟨a6_1013,t6_4⟩)) else (if k<1390001372501564093 then (if k<1390001352101524619 then ⟨a6_939,t6_4⟩ else ⟨a6_942,t6_3⟩) else (if k<1390001414501645363 then ⟨a6_1036,t6_4⟩ else ⟨a6_944,t6_5⟩))))))) else (if k<1440001123801057434 then (if k<1410001398901573071 then (if k<1400001170601149596 then (if k<1400001104601050074 then (if k<1400001061400967778 then (if k<1390001437901687699 then ⟨a6_940,t6_4⟩ else (if k<1400001058400965888 then ⟨a6_998,t6_4⟩ else ⟨a6_928,t6_13⟩)) else (if k<1400001096201025720 then (if k<1400001087201020320 then ⟨a6_930,t6_13⟩ else ⟨a6_931,t6_15⟩) else (if k<1400001102201048670 then ⟨a6_970,t6_14⟩ else ⟨a6_932,t6_15⟩))) else (if k<1400001140601111634 then (if k<1400001114201055690 then (if k<1400001110601053584 then ⟨a6_1037,t6_12⟩ else ⟨a6_1038,t6_11⟩) else (if k<1400001133401107638 then ⟨a6_969,t6_14⟩ else ⟨a6_989,t6_13⟩)) else (if k<1400001156201141820 then (if k<1400001151401139228 then ⟨a6_1039,t6_11⟩ else ⟨a6_991,t6_13⟩) else (if k<1400001159201143440 then ⟨a6_1027,t6_14⟩ else ⟨a6_1024,t6_14⟩)))) else (if k<1410001095301024149 then (if k<1400001375801533050 then (if k<1400001374601564424 then (if k<1400001354201524950 then ⟨a6_1017,t6_3⟩ else ⟨a6_942,t6_4⟩) else (if k<1400001375201564640 then ⟨a6_1036,t6_3⟩ else ⟨a6_1040,t6_4⟩)) else (if k<1400001440601688246 then (if k<1400001438201687490 then ⟨a6_1041,t6_3⟩ else ⟨a6_1042,t6_5⟩) else (if k<1410001064100968325 then ⟨a6_998,t6_3⟩ else ⟨a6_1043,t6_9⟩))) else (if k<1410001149301115679 then (if k<1410001116301056021 then (if k<1410001107301050621 then ⟨a6_1044,t6_11⟩ else ⟨a6_1045,t6_12⟩) else (if k<1410001140301110549 then ⟨a6_1046,t6_11⟩ else ⟨a6_1047,t6_11⟩)) else (if k<1410001161301143771 then (if k<1410001154101139775 then ⟨a6_1048,t6_12⟩ else ⟨a6_1049,t6_9⟩) else (if k<1410001377301564971 then ⟨a6_1050,t6_11⟩ else ⟨a6_1040,t6_3⟩))))) else (if k<1430001103701027133 then (if k<1420001155001118116 then (if k<1420001115401054450 then (if k<1420001098001024696 then (if k<1410001419301646229 then ⟨a6_1051,t6_3⟩ else ⟨a6_944,t6_3⟩) else (if k<1420001101001026586 then ⟨a6_1017,t6_14⟩ else ⟨a6_1013,t6_14⟩)) else (if k<1420001145401112500 then (if k<1420001143001111096 then ⟨a6_1052,t6_11⟩ else ⟨a6_971,t6_14⟩) else (if k<1420001151401116010 then ⟨a6_1053,t6_11⟩ else ⟨a6_1054,t6_12⟩))) else (if k<1420001385401536508 then (if k<1420001170001147816 then (if k<1420001161001142686 then ⟨a6_928,t6_15⟩ else ⟨a6_963,t6_14⟩) else (if k<1420001359001525816 then ⟨a6_930,t6_15⟩ else ⟨a6_939,t6_5⟩)) else (if k<1420001422001646776 then (if k<1420001421401646560 then ⟨a6_977,t6_8⟩ else ⟨a6_946,t6_3⟩) else (if k<1420001443001688356 then ⟨a6_944,t6_4⟩ else ⟨a6_1042,t6_4⟩)))) else (if k<1430001175701150253 then (if k<1430001157101118447 then (if k<1430001121101056887 then (if k<1430001118101054997 then ⟨a6_1055,t6_11⟩ else ⟨a6_1026,t6_14⟩) else (if k<1430001148101113047 then ⟨a6_1023,t6_14⟩ else ⟨a6_973,t6_14⟩)) else (if k<1430001166101144637 then (if k<1430001163701143233 then ⟨a6_949,t6_15⟩ else ⟨a6_1056,t6_11⟩) else (if k<1430001172101148147 then ⟨a6_972,t6_14⟩ else ⟨a6_950,t6_15⟩))) else (if k<1430001424101647107 then (if k<1430001390501538459 then (if k<1430001382101565837 then ⟨a6_1057,t6_12⟩ else ⟨a6_1036,t6_5⟩) else (if k<1430001408501576529 then ⟨a6_977,t6_9⟩ else ⟨a6_978,t6_9⟩)) else (if k<1430001445701655207 then (if k<1430001445101688687 then ⟨a6_946,t6_4⟩ else ⟨a6_1058,t6_4⟩) else (if k<1430001445701688903 then ⟨a6_1059,t6_3⟩ else ⟨a6_1042,t6_3⟩)))))) else (if k<1480001413001576864 then (if k<1460001179601149560 then (if k<1450001161901119313 then (if k<1440001413601578480 then (if k<1440001168801145184 then (if k<1440001156201116876 then ⟨a6_1060,t6_11⟩ else ⟨a6_974,t6_0⟩) else (if k<1440001177801150584 then ⟨a6_1061,t6_11⟩ else ⟨a6_1062,t6_12⟩)) else (if k<1440001469401697334 then (if k<1440001447801689234 then ⟨a6_978,t6_8⟩ else ⟨a6_1058,t6_3⟩) else (if k<1450001158901117423 then ⟨a6_1063,t6_3⟩ else ⟨a6_959,t6_5⟩))) else (if k<1450001428901647973 then (if k<1450001380301533385 then (if k<1450001176901149013 then ⟨a6_974,t6_4⟩ else ⟨a6_1064,t6_4⟩) else (if k<1450001401301542835 then ⟨a6_1065,t6_4⟩ else ⟨a6_977,t6_11⟩)) else (if k<1460001075800968984 then (if k<1450001455301658665 then ⟨a6_934,t6_2⟩ else ⟨a6_1002,t6_11⟩) else (if k<1460001164601119860 then ⟨a6_977,t6_3⟩ else ⟨a6_1066,t6_4⟩)))) else (if k<1470001080900970935 then (if k<1460001424401582856 then (if k<1460001403401573406 then (if k<1460001182601151450 then ⟨a6_975,t6_4⟩ else ⟨a6_960,t6_5⟩) else (if k<1460001407001545272 then ⟨a6_1067,t6_4⟩ else ⟨a6_979,t6_11⟩)) else (if k<1460001460401660616 then (if k<1460001452601690100 then ⟨a6_978,t6_11⟩ else ⟨a6_951,t6_2⟩) else (if k<1460001479001700792 then ⟨a6_1068,t6_11⟩ else ⟨a6_1004,t6_11⟩))) else (if k<1470001484101702743 then (if k<1470001389901536843 then (if k<1470001185301151997 then ⟨a6_978,t6_3⟩ else ⟨a6_975,t6_0⟩) else (if k<1470001430101585293 then ⟨a6_995,t6_9⟩ else ⟨a6_980,t6_11⟩)) else (if k<1480001385401534042 then (if k<1480001115401027792 then ⟨a6_1069,t6_11⟩ else ⟨a6_976,t6_3⟩) else (if k<1480001395001538794 then ⟨a6_1007,t6_3⟩ else ⟨a6_947,t6_13⟩))))) else (if k<1500001405801543170 then (if k<1490001408501574063 then (if k<1490001091700975311 then (if k<1480001471201664992 then (if k<1480001450201655542 then ⟨a6_929,t6_13⟩ else ⟨a6_1070,t6_4⟩) else (if k<1490001090500974393 then ⟨a6_1002,t6_8⟩ else ⟨a6_977,t6_5⟩)) else (if k<1490001135501058093 then (if k<1490001120501029743 then ⟨a6_1002,t6_3⟩ else ⟨a6_976,t6_4⟩) else (if k<1490001387501534373 then ⟨a6_1071,t6_4⟩ else ⟨a6_1011,t6_4⟩))) else (if k<1490001494901707119 then (if k<1490001473901697669 then (if k<1490001418101578815 then ⟨a6_1007,t6_4⟩ else ⟨a6_996,t6_9⟩) else (if k<1490001476901667429 then ⟨a6_1072,t6_4⟩ else ⟨a6_1002,t6_9⟩)) else (if k<1500001140601060044 then (if k<1500001097400977748 then ⟨a6_1004,t6_9⟩ else ⟨a6_1004,t6_3⟩) else (if k<1500001395001537500 then ⟨a6_1071,t6_3⟩ else ⟨a6_952,t6_0⟩)))) else (if k<1510001392301535239 then (if k<1510001101300978769 then (if k<1500001459801659000 then (if k<1500001410601574394 then ⟨a6_977,t6_14⟩ else ⟨a6_1011,t6_3⟩) else (if k<1500001500601709556 then ⟨a6_1002,t6_14⟩ else ⟨a6_1004,t6_8⟩)) else (if k<1510001131301034119 then (if k<1510001130101033201 then ⟨a6_977,t6_6⟩ else ⟨a6_958,t6_2⟩) else (if k<1510001176301120519 then ⟨a6_976,t6_6⟩ else ⟨a6_983,t6_6⟩))) else (if k<1510001418101577521 then (if k<1510001400101539451 then (if k<1510001397101537831 then ⟨a6_1016,t6_6⟩ else ⟨a6_952,t6_4⟩) else (if k<1510001411501545607 then ⟨a6_964,t6_5⟩ else ⟨a6_979,t6_14⟩)) else (if k<1510001455301656199 then (if k<1510001428901583191 then ⟨a6_1073,t6_4⟩ else ⟨a6_978,t6_14⟩) else (if k<1510001464901660951 then ⟨a6_1007,t6_6⟩ else ⟨a6_1068,t6_14⟩))))))))) else (if k<1880002286603267512 then (if k<1650001466101590639 then (if k<1550001505101709891 then (if k<1540001191001125928 then (if k<1520001479001698326 then (if k<1520001197001152656 then (if k<1520001137001036556 then (if k<1520001106400980720 then ⟨a6_1004,t6_14⟩ else (if k<1520001107000981206 then ⟨a6_978,t6_6⟩ else ⟨a6_979,t6_6⟩)) else (if k<1520001151401064420 then (if k<1520001150201063502 then ⟨a6_1074,t6_6⟩ else ⟨a6_968,t6_2⟩) else (if k<1520001181401122470 then ⟨a6_1071,t6_6⟩ else ⟨a6_1075,t6_6⟩))) else (if k<1520001420201577852 then (if k<1520001402201539782 then (if k<1520001395001535786 then ⟨a6_1076,t6_6⟩ else ⟨a6_1019,t6_6⟩) else (if k<1520001415401575260 then ⟨a6_1077,t6_4⟩ else ⟨a6_1078,t6_6⟩)) else (if k<1520001434601585628 then (if k<1520001423201579472 then ⟨a6_966,t6_5⟩ else ⟨a6_953,t6_4⟩) else (if k<1520001457401656530 then ⟨a6_980,t6_14⟩ else ⟨a6_1011,t6_6⟩)))) else (if k<1530001418101575807 then (if k<1530001157101066857 then (if k<1530001112100983157 then (if k<1520001488601703078 then ⟨a6_1079,t6_6⟩ else ⟨a6_1069,t6_14⟩) else (if k<1530001140901037577 then ⟨a6_980,t6_6⟩ else ⟨a6_981,t6_3⟩)) else (if k<1530001401901538697 then (if k<1530001202101154607 then ⟨a6_1080,t6_6⟩ else ⟨a6_1081,t6_6⟩) else (if k<1530001410901543827 then ⟨a6_1028,t6_11⟩ else ⟨a6_1029,t6_12⟩))) else (if k<1530001481101698657 then (if k<1530001464901659657 then (if k<1530001425301579803 then ⟨a6_1082,t6_6⟩ else ⟨a6_953,t6_0⟩) else (if k<1530001475701665327 then ⟨a6_1083,t6_11⟩ else ⟨a6_1006,t6_9⟩)) else (if k<1540001146601040014 then (if k<1540001146001039528 then ⟨a6_1084,t6_6⟩ else ⟨a6_981,t6_4⟩) else (if k<1540001161001067878 then ⟨a6_982,t6_3⟩ else ⟨a6_1085,t6_4⟩))))) else (if k<1550001166101069829 then (if k<1540001462201657396 then (if k<1540001413001544158 then (if k<1540001404601539244 then (if k<1540001192201126846 then ⟨a6_984,t6_5⟩ else ⟨a6_983,t6_3⟩) else (if k<1540001407001540648 then ⟨a6_1032,t6_11⟩ else ⟨a6_947,t6_14⟩)) else (if k<1540001425001578718 then (if k<1540001416601546264 then ⟨a6_941,t6_15⟩ else ⟨a6_1033,t6_12⟩) else (if k<1540001434001583848 then ⟨a6_929,t6_14⟩ else ⟨a6_943,t6_15⟩))) else (if k<1540001488601701784 then (if k<1540001470001661608 then (if k<1540001467001659988 then ⟨a6_1016,t6_3⟩ else ⟨a6_1007,t6_14⟩) else (if k<1540001481401667764 then ⟨a6_1011,t6_14⟩ else ⟨a6_951,t6_13⟩)) else (if k<1550001122900987533 then (if k<1540001499401707454 then ⟨a6_1086,t6_11⟩ else ⟨a6_934,t6_13⟩) else (if k<1550001151701041965 then ⟨a6_1002,t6_5⟩ else ⟨a6_982,t6_4⟩)))) else (if k<1550001430101580669 then (if k<1550001212901158983 then (if k<1550001197901129283 then (if k<1550001166701070315 then ⟨a6_1085,t6_3⟩ else ⟨a6_1087,t6_4⟩) else (if k<1550001211701158065 then ⟨a6_983,t6_4⟩ else ⟨a6_1088,t6_5⟩)) else (if k<1550001418701546595 then (if k<1550001409701541195 then ⟨a6_1076,t6_4⟩ else ⟨a6_955,t6_14⟩) else (if k<1550001427701579265 then ⟨a6_961,t6_15⟩ else ⟨a6_954,t6_14⟩))) else (if k<1550001472101661939 then (if k<1550001439701586285 then (if k<1550001436101584179 then ⟨a6_1037,t6_11⟩ else ⟨a6_1038,t6_12⟩) else (if k<1550001464901657943 then ⟨a6_962,t6_15⟩ else ⟨a6_1019,t6_4⟩)) else (if k<1550001490701702115 then (if k<1550001485901699523 then ⟨a6_1089,t6_11⟩ else ⟨a6_1016,t6_4⟩) else (if k<1550001493701703735 then ⟨a6_1079,t6_14⟩ else ⟨a6_1084,t6_14⟩)))))) else (if k<1580001446601587482 then (if k<1570001420501545571 then (if k<1560001471801660854 then (if k<1560001218601161420 then (if k<1560001171801072266 then ⟨a6_1010,t6_9⟩ else (if k<1560001201801130304 then ⟨a6_1087,t6_3⟩ else ⟨a6_984,t6_3⟩)) else (if k<1560001432801581216 then (if k<1560001417801545024 then ⟨a6_1076,t6_3⟩ else ⟨a6_1090,t6_11⟩) else (if k<1560001441801586616 then ⟨a6_1045,t6_11⟩ else ⟨a6_1046,t6_12⟩))) else (if k<1570001162501046341 then (if k<1560001488601700070 then (if k<1560001480801665984 then ⟨a6_1047,t6_12⟩ else ⟨a6_1048,t6_11⟩) else (if k<1560001495801704066 then ⟨a6_1019,t6_3⟩ else ⟨a6_1091,t6_11⟩)) else (if k<1570001207501132741 then (if k<1570001206901132255 then ⟨a6_981,t6_5⟩ else ⟨a6_985,t6_3⟩) else (if k<1570001222501162441 then ⟨a6_984,t6_4⟩ else ⟨a6_1088,t6_4⟩)))) else (if k<1570001504501708111 then (if k<1570001476901662805 then (if k<1570001440901585045 then (if k<1570001423501547461 then ⟨a6_1016,t6_14⟩ else ⟨a6_1019,t6_14⟩) else (if k<1570001474501661401 then ⟨a6_1092,t6_11⟩ else ⟨a6_945,t6_15⟩)) else (if k<1570001486501668421 then (if k<1570001482901666315 then ⟨a6_1053,t6_12⟩ else ⟨a6_1054,t6_11⟩) else (if k<1570001495501702981 then ⟨a6_951,t6_14⟩ else ⟨a6_948,t6_15⟩))) else (if k<1580001227601164392 then (if k<1580001182601076642 then (if k<1570002195703242143 then ⟨a6_934,t6_14⟩ else ⟨a6_939,t6_12⟩) else (if k<1580001212601134692 then ⟨a6_1085,t6_5⟩ else ⟨a6_985,t6_4⟩)) else (if k<1580001426201548008 then (if k<1580001228201164878 then ⟨a6_1093,t6_4⟩ else ⟨a6_1088,t6_3⟩) else (if k<1580001443601585592 then ⟨a6_1094,t6_11⟩ else ⟨a6_1078,t6_14⟩))))) else (if k<1600001511401709308 then (if k<1590001233301166829 then (if k<1580001500601704932 then (if k<1580001488601668752 then (if k<1580001479601663352 then ⟨a6_1082,t6_14⟩ else ⟨a6_965,t6_15⟩) else (if k<1580001498201703528 then ⟨a6_957,t6_14⟩ else ⟨a6_1056,t6_12⟩)) else (if k<1580001510201710548 then (if k<1580001506601708442 then ⟨a6_967,t6_15⟩ else ⟨a6_956,t6_14⟩) else (if k<1580002225403308300 then ⟨a6_1057,t6_11⟩ else ⟨a6_942,t6_12⟩))) else (if k<1590001512301710879 then (if k<1590001487701667181 then (if k<1590001449301588029 then ⟨a6_1093,t6_3⟩ else ⟨a6_1095,t6_11⟩) else (if k<1590001503301705479 then ⟨a6_959,t6_0⟩ else ⟨a6_1061,t6_12⟩)) else (if k<1600001490401667728 then (if k<1600001223401139068 then ⟨a6_1062,t6_11⟩ else ⟨a6_963,t6_2⟩) else (if k<1600001493401669618 then ⟨a6_959,t6_4⟩ else ⟨a6_974,t6_5⟩)))) else (if k<1620001519801712292 then (if k<1610001514101709855 then (if k<1610001244101171205 then (if k<1600002200803242800 then ⟨a6_1096,t6_4⟩ else ⟨a6_939,t6_10⟩) else (if k<1610001496101670165 then ⟨a6_971,t6_2⟩ else ⟨a6_1097,t6_4⟩)) else (if k<1610002202903243131 then (if k<1610001517101711745 then ⟨a6_975,t6_5⟩ else ⟨a6_960,t6_4⟩) else (if k<1610002230503308957 then ⟨a6_939,t6_11⟩ else ⟨a6_942,t6_10⟩))) else (if k<1640001443001550618 then (if k<1630001437901548667 then (if k<1620002232603309288 then ⟨a6_960,t6_0⟩ else ⟨a6_942,t6_11⟩) else (if k<1630002207703243997 then ⟨a6_977,t6_7⟩ else ⟨a6_944,t6_10⟩)) else (if k<1640002210403244544 then (if k<1640001461001588688 then ⟨a6_976,t6_8⟩ else ⟨a6_1071,t6_8⟩) else (if k<1640002237403310154 then ⟨a6_944,t6_11⟩ else ⟨a6_1042,t6_11⟩))))))) else (if k<1760002256603312890 then (if k<1700001547401719278 then (if k<1680001482601597452 then (if k<1660002235003309292 then (if k<1660001452601554076 then (if k<1650002205303243135 then ⟨a6_978,t6_7⟩ else (if k<1650002240103310701 then ⟨a6_1098,t6_10⟩ else ⟨a6_1042,t6_10⟩)) else (if k<1660001507801670824 then (if k<1660001453801554994 then ⟨a6_1014,t6_3⟩ else ⟨a6_977,t6_10⟩) else (if k<1660002207403243466 then ⟨a6_1002,t6_10⟩ else ⟨a6_1098,t6_11⟩))) else (if k<1670001512901672775 then (if k<1670001475701594097 then (if k<1670001459501557431 then ⟨a6_1099,t6_10⟩ else ⟨a6_979,t6_10⟩) else (if k<1670001476901595015 then ⟨a6_1021,t6_3⟩ else ⟨a6_978,t6_10⟩)) else (if k<1670002237103309623 then (if k<1670001531501712951 then ⟨a6_1068,t6_10⟩ else ⟨a6_1004,t6_10⟩) else (if k<1680001463401558452 then ⟨a6_1099,t6_11⟩ else ⟨a6_976,t6_10⟩)))) else (if k<1690002212503244123 then (if k<1690001469101560889 then (if k<1680002212203244332 then (if k<1680001536601714902 then ⟨a6_980,t6_10⟩ else ⟨a6_1069,t6_10⟩) else (if k<1690001468501560403 then ⟨a6_1100,t6_10⟩ else ⟨a6_976,t6_11⟩)) else (if k<1690001522501676233 then (if k<1690001486501598473 then ⟨a6_1074,t6_10⟩ else ⟨a6_1071,t6_11⟩) else (if k<1690001523701677151 then ⟨a6_1002,t6_12⟩ else ⟨a6_1002,t6_7⟩))) else (if k<1700001491601600424 then (if k<1690002241903310489 then (if k<1690002214903244879 then ⟨a6_1028,t6_3⟩ else ⟨a6_1100,t6_11⟩) else (if k<1700001474201562840 then ⟨a6_1101,t6_11⟩ else ⟨a6_1074,t6_11⟩)) else (if k<1700001529401679588 then (if k<1700001492201600910 then ⟨a6_1071,t6_10⟩ else ⟨a6_1080,t6_11⟩) else (if k<1700001546201718360 then ⟨a6_983,t6_8⟩ else ⟨a6_1004,t6_12⟩))))) else (if k<1730001544101684997 then (if k<1720001538401682560 then (if k<1710001533301680609 then (if k<1700002244603311036 then (if k<1700002242203310280 then ⟨a6_1076,t6_8⟩ else ⟨a6_1032,t6_3⟩) else (if k<1710001497301602861 then ⟨a6_1101,t6_10⟩ else ⟨a6_1080,t6_10⟩)) else (if k<1710002217303244989 then (if k<1710001553101721715 then ⟨a6_983,t6_10⟩ else ⟨a6_1004,t6_7⟩) else (if k<1720001485001567216 then ⟨a6_939,t6_7⟩ else ⟨a6_977,t6_12⟩))) else (if k<1720002220003245536 then (if k<1720001557001722736 then (if k<1720001539001683046 then ⟨a6_1075,t6_10⟩ else ⟨a6_983,t6_11⟩) else (if k<1720002219403245320 then ⟨a6_1076,t6_11⟩ else ⟨a6_939,t6_8⟩)) else (if k<1720002662204331098 then (if k<1720002247003311146 then ⟨a6_944,t6_8⟩ else ⟨a6_1042,t6_8⟩) else (if k<1730001508101607237 then ⟨a6_1036,t6_12⟩ else ⟨a6_978,t6_12⟩)))) else (if k<1740001567801727124 then (if k<1730002243703253967 then (if k<1730001562701725173 then (if k<1730001562101724687 then ⟨a6_1075,t6_11⟩ else ⟨a6_1081,t6_11⟩) else (if k<1730002222103245867 then ⟨a6_1076,t6_10⟩ else ⟨a6_939,t6_9⟩)) else (if k<1730002249703311693 then (if k<1730002249103311477 then ⟨a6_981,t6_12⟩ else ⟨a6_942,t6_9⟩) else (if k<1730002694904411295 then ⟨a6_942,t6_7⟩ else ⟨a6_1040,t6_12⟩))) else (if k<1750002226903246733 then (if k<1740002273403320124 then (if k<1740002251803312024 then ⟨a6_1081,t6_10⟩ else ⟨a6_942,t6_8⟩) else (if k<1750001554901689373 then ⟨a6_982,t6_12⟩ else ⟨a6_1034,t6_3⟩)) else (if k<1750002667304331755 then (if k<1750002253303257425 then ⟨a6_1048,t6_3⟩ else ⟨a6_981,t6_10⟩) else (if k<1760001578601731500 then ⟨a6_1036,t6_11⟩ else ⟨a6_1049,t6_3⟩)))))) else (if k<1840002260203256156 then (if k<1800002304603332346 then (if k<1780002269203263752 then (if k<1760002700004411952 then (if k<1760002283003323582 then (if k<1760002258403259376 then ⟨a6_1057,t6_3⟩ else ⟨a6_981,t6_11⟩) else (if k<1760002669404332086 then ⟨a6_982,t6_10⟩ else ⟨a6_1036,t6_10⟩)) else (if k<1770002702104412283 then (if k<1770002288103325533 then ⟨a6_1040,t6_11⟩ else ⟨a6_982,t6_11⟩) else (if k<1780002248203254302 then ⟨a6_1040,t6_10⟩ else ⟨a6_952,t6_15⟩))) else (if k<1790002298903329909 then (if k<1790002274903266189 then (if k<1780002674204332952 then ⟨a6_984,t6_10⟩ else ⟨a6_946,t6_10⟩) else (if k<1790002277903320459 then ⟨a6_984,t6_11⟩ else ⟨a6_1102,t6_15⟩)) else (if k<1790002706904413149 then (if k<1790002676904333499 then ⟨a6_1088,t6_11⟩ else ⟨a6_946,t6_11⟩) else (if k<1800002257803257760 then ⟨a6_1058,t6_11⟩ else ⟨a6_1022,t6_11⟩)))) else (if k<1820002255403255290 then (if k<1810002262903259711 then (if k<1800002709604413696 then (if k<1800002671804332090 then ⟨a6_1088,t6_10⟩ else ⟨a6_1103,t6_11⟩) else (if k<1810002253303254959 then ⟨a6_1058,t6_10⟩ else ⟨a6_1073,t6_11⟩)) else (if k<1810002673904332421 then (if k<1810002287503323917 then ⟨a6_1104,t6_14⟩ else ⟨a6_1105,t6_11⟩) else (if k<1810002704504412287 then ⟨a6_1103,t6_10⟩ else ⟨a6_1106,t6_11⟩))) else (if k<1830002262903258417 then (if k<1820002292603325868 then (if k<1820002283003321116 then ⟨a6_1107,t6_14⟩ else ⟨a6_1108,t6_11⟩) else (if k<1820002706604412618 then ⟨a6_1109,t6_14⟩ else ⟨a6_1106,t6_10⟩)) else (if k<1830002285103321447 then (if k<1830002273703264087 then ⟨a6_952,t6_1⟩ else ⟨a6_1064,t6_11⟩) else (if k<1830002678704333287 then ⟨a6_1110,t6_14⟩ else ⟨a6_1111,t6_10⟩))))) else (if k<1850002714104414031 then (if k<1840002711404413484 then (if k<1840002292603324574 then (if k<1840002268003260368 then (if k<1840002265003258748 then ⟨a6_1096,t6_11⟩ else ⟨a6_952,t6_6⟩) else (if k<1840002279403266524 then ⟨a6_964,t6_6⟩ else ⟨a6_1112,t6_14⟩)) else (if k<1840002679004333078 then (if k<1840002303403330244 then ⟨a6_1102,t6_1⟩ else ⟨a6_1113,t6_14⟩) else (if k<1840002681404333834 then ⟨a6_1037,t6_3⟩ else ⟨a6_1111,t6_11⟩))) else (if k<1850002294703324905 then (if k<1850002270103260699 then (if k<1850002262903256703 then ⟨a6_1114,t6_11⟩ else ⟨a6_1115,t6_14⟩) else (if k<1850002289903322313 then ⟨a6_1116,t6_6⟩ else ⟨a6_1117,t6_14⟩)) else (if k<1850002309103332681 then (if k<1850002297703326525 then ⟨a6_1102,t6_6⟩ else ⟨a6_1118,t6_6⟩) else (if k<1850002711704413275 then ⟨a6_1066,t6_11⟩ else ⟨a6_1045,t6_3⟩)))) else (if k<1870002280903265075 then (if k<1860002299803326856 then (if k<1860002278803264744 then (if k<1860002269803259614 then ⟨a6_1114,t6_10⟩ else ⟨a6_1119,t6_10⟩) else (if k<1860002292603322860 then ⟨a6_1120,t6_10⟩ else ⟨a6_1097,t6_11⟩)) else (if k<1870002272503260161 then (if k<1860002683804333944 then ⟨a6_1121,t6_6⟩ else ⟨a6_1036,t6_8⟩) else (if k<1870002274903261565 then ⟨a6_1122,t6_11⟩ else ⟨a6_1123,t6_11⟩))) else (if k<1870002685904334275 then (if k<1870002299503325771 then (if k<1870002284503267181 then ⟨a6_1124,t6_11⟩ else ⟨a6_1125,t6_11⟩) else (if k<1870002308503330901 then ⟨a6_1119,t6_11⟩ else ⟨a6_1120,t6_11⟩)) else (if k<1870002716504414141 then (if k<1870002686504334491 then ⟨a6_1036,t6_7⟩ else ⟨a6_1036,t6_9⟩) else (if k<1880002277603262112 then ⟨a6_1040,t6_9⟩ else ⟨a6_1121,t6_14⟩)))))))) else (if k<2110002772304358539 then (if k<2000002767204429520 then (if k<1940002768404432904 then (if k<1900002291403268378 then (if k<1880002718604414472 then (if k<1880002310603331232 then (if k<1880002302203326318 then ⟨a6_1126,t6_14⟩ else (if k<1880002304603327722 then ⟨a6_1122,t6_10⟩ else ⟨a6_1116,t6_14⟩)) else (if k<1880002688604334822 then (if k<1880002314203333338 then ⟨a6_1127,t6_14⟩ else ⟨a6_1125,t6_10⟩) else (if k<1880002710204342922 then ⟨a6_946,t6_8⟩ else ⟨a6_1085,t6_12⟩))) else (if k<1890002316303333669 then (if k<1890002285703265941 then (if k<1880002719204414688 then ⟨a6_1058,t6_8⟩ else ⟨a6_1040,t6_8⟩) else (if k<1890002307303328269 then ⟨a6_959,t6_1⟩ else ⟨a6_1128,t6_11⟩)) else (if k<1890002742904423119 then (if k<1890002721304415019 then ⟨a6_1129,t6_11⟩ else ⟨a6_1040,t6_7⟩) else (if k<1900002288403266488 then ⟨a6_1087,t6_12⟩ else ⟨a6_959,t6_6⟩)))) else (if k<1910002726104415885 then (if k<1910002294103268925 then (if k<1900002693404335688 then (if k<1900002315403332098 then ⟨a6_974,t6_6⟩ else ⟨a6_1130,t6_6⟩) else (if k<1900002719804346380 then ⟨a6_1054,t6_3⟩ else ⟨a6_1085,t6_11⟩)) else (if k<1910002321103334535 then (if k<1910002318103332645 then ⟨a6_1131,t6_6⟩ else ⟨a6_975,t6_6⟩) else (if k<1910002724904348331 then ⟨a6_960,t6_6⟩ else ⟨a6_1085,t6_10⟩))) else (if k<1930002714704343257 then (if k<1920002323803335082 then (if k<1910002752504426577 then ⟨a6_1062,t6_3⟩ else ⟨a6_1087,t6_11⟩) else (if k<1920002757604428528 then ⟨a6_960,t6_1⟩ else ⟨a6_1087,t6_10⟩)) else (if k<1940002741404355144 then (if k<1930002735704352707 then ⟨a6_953,t6_15⟩ else ⟨a6_985,t6_10⟩) else (if k<1940002747404423454 then ⟨a6_985,t6_11⟩ else ⟨a6_1132,t6_15⟩))))) else (if k<1990002320503274993 then (if k<1970002335503335741 then (if k<1960002719804343914 then (if k<1950002774104435341 then (if k<1950002724304346715 then ⟨a6_1093,t6_11⟩ else ⟨a6_1133,t6_14⟩) else (if k<1960002305803269584 then ⟨a6_1093,t6_10⟩ else ⟨a6_1134,t6_10⟩)) else (if k<1960002757004426912 then (if k<1960002729404348666 then ⟨a6_1135,t6_14⟩ else ⟨a6_1025,t6_11⟩) else (if k<1970002310903271535 then ⟨a6_1136,t6_14⟩ else ⟨a6_1134,t6_11⟩))) else (if k<1980002340603337692 then (if k<1970002752504424111 then (if k<1970002721904344245 then ⟨a6_1137,t6_10⟩ else ⟨a6_1077,t6_11⟩) else (if k<1970002762104428863 then ⟨a6_1138,t6_14⟩ else ⟨a6_1139,t6_11⟩)) else (if k<1980002740204353042 then (if k<1980002729404347372 then ⟨a6_1137,t6_11⟩ else ⟨a6_1119,t6_6⟩) else (if k<1980002754604424442 then ⟨a6_1140,t6_11⟩ else ⟨a6_1141,t6_11⟩)))) else (if k<2000001960801941200 then (if k<1990002734504349323 then (if k<1990002726704345111 then (if k<1990002321703275911 then ⟨a6_1029,t6_3⟩ else ⟨a6_1142,t6_10⟩) else (if k<1990002731504347703 then ⟨a6_1143,t6_11⟩ else ⟨a6_966,t6_6⟩)) else (if k<1990002762104427569 then (if k<1990002745904355479 then ⟨a6_953,t6_6⟩ else ⟨a6_1144,t6_14⟩) else (if k<1990002772904433239 then ⟨a6_1122,t6_6⟩ else ⟨a6_1145,t6_14⟩))) else (if k<2000002729404345658 then (if k<2000002350203341150 then (if k<2000002327403278348 then ⟨a6_986,t6_4⟩ else ⟨a6_1142,t6_11⟩) else (if k<2000002351403342068 then ⟨a6_1033,t6_3⟩ else ⟨a6_1146,t6_11⟩)) else (if k<2000002759404425308 then (if k<2000002736604349654 then ⟨a6_1147,t6_14⟩ else ⟨a6_953,t6_1⟩) else (if k<2000002764204427900 then ⟨a6_1148,t6_14⟩ else ⟨a6_1149,t6_6⟩)))))) else (if k<2040002752204354896 then (if k<2020002751004356136 then (if k<2010002762104425855 then (if k<2010002331303279369 then (if k<2000002778604435676 then ⟨a6_1132,t6_6⟩ else (if k<2010001980901971501 then ⟨a6_1150,t6_11⟩ else ⟨a6_987,t6_4⟩)) else (if k<2010002736304348569 then (if k<2010002357103344505 then ⟨a6_981,t6_7⟩ else ⟨a6_1146,t6_10⟩) else (if k<2010002745304353699 then ⟨a6_1151,t6_11⟩ else ⟨a6_1130,t6_11⟩))) else (if k<2020002361003345526 then (if k<2020002336403281320 then (if k<2010002769304429851 then ⟨a6_1152,t6_11⟩ else ⟨a6_1132,t6_1⟩) else (if k<2020002337003281806 then ⟨a6_981,t6_8⟩ else ⟨a6_984,t6_8⟩)) else (if k<2020002741404350520 then (if k<2020002739004349116 then ⟨a6_1088,t6_8⟩ else ⟨a6_1122,t6_14⟩) else (if k<2020002747404354030 then ⟨a6_1116,t6_10⟩ else ⟨a6_1127,t6_10⟩)))) else (if k<2030002744104351067 then (if k<2030002021702033927 then (if k<2020002778004433896 then (if k<2020002769004428766 then ⟨a6_1125,t6_14⟩ else ⟨a6_1119,t6_14⟩) else (if k<2030002020502030309 then ⟨a6_1120,t6_14⟩ else ⟨a6_986,t6_5⟩)) else (if k<2030002366103347477 then (if k<2030002342103283757 then ⟨a6_988,t6_4⟩ else ⟨a6_981,t6_9⟩) else (if k<2030002366703347963 then ⟨a6_982,t6_9⟩ else ⟨a6_982,t6_7⟩))) else (if k<2030002780104434227 then (if k<2030002771704429313 then (if k<2030002753104356467 then ⟨a6_1121,t6_11⟩ else ⟨a6_1126,t6_11⟩) else (if k<2030002774104430717 then ⟨a6_1153,t6_11⟩ else ⟨a6_1116,t6_11⟩)) else (if k<2040002042402066064 then (if k<2030002783704436333 then ⟨a6_1127,t6_11⟩ else ⟨a6_1131,t6_11⟩) else (if k<2040002371803349914 then ⟨a6_990,t6_4⟩ else ⟨a6_982,t6_8⟩))))) else (if k<2070002102102155173 then (if k<2050002784904435093 then (if k<2050002061302092735 then (if k<2040002785804436664 then (if k<2040002776804431264 then ⟨a6_1154,t6_1⟩ else ⟨a6_1121,t6_10⟩) else (if k<2050001965301941535 then ⟨a6_1126,t6_10⟩ else ⟨a6_986,t6_0⟩)) else (if k<2050002754904355443 then (if k<2050002352903288133 then ⟨a6_986,t6_6⟩ else ⟨a6_1047,t6_3⟩) else (if k<2050002757904357333 then ⟨a6_1154,t6_6⟩ else ⟨a6_1155,t6_6⟩))) else (if k<2060002382603354290 then (if k<2060002081402123036 then (if k<2060001985401971836 then ⟨a6_1124,t6_6⟩ else ⟨a6_987,t6_0⟩) else (if k<2060002082002124872 then ⟨a6_987,t6_6⟩ else ⟨a6_1156,t6_6⟩)) else (if k<2060002787604435640 then (if k<2060002760604357880 then ⟨a6_1056,t6_3⟩ else ⟨a6_1129,t6_6⟩) else (if k<2060002790604437530 then ⟨a6_1157,t6_6⟩ else ⟨a6_1158,t6_6⟩)))) else (if k<2090002142902217599 then (if k<2080002026202034262 then (if k<2080001970401942192 then (if k<2070002793304438077 then ⟨a6_1159,t6_6⟩ else ⟨a6_1158,t6_1⟩) else (if k<2080002025002030644 then ⟨a6_986,t6_8⟩ else ⟨a6_1005,t6_0⟩)) else (if k<2090001990501972493 then (if k<2090001972501942523 then ⟨a6_988,t6_0⟩ else ⟨a6_987,t6_9⟩) else (if k<2090002046902066399 then ⟨a6_986,t6_9⟩ else ⟨a6_990,t6_0⟩))) else (if k<2110002030102031301 then (if k<2100002065802093070 then (if k<2100001992601972824 then ⟨a6_988,t6_5⟩ else ⟨a6_987,t6_8⟩) else (if k<2110001977301943389 then ⟨a6_986,t6_1⟩ else ⟨a6_988,t6_11⟩)) else (if k<2110002085902123371 then (if k<2110002031302034919 then ⟨a6_1022,t6_3⟩ else ⟨a6_986,t6_11⟩) else (if k<2110002086502125207 then ⟨a6_987,t6_1⟩ else ⟨a6_1156,t6_1⟩))))))) else (if k<2200002819404377088 then (if k<2160002061602068800 then (if k<2140002073002094058 then (if k<2120002777404360490 then (if k<2120002032202031632 then (if k<2120001980001943936 then ⟨a6_1160,t6_11⟩ else (if k<2120001997401973690 then ⟨a6_990,t6_11⟩ else ⟨a6_1161,t6_11⟩)) else (if k<2120002052002067056 then (if k<2120002033402035250 then ⟨a6_1025,t6_3⟩ else ⟨a6_987,t6_11⟩) else (if k<2120002106602155508 then ⟨a6_1156,t6_11⟩ else ⟨a6_1159,t6_1⟩))) else (if k<2130002070902093727 then (if k<2130002000101974237 then (if k<2120002805004438736 then ⟨a6_1160,t6_10⟩ else ⟨a6_1162,t6_11⟩) else (if k<2130002054102067387 then ⟨a6_1163,t6_11⟩ else ⟨a6_1159,t6_11⟩)) else (if k<2140002037002032498 then (if k<2130002810104440687 then ⟨a6_1005,t6_10⟩ else ⟨a6_1162,t6_10⟩) else (if k<2140002038202036116 then ⟨a6_988,t6_12⟩ else ⟨a6_988,t6_8⟩)))) else (if k<2150002058902068253 then (if k<2140002787004363948 then (if k<2140002091602125864 then (if k<2140002091002124028 then ⟨a6_1008,t6_11⟩ else ⟨a6_1005,t6_11⟩) else (if k<2140002147402217934 then ⟨a6_1024,t6_10⟩ else ⟨a6_1013,t6_0⟩)) else (if k<2150002039702033045 then (if k<2140002788204364866 then ⟨a6_1038,t6_3⟩ else ⟨a6_1164,t6_10⟩) else (if k<2150002040902036663 then ⟨a6_990,t6_12⟩ else ⟨a6_990,t6_9⟩))) else (if k<2150002283302462075 then (if k<2150002093702126195 then (if k<2150002093102124359 then ⟨a6_988,t6_9⟩ else ⟨a6_1008,t6_10⟩) else (if k<2150002111702156165 then ⟨a6_1027,t6_11⟩ else ⟨a6_1024,t6_11⟩)) else (if k<2150002819704444145 then (if k<2150002793904367303 then ⟨a6_1041,t6_4⟩ else ⟨a6_1164,t6_11⟩) else (if k<2150002820904445063 then ⟨a6_1046,t6_3⟩ else ⟨a6_1165,t6_11⟩))))) else (if k<2180002118602157362 then (if k<2170002098502127061 then (if k<2160002797804368324 then (if k<2160002113802156496 then (if k<2160002077802094924 then ⟨a6_990,t6_8⟩ else ⟨a6_1013,t6_10⟩) else (if k<2160002306402502096 then ⟨a6_1027,t6_10⟩ else ⟨a6_1051,t6_4⟩)) else (if k<2170002080502095471 then (if k<2160002826604447500 then ⟨a6_1085,t6_8⟩ else ⟨a6_1165,t6_10⟩) else (if k<2170002097902125225 then ⟨a6_1017,t6_11⟩ else ⟨a6_1023,t6_10⟩))) else (if k<2170002803504370761 then (if k<2170002322902520883 then (if k<2170002152502218591 then ⟨a6_1013,t6_11⟩ else ⟨a6_986,t6_12⟩) else (if k<2170002802904370275 then ⟨a6_952,t6_9⟩ else ⟨a6_1085,t6_7⟩)) else (if k<2180002100602125772 then (if k<2170002830504448521 then ⟨a6_1085,t6_9⟩ else ⟨a6_1087,t6_9⟩) else (if k<2180002101202127608 then ⟨a6_1026,t6_11⟩ else ⟨a6_1017,t6_10⟩)))) else (if k<2190002121302157909 then (if k<2180002353202584232 then (if k<2180002343002551184 then (if k<2180002154602218922 then ⟨a6_1023,t6_11⟩ else ⟨a6_987,t6_12⟩) else (if k<2180002346002560904 then ⟨a6_994,t6_13⟩ else ⟨a6_933,t6_13⟩)) else (if k<2180002835604450472 then (if k<2180002808604372712 then ⟨a6_1059,t6_4⟩ else ⟨a6_985,t6_8⟩) else (if k<2180002836204450958 then ⟨a6_1093,t6_8⟩ else ⟨a6_1087,t6_8⟩))) else (if k<2200002159402219788 then (if k<2190002376902626359 then (if k<2190002366102591205 then ⟨a6_1026,t6_10⟩ else ⟨a6_953,t6_9⟩) else (if k<2190002841304452909 then ⟨a6_1063,t6_4⟩ else ⟨a6_1087,t6_7⟩)) else (if k<2200002383802613610 then (if k<2200002287802462410 then ⟨a6_1064,t6_3⟩ else ⟨a6_1065,t6_3⟩) else (if k<2200002392802643040 then ⟨a6_1001,t6_14⟩ else ⟨a6_1015,t6_14⟩)))))) else (if k<2250002332502521875 then (if k<2230002350502561239 then (if k<2210002852104457285 then (if k<2210002404502645747 then (if k<2210002162102220335 then (if k<2210002013301953359 then ⟨a6_1053,t6_3⟩ else ⟨a6_1001,t6_3⟩) else (if k<2210002310902502431 then ⟨a6_1066,t6_3⟩ else ⟨a6_1067,t6_3⟩)) else (if k<2210002412902673341 then (if k<2210002406902653631 then ⟨a6_1166,t6_14⟩ else ⟨a6_1009,t6_14⟩) else (if k<2210002416502685167 then ⟨a6_1167,t6_14⟩ else ⟨a6_1018,t6_14⟩))) else (if k<2220002436602715468 then (if k<2220002327402521218 then (if k<2220002033401983660 then ⟨a6_1061,t6_3⟩ else ⟨a6_1009,t6_3⟩) else (if k<2220002427602685768 then ⟨a6_1001,t6_8⟩ else ⟨a6_1168,t6_14⟩)) else (if k<2230002292902463067 then (if k<2230002022901956817 then ⟨a6_1169,t6_14⟩ else ⟨a6_1170,t6_3⟩) else (if k<2230002347502551519 then ⟨a6_1171,t6_3⟩ else ⟨a6_1001,t6_9⟩)))) else (if k<2240002316002503088 then (if k<2240002043001987118 then (if k<2230002453702735767 then (if k<2230002357702584567 then ⟨a6_1009,t6_9⟩ else ⟨a6_1070,t6_3⟩) else (if k<2240002028001958768 then ⟨a6_959,t6_9⟩ else ⟨a6_1172,t6_4⟩)) else (if k<2240002074202046086 then (if k<2240002073002042468 then ⟨a6_1170,t6_4⟩ else ⟨a6_1001,t6_5⟩) else (if k<2240002295002463398 then ⟨a6_1015,t6_3⟩ else ⟨a6_1173,t6_4⟩))) else (if k<2240002477402777894 then (if k<2240002381402626694 then (if k<2240002370602591540 then ⟨a6_1171,t6_4⟩ else ⟨a6_1009,t6_8⟩) else (if k<2240002474402767904 then ⟨a6_1072,t6_3⟩ else ⟨a6_998,t6_13⟩)) else (if k<2250002094902078223 then (if k<2250002048101989069 then ⟨a6_940,t6_13⟩ else ⟨a6_1172,t6_3⟩) else (if k<2250002318102503419 then ⟨a6_1018,t6_3⟩ else ⟨a6_1173,t6_3⟩))))) else (if k<2260002421002685502 then (if k<2260002299802464264 then (if k<2260002038801963144 then (if k<2250002397302643375 then (if k<2250002388302613945 then ⟨a6_995,t6_0⟩ else ⟨a6_1001,t6_11⟩) else (if k<2250002498102810031 then ⟨a6_1015,t6_11⟩ else ⟨a6_960,t6_9⟩)) else (if k<2260002083802049544 then (if k<2260002082602045926 then ⟨a6_1174,t6_6⟩ else ⟨a6_1005,t6_2⟩) else (if k<2260002113802104894 then ⟨a6_1170,t6_6⟩ else ⟨a6_1001,t6_6⟩))) else (if k<2260002362802585224 then (if k<2260002352602552176 then (if k<2260002334602522206 then ⟨a6_1175,t6_6⟩ else ⟨a6_995,t6_4⟩) else (if k<2260002355602561896 then ⟨a6_1022,t6_5⟩ else ⟨a6_1176,t6_4⟩)) else (if k<2260002411402653966 then (if k<2260002409002646082 then ⟨a6_1171,t6_6⟩ else ⟨a6_1166,t6_11⟩) else (if k<2260002417402673676 then ⟨a6_1009,t6_11⟩ else ⟨a6_1167,t6_11⟩)))) else (if k<2270002302502464811 then (if k<2270002088902051495 then (if k<2270002058901993445 then (if k<2270002044501965581 then ⟨a6_1018,t6_11⟩ else ⟨a6_1177,t6_6⟩) else (if k<2270002087702047877 then ⟨a6_1178,t6_6⟩ else ⟨a6_1008,t6_2⟩)) else (if k<2270002133902135195 then (if k<2270002104502081681 then ⟨a6_1172,t6_6⟩ else ⟨a6_1179,t6_6⟩) else (if k<2270002134502137031 then ⟨a6_1009,t6_6⟩ else ⟨a6_1166,t6_6⟩))) else (if k<2270002364902585555 then (if k<2270002354702552507 then (if k<2270002322902504285 then ⟨a6_1180,t6_6⟩ else ⟨a6_1181,t6_6⟩) else (if k<2270002357702562227 then ⟨a6_1182,t6_4⟩ else ⟨a6_1025,t6_5⟩)) else (if k<2270002386502627351 then (if k<2270002375702592197 then ⟨a6_1173,t6_6⟩ else ⟨a6_996,t6_4⟩) else (if k<2270002432102686103 then ⟨a6_1183,t6_6⟩ else ⟨a6_1168,t6_11⟩)))))))))) else (if k<2880003618604881012 then (if k<2570002735703099347 then (if k<2410002678103082771 then (if k<2320002412002645776 then (if k<2300002120402088008 then (if k<2290002143502138653 then (if k<2280002377802592528 then (if k<2280002123402108352 then (if k<2280002064601995882 then ⟨a6_1169,t6_11⟩ else (if k<2280002109602083632 then ⟨a6_1184,t6_6⟩ else ⟨a6_1185,t6_6⟩)) else (if k<2280002325602504832 then (if k<2280002154602167332 then ⟨a6_1104,t6_3⟩ else ⟨a6_1168,t6_6⟩) else (if k<2280002339402523072 then ⟨a6_1186,t6_6⟩ else ⟨a6_1187,t6_11⟩))) else (if k<2280002458202736102 then (if k<2280002393402614602 then (if k<2280002388602627682 then ⟨a6_996,t6_0⟩ else ⟨a6_1188,t6_6⟩) else (if k<2280002402402644032 then ⟨a6_1030,t6_12⟩ else ⟨a6_1189,t6_11⟩)) else (if k<2290002099702055871 then (if k<2290002098502052253 then ⟨a6_1015,t6_8⟩ else ⟨a6_1112,t6_5⟩) else (if k<2290002128502110303 then ⟨a6_1174,t6_3⟩ else ⟨a6_1133,t6_4⟩)))) else (if k<2290002414102646739 then (if k<2290002362502563093 then (if k<2290002342102523619 then (if k<2290002144102140489 then ⟨a6_1104,t6_4⟩ else ⟨a6_1109,t6_3⟩) else (if k<2290002359502553373 then ⟨a6_1190,t6_11⟩ else ⟨a6_994,t6_14⟩)) else (if k<2290002395502614933 then (if k<2290002369702586421 then ⟨a6_933,t6_14⟩ else ⟨a6_1175,t6_3⟩) else (if k<2290002404502644363 then ⟨a6_986,t6_15⟩ else ⟨a6_1171,t6_14⟩))) else (if k<2290002478902768239 then (if k<2290002422502674333 then (if k<2290002416502654623 then ⟨a6_1035,t6_12⟩ else ⟨a6_987,t6_15⟩) else (if k<2290002426102686159 then ⟨a6_1173,t6_14⟩ else ⟨a6_1191,t6_11⟩)) else (if k<2300002104202054690 then (if k<2290002481902778229 then ⟨a6_1015,t6_9⟩ else ⟨a6_1018,t6_9⟩) else (if k<2300002105402058308 then ⟨a6_1113,t6_5⟩ else ⟨a6_1177,t6_4⟩))))) else (if k<2300002502602810366 then (if k<2300002382602593394 then (if k<2300002195402229758 then (if k<2300002149202142440 then (if k<2300002148602140604 then ⟨a6_1174,t6_4⟩ else ⟨a6_1133,t6_3⟩) else (if k<2300002164202170790 then ⟨a6_1136,t6_4⟩ else ⟨a6_1109,t6_4⟩)) else (if k<2300002365202563640 then (if k<2300002362202553920 then ⟨a6_1015,t6_5⟩ else ⟨a6_999,t6_14⟩) else (if k<2300002372402586968 then ⟨a6_997,t6_14⟩ else ⟨a6_1180,t6_4⟩))) else (if k<2300002424602674664 then (if k<2300002416202647070 then (if k<2300002393402628548 then ⟨a6_1192,t6_11⟩ else ⟨a6_1175,t6_4⟩) else (if k<2300002418602654954 then ⟨a6_1156,t6_15⟩ else ⟨a6_1039,t6_12⟩)) else (if k<2300002437202686760 then (if k<2300002428202686490 then ⟨a6_1193,t6_11⟩ else ⟨a6_1183,t6_14⟩) else (if k<2300002446202716460 then ⟨a6_1159,t6_15⟩ else ⟨a6_1188,t6_14⟩)))) else (if k<2310002439302687091 then (if k<2310002385302593941 then (if k<2310002139302114679 then (if k<2310002126102090445 then ⟨a6_1018,t6_8⟩ else ⟨a6_1177,t6_3⟩) else (if k<2310002169302172741 then ⟨a6_1112,t6_3⟩ else ⟨a6_1136,t6_3⟩)) else (if k<2310002400302615799 then (if k<2310002396102629095 then ⟨a6_1194,t6_11⟩ else ⟨a6_1180,t6_3⟩) else (if k<2310002409302645229 then ⟨a6_1195,t6_11⟩ else ⟨a6_1044,t6_12⟩))) else (if k<2320002159402144980 then (if k<2310002463302736759 then (if k<2310002448302716791 then ⟨a6_1050,t6_12⟩ else ⟨a6_1196,t6_11⟩) else (if k<2320002145002117116 then ⟨a6_1197,t6_11⟩ else ⟨a6_1113,t6_4⟩)) else (if k<2320002205002233216 then (if k<2320002160002146816 then ⟨a6_1144,t6_3⟩ else ⟨a6_1112,t6_4⟩) else (if k<2320002403002616346 then ⟨a6_1104,t6_5⟩ else ⟨a6_1175,t6_14⟩)))))) else (if k<2350002715303163915 then (if k<2330002435702687903 then (if k<2320002487002778886 then (if k<2320002429402675530 then (if k<2320002421002647936 then ⟨a6_988,t6_15⟩ else (if k<2320002423402655820 then ⟨a6_1180,t6_14⟩ else ⟨a6_1198,t6_11⟩)) else (if k<2320002465402737090 then (if k<2320002433002687356 then ⟨a6_1052,t6_12⟩ else ⟨a6_990,t6_15⟩) else (if k<2320002484002768896 then ⟨a6_1199,t6_11⟩ else ⟨a6_998,t6_14⟩))) else (if k<2330002210102235167 then (if k<2330002165702149253 then (if k<2330002165102147417 then ⟨a6_940,t6_14⟩ else ⟨a6_1145,t6_4⟩) else (if k<2330002180102177117 then ⟨a6_1113,t6_3⟩ else ⟨a6_1144,t6_4⟩)) else (if k<2330002426102656367 then (if k<2330002423702648483 then ⟨a6_1133,t6_5⟩ else ⟨a6_1200,t6_11⟩) else (if k<2330002432102676077 then ⟨a6_1181,t6_14⟩ else ⟨a6_1161,t6_15⟩)))) else (if k<2340002446802688504 then (if k<2330002489102779217 then (if k<2330002453102717657 then (if k<2330002444102687957 then ⟨a6_1055,t6_12⟩ else ⟨a6_1186,t6_14⟩) else (if k<2330002486102769227 then ⟨a6_1163,t6_15⟩ else ⟨a6_1003,t6_14⟩)) else (if k<2330002668503081779 then (if k<2330002507702811023 then ⟨a6_1000,t6_14⟩ else ⟨a6_1201,t6_11⟩) else (if k<2340002185802179554 then ⟨a6_1041,t6_5⟩ else ⟨a6_1145,t6_3⟩))) else (if k<2350002220902239543 then (if k<2340002470202737956 then (if k<2340002455802718204 then ⟨a6_1202,t6_11⟩ else ⟨a6_1060,t6_12⟩) else (if k<2340002509802811354 then ⟨a6_1006,t6_0⟩ else ⟨a6_1203,t6_11⟩)) else (if k<2350002490902770093 then (if k<2350002472902738503 then ⟨a6_1013,t6_2⟩ else ⟨a6_1006,t6_4⟩) else (if k<2350002493902780083 then ⟨a6_1064,t6_5⟩ else ⟨a6_1204,t6_4⟩))))) else (if k<2390002395502563343 then (if k<2370002358902514255 then (if k<2360002496602780630 then (if k<2360002335802474234 then (if k<2360002226602241980 then ⟨a6_1041,t6_6⟩ else ⟨a6_1017,t6_2⟩) else (if k<2360002493602770640 then ⟨a6_1041,t6_0⟩ else ⟨a6_1205,t6_4⟩)) else (if k<2360002738403203936 then (if k<2360002514602812220 then ⟨a6_1066,t6_5⟩ else ⟨a6_1010,t6_4⟩) else (if k<2360002739003206042 then ⟨a6_1051,t6_6⟩ else ⟨a6_1206,t6_6⟩))) else (if k<2380002375402533042 then (if k<2370002762103246063 then (if k<2370002517302812767 then ⟨a6_1051,t6_0⟩ else ⟨a6_1010,t6_0⟩) else (if k<2380002345402477692 then ⟨a6_1207,t6_6⟩ else ⟨a6_1041,t6_8⟩)) else (if k<2390002350502479643 then (if k<2380002673003082114 then ⟨a6_1065,t6_8⟩ else ⟨a6_1065,t6_5⟩) else (if k<2390002368502517713 then ⟨a6_1051,t6_9⟩ else ⟨a6_1041,t6_9⟩)))) else (if k<2400002719803164250 then (if k<2400002373602519664 then (if k<2390002405702596391 then (if k<2390002398502573063 then ⟨a6_1067,t6_9⟩ else ⟨a6_1065,t6_9⟩) else (if k<2390002808903328199 then ⟨a6_1059,t6_0⟩ else ⟨a6_1059,t6_5⟩)) else (if k<2400002418602603364 then (if k<2400002385002536500 then ⟨a6_1051,t6_8⟩ else ⟨a6_1014,t6_0⟩) else (if k<2400002429402638518 then ⟨a6_1067,t6_8⟩ else ⟨a6_1063,t6_0⟩))) else (if k<2410002408102576521 then (if k<2410002390102538451 then (if k<2410002361302484019 then ⟨a6_1065,t6_6⟩ else ⟨a6_1059,t6_11⟩) else (if k<2410002405102566801 then ⟨a6_1014,t6_4⟩ else ⟨a6_1012,t6_4⟩)) else (if k<2410002436302625769 then (if k<2410002415302599849 then ⟨a6_1073,t6_5⟩ else ⟨a6_1041,t6_11⟩) else (if k<2410002445302655199 then ⟨a6_1070,t6_11⟩ else ⟨a6_1065,t6_11⟩))))))) else (if k<2460002503802733036 then (if k<2440002466602661364 then (if k<2420002766603246398 then (if k<2420002420402601800 then (if k<2420002367002486456 then (if k<2410002742903204271 then ⟨a6_1007,t6_2⟩ else (if k<2410002743503206377 then ⟨a6_1067,t6_6⟩ else ⟨a6_1208,t6_6⟩)) else (if k<2420002410202568752 then (if k<2420002384402524040 then ⟨a6_1063,t6_11⟩ else ⟨a6_1209,t6_11⟩) else (if k<2420002413202578472 then ⟨a6_1077,t6_5⟩ else ⟨a6_1020,t6_4⟩))) else (if k<2420002459402665790 then (if k<2420002439002641976 then (if k<2420002428202606822 then ⟨a6_1051,t6_11⟩ else ⟨a6_1021,t6_4⟩) else (if k<2420002457002657906 then ⟨a6_1206,t6_11⟩ else ⟨a6_1072,t6_11⟩)) else (if k<2420002469002697326 then (if k<2420002465402685500 then ⟨a6_1210,t6_11⟩ else ⟨a6_1067,t6_11⟩) else (if k<2420002680203083102 then ⟨a6_1208,t6_11⟩ else ⟨a6_1011,t6_2⟩)))) else (if k<2430002489102727627 then (if k<2430002444102643927 then (if k<2430002400902542827 then (if k<2430002390102526477 then ⟨a6_1211,t6_6⟩ else ⟨a6_1212,t6_11⟩) else (if k<2430002433302608773 then ⟨a6_1213,t6_11⟩ else ⟨a6_1021,t6_0⟩)) else (if k<2430002454902658657 then (if k<2430002445902629227 then ⟨a6_1207,t6_11⟩ else ⟨a6_1214,t6_11⟩) else (if k<2430002480102697927 then ⟨a6_1083,t6_12⟩ else ⟨a6_1215,t6_11⟩))) else (if k<2440002424002582848 then (if k<2440002406602545264 then (if k<2430002724903164907 then ⟨a6_1211,t6_11⟩ else ⟨a6_1107,t6_3⟩) else (if k<2440002421002573128 then ⟨a6_1216,t6_11⟩ else ⟨a6_976,t6_14⟩)) else (if k<2440002451002631178 then (if k<2440002431202606176 then ⟨a6_1071,t6_14⟩ else ⟨a6_1059,t6_8⟩) else (if k<2440002460002660608 then ⟨a6_1170,t6_14⟩ else ⟨a6_1041,t6_15⟩))))) else (if k<2450002474102671199 then (if k<2440002748603207034 then (if k<2440002506202747926 then (if k<2440002475002688958 then (if k<2440002469002669248 then ⟨a6_1217,t6_11⟩ else ⟨a6_1172,t6_14⟩) else (if k<2440002478602700784 then ⟨a6_1051,t6_15⟩ else ⟨a6_1086,t6_12⟩)) else (if k<2440002727003165238 then (if k<2440002685003083968 then ⟨a6_1070,t6_8⟩ else ⟨a6_1115,t6_5⟩) else (if k<2440002748003204928 then ⟨a6_1135,t6_4⟩ else ⟨a6_1107,t6_4⟩))) else (if k<2450002436902608613 then (if k<2450002426702575565 then (if k<2440002813403328534 then ⟨a6_1110,t6_3⟩ else ⟨a6_1070,t6_5⟩) else (if k<2450002429702585285 then ⟨a6_1074,t6_14⟩ else ⟨a6_1080,t6_14⟩)) else (if k<2450002454902648303 then (if k<2450002444102613149 then ⟨a6_1063,t6_9⟩ else ⟨a6_1218,t6_11⟩) else (if k<2450002471702663315 then ⟨a6_1059,t6_9⟩ else ⟨a6_1179,t6_14⟩)))) else (if k<2450002750103205259 then (if k<2450002498702731085 then (if k<2450002483702702735 then (if k<2450002480102690909 then ⟨a6_1219,t6_11⟩ else ⟨a6_1089,t6_12⟩) else (if k<2450002489702701385 then ⟨a6_1206,t6_15⟩ else ⟨a6_1185,t6_14⟩)) else (if k<2450002529902790053 then (if k<2450002526902780063 then ⟨a6_1207,t6_15⟩ else ⟨a6_1072,t6_9⟩) else (if k<2450002687703084515 then ⟨a6_1070,t6_9⟩ else ⟨a6_1117,t6_5⟩))) else (if k<2460002460602650740 then (if k<2450002771703247055 then (if k<2450002750703207365 then ⟨a6_1135,t6_3⟩ else ⟨a6_1138,t6_4⟩) else (if k<2460002449802615586 then ⟨a6_1110,t6_4⟩ else ⟨a6_1220,t6_11⟩)) else (if k<2460002470802664984 then (if k<2460002461802635554 then ⟨a6_1063,t6_8⟩ else ⟨a6_1090,t6_12⟩) else (if k<2460002494802703336 then ⟨a6_1221,t6_11⟩ else ⟨a6_1222,t6_11⟩)))))) else (if k<2490002511302710149 then (if k<2470002755503208231 then (if k<2470002484902675575 then (if k<2460002773803247386 then (if k<2460002550602822190 then (if k<2460002515802751384 then ⟨a6_1091,t6_12⟩ else ⟨a6_1223,t6_11⟩) else (if k<2460002731803166104 then ⟨a6_1072,t6_8⟩ else ⟨a6_1115,t6_3⟩)) else (if k<2470002476502667421 then (if k<2470002467502637991 then ⟨a6_1138,t6_3⟩ else ⟨a6_1059,t6_15⟩) else (if k<2470002482502667691 then ⟨a6_1174,t6_14⟩ else ⟨a6_1063,t6_15⟩))) else (if k<2470002536502783521 then (if k<2470002494502707111 then (if k<2470002490902695285 then ⟨a6_1092,t6_12⟩ else ⟨a6_1224,t6_11⟩) else (if k<2470002520902753335 then ⟨a6_1177,t6_14⟩ else ⟨a6_1225,t6_11⟩)) else (if k<2470002734503166651 then (if k<2470002539502793511 then ⟨a6_983,t6_14⟩ else ⟨a6_1076,t6_14⟩) else (if k<2470002754903206125 then ⟨a6_1117,t6_4⟩ else ⟨a6_1147,t6_3⟩)))) else (if k<2480002541602785472 then (if k<2480002496602697722 then (if k<2480002488202670128 then (if k<2470002818503329191 then ⟨a6_1115,t6_4⟩ else ⟨a6_1107,t6_5⟩) else (if k<2480002490602678012 then ⟨a6_1094,t6_12⟩ else ⟨a6_1209,t6_15⟩)) else (if k<2480002505602707712 then (if k<2480002500202709548 then ⟨a6_1178,t6_14⟩ else ⟨a6_1226,t6_11⟩) else (if k<2480002514602737412 then ⟨a6_1212,t6_15⟩ else ⟨a6_1184,t6_14⟩))) else (if k<2480002758203208778 then (if k<2480002560202825648 then (if k<2480002544602795462 then ⟨a6_1075,t6_14⟩ else ⟨a6_1081,t6_14⟩) else (if k<2480002757603206672 then ⟨a6_1227,t6_11⟩ else ⟨a6_1148,t6_4⟩)) else (if k<2480002820603329522 then (if k<2480002778603248252 then ⟨a6_1117,t6_3⟩ else ⟨a6_1147,t6_4⟩) else (if k<2480003151204182992 then ⟨a6_1135,t6_5⟩ else ⟨a6_995,t6_15⟩))))) else (if k<2510003220504307957 then (if k<2500002555402799838 then (if k<2490002781303248799 then (if k<2490002531702757711 then (if k<2490002520302739849 then ⟨a6_1095,t6_12⟩ else ⟨a6_1228,t6_11⟩) else (if k<2490002565302827599 then ⟨a6_1034,t6_0⟩ else ⟨a6_1229,t6_11⟩)) else (if k<2500002537402760148 then (if k<2490003180904249149 then ⟨a6_1148,t6_3⟩ else ⟨a6_1230,t6_15⟩) else (if k<2500002552402789848 then ⟨a6_1034,t6_4⟩ else ⟨a6_1031,t6_4⟩))) else (if k<2510002561102802275 then (if k<2500003190804241800 then (if k<2500002825403330388 then ⟨a6_1096,t6_5⟩ else ⟨a6_1016,t6_2⟩) else (if k<2510002558102792285 then ⟨a6_964,t6_11⟩ else ⟨a6_1097,t6_5⟩)) else (if k<2510002828103330935 then (if k<2510002576102831975 then ⟨a6_1043,t6_4⟩ else ⟨a6_1049,t6_4⟩) else (if k<2510003210904272101 then ⟨a6_1019,t6_2⟩ else ⟨a6_981,t6_14⟩)))) else (if k<2540003281404400684 then (if k<2530003251704334527 then (if k<2520003240604338258 then (if k<2520002581802834412 then ⟨a6_1118,t6_11⟩ else ⟨a6_1049,t6_0⟩) else (if k<2530003155704183327 then ⟨a6_982,t6_14⟩ else ⟨a6_1104,t6_12⟩)) else (if k<2540003185404249484 then (if k<2540002721003093938 then ⟨a6_974,t6_11⟩ else ⟨a6_1007,t6_0⟩) else (if k<2540003272404366664 then ⟨a6_1109,t6_12⟩ else ⟨a6_984,t6_14⟩))) else (if k<2560002767803176074 then (if k<2550003302104432821 then (if k<2550003195304242135 then ⟨a6_1088,t6_14⟩ else ⟨a6_1104,t6_10⟩) else (if k<2560002730603097396 then ⟨a6_975,t6_11⟩ else ⟨a6_1073,t6_3⟩)) else (if k<2560003215404272436 then (if k<2560003160804183984 then ⟨a6_1041,t6_1⟩ else ⟨a6_1176,t6_11⟩) else (if k<2560003225004308292 then ⟨a6_1104,t6_11⟩ else ⟨a6_1109,t6_10⟩)))))))) else (if k<2740003611404927294 then (if k<2640003650405352144 then (if k<2600003306604433156 then (if k<2590003167704185181 then (if k<2580002814603258222 then (if k<2570003162904184315 then (if k<2570002790903216095 then ⟨a6_1077,t6_3⟩ else (if k<2570002791503218201 then ⟨a6_1051,t6_1⟩ else ⟨a6_1206,t6_1⟩)) else (if k<2570003245104338593 then (if k<2570003190504250141 then ⟨a6_1231,t6_14⟩ else ⟨a6_1232,t6_11⟩) else (if k<2580002777403179532 then ⟨a6_1109,t6_11⟩ else ⟨a6_1007,t6_10⟩))) else (if k<2590002746503103723 then (if k<2580003200404242792 then (if k<2580003192604250472 then ⟨a6_1207,t6_1⟩ else ⟨a6_1233,t6_14⟩) else (if k<2580003256204334862 then ⟨a6_995,t6_1⟩ else ⟨a6_1112,t6_10⟩)) else (if k<2590002800503219553 then (if k<2590002782503181483 then ⟨a6_1059,t6_12⟩ else ⟨a6_1011,t6_11⟩) else (if k<2590002801103221659 then ⟨a6_1007,t6_11⟩ else ⟨a6_1079,t6_10⟩)))) else (if k<2600002806203223610 then (if k<2590003276904366999 then (if k<2590003220504273093 then (if k<2590003202504243123 then ⟨a6_1204,t6_11⟩ else ⟨a6_995,t6_6⟩) else (if k<2590003230104308949 then ⟨a6_1022,t6_6⟩ else ⟨a6_1230,t6_1⟩)) else (if k<2600002752203106160 then (if k<2590003285904401019 then ⟨a6_1112,t6_11⟩ else ⟨a6_1113,t6_11⟩) else (if k<2600002805603221504 then ⟨a6_1063,t6_12⟩ else ⟨a6_1011,t6_10⟩))) else (if k<2600003197404251338 then (if k<2600002861403340358 then (if k<2600002824203261680 then ⟨a6_1084,t6_11⟩ else ⟨a6_1079,t6_11⟩) else (if k<2600003170404185728 then ⟨a6_1016,t6_0⟩ else ⟨a6_1234,t6_14⟩)) else (if k<2600003232204309280 then (if k<2600003222604273424 then ⟨a6_1235,t6_14⟩ else ⟨a6_1236,t6_6⟩) else (if k<2600003250204339250 then ⟨a6_1230,t6_6⟩ else ⟨a6_1105,t6_6⟩))))) else (if k<2620003291004401676 then (if k<2620002816403225880 then (if k<2610003207304243989 then (if k<2610002829303263631 then (if k<2610002793303185859 then ⟨a6_1113,t6_10⟩ else ⟨a6_1016,t6_10⟩) else (if k<2610003200104251885 then ⟨a6_1084,t6_10⟩ else ⟨a6_1205,t6_11⟩)) else (if k<2610003261304335519 then (if k<2610003252304339581 then ⟨a6_1237,t6_10⟩ else ⟨a6_1238,t6_6⟩) else (if k<2620002799003188296 then ⟨a6_1239,t6_10⟩ else ⟨a6_1019,t6_11⟩))) else (if k<2620003227404274290 then (if k<2620002871003343816 then (if k<2620002817003227986 then ⟨a6_1078,t6_10⟩ else ⟨a6_1016,t6_11⟩) else (if k<2620003210004244536 then ⟨a6_1041,t6_12⟩ else ⟨a6_1240,t6_11⟩)) else (if k<2620003263404335850 then (if k<2620003237004310146 then ⟨a6_1241,t6_11⟩ else ⟨a6_1237,t6_11⟩) else (if k<2620003282004367656 then ⟨a6_1242,t6_11⟩ else ⟨a6_1243,t6_11⟩)))) else (if k<2630003284104367987 then (if k<2630002876103345767 then (if k<2630002822703230423 then (if k<2630002822103228317 then ⟨a6_1239,t6_11⟩ else ⟨a6_1082,t6_11⟩) else (if k<2630002840103268007 then ⟨a6_1019,t6_10⟩ else ⟨a6_1078,t6_11⟩)) else (if k<2630003239704310693 then (if k<2630003230104274837 then ⟨a6_1051,t6_12⟩ else ⟨a6_1238,t6_14⟩) else (if k<2630003257104340447 then ⟨a6_1240,t6_10⟩ else ⟨a6_1236,t6_14⟩))) else (if k<2640002845803270444 then (if k<2630003311704433813 then (if k<2630003293104402007 then ⟨a6_1244,t6_14⟩ else ⟨a6_1245,t6_14⟩) else (if k<2630003617705271947 then ⟨a6_1243,t6_10⟩ else ⟨a6_996,t6_15⟩)) else (if k<2640003268204336716 then (if k<2640003259804340994 then ⟨a6_1082,t6_10⟩ else ⟨a6_1246,t6_11⟩) else (if k<2640003313804434144 then ⟨a6_1006,t6_1⟩ else ⟨a6_1247,t6_11⟩)))))) else (if k<2700003771605535816 then (if k<2670003321304435557 then (if k<2660002892603352580 then (if k<2650003288904368853 then (if k<2650002886903350143 then ⟨a6_1248,t6_15⟩ else (if k<2650003270904337263 then ⟨a6_1096,t6_3⟩ else ⟨a6_1006,t6_6⟩)) else (if k<2650003513304762675 then (if k<2650003297904402873 then ⟨a6_1064,t6_6⟩ else ⟨a6_1249,t6_6⟩) else (if k<2650003657305330755 then ⟨a6_952,t6_11⟩ else ⟨a6_1085,t6_14⟩))) else (if k<2660003536404802696 then (if k<2660003300604403420 then (if k<2660003291604369400 then ⟨a6_1097,t6_3⟩ else ⟨a6_1250,t6_6⟩) else (if k<2660003318604435010 then ⟨a6_1066,t6_6⟩ else ⟨a6_1010,t6_6⟩)) else (if k<2660003677405361056 then (if k<2660003543004828832 then ⟨a6_939,t6_14⟩ else ⟨a6_1102,t6_11⟩) else (if k<2660003690005410952 then ⟨a6_966,t6_11⟩ else ⟨a6_1087,t6_14⟩)))) else (if k<2690003612904950989 then (if k<2680003622205272282 then (if k<2670003710105441253 then (if k<2670003566104868853 then ⟨a6_1010,t6_1⟩ else ⟨a6_942,t6_14⟩) else (if k<2680003583204884832 then ⟨a6_1149,t6_11⟩ else ⟨a6_959,t6_11⟩)) else (if k<2690003203704195151 then (if k<2680003718205423482 then ⟨a6_1133,t6_12⟩ else ⟨a6_1155,t6_11⟩) else (if k<2690003606904926959 then ⟨a6_1107,t6_12⟩ else ⟨a6_944,t6_14⟩))) else (if k<2700003233404261308 then (if k<2690003738905455619 then (if k<2690003654905352479 then ⟨a6_1042,t6_14⟩ else ⟨a6_1136,t6_12⟩) else (if k<2690003750905503679 then ⟨a6_985,t6_14⟩ else ⟨a6_1093,t6_14⟩)) else (if k<2700003636604993116 then (if k<2700003517804763010 then ⟨a6_1110,t6_12⟩ else ⟨a6_995,t6_11⟩) else (if k<2700003661805331090 then ⟨a6_960,t6_11⟩ else ⟨a6_1133,t6_11⟩))))) else (if k<2730003248104266717 then (if k<2720003218404200560 then (if k<2710003547504829167 then (if k<2710003243304253959 then (if k<2710003213304198609 then ⟨a6_1157,t6_11⟩ else ⟨a6_1012,t6_11⟩) else (if k<2710003540904803031 then ⟨a6_1014,t6_11⟩ else ⟨a6_1098,t6_14⟩)) else (if k<2710003681905361391 then (if k<2710003627305272939 then ⟨a6_1230,t6_11⟩ else ⟨a6_1251,t6_14⟩) else (if k<2710003694505411287 then ⟨a6_1133,t6_10⟩ else ⟨a6_1136,t6_11⟩))) else (if k<2720003570604869188 then (if k<2720003263404284260 then (if k<2720003243004264766 then ⟨a6_1252,t6_14⟩ else ⟨a6_1253,t6_11⟩) else (if k<2720003273004320116 then ⟨a6_1134,t6_14⟩ else ⟨a6_1254,t6_11⟩)) else (if k<2720003660005353136 then (if k<2720003629405273270 then ⟨a6_1099,t6_14⟩ else ⟨a6_1182,t6_11⟩) else (if k<2720003714605441588 then ⟨a6_1255,t6_14⟩ else ⟨a6_1136,t6_10⟩)))) else (if k<2740003229204204936 then (if k<2730003587704885167 then (if k<2730003293104350417 then (if k<2730003252904257417 then ⟨a6_1256,t6_14⟩ else ⟨a6_1029,t6_0⟩) else (if k<2730003522904763667 then ⟨a6_1137,t6_14⟩ else ⟨a6_1028,t6_0⟩)) else (if k<2730003666905331747 then (if k<2730003662105353467 then ⟨a6_1006,t6_11⟩ else ⟨a6_1257,t6_11⟩) else (if k<2730003722705423817 then ⟨a6_1237,t6_6⟩ else ⟨a6_1144,t6_10⟩))) else (if k<2740003304204346686 then (if k<2740003273004287718 then (if k<2740003258004259368 then ⟨a6_1031,t6_11⟩ else ⟨a6_1029,t6_4⟩) else (if k<2740003282604323574 then ⟨a6_1030,t6_4⟩ else ⟨a6_1033,t6_0⟩)) else (if k<2740003546004803688 then (if k<2740003525004763998 then ⟨a6_1034,t6_11⟩ else ⟨a6_1028,t6_4⟩) else (if k<2740003552604829824 then ⟨a6_1083,t6_4⟩ else ⟨a6_1032,t6_0⟩))))))) else (if k<2780003582604871042 then (if k<2760003577804870176 then (if k<2750003548104804019 then (if k<2740003755405504014 then (if k<2740003669005332078 then (if k<2740003617404951324 then ⟨a6_1100,t6_14⟩ else (if k<2740003634205274136 then ⟨a6_1101,t6_14⟩ else ⟨a6_1258,t6_11⟩)) else (if k<2740003699605411944 then (if k<2740003687005362048 then ⟨a6_1025,t6_6⟩ else ⟨a6_996,t6_6⟩) else (if k<2740003743405455954 then ⟨a6_1240,t6_6⟩ else ⟨a6_1144,t6_11⟩))) else (if k<2750003287704325525 then (if k<2750003258904271093 then (if k<2750003234904207373 then ⟨a6_1145,t6_11⟩ else ⟨a6_1259,t6_14⟩) else (if k<2750003278104289669 then ⟨a6_1260,t6_14⟩ else ⟨a6_1127,t6_5⟩)) else (if k<2750003324904378823 then (if k<2750003302704353875 then ⟨a6_1033,t6_4⟩ else ⟨a6_1035,t6_4⟩) else (if k<2750003333904412843 then ⟨a6_1142,t6_14⟩ else ⟨a6_1146,t6_14⟩)))) else (if k<2750003719705442245 then (if k<2750003641104993451 then (if k<2750003575704869845 then (if k<2750003554704830155 then ⟨a6_1116,t6_5⟩ else ⟨a6_1032,t6_4⟩) else (if k<2750003636905274683 then ⟨a6_1086,t6_4⟩ else ⟨a6_1261,t6_14⟩)) else (if k<2750003689105362379 then (if k<2750003666905354333 then ⟨a6_1010,t6_11⟩ else ⟨a6_1262,t6_14⟩) else (if k<2750003701705412275 then ⟨a6_996,t6_1⟩ else ⟨a6_1139,t6_6⟩))) else (if k<2760003307804355826 then (if k<2760003264604273530 then (if k<2750003776105536151 then ⟨a6_1248,t6_6⟩ else ⟨a6_1145,t6_10⟩) else (if k<2760003268804263744 then ⟨a6_1043,t6_11⟩ else ⟨a6_1029,t6_8⟩)) else (if k<2760003354604444980 then (if k<2760003313804350144 then ⟨a6_1126,t6_5⟩ else ⟨a6_1030,t6_8⟩) else (if k<2760003529804764864 then ⟨a6_1049,t6_11⟩ else ⟨a6_1028,t6_8⟩))))) else (if k<2770003616504927951 then (if k<2770003298504329901 then (if k<2760003721805442576 then (if k<2760003669605354880 then (if k<2760003592804885824 then ⟨a6_1121,t6_5⟩ else ⟨a6_1083,t6_8⟩) else (if k<2760003673805332944 then ⟨a6_1263,t6_11⟩ else ⟨a6_1264,t6_11⟩)) else (if k<2770003274504266181 then (if k<2760003727805424474 then ⟨a6_1248,t6_1⟩ else ⟨a6_1249,t6_11⟩) else (if k<2770003288904294045 then ⟨a6_1033,t6_9⟩ else ⟨a6_1052,t6_9⟩))) else (if k<2770003532504765411 then (if k<2770003334504382281 then (if k<2770003318904352095 then ⟨a6_1029,t6_9⟩ else ⟨a6_1053,t6_9⟩) else (if k<2770003343504416301 then ⟨a6_1035,t6_9⟩ else ⟨a6_1030,t6_9⟩)) else (if k<2770003559504831021 then (if k<2770003552904804885 then ⟨a6_1032,t6_9⟩ else ⟨a6_1092,t6_9⟩) else (if k<2770003594904886155 then ⟨a6_1028,t6_9⟩ else ⟨a6_1054,t6_9⟩)))) else (if k<2780003294604296482 then (if k<2770003706505413141 then (if k<2770003676505333491 then (if k<2770003622504951981 then ⟨a6_1086,t6_9⟩ else ⟨a6_1083,t6_9⟩) else (if k<2770003693905363245 then ⟨a6_1240,t6_14⟩ else ⟨a6_1236,t6_10⟩)) else (if k<2770003748505456611 then (if k<2770003729905424805 then ⟨a6_1237,t6_14⟩ else ⟨a6_1245,t6_10⟩) else (if k<2770003760505504671 then ⟨a6_1243,t6_14⟩ else ⟨a6_1239,t6_14⟩))) else (if k<2780003348604418252 then (if k<2780003318604360202 then (if k<2780003304204332338 then ⟨a6_981,t6_13⟩ else ⟨a6_1033,t6_8⟩) else (if k<2780003339604384232 then ⟨a6_982,t6_13⟩ else ⟨a6_984,t6_13⟩)) else (if k<2780003555604805432 then (if k<2780003364204448438 then ⟨a6_1088,t6_13⟩ else ⟨a6_1035,t6_8⟩) else (if k<2780003562204831568 then ⟨a6_939,t6_13⟩ else ⟨a6_1032,t6_8⟩)))))) else (if k<2810003626104929695 then (if k<2790003729305443989 then (if k<2780003762605505002 then (if k<2780003696605363792 then (if k<2780003624604952312 then (if k<2780003618604928282 then ⟨a6_942,t6_13⟩ else ⟨a6_944,t6_13⟩) else (if k<2780003646204994108 then ⟨a6_1042,t6_13⟩ else ⟨a6_1086,t6_8⟩)) else (if k<2780003726605443442 then (if k<2780003709205413688 then ⟨a6_1238,t6_11⟩ else ⟨a6_1265,t6_11⟩) else (if k<2780003750605456942 then ⟨a6_1236,t6_11⟩ else ⟨a6_1244,t6_11⟩))) else (if k<2790003369304450389 then (if k<2790003324304362639 then (if k<2780003781205536808 then ⟨a6_1245,t6_11⟩ else ⟨a6_1250,t6_11⟩) else (if k<2790003329704356471 then ⟨a6_1060,t6_9⟩ else ⟨a6_1047,t6_0⟩)) else (if k<2790003599704887021 then (if k<2790003585304871589 then ⟨a6_1061,t6_9⟩ else ⟨a6_1095,t6_9⟩) else (if k<2790003648304994439 then ⟨a6_1048,t6_0⟩ else ⟨a6_1062,t6_9⟩)))) else (if k<2800003629404953178 then (if k<2800003350404388608 then (if k<2790003783305537139 then (if k<2790003734705425671 then ⟨a6_1238,t6_10⟩ else ⟨a6_1266,t6_1⟩) else (if k<2800003335404358908 then ⟨a6_1244,t6_10⟩ else ⟨a6_1047,t6_4⟩)) else (if k<2800003602404887568 then (if k<2800003359404422628 then ⟨a6_1044,t6_4⟩ else ⟨a6_1151,t6_5⟩) else (if k<2800003623404929148 then ⟨a6_1048,t6_4⟩ else ⟨a6_1090,t6_4⟩))) else (if k<2800003979805851630 then (if k<2800003755405457808 then (if k<2800003737405426218 then ⟨a6_1130,t6_5⟩ else ⟨a6_1266,t6_6⟩) else (if k<2800003767405505868 then ⟨a6_1140,t6_6⟩ else ⟨a6_1242,t6_6⟩)) else (if k<2810003365104425065 then (if k<2810003356104391045 then ⟨a6_1036,t6_14⟩ else ⟨a6_1153,t6_5⟩) else (if k<2810003380104454765 then ⟨a6_1055,t6_4⟩ else ⟨a6_1056,t6_4⟩))))) else (if k<2850003702905364303 then (if k<2820003385804457202 then (if k<2810003770105506415 then (if k<2810003653104995305 then (if k<2810003632104953725 then ⟨a6_1131,t6_5⟩ else ⟨a6_1094,t6_4⟩) else (if k<2810003758105458355 then ⟨a6_1057,t6_4⟩ else ⟨a6_1247,t6_6⟩)) else (if k<2810004002905891651 then (if k<2810003788105538005 then ⟨a6_1150,t6_6⟩ else ⟨a6_1267,t6_6⟩) else (if k<2810004012505931827 then ⟨a6_953,t6_11⟩ else ⟨a6_1040,t6_14⟩))) else (if k<2830004049705973787 then (if k<2820003790805538552 then (if k<2820003655804995852 then ⟨a6_1056,t6_0⟩ else ⟨a6_1057,t6_0⟩) else (if k<2820004035605971848 then ⟨a6_1267,t6_1⟩ else ⟨a6_1132,t6_11⟩)) else (if k<2840004073406015914 then (if k<2840003670205284106 then ⟨a6_1154,t6_11⟩ else ⟨a6_1135,t6_12⟩) else (if k<2840004082406053984 then ⟨a6_946,t6_14⟩ else ⟨a6_1058,t6_14⟩)))) else (if k<2870003588904814855 then (if k<2860003679805287564 then (if k<2850004106106096111 then (if k<2850003984305851965 then ⟨a6_1138,t6_12⟩ else ⟨a6_1103,t6_14⟩) else (if k<2860003565804774834 then ⟨a6_1158,t6_11⟩ else ⟨a6_1107,t6_10⟩)) else (if k<2860004007405891986 then (if k<2860003709805342914 then ⟨a6_1268,t6_14⟩ else ⟨a6_1160,t6_14⟩) else (if k<2860004017005932162 then ⟨a6_996,t6_11⟩ else ⟨a6_1106,t6_14⟩))) else (if k<2870003729905373215 then (if k<2870003684905289515 then (if k<2870003595504840991 then ⟨a6_1107,t6_11⟩ else ⟨a6_1110,t6_10⟩) else (if k<2870003712505367761 then ⟨a6_1020,t6_11⟩ else ⟨a6_1269,t6_14⟩)) else (if k<2870004040105972183 then (if k<2870003742505423111 then ⟨a6_1021,t6_11⟩ else ⟨a6_1162,t6_14⟩) else (if k<2880003575404778292 then ⟨a6_1248,t6_11⟩ else ⟨a6_1014,t6_1⟩))))))))) else (if k<3340005351408742034 then (if k<3040004047005869198 then (if k<2920004061405975110 then (if k<2900003803405515838 then (if k<2890003991505852953 then (if k<2890003598504818313 then (if k<2880003762605453412 then (if k<2880003717605369712 then ⟨a6_1110,t6_11⟩ else (if k<2880003719405346372 then ⟨a6_1270,t6_11⟩ else ⟨a6_1120,t6_5⟩)) else (if k<2880004054205974122 then (if k<2880003989405852622 then ⟨a6_1271,t6_11⟩ else ⟨a6_1119,t6_5⟩) else (if k<2890003580504780243 then ⟨a6_1266,t6_11⟩ else ⟨a6_1014,t6_6⟩))) else (if k<2890003724505348323 then (if k<2890003635704896991 then (if k<2890003605104844449 then ⟨a6_1073,t6_6⟩ else ⟨a6_1254,t6_1⟩) else (if k<2890003695705293891 then ⟨a6_1115,t6_10⟩ else ⟨a6_1272,t6_11⟩)) else (if k<2890003752105426569 then (if k<2890003739505376673 then ⟨a6_1039,t6_4⟩ else ⟨a6_1038,t6_4⟩) else (if k<2890003770705435641 then ⟨a6_1125,t6_5⟩ else ⟨a6_1273,t6_11⟩)))) else (if k<2900003659404939118 then (if k<2890004086906054319 then (if k<2890004022105932819 then (if k<2890004012505892643 then ⟨a6_1089,t6_4⟩ else ⟨a6_1037,t6_4⟩) else (if k<2890004077906016249 then ⟨a6_1122,t6_5⟩ else ⟨a6_1111,t6_14⟩)) else (if k<2900003610204846400 then (if k<2900003603604820264 then ⟨a6_1114,t6_14⟩ else ⟨a6_1274,t6_6⟩) else (if k<2900003628204884470 then ⟨a6_1254,t6_6⟩ else ⟨a6_1108,t6_6⟩))) else (if k<2900003744605378624 then (if k<2900003701405296328 then (if k<2900003665404963148 then ⟨a6_1115,t6_11⟩ else ⟨a6_1117,t6_11⟩) else (if k<2900003728405374088 then ⟨a6_1275,t6_14⟩ else ⟨a6_1276,t6_14⟩)) else (if k<2900003772205456870 then (if k<2900003757205428520 then ⟨a6_1038,t6_0⟩ else ⟨a6_1050,t6_4⟩) else (if k<2900003791405467778 then ⟨a6_1046,t6_4⟩ else ⟨a6_1164,t6_14⟩))))) else (if k<2910004059305974779 then (if k<2910003689105005275 then (if k<2900004110606096446 then (if k<2900004024205933150 then (if k<2900004014605892974 then ⟨a6_1165,t6_14⟩ else ⟨a6_1037,t6_0⟩) else (if k<2900004045205972840 then ⟨a6_1091,t6_4⟩ else ⟨a6_1045,t6_4⟩)) else (if k<2910003633304886421 then (if k<2910003591304784619 then ⟨a6_1267,t6_11⟩ else ⟨a6_1277,t6_10⟩) else (if k<2910003645304900449 then ⟨a6_1278,t6_6⟩ else ⟨a6_1279,t6_10⟩))) else (if k<2910003780305439099 then (if k<2910003735305352699 then (if k<2910003734105376525 then ⟨a6_1117,t6_10⟩ else ⟨a6_1280,t6_11⟩) else (if k<2910003777305458821 then ⟨a6_1044,t6_9⟩ else ⟨a6_1046,t6_0⟩)) else (if k<2910003996305853819 then (if k<2910003824105547975 then ⟨a6_1047,t6_9⟩ else ⟨a6_1281,t6_11⟩) else (if k<2910004047305973171 then ⟨a6_1090,t6_9⟩ else ⟨a6_1045,t6_0⟩)))) else (if k<2920003755405383000 then (if k<2920003650404902400 then (if k<2920003614404824640 then (if k<2920003597004787056 then ⟨a6_1048,t6_9⟩ else ⟨a6_1282,t6_11⟩) else (if k<2920003621004850776 then ⟨a6_1283,t6_11⟩ else ⟨a6_1277,t6_11⟩)) else (if k<2920003675004966606 then (if k<2920003669004942576 then ⟨a6_1284,t6_11⟩ else ⟨a6_1285,t6_11⟩) else (if k<2920003741005355136 then ⟨a6_1279,t6_11⟩ else ⟨a6_1085,t6_13⟩))) else (if k<2920003813005519296 then (if k<2920003785405441050 then (if k<2920003768005432896 then ⟨a6_1038,t6_8⟩ else ⟨a6_1087,t6_13⟩) else (if k<2920003801005471236 then ⟨a6_1039,t6_8⟩ else ⟨a6_985,t6_13⟩)) else (if k<2920004019405893840 then (if k<2920003999005854366 then ⟨a6_1093,t6_13⟩ else ⟨a6_1036,t6_13⟩) else (if k<2920004029005934016 then ⟨a6_1037,t6_8⟩ else ⟨a6_1040,t6_13⟩)))))) else (if k<2950003684904948903 then (if k<2930004022105894387 then (if k<2930003680104968557 then (if k<2930003620104827077 then (if k<2920004083006016906 then ⟨a6_1089,t6_8⟩ else (if k<2920004092006054976 then ⟨a6_946,t6_13⟩ else ⟨a6_1058,t6_13⟩)) else (if k<2930003644104890797 then (if k<2930003626704853213 then ⟨a6_1278,t6_14⟩ else ⟨a6_1282,t6_10⟩) else (if k<2930003674104944527 then ⟨a6_1274,t6_14⟩ else ⟨a6_1286,t6_14⟩))) else (if k<2930003788105463197 then (if k<2930003761105385437 then (if k<2930003698705008733 then ⟨a6_1287,t6_14⟩ else ⟨a6_1285,t6_10⟩) else (if k<2930003773705435333 then ⟨a6_1046,t6_9⟩ else ⟨a6_1055,t6_9⟩)) else (if k<2930003818105521247 then (if k<2930003806105473187 then ⟨a6_1038,t6_9⟩ else ⟨a6_1050,t6_9⟩) else (if k<2930003833705551433 then ⟨a6_1039,t6_9⟩ else ⟨a6_1056,t6_9⟩)))) else (if k<2940003703805010684 then (if k<2930004094106055307 then (if k<2930004052105974037 then (if k<2930004031705934563 then ⟨a6_1045,t6_9⟩ else ⟨a6_1094,t6_9⟩) else (if k<2930004085106017237 then ⟨a6_1037,t6_9⟩ else ⟨a6_1091,t6_9⟩)) else (if k<2940003649804893234 then (if k<2930004115706097103 then ⟨a6_1089,t6_9⟩ else ⟨a6_1057,t6_9⟩) else (if k<2940003661204906776 then ⟨a6_1288,t6_11⟩ else ⟨a6_1034,t6_1⟩))) else (if k<2940004054805974584 then (if k<2940003796205445426 then (if k<2940003793805465634 then ⟨a6_1289,t6_11⟩ else ⟨a6_1046,t6_8⟩) else (if k<2940003838805553384 then ⟨a6_1053,t6_0⟩ else ⟨a6_1050,t6_8⟩)) else (if k<2940004117806097434 then (if k<2940004066205975976 then ⟨a6_1045,t6_8⟩ else ⟨a6_1054,t6_0⟩) else (if k<2950003666904909213 then ⟨a6_1091,t6_8⟩ else ⟨a6_1034,t6_6⟩))))) else (if k<2960004122606098300 then (if k<2960003690604951340 then (if k<2950003828905525623 then (if k<2950003801905447863 then (if k<2950003690904972933 then ⟨a6_1096,t6_6⟩ else ⟨a6_1290,t6_6⟩) else (if k<2950003816905477563 then ⟨a6_1053,t6_4⟩ else ⟨a6_1052,t6_4⟩)) else (if k<2950004089906018103 then (if k<2950004068905976523 then ⟨a6_1123,t6_5⟩ else ⟨a6_1054,t6_4⟩) else (if k<2950004098906056173 then ⟨a6_1092,t6_4⟩ else ⟨a6_1124,t6_5⟩))) else (if k<2960003834605528060 then (if k<2960003714605015060 then (if k<2960003696604975370 then ⟨a6_1291,t6_6⟩ else ⟨a6_1097,t6_6⟩) else (if k<2960003822605480000 then ⟨a6_1049,t6_6⟩ else ⟨a6_1128,t6_5⟩)) else (if k<2960004092606018650 then (if k<2960003849605557760 then ⟨a6_1060,t6_4⟩ else ⟨a6_1061,t6_4⟩) else (if k<2960004101606056720 then ⟨a6_1129,t6_5⟩ else ⟨a6_1095,t6_4⟩)))) else (if k<3020003041403064220 then (if k<2990002980502971493 then (if k<2970003855305560197 then (if k<2970003720305017497 then ⟨a6_1062,t6_4⟩ else ⟨a6_1049,t6_1⟩) else (if k<2970004125306098847 then ⟨a6_1061,t6_0⟩ else ⟨a6_1062,t6_0⟩)) else (if k<3010003021303033919 then (if k<2990004410906549749 then ⟨a6_1170,t6_0⟩ else ⟨a6_952,t6_12⟩) else (if k<3010004032305863789 then ⟨a6_1001,t6_1⟩ else ⟨a6_1135,t6_11⟩))) else (if k<3030003062103096357 then (if k<3020004055405903810 then (if k<3020003042003066056 then ⟨a6_1009,t6_1⟩ else ⟨a6_1166,t6_1⟩) else (if k<3020004065005943986 then ⟨a6_1135,t6_10⟩ else ⟨a6_1138,t6_11⟩)) else (if k<3030004088105984007 then (if k<3030004041905867247 then ⟨a6_1168,t6_1⟩ else ⟨a6_1277,t6_6⟩) else (if k<3040003081003123028 then ⟨a6_1138,t6_10⟩ else ⟨a6_1104,t6_0⟩))))))) else (if k<3180004852207572882 then (if k<3080004422606551072 then (if k<3060004158606108270 then (if k<3050004070105909219 then (if k<3040004102205985946 then (if k<3040004065005907268 then ⟨a6_1077,t6_6⟩ else (if k<3040004074605947444 then ⟨a6_1021,t6_6⟩ else ⟨a6_1282,t6_6⟩)) else (if k<3050003101703155165 then (if k<3040004415406550084 then ⟨a6_1147,t6_10⟩ else ⟨a6_995,t6_12⟩) else (if k<3050003102903158783 then ⟨a6_1109,t6_0⟩ else ⟨a6_1174,t6_0⟩))) else (if k<3050004134906066143 then (if k<3050004097705987465 then (if k<3050004079705949395 then ⟨a6_1021,t6_1⟩ else ⟨a6_1141,t6_6⟩) else (if k<3050004125906028073 then ⟨a6_1271,t6_6⟩ else ⟨a6_1147,t6_11⟩)) else (if k<3060004102805989416 then (if k<3060004057805873574 then ⟨a6_1148,t6_11⟩ else ⟨a6_1292,t6_11⟩) else (if k<3060004111805989404 then ⟨a6_1271,t6_1⟩ else ⟨a6_1290,t6_11⟩)))) else (if k<3070004420506550741 then (if k<3070004090505953771 then (if k<3070004063505876011 then (if k<3070003142503217591 then ⟨a6_1148,t6_10⟩ else ⟨a6_1112,t6_0⟩) else (if k<3070004080905913595 then ⟨a6_1282,t6_14⟩ else ⟨a6_1274,t6_10⟩)) else (if k<3070004135506031531 then (if k<3070004116905991355 then ⟨a6_1277,t6_14⟩ else ⟨a6_1287,t6_10⟩) else (if k<3070004144506069601 then ⟨a6_1285,t6_14⟩ else ⟨a6_1279,t6_14⟩))) else (if k<3080004113605993792 then (if k<3080004086605916032 then (if k<3080003162603247892 then ⟨a6_1119,t6_0⟩ else ⟨a6_1144,t6_0⟩) else (if k<3080004096205956208 then ⟨a6_1278,t6_11⟩ else ⟨a6_1293,t6_11⟩)) else (if k<3080004149606071552 then (if k<3080004140606033482 then ⟨a6_1274,t6_11⟩ else ⟨a6_1286,t6_11⟩) else (if k<3080004168206111728 then ⟨a6_1287,t6_11⟩ else ⟨a6_1291,t6_11⟩))))) else (if k<3140003306003502088 then (if k<3110004157106040295 then (if k<3100004133405998168 then (if k<3090004127705995731 then (if k<3090004119305996229 then ⟨a6_1028,t6_5⟩ else ⟨a6_1278,t6_10⟩) else (if k<3090004173306113679 then ⟨a6_1273,t6_1⟩ else ⟨a6_1286,t6_10⟩)) else (if k<3100004160406075928 then (if k<3100004151406037858 then ⟨a6_1273,t6_6⟩ else ⟨a6_1143,t6_6⟩) else (if k<3100004427406551938 then ⟨a6_1284,t6_6⟩ else ⟨a6_1130,t6_3⟩))) else (if k<3120004189806120492 then (if k<3110004184106118055 then (if k<3110004166106078365 then ⟨a6_1289,t6_6⟩ else ⟨a6_1152,t6_6⟩) else (if k<3110004430106552485 then ⟨a6_1281,t6_6⟩ else ⟨a6_1131,t6_3⟩)) else (if k<3130004847707572547 then (if k<3130003282903462067 then ⟨a6_1281,t6_1⟩ else ⟨a6_1001,t6_7⟩) else (if k<3140003303003492368 then ⟨a6_959,t6_12⟩ else ⟨a6_1170,t6_8⟩)))) else (if k<3170003364503586931 then (if k<3150004910107718901 then (if k<3140004880407652744 then (if k<3140004877407638704 then ⟨a6_1172,t6_8⟩ else ⟨a6_939,t6_15⟩) else (if k<3150003326103532389 then ⟨a6_942,t6_15⟩ else ⟨a6_1009,t6_7⟩)) else (if k<3160003343803554794 then (if k<3160003342603551176 then ⟨a6_960,t6_12⟩ else ⟨a6_1012,t6_3⟩) else (if k<3160003352803584224 then ⟨a6_1001,t6_10⟩ else ⟨a6_1015,t6_10⟩))) else (if k<3170003376503626351 then (if k<3170003366903594815 then (if k<3170003365703591197 then ⟨a6_1166,t6_10⟩ else ⟨a6_1020,t6_3⟩) else (if k<3170003372903614525 then ⟨a6_1009,t6_10⟩ else ⟨a6_1167,t6_10⟩)) else (if k<3180003387603626952 then (if k<3180003383403613602 then ⟨a6_1018,t6_10⟩ else ⟨a6_1170,t6_10⟩) else (if k<3180003396603656652 then ⟨a6_1168,t6_10⟩ else ⟨a6_1169,t6_10⟩)))))) else (if k<3230004478106567317 then (if k<3210003447303716061 then (if k<3200003424203676040 then (if k<3190003412503673333 then (if k<3190003404103645739 then (if k<3190003403503643903 then ⟨a6_1006,t6_12⟩ else ⟨a6_1170,t6_11⟩) else (if k<3190003406503653623 then ⟨a6_1179,t6_10⟩ else ⟨a6_1172,t6_11⟩)) else (if k<3190004881907639039 then (if k<3190003413703676951 then ⟨a6_1015,t6_12⟩ else ⟨a6_1015,t6_7⟩) else (if k<3190004884907653079 then ⟨a6_1098,t6_15⟩ else ⟨a6_1099,t6_15⟩))) else (if k<3200003436203715460 then (if k<3200003427203685760 then (if k<3200003426603683924 then ⟨a6_1179,t6_11⟩ else ⟨a6_1172,t6_10⟩) else (if k<3200003434403709088 then ⟨a6_1185,t6_11⟩ else ⟨a6_1174,t6_8⟩)) else (if k<3200004463406561908 then (if k<3200003437403719078 then ⟨a6_1018,t6_12⟩ else ⟨a6_1177,t6_8⟩) else (if k<3200004914607719236 then ⟨a6_1014,t6_12⟩ else ⟨a6_1010,t6_12⟩)))) else (if k<3220004473006565366 then (if k<3220003465003738466 then (if k<3210003458103751215 then (if k<3210003453303735759 then ⟨a6_1185,t6_10⟩ else ⟨a6_1174,t6_10⟩) else (if k<3210004857307573539 then ⟨a6_1018,t6_7⟩ else ⟨a6_1119,t6_3⟩)) else (if k<3220003474003767896 then (if k<3220003473403766060 then ⟨a6_1001,t6_12⟩ else ⟨a6_1178,t6_10⟩) else (if k<3220003477003777886 then ⟨a6_1174,t6_11⟩ else ⟨a6_1177,t6_11⟩))) else (if k<3230003488103778487 then (if k<3220004887007639696 then (if k<3220004859407573870 then ⟨a6_1120,t6_0⟩ else ⟨a6_1116,t6_3⟩) else (if k<3220004890007653736 then ⟨a6_1119,t6_4⟩ else ⟨a6_1122,t6_4⟩)) else (if k<3230003497103808187 then (if k<3230003494103798197 then ⟨a6_1009,t6_12⟩ else ⟨a6_1178,t6_11⟩) else (if k<3230003497703810023 then ⟨a6_1184,t6_11⟩ else ⟨a6_1177,t6_10⟩))))) else (if k<3260004926607721090 then (if k<3250004488906571693 then (if k<3240003517803840324 then (if k<3230004892107654067 then (if k<3230004889107640027 then ⟨a6_1029,t6_5⟩ else ⟨a6_1121,t6_4⟩) else (if k<3230004919707719893 then ⟨a6_1116,t6_4⟩ else ⟨a6_1122,t6_3⟩)) else (if k<3240004921807720224 then (if k<3240004864207574736 then ⟨a6_1184,t6_10⟩ else ⟨a6_1130,t6_0⟩) else (if k<3250003534903860623 then ⟨a6_1121,t6_3⟩ else ⟨a6_1031,t6_3⟩))) else (if k<3260003558603902750 then (if k<3250004893907640893 then (if k<3250004866907575283 then ⟨a6_1151,t6_3⟩ else ⟨a6_1048,t6_5⟩) else (if k<3250004896907654933 then ⟨a6_1130,t6_4⟩ else ⟨a6_1124,t6_4⟩)) else (if k<3260004896607641440 then (if k<3260004494606574130 then ⟨a6_1043,t6_3⟩ else ⟨a6_1153,t6_3⟩) else (if k<3260004899607655480 then ⟨a6_1129,t6_4⟩ else ⟨a6_1131,t6_4⟩)))) else (if k<3320003699004147226 then (if k<3310003668104081771 then (if k<3290003628504022963 then (if k<3270004929307721637 then ⟨a6_1057,t6_5⟩ else ⟨a6_1131,t6_0⟩) else (if k<3290005346908741699 then ⟨a6_1171,t6_0⟩ else ⟨a6_953,t6_12⟩)) else (if k<3320003688204112072 then (if k<3310003675304105099 then ⟨a6_1176,t6_3⟩ else ⟨a6_1065,t6_1⟩) else (if k<3320003698404145120 then ⟨a6_1182,t6_3⟩ else ⟨a6_1067,t6_1⟩))) else (if k<3340003735004194208 then (if k<3330003722104187247 then (if k<3330003714904163907 then ⟨a6_1208,t6_1⟩ else ⟨a6_1171,t6_10⟩) else (if k<3340003729004174498 then ⟨a6_1211,t6_1⟩ else ⟨a6_1070,t6_12⟩)) else (if k<3340003738604206034 then (if k<3340003738004203928 then ⟨a6_1173,t6_11⟩ else ⟨a6_1171,t6_11⟩) else (if k<3340004900207584706 then ⟨a6_1183,t6_10⟩ else ⟨a6_1034,t6_12⟩)))))))) else (if k<3710004688106051815 then (if k<3530004301105430977 then (if k<3400003869404420918 then (if k<3370003808504328191 then (if k<3350004932907664903 then (if k<3350003758704236335 then (if k<3350003749704206635 then ⟨a6_996,t6_12⟩ else (if k<3350003758104234229 then ⟨a6_1072,t6_12⟩ else ⟨a6_1173,t6_10⟩)) else (if k<3350003768904269383 then (if k<3350003761704246055 then ⟨a6_1188,t6_11⟩ else ⟨a6_1183,t6_11⟩) else (if k<3350004929907650863 then ⟨a6_1175,t6_0⟩ else ⟨a6_1134,t6_15⟩))) else (if k<3360004962607731060 then (if k<3360003781804276356 then (if k<3360003775804256634 then ⟨a6_1137,t6_15⟩ else ⟨a6_1175,t6_10⟩) else (if k<3360004909807588164 then ⟨a6_1188,t6_10⟩ else ⟨a6_1120,t6_3⟩)) else (if k<3370003798904296655 then (if k<3370003796504288771 then ⟨a6_1049,t6_12⟩ else ⟨a6_1180,t6_11⟩) else (if k<3370003799504298761 then ⟨a6_1181,t6_10⟩ else ⟨a6_1175,t6_11⟩)))) else (if k<3380003828604358492 then (if k<3370005356508742691 then (if k<3370004939507654321 then (if k<3370004914907590115 then ⟨a6_1065,t6_12⟩ else ⟨a6_1127,t6_3⟩) else (if k<3370004942507668361 then ⟨a6_1120,t6_4⟩ else ⟨a6_1125,t6_4⟩)) else (if k<3380003820204330898 then (if k<3380003819604328792 then ⟨a6_1037,t6_5⟩ else ⟨a6_1186,t6_11⟩) else (if k<3380003822604338782 then ⟨a6_1180,t6_10⟩ else ⟨a6_1181,t6_11⟩))) else (if k<3380005358608743022 then (if k<3380004947607670312 then (if k<3380004944607656272 then ⟨a6_1067,t6_12⟩ else ⟨a6_1126,t6_4⟩) else (if k<3380004972207734518 then ⟨a6_1127,t6_4⟩ else ⟨a6_1125,t6_3⟩)) else (if k<3390004925707594491 then (if k<3390003843304370919 then ⟨a6_1116,t6_0⟩ else ⟨a6_1186,t6_10⟩) else (if k<3390004977307736469 then ⟨a6_1151,t6_0⟩ else ⟨a6_1126,t6_3⟩))))) else (if k<3490004210505272093 then (if k<3410004988107740845 then (if k<3400005363408743888 then (if k<3400004955407660648 then (if k<3400004931407596928 then ⟨a6_1204,t6_3⟩ else ⟨a6_1047,t6_5⟩) else (if k<3400004958407674688 then ⟨a6_1151,t6_4⟩ else ⟨a6_1123,t6_4⟩)) else (if k<3410004961107663085 then (if k<3410003890104453055 then ⟨a6_1124,t6_3⟩ else ⟨a6_1205,t6_3⟩) else (if k<3410004964107677125 then ⟨a6_1128,t6_4⟩ else ⟨a6_1153,t6_4⟩))) else (if k<3470004170905213285 then (if k<3420004993807743282 then (if k<3410005366108744435 then ⟨a6_1056,t6_5⟩ else ⟨a6_1129,t6_3⟩) else (if k<3460004150805182984 then ⟨a6_1153,t6_0⟩ else ⟨a6_1252,t6_10⟩)) else (if k<3480004200605279442 then (if k<3470004180505249141 then ⟨a6_1252,t6_11⟩ else ⟨a6_1256,t6_10⟩) else (if k<3490004060504724803 then ⟨a6_1256,t6_11⟩ else ⟨a6_1107,t6_0⟩)))) else (if k<3510004262105374005 then (if k<3500004240205338250 then (if k<3500004084204766930 then (if k<3490004211705275711 then ⟨a6_1030,t6_3⟩ else ⟨a6_1259,t6_10⟩) else (if k<3500004232405307848 then ⟨a6_1110,t6_0⟩ else ⟨a6_1259,t6_11⟩)) else (if k<3500005399408753858 then (if k<3500004241405341868 then ⟨a6_1035,t6_3⟩ else ⟨a6_1260,t6_11⟩) else (if k<3510004251305334519 then ⟨a6_1021,t6_12⟩ else ⟨a6_1104,t6_7⟩))) else (if k<3520004281005400676 then (if k<3520004271405364820 then (if k<3520004131004849066 then ⟨a6_1260,t6_10⟩ else ⟨a6_1115,t6_0⟩) else (if k<3520004272005366656 then ⟨a6_1104,t6_8⟩ else ⟨a6_1112,t6_8⟩)) else (if k<3530004154104889087 then (if k<3520005409008757316 then ⟨a6_1113,t6_8⟩ else ⟨a6_1038,t6_5⟩) else (if k<3530004292105396957 then ⟨a6_1147,t6_0⟩ else ⟨a6_1104,t6_9⟩)))))) else (if k<3660004573805855394 then (if k<3630004526105810037 then (if k<3560005430608766080 then (if k<3540004321805463114 then (if k<3530004301705432813 then ⟨a6_1109,t6_9⟩ else (if k<3530005414108759267 then ⟨a6_1109,t6_7⟩ else ⟨a6_1127,t6_0⟩)) else (if k<3550005424908763643 then (if k<3550004332905459383 then ⟨a6_1109,t6_8⟩ else ⟨a6_1044,t6_3⟩) else (if k<3560004362605525540 then ⟨a6_1123,t6_3⟩ else ⟨a6_1055,t6_3⟩))) else (if k<3620004503005770016 then (if k<3610004617306271939 then (if k<3610004473305703859 then ⟨a6_1128,t6_3⟩ else ⟨a6_1231,t6_10⟩) else (if k<3620004496405743880 then ⟨a6_1268,t6_11⟩ else ⟨a6_1231,t6_11⟩)) else (if k<3620004650006352136 then (if k<3620004637406302240 then ⟨a6_1233,t6_10⟩ else ⟨a6_1268,t6_10⟩) else (if k<3630004512905762667 then ⟨a6_1269,t6_11⟩ else ⟨a6_1012,t6_1⟩)))) else (if k<3650004556105832989 then (if k<3640004542605828824 then (if k<3640004533005792968 then (if k<3630004670106382437 then ⟨a6_1233,t6_11⟩ else ⟨a6_1269,t6_10⟩) else (if k<3640004536005802688 then ⟨a6_1012,t6_6⟩ else ⟨a6_1176,t6_6⟩)) else (if k<3640004677006361048 then (if k<3640004543205826016 then ⟨a6_1253,t6_1⟩ else ⟨a6_1234,t6_10⟩) else (if k<3640004678206364666 then ⟨a6_1039,t6_3⟩ else ⟨a6_1275,t6_10⟩))) else (if k<3650004572905892173 then (if k<3650004565705868845 then (if k<3650004562705859125 then ⟨a6_1294,t6_6⟩ else ⟨a6_1253,t6_6⟩) else (if k<3650004566905868143 then ⟨a6_1232,t6_6⟩ else ⟨a6_1234,t6_11⟩)) else (if k<3650004709706441245 then (if k<3650004698906396803 then ⟨a6_1235,t6_11⟩ else ⟨a6_1275,t6_11⟩) else (if k<3650004710906444863 then ⟨a6_1050,t6_3⟩ else ⟨a6_1276,t6_11⟩))))) else (if k<3680004624205953688 then (if k<3670004602905915125 then (if k<3660004717806423474 then (if k<3660004585805899146 then (if k<3660004582805884824 then ⟨a6_1295,t6_10⟩ else ⟨a6_1296,t6_10⟩) else (if k<3660004596605934300 then ⟨a6_1297,t6_6⟩ else ⟨a6_1235,t6_10⟩)) else (if k<3670004594505887531 then (if k<3660004731606477000 then ⟨a6_1133,t6_8⟩ else ⟨a6_1276,t6_10⟩) else (if k<3670004596905895415 then ⟨a6_1298,t6_11⟩ else ⟨a6_1299,t6_11⟩))) else (if k<3670004737906453775 then (if k<3670004606505926951 then (if k<3670004603505921551 then ⟨a6_1300,t6_11⟩ else ⟨a6_1295,t6_11⟩) else (if k<3670004612505950981 then ⟨a6_1301,t6_11⟩ else ⟨a6_1296,t6_11⟩)) else (if k<3670004750506503671 then (if k<3670004738506455611 then ⟨a6_1133,t6_7⟩ else ⟨a6_1133,t6_9⟩) else (if k<3680004617605927552 then ⟨a6_1136,t6_9⟩ else ⟨a6_1297,t6_14⟩)))) else (if k<3690004643705977551 then (if k<3680004636205993108 then (if k<3680004626605961572 then (if k<3680004626605957252 then ⟨a6_1298,t6_10⟩ else ⟨a6_1302,t6_14⟩) else (if k<3680004632605981282 then ⟨a6_1294,t6_14⟩ else ⟨a6_1303,t6_14⟩)) else (if k<3680004770606533972 then (if k<3680004758606485912 then ⟨a6_1301,t6_10⟩ else ⟨a6_1144,t6_8⟩) else (if k<3680004771206535808 then ⟨a6_1145,t6_8⟩ else ⟨a6_1136,t6_8⟩))) else (if k<3700004664406009688 then (if k<3690004656306023409 then (if k<3690004647305993709 then ⟨a6_1031,t6_1⟩ else ⟨a6_1304,t6_11⟩) else (if k<3690004791306566109 then ⟨a6_1305,t6_11⟩ else ⟨a6_1136,t6_7⟩)) else (if k<3700004673406043708 then (if k<3700004667406019678 then ⟨a6_1031,t6_6⟩ else ⟨a6_1204,t6_6⟩) else (if k<3700004799406548338 then ⟨a6_1306,t6_6⟩ else ⟨a6_1052,t6_3⟩))))))) else (if k<3970005404507574851 then (if k<3820005069407004080 then (if k<3800004888206389720 then (if k<3770004972506873011 then (if k<3710004832106628535 then (if k<3710004694106075845 then ⟨a6_1307,t6_6⟩ else (if k<3710004697106085835 then ⟨a6_1205,t6_6⟩ else ⟨a6_1043,t6_6⟩)) else (if k<3760004939806792814 then (if k<3720004717806117972 then ⟨a6_1060,t6_3⟩ else ⟨a6_1043,t6_1⟩) else (if k<3770004962906832835 then ⟨a6_1251,t6_11⟩ else ⟨a6_1251,t6_10⟩))) else (if k<3790004999506881923 then (if k<3780004995606913032 then (if k<3780004979406851622 then ⟨a6_1255,t6_11⟩ else ⟨a6_1295,t6_6⟩) else (if k<3790004858506323563 then ⟨a6_1255,t6_10⟩ else ⟨a6_1083,t6_3⟩)) else (if k<3790005009706914971 then (if k<3790005002506891643 then ⟨a6_1182,t6_6⟩ else ⟨a6_1020,t6_6⟩) else (if k<3790005012106931819 then ⟨a6_1261,t6_10⟩ else ⟨a6_1298,t6_6⟩)))) else (if k<3810005049306973779 then (if k<3800005035206971840 then (if k<3800005032206962120 then (if k<3800005022606921944 then ⟨a6_1086,t6_3⟩ else ⟨a6_1020,t6_1⟩) else (if k<3800005033406957098 then ⟨a6_1257,t6_6⟩ else ⟨a6_1261,t6_11⟩)) else (if k<3810004905306405699 then (if k<3800005042406995168 then ⟨a6_1270,t6_6⟩ else ⟨a6_1262,t6_11⟩) else (if k<3810005040306944349 then ⟨a6_1107,t6_7⟩ else ⟨a6_1308,t6_11⟩))) else (if k<3820004929006447826 then (if k<3810005066107037295 then (if k<3810005055307002141 then ⟨a6_1306,t6_11⟩ else ⟨a6_1270,t6_1⟩) else (if k<3820004928406445720 then ⟨a6_1262,t6_10⟩ else ⟨a6_1107,t6_8⟩)) else (if k<3820005061006976486 then (if k<3820004935006471856 then ⟨a6_1115,t6_8⟩ else ⟨a6_1117,t6_8⟩) else (if k<3820005063406984370 then ⟨a6_1298,t6_14⟩ else ⟨a6_1294,t6_10⟩))))) else (if k<3840005125807126404 then (if k<3830005093107046207 then (if k<3830004952106487847 then (if k<3820005073007024546 then (if k<3820005073007015906 then ⟨a6_1303,t6_10⟩ else ⟨a6_1301,t6_14⟩) else (if k<3820005082007053976 then ⟨a6_1295,t6_14⟩ else ⟨a6_1296,t6_14⟩)) else (if k<3830004958706513983 then (if k<3830004958106511877 then ⟨a6_1107,t6_9⟩ else ⟨a6_1110,t6_9⟩) else (if k<3830005084107016507 then ⟨a6_1110,t6_7⟩ else ⟨a6_1297,t6_11⟩))) else (if k<3830005105707096103 then (if k<3830005096107064567 then (if k<3830005093707056683 then ⟨a6_1302,t6_11⟩ else ⟨a6_1309,t6_11⟩) else (if k<3830005102107084277 then ⟨a6_1294,t6_11⟩ else ⟨a6_1303,t6_11⟩)) else (if k<3840005110207066506 then (if k<3840004981806554004 then ⟨a6_1307,t6_11⟩ else ⟨a6_1110,t6_8⟩) else (if k<3840005116807096704 then ⟨a6_1272,t6_1⟩ else ⟨a6_1297,t6_10⟩)))) else (if k<3860005166607188830 then (if k<3850005142907146703 then (if k<3850005130907098643 then (if k<3850004998906569983 then ⟨a6_1302,t6_10⟩ else ⟨a6_1090,t6_3⟩) else (if k<3850005133907108633 then ⟨a6_1272,t6_6⟩ else ⟨a6_1258,t6_6⟩)) else (if k<3860005154607140770 then (if k<3860005028606636140 then ⟨a6_1300,t6_6⟩ else ⟨a6_1094,t6_3⟩) else (if k<3860005163607178840 then ⟨a6_1305,t6_6⟩ else ⟨a6_1263,t6_6⟩))) else (if k<3950005370907490933 then (if k<3940005325007412518 then (if k<3870005187307220967 then ⟨a6_1280,t6_6⟩ else ⟨a6_1280,t6_1⟩) else (if k<3950005357707492715 then ⟨a6_1089,t6_3⟩ else ⟨a6_1091,t6_3⟩)) else (if k<3970005394907534675 then (if k<3960005371807494654 then ⟨a6_1012,t6_12⟩ else ⟨a6_1135,t6_8⟩) else (if k<3970005395507536781 then ⟨a6_1135,t6_7⟩ else ⟨a6_1135,t6_9⟩)))))) else (if k<4160005961608777600 then (if k<4120005733008070616 then (if k<4000005471407642468 then (if k<3980005428207616978 then (if k<3980005418607576802 then (if k<3970005410507549741 then ⟨a6_1138,t6_9⟩ else ⟨a6_1239,t6_0⟩) else (if k<3980005427607614872 then ⟨a6_1147,t6_8⟩ else ⟨a6_1148,t6_8⟩)) else (if k<3990005451307656999 then (if k<3980005430607580042 then ⟨a6_1138,t6_8⟩ else ⟨a6_1030,t6_5⟩) else (if k<4000005465407658938 then ⟨a6_1138,t6_7⟩ else ⟨a6_1092,t6_3⟩))) else (if k<4100005837408579888 then (if k<4010005498107739135 then (if k<4010005492107674605 then ⟨a6_1264,t6_3⟩ else ⟨a6_1265,t6_3⟩) else (if k<4090005807708513731 then ⟨a6_1095,t6_3⟩ else ⟨a6_1031,t6_12⟩)) else (if k<4110005847308572539 then (if k<4100005840408593928 then ⟨a6_1252,t6_15⟩ else ⟨a6_1256,t6_15⟩) else (if k<4110005870108660085 then ⟨a6_1239,t6_3⟩ else ⟨a6_1043,t6_12⟩)))) else (if k<4140005908208665266 then (if k<4130005756108110637 then (if k<4120005877008638696 then (if k<4120005867408602840 then ⟨a6_1279,t6_0⟩ else ⟨a6_1245,t6_3⟩) else (if k<4120005880008652736 then ⟨a6_1239,t6_4⟩ else ⟨a6_1243,t6_4⟩)) else (if k<4130005900108683037 then (if k<4130005897108668997 then ⟨a6_1083,t6_5⟩ else ⟨a6_1244,t6_4⟩) else (if k<4130005909708718893 then ⟨a6_1245,t6_4⟩ else ⟨a6_1243,t6_3⟩))) else (if k<4150005937908731423 then (if k<4150005802908192773 then (if k<4140005929808749194 then ⟨a6_1264,t6_0⟩ else ⟨a6_1244,t6_3⟩) else (if k<4150005928908697403 then ⟨a6_1292,t6_3⟩ else ⟨a6_1044,t6_5⟩)) else (if k<4160005826608234900 then (if k<4150005940908745463 then ⟨a6_1264,t6_4⟩ else ⟨a6_1241,t6_4⟩) else (if k<4160005958608763560 then ⟨a6_1293,t6_3⟩ else ⟨a6_1246,t6_4⟩))))) else (if k<4300006269409281728 then (if k<4270006346509741691 then (if k<4260006169809093414 then (if k<4170005991308843757 then (if k<4160005970608811620 then ⟨a6_1265,t6_4⟩ else ⟨a6_1055,t6_5⟩) else (if k<4250006306909682883 then ⟨a6_1265,t6_0⟩ else ⟨a6_1020,t6_12⟩)) else (if k<4270006199509159571 then (if k<4270006192909133435 then ⟨a6_1279,t6_3⟩ else ⟨a6_1287,t6_3⟩) else (if k<4270006202509173611 then ⟨a6_1279,t6_4⟩ else ⟨a6_1285,t6_4⟩))) else (if k<4280006366609771992 then (if k<4280006225609213632 then (if k<4280006222609199592 then ⟨a6_1039,t6_5⟩ else ⟨a6_1286,t6_4⟩) else (if k<4280006232209239768 then ⟨a6_1287,t6_4⟩ else ⟨a6_1285,t6_3⟩)) else (if k<4290006255309279789 then (if k<4290006239709215571 then ⟨a6_1245,t6_0⟩ else ⟨a6_1292,t6_0⟩) else (if k<4300006263409257698 then ⟨a6_1286,t6_3⟩ else ⟨a6_1090,t6_5⟩)))) else (if k<4420006669010262566 then (if k<4310006296109337895 then (if k<4300006407409834418 then (if k<4300006272409295768 then ⟨a6_1292,t6_4⟩ else ⟨a6_1283,t6_4⟩) else (if k<4310006293109323855 then ⟨a6_1241,t6_3⟩ else ⟨a6_1288,t6_4⟩)) else (if k<4310006428109866555 then (if k<4310006302109361925 then ⟨a6_1293,t6_4⟩ else ⟨a6_1094,t6_5⟩) else (if k<4320006325809404052 then ⟨a6_1246,t6_3⟩ else ⟨a6_1293,t6_0⟩))) else (if k<4600007067410880488 then (if k<4450006738910384723 then (if k<4430006692110302587 then ⟨a6_1089,t6_5⟩ else ⟨a6_1287,t6_0⟩) else (if k<4460006762610426850 then ⟨a6_1283,t6_3⟩ else ⟨a6_1288,t6_3⟩)) else (if k<4750007536911983483 then (if k<4610007100110960685 then ⟨a6_1119,t6_2⟩ else ⟨a6_1122,t6_2⟩) else (if k<4760007566612049640 then ⟨a6_1116,t6_2⟩ else ⟨a6_1121,t6_2⟩)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z6:((b6.powersetCard 3).filter fun R =>
  R.map (l6 (deleteKey R)).action.perm.sym2Map ≠ (l6 (deleteKey R)).point.removed)=∅:=by decide +kernel
def d6:∀F:Finset (Sym2 (Fin 15)), F⊆b6→F.card=21→
  N (smallCliques s6 (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  deleteCertificate_sound s6 b6 21 N deleteKey l6 (by decide +kernel) (by
    intro R hR
    by_contra h
    have hr:R∈(b6.powersetCard 3).filter (fun R=>
      R.map (l6 (deleteKey R)).action.perm.sym2Map ≠ (l6 (deleteKey R)).point.removed):=mem_filter.mpr ⟨hR,h⟩
    rw [z6] at hr
    exact notMem_empty _ hr)
def e6:b6=(s6.sym2.filter fun e=>e∈(fastHost 1).edgeSet):=by decide +kernel
def bp6:BasePoint (fastHost 1) 21 N where
  vertices:=s6
  bound:=by
    intro F hF hc
    apply d6 F ?_ hc
    rw [←fastEdges_eq,←e6] at hF
    exact hF
lemma firstFour_powerset:firstFour.powerset={(∅:Finset (Fin 15)),({0}:Finset (Fin 15)),({1}:Finset (Fin 15)),({0,1}:Finset (Fin 15)),({2}:Finset (Fin 15)),({0,2}:Finset (Fin 15)),({1,2}:Finset (Fin 15)),({0,1,2}:Finset (Fin 15)),({3}:Finset (Fin 15)),({0,3}:Finset (Fin 15)),({1,3}:Finset (Fin 15)),({0,1,3}:Finset (Fin 15)),({2,3}:Finset (Fin 15)),({0,2,3}:Finset (Fin 15)),({1,2,3}:Finset (Fin 15)),({0,1,2,3}:Finset (Fin 15))}:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl0 (k:ℕ):BaseWitness (fastHost 0) 21 Allowed:=(if k<19188 then (if k<13403 then (if k<11431 then (if k<7001 then (if k<5977 then (if k<5467 then ⟨p0.toEmbedding,bp0⟩ else ⟨p0.toEmbedding,bp1⟩) else (if k<6491 then ⟨p1.toEmbedding,bp0⟩ else ⟨p2.toEmbedding,bp0⟩)) else (if k<9391 then (if k<7513 then ⟨p3.toEmbedding,bp1⟩ else ⟨p4.toEmbedding,bp0⟩) else (if k<9895 then ⟨p5.toEmbedding,bp1⟩ else (if k<9902 then ⟨p6.toEmbedding,bp0⟩ else ⟨p7.toEmbedding,bp0⟩)))) else (if k<13145 then (if k<11942 then (if k<11438 then ⟨p8.toEmbedding,bp0⟩ else ⟨p9.toEmbedding,bp0⟩) else (if k<12635 then ⟨p10.toEmbedding,bp1⟩ else ⟨p11.toEmbedding,bp1⟩)) else (if k<13359 then (if k<13343 then ⟨p12.toEmbedding,bp0⟩ else ⟨p13.toEmbedding,bp0⟩) else (if k<13371 then ⟨p14.toEmbedding,bp1⟩ else (if k<13391 then ⟨p15.toEmbedding,bp0⟩ else ⟨p16.toEmbedding,bp0⟩))))) else (if k<13595 then (if k<13479 then (if k<13455 then (if k<13419 then ⟨p17.toEmbedding,bp1⟩ else ⟨p18.toEmbedding,bp0⟩) else (if k<13467 then ⟨p19.toEmbedding,bp1⟩ else ⟨p20.toEmbedding,bp0⟩)) else (if k<13486 then (if k<13483 then ⟨p21.toEmbedding,bp1⟩ else ⟨p22.toEmbedding,bp1⟩) else (if k<13515 then ⟨p23.toEmbedding,bp1⟩ else (if k<13583 then ⟨p24.toEmbedding,bp0⟩ else ⟨p19.toEmbedding,bp0⟩)))) else (if k<13990 then (if k<13643 then (if k<13611 then ⟨p20.toEmbedding,bp1⟩ else ⟨p22.toEmbedding,bp0⟩) else (if k<13657 then ⟨p24.toEmbedding,bp1⟩ else (if k<13707 then ⟨p25.toEmbedding,bp1⟩ else ⟨p26.toEmbedding,bp0⟩))) else (if k<15526 then (if k<14681 then ⟨p27.toEmbedding,bp0⟩ else ⟨p28.toEmbedding,bp0⟩) else (if k<19126 then ⟨p29.toEmbedding,bp0⟩ else (if k<19174 then ⟨p30.toEmbedding,bp0⟩ else ⟨p31.toEmbedding,bp0⟩)))))) else (if k<21337 then (if k<19409 then (if k<19313 then (if k<19289 then (if k<19285 then ⟨p32.toEmbedding,bp1⟩ else ⟨p33.toEmbedding,bp0⟩) else (if k<19292 then ⟨p34.toEmbedding,bp1⟩ else ⟨p35.toEmbedding,bp0⟩)) else (if k<19320 then (if k<19316 then ⟨p36.toEmbedding,bp0⟩ else ⟨p37.toEmbedding,bp1⟩) else (if k<19366 then ⟨p38.toEmbedding,bp0⟩ else (if k<19380 then ⟨p39.toEmbedding,bp0⟩ else ⟨p40.toEmbedding,bp1⟩)))) else (if k<20134 then (if k<19416 then (if k<19412 then ⟨p41.toEmbedding,bp0⟩ else ⟨p42.toEmbedding,bp1⟩) else (if k<19428 then ⟨p43.toEmbedding,bp0⟩ else (if k<19440 then ⟨p44.toEmbedding,bp1⟩ else ⟨p45.toEmbedding,bp1⟩))) else (if k<20196 then (if k<20148 then ⟨p46.toEmbedding,bp1⟩ else ⟨p47.toEmbedding,bp0⟩) else (if k<20388 then ⟨p48.toEmbedding,bp0⟩ else (if k<20827 then ⟨p49.toEmbedding,bp0⟩ else ⟨p50.toEmbedding,bp0⟩))))) else (if k<25774 then (if k<23380 then (if k<22873 then (if k<21849 then ⟨p51.toEmbedding,bp1⟩ else ⟨p52.toEmbedding,bp0⟩) else (if k<23377 then ⟨p53.toEmbedding,bp1⟩ else ⟨p54.toEmbedding,bp1⟩)) else (if k<23408 then (if k<23384 then ⟨p55.toEmbedding,bp0⟩ else ⟨p56.toEmbedding,bp1⟩) else (if k<23504 then ⟨p57.toEmbedding,bp0⟩ else (if k<25767 then ⟨p58.toEmbedding,bp0⟩ else ⟨p59.toEmbedding,bp0⟩)))) else (if k<27556 then (if k<27302 then (if k<26278 then ⟨p60.toEmbedding,bp0⟩ else ⟨p61.toEmbedding,bp1⟩) else (if k<27316 then ⟨p62.toEmbedding,bp1⟩ else (if k<27364 then ⟨p63.toEmbedding,bp0⟩ else ⟨p64.toEmbedding,bp0⟩))) else (if k<28324 then (if k<27814 then ⟨p65.toEmbedding,bp0⟩ else ⟨p66.toEmbedding,bp1⟩) else (if k<29017 then ⟨p67.toEmbedding,bp1⟩ else (if k<29862 then ⟨p68.toEmbedding,bp0⟩ else ⟨p69.toEmbedding,bp0⟩)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_0:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain (∅:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_1:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({0}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_2:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({1}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_3:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({0,1}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_4:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({2}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_5:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({0,2}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_6:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({1,2}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_7:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({0,1,2}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_8:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_9:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({0,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_10:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({1,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_11:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({0,1,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_12:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({2,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_13:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({0,2,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_14:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({1,2,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc0_15:baseChecks (fastHost 0) 21 Allowed vertexKey bl0
  (partDomain ({0,1,2,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
def cover0:∀S:Finset (Fin 15),S.card=8→
  21≤(S.sym2.filter fun e=>e∈(fastHost 0).edgeSet).card→
  baseCorrect (fastHost 0) 21 Allowed S (bl0 (vertexKey S)):=by
  apply forall_of_partDomains 8 firstFour
  intro I hi
  have hm:I∈firstFour.powerset:=mem_powerset.mpr hi
  rw [firstFour_powerset] at hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_0
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_1
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_2
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_3
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_4
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_5
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_6
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_7
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_8
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_9
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_10
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_11
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_12
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_13
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_14
  · intro S hs hq
    apply baseChecks_sound (fastHost 0) 21 Allowed vertexKey bl0 _ _ S hs hq
    simpa only [tailEleven_eq] using bc0_15
def cert0:∀S:Finset (Fin 15),S.card=8→∀F:Finset (Sym2 (Fin 15)),
  F⊆(fastHost 0).edgeFinset∩S.sym2→F.card=21→
  Allowed (smallCliques S (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  base_cover_invariant (fastHost 0) 8 21 Allowed vertexKey bl0 cover0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl1 (k:ℕ):BaseWitness (fastHost 1) 21 N:=(if k<21559 then (if k<13765 then (if k<9931 then (if k<6086 then (if k<5603 then (if k<5467 then (if k<5081 then (if k<5043 then (if k<4979 then ⟨p0.toEmbedding,bp2⟩ else (if k<4985 then ⟨p0.toEmbedding,bp3⟩ else ⟨p70.toEmbedding,bp3⟩)) else (if k<5046 then ⟨p71.toEmbedding,bp3⟩ else (if k<5075 then ⟨p72.toEmbedding,bp3⟩ else ⟨p73.toEmbedding,bp3⟩))) else (if k<5105 then (if k<5091 then ⟨p74.toEmbedding,bp3⟩ else (if k<5094 then ⟨p75.toEmbedding,bp3⟩ else ⟨p76.toEmbedding,bp3⟩)) else (if k<5108 then (if k<5106 then ⟨p0.toEmbedding,bp4⟩ else ⟨p71.toEmbedding,bp4⟩) else (if k<5112 then ⟨p0.toEmbedding,bp5⟩ else ⟨p77.toEmbedding,bp5⟩)))) else (if k<5575 then (if k<5543 then (if k<5469 then ⟨p78.toEmbedding,bp5⟩ else (if k<5497 then ⟨p79.toEmbedding,bp5⟩ else ⟨p80.toEmbedding,bp5⟩)) else (if k<5550 then ⟨p81.toEmbedding,bp5⟩ else (if k<5558 then ⟨p82.toEmbedding,bp5⟩ else ⟨p83.toEmbedding,bp5⟩))) else (if k<5582 then (if k<5579 then ⟨p84.toEmbedding,bp3⟩ else (if k<5581 then ⟨p85.toEmbedding,bp3⟩ else ⟨p86.toEmbedding,bp3⟩)) else (if k<5593 then (if k<5587 then ⟨p87.toEmbedding,bp3⟩ else ⟨p88.toEmbedding,bp3⟩) else (if k<5596 then ⟨p89.toEmbedding,bp4⟩ else ⟨p90.toEmbedding,bp3⟩))))) else (if k<5843 then (if k<5624 then (if k<5617 then (if k<5606 then ⟨p91.toEmbedding,bp3⟩ else (if k<5612 then ⟨p92.toEmbedding,bp4⟩ else ⟨p93.toEmbedding,bp3⟩)) else (if k<5618 then ⟨p94.toEmbedding,bp3⟩ else (if k<5620 then ⟨p95.toEmbedding,bp3⟩ else ⟨p96.toEmbedding,bp3⟩))) else (if k<5799 then (if k<5723 then ⟨p97.toEmbedding,bp3⟩ else (if k<5747 then ⟨p98.toEmbedding,bp3⟩ else ⟨p99.toEmbedding,bp3⟩)) else (if k<5831 then (if k<5811 then ⟨p100.toEmbedding,bp3⟩ else ⟨p101.toEmbedding,bp3⟩) else (if k<5835 then ⟨p102.toEmbedding,bp5⟩ else ⟨p103.toEmbedding,bp5⟩)))) else (if k<5971 then (if k<5862 then (if k<5849 then ⟨p104.toEmbedding,bp4⟩ else (if k<5859 then ⟨p105.toEmbedding,bp3⟩ else ⟨p106.toEmbedding,bp4⟩)) else (if k<5873 then ⟨p107.toEmbedding,bp3⟩ else (if k<5874 then ⟨p108.toEmbedding,bp3⟩ else ⟨p109.toEmbedding,bp3⟩))) else (if k<6051 then (if k<5977 then ⟨p110.toEmbedding,bp3⟩ else (if k<6001 then ⟨p111.toEmbedding,bp4⟩ else ⟨p112.toEmbedding,bp3⟩)) else (if k<6066 then (if k<6054 then ⟨p113.toEmbedding,bp3⟩ else ⟨p114.toEmbedding,bp4⟩) else (if k<6083 then ⟨p115.toEmbedding,bp3⟩ else ⟨p116.toEmbedding,bp4⟩)))))) else (if k<7152 then (if k<6777 then (if k<6114 then (if k<6098 then (if k<6089 then ⟨p117.toEmbedding,bp3⟩ else (if k<6097 then ⟨p118.toEmbedding,bp3⟩ else ⟨p119.toEmbedding,bp2⟩)) else (if k<6104 then ⟨p120.toEmbedding,bp3⟩ else (if k<6113 then ⟨p121.toEmbedding,bp3⟩ else ⟨p122.toEmbedding,bp3⟩))) else (if k<6711 then (if k<6116 then ⟨p123.toEmbedding,bp2⟩ else (if k<6128 then ⟨p124.toEmbedding,bp3⟩ else ⟨p125.toEmbedding,bp4⟩)) else (if k<6747 then (if k<6715 then ⟨p126.toEmbedding,bp5⟩ else ⟨p127.toEmbedding,bp5⟩) else (if k<6771 then ⟨p128.toEmbedding,bp3⟩ else ⟨p129.toEmbedding,bp4⟩)))) else (if k<6897 then (if k<6838 then (if k<6823 then ⟨p130.toEmbedding,bp3⟩ else (if k<6835 then ⟨p131.toEmbedding,bp3⟩ else ⟨p132.toEmbedding,bp4⟩)) else (if k<6867 then ⟨p133.toEmbedding,bp3⟩ else (if k<6883 then ⟨p134.toEmbedding,bp3⟩ else ⟨p135.toEmbedding,bp3⟩))) else (if k<7001 then (if k<6898 then ⟨p136.toEmbedding,bp3⟩ else (if k<6963 then ⟨p137.toEmbedding,bp3⟩ else ⟨p138.toEmbedding,bp5⟩)) else (if k<7078 then (if k<7025 then ⟨p139.toEmbedding,bp3⟩ else ⟨p140.toEmbedding,bp3⟩) else (if k<7090 then ⟨p141.toEmbedding,bp3⟩ else ⟨p142.toEmbedding,bp3⟩))))) else (if k<9646 then (if k<7843 then (if k<7731 then (if k<7513 then ⟨p143.toEmbedding,bp5⟩ else (if k<7590 then ⟨p144.toEmbedding,bp5⟩ else ⟨p145.toEmbedding,bp5⟩)) else (if k<7763 then ⟨p146.toEmbedding,bp5⟩ else (if k<7769 then ⟨p147.toEmbedding,bp3⟩ else ⟨p148.toEmbedding,bp3⟩))) else (if k<9423 then (if k<7846 then ⟨p149.toEmbedding,bp3⟩ else (if k<7875 then ⟨p150.toEmbedding,bp3⟩ else ⟨p151.toEmbedding,bp5⟩)) else (if k<9565 then (if k<9551 then ⟨p152.toEmbedding,bp2⟩ else ⟨p153.toEmbedding,bp3⟩) else (if k<9615 then ⟨p154.toEmbedding,bp3⟩ else ⟨p155.toEmbedding,bp3⟩)))) else (if k<9702 then (if k<9677 then (if k<9671 then ⟨p156.toEmbedding,bp3⟩ else (if k<9675 then ⟨p157.toEmbedding,bp3⟩ else ⟨p158.toEmbedding,bp3⟩)) else (if k<9689 then (if k<9678 then ⟨p153.toEmbedding,bp4⟩ else ⟨p155.toEmbedding,bp4⟩) else (if k<9692 then ⟨p159.toEmbedding,bp3⟩ else ⟨p160.toEmbedding,bp5⟩))) else (if k<9819 then (if k<9708 then ⟨p161.toEmbedding,bp3⟩ else (if k<9807 then ⟨p162.toEmbedding,bp5⟩ else ⟨p163.toEmbedding,bp3⟩)) else (if k<9895 then (if k<9871 then ⟨p164.toEmbedding,bp3⟩ else ⟨p165.toEmbedding,bp3⟩) else (if k<9927 then ⟨p166.toEmbedding,bp3⟩ else ⟨p165.toEmbedding,bp4⟩))))))) else (if k<11791 then (if k<10934 then (if k<10783 then (if k<9958 then (if k<9939 then (if k<9933 then ⟨p163.toEmbedding,bp4⟩ else (if k<9934 then ⟨p167.toEmbedding,bp3⟩ else ⟨p168.toEmbedding,bp3⟩)) else (if k<9945 then ⟨p165.toEmbedding,bp5⟩ else (if k<9955 then ⟨p169.toEmbedding,bp3⟩ else ⟨p170.toEmbedding,bp5⟩))) else (if k<10179 then (if k<10073 then ⟨p171.toEmbedding,bp3⟩ else (if k<10150 then ⟨p172.toEmbedding,bp3⟩ else ⟨p173.toEmbedding,bp3⟩)) else (if k<10185 then (if k<10182 then ⟨p174.toEmbedding,bp5⟩ else ⟨p175.toEmbedding,bp3⟩) else (if k<10188 then ⟨p176.toEmbedding,bp3⟩ else ⟨p177.toEmbedding,bp5⟩)))) else (if k<10845 then (if k<10811 then (if k<10799 then ⟨p178.toEmbedding,bp3⟩ else (if k<10807 then ⟨p179.toEmbedding,bp3⟩ else ⟨p180.toEmbedding,bp3⟩)) else (if k<10831 then ⟨p181.toEmbedding,bp3⟩ else (if k<10843 then ⟨p182.toEmbedding,bp3⟩ else ⟨p183.toEmbedding,bp4⟩))) else (if k<10895 then (if k<10867 then ⟨p184.toEmbedding,bp5⟩ else (if k<10873 then ⟨p185.toEmbedding,bp3⟩ else ⟨p186.toEmbedding,bp5⟩)) else (if k<10926 then (if k<10919 then ⟨p187.toEmbedding,bp3⟩ else ⟨p188.toEmbedding,bp4⟩) else (if k<10931 then ⟨p189.toEmbedding,bp5⟩ else ⟨p190.toEmbedding,bp3⟩))))) else (if k<11357 then (if k<10982 then (if k<10963 then (if k<10951 then ⟨p191.toEmbedding,bp5⟩ else (if k<10955 then ⟨p192.toEmbedding,bp3⟩ else ⟨p193.toEmbedding,bp3⟩)) else (if k<10969 then ⟨p194.toEmbedding,bp3⟩ else (if k<10979 then ⟨p195.toEmbedding,bp5⟩ else ⟨p196.toEmbedding,bp3⟩))) else (if k<11295 then (if k<11097 then ⟨p197.toEmbedding,bp5⟩ else (if k<11174 then ⟨p198.toEmbedding,bp5⟩ else ⟨p199.toEmbedding,bp5⟩)) else (if k<11343 then (if k<11311 then ⟨p200.toEmbedding,bp5⟩ else ⟨p201.toEmbedding,bp5⟩) else (if k<11355 then ⟨p202.toEmbedding,bp4⟩ else ⟨p203.toEmbedding,bp3⟩)))) else (if k<11470 then (if k<11438 then (if k<11407 then ⟨p204.toEmbedding,bp3⟩ else (if k<11431 then ⟨p205.toEmbedding,bp4⟩ else ⟨p206.toEmbedding,bp3⟩)) else (if k<11467 then (if k<11463 then ⟨p207.toEmbedding,bp3⟩ else ⟨p208.toEmbedding,bp3⟩) else (if k<11469 then ⟨p209.toEmbedding,bp3⟩ else ⟨p210.toEmbedding,bp3⟩))) else (if k<11609 then (if k<11535 then ⟨p211.toEmbedding,bp3⟩ else (if k<11597 then ⟨p212.toEmbedding,bp5⟩ else ⟨p213.toEmbedding,bp3⟩)) else (if k<11686 then (if k<11662 then ⟨p214.toEmbedding,bp3⟩ else ⟨p215.toEmbedding,bp3⟩) else (if k<11724 then ⟨p216.toEmbedding,bp3⟩ else ⟨p217.toEmbedding,bp5⟩)))))) else (if k<13041 then (if k<11971 then (if k<11859 then (if k<11847 then (if k<11803 then ⟨p218.toEmbedding,bp4⟩ else (if k<11815 then ⟨p219.toEmbedding,bp3⟩ else ⟨p220.toEmbedding,bp3⟩)) else (if k<11851 then ⟨p221.toEmbedding,bp3⟩ else (if k<11853 then ⟨p222.toEmbedding,bp2⟩ else ⟨p223.toEmbedding,bp3⟩))) else (if k<11915 then (if k<11865 then ⟨p224.toEmbedding,bp3⟩ else (if k<11911 then ⟨p225.toEmbedding,bp4⟩ else ⟨p226.toEmbedding,bp2⟩)) else (if k<11939 then (if k<11918 then ⟨p227.toEmbedding,bp3⟩ else ⟨p228.toEmbedding,bp3⟩) else (if k<11942 then ⟨p229.toEmbedding,bp3⟩ else ⟨p230.toEmbedding,bp4⟩)))) else (if k<12979 then (if k<12891 then (if k<11974 then ⟨p231.toEmbedding,bp4⟩ else (if k<11977 then ⟨p232.toEmbedding,bp3⟩ else ⟨p233.toEmbedding,bp3⟩)) else (if k<12915 then ⟨p234.toEmbedding,bp3⟩ else (if k<12967 then ⟨p235.toEmbedding,bp3⟩ else ⟨p236.toEmbedding,bp3⟩))) else (if k<13011 then (if k<12999 then ⟨p237.toEmbedding,bp3⟩ else (if k<13003 then ⟨p238.toEmbedding,bp5⟩ else ⟨p239.toEmbedding,bp5⟩)) else (if k<13027 then (if k<13017 then ⟨p240.toEmbedding,bp4⟩ else ⟨p241.toEmbedding,bp3⟩) else (if k<13030 then ⟨p242.toEmbedding,bp4⟩ else ⟨p243.toEmbedding,bp3⟩))))) else (if k<13515 then (if k<13282 then (if k<13222 then (if k<13042 then ⟨p244.toEmbedding,bp3⟩ else (if k<13145 then ⟨p245.toEmbedding,bp3⟩ else ⟨p246.toEmbedding,bp3⟩)) else (if k<13251 then ⟨p247.toEmbedding,bp3⟩ else (if k<13265 then ⟨p248.toEmbedding,bp5⟩ else ⟨p249.toEmbedding,bp3⟩))) else (if k<13403 then (if k<13296 then ⟨p250.toEmbedding,bp3⟩ else (if k<13391 then ⟨p251.toEmbedding,bp5⟩ else ⟨p252.toEmbedding,bp3⟩)) else (if k<13479 then (if k<13455 then ⟨p253.toEmbedding,bp3⟩ else ⟨p254.toEmbedding,bp3⟩) else (if k<13511 then ⟨p255.toEmbedding,bp3⟩ else ⟨p254.toEmbedding,bp4⟩)))) else (if k<13643 then (if k<13523 then (if k<13517 then ⟨p252.toEmbedding,bp4⟩ else (if k<13518 then ⟨p256.toEmbedding,bp3⟩ else ⟨p257.toEmbedding,bp3⟩)) else (if k<13539 then (if k<13529 then ⟨p254.toEmbedding,bp5⟩ else ⟨p258.toEmbedding,bp3⟩) else (if k<13542 then ⟨p259.toEmbedding,bp5⟩ else ⟨p260.toEmbedding,bp3⟩))) else (if k<13703 then (if k<13645 then ⟨p261.toEmbedding,bp3⟩ else (if k<13657 then ⟨p262.toEmbedding,bp3⟩ else ⟨p263.toEmbedding,bp4⟩)) else (if k<13734 then (if k<13710 then ⟨p264.toEmbedding,bp3⟩ else ⟨p265.toEmbedding,bp3⟩) else (if k<13763 then ⟨p266.toEmbedding,bp4⟩ else ⟨p267.toEmbedding,bp4⟩)))))))) else (if k<18812 then (if k<15026 then (if k<14049 then (if k<13923 then (if k<13784 then (if k<13770 then (if k<13766 then ⟨p268.toEmbedding,bp3⟩ else (if k<13769 then ⟨p269.toEmbedding,bp2⟩ else ⟨p270.toEmbedding,bp2⟩)) else (if k<13772 then ⟨p271.toEmbedding,bp3⟩ else (if k<13777 then ⟨p272.toEmbedding,bp4⟩ else ⟨p273.toEmbedding,bp3⟩))) else (if k<13895 then (if k<13794 then ⟨p274.toEmbedding,bp3⟩ else (if k<13796 then ⟨p275.toEmbedding,bp3⟩ else ⟨p276.toEmbedding,bp3⟩)) else (if k<13907 then (if k<13899 then ⟨p277.toEmbedding,bp5⟩ else ⟨p278.toEmbedding,bp4⟩) else (if k<13913 then ⟨p279.toEmbedding,bp4⟩ else ⟨p280.toEmbedding,bp2⟩)))) else (if k<14019 then (if k<13971 then (if k<13959 then ⟨p281.toEmbedding,bp5⟩ else (if k<13963 then ⟨p282.toEmbedding,bp4⟩ else ⟨p283.toEmbedding,bp5⟩)) else (if k<13987 then ⟨p284.toEmbedding,bp5⟩ else (if k<13990 then ⟨p285.toEmbedding,bp4⟩ else ⟨p286.toEmbedding,bp2⟩))) else (if k<14025 then (if k<14021 then ⟨p0.toEmbedding,bp6⟩ else (if k<14022 then ⟨p287.toEmbedding,bp5⟩ else ⟨p288.toEmbedding,bp4⟩)) else (if k<14033 then (if k<14026 then ⟨p289.toEmbedding,bp4⟩ else ⟨p290.toEmbedding,bp5⟩) else (if k<14034 then ⟨p291.toEmbedding,bp4⟩ else ⟨p292.toEmbedding,bp5⟩))))) else (if k<14304 then (if k<14214 then (if k<14153 then (if k<14050 then ⟨p293.toEmbedding,bp5⟩ else (if k<14147 then ⟨p294.toEmbedding,bp4⟩ else ⟨p295.toEmbedding,bp5⟩)) else (if k<14161 then ⟨p296.toEmbedding,bp3⟩ else (if k<14211 then ⟨p297.toEmbedding,bp3⟩ else ⟨p298.toEmbedding,bp5⟩))) else (if k<14274 then (if k<14242 then ⟨p299.toEmbedding,bp3⟩ else (if k<14273 then ⟨p300.toEmbedding,bp3⟩ else ⟨p301.toEmbedding,bp4⟩)) else (if k<14280 then (if k<14276 then ⟨p302.toEmbedding,bp4⟩ else ⟨p303.toEmbedding,bp3⟩) else (if k<14288 then ⟨p304.toEmbedding,bp3⟩ else ⟨p305.toEmbedding,bp3⟩)))) else (if k<14937 then (if k<14899 then (if k<14875 then ⟨p306.toEmbedding,bp3⟩ else (if k<14887 then ⟨p307.toEmbedding,bp3⟩ else ⟨p308.toEmbedding,bp3⟩)) else (if k<14923 then ⟨p309.toEmbedding,bp4⟩ else (if k<14931 then ⟨p310.toEmbedding,bp3⟩ else ⟨p311.toEmbedding,bp2⟩))) else (if k<14983 then (if k<14947 then ⟨p312.toEmbedding,bp4⟩ else (if k<14961 then ⟨p313.toEmbedding,bp3⟩ else ⟨p314.toEmbedding,bp3⟩)) else (if k<15011 then (if k<14995 then ⟨p315.toEmbedding,bp3⟩ else ⟨p316.toEmbedding,bp3⟩) else (if k<15014 then ⟨p317.toEmbedding,bp2⟩ else ⟨p318.toEmbedding,bp4⟩)))))) else (if k<17743 then (if k<15907 then (if k<15449 then (if k<15074 then (if k<15043 then ⟨p319.toEmbedding,bp3⟩ else (if k<15057 then ⟨p320.toEmbedding,bp4⟩ else ⟨p321.toEmbedding,bp3⟩)) else (if k<15375 then ⟨p322.toEmbedding,bp3⟩ else (if k<15435 then ⟨p323.toEmbedding,bp5⟩ else ⟨p324.toEmbedding,bp3⟩))) else (if k<15555 then (if k<15495 then ⟨p325.toEmbedding,bp3⟩ else (if k<15526 then ⟨p326.toEmbedding,bp3⟩ else ⟨p327.toEmbedding,bp3⟩)) else (if k<15883 then (if k<15879 then ⟨p328.toEmbedding,bp5⟩ else ⟨p329.toEmbedding,bp3⟩) else (if k<15891 then ⟨p330.toEmbedding,bp3⟩ else ⟨p331.toEmbedding,bp3⟩)))) else (if k<16034 then (if k<15953 then (if k<15939 then ⟨p332.toEmbedding,bp3⟩ else (if k<15945 then ⟨p333.toEmbedding,bp4⟩ else ⟨p334.toEmbedding,bp3⟩)) else (if k<16003 then ⟨p335.toEmbedding,bp3⟩ else (if k<16006 then ⟨p336.toEmbedding,bp4⟩ else ⟨p337.toEmbedding,bp3⟩))) else (if k<17695 then (if k<16065 then ⟨p338.toEmbedding,bp3⟩ else (if k<16066 then ⟨p339.toEmbedding,bp5⟩ else ⟨p340.toEmbedding,bp5⟩)) else (if k<17725 then (if k<17711 then ⟨p341.toEmbedding,bp3⟩ else ⟨p342.toEmbedding,bp3⟩) else (if k<17726 then ⟨p343.toEmbedding,bp3⟩ else ⟨p344.toEmbedding,bp3⟩))))) else (if k<17884 then (if k<17831 then (if k<17785 then (if k<17755 then ⟨p345.toEmbedding,bp3⟩ else (if k<17757 then ⟨p346.toEmbedding,bp5⟩ else ⟨p347.toEmbedding,bp4⟩)) else (if k<17788 then ⟨p348.toEmbedding,bp5⟩ else (if k<17807 then ⟨p349.toEmbedding,bp3⟩ else ⟨p350.toEmbedding,bp3⟩))) else (if k<17852 then (if k<17838 then ⟨p351.toEmbedding,bp5⟩ else (if k<17846 then ⟨p352.toEmbedding,bp4⟩ else ⟨p353.toEmbedding,bp5⟩)) else (if k<17870 then (if k<17869 then ⟨p354.toEmbedding,bp3⟩ else ⟨p355.toEmbedding,bp3⟩) else (if k<17881 then ⟨p356.toEmbedding,bp3⟩ else ⟨p357.toEmbedding,bp5⟩)))) else (if k<18735 then (if k<18265 then (if k<17894 then ⟨p358.toEmbedding,bp3⟩ else (if k<17900 then ⟨p359.toEmbedding,bp5⟩ else ⟨p360.toEmbedding,bp3⟩)) else (if k<18495 then (if k<18342 then ⟨p361.toEmbedding,bp5⟩ else ⟨p362.toEmbedding,bp5⟩) else (if k<18719 then ⟨p363.toEmbedding,bp2⟩ else ⟨p364.toEmbedding,bp3⟩))) else (if k<18749 then (if k<18743 then ⟨p365.toEmbedding,bp3⟩ else (if k<18747 then ⟨p366.toEmbedding,bp3⟩ else ⟨p367.toEmbedding,bp3⟩)) else (if k<18781 then (if k<18750 then ⟨p363.toEmbedding,bp4⟩ else ⟨p368.toEmbedding,bp4⟩) else (if k<18809 then ⟨p369.toEmbedding,bp3⟩ else ⟨p370.toEmbedding,bp3⟩))))))) else (if k<20019 then (if k<19517 then (if k<19111 then (if k<18999 then (if k<18876 then (if k<18862 then ⟨p371.toEmbedding,bp5⟩ else (if k<18870 then ⟨p372.toEmbedding,bp3⟩ else ⟨p373.toEmbedding,bp3⟩)) else (if k<18975 then ⟨p374.toEmbedding,bp5⟩ else (if k<18991 then ⟨p375.toEmbedding,bp3⟩ else ⟨p376.toEmbedding,bp3⟩))) else (if k<19006 then (if k<19003 then ⟨p377.toEmbedding,bp4⟩ else (if k<19005 then ⟨p378.toEmbedding,bp4⟩ else ⟨p379.toEmbedding,bp3⟩)) else (if k<19059 then (if k<19035 then ⟨p380.toEmbedding,bp3⟩ else ⟨p381.toEmbedding,bp3⟩) else (if k<19065 then ⟨p377.toEmbedding,bp5⟩ else ⟨p382.toEmbedding,bp3⟩)))) else (if k<19260 then (if k<19251 then (if k<19123 then ⟨p383.toEmbedding,bp3⟩ else (if k<19126 then ⟨p384.toEmbedding,bp5⟩ else ⟨p385.toEmbedding,bp3⟩)) else (if k<19254 then ⟨p386.toEmbedding,bp5⟩ else (if k<19257 then ⟨p387.toEmbedding,bp3⟩ else ⟨p388.toEmbedding,bp3⟩))) else (if k<19487 then (if k<19289 then ⟨p389.toEmbedding,bp5⟩ else (if k<19366 then ⟨p390.toEmbedding,bp3⟩ else ⟨p391.toEmbedding,bp3⟩)) else (if k<19511 then (if k<19503 then ⟨p392.toEmbedding,bp4⟩ else ⟨p393.toEmbedding,bp4⟩) else (if k<19515 then ⟨p394.toEmbedding,bp3⟩ else ⟨p395.toEmbedding,bp3⟩))))) else (if k<19757 then (if k<19623 then (if k<19547 then (if k<19518 then ⟨p396.toEmbedding,bp3⟩ else (if k<19535 then ⟨p397.toEmbedding,bp3⟩ else ⟨p398.toEmbedding,bp5⟩)) else (if k<19549 then ⟨p399.toEmbedding,bp3⟩ else (if k<19599 then ⟨p400.toEmbedding,bp3⟩ else ⟨p401.toEmbedding,bp5⟩))) else (if k<19739 then (if k<19630 then ⟨p402.toEmbedding,bp3⟩ else (if k<19727 then ⟨p403.toEmbedding,bp3⟩ else ⟨p404.toEmbedding,bp4⟩)) else (if k<19742 then (if k<19741 then ⟨p405.toEmbedding,bp3⟩ else ⟨p406.toEmbedding,bp2⟩) else (if k<19751 then ⟨p407.toEmbedding,bp3⟩ else ⟨p408.toEmbedding,bp3⟩)))) else (if k<19804 then (if k<19769 then (if k<19758 then ⟨p409.toEmbedding,bp3⟩ else (if k<19766 then ⟨p410.toEmbedding,bp2⟩ else ⟨p411.toEmbedding,bp3⟩)) else (if k<19789 then (if k<19772 then ⟨p412.toEmbedding,bp3⟩ else ⟨p413.toEmbedding,bp4⟩) else (if k<19801 then ⟨p414.toEmbedding,bp3⟩ else ⟨p415.toEmbedding,bp4⟩))) else (if k<19884 then (if k<19854 then ⟨p416.toEmbedding,bp3⟩ else (if k<19878 then ⟨p417.toEmbedding,bp3⟩ else ⟨p418.toEmbedding,bp4⟩)) else (if k<19995 then (if k<19983 then ⟨p419.toEmbedding,bp3⟩ else ⟨p420.toEmbedding,bp5⟩) else (if k<20007 then ⟨p421.toEmbedding,bp3⟩ else ⟨p422.toEmbedding,bp3⟩)))))) else (if k<21107 then (if k<20910 then (if k<20798 then (if k<20791 then (if k<20057 then ⟨p423.toEmbedding,bp5⟩ else (if k<20134 then ⟨p424.toEmbedding,bp3⟩ else ⟨p425.toEmbedding,bp3⟩)) else (if k<20795 then ⟨p426.toEmbedding,bp3⟩ else (if k<20797 then ⟨p427.toEmbedding,bp3⟩ else ⟨p428.toEmbedding,bp3⟩))) else (if k<20851 then (if k<20827 then ⟨p429.toEmbedding,bp3⟩ else (if k<20829 then ⟨p430.toEmbedding,bp5⟩ else ⟨p431.toEmbedding,bp5⟩)) else (if k<20860 then (if k<20857 then ⟨p432.toEmbedding,bp3⟩ else ⟨p433.toEmbedding,bp4⟩) else (if k<20903 then ⟨p434.toEmbedding,bp3⟩ else ⟨p435.toEmbedding,bp5⟩)))) else (if k<20977 then (if k<20924 then (if k<20915 then ⟨p436.toEmbedding,bp5⟩ else (if k<20918 then ⟨p437.toEmbedding,bp3⟩ else ⟨p438.toEmbedding,bp4⟩)) else (if k<20953 then ⟨p439.toEmbedding,bp3⟩ else (if k<20966 then ⟨p440.toEmbedding,bp5⟩ else ⟨p441.toEmbedding,bp5⟩))) else (if k<20984 then (if k<20978 then ⟨p442.toEmbedding,bp3⟩ else (if k<20980 then ⟨p443.toEmbedding,bp3⟩ else ⟨p444.toEmbedding,bp3⟩)) else (if k<21051 then (if k<21047 then ⟨p445.toEmbedding,bp3⟩ else ⟨p446.toEmbedding,bp5⟩) else (if k<21083 then ⟨p447.toEmbedding,bp5⟩ else ⟨p448.toEmbedding,bp3⟩))))) else (if k<21337 then (if k<21219 then (if k<21171 then (if k<21113 then ⟨p449.toEmbedding,bp4⟩ else (if k<21159 then ⟨p450.toEmbedding,bp3⟩ else ⟨p451.toEmbedding,bp3⟩)) else (if k<21174 then ⟨p452.toEmbedding,bp4⟩ else (if k<21203 then ⟨p453.toEmbedding,bp3⟩ else ⟨p454.toEmbedding,bp3⟩))) else (if k<21299 then (if k<21233 then ⟨p455.toEmbedding,bp3⟩ else (if k<21234 then ⟨p456.toEmbedding,bp3⟩ else ⟨p457.toEmbedding,bp3⟩)) else (if k<21305 then (if k<21302 then ⟨p458.toEmbedding,bp4⟩ else ⟨p459.toEmbedding,bp3⟩) else (if k<21331 then ⟨p460.toEmbedding,bp3⟩ else ⟨p461.toEmbedding,bp3⟩)))) else (if k<21426 then (if k<21368 then (if k<21361 then ⟨p462.toEmbedding,bp4⟩ else (if k<21362 then ⟨p463.toEmbedding,bp2⟩ else ⟨p464.toEmbedding,bp3⟩)) else (if k<21414 then (if k<21411 then ⟨p465.toEmbedding,bp3⟩ else ⟨p466.toEmbedding,bp3⟩) else (if k<21425 then ⟨p467.toEmbedding,bp4⟩ else ⟨p468.toEmbedding,bp3⟩))) else (if k<21474 then (if k<21428 then ⟨p469.toEmbedding,bp2⟩ else (if k<21457 then ⟨p470.toEmbedding,bp3⟩ else ⟨p471.toEmbedding,bp3⟩)) else (if k<21535 then (if k<21488 then ⟨p472.toEmbedding,bp3⟩ else ⟨p473.toEmbedding,bp4⟩) else (if k<21551 then ⟨p474.toEmbedding,bp3⟩ else ⟨p475.toEmbedding,bp3⟩))))))))) else (if k<23970 then (if k<22345 then (if k<21901 then (if k<21806 then (if k<21707 then (if k<21625 then (if k<21595 then (if k<21563 then ⟨p476.toEmbedding,bp3⟩ else (if k<21583 then ⟨p477.toEmbedding,bp3⟩ else ⟨p478.toEmbedding,bp3⟩)) else (if k<21597 then ⟨p479.toEmbedding,bp4⟩ else (if k<21619 then ⟨p480.toEmbedding,bp5⟩ else ⟨p481.toEmbedding,bp3⟩))) else (if k<21678 then (if k<21647 then ⟨p482.toEmbedding,bp5⟩ else (if k<21671 then ⟨p483.toEmbedding,bp3⟩ else ⟨p484.toEmbedding,bp4⟩)) else (if k<21686 then (if k<21683 then ⟨p485.toEmbedding,bp5⟩ else ⟨p486.toEmbedding,bp3⟩) else (if k<21703 then ⟨p487.toEmbedding,bp5⟩ else ⟨p488.toEmbedding,bp3⟩)))) else (if k<21783 then (if k<21731 then (if k<21715 then ⟨p489.toEmbedding,bp3⟩ else (if k<21721 then ⟨p490.toEmbedding,bp3⟩ else ⟨p491.toEmbedding,bp5⟩)) else (if k<21734 then ⟨p492.toEmbedding,bp3⟩ else (if k<21775 then ⟨p493.toEmbedding,bp5⟩ else ⟨p494.toEmbedding,bp2⟩))) else (if k<21790 then (if k<21787 then ⟨p495.toEmbedding,bp3⟩ else (if k<21789 then ⟨p496.toEmbedding,bp4⟩ else ⟨p497.toEmbedding,bp4⟩)) else (if k<21803 then (if k<21799 then ⟨p498.toEmbedding,bp3⟩ else ⟨p499.toEmbedding,bp4⟩) else (if k<21805 then ⟨p500.toEmbedding,bp3⟩ else ⟨p501.toEmbedding,bp3⟩))))) else (if k<21849 then (if k<21820 then (if k<21814 then (if k<21811 then ⟨p502.toEmbedding,bp4⟩ else (if k<21813 then ⟨p503.toEmbedding,bp2⟩ else ⟨p504.toEmbedding,bp3⟩)) else (if k<21817 then ⟨p505.toEmbedding,bp4⟩ else (if k<21818 then ⟨p506.toEmbedding,bp4⟩ else ⟨p507.toEmbedding,bp3⟩))) else (if k<21837 then (if k<21831 then ⟨p508.toEmbedding,bp2⟩ else (if k<21835 then ⟨p509.toEmbedding,bp3⟩ else ⟨p510.toEmbedding,bp4⟩)) else (if k<21843 then (if k<21838 then ⟨p511.toEmbedding,bp4⟩ else ⟨p512.toEmbedding,bp3⟩) else (if k<21845 then ⟨p513.toEmbedding,bp4⟩ else ⟨p514.toEmbedding,bp5⟩)))) else (if k<21868 then (if k<21859 then (if k<21850 then ⟨p515.toEmbedding,bp6⟩ else (if k<21852 then ⟨p516.toEmbedding,bp5⟩ else ⟨p517.toEmbedding,bp4⟩)) else (if k<21862 then ⟨p518.toEmbedding,bp3⟩ else (if k<21865 then ⟨p519.toEmbedding,bp5⟩ else ⟨p520.toEmbedding,bp5⟩))) else (if k<21876 then (if k<21873 then ⟨p521.toEmbedding,bp3⟩ else (if k<21874 then ⟨p522.toEmbedding,bp4⟩ else ⟨p523.toEmbedding,bp3⟩)) else (if k<21895 then (if k<21880 then ⟨p524.toEmbedding,bp3⟩ else ⟨p525.toEmbedding,bp4⟩) else (if k<21899 then ⟨p526.toEmbedding,bp4⟩ else ⟨p527.toEmbedding,bp3⟩)))))) else (if k<21986 then (if k<21940 then (if k<21923 then (if k<21910 then (if k<21902 then ⟨p528.toEmbedding,bp3⟩ else (if k<21907 then ⟨p529.toEmbedding,bp4⟩ else ⟨p530.toEmbedding,bp3⟩)) else (if k<21913 then ⟨p531.toEmbedding,bp5⟩ else (if k<21916 then ⟨p532.toEmbedding,bp5⟩ else ⟨p533.toEmbedding,bp3⟩))) else (if k<21930 then (if k<21925 then ⟨p534.toEmbedding,bp4⟩ else (if k<21926 then ⟨p535.toEmbedding,bp5⟩ else ⟨p536.toEmbedding,bp6⟩)) else (if k<21937 then (if k<21932 then ⟨p537.toEmbedding,bp5⟩ else ⟨p538.toEmbedding,bp4⟩) else (if k<21938 then ⟨p539.toEmbedding,bp3⟩ else ⟨p540.toEmbedding,bp4⟩)))) else (if k<21962 then (if k<21957 then (if k<21944 then ⟨p541.toEmbedding,bp4⟩ else (if k<21955 then ⟨p542.toEmbedding,bp3⟩ else ⟨p543.toEmbedding,bp2⟩)) else (if k<21958 then ⟨p544.toEmbedding,bp3⟩ else (if k<21961 then ⟨p545.toEmbedding,bp4⟩ else ⟨p546.toEmbedding,bp4⟩))) else (if k<21970 then (if k<21964 then ⟨p547.toEmbedding,bp3⟩ else (if k<21969 then ⟨p548.toEmbedding,bp2⟩ else ⟨p549.toEmbedding,bp4⟩)) else (if k<21976 then (if k<21972 then ⟨p550.toEmbedding,bp3⟩ else ⟨p551.toEmbedding,bp3⟩) else (if k<21985 then ⟨p552.toEmbedding,bp4⟩ else ⟨p553.toEmbedding,bp3⟩))))) else (if k<22163 then (if k<22067 then (if k<22000 then (if k<21988 then ⟨p554.toEmbedding,bp4⟩ else (if k<21992 then ⟨p555.toEmbedding,bp4⟩ else ⟨p556.toEmbedding,bp3⟩)) else (if k<22043 then ⟨p557.toEmbedding,bp2⟩ else (if k<22055 then ⟨p558.toEmbedding,bp3⟩ else ⟨p559.toEmbedding,bp3⟩))) else (if k<22105 then (if k<22091 then ⟨p560.toEmbedding,bp4⟩ else (if k<22099 then ⟨p561.toEmbedding,bp3⟩ else ⟨p562.toEmbedding,bp2⟩)) else (if k<22129 then (if k<22115 then ⟨p563.toEmbedding,bp4⟩ else ⟨p564.toEmbedding,bp3⟩) else (if k<22151 then ⟨p565.toEmbedding,bp3⟩ else ⟨p566.toEmbedding,bp3⟩)))) else (if k<22291 then (if k<22194 then (if k<22179 then ⟨p567.toEmbedding,bp3⟩ else (if k<22182 then ⟨p568.toEmbedding,bp2⟩ else ⟨p569.toEmbedding,bp4⟩)) else (if k<22225 then (if k<22211 then ⟨p570.toEmbedding,bp3⟩ else ⟨p571.toEmbedding,bp4⟩) else (if k<22242 then ⟨p572.toEmbedding,bp3⟩ else ⟨p573.toEmbedding,bp3⟩))) else (if k<22310 then (if k<22297 then ⟨p574.toEmbedding,bp3⟩ else (if k<22307 then ⟨p575.toEmbedding,bp5⟩ else ⟨p576.toEmbedding,bp3⟩)) else (if k<22322 then (if k<22321 then ⟨p577.toEmbedding,bp5⟩ else ⟨p578.toEmbedding,bp3⟩) else (if k<22339 then ⟨p579.toEmbedding,bp3⟩ else ⟨p580.toEmbedding,bp3⟩))))))) else (if k<23153 then (if k<22813 then (if k<22559 then (if k<22434 then (if k<22384 then (if k<22353 then ⟨p581.toEmbedding,bp5⟩ else (if k<22360 then ⟨p582.toEmbedding,bp4⟩ else ⟨p583.toEmbedding,bp5⟩)) else (if k<22403 then ⟨p584.toEmbedding,bp3⟩ else (if k<22406 then ⟨p585.toEmbedding,bp3⟩ else ⟨p586.toEmbedding,bp5⟩))) else (if k<22465 then (if k<22436 then ⟨p587.toEmbedding,bp4⟩ else (if k<22448 then ⟨p588.toEmbedding,bp5⟩ else ⟨p589.toEmbedding,bp3⟩)) else (if k<22480 then (if k<22466 then ⟨p590.toEmbedding,bp3⟩ else ⟨p591.toEmbedding,bp3⟩) else (if k<22496 then ⟨p592.toEmbedding,bp3⟩ else ⟨p593.toEmbedding,bp3⟩)))) else (if k<22619 then (if k<22587 then (if k<22575 then ⟨p594.toEmbedding,bp3⟩ else (if k<22583 then ⟨p595.toEmbedding,bp3⟩ else ⟨p596.toEmbedding,bp4⟩)) else (if k<22589 then ⟨p597.toEmbedding,bp4⟩ else (if k<22590 then ⟨p598.toEmbedding,bp3⟩ else ⟨p599.toEmbedding,bp3⟩))) else (if k<22695 then (if k<22643 then ⟨p600.toEmbedding,bp3⟩ else (if k<22649 then ⟨p596.toEmbedding,bp5⟩ else ⟨p601.toEmbedding,bp3⟩)) else (if k<22710 then (if k<22707 then ⟨p602.toEmbedding,bp3⟩ else ⟨p603.toEmbedding,bp5⟩) else (if k<22811 then ⟨p604.toEmbedding,bp3⟩ else ⟨p605.toEmbedding,bp3⟩))))) else (if k<22962 then (if k<22841 then (if k<22835 then (if k<22823 then ⟨p606.toEmbedding,bp3⟩ else (if k<22830 then ⟨p607.toEmbedding,bp3⟩ else ⟨p608.toEmbedding,bp3⟩)) else (if k<22837 then ⟨p609.toEmbedding,bp4⟩ else (if k<22838 then ⟨p610.toEmbedding,bp3⟩ else ⟨p611.toEmbedding,bp2⟩))) else (if k<22873 then (if k<22842 then ⟨p612.toEmbedding,bp2⟩ else (if k<22844 then ⟨p613.toEmbedding,bp3⟩ else ⟨p614.toEmbedding,bp4⟩)) else (if k<22904 then (if k<22897 then ⟨p615.toEmbedding,bp4⟩ else ⟨p616.toEmbedding,bp3⟩) else (if k<22950 then ⟨p617.toEmbedding,bp3⟩ else ⟨p618.toEmbedding,bp4⟩)))) else (if k<23093 then (if k<23067 then (if k<22964 then ⟨p619.toEmbedding,bp3⟩ else (if k<23063 then ⟨p620.toEmbedding,bp3⟩ else ⟨p621.toEmbedding,bp5⟩)) else (if k<23083 then (if k<23079 then ⟨p622.toEmbedding,bp4⟩ else ⟨p623.toEmbedding,bp4⟩) else (if k<23091 then ⟨p624.toEmbedding,bp5⟩ else ⟨p625.toEmbedding,bp6⟩))) else (if k<23098 then (if k<23094 then ⟨p626.toEmbedding,bp5⟩ else (if k<23097 then ⟨p627.toEmbedding,bp4⟩ else ⟨p628.toEmbedding,bp4⟩)) else (if k<23129 then (if k<23123 then ⟨p629.toEmbedding,bp5⟩ else ⟨p630.toEmbedding,bp4⟩) else (if k<23139 then ⟨p631.toEmbedding,bp2⟩ else ⟨p632.toEmbedding,bp5⟩)))))) else (if k<23603 then (if k<23348 then (if k<23218 then (if k<23203 then (if k<23154 then ⟨p633.toEmbedding,bp4⟩ else (if k<23187 then ⟨p634.toEmbedding,bp5⟩ else ⟨p635.toEmbedding,bp5⟩)) else (if k<23206 then ⟨p636.toEmbedding,bp4⟩ else (if k<23217 then ⟨p637.toEmbedding,bp2⟩ else ⟨p638.toEmbedding,bp5⟩))) else (if k<23331 then (if k<23315 then ⟨p639.toEmbedding,bp4⟩ else (if k<23321 then ⟨p640.toEmbedding,bp5⟩ else ⟨p641.toEmbedding,bp3⟩)) else (if k<23345 then (if k<23334 then ⟨p642.toEmbedding,bp5⟩ else ⟨p643.toEmbedding,bp3⟩) else (if k<23346 then ⟨p644.toEmbedding,bp4⟩ else ⟨p645.toEmbedding,bp4⟩)))) else (if k<23567 then (if k<23408 then (if k<23352 then ⟨p646.toEmbedding,bp3⟩ else (if k<23377 then ⟨p647.toEmbedding,bp3⟩ else ⟨p648.toEmbedding,bp3⟩)) else (if k<23458 then ⟨p649.toEmbedding,bp3⟩ else (if k<23472 then ⟨p650.toEmbedding,bp3⟩ else ⟨p651.toEmbedding,bp3⟩))) else (if k<23581 then (if k<23575 then ⟨p652.toEmbedding,bp4⟩ else (if k<23579 then ⟨p653.toEmbedding,bp3⟩ else ⟨p654.toEmbedding,bp2⟩)) else (if k<23595 then (if k<23591 then ⟨p655.toEmbedding,bp3⟩ else ⟨p656.toEmbedding,bp2⟩) else (if k<23598 then ⟨p657.toEmbedding,bp3⟩ else ⟨p658.toEmbedding,bp3⟩))))) else (if k<23827 then (if k<23687 then (if k<23627 then (if k<23606 then ⟨p659.toEmbedding,bp4⟩ else (if k<23609 then ⟨p660.toEmbedding,bp3⟩ else ⟨p661.toEmbedding,bp3⟩)) else (if k<23635 then ⟨p662.toEmbedding,bp3⟩ else (if k<23641 then ⟨p663.toEmbedding,bp3⟩ else ⟨p664.toEmbedding,bp4⟩))) else (if k<23815 then (if k<23715 then ⟨p665.toEmbedding,bp3⟩ else (if k<23718 then ⟨p666.toEmbedding,bp3⟩ else ⟨p667.toEmbedding,bp4⟩)) else (if k<23821 then (if k<23819 then ⟨p668.toEmbedding,bp3⟩ else ⟨p669.toEmbedding,bp3⟩) else (if k<23822 then ⟨p670.toEmbedding,bp3⟩ else ⟨p671.toEmbedding,bp3⟩)))) else (if k<23858 then (if k<23843 then (if k<23833 then ⟨p672.toEmbedding,bp3⟩ else (if k<23836 then ⟨p673.toEmbedding,bp4⟩ else ⟨p674.toEmbedding,bp3⟩)) else (if k<23852 then (if k<23846 then ⟨p675.toEmbedding,bp3⟩ else ⟨p676.toEmbedding,bp4⟩) else (if k<23857 then ⟨p677.toEmbedding,bp3⟩ else ⟨p678.toEmbedding,bp3⟩))) else (if k<23881 then (if k<23860 then ⟨p679.toEmbedding,bp3⟩ else (if k<23864 then ⟨p680.toEmbedding,bp3⟩ else ⟨p681.toEmbedding,bp3⟩)) else (if k<23896 then (if k<23889 then ⟨p682.toEmbedding,bp5⟩ else ⟨p683.toEmbedding,bp5⟩) else (if k<23942 then ⟨p684.toEmbedding,bp5⟩ else ⟨p685.toEmbedding,bp5⟩)))))))) else (if k<27932 then (if k<26686 then (if k<25871 then (if k<24226 then (if k<24099 then (if k<24075 then (if k<23972 then ⟨p686.toEmbedding,bp5⟩ else (if k<24071 then ⟨p687.toEmbedding,bp5⟩ else ⟨p688.toEmbedding,bp3⟩)) else (if k<24083 then ⟨p689.toEmbedding,bp3⟩ else (if k<24089 then ⟨p690.toEmbedding,bp4⟩ else ⟨p691.toEmbedding,bp3⟩))) else (if k<24114 then (if k<24102 then ⟨p688.toEmbedding,bp4⟩ else (if k<24113 then ⟨p692.toEmbedding,bp3⟩ else ⟨p693.toEmbedding,bp5⟩)) else (if k<24145 then (if k<24131 then ⟨p694.toEmbedding,bp5⟩ else ⟨p695.toEmbedding,bp3⟩) else (if k<24195 then ⟨p696.toEmbedding,bp3⟩ else ⟨p697.toEmbedding,bp3⟩)))) else (if k<25743 then (if k<25679 then (if k<25631 then ⟨p698.toEmbedding,bp3⟩ else (if k<25647 then ⟨p699.toEmbedding,bp5⟩ else ⟨p700.toEmbedding,bp5⟩)) else (if k<25691 then ⟨p701.toEmbedding,bp4⟩ else (if k<25693 then ⟨p702.toEmbedding,bp3⟩ else ⟨p703.toEmbedding,bp3⟩))) else (if k<25799 then (if k<25767 then ⟨p704.toEmbedding,bp4⟩ else (if k<25774 then ⟨p705.toEmbedding,bp3⟩ else ⟨p706.toEmbedding,bp3⟩)) else (if k<25805 then (if k<25803 then ⟨p707.toEmbedding,bp3⟩ else ⟨p708.toEmbedding,bp3⟩) else (if k<25806 then ⟨p709.toEmbedding,bp3⟩ else ⟨p710.toEmbedding,bp3⟩))))) else (if k<26054 then (if k<25945 then (if k<25931 then (if k<25885 then ⟨p711.toEmbedding,bp4⟩ else (if k<25902 then ⟨p712.toEmbedding,bp3⟩ else ⟨p713.toEmbedding,bp3⟩)) else (if k<25933 then ⟨p714.toEmbedding,bp3⟩ else (if k<25934 then ⟨p715.toEmbedding,bp2⟩ else ⟨p716.toEmbedding,bp3⟩))) else (if k<25997 then (if k<25948 then ⟨p717.toEmbedding,bp4⟩ else (if k<25991 then ⟨p718.toEmbedding,bp3⟩ else ⟨p719.toEmbedding,bp3⟩)) else (if k<26022 then (if k<25998 then ⟨p720.toEmbedding,bp3⟩ else ⟨p721.toEmbedding,bp2⟩) else (if k<26028 then ⟨p722.toEmbedding,bp4⟩ else ⟨p723.toEmbedding,bp3⟩)))) else (if k<26278 then (if k<26127 then (if k<26057 then ⟨p724.toEmbedding,bp3⟩ else (if k<26060 then ⟨p725.toEmbedding,bp3⟩ else ⟨p726.toEmbedding,bp4⟩)) else (if k<26201 then (if k<26187 then ⟨p727.toEmbedding,bp5⟩ else ⟨p728.toEmbedding,bp3⟩) else (if k<26247 then ⟨p729.toEmbedding,bp3⟩ else ⟨p730.toEmbedding,bp3⟩))) else (if k<26671 then (if k<26307 then ⟨p731.toEmbedding,bp3⟩ else (if k<26655 then ⟨p732.toEmbedding,bp5⟩ else ⟨p733.toEmbedding,bp4⟩)) else (if k<26683 then (if k<26679 then ⟨p734.toEmbedding,bp4⟩ else ⟨p735.toEmbedding,bp3⟩) else (if k<26685 then ⟨p736.toEmbedding,bp3⟩ else ⟨p737.toEmbedding,bp3⟩)))))) else (if k<27271 then (if k<27151 then (if k<26798 then (if k<26717 then (if k<26703 then ⟨p738.toEmbedding,bp3⟩ else (if k<26715 then ⟨p739.toEmbedding,bp5⟩ else ⟨p740.toEmbedding,bp3⟩)) else (if k<26767 then ⟨p741.toEmbedding,bp3⟩ else (if k<26791 then ⟨p742.toEmbedding,bp5⟩ else ⟨p743.toEmbedding,bp3⟩))) else (if k<26926 then (if k<26895 then ⟨p744.toEmbedding,bp3⟩ else (if k<26909 then ⟨p745.toEmbedding,bp5⟩ else ⟨p746.toEmbedding,bp3⟩)) else (if k<26969 then (if k<26940 then ⟨p747.toEmbedding,bp3⟩ else ⟨p748.toEmbedding,bp5⟩) else (if k<27046 then ⟨p749.toEmbedding,bp3⟩ else ⟨p750.toEmbedding,bp3⟩)))) else (if k<27182 then (if k<27165 then (if k<27159 then ⟨p751.toEmbedding,bp4⟩ else (if k<27163 then ⟨p752.toEmbedding,bp3⟩ else ⟨p753.toEmbedding,bp2⟩)) else (if k<27175 then ⟨p754.toEmbedding,bp3⟩ else (if k<27179 then ⟨p755.toEmbedding,bp2⟩ else ⟨p756.toEmbedding,bp3⟩))) else (if k<27193 then (if k<27187 then ⟨p757.toEmbedding,bp3⟩ else (if k<27190 then ⟨p758.toEmbedding,bp4⟩ else ⟨p759.toEmbedding,bp3⟩)) else (if k<27219 then (if k<27211 then ⟨p760.toEmbedding,bp3⟩ else ⟨p761.toEmbedding,bp3⟩) else (if k<27225 then ⟨p762.toEmbedding,bp3⟩ else ⟨p763.toEmbedding,bp4⟩))))) else (if k<27723 then (if k<27677 then (if k<27663 then (if k<27299 then ⟨p764.toEmbedding,bp3⟩ else (if k<27302 then ⟨p765.toEmbedding,bp3⟩ else ⟨p766.toEmbedding,bp4⟩)) else (if k<27671 then ⟨p767.toEmbedding,bp6⟩ else (if k<27675 then ⟨p768.toEmbedding,bp5⟩ else ⟨p769.toEmbedding,bp4⟩))) else (if k<27691 then (if k<27678 then ⟨p770.toEmbedding,bp4⟩ else (if k<27687 then ⟨p771.toEmbedding,bp5⟩ else ⟨p772.toEmbedding,bp4⟩)) else (if k<27694 then (if k<27693 then ⟨p773.toEmbedding,bp5⟩ else ⟨p774.toEmbedding,bp5⟩) else (if k<27719 then ⟨p775.toEmbedding,bp4⟩ else ⟨p776.toEmbedding,bp5⟩)))) else (if k<27790 then (if k<27737 then (if k<27725 then ⟨p777.toEmbedding,bp4⟩ else (if k<27726 then ⟨p778.toEmbedding,bp4⟩ else ⟨p779.toEmbedding,bp5⟩)) else (if k<27787 then (if k<27783 then ⟨p780.toEmbedding,bp2⟩ else ⟨p781.toEmbedding,bp4⟩) else (if k<27789 then ⟨p782.toEmbedding,bp5⟩ else ⟨p783.toEmbedding,bp5⟩))) else (if k<27915 then (if k<27814 then ⟨p784.toEmbedding,bp4⟩ else (if k<27911 then ⟨p785.toEmbedding,bp2⟩ else ⟨p786.toEmbedding,bp5⟩)) else (if k<27918 then (if k<27917 then ⟨p787.toEmbedding,bp5⟩ else ⟨p788.toEmbedding,bp4⟩) else (if k<27929 then ⟨p789.toEmbedding,bp4⟩ else ⟨p790.toEmbedding,bp3⟩))))))) else (if k<30040 then (if k<29379 then (if k<28195 then (if k<28044 then (if k<27977 then (if k<27942 then ⟨p791.toEmbedding,bp3⟩ else (if k<27948 then ⟨p792.toEmbedding,bp3⟩ else ⟨p793.toEmbedding,bp3⟩)) else (if k<27980 then ⟨p794.toEmbedding,bp3⟩ else (if k<28038 then ⟨p795.toEmbedding,bp3⟩ else ⟨p796.toEmbedding,bp3⟩))) else (if k<28173 then (if k<28167 then ⟨p797.toEmbedding,bp3⟩ else (if k<28171 then ⟨p798.toEmbedding,bp4⟩ else ⟨p799.toEmbedding,bp4⟩)) else (if k<28179 then (if k<28174 then ⟨p800.toEmbedding,bp5⟩ else ⟨p801.toEmbedding,bp5⟩) else (if k<28185 then ⟨p802.toEmbedding,bp3⟩ else ⟨p803.toEmbedding,bp3⟩)))) else (if k<29017 then (if k<28233 then (if k<28198 then ⟨p804.toEmbedding,bp3⟩ else (if k<28227 then ⟨p805.toEmbedding,bp3⟩ else ⟨p806.toEmbedding,bp3⟩)) else (if k<28291 then ⟨p807.toEmbedding,bp3⟩ else (if k<28294 then ⟨p808.toEmbedding,bp3⟩ else ⟨p809.toEmbedding,bp3⟩))) else (if k<29267 then (if k<29094 then ⟨p810.toEmbedding,bp5⟩ else (if k<29235 then ⟨p811.toEmbedding,bp5⟩ else ⟨p812.toEmbedding,bp5⟩)) else (if k<29347 then (if k<29273 then ⟨p813.toEmbedding,bp3⟩ else ⟨p814.toEmbedding,bp3⟩) else (if k<29350 then ⟨p815.toEmbedding,bp3⟩ else ⟨p816.toEmbedding,bp3⟩))))) else (if k<29862 then (if k<29773 then (if k<29735 then (if k<29711 then ⟨p817.toEmbedding,bp5⟩ else (if k<29723 then ⟨p818.toEmbedding,bp4⟩ else ⟨p819.toEmbedding,bp3⟩)) else (if k<29767 then ⟨p820.toEmbedding,bp3⟩ else (if k<29771 then ⟨p821.toEmbedding,bp3⟩ else ⟨p822.toEmbedding,bp2⟩))) else (if k<29831 then (if k<29779 then ⟨p823.toEmbedding,bp3⟩ else (if k<29785 then ⟨p824.toEmbedding,bp3⟩ else ⟨p825.toEmbedding,bp4⟩)) else (if k<29838 then (if k<29835 then ⟨p826.toEmbedding,bp2⟩ else ⟨p827.toEmbedding,bp3⟩) else (if k<29859 then ⟨p828.toEmbedding,bp3⟩ else ⟨p829.toEmbedding,bp3⟩)))) else (if k<29966 then (if k<29897 then (if k<29891 then ⟨p830.toEmbedding,bp4⟩ else (if k<29894 then ⟨p831.toEmbedding,bp4⟩ else ⟨p832.toEmbedding,bp3⟩)) else (if k<29963 then (if k<29959 then ⟨p833.toEmbedding,bp3⟩ else ⟨p834.toEmbedding,bp3⟩) else (if k<29965 then ⟨p835.toEmbedding,bp3⟩ else ⟨p836.toEmbedding,bp3⟩))) else (if k<30019 then (if k<29977 then ⟨p837.toEmbedding,bp3⟩ else (if k<29990 then ⟨p838.toEmbedding,bp5⟩ else ⟨p839.toEmbedding,bp5⟩)) else (if k<30028 then (if k<30025 then ⟨p840.toEmbedding,bp3⟩ else ⟨p841.toEmbedding,bp4⟩) else (if k<30033 then ⟨p842.toEmbedding,bp3⟩ else ⟨p843.toEmbedding,bp5⟩)))))) else (if k<30809 then (if k<30243 then (if k<30145 then (if k<30092 then (if k<30083 then ⟨p844.toEmbedding,bp5⟩ else (if k<30086 then ⟨p845.toEmbedding,bp3⟩ else ⟨p846.toEmbedding,bp4⟩)) else (if k<30114 then ⟨p847.toEmbedding,bp3⟩ else (if k<30116 then ⟨p848.toEmbedding,bp5⟩ else ⟨p849.toEmbedding,bp5⟩))) else (if k<30152 then (if k<30146 then ⟨p850.toEmbedding,bp3⟩ else (if k<30148 then ⟨p851.toEmbedding,bp3⟩ else ⟨p852.toEmbedding,bp3⟩)) else (if k<30219 then (if k<30215 then ⟨p853.toEmbedding,bp3⟩ else ⟨p854.toEmbedding,bp3⟩) else (if k<30227 then ⟨p855.toEmbedding,bp3⟩ else ⟨p856.toEmbedding,bp3⟩)))) else (if k<30370 then (if k<30289 then (if k<30275 then ⟨p857.toEmbedding,bp3⟩ else (if k<30281 then ⟨p858.toEmbedding,bp4⟩ else ⟨p859.toEmbedding,bp3⟩)) else (if k<30339 then ⟨p860.toEmbedding,bp3⟩ else (if k<30342 then ⟨p861.toEmbedding,bp4⟩ else ⟨p862.toEmbedding,bp3⟩))) else (if k<30735 then (if k<30401 then ⟨p863.toEmbedding,bp3⟩ else (if k<30402 then ⟨p864.toEmbedding,bp5⟩ else ⟨p865.toEmbedding,bp5⟩)) else (if k<30759 then (if k<30747 then ⟨p866.toEmbedding,bp5⟩ else ⟨p867.toEmbedding,bp3⟩) else (if k<30771 then ⟨p868.toEmbedding,bp3⟩ else ⟨p869.toEmbedding,bp5⟩))))) else (if k<31394 then (if k<31267 then (if k<31243 then (if k<30886 then ⟨p870.toEmbedding,bp3⟩ else (if k<31239 then ⟨p871.toEmbedding,bp3⟩ else ⟨p872.toEmbedding,bp3⟩)) else (if k<31251 then ⟨p873.toEmbedding,bp3⟩ else (if k<31257 then ⟨p874.toEmbedding,bp4⟩ else ⟨p875.toEmbedding,bp3⟩))) else (if k<31282 then (if k<31270 then ⟨p872.toEmbedding,bp4⟩ else (if k<31281 then ⟨p876.toEmbedding,bp3⟩ else ⟨p877.toEmbedding,bp5⟩)) else (if k<31313 then (if k<31299 then ⟨p878.toEmbedding,bp5⟩ else ⟨p879.toEmbedding,bp3⟩) else (if k<31363 then ⟨p880.toEmbedding,bp3⟩ else ⟨p881.toEmbedding,bp3⟩)))) else (if k<31779 then (if k<31757 then (if k<31751 then ⟨p882.toEmbedding,bp3⟩ else (if k<31755 then ⟨p883.toEmbedding,bp4⟩ else ⟨p884.toEmbedding,bp4⟩)) else (if k<31763 then (if k<31758 then ⟨p885.toEmbedding,bp5⟩ else ⟨p886.toEmbedding,bp5⟩) else (if k<31769 then ⟨p887.toEmbedding,bp3⟩ else ⟨p888.toEmbedding,bp3⟩))) else (if k<31817 then (if k<31782 then ⟨p889.toEmbedding,bp3⟩ else (if k<31811 then ⟨p890.toEmbedding,bp3⟩ else ⟨p891.toEmbedding,bp3⟩)) else (if k<31878 then (if k<31875 then ⟨p892.toEmbedding,bp3⟩ else ⟨p893.toEmbedding,bp3⟩) else (if k<32259 then ⟨p894.toEmbedding,bp3⟩ else ⟨p895.toEmbedding,bp2⟩))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_0:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain (∅:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_1:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({0}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_2:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({1}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_3:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({0,1}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_4:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({2}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_5:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({0,2}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_6:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({1,2}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_7:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({0,1,2}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_8:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_9:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({0,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_10:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({1,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_11:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({0,1,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_12:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({2,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_13:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({0,2,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_14:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({1,2,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bc1_15:baseChecks (fastHost 1) 21 N vertexKey bl1
  (partDomain ({0,1,2,3}:Finset (Fin 15)) tailEleven 8 (by decide +kernel)):=by
  unfold baseChecks
  decide +kernel
def cover1:∀S:Finset (Fin 15),S.card=8→
  21≤(S.sym2.filter fun e=>e∈(fastHost 1).edgeSet).card→
  baseCorrect (fastHost 1) 21 N S (bl1 (vertexKey S)):=by
  apply forall_of_partDomains 8 firstFour
  intro I hi
  have hm:I∈firstFour.powerset:=mem_powerset.mpr hi
  rw [firstFour_powerset] at hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_0
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_1
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_2
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_3
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_4
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_5
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_6
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_7
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_8
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_9
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_10
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_11
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_12
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_13
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_14
  · intro S hs hq
    apply baseChecks_sound (fastHost 1) 21 N vertexKey bl1 _ _ S hs hq
    simpa only [tailEleven_eq] using bc1_15
def cert1:∀S:Finset (Fin 15),S.card=8→∀F:Finset (Sym2 (Fin 15)),
  F⊆(fastHost 1).edgeFinset∩S.sym2→F.card=21→
  N (smallCliques S (fromEdgeSet (F:Set (Sym2 (Fin 15)))) 4):=
  base_cover_invariant (fastHost 1) 8 21 N vertexKey bl1 cover1
theorem orbit_bound :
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
    (fun S hs F hf hF => cert0 S (by simpa using hs) F hf hF) h0 hE
  have right := clique_invariant_of_embeds E (fastHost 1) (f 1) 21 (fun k => ¬ Allowed k)
    (fun S hs F hf hF => cert1 S (by simpa using hs) F hf hF) h1 hE
  exact right left

end Problem12

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1.H1 := by
  exact Problem12.orbit_bound
