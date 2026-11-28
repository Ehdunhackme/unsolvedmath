import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

-- Credit: @Ehdunhackme


noncomputable section
namespace Problem14.H3
open SimpleGraph Finset

variable {I V W : Type*} [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Cardinalities of the color fibers; their sum is the original vertex count. -/
def fiberSize (color : V → I) (i : I) : ℕ := Fintype.card {v // color v = i}

/-- Normalize each fiber independently, keeping its color as the sigma index. -/
def fiberEquiv (color : V → I) : V ≃ Σ i : I, Fin (fiberSize color i) :=
  (Equiv.sigmaFiberEquiv color).symm.trans
    (Equiv.sigmaCongrRight fun i => Fintype.equivFin {v // color v = i})

@[simp] theorem fiberEquiv_color (color : V → I) (v : V) :
    (fiberEquiv color v).1 = color v := rfl

lemma sum_fiberSize (color : V → I) : ∑ i, fiberSize color i = Fintype.card V := by
  have hc := Fintype.card_congr (fiberEquiv color)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using hc.symm

lemma fiberSize_le (color : W → I) (f : V ↪ W) (i : I) :
    fiberSize (color ∘ f) i ≤ fiberSize color i := by
  let g : {v : V // color (f v) = i} → {w : W // color w = i} :=
    fun v => ⟨f v.val, v.property⟩
  apply Fintype.card_le_of_injective g
  intro v w h
  exact Subtype.ext (f.injective (congrArg Subtype.val h))

@[simp] lemma fiberSize_sigma (a : I → ℕ) (i : I) :
    fiberSize (fun v : Σ j : I, Fin (a j) => v.1) i = a i := by
  unfold fiberSize
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.sigmaSubtype (β := fun j => Fin (a j)) i)

/-- The complement of a blow-up of the color graph, on canonical fiber labels. -/
def canonical (L : SimpleGraph I) (a : I → ℕ) : SimpleGraph (Σ i : I, Fin (a i)) :=
  (L.comap (fun v => v.1))ᶜ

instance (L : SimpleGraph I) [DecidableRel L.Adj] (a : I → ℕ) :
    DecidableRel (canonical L a).Adj := by
  unfold canonical
  infer_instance

/-- Every placement in a colored host is isomorphic to its fiber-count graph. -/
def placementIso (L : SimpleGraph I) (color : W → I) (f : V ↪ W) :
    ((L.comap color)ᶜ.comap f) ≃g canonical L (fiberSize (color ∘ f)) where
  toEquiv := fiberEquiv (color ∘ f)
  map_rel_iff' := by
    intro v w
    simp only [canonical, compl_adj, comap_adj, fiberEquiv_color,
      (fiberEquiv (color ∘ f)).injective.ne_iff, f.injective.ne_iff, Function.comp_apply]

/-- A graph embedded in the host complement becomes a subgraph of the canonical allocation. -/
lemma normalized_subgraph (L : SimpleGraph I) (color : W → I) (f : V ↪ W)
    (G : SimpleGraph V) (hG : G ≤ (L.comap color)ᶜ.comap f) :
    G.map (fiberEquiv (color ∘ f)).toEmbedding ≤ canonical L (fiberSize (color ∘ f)) := by
  rw [map_le_iff_le_comap]
  intro v w h
  exact (placementIso L color f).map_rel_iff.mpr (hG h)

lemma normalized_edge_bound (L : SimpleGraph I) [DecidableRel L.Adj]
    (color : W → I) (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≤ (L.comap color)ᶜ.comap f) :
    G.edgeFinset.card ≤ (canonical L (fiberSize (color ∘ f))).edgeFinset.card := by
  classical
  have h := card_le_card (edgeFinset_mono (normalized_subgraph L color f G hG))
  rwa [card_edgeFinset_map] at h

/-- Allocation classifiers are supplied as ordinary proved hypotheses, so finite lists and
    dihedral reductions can be inserted without enumerating vertex images. -/
theorem normalize_with_classifier (L : SimpleGraph I) [DecidableRel L.Adj]
    (color : W → I) (capacity : I → ℕ)
    (hcapacity : ∀ i, fiberSize color i ≤ capacity i)
    (q : ℕ) (Allowed : (I → ℕ) → Prop)
    (classify : ∀ a : I → ℕ, (∑ i, a i) = Fintype.card V →
      (∀ i, a i ≤ capacity i) → q ≤ (canonical L a).edgeFinset.card → Allowed a)
    (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≤ (L.comap color)ᶜ.comap f) (hcard : q ≤ G.edgeFinset.card) :
    ∃ a : I → ℕ, Allowed a ∧ ∃ H : SimpleGraph (Σ i : I, Fin (a i)),
      H ≤ canonical L a ∧ Nonempty (G ≃g H) := by
  let a := fiberSize (color ∘ f)
  have ha : Allowed a := classify a (sum_fiberSize _) (fun i =>
    (fiberSize_le color f i).trans (hcapacity i))
    (hcard.trans (normalized_edge_bound L color f G hG))
  refine ⟨a, ha, G.map (fiberEquiv (color ∘ f)).toEmbedding,
    normalized_subgraph L color f G hG, ?_⟩
  exact ⟨SimpleGraph.Iso.map (fiberEquiv (color ∘ f)) G⟩


/-- Permuting colors along an automorphism of the base graph relabels allocations. -/
def allocationEquiv (a b : I → ℕ) (e : I ≃ I) (h : ∀ i, a i = b (e i)) :
    (Σ i : I, Fin (a i)) ≃ Σ i : I, Fin (b i) :=
  Equiv.sigmaCongr e (fun i => finCongr (h i))

@[simp] lemma allocationEquiv_color (a b : I → ℕ) (e : I ≃ I)
    (h : ∀ i, a i = b (e i)) (v : Σ i : I, Fin (a i)) :
    (allocationEquiv a b e h v).1 = e v.1 := rfl

def allocationIso (L : SimpleGraph I) (a b : I → ℕ) (e : L ≃g L)
    (h : ∀ i, a i = b (e i)) : canonical L a ≃g canonical L b where
  toEquiv := allocationEquiv a b e.toEquiv h
  map_rel_iff' := by
    intro v w
    simp only [canonical, compl_adj, comap_adj, allocationEquiv_color,
      (allocationEquiv a b e.toEquiv h).injective.ne_iff, RelIso.coe_fn_toEquiv, e.map_rel_iff]


/-- Native certificates use contiguous blocks, the explicit ordering of finSigmaFinEquiv. -/
def flatCanonical (L : SimpleGraph (Fin 5)) (a : Fin 5 → ℕ) :
    SimpleGraph (Fin (∑ i, a i)) :=
  (L.comap (fun v => ((finSigmaFinEquiv (n := a)).symm v).1))ᶜ

instance (L : SimpleGraph (Fin 5)) [DecidableRel L.Adj] (a : Fin 5 → ℕ) :
    DecidableRel (flatCanonical L a).Adj := by
  unfold flatCanonical
  infer_instance

def flattenIso (L : SimpleGraph (Fin 5)) (a : Fin 5 → ℕ) :
    canonical L a ≃g flatCanonical L a where
  toEquiv := finSigmaFinEquiv
  map_rel_iff' := by
    intro v w
    simp only [canonical, flatCanonical, compl_adj, comap_adj,
      Equiv.symm_apply_apply, (finSigmaFinEquiv (n := a)).injective.ne_iff]

end Problem14.H3


namespace Problem14.H3
open SimpleGraph Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Degree in a blow-up is the sum of the sizes of neighboring color fibers. -/
lemma blowup_degree (L : SimpleGraph I) [DecidableRel L.Adj] (a : I → ℕ)
    (v : Σ i : I, Fin (a i)) :
    (L.comap (fun w : Σ i : I, Fin (a i) => w.1)).degree v =
      ∑ j, if L.Adj v.1 j then a j else 0 := by
  let B := L.comap (fun w : Σ i : I, Fin (a i) => w.1)
  have e : B.neighborSet v ≃ Σ j : {j // L.Adj v.1 j}, Fin (a j.val) :=
    Equiv.subtypeSigmaEquiv (fun j => Fin (a j)) (L.Adj v.1)
  rw [← B.card_neighborSet_eq_degree v, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (univ.filter (L.Adj v.1)) (by simp) a, Finset.sum_filter]

lemma blowup_degree_sum (L : SimpleGraph I) [DecidableRel L.Adj] (a : I → ℕ) :
    (∑ v : Σ i : I, Fin (a i),
      (L.comap (fun w : Σ i : I, Fin (a i) => w.1)).degree v) =
    ∑ i, a i * ∑ j, if L.Adj i j then a j else 0 := by
  simp only [blowup_degree, Fintype.sum_sigma]
  change (∑ i, ∑ _ : Fin (a i), ∑ j, if L.Adj i j then a j else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- Five cyclic colors; blow-ups have independent parts and complete consecutive pairs. -/
def cycle5 : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cycle5.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma cycle5_arithmetic (a : Fin 5 → ℕ) :
    (∑ i, a i * ∑ j, if cycle5.Adj i j then a j else 0) =
      2 * ∑ i, a i * a (i + 1) := by
  simp [Fin.sum_univ_succ, cycle5]
  ring

lemma cycle5_blowup_edges (a : Fin 5 → ℕ) :
    (cycle5.comap (fun w : Σ i : Fin 5, Fin (a i) => w.1)).edgeFinset.card =
      ∑ i, a i * a (i + 1) := by
  have hh := (cycle5.comap (fun w : Σ i : Fin 5, Fin (a i) => w.1)).sum_degrees_eq_twice_card_edges
  rw [blowup_degree_sum, cycle5_arithmetic] at hh
  omega

lemma complement_edge_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 - G.edgeFinset.card := by
  have he : Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [mem_edgeFinset, mem_edgeSet, compl_adj, mem_sdiff, top_adj]
  rw [he, card_sdiff_of_subset (edgeFinset_mono le_top),
    card_edgeFinset_top_eq_card_choose_two]

lemma cycle5_canonical_edges (a : Fin 5 → ℕ) :
    (canonical cycle5 a).edgeFinset.card =
      (∑ i, a i).choose 2 - ∑ i, a i * a (i + 1) := by
  change ((cycle5.comap (fun w : Σ i : Fin 5, Fin (a i) => w.1))ᶜ).edgeFinset.card = _
  rw [complement_edge_count, cycle5_blowup_edges]
  simp only [Fintype.card_sigma, Fintype.card_fin]

/-- The sole numerical screening required after normalizing any vertex placement. -/
theorem allocation_constraints {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (color : W → Fin 5) (capacity : Fin 5 → ℕ)
    (hcapacity : ∀ i, fiberSize color i ≤ capacity i)
    (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≤ (cycle5.comap color)ᶜ.comap f) (q : ℕ) (hcard : q ≤ G.edgeFinset.card) :
    let a := fiberSize (color ∘ f)
    (∑ i, a i) = Fintype.card V ∧ (∀ i, a i ≤ capacity i) ∧
      q ≤ (Fintype.card V).choose 2 - ∑ i, a i * a (i + 1) := by
  dsimp only
  refine ⟨sum_fiberSize _, (fun i => (fiberSize_le color f i).trans (hcapacity i)), ?_⟩
  have h := hcard.trans (normalized_edge_bound cycle5 color f G hG)
  rwa [cycle5_canonical_edges, sum_fiberSize] at h

end Problem14.H3


namespace Problem14.H3
open SimpleGraph Finset

def d5Map (t : Fin 10) (i : Fin 5) : Fin 5 :=
  let r : Fin 5 := ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩
  if t.val < 5 then r + i else r - i

def d5Inv (t : Fin 10) (i : Fin 5) : Fin 5 :=
  let r : Fin 5 := ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩
  if t.val < 5 then i - r else r - i

lemma d5_inverse_left : ∀ t : Fin 10, ∀ i : Fin 5, d5Inv t (d5Map t i) = i := by
  decide +kernel
lemma d5_inverse_right : ∀ t : Fin 10, ∀ i : Fin 5, d5Map t (d5Inv t i) = i := by
  decide +kernel

def d5Equiv (t : Fin 10) : Fin 5 ≃ Fin 5 where
  toFun := d5Map t
  invFun := d5Inv t
  left_inv := d5_inverse_left t
  right_inv := d5_inverse_right t

lemma d5_adjacency : ∀ t : Fin 10, ∀ i j : Fin 5,
    cycle5.Adj (d5Map t i) (d5Map t j) ↔ cycle5.Adj i j := by
  decide +kernel

def d5Iso (t : Fin 10) : cycle5 ≃g cycle5 where
  toEquiv := d5Equiv t
  map_rel_iff' := by
    intro i j
    exact d5_adjacency t i j

def reindexAllocation (a : Fin 5 → Fin 6) (t : Fin 10) : Fin 5 → Fin 6 :=
  fun i => a ((d5Equiv t).symm i)

/-- A finite arithmetic certificate over only 6^5 count vectors. -/
def AllocationCheck (n q : ℕ) (capacity : Fin 5 → ℕ)
    (allowed : Finset (Fin 5 → Fin 6)) : Prop :=
  ∀ a : Fin 5 → Fin 6, (∑ i, (a i).val) = n →
    (∀ i, (a i).val ≤ capacity i) →
    q ≤ n.choose 2 - ∑ i, (a i).val * (a (i+1)).val →
    ∃ t : Fin 10, reindexAllocation a t ∈ allowed

instance (n q : ℕ) (capacity : Fin 5 → ℕ) (allowed : Finset (Fin 5 → Fin 6)) :
    Decidable (AllocationCheck n q capacity allowed) := by
  unfold AllocationCheck
  infer_instance

lemma allocationCheck_sound (n q : ℕ) (capacity : Fin 5 → ℕ)
    (allowed : Finset (Fin 5 → Fin 6))
    (hcap : ∀ i, capacity i ≤ 5) (hc : AllocationCheck n q capacity allowed)
    (a : Fin 5 → ℕ) (hsum : (∑ i, a i) = n)
    (hsize : ∀ i, a i ≤ capacity i)
    (hedge : q ≤ (canonical cycle5 a).edgeFinset.card) :
    ∃ b ∈ allowed, Nonempty (canonical cycle5 a ≃g canonical cycle5 (fun i => (b i).val)) := by
  let af : Fin 5 → Fin 6 := fun i => ⟨a i, Nat.lt_succ_of_le ((hsize i).trans (hcap i))⟩
  have he : q ≤ n.choose 2 - ∑ i, a i * a (i+1) := by
    rwa [cycle5_canonical_edges, hsum] at hedge
  obtain ⟨t, ht⟩ := hc af hsum hsize he
  refine ⟨reindexAllocation af t, ht, ⟨allocationIso cycle5 a _ (d5Iso t) ?_⟩⟩
  intro i
  change a i = (af ((d5Equiv t).symm (d5Equiv t i))).val
  rw [Equiv.symm_apply_apply]


/-- Final transport into a native block-labeled allocation representative. -/
theorem normalize_to_allowed_flat {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (n q : ℕ) (hV : Fintype.card V = n)
    (color : W → Fin 5) (capacity : Fin 5 → ℕ)
    (allowed : Finset (Fin 5 → Fin 6))
    (hcapacity : ∀ i, fiberSize color i ≤ capacity i)
    (hcap : ∀ i, capacity i ≤ 5) (hc : AllocationCheck n q capacity allowed)
    (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≤ (cycle5.comap color)ᶜ.comap f) (hcard : q ≤ G.edgeFinset.card) :
    ∃ b ∈ allowed, ∃ e : V ≃ Fin (∑ i, (b i).val),
      G.map e.toEmbedding ≤ flatCanonical cycle5 (fun i => (b i).val) := by
  let a := fiberSize (color ∘ f)
  obtain ⟨b, hb, ⟨ab⟩⟩ := allocationCheck_sound n q capacity allowed hcap hc a
    ((sum_fiberSize _).trans hV)
    (fun i => (fiberSize_le color f i).trans (hcapacity i))
    (hcard.trans (normalized_edge_bound cycle5 color f G hG))
  let iso := ((placementIso cycle5 color f).trans ab).trans
    (flattenIso cycle5 (fun i => (b i).val))
  refine ⟨b, hb, iso.toEquiv, ?_⟩
  rw [map_le_iff_le_comap]
  intro v w h
  exact iso.map_rel_iff.mpr (hG h)

end Problem14.H3

namespace Problem14.H3
def capacities : Fin 3 → Fin 5 → ℕ := ![![4,4,4,4,3],![5,4,4,4,4],![5,5,5,4,4]]

def balancedColor {h : ℕ} (v : Fin h) : Fin 5 := ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩

def balancedHost (h : ℕ) : SimpleGraph (Fin h) := cycle5.comap balancedColor

instance (h : ℕ) : DecidableRel (balancedHost h).Adj := fun _ _ =>
  inferInstanceAs (Decidable (cycle5.Adj _ _))

lemma balancedHost_triangleFree (h : ℕ) : (balancedHost h).CliqueFree 3 := by
  have ht : ∀ i j k : Fin 5, cycle5.Adj i j → cycle5.Adj i k → ¬ cycle5.Adj j k := by
    decide +kernel
  intro S hS
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact ht _ _ _ hxy hxz hyz

lemma balanced_capacity : ∀ t : Fin 3, ∀ i : Fin 5,
    fiberSize (@balancedColor (2 * (t.val+10)-1)) i = capacities t i := by
  decide +kernel

def allocationLists : Fin 3 → Finset (Fin 5 → Fin 6) := ![{![0,2,4,0,4],![0,3,3,0,4],![0,4,1,1,4]},{![0,1,4,1,5],![0,2,4,0,5],![0,2,5,0,4],![0,3,2,1,5],![0,3,3,0,5],![0,3,4,0,4],![0,4,1,1,5]},{![0,1,5,1,5],![0,2,5,0,5],![0,3,4,0,5],![0,3,5,0,4],![0,4,0,4,4],![0,4,1,2,5],![0,4,2,1,5],![0,5,1,1,5]}]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allocationCheck12 : AllocationCheck 12 50 (capacities 2) (allocationLists 2) := by
  decide +kernel
end Problem14.H3

namespace Problem14.H3
open SimpleGraph Finset

/-- Keep the actual isomorphism of the whole induced base graph. This is
    needed when a child condition bounds the base's edge count. -/
theorem normalize_to_allowed_flat_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (n q : ℕ) (hV : Fintype.card V = n)
    (color : W → Fin 5) (capacity : Fin 5 → ℕ)
    (allowed : Finset (Fin 5 → Fin 6))
    (hcapacity : ∀ i, fiberSize color i ≤ capacity i)
    (hcap : ∀ i, capacity i ≤ 5) (hc : AllocationCheck n q capacity allowed)
    (f : V ↪ W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G ≤ (cycle5.comap color)ᶜ.comap f) (hcard : q ≤ G.edgeFinset.card) :
    ∃ b ∈ allowed, Nonempty
      (((cycle5.comap color)ᶜ.comap f) ≃g flatCanonical cycle5 (fun i => (b i).val)) := by
  let a := fiberSize (color ∘ f)
  obtain ⟨b, hb, ⟨ab⟩⟩ := allocationCheck_sound n q capacity allowed hcap hc a
    ((sum_fiberSize _).trans hV)
    (fun i => (fiberSize_le color f i).trans (hcapacity i))
    (hcard.trans (normalized_edge_bound cycle5 color f G hG))
  exact ⟨b, hb, ⟨((placementIso cycle5 color f).trans ab).trans
    (flattenIso cycle5 (fun i => (b i).val))⟩⟩

lemma edge_ncard_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  rw [← G.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact e.card_edgeFinset_eq

lemma edge_ncard_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

lemma edge_ncard_equiv_map {V U : Type*} [Fintype V] [Fintype U]
    [DecidableEq V] [DecidableEq U] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ U) : (G.map e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  rw [edge_ncard_eq_card, edge_ncard_eq_card]
  exact card_edgeFinset_map e.toEmbedding G

lemma map_placement {V U W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ≃ U) (f : V ↪ W) (hf : G ≤ H.comap f) :
    G.map e.toEmbedding ≤ H.comap (e.symm.toEmbedding.trans f) := by
  intro u v huv
  apply hf
  apply (SimpleGraph.map_adj_apply (f := e.toEmbedding)).mp
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using huv

lemma flatCanonical_ncard (a : Fin 5 → ℕ) :
    (flatCanonical cycle5 a).edgeSet.ncard =
      (∑ i, a i).choose 2 - ∑ i, a i * a (i+1) := by
  classical
  rw [← edge_ncard_iso _ _ (flattenIso cycle5 a)]
  rw [← (canonical cycle5 a).coe_edgeFinset, Set.ncard_coe_finset,
    cycle5_canonical_edges]

lemma mathlib_cycleGraph_eq : SimpleGraph.cycleGraph 5 = cycle5 := by
  have h : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j ↔ cycle5.Adj i j := by
    decide +kernel
  ext i j
  exact h i j

end Problem14.H3

namespace OneEdgeClique
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B G : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel G.Adj]

theorem nine_to_eight {s : Finset V} (hs : B.IsNClique 9 s)
    (hd : (B.edgeFinset \ G.edgeFinset).card ≤ 1) :
    ∃ t : Finset V, G.IsNClique 8 t := by
  classical
  by_cases hc : G.IsClique (s : Set V)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.card_eq]; decide)
    have hsG : G.IsNClique 9 s := ⟨hc, hs.card_eq⟩
    exact ⟨s.erase a, by simpa using hsG.erase_of_mem ha⟩
  · have hex : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hn
      apply hc
      intro a ha b hb hab
      by_contra hab'
      exact hn ⟨a,ha,b,hb,hab,hab'⟩
    obtain ⟨a,ha,b,hb,hab,habG⟩ := hex
    have hmissing : s(a,b) ∈ B.edgeFinset \ G.edgeFinset := by
      simpa only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        using And.intro (hs.isClique ha hb hab) habG
    refine ⟨s.erase a, ?_, ?_⟩
    · intro u hu v hv huv
      have hu' := Finset.mem_erase.mp hu
      have hv' := Finset.mem_erase.mp hv
      by_contra huvG
      have hm : s(u,v) ∈ B.edgeFinset \ G.edgeFinset := by
        simpa only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          using And.intro (hs.isClique hu'.2 hv'.2 huv) huvG
      have he := (Finset.card_le_one.mp hd) _ hm _ hmissing
      rcases Sym2.eq_iff.mp he with ⟨hua,_⟩ | ⟨_,hva⟩
      · exact hu'.1 hua
      · exact hv'.1 hva
    · rw [Finset.card_erase_of_mem ha, hs.card_eq]

theorem dense_fifty_of_fifty_one (hGB : G ≤ B) (hB : B.edgeFinset.card ≤ 51)
    (hG : 50 ≤ G.edgeFinset.card) {s : Finset V} (hs : B.IsNClique 9 s) :
    ∃ t : Finset V, G.IsNClique 8 t := by
  apply nine_to_eight B G hs
  rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hGB)]
  omega

theorem dense_fifty_of_fifty (hGB : G ≤ B) (hB : B.edgeFinset.card ≤ 50)
    (hG : 50 ≤ G.edgeFinset.card) {s : Finset V} (hs : B.IsNClique 8 s) :
    G.IsNClique 8 s := by
  have he : G.edgeFinset = B.edgeFinset :=
    Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hGB) (by omega)
  have hBG : B ≤ G := by
    intro u v huv
    have hm : s(u,v) ∈ B.edgeFinset := by simpa using huv
    rw [← he] at hm
    simpa using hm
  exact SimpleGraph.IsNClique.mono hBG hs

end OneEdgeClique

namespace OneEdgeClique
open SimpleGraph Finset
variable {W : Type*} [DecidableEq W] (H : SimpleGraph W)

theorem no_eight_of_pair_bound
    (bound : ∀ a c : Finset W, H.IsNClique 7 a → H.IsNClique 7 c →
      a ≠ c → (a ∩ c).card ≤ 3) : H.CliqueFree 8 := by
  intro s hs
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < s.card by rw [hs.card_eq]; decide)
  have hsa : H.IsNClique 7 (s.erase a) := by simpa using hs.erase_of_mem ha
  have hsb : H.IsNClique 7 (s.erase b) := by simpa using hs.erase_of_mem hb
  have hne : s.erase a ≠ s.erase b := by
    intro he
    have ham : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab,ha⟩
    rw [← he] at ham
    exact Finset.notMem_erase a s ham
  have hc := bound _ _ hsa hsb hne
  have hu : (s.erase a ∪ s.erase b).card ≤ 8 := by
    rw [← hs.card_eq]
    exact Finset.card_le_card (Finset.union_subset (Finset.erase_subset _ _) (Finset.erase_subset _ _))
  have hi := Finset.card_union_add_card_inter (s.erase a) (s.erase b)
  rw [hsa.card_eq, hsb.card_eq] at hi
  omega

theorem no_embedding_of_eight {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hH : H.CliqueFree 8) {s : Finset V} (hs : G.IsNClique 8 s) :
    ¬ ∃ f : V ↪ W, ∀ u v, G.Adj u v → H.Adj (f u) (f v) := by
  rintro ⟨f,hf⟩
  have hm : G.map f ≤ H := by
    rw [SimpleGraph.map_le_iff_le_comap]
    exact hf
  exact hH _ (SimpleGraph.IsNClique.mono hm hs.map)

end OneEdgeClique


namespace BoolCliqueCover
variable {V : Type*} [LinearOrder V]

/-- All clique branches must end in an accepted vertex list. The evaluator
uses only lists and Booleans; no finite-set union or proof data is built. -/
def check (adj : V → V → Bool) (accept : List V → Bool) :
    ℕ → List V → List V → Bool
  | 0, _, picked => accept picked
  | k + 1, candidates, picked =>
      candidates.all fun v =>
        check adj accept k
          (candidates.filter fun w => decide (v < w) && adj v w) (v :: picked)

/-- The Boolean adjacency may overapproximate the graph: only preservation
of actual edges is needed for the covering conclusion. -/
theorem complete (G : SimpleGraph V) (adj : V → V → Bool)
    (edges : ∀ v w, G.Adj v w → adj v w = true)
    (accept : List V → Bool) (k : ℕ) (candidates picked : List V)
    (s : Finset V) (checked : check adj accept k candidates picked = true)
    (sub : s ⊆ candidates.toFinset) (clique : G.IsNClique k s) :
    ∃ out : List V, accept out = true ∧ out.toFinset = s ∪ picked.toFinset := by
  induction k generalizing candidates picked s with
  | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp clique.card_eq
      subst s
      exact ⟨picked, checked, by simp⟩
  | succ k ih =>
      have hn : s.Nonempty := Finset.card_pos.mp (by
        rw [clique.card_eq]
        exact Nat.succ_pos k)
      let v := s.min' hn
      have hv : v ∈ s := Finset.min'_mem s hn
      have hvc : v ∈ candidates := List.mem_toFinset.mp (sub hv)
      have hc := (List.all_eq_true.mp checked) v hvc
      have hsub : s.erase v ⊆
          (candidates.filter fun w => decide (v < w) && adj v w).toFinset := by
        intro w hw
        have hws : w ∈ s := Finset.mem_of_mem_erase hw
        have hvw : v < w := Finset.min'_lt_of_mem_erase_min' s hn hw
        simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨List.mem_toFinset.mp (sub hws), hvw,
          edges v w (clique.isClique hv hws (ne_of_lt hvw))⟩
      have hclique : G.IsNClique k (s.erase v) := by
        simpa using clique.erase_of_mem hv
      obtain ⟨out, ha, hout⟩ := ih _ (v :: picked) (s.erase v) hc hsub hclique
      refine ⟨out, ha, ?_⟩
      rw [hout]
      ext w
      by_cases hw : w = v <;> simp [hw, hv]

end BoolCliqueCover

namespace HostOneCliques

def rows : Array Nat := #[7373824,984064,561328,1116272,2236684,4473356,585736,1140740,4478992,2242592,30723,558984,1115972,4458192,2229728,460869,6328458,5292562,3186978,7342150,921737,868881,729377]

def host : SimpleGraph (Fin 23) where
  Adj i j := i ≠ j ∧ (rows[i.val]!).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by intro i; simp⟩

instance hostDecidable : DecidableRel host.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (rows[i.val]!).testBit j.val = true))

abbrev target : SimpleGraph (Fin 23) := hostᶜ

def listedLists : List (List Nat) := [
  [18,17,16,11,6,2,0],
  [19,18,17,12,7,3,0],
  [19,18,16,14,9,4,0],
  [19,17,16,13,8,5,0],
  [22,21,20,11,6,2,1],
  [22,21,15,12,7,3,1],
  [22,20,15,14,9,4,1],
  [21,20,15,13,8,5,1],
  [20,16,10,9,8,6,2],
  [19,15,10,9,8,7,3],
  [22,18,10,9,7,6,4],
  [21,17,10,8,7,6,5]
]

def listedSets : Finset (Finset Nat) := (listedLists.map List.toFinset).toFinset

def rawAdj (v w : Nat) : Bool := !(rows[v]!).testBit w

def accept (picked : List Nat) : Bool := listedLists.contains picked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
def checked : BoolCliqueCover.check rawAdj accept 7 (List.range 23) [] = true := by
  decide +kernel


abbrev natTarget : SimpleGraph Nat := target.map Fin.valEmbedding

theorem edges (v w : Nat) (h : natTarget.Adj v w) : rawAdj v w = true := by
  obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj Fin.valEmbedding target v w).mp h
  have hh := (SimpleGraph.compl_adj host a b).mp hab
  have hn : (rows[a.val]!).testBit b.val ≠ true := fun he => hh.2 ⟨hh.1,he⟩
  unfold rawAdj
  change (!(rows[a.val]!).testBit b.val) = true
  cases hb : (rows[a.val]!).testBit b.val with
  | false => rfl
  | true => exact False.elim (hn hb)

theorem covering_nat {s : Finset (Fin 23)} (hs : target.IsNClique 7 s) :
    s.map Fin.valEmbedding ∈ listedSets := by
  have sub : s.map Fin.valEmbedding ⊆ (List.range 23).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    simp only [List.mem_toFinset, List.mem_range]
    exact a.isLt
  obtain ⟨out,ha,he⟩ := BoolCliqueCover.complete natTarget rawAdj edges accept 7
    (List.range 23) [] (s.map Fin.valEmbedding) checked sub hs.map
  have hm : out ∈ listedLists := List.mem_of_elem_eq_true ha
  have hmem : out.toFinset ∈ listedSets := by
    simp only [listedSets, List.mem_toFinset, List.mem_map]
    exact ⟨out,hm,rfl⟩
  have he' : out.toFinset = s.map Fin.valEmbedding := by simpa using he
  rw [← he']
  exact hmem

set_option maxRecDepth 100000 in
def pair_check : listedSets.filter (fun s =>
    (listedSets.filter (fun t => s ≠ t ∧ 3 < (s ∩ t).card)).card ≠ 0) = ∅ := by
  decide +kernel

theorem nat_pair_bound (s t : Finset Nat) (hs : s ∈ listedSets) (ht : t ∈ listedSets)
    (hne : s ≠ t) : (s ∩ t).card ≤ 3 := by
  by_contra hn
  have hlt : 3 < (s ∩ t).card := Nat.lt_of_not_ge hn
  have htbad : t ∈ listedSets.filter (fun t => s ≠ t ∧ 3 < (s ∩ t).card) :=
    Finset.mem_filter.mpr ⟨ht,hne,hlt⟩
  have hsbad : s ∈ listedSets.filter (fun s =>
      (listedSets.filter (fun t => s ≠ t ∧ 3 < (s ∩ t).card)).card ≠ 0) :=
    Finset.mem_filter.mpr ⟨hs,Nat.ne_of_gt (Finset.card_pos.mpr ⟨t,htbad⟩)⟩
  rw [pair_check] at hsbad
  exact Finset.notMem_empty s hsbad

theorem pair_bound (s t : Finset (Fin 23)) (hs : target.IsNClique 7 s)
    (ht : target.IsNClique 7 t) (hne : s ≠ t) : (s ∩ t).card ≤ 3 := by
  have hne' : s.map Fin.valEmbedding ≠ t.map Fin.valEmbedding :=
    fun h => hne (Finset.map_injective Fin.valEmbedding h)
  have hb := nat_pair_bound _ _ (covering_nat hs) (covering_nat ht) hne'
  simpa only [← Finset.map_inter, Finset.card_map] using hb


def rawHostAdj (v w : Nat) : Bool := (rows[v]!).testBit w

set_option maxRecDepth 100000 in
def checked_triangles :
    BoolCliqueCover.check rawHostAdj (fun _ => false) 3 (List.range 23) [] = true := by
  decide +kernel

theorem host_edges (v w : Nat) (h : (host.map Fin.valEmbedding).Adj v w) :
    rawHostAdj v w = true := by
  obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj Fin.valEmbedding host v w).mp h
  exact hab.2

theorem host_triangle_free : host.CliqueFree 3 := by
  intro s hs
  have sub : s.map Fin.valEmbedding ⊆ (List.range 23).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    simp only [List.mem_toFinset, List.mem_range]
    exact a.isLt
  obtain ⟨out,ha,_⟩ := BoolCliqueCover.complete (host.map Fin.valEmbedding)
    rawHostAdj host_edges (fun _ => false) 3 (List.range 23) []
    (s.map Fin.valEmbedding) checked_triangles sub hs.map
  cases ha

def finListed : Finset (Finset (Fin 23)) := {
  {0,2,6,11,16,17,18},
  {0,3,7,12,17,18,19},
  {0,4,9,14,16,18,19},
  {0,5,8,13,16,17,19},
  {1,2,6,11,20,21,22},
  {1,3,7,12,15,21,22},
  {1,4,9,14,15,20,22},
  {1,5,8,13,15,20,21},
  {2,6,8,9,10,16,20},
  {3,7,8,9,10,15,19},
  {4,6,7,9,10,18,22},
  {5,6,7,8,10,17,21}
}


set_option maxRecDepth 100000 in
def listed_maps : finListed.image (fun s => s.map Fin.valEmbedding) = listedSets := by
  decide +kernel

set_option maxRecDepth 100000 in
def listed_good : finListed.filter (fun s => ¬ target.IsNClique 7 s) = ∅ := by
  decide +kernel

theorem exact_family (s : Finset (Fin 23)) : target.IsNClique 7 s ↔ s ∈ finListed := by
  constructor
  · intro hs
    have hm : s.map Fin.valEmbedding ∈
        finListed.image (fun t => t.map Fin.valEmbedding) := by
      rw [listed_maps]
      exact covering_nat hs
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hm
    have hts : t = s := Finset.map_injective Fin.valEmbedding he
    exact hts ▸ ht
  · intro hs
    by_contra hn
    have hm : s ∈ finListed.filter (fun s => ¬ target.IsNClique 7 s) :=
      Finset.mem_filter.mpr ⟨hs,hn⟩
    rw [listed_good] at hm
    exact Finset.notMem_empty s hm

theorem clique_family_eq : target.cliqueFinset 7 = finListed := by
  ext s
  rw [SimpleGraph.mem_cliqueFinset_iff]
  exact exact_family s

theorem exactly_twelve : (target.cliqueFinset 7).card = 12 := by
  rw [clique_family_eq]
  decide +kernel

def publishedMask : Nat := 2604990120963626855770423989806180651804837013017909591156264197678773615451650572140994444569461144452289557158503675837906788885787083776

def publishedHost : SimpleGraph (Fin 23) where
  Adj i j := i ≠ j ∧ publishedMask.testBit ((min i j).val * 23 + (max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by
    simpa only [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by intro i; simp⟩

instance publishedDecidable : DecidableRel publishedHost.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧
    publishedMask.testBit ((min i j).val * 23 + (max i j).val) = true))

def host_eq_published : host = publishedHost := by
  have h : ∀ i j : Fin 23, host.Adj i j ↔ publishedHost.Adj i j := by decide +kernel
  ext i j
  exact h i j

theorem published_triangle_free : publishedHost.CliqueFree 3 := by
  rw [← host_eq_published]
  exact host_triangle_free

theorem published_pair_bound (s t : Finset (Fin 23))
    (hs : publishedHostᶜ.IsNClique 7 s) (ht : publishedHostᶜ.IsNClique 7 t)
    (hne : s ≠ t) : (s ∩ t).card ≤ 3 := by
  rw [← host_eq_published] at hs ht
  exact pair_bound s t hs ht hne

end HostOneCliques

namespace LowTwelveClique
open SimpleGraph Finset Problem14.H3

theorem published_no_eight : HostOneCliques.publishedHostᶜ.CliqueFree 8 :=
  OneEdgeClique.no_eight_of_pair_bound _ HostOneCliques.published_pair_bound

def base_A01515 : SimpleGraph (Fin 12) := flatCanonical cycle5 ![0,1,5,1,5]
instance : DecidableRel base_A01515.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,1,5,1,5])).symm i).1
    ((finSigmaFinEquiv (n := ![0,1,5,1,5])).symm j).1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A01515_card : base_A01515.edgeFinset.card = 51 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A01515_clique : base_A01515.IsNClique 9 {1,2,3,4,5,7,8,9,10} := by decide +kernel

theorem A01515_reject (G : SimpleGraph (Fin 12))
    (hGB : G ≤ base_A01515) (hG : 50 ≤ G.edgeSet.ncard) :
    ¬ ∃ f : Fin 12 ↪ Fin 23, ∀ u v, G.Adj u v →
      HostOneCliques.publishedHostᶜ.Adj (f u) (f v) := by
  classical
  have hG' : 50 ≤ G.edgeFinset.card := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at hG
  obtain ⟨s,hs⟩ := OneEdgeClique.dense_fifty_of_fifty_one base_A01515 G hGB
    (le_of_eq A01515_card) hG' A01515_clique
  exact OneEdgeClique.no_embedding_of_eight _ G published_no_eight hs

def base_A03504 : SimpleGraph (Fin 12) := flatCanonical cycle5 ![0,3,5,0,4]
instance : DecidableRel base_A03504.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,3,5,0,4])).symm i).1
    ((finSigmaFinEquiv (n := ![0,3,5,0,4])).symm j).1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A03504_card : base_A03504.edgeFinset.card = 51 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A03504_clique : base_A03504.IsNClique 9 {3,4,5,6,7,8,9,10,11} := by decide +kernel

theorem A03504_reject (G : SimpleGraph (Fin 12))
    (hGB : G ≤ base_A03504) (hG : 50 ≤ G.edgeSet.ncard) :
    ¬ ∃ f : Fin 12 ↪ Fin 23, ∀ u v, G.Adj u v →
      HostOneCliques.publishedHostᶜ.Adj (f u) (f v) := by
  classical
  have hG' : 50 ≤ G.edgeFinset.card := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at hG
  obtain ⟨s,hs⟩ := OneEdgeClique.dense_fifty_of_fifty_one base_A03504 G hGB
    (le_of_eq A03504_card) hG' A03504_clique
  exact OneEdgeClique.no_embedding_of_eight _ G published_no_eight hs

def base_A04044 : SimpleGraph (Fin 12) := flatCanonical cycle5 ![0,4,0,4,4]
instance : DecidableRel base_A04044.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,4,0,4,4])).symm i).1
    ((finSigmaFinEquiv (n := ![0,4,0,4,4])).symm j).1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A04044_card : base_A04044.edgeFinset.card = 50 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A04044_clique : base_A04044.IsNClique 8 {0,1,2,3,4,5,6,7} := by decide +kernel

theorem A04044_reject (G : SimpleGraph (Fin 12))
    (hGB : G ≤ base_A04044) (hG : 50 ≤ G.edgeSet.ncard) :
    ¬ ∃ f : Fin 12 ↪ Fin 23, ∀ u v, G.Adj u v →
      HostOneCliques.publishedHostᶜ.Adj (f u) (f v) := by
  classical
  have hG' : 50 ≤ G.edgeFinset.card := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at hG
  have hs := OneEdgeClique.dense_fifty_of_fifty base_A04044 G hGB
    (le_of_eq A04044_card) hG' A04044_clique
  exact OneEdgeClique.no_embedding_of_eight _ G published_no_eight hs

def base_A04125 : SimpleGraph (Fin 12) := flatCanonical cycle5 ![0,4,1,2,5]
instance : DecidableRel base_A04125.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,4,1,2,5])).symm i).1
    ((finSigmaFinEquiv (n := ![0,4,1,2,5])).symm j).1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A04125_card : base_A04125.edgeFinset.card = 50 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A04125_clique : base_A04125.IsNClique 8 {0,1,2,3,7,8,9,10} := by decide +kernel

theorem A04125_reject (G : SimpleGraph (Fin 12))
    (hGB : G ≤ base_A04125) (hG : 50 ≤ G.edgeSet.ncard) :
    ¬ ∃ f : Fin 12 ↪ Fin 23, ∀ u v, G.Adj u v →
      HostOneCliques.publishedHostᶜ.Adj (f u) (f v) := by
  classical
  have hG' : 50 ≤ G.edgeFinset.card := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at hG
  have hs := OneEdgeClique.dense_fifty_of_fifty base_A04125 G hGB
    (le_of_eq A04125_card) hG' A04125_clique
  exact OneEdgeClique.no_embedding_of_eight _ G published_no_eight hs

def base_A04215 : SimpleGraph (Fin 12) := flatCanonical cycle5 ![0,4,2,1,5]
instance : DecidableRel base_A04215.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,4,2,1,5])).symm i).1
    ((finSigmaFinEquiv (n := ![0,4,2,1,5])).symm j).1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A04215_card : base_A04215.edgeFinset.card = 51 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def A04215_clique : base_A04215.IsNClique 9 {0,1,2,3,7,8,9,10,11} := by decide +kernel

theorem A04215_reject (G : SimpleGraph (Fin 12))
    (hGB : G ≤ base_A04215) (hG : 50 ≤ G.edgeSet.ncard) :
    ¬ ∃ f : Fin 12 ↪ Fin 23, ∀ u v, G.Adj u v →
      HostOneCliques.publishedHostᶜ.Adj (f u) (f v) := by
  classical
  have hG' : 50 ≤ G.edgeFinset.card := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at hG
  obtain ⟨s,hs⟩ := OneEdgeClique.dense_fifty_of_fifty_one base_A04215 G hGB
    (le_of_eq A04215_card) hG' A04215_clique
  exact OneEdgeClique.no_embedding_of_eight _ G published_no_eight hs

end LowTwelveClique

namespace Problem14.H3
open SimpleGraph Finset

def CanonicalReject12 (a : Fin 5 → ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin (∑ i, a i)), G ≤ flatCanonical cycle5 a →
    50 ≤ G.edgeSet.ncard →
    ¬ ∃ f : Fin (∑ i, a i) ↪ Fin 23, ∀ u v, G.Adj u v →
      HostOneCliques.publishedHostᶜ.Adj (f u) (f v)

theorem low12_canonical (b : Fin 5 → Fin 6) (hb : b ∈ allocationLists 2) :
    (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard ≤ 51 →
      CanonicalReject12 (fun i => (b i).val) := by
  change b ∈ {![0,1,5,1,5], ![0,2,5,0,5], ![0,3,4,0,5], ![0,3,5,0,4],
    ![0,4,0,4,4], ![0,4,1,2,5], ![0,4,2,1,5], ![0,5,1,1,5]} at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv : (fun i : Fin 5 => ((![0,1,5,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,1,5,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact LowTwelveClique.A01515_reject
  · have hv : (fun i : Fin 5 => ((![0,2,5,0,5] : Fin 5 → Fin 6) i).val) =
        (![0,2,5,0,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ¬ ((∑ i : Fin 5, (![0,2,5,0,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,2,5,0,5] : Fin 5 → ℕ) i * (![0,2,5,0,5] : Fin 5 → ℕ) (i+1)) ≤ 51 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,3,4,0,5] : Fin 5 → Fin 6) i).val) =
        (![0,3,4,0,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ¬ ((∑ i : Fin 5, (![0,3,4,0,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,3,4,0,5] : Fin 5 → ℕ) i * (![0,3,4,0,5] : Fin 5 → ℕ) (i+1)) ≤ 51 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,3,5,0,4] : Fin 5 → Fin 6) i).val) =
        (![0,3,5,0,4] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact LowTwelveClique.A03504_reject
  · have hv : (fun i : Fin 5 => ((![0,4,0,4,4] : Fin 5 → Fin 6) i).val) =
        (![0,4,0,4,4] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact LowTwelveClique.A04044_reject
  · have hv : (fun i : Fin 5 => ((![0,4,1,2,5] : Fin 5 → Fin 6) i).val) =
        (![0,4,1,2,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact LowTwelveClique.A04125_reject
  · have hv : (fun i : Fin 5 => ((![0,4,2,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,4,2,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact LowTwelveClique.A04215_reject
  · have hv : (fun i : Fin 5 => ((![0,5,1,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,5,1,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ¬ ((∑ i : Fin 5, (![0,5,1,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,5,1,1,5] : Fin 5 → ℕ) i * (![0,5,1,1,5] : Fin 5 → ℕ) (i+1)) ≤ 51 := by
      decide +kernel
    exact False.elim (hn h)

/-- Low base density transfers through the full base isomorphism, rather
    than being inferred from a mere subgraph inclusion. -/
theorem low12_bound (G : SimpleGraph (Fin 12)) (f0 : Fin 12 ↪ Fin 23)
    (hG : G ≤ (balancedHost 23)ᶜ.comap f0)
    (hbase : ((balancedHost 23)ᶜ.comap f0).edgeSet.ncard ≤ 51)
    (hplace : ∃ f : Fin 12 ↪ Fin 23, G ≤ HostOneCliques.publishedHostᶜ.comap f) :
    G.edgeSet.ncard ≤ 49 := by
  classical
  by_contra hbad
  have h50 : 50 ≤ G.edgeSet.ncard := Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hbad)
  have hcard : 50 ≤ G.edgeFinset.card := by rwa [edge_ncard_eq_card] at h50
  have hcapacity : ∀ i, fiberSize (@balancedColor 23) i ≤ capacities 2 i := by
    intro i
    exact le_of_eq (balanced_capacity 2 i)
  have hcap : ∀ i, capacities 2 i ≤ 5 := by decide +kernel
  obtain ⟨b,hb,⟨iso⟩⟩ := normalize_to_allowed_flat_iso 12 50 (by simp)
    (@balancedColor 23) (capacities 2) (allocationLists 2) hcapacity hcap
    allocationCheck12 f0 G hG hcard
  let e := iso.toEquiv
  have he : G.map e.toEmbedding ≤ flatCanonical cycle5 (fun i => (b i).val) := by
    rw [map_le_iff_le_comap]
    intro u v huv
    exact iso.map_rel_iff.mpr (hG huv)
  have hbcard : (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard ≤ 51 := by
    rw [← edge_ncard_iso _ _ iso]
    exact hbase
  have hecard : 50 ≤ (G.map e.toEmbedding).edgeSet.ncard := by
    rw [edge_ncard_equiv_map]
    exact h50
  obtain ⟨f,hf⟩ := hplace
  apply low12_canonical b hb hbcard (G.map e.toEmbedding) he hecard
  refine ⟨e.symm.toEmbedding.trans f, ?_⟩
  intro u v huv
  exact map_placement G HostOneCliques.publishedHostᶜ e f hf huv

theorem low12_one_host :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  refine ⟨1, fun _ => HostOneCliques.publishedMask, ?_, ?_⟩
  · intro a
    exact HostOneCliques.published_triangle_free
  · intro f0 f B D hbase _
    have hb : B = (balancedHost 23)ᶜ.comap f0 := by
      dsimp only [B]
      rw [mathlib_cycleGraph_eq]
      rfl
    have hD : D ≤ (balancedHost 23)ᶜ.comap f0 := by
      rw [← hb]
      exact inf_le_left
    have hDhost : D ≤ HostOneCliques.publishedHostᶜ.comap (f 0) :=
      inf_le_right.trans (iInf_le _ 0)
    apply low12_bound D f0 hD
    · rwa [← hb]
    · exact ⟨f 0,hDhost⟩

end Problem14.H3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 :=
  Problem14.H3.low12_one_host