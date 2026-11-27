import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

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
def allocationCheck10 : AllocationCheck 10 34 (capacities 0) (allocationLists 0) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allocationCheck11 : AllocationCheck 11 42 (capacities 1) (allocationLists 1) := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allocationCheck12 : AllocationCheck 12 50 (capacities 2) (allocationLists 2) := by
  decide +kernel
end Problem14.H3
