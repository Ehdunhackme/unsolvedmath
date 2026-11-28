import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

-- Credit: @Ehdunhackme

-- allocation normalization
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

-- full-base isomorphism and edge-count transport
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

-- generic orbit, row and permutation semantics
/-! Generic coverage and transport for deletion-set orbit certificates.

The acting monoid is kept separate from the edge type: it can be the group
of color-preserving vertex permutations, with `act` its induced action on
unordered edges. Thus a certificate never needs arbitrary edge permutations.
No concrete finite enumeration is asserted in this file.
-/
namespace DeletionOrbit

variable {Edge : Type*} [DecidableEq Edge]
variable {G : Type*} [Monoid G]

def move (act : G →* Equiv.Perm Edge) (g : G) (s : Finset Edge) : Finset Edge :=
  s.map (act g).toEmbedding

omit [DecidableEq Edge] in
@[simp] theorem move_one (act : G →* Equiv.Perm Edge) (s : Finset Edge) :
    move act 1 s = s := by
  simp only [move, map_one]
  exact Finset.map_refl

omit [DecidableEq Edge] in
theorem move_mul (act : G →* Equiv.Perm Edge) (g h : G) (s : Finset Edge) :
    move act (g * h) s = move act g (move act h s) := by
  simp only [move, map_mul, Finset.map_map]
  rfl

@[simp] theorem move_insert (act : G →* Equiv.Perm Edge) (g : G)
    (e : Edge) (s : Finset Edge) :
    move act g (insert e s) = insert (act g e) (move act g s) := by
  simp [move]

omit [DecidableEq Edge] in
theorem move_subset (act : G →* Equiv.Perm Edge) (g : G)
    {s t : Finset Edge} (h : s ⊆ t) : move act g s ⊆ move act g t :=
  Finset.map_subset_map.mpr h

theorem move_sdiff (act : G →* Equiv.Perm Edge) (g : G) (s t : Finset Edge) :
    move act g (s \ t) = move act g s \ move act g t :=
  Finset.map_sdiff s t

/-- It is enough to check one new edge from each orbit of the stabilizer of
the current deletion set. For twin pruning, the first witness can be a
composition of swaps of twins and need not be stored in the certificate. -/
theorem extension_via_stabilizer (act : G →* Equiv.Perm Edge)
    (E r choices : Finset Edge) (Next : Finset Edge → Prop)
    (choose : ∀ e, e ∈ E → e ∉ r →
      ∃ e' ∈ choices, ∃ g, move act g r = r ∧ act g e = e')
    (checked : ∀ e' ∈ choices, ∃ h, Next (move act h (insert e' r))) :
    ∀ e, e ∈ E → e ∉ r → ∃ g, Next (move act g (insert e r)) := by
  intro e he hn
  obtain ⟨e', hc, g, hfix, heq⟩ := choose e he hn
  obtain ⟨h, hh⟩ := checked e' hc
  refine ⟨h * g, ?_⟩
  rw [move_mul, move_insert, hfix, heq]
  exact hh

/-- A certified extension step for every representative covers every deletion
set up to `K` edges. `Rep k s` can mean membership in an explicit finite layer.
The extension certificate only has to provide an admissible symmetry and
membership of its image in the next representative layer. -/
theorem coverage_up_to (act : G →* Equiv.Perm Edge) (E : Finset Edge)
    (Rep : ℕ → Finset Edge → Prop) (K : ℕ)
    (preserves : ∀ g, move act g E = E)
    (base : Rep 0 ∅)
    (step : ∀ k, k < K → ∀ r, Rep k r → r ⊆ E →
      ∀ e, e ∈ E → e ∉ r → ∃ g, Rep (k + 1) (move act g (insert e r))) :
    ∀ d : Finset Edge, d ⊆ E → d.card ≤ K →
      ∃ g, Rep d.card (move act g d) := by
  intro d
  induction d using Finset.induction_on with
  | empty =>
      intro _ _
      exact ⟨1, by simpa using base⟩
  | @insert e s he ih =>
      intro hd hcard
      have hs : s ⊆ E := fun x hx => hd (Finset.mem_insert_of_mem hx)
      have heE : e ∈ E := hd (Finset.mem_insert_self e s)
      have hk : s.card < K := Nat.lt_of_succ_le (by
        simpa only [Finset.card_insert_of_notMem he] using hcard)
      obtain ⟨g, hg⟩ := ih hs (Nat.le_of_lt hk)
      have hr : move act g s ⊆ E := by
        simpa only [preserves g] using move_subset act g hs
      have hge : act g e ∈ E := by
        have hm : act g e ∈ move act g E := by simpa [move] using heE
        simpa only [preserves g] using hm
      have hgn : act g e ∉ move act g s := by simpa [move] using he
      obtain ⟨h, hh⟩ := step s.card hk (move act g s) hg hr (act g e) hge hgn
      refine ⟨h * g, ?_⟩
      simpa only [Finset.card_insert_of_notMem he, move_mul, move_insert,
        map_mul, Equiv.Perm.mul_apply] using hh

/-- If a property of the remaining graph transports back along the admissible
symmetries, checking the representatives proves it for every deletion set of
the requested cardinality. The base edge set is preserved explicitly. -/
theorem property_of_representatives (act : G →* Equiv.Perm Edge)
    (E : Finset Edge) (Rep : ℕ → Finset Edge → Prop) (K k : ℕ)
    (preserves : ∀ g, move act g E = E)
    (base : Rep 0 ∅)
    (step : ∀ j, j < K → ∀ r, Rep j r → r ⊆ E →
      ∀ e, e ∈ E → e ∉ r → ∃ g, Rep (j + 1) (move act g (insert e r)))
    (P : Finset Edge → Prop)
    (transport : ∀ g s, P (move act g s) → P s)
    (checked : ∀ r, Rep k r → P (E \ r))
    (hk : k ≤ K) :
    ∀ d : Finset Edge, d ⊆ E → d.card = k → P (E \ d) := by
  intro d hd hcard
  obtain ⟨g, hg⟩ := coverage_up_to act E Rep K preserves base step d hd
    (by simpa only [hcard] using hk)
  apply transport g (E \ d)
  rw [move_sdiff, preserves]
  apply checked
  simpa only [hcard] using hg


end DeletionOrbit


/-! A bare-list certificate interface for edge-deletion orbit coverage.
The decoder, target lookup and witness selector are deliberately arbitrary:
only their checked outputs matter. No concrete enumeration is asserted. -/
namespace ListEncodedOrbit

variable {Edge : Type*} [DecidableEq Edge]

/-- Interpret a short list of edge indices. Repetitions are harmless. -/
def represented (edge : Nat → Edge) (xs : List Nat) : Finset Edge :=
  (xs.map edge).toFinset

@[simp] theorem mem_represented (edge : Nat → Edge) (xs : List Nat) (e : Edge) :
    e ∈ represented edge xs ↔ ∃ i ∈ xs, edge i = e := by
  simp [represented]

@[simp] theorem represented_nil (edge : Nat → Edge) : represented edge [] = ∅ := by
  simp [represented]

@[simp] theorem represented_cons (edge : Nat → Edge) (i : Nat) (xs : List Nat) :
    represented edge (i :: xs) = insert (edge i) (represented edge xs) := by
  simp [represented]

/-- Equality of small sets without sorting or a proof-bearing finite set. -/
def sameSet (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

theorem sameSet_sound {xs ys : List Nat} (h : sameSet xs ys = true) :
    ∀ i, i ∈ xs ↔ i ∈ ys := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true] at h
  intro i
  constructor
  · intro hi
    simpa using h.1 i hi
  · intro hi
    simpa using h.2 i hi

theorem represented_eq_of_sameSet (edge : Nat → Edge) {xs ys : List Nat}
    (h : sameSet xs ys = true) : represented edge xs = represented edge ys := by
  ext e
  simp only [mem_represented]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, (sameSet_sound h i).mp hi, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, (sameSet_sound h i).mpr hi, he⟩

def valid (m : Nat) (xs : List Nat) : Bool := xs.all (fun i => decide (i < m))

theorem valid_iff (m : Nat) (xs : List Nat) :
    valid m xs = true ↔ ∀ i ∈ xs, i < m := by
  simp [valid, List.all_eq_true]

theorem represented_map (edge : Nat → Edge) (p : Equiv.Perm Edge)
    (a : Nat → Nat) (xs : List Nat)
    (h : ∀ i ∈ xs, edge (a i) = p (edge i)) :
    represented edge (xs.map a) = (represented edge xs).map p.toEmbedding := by
  ext e
  simp only [mem_represented, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, ⟨i, hi, rfl⟩, he⟩
    exact ⟨edge i, ⟨i, hi, rfl⟩, (h i hi).symm.trans he⟩
  · rintro ⟨x, ⟨i, hi, rfl⟩, he⟩
    exact ⟨a i, ⟨i, hi, rfl⟩, (h i hi).trans he⟩

/-- Generators act in list order: the head acts first. -/
def runWord (actions : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | [], xs => xs
  | g :: gs, xs => runWord actions gs (xs.map (actions g))

variable {G : Type*} [Monoid G]

def wordValue (generators : Nat → G) : List Nat → G
  | [] => 1
  | g :: gs => wordValue generators gs * generators g

/-- The semantic part is separate from the numerical checker. -/
theorem runWord_sound (act : G →* Equiv.Perm Edge) (edge : Nat → Edge)
    (generators : Nat → G) (actions : Nat → Nat → Nat) (m c : Nat)
    (action_sound : ∀ g, g < c → ∀ i, i < m →
      edge (actions g i) = act (generators g) (edge i))
    (action_closed : ∀ g, g < c → ∀ i, i < m → actions g i < m)
    (word xs : List Nat) (hw : valid c word = true) (hx : valid m xs = true) :
    represented edge (runWord actions word xs) =
      (represented edge xs).map (act (wordValue generators word)).toEmbedding := by
  induction word generalizing xs with
  | nil =>
      simp only [runWord, wordValue, map_one]
      exact Finset.map_refl.symm
  | cons g gs ih =>
    have hg : g < c := (valid_iff c (g :: gs)).mp hw g (by simp)
    have hgs : valid c gs = true := (valid_iff c gs).mpr (by
      intro i hi
      exact (valid_iff c (g :: gs)).mp hw i (by simp [hi]))
    have hnext : valid m (xs.map (actions g)) = true := (valid_iff _ _).mpr (by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact action_closed g hg i ((valid_iff _ _).mp hx i hi))
    rw [runWord, ih _ hgs hnext]
    rw [represented_map edge (act (generators g)) (actions g) xs (by
      intro i hi
      exact action_sound g hg i ((valid_iff _ _).mp hx i hi))]
    simp only [wordValue, map_mul, Finset.map_map]
    rfl

/-- Each lookup returns a generator word and an index of the next layer. -/
def checkParent (m c : Nat) (actions : Nat → Nat → Nat)
    (parent : List Nat) (nextCount : Nat) (next : Nat → List Nat)
    (witness : Nat → List Nat × Nat) : Bool :=
  valid m parent && (List.range m).all (fun i =>
    parent.contains i ||
      let w := witness i
      valid c w.1 && decide (w.2 < nextCount) &&
        sameSet (runWord actions w.1 (i :: parent)) (next w.2))

theorem checkParent_sound (act : G →* Equiv.Perm Edge) (edge : Nat → Edge)
    (generators : Nat → G) (actions : Nat → Nat → Nat) (m c : Nat)
    (action_sound : ∀ g, g < c → ∀ i, i < m →
      edge (actions g i) = act (generators g) (edge i))
    (action_closed : ∀ g, g < c → ∀ i, i < m → actions g i < m)
    (parent : List Nat) (nextCount : Nat) (next : Nat → List Nat)
    (witness : Nat → List Nat × Nat)
    (hc : checkParent m c actions parent nextCount next witness = true) :
    ∀ i, i < m → edge i ∉ represented edge parent →
      ∃ g j, j < nextCount ∧
        represented edge (next j) =
          (insert (edge i) (represented edge parent)).map (act g).toEmbedding := by
  simp only [checkParent, Bool.and_eq_true, List.all_eq_true] at hc
  intro i hi hn
  have hni : i ∉ parent := by
    intro h
    exact hn (mem_represented edge parent (edge i) |>.mpr ⟨i, h, rfl⟩)
  have step := hc.2 i (List.mem_range.mpr hi)
  simp [hni, Bool.and_eq_true] at step
  refine ⟨wordValue generators (witness i).1, (witness i).2, step.1.2, ?_⟩
  rw [← represented_cons]
  rw [← runWord_sound act edge generators actions m c action_sound action_closed
    (witness i).1 (i :: parent) step.1.1 ((valid_iff _ _).mpr (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact (valid_iff _ _).mp hc.1 j hj))]
  exact (represented_eq_of_sameSet edge step.2).symm

end ListEncodedOrbit



namespace ListEncodedOrbit
variable {Edge : Type*} [DecidableEq Edge] {G : Type*} [Monoid G]

/-- A layer is accessed lazily so packed blocks need not be expanded globally. -/
def checkLayer (m c : Nat) (actions : Nat → Nat → Nat)
    (count : Nat → Nat) (layer : Nat → Nat → List Nat)
    (witness : Nat → Nat → Nat → List Nat × Nat) (k : Nat) : Bool :=
  (List.range (count k)).all fun r =>
    checkParent m c actions (layer k r) (count (k+1)) (layer (k+1)) (witness k r)

def checkCoverage (m c K : Nat) (actions : Nat → Nat → Nat)
    (count : Nat → Nat) (layer : Nat → Nat → List Nat)
    (witness : Nat → Nat → Nat → List Nat × Nat) : Bool :=
  decide (0 < count 0) && sameSet (layer 0 0) [] &&
    (List.range K).all (checkLayer m c actions count layer witness)

/-- Packed target lookup is trusted only after the resulting list is checked.
No statement about sorting, ranking or unranking is assumed here. -/
theorem checked_coverage (act : G →* Equiv.Perm Edge) (edge : Nat → Edge)
    (generators : Nat → G) (actions : Nat → Nat → Nat) (m c K : Nat)
    (action_sound : ∀ g, g < c → ∀ i, i < m →
      edge (actions g i) = act (generators g) (edge i))
    (action_closed : ∀ g, g < c → ∀ i, i < m → actions g i < m)
    (preserves : ∀ g, DeletionOrbit.move act g (represented edge (List.range m)) =
      represented edge (List.range m))
    (count : Nat → Nat) (layer : Nat → Nat → List Nat)
    (witness : Nat → Nat → Nat → List Nat × Nat)
    (hc : checkCoverage m c K actions count layer witness = true) :
    ∀ d : Finset Edge, d ⊆ represented edge (List.range m) → d.card ≤ K →
      ∃ g j, j < count d.card ∧
        represented edge (layer d.card j) = DeletionOrbit.move act g d := by
  simp only [checkCoverage, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hc
  let Rep : Nat → Finset Edge → Prop :=
    fun k s => ∃ j, j < count k ∧ represented edge (layer k j) = s
  have hb : Rep 0 ∅ := ⟨0, hc.1.1,
    (represented_eq_of_sameSet edge hc.1.2).trans (represented_nil edge)⟩
  have hs : ∀ k, k < K → ∀ r, Rep k r →
      r ⊆ represented edge (List.range m) →
      ∀ e, e ∈ represented edge (List.range m) → e ∉ r →
      ∃ g, Rep (k+1) (DeletionOrbit.move act g (insert e r)) := by
    intro k hk r hr _ e he hn
    obtain ⟨j, hj, rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := (mem_represented edge (List.range m) e).mp he
    have hL := hc.2 k (List.mem_range.mpr hk)
    have hP := List.all_eq_true.mp hL j (List.mem_range.mpr hj)
    obtain ⟨g, t, ht, hm⟩ := checkParent_sound act edge generators actions m c
      action_sound action_closed (layer k j) (count (k+1)) (layer (k+1))
      (witness k j) hP i (List.mem_range.mp hi) hn
    exact ⟨g, t, ht, hm⟩
  intro d hd hk
  exact DeletionOrbit.coverage_up_to act (represented edge (List.range m)) Rep K
    preserves hb hs d hd hk

end ListEncodedOrbit





namespace NumericPermutations

def check (n : Nat) (values : Nat → Nat) : Bool :=
  (List.range n).all fun i => decide (values i < n) &&
    (List.range i).all (fun j => values i != values j)

theorem checked_bound {n : Nat} {values : Nat → Nat} (hc : check n values = true)
    {i : Nat} (hi : i < n) : values i < n := by
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

def asFin {n : Nat} (hn : 0 < n) (values : Nat → Nat) (i : Fin n) : Fin n :=
  ⟨values i.val % n, Nat.mod_lt _ hn⟩

theorem checked_val {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) (i : Fin n) :
    (asFin hn values i).val = values i.val :=
  Nat.mod_eq_of_lt (checked_bound hc i.isLt)

theorem checked_injective {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) : Function.Injective (asFin hn values) := by
  intro i j heq
  have hv : values i.val = values j.val := by
    simpa only [checked_val hn values hc] using congrArg Fin.val heq
  have ne : ∀ a b : Nat, a < n → b < a → values a ≠ values b := by
    intro a b ha hb
    have h := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
    have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 b (List.mem_range.mpr hb)
    simpa using hh
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · exact False.elim (ne j.val i.val j.isLt hlt hv.symm)
  · exact Fin.ext he
  · exact False.elim (ne i.val j.val i.isLt hgt hv)

noncomputable def toPerm {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (asFin hn values) (checked_injective hn values hc).bijective_of_finite

theorem toPerm_val {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) (i : Fin n) :
    (toPerm hn values hc i).val = values i.val := checked_val hn values hc i

/-- Vertex permutations induce actual permutations of unordered edges. -/
def sym2Perm {V : Type*} (p : Equiv.Perm V) : Equiv.Perm (Sym2 V) where
  toFun := Sym2.map p
  invFun := Sym2.map p.symm
  left_inv := by
    intro x
    rw [Sym2.map_map]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    exact congrFun Sym2.map_id' x
  right_inv := by
    intro x
    rw [Sym2.map_map]
    simp only [Function.comp_def, Equiv.apply_symm_apply]
    exact congrFun Sym2.map_id' x

def sym2Action (V : Type*) : Equiv.Perm V →* Equiv.Perm (Sym2 V) where
  toFun := sym2Perm
  map_one' := by
    apply Equiv.ext
    intro x
    exact congrFun Sym2.map_id' x
  map_mul' p q := by
    apply Equiv.ext
    intro x
    exact (Sym2.map_map (g := p) (f := q) x).symm

def normPair (a b : Nat) : Nat × Nat := (min a b, max a b)

theorem normPair_sym2 (a b : Nat) :
    s((normPair a b).1, (normPair a b).2) = (s(a,b) : Sym2 Nat) := by
  rcases le_total a b with h | h
  · simp [normPair, min_eq_left h, max_eq_right h]
  · simpa [normPair, min_eq_right h, max_eq_left h] using (Sym2.eq_swap (a := b) (b := a))

theorem normPair_sound {a b c d : Nat} (h : normPair a b = normPair c d) :
    (s(a,b) : Sym2 Nat) = s(c,d) := by
  rw [← normPair_sym2 a b, h, normPair_sym2 c d]

end NumericPermutations

namespace DeletionOrbit
variable {Edge : Type*} [DecidableEq Edge] {G : Type*} [Monoid G]

/-- Restrict to symmetries of the fixed allowed edge set. Only a monoid is
needed; inverses and color-specific automorphism theory are unnecessary. -/
def preserving (act : G →* Equiv.Perm Edge) (E : Finset Edge) : Submonoid G where
  carrier := {g | move act g E = E}
  one_mem' := move_one act E
  mul_mem' := by
    intro a b ha hb
    change move act (a*b) E = E
    rw [move_mul, hb, ha]

def preservingAction (act : G →* Equiv.Perm Edge) (E : Finset Edge) :
    preserving act E →* Equiv.Perm Edge := act.comp (preserving act E).subtype

theorem preservingAction_preserves (act : G →* Equiv.Perm Edge) (E : Finset Edge)
    (g : preserving act E) : move (preservingAction act E) g E = E := g.property

end DeletionOrbit

namespace NumericPermutations

def rawFin {n : Nat} (hn : 0 < n) (i : Nat) : Fin n := ⟨i % n, Nat.mod_lt _ hn⟩

def rawEdge {n : Nat} (hn : 0 < n) (pairs : Nat → Nat × Nat) (i : Nat) : Sym2 (Fin n) :=
  s(rawFin hn (pairs i).1, rawFin hn (pairs i).2)

def checkEdgeBounds (n m : Nat) (pairs : Nat → Nat × Nat) : Bool :=
  (List.range m).all fun i => decide ((pairs i).1 < n) && decide ((pairs i).2 < n)

def checkAction (m : Nat) (pairs : Nat → Nat × Nat)
    (values action : Nat → Nat) : Bool :=
  (List.range m).all fun i => decide (action i < m) &&
    (normPair (values (pairs i).1) (values (pairs i).2) ==
      normPair (pairs (action i)).1 (pairs (action i)).2)

def checkGenerators (n m c : Nat) (pairs : Nat → Nat × Nat)
    (values : Nat → Nat → Nat) (actions : Nat → Nat → Nat) : Bool :=
  checkEdgeBounds n m pairs && (List.range c).all fun g =>
    check n (values g) && checkAction m pairs (values g) (actions g)

theorem toPerm_rawFin {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) {i : Nat} (hi : i < n) :
    toPerm hn values hc (rawFin hn i) = rawFin hn (values i) := by
  apply Fin.ext
  rw [toPerm_val]
  change values (i % n) = values i % n
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (checked_bound hc hi)]

theorem checked_action {n m : Nat} (hn : 0 < n) (pairs : Nat → Nat × Nat)
    (values action : Nat → Nat) (hp : check n values = true)
    (hb : checkEdgeBounds n m pairs = true)
    (ha : checkAction m pairs values action = true) :
    ∀ i, i < m → action i < m ∧
      rawEdge hn pairs (action i) = sym2Perm (toPerm hn values hp) (rawEdge hn pairs i) := by
  intro i hi
  have bound := List.all_eq_true.mp hb i (List.mem_range.mpr hi)
  have h := List.all_eq_true.mp ha i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bound h
  refine ⟨h.1, ?_⟩
  have eq := congrArg (Sym2.map (rawFin hn)) (normPair_sound h.2).symm
  change s(rawFin hn (pairs (action i)).1, rawFin hn (pairs (action i)).2) =
    s(toPerm hn values hp (rawFin hn (pairs i).1),
      toPerm hn values hp (rawFin hn (pairs i).2))
  rw [toPerm_rawFin hn values hp bound.1, toPerm_rawFin hn values hp bound.2]
  exact eq

end NumericPermutations

namespace ListEncodedOrbit
variable {Edge : Type*} [DecidableEq Edge]

theorem preserves_of_index_action (edge : Nat → Edge) (p : Equiv.Perm Edge)
    (m : Nat) (action : Nat → Nat)
    (closed : ∀ i, i < m → action i < m)
    (sound : ∀ i, i < m → edge (action i) = p (edge i)) :
    (represented edge (List.range m)).map p.toEmbedding = represented edge (List.range m) := by
  apply Finset.map_eq_of_subset
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨i, hi, rfl⟩ := (mem_represented edge (List.range m) x).mp hx
  apply (mem_represented edge (List.range m) (p (edge i))).mpr
  exact ⟨action i, List.mem_range.mpr (closed i (List.mem_range.mp hi)),
    sound i (List.mem_range.mp hi)⟩
end ListEncodedOrbit

namespace NumericPermutations

/-- Soundness of the complete raw-index orbit checker for a genuine vertex
permutation action. The only trusted inputs are proved Boolean equalities. -/
theorem checked_vertex_orbit_coverage
    (n m c K : Nat) (hn : 0 < n) (pairs : Nat → Nat × Nat)
    (values actions : Nat → Nat → Nat)
    (count : Nat → Nat) (layer : Nat → Nat → List Nat)
    (witness : Nat → Nat → Nat → List Nat × Nat)
    (hg : checkGenerators n m c pairs values actions = true)
    (hc : ListEncodedOrbit.checkCoverage m c K actions count layer witness = true) :
    ∀ d : Finset (Sym2 (Fin n)),
      d ⊆ ListEncodedOrbit.represented (rawEdge hn pairs) (List.range m) →
      d.card ≤ K →
      ∃ (p : Equiv.Perm (Fin n)) (j : Nat),
        (ListEncodedOrbit.represented (rawEdge hn pairs) (List.range m)).map
          (sym2Perm p).toEmbedding =
            ListEncodedOrbit.represented (rawEdge hn pairs) (List.range m) ∧
        j < count d.card ∧
        ListEncodedOrbit.represented (rawEdge hn pairs) (layer d.card j) =
          d.map (sym2Perm p).toEmbedding := by
  classical
  let edge := rawEdge hn pairs
  let E := ListEncodedOrbit.represented edge (List.range m)
  let A := sym2Action (Fin n)
  let T := DeletionOrbit.preserving A E
  let act := DeletionOrbit.preservingAction A E
  have bounds : checkEdgeBounds n m pairs = true := (Bool.and_eq_true_iff.mp hg).1
  have specs : ∀ g, g < c → ∃ p : Equiv.Perm (Fin n),
      ∀ i, i < m → actions g i < m ∧
        edge (actions g i) = sym2Perm p (edge i) := by
    intro g hgc
    have hg' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg).2 g (List.mem_range.mpr hgc)
    exact ⟨toPerm hn (values g) (Bool.and_eq_true_iff.mp hg').1,
      checked_action hn pairs (values g) (actions g) (Bool.and_eq_true_iff.mp hg').1
        bounds (Bool.and_eq_true_iff.mp hg').2⟩
  have existsGenerators : ∀ g, ∃ p : T, ∀ i, g < c → i < m →
      actions g i < m ∧ edge (actions g i) = act p (edge i) := by
    intro g
    by_cases hgc : g < c
    · obtain ⟨p, hp⟩ := specs g hgc
      have hpres : DeletionOrbit.move A p E = E :=
        ListEncodedOrbit.preserves_of_index_action edge (sym2Perm p) m (actions g)
          (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2)
      exact ⟨⟨p, hpres⟩, fun i _ hi => hp i hi⟩
    · exact ⟨1, fun _ h _ => False.elim (hgc h)⟩
  let generators : Nat → T := fun g => Classical.choose (existsGenerators g)
  have hgenerators : ∀ g i, g < c → i < m →
      actions g i < m ∧ edge (actions g i) = act (generators g) (edge i) :=
    fun g => Classical.choose_spec (existsGenerators g)
  intro d hd hk
  obtain ⟨g, j, hj, he⟩ := ListEncodedOrbit.checked_coverage act edge generators actions
    m c K (fun g hg i hi => (hgenerators g i hg hi).2)
    (fun g hg i hi => (hgenerators g i hg hi).1)
    (DeletionOrbit.preservingAction_preserves A E) count layer witness hc d hd hk
  exact ⟨g.val, j, g.property, hj, he⟩

end NumericPermutations

namespace DeletionRows

/-- A union of vertex bits; repeated indices have no effect. -/
def bitSet : List Nat → Nat
  | [] => 0
  | i :: xs => (2^i) ||| bitSet xs

theorem testBit_bitSet (xs : List Nat) (v : Nat) :
    (bitSet xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [bitSet]
  | cons i xs ih =>
      rw [bitSet, Nat.testBit_or, Nat.testBit_two_pow]
      rw [Bool.or_eq_true_iff, decide_eq_true_eq, ih, List.mem_cons]
      exact or_congr eq_comm Iff.rfl

/-- Neighbors generated by an unordered raw edge list. -/
def neighborList (pairs : Nat → Nat × Nat) (indices : List Nat) (v : Nat) : List Nat :=
  indices.flatMap fun i =>
    (if (pairs i).1 = v then [(pairs i).2] else []) ++
    (if (pairs i).2 = v then [(pairs i).1] else [])

def row (pairs : Nat → Nat × Nat) (indices : List Nat) (v : Nat) : Nat :=
  bitSet (neighborList pairs indices v)

theorem row_iff (pairs : Nat → Nat × Nat) (indices : List Nat) (u v : Nat) :
    (row pairs indices u).testBit v = true ↔
      ∃ i ∈ indices, ((pairs i).1 = u ∧ (pairs i).2 = v) ∨
        ((pairs i).1 = v ∧ (pairs i).2 = u) := by
  simp only [row, testBit_bitSet, neighborList, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rcases h with h | h
    · by_cases hu : (pairs i).1 = u
      · exact Or.inl ⟨hu, by simpa [hu, eq_comm] using h⟩
      · simp [hu] at h
    · by_cases hu : (pairs i).2 = u
      · exact Or.inr ⟨by simpa [hu, eq_comm] using h, hu⟩
      · simp [hu] at h
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rcases h with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · exact Or.inl (by simp [hu,hv])
    · exact Or.inr (by simp [hu,hv])

/-- Cutting an arbitrary deletion row out of the base row is duplicate-safe. -/
def remaining (n : Nat) (base deleted : Nat → Nat) (u : Nat) : Nat :=
  base u &&& ((2^n-1) ^^^ deleted u)

theorem remaining_iff (n : Nat) (base deleted : Nat → Nat) (u v : Nat) (hv : v < n) :
    (remaining n base deleted u).testBit v = true ↔
      (base u).testBit v = true ∧ (deleted u).testBit v = false := by
  simp [remaining, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hv]

end DeletionRows


namespace NumericPermutations

theorem rawFin_eq {n : Nat} (hn : 0 < n) {i : Nat} (hi : i < n) (v : Fin n) :
    rawFin hn i = v ↔ i = v.val := by
  rw [Fin.ext_iff]
  simp only [rawFin, Nat.mod_eq_of_lt hi]

theorem rawEdge_membership_row {n : Nat} (hn : 0 < n)
    (pairs : Nat → Nat × Nat) (indices : List Nat)
    (bound : ∀ i ∈ indices, (pairs i).1 < n ∧ (pairs i).2 < n)
    (u v : Fin n) :
    s(u,v) ∈ ListEncodedOrbit.represented (rawEdge hn pairs) indices ↔
      (DeletionRows.row pairs indices u.val).testBit v.val = true := by
  rw [ListEncodedOrbit.mem_represented, DeletionRows.row_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨i, hi, ?_⟩
    simpa only [rawEdge, Sym2.eq_iff, rawFin_eq hn (bound i hi).1,
      rawFin_eq hn (bound i hi).2] using he
  · rintro ⟨i, hi, he⟩
    refine ⟨i, hi, ?_⟩
    simpa only [rawEdge, Sym2.eq_iff, rawFin_eq hn (bound i hi).1,
      rawFin_eq hn (bound i hi).2] using he

/-- Exact row interpretation of a base graph with the decoded deletion set
removed. Distinctness of every base edge supplies looplessness. -/
theorem deleted_graph_row {n : Nat} (hn : 0 < n)
    (pairs : Nat → Nat × Nat) (base deleted : List Nat)
    (base_bound : ∀ i ∈ base, (pairs i).1 < n ∧ (pairs i).2 < n)
    (deleted_bound : ∀ i ∈ deleted, (pairs i).1 < n ∧ (pairs i).2 < n)
    (no_loop : ∀ i ∈ base, (pairs i).1 ≠ (pairs i).2)
    (u v : Fin n) :
    (SimpleGraph.fromEdgeSet
      ((ListEncodedOrbit.represented (rawEdge hn pairs) base \
        ListEncodedOrbit.represented (rawEdge hn pairs) deleted : Finset (Sym2 (Fin n))) :
          Set (Sym2 (Fin n)))).Adj u v ↔
      (DeletionRows.remaining n (DeletionRows.row pairs base)
        (DeletionRows.row pairs deleted) u.val).testBit v.val = true := by
  rw [SimpleGraph.fromEdgeSet_adj, DeletionRows.remaining_iff _ _ _ _ _ v.isLt]
  simp only [Finset.mem_coe, Finset.mem_sdiff]
  rw [rawEdge_membership_row hn pairs base base_bound,
    rawEdge_membership_row hn pairs deleted deleted_bound]
  have hne : (DeletionRows.row pairs base u.val).testBit v.val = true → u ≠ v := by
    intro h he
    obtain ⟨i, hi, hpair⟩ := (DeletionRows.row_iff pairs base u.val v.val).mp h
    have hv : u.val = v.val := congrArg Fin.val he
    rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact no_loop i hi (ha.trans (hv.trans hb.symm))
    · exact no_loop i hi (ha.trans (hv.symm.trans hb.symm))
  cases hb : (DeletionRows.row pairs base u.val).testBit v.val <;>
    cases hd : (DeletionRows.row pairs deleted u.val).testBit v.val <;> simp_all

end NumericPermutations

/-! Evaluation helpers adapted from agent12's domain materializer. These are
identities; they merely force Nat values before invoking a continuation. -/
namespace CheckedBlocks

/-- Numerically check one fixed-size block, ignoring indices past the end. -/
def block (f : Nat → Bool) (total width b : Nat) : Bool :=
  (List.range width).all fun j =>
    let i := b*width+j
    if i < total then f i else true

/-- Separately checked blocks combine without rerunning their computations. -/
theorem all_of_blocks (f : Nat → Bool) (total width blocks : Nat)
    (hw : 0 < width) (cover : total ≤ blocks*width)
    (hc : ∀ b, b < blocks → block f total width b = true) :
    (List.range total).all f = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  have hb : i / width < blocks :=
    (Nat.div_lt_iff_lt_mul hw).mpr (lt_of_lt_of_le hi' cover)
  have hj : i % width < width := Nat.mod_lt i hw
  have h := List.all_eq_true.mp (hc (i/width) hb) (i%width) (List.mem_range.mpr hj)
  have he : i/width*width+i%width = i := Nat.div_add_mod' i width
  simpa only [he, if_pos hi'] using h

end CheckedBlocks



namespace NumericPermutations

theorem checked_edge_bounds {n m : Nat} {pairs : Nat → Nat × Nat}
    (hc : checkEdgeBounds n m pairs = true) {i : Nat} (hi : i < m) :
    (pairs i).1 < n ∧ (pairs i).2 < n := by
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h


end NumericPermutations

namespace NumericPermutations

def checkNoLoops (m : Nat) (pairs : Nat → Nat × Nat) : Bool :=
  (List.range m).all fun i => (pairs i).1 != (pairs i).2

theorem checked_no_loops {m : Nat} {pairs : Nat → Nat × Nat}
    (hc : checkNoLoops m pairs = true) {i : Nat} (hi : i < m) :
    (pairs i).1 ≠ (pairs i).2 := by
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simpa using h

end NumericPermutations


namespace NumericPermutations

variable {V W : Type*} [DecidableEq V]

def remainingGraph (E D : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((E \ D : Finset (Sym2 V)) : Set (Sym2 V))

theorem remainingGraph_adj_perm (p : Equiv.Perm V) (E D R : Finset (Sym2 V))
    (hE : E.map (sym2Perm p).toEmbedding = E)
    (hD : D.map (sym2Perm p).toEmbedding = R) (u v : V) :
    (remainingGraph E R).Adj (p u) (p v) ↔ (remainingGraph E D).Adj u v := by
  have he : s(p u,p v) ∈ E.map (sym2Perm p).toEmbedding ↔ s(u,v) ∈ E := by
    change sym2Perm p s(u,v) ∈ E.map (sym2Perm p).toEmbedding ↔ _
    simp
  have hd : s(p u,p v) ∈ D.map (sym2Perm p).toEmbedding ↔ s(u,v) ∈ D := by
    change sym2Perm p s(u,v) ∈ D.map (sym2Perm p).toEmbedding ↔ _
    simp
  rw [hE] at he
  rw [hD] at hd
  have hn : p u ≠ p v ↔ u ≠ v :=
    ⟨fun h huv => h (congrArg p huv), fun h huv => h (p.injective huv)⟩
  simp only [remainingGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
    Finset.mem_sdiff, he, hd, hn]

/-- A rejecting host for a deletion representative also rejects every
isomorphic deletion graph, using the actual vertex permutation from coverage. -/
theorem no_embedding_of_permuted (p : Equiv.Perm V) (E D R : Finset (Sym2 V))
    (H : SimpleGraph W)
    (hE : E.map (sym2Perm p).toEmbedding = E)
    (hD : D.map (sym2Perm p).toEmbedding = R)
    (reject : ¬ ∃ f : V → W, Function.Injective f ∧
      ∀ u v, (remainingGraph E R).Adj u v → H.Adj (f u) (f v)) :
    ¬ ∃ f : V → W, Function.Injective f ∧
      ∀ u v, (remainingGraph E D).Adj u v → H.Adj (f u) (f v) := by
  rintro ⟨f, hf, hedges⟩
  apply reject
  refine ⟨f ∘ p.symm, hf.comp p.symm.injective, ?_⟩
  intro u v hadj
  apply hedges
  apply (remainingGraph_adj_perm p E D R hE hD (p.symm u) (p.symm v)).mp
  simpa only [Equiv.apply_symm_apply] using hadj

end NumericPermutations

-- complete canonical deletion coverage
namespace Order12MiddleOrbit.A03405
open ListEncodedOrbit
def edgeCount : Nat := 54
def depth : Nat := 4
def generatorCount : Nat := 147
def edgePairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,7),(0,8),(0,9),(0,10),(0,11),(1,2),(1,7),(1,8),(1,9),(1,10),(1,11),(2,7),(2,8),(2,9),(2,10),(2,11),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)]
def pairs (i : Nat) : Nat × Nat := edgePairs[i]!
def vertexWords : Array Nat := #[0x7ba986543210,0x8ba796534210,0x8ba796543201,0x8ba976543210,0x97ba86534210,0x97ba86543201,0x97ba86543210,0x987ba6543210,0x98ba76543210,0x9ba786534210,0x9ba786543201,0x9ba876543210,0xa9b786543210,0xab9876543210,0xb7a986543210,0xb87a96354210,0xb87a96543021,0xb87a96543210,0xb897a6543210,0xb8a796534210,0xb8a796543201,0xb8a796543210,0xb8a974365210,0xb8a976354210,0xb8a976534210,0xb8a976543021,0xb8a976543201,0xb8a976543210,0xb978a6543210,0xb97a86543210,0xb987a6543210,0xb98a76534210,0xb98a76543210,0xb9a786543210,0xb9a876543210,0xba7896435210,0xba7896534210,0xba7896543102,0xba7896543201,0xba7984365210,0xba7986354210,0xba7986453210,0xba7986534201,0xba7986534210,0xba7986543021,0xba7986543120,0xba7986543201,0xba7986543210,0xba8794365210,0xba8795436210,0xba8796345210,0xba8796354210,0xba8796435210,0xba8796534210,0xba8796543012,0xba8796543021,0xba8796543102,0xba8796543201,0xba8974365210,0xba8975463210,0xba8976354210,0xba8976435210,0xba8976534210,0xba8976543021,0xba8976543120,0xba8976543210,0xba9783465210,0xba9784365210,0xba9784635210,0xba9785346210,0xba9785463210,0xba9786354210,0xba9786435210,0xba9786534201,0xba9786534210,0xba9786543021,0xba9786543102,0xba9786543201,0xba9786543210,0xba9873465210,0xba9873654210,0xba9874365210,0xba9874653210,0xba9875364210,0xba9875436210,0xba9875463210,0xba9875634210,0xba9875643210,0xba9876354210,0xba9876435210,0xba9876453210,0xba9876534210,0xba9876543021,0xba9876543102,0xba9876543120,0xba9876543201,0xba9876543210,0xba9876543210,0xba9876543201,0xba9876543012,0xba9876543201,0xba9876543210,0xba9876543120,0xba9876543012,0xba9876543120,0xba9876543210,0xba9876543210,0xba9876534210,0xba9876345210,0xba9873546210,0xba9876534210,0xba9876543210,0xba9876453210,0xba9874563210,0xba9876345210,0xba9876453210,0xba9876543210,0xba9875643210,0xba9873546210,0xba9874563210,0xba9875643210,0xba9876543210,0xba9876543210,0xba9786543210,0xba7896543210,0xb798a6543210,0x7a98b6543210,0xba9786543210,0xba9876543210,0xba8976543210,0xb89a76543210,0x8a9b76543210,0xba7896543210,0xba8976543210,0xba9876543210,0xb9a876543210,0x9ab876543210,0xb798a6543210,0xb89a76543210,0xb9a876543210,0xba9876543210,0xab9876543210,0x7a98b6543210,0x8a9b76543210,0x9ab876543210,0xab9876543210,0xba9876543210]
def edgeIndices : Array Nat := #[0x1851030b6db6d81036,0x30b289236db6d87d80,0x4503ce376db6db61c1,0x6585d65544d2db6db6,0x81f79d71b6b64b6db6,0x9a59238a1d9a4f6db6,0xaeaa689f685b536db6,0xbeeb6cda789c54d202,0xcb1c36b288dd58e243,0xd33db0b6991e5cf284,0xd76cf1baa95f6102c5,0xdb5d32beb9a0651306]
def values (g v : Nat) : Nat := (vertexWords[g]!).shiftRight (4*v) % 16
def edgeActionWords : Array Nat := #[0xbeed6dd33b32c709ebaa9a229a592385c81f79d6da5596175944d235140f38830b2891c2185103040,0xcb1d6cbeec34ceda2baa7a639a58a48566585575137607dc79b69239140d3c930b20a1c3185084040,0xcb1d6cbeec34ceda2baa7a639a58a485d81f71e6da5996155d44d239140d3c318508404930b20a1c0,0xcb1d70d33b2fbada2baa99e39a592285d81f79c6da5996175544d239140f34930b2881c3185102040,0xb74bf3bb5c2ccb1a67aeaa248a696385755961651379c81f75b6923cd45038a20c2c91c4086143040,0xb74bf3bb5c2ccb1a67aeaa248a696385e7207dd6da5d56585944d23cd45038408614304a20c2c91c0,0xb74bf3bb5c2ccb1a67aeaa248a696385e7207dd6da5d56585944d23cd45038a20c2c91c4086143040,0xc2db34cafcf1bb5a689ebaa48e29a585e75c81f6da5d65596144d23ce35140a24830b1c40c2185040,0xc34cb3c75b6cbeea68aea9e48e696285e7607dc6da5d66585544d23ce45034a24c2c81c40c6142040,0xd33d6dbeec32c6ca6baa7a249a58a38576585565137a07dc75b6923d140d38a30b2091c4185083040,0xd33d6dbeec32c6ca6baa7a249a58a385e81f71d6da5d96155944d23d140d38418508304a30b2091c0,0xd33d70cb1b6fbaca6baa89e49a58e285e81f75c6da5d96165544d23d140e34a30b2481c41850c2040,0xcf5d2eb6fc70cacaa9ae7a259268a385f7a071d6da6176555944d240f44d38b28c2091c5106083040,0xd73d31cb0bafb6caaba689e59a48e285f81e75c6da6195d65544d24113ce34b30a2481c51840c2040,0xbf5bb4b73cacc70ae7aa9a268a592386071f79d6da6556175944d244d40f38c20b2891c6085103040,0xcafb35c6ed30b73ae89eaa595956175268e296485381d71f79b49a44e3503cc2482ca1c60c2144040,0xcafb35c6ed30b73ae89eaa668e296486075c7de6da6565585d44d218308511138d40f04c2482ca007,0xcafb35c6ed30b73ae89eaa668e296486075c7de6da6565585d44d244e3503cc2482ca1c60c2144040,0xcb4c2fb2dd71ceeae8a67aa68e48a586075e71f6da6565d56144d244e3cd40c24a20b1c60c4085040,0xcb5c6fb2ed30cedae8aa7a668e58a485959855751381d7dc79b69244e40d3cc24b20a1c60c5084040,0xcb5c6fb2ed30cedae8aa7a668e58a486075f71e6da6566155d44d244e40d3c60c508404c24b20a1c0,0xcb5c6fb2ed30cedae8aa7a668e58a486075f71e6da6566155d44d244e40d3cc24b20a1c60c5084040,0xcb5c74c33becbad81d7de7195985d54aba2aa676d49a396489a4e144e40f34c24b2881c60c5102040,0xcb5c74c33becbadae8aa99d95985d55268e592285381d7de71b49a44e40f34c24b2881c60c5102040,0xcb5c74c33becbadae8aa99e68e59228595985d551381d7de71b69244e40f34c24b2881c60c5102040,0xcb5c74c33becbadae8aa99e68e592286075f79c6da6566175544d21831440913903cd04c24b288007,0xcb5c74c33becbadae8aa99e68e592286075f79c6da6566175544d244e40f3460c510204c24b2881c0,0xcb5c74c33becbadae8aa99e68e592286075f79c6da6566175544d244e40f34c24b2881c60c5102040,0xd2fb72c2cd73bb1ae99e8aa69228e586079c75f6da6575566144d244f34e40c28824b1c61020c5040,0xd2fb75ceecb0b31ae99eaa2692296386079c7dd6da6575585944d244f35038c2882c91c6102143040,0xd32c2fb6cd73c6eae9a27aa69238a586079d71f6da6575956144d244f38d40c28920b1c6103085040,0xd32c35cf1bedb2eae9a2a9e69239628595d661551381e75f71b69244f39034c2892c81c6103142040,0xd32c35cf1bedb2eae9a2a9e692396286079d7dc6da6575985544d244f39034c2892c81c6103142040,0xd35cefb6ecb0c6cae9aa7a269258a386079f71d6da6576155944d244f40d38c28b2091c6105083040,0xd35cf2c31bedbacae9aa89e69258e286079f75c6da6576165544d244f40e34c28b2481c61050c2040,0xd6fbb2c6cd33b70aea9e8a607dc75e6d96155975129a58a392169345034e3cc2c824a1c61420c4040,0xd6fbb2c6cd33b70aea9e8a669628e485961559751381f71d79b69245034e3cc2c824a1c61420c4040,0xd6fbb2c6cd33b70aea9e8a669628e48607dc75e6da6585565d44d230b2092861420c401140d38f1c1,0xd6fbb2c6cd33b70aea9e8a669628e48607dc75e6da6585565d44d245034e3c61420c404c2c824a1c0,0xd6fbb4cedcb1b3081f71e7596155d64abaa7a686d49a58a48da4e145034f38c2c82891c6142103040,0xd6fbb4cedcb1b30aea9e9a196155d652696292385381f71e75b49a45034f38c2c82891c6142103040,0xd6fbb4cedcb1b30aea9e9a207dc79d6e696292385a65855759449345034f38c2c82891c6142103040,0xd6fbb4cedcb1b30aea9e9a269629238596155d651381f71e75b69245034f38614210304c2c82891c0,0xd6fbb4cedcb1b30aea9e9a269629238596155d651381f71e75b69245034f38c2c82891c6142103040,0xd6fbb4cedcb1b30aea9e9a269629238607dc79d6da6585575944d21850840d140d3ce04c2c8289007,0xd6fbb4cedcb1b30aea9e9a269629238607dc79d6da6585575944d230b20a25140d3ce1c6142103001,0xd6fbb4cedcb1b30aea9e9a269629238607dc79d6da6585575944d245034f38614210304c2c82891c0,0xd6fbb4cedcb1b30aea9e9a269629238607dc79d6da6585575944d245034f38c2c82891c6142103040,0xd72c6fbacd33c2d81f75c7996165574abaa89e96d49a58e291a4e145038d3cc2c920a1c6143084040,0xd72c6fbacd33c2d9a58e29207dd71e6996165574d2aeaa27a616d445038d3cc2c920a1c6143084040,0xd72c6fbacd33c2daeaa27a596165575207dd71e6d29a58e29214da45038d3cc2c920a1c6143084040,0xd72c6fbacd33c2daeaa27a596165575269638a485381f75c79b49a45038d3cc2c920a1c6143084040,0xd72c6fbacd33c2daeaa27a607dd71e6d96165575129a58e292169345038d3cc2c920a1c6143084040,0xd72c6fbacd33c2daeaa27a669638a485961655751381f75c79b69245038d3cc2c920a1c6143084040,0xd72c6fbacd33c2daeaa27a669638a48607dd71e6da6585955d44d21850c210c2c920a01140e34f047,0xd72c6fbacd33c2daeaa27a669638a48607dd71e6da6585955d44d21850c211140e34f04c2c920a007,0xd72c6fbacd33c2daeaa27a669638a48607dd71e6da6585955d44d230b24828614308401140e34f1c1,0xd72c6fbacd33c2daeaa27a669638a48607dd71e6da6585955d44d245038d3c614308404c2c920a1c0,0xd72c74cf0beeb2d81f75e7196165d54abaa8a676d49a58e489a4e145038f34c2c92881c6143102040,0xd72c74cf0beeb2d9a58e48a07dd79c6abaa8a6785b65859755349445038f34c2c92881c6143102040,0xd72c74cf0beeb2daeaa299d96165d552696392285381f75e71b49a45038f34c2c92881c6143102040,0xd72c74cf0beeb2daeaa299e07dd79c6d96165d55129a58e48a169345038f34c2c92881c6143102040,0xd72c74cf0beeb2daeaa299e69639228596165d551381f75e71b69245038f34c2c92881c6143102040,0xd72c74cf0beeb2daeaa299e69639228607dd79c6da6585975544d21850c409140e3cd04c2c9288007,0xd72c74cf0beeb2daeaa299e69639228607dd79c6da6585975544d230b24a21140e3cd1c6143102001,0xd72c74cf0beeb2daeaa299e69639228607dd79c6da6585975544d245038f34c2c92881c6143102040,0xd74cefbadcb1c2c6585d55a07de71d4abaa99e851b9a59228d36a14503cd38c2ca2091c6144083040,0xd74cefbadcb1c2c81f79c7596175564abaa99e86d49a59228da4e14503cd38c2ca2091c6144083040,0xd74cefbadcb1c2c81f79c76baa99e86d96175564949a59228da8534503cd38c2ca2091c6144083040,0xd74cefbadcb1c2c9a59228d96175564e07de71d692aeaa67a2151b4503cd38c2ca2091c6144083040,0xd74cefbadcb1c2c9a59228e07de71d6abaa99e885b6585d55934944503cd38c2ca2091c6144083040,0xd74cefbadcb1c2caeaa67a196175565269648a385381f79c75b49a4503cd38c2ca2091c6144083040,0xd74cefbadcb1c2caeaa67a207de71d6d96175565129a59228e16934503cd38c2ca2091c6144083040,0xd74cefbadcb1c2caeaa67a269648a385961755651381f79c75b6924503cd38614408304c2ca2091c0,0xd74cefbadcb1c2caeaa67a269648a385961755651381f79c75b6924503cd38c2ca2091c6144083040,0xd74cefbadcb1c2caeaa67a269648a38607de71d6da6585d55944d21851020d140f34e04c2ca209007,0xd74cefbadcb1c2caeaa67a269648a38607de71d6da6585d55944d230b28824614408301140f34e1c1,0xd74cefbadcb1c2caeaa67a269648a38607de71d6da6585d55944d24503cd38614408304c2ca2091c0,0xd74cefbadcb1c2caeaa67a269648a38607de71d6da6585d55944d24503cd38c2ca2091c6144083040,0xd74cf2c70beeb6c6585d65607de75c4abaa9a2751b9a59238936a14503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c6585d656baa9a275269648e24e181f79d7126da4503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c81f79d7196175954abaa9a276d49a592389a4e14503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c81f79d72baa9a276e69648e26a16585d65525134503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c9a59238996175954ebaa9a2785481f79d71a49b4503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c9a59238a07de75c6996175954d2aeaa689e16d44503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c9a59238a07de75c6abaa9a2785b6585d65534944503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c9a59238abaa9a278596175954d481f79d71a6d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c9a59238abaa9a278607de75c69b6585d65535124503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689d96175955269648e285381f79d71b49a4503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e07de75c6d96175955129a59238a16934503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e07de75c6e69648e285a6585d65544934503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e285961759551381f79d71b6924503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d218510309140f38d04c2ca248007,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d230b2892061440c201140f38d1c1,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d230b28921140f38d1c61440c2001,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce3461440c204c2ca2481c0,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce3461440c204c2ca2481c0,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d218510308c2ca24801140f38d047,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce3461440c204c2ca2481c0,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d230b28921140f38d1c61440c2001,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d218510308c2ca24801140f38d047,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d230b28921140f38d1c61440c2001,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e285961759551381f79d71b6924503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689d96175955207de75c6d29a59238a14da4503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c6585d65669648e24e07de75c49aaeaa689d485b4503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e285961759551381f79d71b6924503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e07de75c6e69648e285a6585d65544934503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c81f79d7269648e26abaa9a276e16585d65524d44503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689d96175955207de75c6d29a59238a14da4503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e07de75c6e69648e285a6585d65544934503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c9a59238abaa9a278607de75c69b6585d65535124503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c6585d65669648e24e07de75c49aaeaa689d485b4503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c81f79d7269648e26abaa9a276e16585d65524d44503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6c9a59238abaa9a278607de75c69b6585d65535124503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd74cefbadcb1c2caeaa67a269648a38607de71d6da6585d55944d24503cd38c2ca2091c6144083040,0xd6fbb2c6cd33b70aea9e8a669628e48607dc75e6da6585565d44d245034e3cc2c824a1c61420c4040,0xbf4b72b30d6ecf1ae7a68aa68a48e586071e75f6da6555d66144d244d3ce40c20a24b1c60840c5040,0xbadcecc70bf5d329eaa68ae29648e685c7de7606da5585d66544d23503ce4482ca24c1c21440c6040,0xd74cefbadcb1c2caeaa67a269648a38607de71d6da6585d55944d24503cd38c2ca2091c6144083040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd72c74cf0beeb2daeaa299e69639228607dd79c6da6585975544d245038f34c2c92881c6143102040,0xcb4c35c73becb6eae8a6a9e68e496286075e7dc6da6565d85544d244e3d034c24a2c81c60c4142040,0xc70cf2d74b2eb6fa2aa6b9e39649a285d7de81c6da5985d95544d23903d13492ca3081c3144182040,0xd6fbb2c6cd33b70aea9e8a669628e48607dc75e6da6585565d44d245034e3cc2c824a1c61420c4040,0xd72c74cf0beeb2daeaa299e69639228607dd79c6da6585975544d245038f34c2c92881c6143102040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd35cf2c31bedbacae9aa89e69258e286079f75c6da6576165544d244f40e34c28b2481c61050c2040,0xcf4d70c72b6ebeca6aae89e49668e285e7e075c6da5d86565544d23d044e34a2cc2481c41460c2040,0xbf4b72b30d6ecf1ae7a68aa68a48e586071e75f6da6555d66144d244d3ce40c20a24b1c60840c5040,0xcb4c35c73becb6eae8a6a9e68e496286075e7dc6da6565d85544d244e3d034c24a2c81c60c4142040,0xd35cf2c31bedbacae9aa89e69258e286079f75c6da6576165544d244f40e34c28b2481c61050c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xd73d31cb0bafb6caaba689e59a48e285f81e75c6da6195d65544d24113ce34b30a2481c51840c2040,0xbadcecc70bf5d329eaa68ae29648e685c7de7606da5585d66544d23503ce4482ca24c1c21440c6040,0xc70cf2d74b2eb6fa2aa6b9e39649a285d7de81c6da5985d95544d23903d13492ca3081c3144182040,0xcf4d70c72b6ebeca6aae89e49668e285e7e075c6da5d86565544d23d044e34a2cc2481c41460c2040,0xd73d31cb0bafb6caaba689e59a48e285f81e75c6da6195d65544d24113ce34b30a2481c51840c2040,0xd74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]
def actions (g i : Nat) : Nat := (edgeActionWords[g]!).shiftRight (6*i) % 64
def layerData : Array (Array (List Nat)) := #[#[[]],#[[0],[2],[18],[21],[44]],#[[1,0],[2,0],[3,2],[8,2],[9,2],[13,0],[18,0],[18,2],[19,18],[21,0],[21,2],[21,18],[22,2],[22,21],[28,21],[29,21],[33,18],[34,18],[44,0],[44,2],[44,18],[44,21],[45,44],[48,2],[48,21],[51,44]],#[[2,1,0],[3,2,0],[4,3,2],[7,1,0],[7,3,2],[8,1,0],[8,2,0],[8,3,2],[9,2,0],[10,3,2],[13,2,0],[13,8,2],[14,2,0],[14,8,2],[15,9,2],[18,1,0],[18,2,0],[18,3,2],[18,8,2],[18,9,2],[18,13,0],[19,18,0],[19,18,2],[20,19,18],[21,1,0],[21,2,0],[21,3,2],[21,8,2],[21,9,2],[21,13,0],[21,18,0],[21,18,2],[21,19,18],[22,2,0],[22,8,2],[22,13,0],[22,18,2],[22,21,0],[22,21,2],[22,21,18],[23,3,2],[23,9,2],[23,22,2],[23,22,21],[26,19,18],[26,22,21],[27,19,18],[28,19,18],[28,21,0],[28,21,2],[28,21,18],[28,22,21],[29,21,0],[29,21,2],[29,21,18],[29,22,2],[30,22,2],[30,22,21],[33,18,0],[33,18,2],[33,21,18],[33,28,21],[33,29,21],[34,18,0],[34,18,2],[34,21,18],[34,28,21],[35,18,2],[35,21,18],[35,28,21],[36,29,21],[39,19,18],[44,1,0],[44,2,0],[44,3,2],[44,8,2],[44,9,2],[44,13,0],[44,18,0],[44,18,2],[44,19,18],[44,21,0],[44,21,2],[44,21,18],[44,22,2],[44,22,21],[44,28,21],[44,29,21],[44,33,18],[44,34,18],[45,3,2],[45,9,2],[45,22,2],[45,22,21],[45,29,21],[45,44,0],[45,44,2],[45,44,5],[45,44,18],[45,44,21],[45,44,24],[46,45,44],[48,2,0],[48,8,2],[48,13,0],[48,18,2],[48,21,0],[48,21,2],[48,21,18],[48,22,2],[48,28,21],[48,34,18],[48,44,2],[48,44,21],[48,45,44],[49,45,44],[51,3,2],[51,9,2],[51,22,2],[51,22,21],[51,29,21],[51,44,0],[51,44,2],[51,44,18],[51,44,21],[53,45,44],[53,48,2],[53,48,21]],#[[3,2,1,0],[4,3,2,0],[5,4,3,2],[7,2,1,0],[7,3,2,0],[7,4,3,2],[8,2,1,0],[8,3,2,0],[8,4,3,2],[8,7,3,2],[9,2,1,0],[9,8,3,2],[10,3,2,0],[10,7,3,2],[10,8,3,2],[11,4,3,2],[11,10,3,2],[13,3,2,0],[13,8,1,0],[13,8,2,0],[13,8,3,2],[13,9,2,0],[14,8,1,0],[14,8,2,0],[14,8,3,2],[15,3,2,0],[15,8,3,2],[15,9,2,0],[15,10,3,2],[16,10,3,2],[18,2,1,0],[18,3,2,0],[18,4,3,2],[18,7,1,0],[18,7,3,2],[18,8,1,0],[18,8,2,0],[18,8,3,2],[18,9,2,0],[18,10,3,2],[18,13,2,0],[18,13,8,2],[18,14,2,0],[18,14,8,2],[18,15,9,2],[19,18,1,0],[19,18,2,0],[19,18,3,2],[19,18,8,2],[19,18,9,2],[19,18,13,0],[20,19,18,0],[20,19,18,2],[21,2,1,0],[21,3,2,0],[21,4,3,2],[21,7,1,0],[21,7,3,2],[21,8,1,0],[21,8,2,0],[21,8,3,2],[21,9,2,0],[21,10,3,2],[21,13,2,0],[21,13,8,2],[21,14,2,0],[21,14,8,2],[21,15,9,2],[21,18,1,0],[21,18,2,0],[21,18,3,2],[21,18,8,2],[21,18,9,2],[21,18,13,0],[21,19,18,0],[21,19,18,2],[21,20,19,18],[22,2,1,0],[22,8,1,0],[22,8,2,0],[22,8,3,2],[22,13,2,0],[22,13,8,2],[22,14,2,0],[22,14,8,2],[22,18,2,0],[22,18,8,2],[22,18,13,0],[22,19,18,2],[22,21,1,0],[22,21,2,0],[22,21,3,2],[22,21,8,2],[22,21,9,2],[22,21,13,0],[22,21,18,0],[22,21,18,2],[22,21,19,18],[23,3,2,0],[23,7,3,2],[23,8,3,2],[23,9,2,0],[23,10,3,2],[23,14,2,0],[23,14,8,2],[23,18,3,2],[23,18,9,2],[23,21,3,2],[23,21,9,2],[23,22,2,0],[23,22,8,2],[23,22,13,0],[23,22,18,2],[23,22,21,0],[23,22,21,2],[23,22,21,18],[24,4,3,2],[24,10,3,2],[24,15,9,2],[24,23,3,2],[24,23,9,2],[24,23,22,2],[24,23,22,21],[26,19,18,0],[26,19,18,2],[26,20,19,18],[26,21,19,18],[26,22,21,0],[26,22,21,2],[26,22,21,18],[26,23,22,2],[26,23,22,21],[27,19,18,0],[27,19,18,2],[27,21,19,18],[27,26,22,21],[28,19,18,0],[28,19,18,2],[28,20,19,18],[28,21,1,0],[28,21,2,0],[28,21,3,2],[28,21,8,2],[28,21,9,2],[28,21,13,0],[28,21,18,0],[28,21,18,2],[28,21,19,18],[28,22,21,0],[28,22,21,2],[28,22,21,18],[28,23,22,2],[28,23,22,21],[28,26,22,21],[29,19,18,2],[29,21,1,0],[29,21,2,0],[29,21,3,2],[29,21,8,2],[29,21,9,2],[29,21,13,0],[29,21,18,0],[29,21,18,2],[29,21,19,18],[29,22,2,0],[29,22,8,2],[29,22,13,0],[29,22,18,2],[29,22,21,2],[29,23,22,2],[29,28,22,21],[30,21,3,2],[30,21,9,2],[30,22,2,0],[30,22,8,2],[30,22,13,0],[30,22,18,2],[30,22,21,0],[30,22,21,2],[30,22,21,18],[30,23,3,2],[30,23,9,2],[30,26,22,21],[30,28,22,21],[31,23,3,2],[31,23,9,2],[31,23,22,2],[31,23,22,21],[31,30,22,21],[33,18,1,0],[33,18,2,0],[33,18,3,2],[33,18,8,2],[33,18,9,2],[33,18,13,0],[33,21,18,0],[33,21,18,2],[33,22,18,2],[33,22,21,18],[33,27,19,18],[33,28,21,0],[33,28,21,2],[33,28,21,18],[33,29,21,0],[33,29,21,2],[33,29,21,18],[33,29,22,2],[33,30,22,2],[34,18,1,0],[34,18,2,0],[34,18,3,2],[34,18,8,2],[34,18,9,2],[34,18,13,0],[34,21,18,0],[34,21,18,2],[34,22,18,2],[34,22,21,18],[34,27,19,18],[34,28,19,18],[34,28,21,0],[34,28,21,2],[34,28,21,18],[34,28,22,21],[34,29,21,18],[34,33,21,18],[34,33,28,21],[34,33,29,21],[35,18,2,0],[35,18,8,2],[35,18,13,0],[35,21,18,0],[35,21,18,2],[35,22,18,2],[35,28,19,18],[35,28,21,0],[35,28,21,2],[35,28,21,18],[35,28,22,21],[35,29,21,2],[35,29,22,2],[35,33,21,18],[35,33,28,21],[36,18,3,2],[36,18,9,2],[36,22,18,2],[36,22,21,18],[36,28,22,21],[36,29,21,0],[36,29,21,2],[36,29,21,18],[36,29,22,2],[36,30,22,21],[36,33,29,21],[37,30,22,2],[37,30,22,21],[39,19,18,0],[39,19,18,2],[39,21,19,18],[39,26,19,18],[39,26,22,21],[39,28,19,18],[39,34,28,21],[40,19,18,2],[40,21,19,18],[40,28,19,18],[40,34,28,21],[40,35,28,21],[41,26,22,21],[41,35,28,21],[42,36,29,21],[44,2,1,0],[44,3,2,0],[44,4,3,2],[44,7,1,0],[44,7,3,2],[44,8,1,0],[44,8,2,0],[44,8,3,2],[44,9,2,0],[44,10,3,2],[44,13,2,0],[44,13,8,2],[44,14,2,0],[44,14,8,2],[44,15,9,2],[44,18,1,0],[44,18,2,0],[44,18,3,2],[44,18,8,2],[44,18,9,2],[44,18,13,0],[44,19,18,0],[44,19,18,2],[44,20,19,18],[44,21,1,0],[44,21,2,0],[44,21,3,2],[44,21,8,2],[44,21,9,2],[44,21,13,0],[44,21,18,0],[44,21,18,2],[44,21,19,18],[44,22,2,0],[44,22,8,2],[44,22,13,0],[44,22,18,2],[44,22,21,0],[44,22,21,2],[44,22,21,18],[44,23,3,2],[44,23,9,2],[44,23,22,2],[44,23,22,21],[44,26,19,18],[44,26,22,21],[44,27,19,18],[44,28,19,18],[44,28,21,0],[44,28,21,2],[44,28,21,18],[44,28,22,21],[44,29,21,0],[44,29,21,2],[44,29,21,18],[44,29,22,2],[44,30,22,2],[44,30,22,21],[44,33,18,0],[44,33,18,2],[44,33,21,18],[44,33,28,21],[44,33,29,21],[44,34,18,0],[44,34,18,2],[44,34,21,18],[44,34,28,21],[44,35,18,2],[44,35,21,18],[44,35,28,21],[44,36,29,21],[44,39,19,18],[45,3,2,0],[45,7,3,2],[45,8,3,2],[45,9,2,0],[45,10,3,2],[45,14,2,0],[45,14,8,2],[45,18,3,2],[45,18,9,2],[45,21,3,2],[45,21,9,2],[45,22,2,0],[45,22,8,2],[45,22,13,0],[45,22,18,2],[45,22,21,0],[45,22,21,2],[45,22,21,18],[45,23,3,2],[45,23,9,2],[45,26,22,21],[45,28,22,21],[45,29,21,0],[45,29,21,2],[45,29,21,18],[45,29,22,2],[45,30,22,21],[45,33,29,21],[45,35,18,2],[45,35,21,18],[45,35,28,21],[45,44,1,0],[45,44,2,0],[45,44,3,2],[45,44,5,0],[45,44,6,5],[45,44,8,2],[45,44,9,2],[45,44,11,5],[45,44,12,5],[45,44,13,0],[45,44,16,0],[45,44,18,0],[45,44,18,2],[45,44,18,5],[45,44,19,18],[45,44,21,0],[45,44,21,2],[45,44,21,5],[45,44,21,18],[45,44,22,2],[45,44,22,5],[45,44,22,21],[45,44,24,0],[45,44,24,5],[45,44,24,18],[45,44,25,5],[45,44,25,24],[45,44,28,21],[45,44,29,21],[45,44,31,24],[45,44,32,24],[45,44,33,18],[45,44,34,18],[45,44,37,18],[46,4,3,2],[46,10,3,2],[46,15,9,2],[46,23,3,2],[46,23,9,2],[46,23,22,2],[46,23,22,21],[46,30,22,2],[46,30,22,21],[46,36,29,21],[46,45,3,2],[46,45,9,2],[46,45,22,2],[46,45,22,21],[46,45,29,21],[46,45,44,0],[46,45,44,2],[46,45,44,5],[46,45,44,18],[46,45,44,21],[46,45,44,24],[47,45,44,5],[47,45,44,24],[47,46,45,44],[48,2,1,0],[48,8,1,0],[48,8,2,0],[48,8,3,2],[48,13,2,0],[48,13,8,2],[48,14,2,0],[48,14,8,2],[48,18,2,0],[48,18,8,2],[48,18,13,0],[48,19,18,2],[48,21,1,0],[48,21,2,0],[48,21,3,2],[48,21,8,2],[48,21,9,2],[48,21,13,0],[48,21,18,0],[48,21,18,2],[48,21,19,18],[48,22,2,0],[48,22,8,2],[48,22,13,0],[48,22,18,2],[48,22,21,2],[48,23,22,2],[48,28,19,18],[48,28,21,0],[48,28,21,2],[48,28,21,18],[48,28,22,21],[48,29,21,2],[48,29,22,2],[48,30,22,2],[48,33,18,2],[48,33,21,18],[48,33,28,21],[48,34,18,0],[48,34,18,2],[48,34,21,18],[48,34,28,21],[48,35,18,2],[48,35,21,18],[48,35,28,21],[48,39,19,18],[48,44,2,0],[48,44,8,2],[48,44,13,0],[48,44,18,2],[48,44,21,0],[48,44,21,2],[48,44,21,18],[48,44,22,2],[48,44,28,21],[48,44,34,18],[48,45,3,2],[48,45,9,2],[48,45,22,2],[48,45,22,21],[48,45,29,21],[48,45,44,0],[48,45,44,2],[48,45,44,5],[48,45,44,18],[48,45,44,21],[48,45,44,24],[48,46,45,44],[49,23,22,2],[49,30,22,2],[49,45,3,2],[49,45,9,2],[49,45,22,2],[49,45,22,21],[49,45,29,21],[49,45,44,0],[49,45,44,2],[49,45,44,5],[49,45,44,18],[49,45,44,21],[49,45,44,24],[50,45,44,5],[50,45,44,24],[50,46,45,44],[51,3,2,0],[51,7,3,2],[51,8,3,2],[51,9,2,0],[51,10,3,2],[51,14,2,0],[51,14,8,2],[51,18,3,2],[51,18,9,2],[51,21,3,2],[51,21,9,2],[51,22,2,0],[51,22,8,2],[51,22,13,0],[51,22,18,2],[51,22,21,0],[51,22,21,2],[51,22,21,18],[51,23,3,2],[51,23,9,2],[51,26,22,21],[51,28,22,21],[51,29,21,0],[51,29,21,2],[51,29,21,18],[51,29,22,2],[51,30,22,21],[51,33,29,21],[51,35,18,2],[51,35,21,18],[51,35,28,21],[51,44,1,0],[51,44,2,0],[51,44,3,2],[51,44,8,2],[51,44,9,2],[51,44,13,0],[51,44,18,0],[51,44,18,2],[51,44,19,18],[51,44,21,0],[51,44,21,2],[51,44,21,18],[51,44,22,2],[51,44,22,21],[51,44,28,21],[51,44,29,21],[51,44,33,18],[51,44,34,18],[51,45,3,2],[51,45,9,2],[51,45,22,2],[51,45,22,21],[51,45,29,21],[51,49,45,44],[52,49,45,44],[53,4,3,2],[53,10,3,2],[53,15,9,2],[53,23,3,2],[53,23,9,2],[53,23,22,2],[53,23,22,21],[53,30,22,2],[53,30,22,21],[53,36,29,21],[53,45,3,2],[53,45,9,2],[53,45,22,2],[53,45,22,21],[53,45,29,21],[53,45,44,0],[53,45,44,2],[53,45,44,5],[53,45,44,18],[53,45,44,21],[53,45,44,24],[53,48,2,0],[53,48,8,2],[53,48,13,0],[53,48,18,2],[53,48,21,0],[53,48,21,2],[53,48,21,18],[53,48,22,2],[53,48,28,21],[53,48,34,18],[53,48,44,2],[53,48,44,21],[53,48,45,44]]]
def count (k : Nat) : Nat := (layerData[k]!).size
def layer (k j : Nat) : List Nat := (layerData[k]!)[j]!
def routeData : Array (Array Nat) := #[#[0x23047c4c608f848c115091823dfe30453fc60857f8c11ef518229ea3042bd460807a6c11cecd8225d9b0423b3607f766c0f4ecd8239c9b044b936084726c0fee4d81e9c9303bb93608e6e6c112dcd8211b9b03fb73607a6e4c0eedc981cdb9b04735360896a6c108d4d81fda9b03d35260776a4c0e6d4981bda8b0473396089672c108ce581fd9cb03d339608e642c112c85821190b03fb21607a640c0d0c85823984b044b096084612c0fec2581e9843034308606561],#[0x24c11f132608f84930454249823dfe4c114ff260857f93047bd498229ea4c10af5260807a4b0473b258225d92c108ec9607f764b03d3b258239c92c112e496084724b03fb92581e9c8cc0eee49608e6e4b044b7258211b92c0fedc9607a6e3303bb71981cdb92c11cd4960896a4b042352581fda92c0f4d4660776a33039b51981bda8ac11cd256089692b042349581fda4ac0f4d21608e640b044b2058211902c0fec81607a6403034b2058239842c112c216084610b03fb08581e9840c0d2c20000000,0x2ec121157609085bb045c2dd824202ec1170176086809b047bd4d8229ea6c10af5360807a63047bb318229d98c10aecc6080765303d3b31823dc98c114e4c60857263040392981e9c8ec0eee4c608f6e6304537318215b98c100dca607a6e3b03bb71d81cdb98c11ed4c608a6a63042b5318201a94c0f4d4760776a3b039b51d81bda88c11ed04608a6823042b4118201a06c0f4d04608f652304532918215948c100ca3607a652aeb4b289823d844c114c226085611304030800000002c0d0c21606561,0x28c11f134608f84a30454251823dfe8c114ff460857fa3047bd518229ea8c10af5460807a8b0473c458225e22c108f11607f788b03d3c458239d22c112e916084748b03fba4581e9d20c0f2e8b608e6e5b044b72d8211b96c0fedcb607a6e4303c372181d1b96c11cd4b60896a5b042352d81fda96c0f4d4860786a4303a3500000000ec11cce76089673b042339d81fd9cec0f4ce7608e643b044b21d821190ec0fec87607a6433034321d823984ec112c276084613b03fb09d81e984cc0d0c26606561,0x30c121158609085c3045c2e18242030c117018608680ab047bd558229eaac10af5560807a7b047bbbd8229ddec10aeef6080777303d3bbd823dcdec114e6f6085737b04039b981e9ce2b2f0e6f608f6f7b04537bd8215bdec100dee607a6f8acbc37c565d1bdac11ed4d608a6a6b042b5358201a80000000b60776a5b039b52d81bda989d1ecec4e8a6762742b3b13a019d4c0f4cec4e8f646274532313a159189d00c8a607a644b03432313a3d8589d14c2c4e85616274030a981e9852c0d0c29606561,0x32c123179609186cb04643598241fecc116ff660867fb30483d59822deacc10cf40000000c17c83b60be2ddb05f0ced5607f76ab03d3b60be41cb05f16e582f8672ab03fb95581e9ca8c0eee582f906ec17c5b760be19baac0fedd5607a6ea303bb75181cdbb05f20d582f8b6ac17c3355581fdaaac0f4d5460776aa3039b55181bdaae5f20cf72f8b67b97c333cd81fd9e6c0f4cf72f9064b97c5b25cbe19926c0fec93607a6493034325cbe4186e5f16c372f86619b03fb0cd81e9864c0d0c32606561],#[0x243047c4c8608f8490c1150921823dfe430453fc860857f90c11ef5218229ea43042bd4860807a30c11cec618225d8c30423b18607f7630c0f4ec618239c8c3044b91860847230c0fee46181e9c87b03bb918608e6e30c112dc618211b8c303fb718607a6e1ec0eedc3d81cdb8c3047351860896a30c108d46181fda8c303d350f60776a1ec0e6d43d81bda82b04734056089680ac108d01581fda02b03d3405608e650ac112ca158211942b03fb285607a6506c0d2ca0182398403044b08060846100c0fec20181e984000000000000000,0x3330484566609085ccc1170b9982420333045c06660868092c11ef5258229ea4b042bd4960807a42c11eec858229d90b042bb2160807632c0f4ec85823dc90b045392160857242c100e46581e9c88303bb921608f6e42c114dc858215b90b0403719607a6e20c0eedc4181cdb90b047b521608a6a42c10ad4858201a8cb03d351060776a20c0e6d44181bda863047b48c608a6918c10ad2318201a45303d3488608f6510c114ca21821594430403286607a650abed2ca05823d840b045308160856102c100c20000000003034b080000000,0x3a3048c5f4609186e8c1190d698241fed3045bfda60867fb4c120f569822dead30433d4a60807a50c120eca1822dd9430433b1a607f7634c0f4eca18241c943045b92860867234c0fee46981e9c88b03bb92860906e50c116dca18219b8d303fb71a607a6e22c0eedc4581cdb9430483528608b6a50c10cd46981fda8d303d351160776a22c0e6d44581bda84b0483409608b6812c10cd01d81fda03b03d340960906512c116ca258219943b03fb287607a6508c0d2ca0982418413045b08260866100000000000000000b0343081606561,0x33b0484567609085cec1170b9d8242033b045c06760868096c11ef52d8229ea5b042bd4b60807a44c11eec898229d913042bb2260807636c0f4ec89823dc913045392260857244c100e46d81e9c89303bb922608f6e44c114dc898215b913040371b607a6e24c0eedc4981cdb913047b522608a6a44c10ad4898201a8db03d351260776a24c0e6d44981bda86b047b48d608a691ac10ad2358201a45b03d3487608f640ec114c81d8215903b040320000000014bcd2c81d823d843b04530876085610ec100c20000000052f34b086606561,0x3ab048c5f5609186eac1190d6d364202da6c5c05b4d8680b6c120f56d822deadb0433d4c60807a52c120eca5822dd94b0433b1c4d807638c0f4eca58241c94b045b929608672389b00e47181e9c89b03bb92960906e52c116dca58219b8e26c0371c607a6e26c0eedc4d81cdb94b0483529608b6a52c10cd4713601a8e303d351360776a26c0e6d44d81bda873048348e608b691cc10cd2353201a46af3d3489399065127316ca24e619940000000075f7a651898d2ca24be4184497c5b0892f86610e9d00c20000000062f34b088606561,0x3430484568609085d0c1170ba182420343045c0686086809ac11ef5358229ea6b042bd4d60807a46c11eec8d8229d91b042bb236080763ac0f4ec8d823dc91b045392360857246c100e47581e9c8a303bb923608f6e46c114dc8d8215b91b040371d607a6e28c0eedc5181cdb91b047b523608a6a46c10ad48d8201a8eb03d351460776a28c0e6d45181bda822e47b4845c8a6908b90ad2117201a400000000c4e8f64189d14c8313a159062740320a607a640abcd2c8313a3d8462745308c4e8561189d00c22981e9842af34b080000000,0x273047c4ce608f849cc1150939823dfe730453fce60857f9cc11ef5398229ea73042bd4e60807a7ec11cf0fd8225e1fb0423c3f607f787ec0f4f0fd8239d1fb044ba3f6084747ec0fee8fd81e9d1d303cba1e608e6e3cc112dc798211b8f303fb71e607a6e2ac0f0dc5581d1b8f3047351e60896a3cc108d47981fda8f303d351560786a2ac0e8d400000000a3047349460896928c108d25181fda4a303d3490608e6420c112c8418211908303fb210607a641ec0d2c84182398483044b09060846120c0fec24181e9847b034b080000000,0x34b0484569609085d2c1170ba58242034b045c0696086809ec11ef53d8229ea7b042bd4f60807a86c11ef10d8229e21b042bc4360807880c0f4f10d823dd21b0453a4360857486c100e90181e9d1db03cba24608f6e48c114dc918215b923040371f607a6e2cc0f0dc5981d1b923047b524608a6a48c10ad4918201a8fb03d351660786a2cc0e8d4000000009b047b413608a6826c10ad04d8201a09303d3413608f6526c114ca4d8215949b0403292607a6528bad2ca45823d848b045309160856122c100c200000000830343090606561,0x283047c4d0608f84a0c1150941823dfe830453fd060857fa0c11ef5418229ea83042bd5060807a8ec11cf31d8225e63b0423cc7607f798ec0f4f2bd8239cd7b044b9af6084735ec0fee6bd81e9cd7303cb9af608e6f5ec112debd8211bd7b03fb7af607a6f5cc0f2deb181d1bd03047352060896a40c108d48181fda90303d351760796a0000000000000000b304733966089672cc108ce5981fd9cb303d3396608e642cc112c859821190b303fb216607a642ac0d0c859823984b3044b0966084612cc0fec25981e984ab0343095606561,0x353048456a609085d4c1170ba982420353045c06a608680a2c11ef5458229ea8b042bd5160807a68c11eeed18229dda3042bbb460807760c0f4eed1823dcda304539b460857368c100e6c181e9cdfacbc39b4608f6f68c114ded18215bda304037b0607a6f7eb2f0defd65d1bd2b047b525608a6a4ac10ad4958201a800000001e60776a3cc0e6d47981bda91a747b4a34e8a69469d0ad28d3a01a4eb03d34a14e8f64429d14c8853a15910a7403219607a6430c0d2c8853a3d850a74530a14e8561429d00c26581e984c3034b080000000,0x35b048456b609085d6c1170bad8242035b045c06b608680a4c11ef5498229ea93042bd5260807a6ac11eeed58229ddab042bbb560807762c0f4eed5823dcdab04539b56085736ac100e6c581e9ce02cbc39b5608f6f6ac114ded58215bdab04037b1607a6f80b2f0df0165d1bd33047b526608a6a4cc10ad4998201a800000001f60776a3ec0e6d47d81bda8e3047b41c608a6838c10ad0718201a0db03d341c608f6538c114ca71821594e3040329b607a653abad2ca69823d84d3045309a60856134c100c200000000cb0343099606561,0x363048456c609085d8c1170bb182420363045c06c608680a6c11ef54d8229ea9b042bd5360807a88c11ef1118229e223042bc4460807882c0f4f111823dd2230453a4460857488c100e90581e9d1e303cba36608f6f6cc114ded98215bdb304037b2607a6f5eb6f0debd6dd1bd3b047b527608a6a4ec10ad49d8201a800000002060786a40c0e8d40000000122747b3a44e8a67489d0ace913a019cfb03d33a44e8f64489d14c8913a159122740321f607a643cc0d0c8913a3d852274530a44e8561489d00c27d81e984f3034309e606561,0x3b3048c5f6609186ecc1190db58242036b045c06d608680b8c120f571822deae30433d5460807a70c120eee1822dddc30433bb76080776ab6f4eee18241cdc3045b9b86086736ec100e6d56de9ce1acbc39b860906f70c116dee18219bdbb04037b55b7a6f86b2f0df0d65d1bd53048352a608b6a54c10cd4000000013303d352460776a48c0e6d49181bda94a0c83429418b6852830cd0713601a11303d3429419065528316caa5061994e26c032a2607a6546bad2caa0be4185417c5b0a82f8661349d00c2000000010b03430a1606561,0x3bb048c5f7609186eec1190d758241feeb045bfdd60867fbac120f575822deaeb0433d5560807a72c120eee5822dddcb0433bb3607f7766c0f4eee58241cdcb045b9b960867366c0fee6cd81e9cd6b03c39b960906f72c116dee58219bd9b03fb7b3607a6f5ac0f0deb581d1bd5b048352b608b6a56c10cd40000000000000002760776a4ec0e6d49d81bda9517c833aa2f8b67545f0cce9981fd9d3303d33aa2f9064545f16c8a8be19913303fb226607a644ac0d0c8a8be4185517c5b0aa2f86614cc0fec29981e9852b03430a5606561,0x373048456e609085dcc1170bb982420373045c06e608680acc11ef5598229eab3042bd5660807a8ac11ef1158229e22b042bc4560807884c0f4f115823dd22b0453a456085748ac100e90981e9d1eb03cba33608f6e66c114dccd8215b99b040370000000082b4f0dd0569d1b99b047b533608a6a66c10ad4cd8201a80000000415a786a82b4e8d4c981bda9ba747b3b74e8a676e9d0acedd3a019d8b03d33b74e8f646e9d14c8dd3a1591ba7403231607a6460c0d0c8dd3a3d85ba74530b74e85616e9d00c2c581e9858303430b0606561,0x3c3048c5f8609186f0c1190d792a4202f2545c05e4a8680bcc120f579822deaf30433d5760807a8cc120f119822de2330433c454880788ab4f4f1198241d233045ba466086748a9100e91569e9d1f303cba3935906f726b16dee4d619bc0000000335b7a6f8890f0df1121d1bdca0c83539418b6a72830cd4cd3a01a80000000445a786a88b4e8d4d981bda9c17c833b82f8b67705f0cced52a019dab03d33b82f9064705f16c8e0be1991aa5403235607a6468c0d0c8e0be4185c17c5b0b82f86616a9500c2d581e985a303430b4606561,0x2c3047c4d8608f84b0c1150961823dfec30453fd860857fb0c11ef5618229eac3042bd5860807a78a31cf0f14625e1e28c23c3c517f7878a2f4f0f14639d1e28c4ba3c51847478a2fee8f145e9d000000003c608e6e78c112dcf18211b9e303fb73c607a6e5cb4f0dcb969d1b9e3047353c60896a78c108d4f181fda9e303d352e5a786a5cb4e8d400000001db04733bb60896776c108ceed81fd9ddb03d33bb608e6476c112c8ed821191db03fb23b607a6474c0d0c8ed823985db044b0bb60846176c0fec2ed81e985d303430ba606561,0x37b048456f609085dec1170bbd8242037b045c06f608680b2c11ef5658229eacb042bd5960807a7ca31ef2f94629e5f28c2bcbe5180797aa2f4f2b5623dd16ac453a2d5885745ab100e800000001e28bcba444e8f6e889d14dd113a15ba227403741607a6e8eaef2dcbd69d1ba22747b5444e8a6a889d0ad5113a01aa0b03d354757796a5eb4e8d4000000021a747b3c34e8a67869d0acf0d3a019e0303d33c34e8f64869d14c90d3a15921a7403240607a647ec0d0c90d3a3d861a74530c34e8561869d00c30181e985fb03430bf606561,0x3cb048c5f9609186f2c1190d7d8241fefb045bfdf60867fbec120f57d822deafb0433d00000000d45f20eda8be2ddb517c33b51607f76a2c0f4eda8be41cb517c5b96a2f8672a2c0fee54581e9ca7303bb96a2f906ed45f16dda8be19ba8b03fb751607a6e9cc0eedd3981cdbb517c8356a2f8b6ad45f0cd54581fdaa8b03d354e60776a9cc0e6d53981bdab417c834e82f8b69d05f0cd33581fda66b03d34e62f9064cc5f16c998be19924b03fb249607a6490c0d2c998be4187317c5b0e62f866192c0fec32581e98643034b080000000,0x3d3048c5fa609186f4c1190dc182420383045c070608680c0c120f581822deb030433d00000000b88320ed71062ddae20c33b54608076a4c0f4ed710641cae20c5b95c418672a8c100e54981e9ca7b03bb95c41906eb88316dd710619baa30403752607a6e9ec0eedd3d81cdbae20c8355c418b6ab8830cd5518201aa9303d354f60776a9ec0e6d53d81bdaada0c8345b418b68b6830cd1318201a25b03d345b419065b68316cb6d0619966304032cb607a659abad2cb69064186d20c5b0da41866194c100c2000000024b03430c9606561,0x3db048c5fb609186f6c1190d898241ff13045bfe260867fc4c120f589822deb130433d00000000de5f20f1bcbe2de3797c33c59607f78b2c0f4f1bcbe41d3797c5ba6f2f8674b2c0fee96581e9d2c303cba6c2f906ed85f16ddb0be19ba9b03fb753607a6ea0c0f0dd4181d1bb617c8356c2f8b6ad85f0cd54d81fdaa9b03d355060786aa0c0e8d400000003497c833e92f8b67d25f0ccf3d81fd9e7b03d33e92f9064d25f16c9a4be19927b03fb24f607a649cc0d0c9a4be4187497c5b0e92f86619ec0fec33d81e9867303430ce606561,0x3e3048c5fc609186f8c1190dc58242038b045c071608680c6c120f58d822deb1b0433d00000000bc8320ef79062ddef20c33bd7608077acc0f4ef790641cef20c5b9de418673aec100e75981e9cecacbc39de41906fbc8316df790619bebb04037d6607a6fb2b2f0df6565d1beea0c8355d418b6aba830cd5558201a800000005360776aa6c0e6d54d81bdab697c833ed2f8b67da5f0ccf513a019e9303d33ed2f9064da5f16c9b4be1992a27403252607a64a2c0d0c9b4be4187697c5b0ed2f8661a89d00c34981e9868b03430d1606561,0x3eb0494673609185e6c1190bcd8246039b0464072608680cac122f5958231e8000000000000000c8c122ed918231db8a742bb714e8076c6c0f4ed918245cb2304639714e8572e29d00e58d81e9cb1303bb96460916ec8c118ddc53a15bb8a7403763607a6ec4c0eedd8981cdbb23048b564608c6ae29d0ad5c53a01ab1b03d356260776ac4c0e6d58981bdab0b048b3e1608c67e09d0acfc13a019f0303d33e1609164c2c118c9c13a1593827403260607a64bec0d0c9858245870b04630f04e8561e09d00c38181e986fb03430df606561,0x3f304946611e9185c23d190b847a460308f464000000000f43722f5e86e31eb83042bd7060807aec3722edd86e31db6b042bb6d608076d6c0f4edd86e45cbb0dc6396d608572dac100e5ad81e9cb4b03bb9761b916eec3718ddb58215bb6b040376b607a6ed2c0eedda581cdbbb0dc8b5761b8c6adac10ad5b58201ab5b03d356960776ad2c0e6d5a581bdaba8dc8b4751b8c68b69b0ad16d3601a33b03d34751b9165ea3718cb6d361596da6c032e7607a65d0bad2cbd06e4587a0dc630da4e8561b49d00c2000000033303430e6606561,0x3fb04946641e9185c83d190b907a460320f464000000000f83722f5f06e31eb8b042bd7160807af03722efe06e31def2542bbde4a8077dcc0f4efe06e45cfc0dc639de4a8573bc9500e7b981e9cf7acbc39f81b916ff03718df792a15bef254037ee607a6fdeb2f0dfbd65d1bfb8dc8b5771b8c6aba9d0ad5753a01a800000006c60776ad8c0e6d5b181bdabb0748b3f60e8c67b89d0acf713a019f5b03d33f60e9164ec1d18c9713a1592e2740326b607a64d4c0d0c9d83a4587b074630dc4e8561b89d00c3ad81e9875303430ea606561,0x3e83c945fd07928600000001f42e49ff9a0c5bff341867ffa1724f5cd062deb9a0c33d00000000fe0124edf0462ddbe08c33b7c607f76f8c0f4edfc0249cbe08c5b97c118672f8c0fee5f181e9cbdb03bb97f00926ef82316ddf04619bbe303fb77c607a6ef6c0eedded81cdbbf8049357c118b6af8230cd5f181fdabe303d357b60776af6c0e6d5ed81bdabf004933fa118b67f4230ccfe981fd9fd303d33fe009264f42316c9e8461993d303fb27a607a64f2c0d0c9f8024987d08c5b0fa118661f4c0fec3e981e987cb03430f9606561],#[0x6c1824229b06090856c1822e15b06090806c1822e01b060868043d823de90f608a7a43d8215e90f60807a135823dd84d608a761358215d84d6080760d581e9d84d608f721358229c84d6085721358201c835607a7207981ddc84d608f6e1358229b84d60856e1358201b835607a6e07981ddb81e60736e135823da84d608a6a1358215a84d60806a0d581e9a81e60776a07981cda81e606f6a029823da00a608a680298215a00a60806801981e9a00a608f650298229940a60856502982019406607a6500d81a59400608f61001822984006085610018201840000000000000000000000000,0x81182462e046091868118232195760907f55d822dfd5760867f55d8241e957608b7a55d8219e91060807a1898241d862608b761898219d836607f760d981e9d862609072189822dc8626086720d981fdc836607a7207d81ddc86260906e189822db86260866e0d981fdb836607a6e07d81ddb81f60736e1898241a862608b6a1898219a836607f6a0d981e9a81f60776a07d81cda81f606f6a0658241a419608b690658219a411607f6904581e9a40c609065031822d940c60866501d81fd9407607a6501181a59401609061005822d84016086610000000000000000000181a58400000000,0x8f1824a31986091846618232119860917f6618231fd1160857f6618245e998608c7a4458215e91160807a1d18245d874608c760dd8211d837607f760dd81e9d8746091721d18231c8376084720dd81fdc837607a7208181ddc87460916e1d18231b83760846e0dd81fdb837607a6e08181ddb82060736e1d18245a874608c6a0dd8211a837607f6a0dd81e9a82060776a08181cda820606f6a03d8245a00f608c680218211a008607f6802181e9a00f60916503d8231940860846502181fd9408607a6501581a59402609161009823184000000000000000000000000000581a18401606561,0x449823e2512608f84449822a1112608f7f4498229fd1260857f449823de912608a7a4498215e91260807a0e18239d8386089760e18211d838607f760e181e9d838608e720e18225c8386084720e181fdc838607a7208581ddc838608e6e0e18225b83860846e0e181fdb838607a6e08581ddb82160736e0e18239a83860896a0e18211a838607f6a0e181e9a82160776a08581cda821606f6a00d82399c0360896700d82119c03607f6700d81e99c03608e6400d8225900360846400d81fd9003607a6400000000003608e6100d8225840360846100d81fd8403607a6100000000000000000,0x81582462e056091868158232195860907f561822dfd5860867f5618241e958608b7a5618219e91360807a18d8241d863608b7618d8219d839607f760e581e9d86360907218d822dc8636086720e581fdc839607a7208981ddc86360906e18d822db86360866e0e581fdb839607a6e08981ddb82260736e18d8241a863608b6a18d8219a839607f6a0e581e9a82260776a08981cda822606f6a0358241a00d608b680358219a009607f6802581e9a00d609065035822d940d60866502581fd9409607a6500000000005609061015822d84056086610000000000000000001181a18404606561,0x6c5824229b16090856c5822e15b16090806c5822e01b1608680451823de914608a7a4518215e91460807a139823dd84e608a761398215d84e6080760e981e9d84e608f721398229c84e6085721398201c83a607a7208d81ddc84e608f6e1398229b84e60856e1398201b83a607a6e08d81ddb82360736e139823da84e608a6a1398215a84e60806a0e981e9a82360776a08d81cda823606f6a059823da416608a690598215a41660806904981e9a4045f8f650117e2994045f85650117e01940000000000d7da5940a4e8f610293a29840a4e85610293a018406607a6100000000000000000,0x6c9824229b26090856c9822e15b26090806c9822e01b2608680455823de915608a7a4558215e91560807a13d823dd84f608a7613d8215d84f6080760ed81e9d84f608f7213d8229c84f60857213d8201c83b607a7209181ddc84f608f6e13d8229b84f60856e13d8201b83b607a6e09181ddb82460736e13d823da84f608a6a13d8215a84f60806a0ed81e9a82460776a09181cda824606f6a05d823da417608a6905d8215a41760806904d81e9a407608f6401d8229900760856401d8201900000000001981a59007608f6101d8229840760856101d8201840000000001981a58400000000,0x81982462e06609186819823219b36090806cd822e01b36086805658241e959608b7a5658219e91660807a1918241d864608b761918219d8506080760f181e9d864609072191822dc8646086721418201c83c607a7209581ddc86460906e191822db86460866e1418201b83c607a6e09581ddb82560736e1918241a864608b6a1918219a85060806a0f181e9a82560776a09581cda825606f6a0698241a41a608b690698219a41860806905181e9a40e609065039822d940e60866502d8201940000000002581a59408609061021822d84086086610000000000000000004579a58407606561,0x81d82462e0760918681d8232195a4d9080569362e015a4d86805698241e95a608b7a5698219e91760807a1958241d865608b761958219d83d4d80760f581e9d865609072195822dc8656086720f53601c83d607a7209981ddc86560906e195822db86560866e0f53601b83d607a6e09981ddb82660736e1958241a865608b6a1958219a83d4d806a0f581e9a82660776a09981cda826606f6a06d8241a41b608b6906d8219a4154d806905581e9a40c399065030e62d940c398665000000000075f7a6502935a5940c419061031062d840c41866101d3a01840000000002981a58400000000,0x8f5824a32086091868218232199960917f6658231fd5b60867f6658245e999608c7a56d8219e91860807a1d58245d875608c761998219d83e607f760f981e9d8756091721d58231c8666086720f981fdc83e607a7209d81ddc87560916e1d58231b86660866e0f981fdb83e607a6e09d81ddb82760736e1d58245a875608c6a1998219a83e607f6a0f981e9a82760776a09d81cda827606f6a0758245a41d608c690718219a41a5e7f6906979e9a4106091650418231940000000003981fd940e607a6503581a5940f0e916103c3a3184082f86610000000000000000006579a5840c606561,0x6d1824229b46090856d1822e15b46090806d1822e01b4608680465823de919608a7a4658215e91960807a145823dd851608a761458215d8516080760fd81e9d851608f721458229c8516085721458201c83f607a720a181ddc851608f6e1458229b85160856e1458201b83f607a6e0a181ddb82860736e145823da851608a6a1458215a85160806a0fd81e9a82860776a0a181cda828606f6a025723da4095c8a690257215a4095c806900000000015608f650558229941560856505582019413607a650497da59411608f61045822984116085610458201840000000001979a58400000000,0x6d5824229b56090856d5822e15b56090806d5822e01b5608680469823de91a608a7a4698215e91a60807a149823dd852608a761498215d85260807610181e9d852608f721498229c8526085721498201c840607a720a581ddc852608f6e1498229b85260856e1498201b840607a6e0a581ddb82960736e149823da852608a6a1498215a85260806a10181e9a82960776a0a581cda829606f6a051823d9c14608a6705182159c1460806700000000014608f64051822990146085640518201900000000004d81a19014608f61051822984146085610518201840000000004d81a18413606561,0x82582462e09609186825823219b66090806d9822e01b66086805718241e95c608b7a5718219e91b60807a19d8241d867608b7619d8219d85360807610581e9d86760907219d822dc86760867214d8201c841607a720a981ddc86760906e19d822db86760866e14d8201b841607a6e0a981ddb82a60736e19d8241a867608b6a19d8219a85360806a10581e9a82a60776a0a981cda82a606f6a034de41a40d378b69034de19a40000000002571e9a41b41906506d062d941b41866505536019417607a650597da59419419061065062d84194186610453a01840000000002979a58400000000,0x82982462e0a609186829823219b76090806dd822e01b76086805758241e95d608b7a5758219e91c60807a1a18241d868608b761a18219d85460807610981e9d8686090721a1822dc8686086721518201c842607a720ad81ddc86860906e1a1822db86860866e1518201b842607a6e0ad81ddb82b60736e1a18241a868608b6a1a18219a85460806a10981e9a82b60776a0ad81cda82b606f6a070de41a41c378b69070de19a40000000005171e9a41a419064069062d901a4186640618201900000000005579a5901a419061069062d841a4186610618201840000000005579a58417606561,0x8f9824a319a2c9186668b232199a4d91806693632011d3886806698245e99a608c7a4750219e91d60807a1d98245d876608c7610cb219d8434d807610d81e9d8766091721d98231c8432c867210d3601c843607a720b181ddc87660916e1d98231b8432c866e10d3601b843607a6e0b181ddb82c60736e1d98245a876608c6a10cb219a8434d806a10d81e9a82c60776a0b181cda82c606f6a0744245a41d108c690000000001a368069068fde9a41d1491650745231941a2586650000000001a5f7a6506ce1a5941d1b91610746e31841a2d86610693a01840000000006d01a5841b606561,0x479823e251e608f84479822a111e608f7f4798229fd1e60857f479823de91e608a7a4798215e91e60807a3418239e0d06089783418211e0d0607f7834181e9e0d0608e743418225d0d060847434181fdd0d0607a742f581e5d044608e6e1118225b84460846e11181fdb844607a6e0b581e1b82d60746e1118239a84460896a1118211a844607f6a11181e9a82d60786a0b581d1a80000000008d8239a02360896808d8211a023607f6808d81e9a023608e6508d8225942360846508d81fd9423607a6508581a5941e608e610798225841e60846107981fd841e607a6100000000000000000,0x6e1824229b86090856e1822e15b86090806e1822e01b860868047d823de91f608a7a47d8215e91f60807a391823de0e4608a783918215e0e460807834581e9e0e4608f743918229d0e46085743918201d0d1607a742f981e5d055608f6e1558229b85560856e1558201b845607a6e0b981e1b82e60746e155823da855608a6a1558215a85560806a11581e9a82e60786a0b981d1a8000000000a9823da42a608a690a98215a42a6080690a181e9a426608f650998229942660856509982019424607a6508d7da5941f608f6107d8229841f60856107d8201840000000007981a58400000000,0x82d82462e0b60918682d8232195e60907f579822dfd5e60867f5798241e95e608b7a5798219e92060807a3cd8241e0f3608b783cd8219e0d2607f7834981e9e0f36090743cd822dd0f360867434981fdd0d2607a742fd81e5d06960906e1a5822db86960866e11981fdb846607a6e0bd81e1b82f60746e1a58241a869608b6a1a58219a846607f6a11981e9a82f60786a0bd81d1a80000000009d8241a027608b6809d8219a025607f6809581e9a02760906509d822d942760866509581fd9425607a6508981a59420609061081822d84206086610000000000000000007d81a1841f606561,0x6e5824229b96090856e5822e15b96090806e5822e01b9608680485823de921608a7a4858215e92160807a395823de0e5608a783958215e0e560807834d81e9e0e5608f743958229d0e56085743958201d0d3607a7430181e5d056608f6e1598229b85660856e1598201b847607a6e0c181e1b83060746e159823da856608a6a1598215a85660806a11d81e9a83060786a0c181d1a8000000000ad823da42b608a690ad8215a42b6080690a581e9a425608f6409582299025608564095820190000000000a179a59025608f6109582298425608561095820184000000000a179a58424606561,0x83182462e0c6091868318232195f4d908057d362e015f4d868057d8241e95f608b7a57d8219e92260807a3d18241e0f4608b783d18219e0d44d807835181e9e0f46090743d1822dd0f46086743513601d0d4607a7430581e5d06a60906e1a9822db86a60866e1213601b848607a6e0c581e1b83160746e1a98241a86a608b6a1a98219a8484d806a12181e9a83160786a0c581d1a8000000000b18241a42c608b690b18219a42b4c80690ad79e9a42739906509ce62d9427398665000000000255f7a650a931a5942741906109d062d84274186610953a0184000000000a979a58426606561,0x6e9824229ba6090856e9822e15ba6090806e9822e01ba60868048d823de923608a7a48d8215e92360807a399823de0e6608a783998215e0e660807835581e9e0e6608f743998229d0e66085743998201d0d5607a7430981e5d057608f6e15d8229b85760856e15d8201b849607a6e0c981e1b83260746e15d823da857608a6a15d8215a85760806a12581e9a83260786a0c981d1a800000000089723da4225c8a690897215a4225c80690000000002a4e8f640a93a29902a4e85640a93a019028607a6408d79a5902a4e8f610a93a29842a4e85610a93a018428607a6108d79a58400000000,0x491823e2524608f84491822a1124608f7f4918229fd2460857f491823de924608a7a4918215e92460807a4018239e5006089794018211e500607f7940181e9e488608e732218225cc8860847322181fdcc88607a7321181e5cc88608e6f2218225bc8860846f22181fdbc88607a6f21181e5bc7b60746f1298239a84a60896a1298211a84a607f6a12981e9a83360796a000000000000000000c98239a4326089690c98211a432607f690c981e9a42e608e640b98225902e6084640b981fd902e607a640b581a5902e608e610b98225842e6084610b981fd842e607a610b581a58400000000,0x6ed824229bb6090856ed822e15bb6090806ed822e01bb608680495823de925608a7a4958215e92560807a41d823de507608a7941d8215e50760807940581e9e49a608f732698229cc9a6085732698201cc89607a7321581e5cc9a608f6f2698229bc9a60856f2698201bc89607a6f21581e5bc7c60746f161823da858608a6a1618215a85860806a12d81e9a83460796a000000000000000000c5823da031608a680c58215a0316080680c181e9a031608f650c5822994316085650c582019430607a650c975a5942f608f610bd8229842f6085610bd820184000000000b981a1842e606561,0x499823e2526608f84499822a1126608f7f4998229fd2660857f499823de926608a7a4998215e92660807a2298239dc8a6089772298211dc8a607f7722981e9dc8a608e732298225cc8a60847322981fdcc8a607a731f581e1cc8a608e6f2298225bc8a60846f22981fdbc8a607a6f1f581e1bc7d60746f1318239a84c60896a1318211a84c607f6a13181e9a800000000000000000000000000d182399c346089670d182119c34607f670d181e99c34608e640d1822590346084640d181fd9034607a640cd81a19034608e610d1822584346084610d181fd8434607a610cd81a18433606561,0x6f1824229bc6090856f1822e15bc6090806f1822e01bc60868049d823de927608a7a49d8215e92760807a26d823ddc9b608a7726d8215dc9b60807722d81e9dc9b608f7326d8229cc9b60857326d8201cc8b607a7334165e1cc9b608f6f26d8229bc9b60856f26d8201bc8b607a6f34165e1bcd059746f165823da859608a6a1658215a85960806a0000000004460776a11181cda844606f6a1393a3da04e4e8a681393a15a04e4e80680e981e9a04e4e8f651393a29944e4e85651393a01943a607a650e181a5944d4e8f611353a29844d4e85611353a018435607a6100000000000000000,0x6f5824229bd6090856f5822e15bd6090806f5822e01bd6086804a1823de928608a7a4a18215e92860807a271823ddc9c608a772718215dc9c60807723181e9dc9c608f732718229cc9c6085732718201cc8c607a7334565e1cc9c608f6f2718229bc9c60856f2718201bc8c607a6f34565e1bcd159746f169823da85a608a6a1698215a85a60806a0000000004560776a11581cda845606f6a105823da441608a691058215a4416080690fd81e9a43d608f650f58229943d6085650f58201943b607a650e97da59436608f610d9822984366085610d9820184000000000d581a58400000000,0x83582462e0d609186835823219be6090806f9822e01be6086805818241e960608b7a5818219e92960807a2ad8241dcab608b772ad8219dc9d60807723581e9dcab6090732ad822dccab6086732758201cc8d607a7334965e1ccab60906f2ad822dbcab60866f2758201bc8d607a6f34965e1bcd259746f1ad8241a86b608b6a1ad8219a85b60806a0000000004660776a11981cda846606f6a0f98241a03e608b680f98219a0504e80680f181e9a03e6090650f9822d943e6086651413a01943c607a650e581a594376090610dd822d8437608661000000000000000000d981a18436606561,0x6fd824229bf6090856fd822e15bf6090806fd822e01bf6086804a9823de92a608a7a4a98215e92a60807a279823ddc9e608a772798215dc9e60807723981e9dc9e608f732798229cc9e6085732798201cc8e607a7334d65e1cc9e608f6f2798229bc9e60856f2798201bc8e607a6f34d65e1bcd359746f171823da85c608a6a1718215a85c60806a0000000004760776a11d81cda847606f6a109823da442608a691098215a44260806910181e9a43c608f640f18229903c6085640f1820190000000000fd79a5903c608f610f18229843c6085610f1820184000000000fd79a5843b606561,0x83982462e0e609186839823219c0609080701822e01c06086805858241e961608b7a5858219e92b60807a2b18241dcac608b772b18219dc9f60807723d81e9dcac6090732b1822dccac60867327d8201cc8f607a7335165e1ccac60906f2b1822dbcac60866f27d8201bc8f607a6f35165e1bcd459746f1b18241a86c608b6a1b18219a85d60806a0000000004860776a12181cda848606f6a10d8241a443608b6910d8219a4544c806910979e9a466399065198e62d94663986650000000003c5f7a6514d31a5943e4190610f9062d843e4186611413a01840000000010579a5843d606561,0x705824229c1609085705822e15c1609080705822e01c16086804b1823de92c608a7a4b18215e92c60807a281823ddca0608a772818215dca060807724181e9dca0608f732818229cca06085732818201cc90607a7335565e1cca0608f6f2818229bca060856f2818201bc90607a6f35565e1bcd559746f179823da85e608a6a1798215a85e60806a0000000004960776a12581cda849606f6a0e5723da4395c8a690e57215a4395c8069000000000534e8f6414d3a2990534e856414d3a01903f607a640e979a590534e8f6114d3a2984534e856114d3a01843f607a610e979a58400000000,0x709824229c2609085709822e15c2609080709822e01c26086804b5823de92d608a7a4b58215e92d60807a39d823de0e7608a7839d8215e0e760807835981e9e0e7608f7439d8229d0e760857439d8201d0d6607a7430d81e5d0a1608f6f2858229bca160856f2858201bc91607a6f2216de1bc885b746f17d823da85f608a6a17d8215a85f60806a0000000004a60786a12981d1a80000000015d3a3da4574e8a6915d3a15a4574e806912581e9a4554e8f641553a2990554e85641553a019045607a6411181a590554e8f611553a2984554e85611553a018445607a6111181a58400000000,0x70d824229c360908570d822e15c360908070d822e01c36086804b9823de92e608a7a4b98215e92e60807a3a1823de0e8608a783a18215e0e860807835d81e9e0e8608f743a18229d0e86085743a18201d0d7607a7431181e5d0a2608f6f2898229bca260856f2898201bc92607a6f2256de1bc895b746f181823da860608a6a1818215a86060806a0000000004b60786a12d81d1a800000000121823da048608a681218215a04860806811d81e9a048608f651218229944860856512182019447607a6512575a59446608f61119822984466085611198201840000000011581a18445606561,0x711824229c4609085711822e15c4609080711822e01c46086804bd823de92f608a7a4bd8215e92f60807a421823de508608a794218215e50860807940981e9e4a3608f7328d8229cca360857328d8201cc93607a7321981e5cca3608f6f28d8229bca360856f28d8201bc93607a6f21981e5bc7e60746f185823da861608a6a1858215a86160806a0000000004c60796a000000000000000001613a3d9c584e8a671613a159c584e806712d81e99c584e8f641613a2990584e85641613a01904b607a6412981a190584e8f611613a2984584e85611613a01844b607a6112981a1844a606561,0x83d82462e0f60918683d823219c5609080715822e01c56086805898241e962608b7a5898219e93060807a2b58241dcad608b772b58219dca46080772716de9dcad6090732b5822dccad6086732918201cc9c5b7a7339165e1ccad60906f2b5822dbcad60866f2918201bc9c5b7a6f39165e1bce459746f1b58241a86d608b6a1b58219a80000000016981e9a85560776a15581cda855606f6a19d0641a467418b6919d0619a45360806914581e9a465419065195062d94654186650f53601944f607a651397da59462419061189062d84624186610d93a01840000000013581a58400000000,0x84182462e10609186841823219c6609080719822e01c660868058d8241e963608b7a58d8219e93160807a2b98241dcae608b772b98219dca56080772796de9dcae6090732b9822dccae6086732958201cc9e5b7a7339565e1ccae60906f2b9822dbcae60866f2958201bc9e5b7a6f39565e1bce559746f1b98241a86e608b6a1b98219a80000000017181e9a85660776a15981cda856606f6a1a10641a468418b691a10619a45460806914981e9a464419064191062d90644186641418201900000000014579a59064419061191062d84644186611418201840000000014579a5844f606561,0x84582462e11609186845823219c760908071d822e01c76086805918241e964608b7a5918219e93260807a2bd8241dcaf608b772bd8219dca66080772816de9dcaf6090732bd822dccaf6086732998201cca05b7a7339965e1ccaf60906f2bd822dbcaf60866f2998201bca05b7a6f39965e1bce659746f1bd8241a86f608b6a1bd8219a80000000017981e9a85760776a15d81cda857606f6a18cfe41a4633f8b6918cfe19a4394b8069000000000672f906419cbe2d90672f86641053a019051607a6413979a590672f906119cbe2d84672f86611053a018451607a6113979a58400000000,0x84982462e12609186849823219c8609080721822e01c86086805958241e965608b7a5958219e93360807a3d58241e0f5608b783d58219e0e960807836181e9e0f56090743d5822dd0f56086743a58201d0d8607a7431581e5d0b060906f2c1822dbcb060866f29d8201bca25b7a6f2696de1bc9a5b746f1c18241a870608b6a1c18219a80000000018181e9a85860786a16181d1a8000000001a90641a06a418b681a90619a0484d806815981e9a06a4190651a9062d946a41866512136019456607a6515d75a594694190611a5062d84694186611193a01840000000015581a18455606561,0x84d82462e1360918684d8232196660907f599822dfd6660867f5998241e966608b7a5998219e93460807a2c58241dcb1608b772c58219dc94607f7725181e9dcb16090732c5822dccb160867325181fdcc94607a731fd81e1ccb160906f2c5822dbcb160866f25181fdbc94607a6f1fd81e1bc7f60746f1c58241a871608b6a1c58219a8000000000000000005f60776a17d81cda85f606f6a1bcbe41a46f2f8b691bcbe19a45e607f6917981e9a46d2f90641b4be2d906d2f866416981fd905a607a6416581a5906d2f90611b4be2d846d2f866116981fd845a607a6116581a58400000000,0x85182462e14609186851823219c9609080725822e01c960868059d8241e967608b7a59d8219e93560807a2c98241dcb2608b772c98219dca860807725581e9dcb26090732c9822dccb26086732a18201cc95607a7320181e1ccb260906f2c9822dbcb260866f2a18201bc95607a6f20181e1bc8060746f1c98241a872608b6a1c98219a8000000000000000006060776a18181cda860606f6a1b10641a06c418b681b10619a05d60806817181e9a06c4190651b1062d946c4186651758201945c607a6517975a5946b4190611ad062d846b41866116d8201840000000016981a1845a606561,0x85582462e156091868558232196860907f5a1822dfd6860867f5a18241e968608b7a5a18219e93660807a3d98241e0f6608b783d98219e0d9607f7836581e9e0f66090743d9822dd0f660867436581fdd0d9607a7431981e5d0b360906f2cd822dbcb360866f25981fdbc96607a6f20581e1bc8160746f1cd8241a873608b6a1cd8219a8000000000000000006160786a18581d1a8000000001c0be419c702f8b671c0be199c60607f6718181e99c702f90641c0be2d90702f866418181fd9060607a6417d81a190702f90611c0be2d84702f866118181fd8460607a6117d81a1845f606561,0x8fd824a32166091868598232199b60917f66d8231fd6960867f66d8245e99b608c7a5a58219e93760807a2e18245dcb8608c772d18219dcab5b7f772ad6de9dcb86091732e18231ccb46086732ad6dfdccab5b7a733cd65e1ccb860916f2e18231bcb460866f2ad6dfdbcab5b7a6f3cd65e1bcf359746f1dd8245a877608c6a0000000006b607f6a1ad81e9a86960776a1a581cda869606f6a1d48a45a075228c681998219a064607f6819181e9a0752291651d48a31946660866519181fd9464607a6518d81a594740e91611d03a3184372f86610000000000000000018981a18462606561,0x901824a321760918685d8232199c4d91806713632016a4d86806718245e99c608c7a5a98219e93860807a2e58245dcb9608c772d58219dcac4980772b16de9dcb96091732e58231ccb56086732b12601ccac5b7a733d165e1ccb960916f2e58231bcb560866f2b12601bcac5b7a6f3d165e1bcf459746f1e18245a878608c6a0000000006c4d806a1b181e9a86a60776a1a981cda86a606f6a1d88a45a476228c6910cb219a4684c80691a179e9a4751491651d45231943e268665000000000645f7a6519d31a594751b91611d46e31843e2f86611913a01840000000019d79a58465606561,0x905824a31f46091857d1823215f46091807d1823201ca6086806758245e99d608c7a4e58215e93960807a2e98245dcba608c772a58215dca960807725d81e9dcba6091732e98231cca96085732a58201cc97607a7320981e1ccba60916f2e98231bca960856f2a58201bc97607a6f20981e1bc8260746f1e58245a879608c6a000000000000000001c981e9a87060776a1c181cda870606f6a1e06e45a0781b8c681b13615a06c4d80681b981e9a0781b91651e06e31946c4d85651b13601946e607a651bd75a594771b91611dc6e31846b4e85611ad3a0184000000001b581a1846d606561,0x909824a319e6091846798232119e60917f6798231fd3a60857f6798245e99e608c7a4e98215e93a60807a2ed8245dcbb608c772618211dc98607f7726181e9dcbb6091732ed8231cc9860847326181fdcc98607a7320d81e1ccbb60916f2ed8231bc9860846f26181fdbc98607a6f20d81e1bc8360746f1e98245a87a608c6a000000000000000000000000007360776a1cd81cda873606f6a1e43a459c790e8c671c982119c72607f671c981e99c790e91641e43a3190726084641c981fd9072607a641c581a190790e91611e43a3184726084611c981fd8472607a611c581a18471606561,0x4ed823e253b608f844ed822a113b608f7f4ed8229fd3b60857f4ed823de93b608a7a4ed8215e93b60807a40d8239e50360897940d8211e503607f7940d81e9e47e608e721f98225c87e6084721f981fdc87e607a721f581e5c87e608e6e1f98225b87e60846e1f981fdb87e607a6e1f581e5b8000000001f98239a87e60896a1f98211a87e607f6a1f981e9a87d60796a000000000000000001f182399c7c6089671f182119c7c607f671f181e99c7c608e641f18225907c6084641f181fd907c607a641ed81a1907c608e611f18225847c6084611f181fd847c607a611ed81a1847b606561,0x86182462e186091868618232196b60907f5ad822dfd6b60867f5ad8241e96b608b7a5ad8219e93c60807a4318241e50c608b794318219e504607f7941181e9e4b66090732d9822dccb660867326581fdcc99607a7321d81e5ccb660906f2d9822dbcb660866f26581fdbc99607a6f21d81e5bc0000000020d8241a883608b6a20d8219a800000000000000000c652796a20581cda881606f6a208be419c822f8b67208be199c80607f6720181e99c822f9064208be2d90822f866420181fd9080607a641fd81a190822f9061208be2d84822f866120181fd8480607a611fd81a1847f606561,0x4f5823e253d608f844f5822a113d608f7f4f58229fd3d60857f4f5823de93d608a7a4f58215e93d60807a3695a39e4da5689793695a11e4da567f7936959e9e4da608e743698225d0da60847436981fdd0da607a7431d81e5d086568e6f2195a25bc8656846f21959fdbc86567a6f0000000007d5b746f2198239a88660896a2198211a886607f6a21981e9a87d57796a0000000000000000021582399c8560896721582119c85607f6721581e99c85608e642158225908560846421581fd9085607a6421181a19085608e612158225848560846121581fd8485607a6121181a18484606561,0x72d824229cb60908572d822e15cb60908072d822e01cb6086804f9823de93e608a7a4f98215e93e60807a425823de509608a794258215e50960807941581e9e4ea608f743a98229d0ea6085743a98201d0db607a7436969e5d0815b8f6f2056e29bc815b856f2056e01bc0000000021959e5bc7e5b746f28d3a3da8a34e8a6a28d3a15a8a34e806a24d81e9a88a60796a000000000000000002693a3d9c9a4e8a672693a159c9a4e806722581e99c9a4e8f642693a29909a4e85642693a019089607a6422181a1909a4e8f612693a29849a4e85612693a018489607a6122181a18488606561,0x731824229cc609085731822e15cc609080731822e01cc6086804fd823de93f608a7a4fd8215e93f60807a3ad823de0eb608a783ad8215e0eb60807837181e9e0eb608f743ad8229d0eb6085743ad8201d0dc607a7432181e5d094608f6e2518229b89460856e2518201b80000000035969e1b8d65a746e251823da894608a6a2518215a89460806a000000000d65a786a35969d1a891606f6a2993a3da4a64e8a692993a15a4a64e806924181e9a4a44e8f642913a2990a44e85642913a01908c607a6422d81a590a44e8f612913a2984a44e85612913a01848c607a6122d81a58400000000,0x735824229cd609085735822e15cd609080735822e01cd608680501823de940608a7a5018215e94060807a3b1823de0ec608a783b18215e0ec60807837581e9e0ec608f743b18229d0ec6085743b18201d0dd607a7432581e5d095608f6e2558229b89560856e2558201b80000000035d69e1b8d75a746e255823da895608a6a2558215a89560806a000000000d75a786a35d69d1a892606f6a23d823da08f608a6823d8215a08f60806823981e9a08f608f6523d8229948f60856523d8201948e607a6524175a5948d608f612358229848d6085612358201840000000023181a1848c606561,0x739824229ce609085739822e15ce609080739822e01ce608680505823de941608a7a5058215e94160807a3b5823de0ed608a783b58215e0ed60807837981e9e0ed608f743b58229d0ed6085743b58201d0de607a7432981e5d096608f6e2598229b89660856e2598201b80000000024d81e1b89360746e259823da896608a6a2598215a89660806a0000000009360786a24d81d1a80000000029d3a3d9ca74e8a6729d3a159ca74e806724981e99ca74e8f6429d3a2990a74e856429d3a019092607a6424581a190a74e8f6129d3a2984a74e856129d3a018492607a6124581a18491606561,0x86582462e19609186865823219cf60908073d822e01cf6086805b18241e96c608b7a5b18219e94260807a3dd8241e0f7608b783dd8219e0ee60807837d81e9e0f76090743dd822dd0f76086743b98201d0df607a7441155e5d0b760906f2dd822dbcb760866f2a98201bc0000000026581e1bc9960746f2618241a898608b6a2618219a800000000000000000d95a786a36569d1a896606f6a2a4be419ca92f8b672a4be199ca84e806725581e99ca92f90642a4be2d90a92f86642a13a019095607a6425181a190a92f90612a4be2d84a92f86612a13a018495607a6125181a18494606561,0x86982462e1a6091868698232196d4a90805b52a2e016d4a86805b58241e96d608b7a5b58219e94360807a3e18241e0f8608b783e18219e0eb4880783ad69e9e0f86090743e1822dd0f86086743ad2201d0eb5a7a7432d81e5d0b135906f2c4d62dbcb135866f000000000945b7a6f39d21e1bce748746f2c50641a8b1418b6a2c50619a8944e806a000000000e75a786a39d69d1a8a1606f6a2bcbe41a4af2f8b692bcbe19a4a04a806928181e9a4ad2f90642b4be2d90ad2f86642712a01909c607a6426d81a590ad2f90612b4be2d84ad2f86612712a01849c607a6126d81a58400000000,0x86d82462e1b60918686d823219d0609080741822e01d06086805b98241e96e608b7a5b98219e94460807a3e58241e0f9608b783e58219e0ef6080783b169e9e0f96090743e5822dd0f96086743bd8201d0ec5a7a7433181e5d0975b906f25d6e2dbc975b866f000000000955b7a6f36165e1bcd859746f2c90641a8b2418b6a2c90619a8a860806a000000000e85a786a3a169d1a8a2606f6a2b10641a0ac418b682b10619a09f60806827981e9a0ac4190652b1062d94ac41866527d8201949e607a6528175a594ab4190612ad062d84ab4186612758201840000000027181a1849c606561,0x87182462e1c6091868718232196f4a90805bd2a2e016f4a86805bd8241e96f608b7a5bd8219e94560807a3e98241e0fa608b783e98219e0e04a807838181e9e0fa6090743e9822dd0fa6086743812a01d0e0607a7433581e5d0b335906f2ccd62dbcb335866f000000000965b7a6f28d29e1bca34a746f2cd0641a8b3418b6a2cd0619a8964e806a000000000a360786a28d81d1a8000000002c0be419cb02f8b672c0be199ca24a806728981e99cb02f90642c0be2d90b02f86642892a0190a2607a6428581a190b02f90612c0be2d84b02f86612892a0184a2607a6128581a184a1606561,0x87582462e1d609186875823219d1609080745822e01d16086805c18241e970608b7a5c18219e94660807a3ed8241e0fb608b783ed8219e0f06080783bd61e9e0fb6090743ed822dd0fb6086743c18201d0ef587a7433981e5d0a960906e2a5822db8a960866e000000000a8607a6e3a569e1b8e95a746e2a58241a8a9608b6a2a58219a8000000002a181e9a8e95a786a3a569d1a8a7606f6a2d50641a0b5418b682d50619a08f4d806829581e9a0b54190652d5062d94b541866523d360194a5607a6529975a594b44190612d1062d84b44186612353a01840000000029181a184a4606561,0x90d824a31f53e91867d4fa3219f56091807d5823201d260868067d8245e99f608c7a51cfa19e94760807a3f98245e0fe608c783ecf619e0fb5a80783e561e9e0fe6091743f98231d0fb3d86743ed6a01d0f9587a7433d81e5d0ba1f916f2e87e31bc000000002a56e01bcb23e7a6f3d4f5e1bcf53d746f2e88a45a8ba228c6a2a50619a8000000002c981e9a8f55a786a3d569d1a8b0606f6a2e46e45a0b91b8c682b0aa19a0ac4d80682b981e9a0b91b91652e46e3194ac2a86652b1360194ae607a652bd75a594b81b91612e06e3184ab2b86612ad3a0184000000002b581a184ad606561,0x911824a321e609186879823219a060917f6818231fd7160867f6818245e9a0608c7a5c58219e94860807a3fd8245e0ff608c783f18219e0f75a7f783dd69e9e0ff6091743fd8231d0fc6086743dd69fdd0f75a7a7443155e5d0bc60916f2f18231bc000000002dd81fdbcb7607a6f2d981e1bcb660746f2ec8a45a8bb228c6a260be19a800000000000000000f65a786a3d969d1a8b3606f6a2e83a459cba0e8c6725cbe199cb2607f672c981e99cba0e91642e83a3190972f86642c981fd90b2607a642c581a190ba0e91612e83a3184972f86612c981fd84b2607a612c581a184b1606561,0x525823e2549608f84525822a1149608f7f5258229fd4960857f525823de949608a7a5258215e94960807a30d4639e0c351897830d4611e0c3517f7830d45e9e0c3518e7430d4625d0c351847430d45fdd0c3517a74000000000c3608e6e30d8225b8c360846e30d81fdb8c3607a6e21169e1b8845a746e30d8239a8c360896a30d8211a8c3607f6a30d81e9a8845a786a21169d1a8000000003098239a4c26089693098211a4c2607f6930981e9a4be608e642f9822590be6084642f981fd90be607a642f581a590be608e612f9822584be6084612f981fd84be607a612f581a58400000000,0x74d824229d360908574d822e15d360908074d822e01d3608680529823de94a608a7a5298215e94a60807a315463de0c5518a783154615e0c551807831145e9e0c5518f743154629d0c55185743154601d0c4517a74000000000c5608f6e3158229b8c560856e3158201b8c4607a6e21569e1b8855a746e315823da8c5608a6a3158215a8c560806a31181e9a8855a786a21569d1a800000000305823da0c1608a683058215a0c160806830181e9a0c1608f65305822994c1608565305820194c0607a6530975a594bf608f612fd822984bf6085612fd820184000000002f981a184be606561,0x751824229d4609085751822e15d4609080751822e01d460868052d823de94b608a7a52d8215e94b60807a3c5823de0f1608a783c58215e0f160807838581e9e0f1608f743c58229d0f16085743c58201d0e1607a74000000000cd608f6f3358229bccd60856f3358201bcca607a6f36965e1bcda59746f319823da8c6608a6a3198215a8c660806a000000000865a786a21969d1a8000000003153a3d9cc54e8a673153a159cc54e806731181e99cc54e8f643153a2990c54e85643153a0190c4607a6430d81a190c54e8f613153a2984c54e85613153a0184c4607a6130d81a184c3606561,0x755824229d5609085755822e15d5609080755822e01d5608680531823de94c608a7a5318215e94c60807a3c9823de0f2608a783c98215e0f260807838981e9e0f2608f743c98229d0f26085743c98201d0e2607a7400000000104558f6e4115629b90455856e4115601b8000000004154de1b90553746e411563da904558a6a4115615a90455806a0000000010553786a4154dd1a8ca606f6a3393a3d9cce4e8a673393a159cce4e806732581e99cce4e8f643393a2990ce4e85643393a0190c9607a6432181a190ce4e8f613393a2984ce4e85613393a0184c9607a6132181a184c8606561,0x87d82462e1f60918687d823219724a90805c92a2e01724a86805c98241e972608b7a5c98219e94d60807a3f58241e0fd608b783f58219e0e34a807838d81e9e0fd6090743f5822dd0fd60867438d2a01d0e3607a740000000010c31906f430c62dbd0c31866f00000000104547a6f42515e1bd0945746f430ee41a90c3b8b6a430ee19a90446806a0000000010953786a4254dd1a8cd606f6a33cbe419ccf2f8b6733cbe199ccc4a806733181e99ccf2f906433cbe2d90cf2f86643312a0190cc607a6432d81a190cf2f906133cbe2d84cf2f86613312a0184cc607a6132d81a184cb606561,0x759824229d6609085759822e15d6609080759822e01d6608680539823de94e608a7a5398215e94e60807a32d463de4cb518a7932d4615e4cb51807932145e9e47f588f741fd6229d07f5885741fd6201d00000000030d45e5d0e74e8f6e39d3a29b8e74e856e39d3a01b8d6607a6e4015de5b8885a746e39d3a3da8e74e8a6a39d3a15a8e74e806a35981e9a90057796a22169d1a8000000003993a3da4e64e8a693993a15a4e64e806935581e9a4e44e8f643913a2990e44e85643913a0190d1607a6434181a590e44e8f613913a2984e44e85613913a0184d1607a6134181a58400000000,0x75d824229d760908575d822e15d760908075d822e01d760868053d823de94f608a7a53d8215e94f60807a331463de4cc518a793314615e4cc51807932545e9e480588f742016229d0805885742016201d00000000031145e5d0d8608f6e3618229b8d860856e3618201b8d7607a6e4055de5b8895a746e361823da8d8608a6a3618215a8d860806a35d81e9a90157796a22569d1a800000000351823da0d4608a683518215a0d460806834d81e9a0d4608f65351822994d4608565351820194d3607a6535575a594d2608f61349822984d26085613498201840000000034581a184d1606561,0x761824229d8609085761822e15d8609080761822e01d8608680541823de950608a7a5418215e95060807a38d463de4e3518a7938d4615e4e351807938945e9e499588f742656229d0995885742656201d00000000038581e5d0e0608f6f3818229bce060856f3818201bcde607a6f41559e5bcdb5b746f365823da8d9608a6a3658215a8d960806a0000000010257796a24d69d1a8000000003a53a3d9ce94e8a673a53a159ce94e806735d81e99ce94e8f643a53a2990e94e85643a53a0190d7607a6435981a190e94e8f613a53a2984e94e85613a53a0184d7607a6135981a184d6606561,0x765824229d9609085765822e15d9609080765822e01d9608680545823de951608a7a5458215e95160807a429823de50a608a794298215e50a60807941981e9e4df608f7237d8229c8df60857237d8201c80000000038965e5c8df608f6e37d8229b8df60856e37d8201b80000000038965e5b8de60736e37d823da8df608a6a37d8215a8df60806a000000000e259796a37981cda8de606f6a3c13a3d9cf04e8a673c13a159cf04e806737581e99cf04e8f643c13a2990f04e85643c13a0190dd607a6437181a190f04e8f613c13a2984f04e85613c13a0184dd607a6137181a184dc606561,0x88182462e20609186881823219da609080769822e01da6086805cd8241e973608b7a5cd8219e95260807a33d4641e4cf518b7933d4619e4ce5180793313de9e482589074209622dd08258867400000000080587a7431545e5d0f541906e3d5062db8f541866e3a58201b8e8607a6e41d5de5b89a5a746e3d50641a8f5418b6a3d50619a8e960806a3a181e9a90757796a26969d1a8000000003d10641a0f4418b683d10619a0d44d806839581e9a0f44190653d1062d94f4418665351360194e5607a6539975a594f34190613cd062d84f34186613493a01840000000039181a184e4606561,0x88582462e21609186885823219db60908076d822e01db6086805d18241e974608b7a5d18219e95360807a3f4c241e4fd308b793f4c219e4f243807938d3de9e4b63390742d8ce2dd0b633867400000000099587a743c581e5d0fa41906f3e9062dbcfa41866f3812a01bced607a6f42559e5bcea5b746f3d90641a8f6418b6a3d90619a8d94e806a0000000010857796a28d69d1a8000000003d4be419cf52f8b673d4be199cd84e80673a181e99cf52f90643d4be2d90f52f86643613a0190e8607a6439d81a190f52f90613d4be2d84f52f86613613a0184e8607a6139d81a184e7606561,0x88982462e22609186889823219dc609080771822e01dc6086805d58241e975608b7a5d58219e95460807a4358241e50d608b794358219e50b6080794295de9e4fc3390743f0ce2dd0fc338674000000000df587a743c981e5d0f741906e3dd062db8f741866e3b98201b80000000038d65e5b8e05a746e3dd0641a8f7418b6a3dd0619a8ee60806a000000000e359796a38169d1a8ed606f6a3ecbe419cfb2f8b673ecbe199cef4780673b181e99cfb2f90643ecbe2d90fb2f86643bd1e0190ec607a643ad81a190fb2f90613ecbe2d84fb2f86613bd1e0184ec607a613ad81a184eb606561,0x915824a31a1289186684a23219a14a91806852a3201553486806858245e9a1608c7a554a219e95560807a4398245e50e608c794349e19e50d44807943549e9e4ff0f91743fc3e31d0000000003dcca01d0f73c7a743f581e5d0ff13916f3fc4e31bcf723866f000000000f75b7a6f3f4a1e5bcfa34746f3fc6e45a8ff1b8c6a3dca619a8f74e806a000000000fd34796a3e8a1d1a8fa606f6a3f83a459cfe0e8c673e4a2199cf94a80673e581e99cfe0e91643f83a3190f92886643e52a0190f9607a643e181a190fe0e91613f83a3184f92886613e52a0184f9607a613e181a184f8606561,0x775824229dd609085775822e15dd609080775822e01dd608680559823de956608a7a5598215e95660807a21d423de487508a7921d4215e487508079000000001094e8f734253a29cd094e85734253a01cd05607a7336959e5cd094e8f6f4253a29bd094e856f4253a01bd05607a6f36959e5bd0360746f4213a3da9084e8a6a4213a15a9084e806a40981e9a88a52796a0000000000000000041d3a3d9d074e8a6741d3a159d074e806740581e99d074e8f6441d3a2991074e856441d3a019101607a6440181a191074e8f6141d3a2985074e856141d3a018501607a6140181a18500606561,0x88d82462e2360918688d8232197660907f5d9822dfd7660867f5d98241e976608b7a5d98219e8000000006f0be41d9bc2f8b766f0be19d927607f7649d81e9d9bc2f90726f0be2dc9bc2f867249d81fdc927607a7247981ddc9bc2f906e6f0be2db9bc2f866e49d81fdb927607a6e47981ddb91e60736e6f0be41a9bc2f8b6a6f0be19a927607f6a49d81e9a91e60776a47981cda91e606f6a6c4be41a1b12f8b686c4be19a114607f6845181e9a1b12f90656c4be2d95b12f866545181fd9514607a6544981a595b02f90616c0be2d85b02f866143d81fd850f607a6100000000000000000,0x89182462e24609186891823219de609080779822e01de6086805dd8241e977608b7a5dd8219e8000000005890641d962418b765890619d9306080764a181e9d962419072589062dc9624186724c18201c928607a7247d81ddc96241906e589062db96241866e4c18201b928607a6e47d81ddb91f60736e5890641a962418b6a5890619a93060806a4a181e9a91f60776a47d81cda91f606f6a5710641a55c418b695710619a51b60806946581e9a55a419065569062d955a41866545d82019515607a654517da5955741906155d062d85574186614418201840000000043d81a58400000000,0x89582462e256091868958232197860907f5e1822dfd7860867f5e18241e978608b7a5e18219e8000000004dd8241d937608b764dd8219d929607f764a581e9d9376090724dd822dc9376086724a581fdc929607a7248181ddc93760906e4dd822db93760866e4a581fdb929607a6e48181ddb92060736e4dd8241a937608b6a4dd8219a929607f6a4a581e9a92060776a48181cda920606f6a4618241a118608b684618219a116607f6845981e9a118609065461822d951860866545981fd9516607a6544d81a59511609061445822d85116086610000000000000000044181a18510606561,0x89982462e26609186899823219df60908077d822e01df6086805ed8241e97b608b7a5ed8219e80000000058d0641d963418b7658d0619d9316080764a981e9d96341907258d062dc9634186724c58201c92a607a7248581ddc96341906e58d062db96341866e4c58201b92a607a6e48581ddb92160736e58d0641a963418b6a58d0619a93160806a4a981e9a92160776a48581cda921606f6a5750641a55d418b695750619a51c60806946981e9a559419064565062d91594186644598201900000000046579a59159419061565062d85594186614598201840000000046579a58515606561,0x89d82462e2760918689d8232197c4d90805f1362e017c4d86805f18241e97c608b7a5f18219e8000000004e18241d938608b764e18219d92b4d80764ad81e9d9386090724e1822dc9386086724ad3601c92b607a7248981ddc93860906e4e1822db93860866e4ad3601b92b607a6e48981ddb92260736e4e18241a938608b6a4e18219a92b4d806a4ad81e9a92260776a48981cda922606f6a4758241a51d608b694758219a51c4c806947179e9a55b39906556ce62d955b398665000000001165f7a6546d31a5955b41906156d062d855b4186614593a01840000000046d79a58517606561,0x8a182462e286091868a1823219e0609080781822e01e06086805fd8241e97f608b7a5fd8219e8000000005910641d964418b765910619d9326080764b181e9d964419072591062dc9644186724c98201c92c607a7248d81ddc96441906e591062db96441866e4c98201b92c607a6e48d81ddb92360736e5910641a964418b6a5910619a93260806a4b181e9a92360776a48d81cda923606f6a560fe41a5583f8b69560fe19a5135c8069000000001b62f90646d8be2d91b62f866446d3a019119607a6445179a591b62f90616d8be2d85b62f866146d3a018519607a6145179a58400000000,0x8a582462e296091868a58232198160907f605822dfd8160867f6058241e981608b7a6058219e800000000758be41e1d62f8b78758be19e14e607f7853981e9e1d62f9074758be2dd1d62f867453981fdd14e607a7452581e5d1c22f906e708be2db9c22f866e4b581fdb92d607a6e49181e1b92460746e708be41a9c22f8b6a708be19a92d607f6a4b581e9a92460786a49181d1a8000000006e8be41a5ba2f8b696e8be19a523607f6948d81e9a5b82f90646e0be2d91b82f866447d81fd911f607a6447981a591b82f90616e0be2d85b82f866147d81fd851f607a6147981a58400000000,0x8a982462e2a6091868a9823219e1609080785822e01e16086806098241e982608b7a6098219e8000000005cd0641e173418b785cd0619e15260807853d81e9e1734190745cd062dd1734186745498201d14f607a7452981e5d16541906e595062db96541866e4cd8201b92e607a6e49581e1b92560746e5950641a965418b6a5950619a93360806a4b981e9a92560786a49581d1a80000000057d0641a15f418b6857d0619a12260806848581e9a15f41906557d062d955f41866548982019521607a6548d75a5955e419061579062d855e4186614818201840000000047d81a1851f606561,0x8ad82462e2b6091868ad8232198460907f611822dfd8460867f6118241e984608b7a6118219e800000000774be41e5dd2f8b79774be19e556607f7955981e9e5cb2f907372cbe2dcdcb2f86734f981fdcd3e607a734f581e5cdcb2f906f72cbe2dbdcb2f866f4f981fdbd3e607a6f4f581e5bd3b60746f710be41a9c42f8b6a710be19a92f607f6a4bd81e9a92660796a000000000000000006ecbe419dbb2f8b676ecbe199d25607f6749581e99dbb2f90646ecbe2d91bb2f866449581fd9125607a6449181a191bb2f90616ecbe2d85bb2f866149581fd8525607a6149181a18524606561,0x8b182462e2c6091868b1823219e2609080789822e01e26086806158241e985608b7a6158219e8000000005b50641dd6d418b775b50619dd436080774fd81e9dd6d4190735b5062dcd6d41867350d8201cd3f607a7353965e1cd6d41906f5b5062dbd6d41866f50d8201bd3f607a6f53965e1bd4e59746f5990641a966418b6a5990619a93460806a0000000012d60776a4b581cda92d606f6a71cbe41a5c72f8b6971cbe19a5324e80694b181e9a5c52f9064714be2d91c52f86644c13a019128607a6449d81a591c52f9061714be2d85c52f86614c13a018528607a6149d81a58400000000,0x8b582462e2d6091868b5823219e360908078d822e01e36086806198241e986608b7a6198219e8000000005b90641dd6e418b775b90619dd4460807750181e9dd6e4190735b9062dcd6e4186735118201cd40607a7353d65e1cd6e41906f5b9062dbd6e41866f5118201bd40607a6f53d65e1bd4f59746f59d0641a967418b6a59d0619a93560806a0000000012e60776a4b981cda92e606f6a5850641a161418b685850619a12b6080684a981e9a161419065585062d95614186654ad8201952a607a654b175a59560419061581062d85604186614a5820184000000004a181a18528606561,0x8b982462e2e6091868b9823219e4609080791822e01e46086806218241e988608b7a6218219e8000000005d10641e174418b785d10619e15360807854181e9e1744190745d1062dd17441867454d8201d150607a7452d81e5d16f41906f5bd062dbd6f41866f5158201bd41607a6f4f96de1bd3e5b746f5a10641a968418b6a5a10619a93660806a0000000012f60786a4bd81d1a800000000720be419dc82f8b67720be199d334e80674b981e99dc82f9064720be2d91c82f86644cd3a01912e607a644b581a191c82f9061720be2d85c82f86614cd3a01852e607a614b581a1852d606561,0x8bd82462e2f6091868bd823219e5609080795822e01e56086806258241e989608b7a6258219e80000000051d8241dd47608b7751d8219dd466080775116de9dd4760907351d822dcd476086735198201cd445b7a7354965e1cd4760906f51d822dbd4760866f5198201bd445b7a6f54965e1bd5259746f4e58241a939608b6a4e58219a8000000004d581e9a93360776a4cd81cda933606f6a5a90641a16a418b685a90619a12b4d80684c581e9a16a4190655a9062d956a4186654ad36019531607a654c975a595694190615a5062d85694186614a53a0184000000004c181a18530606561,0x8c182462e306091868c18232198b60907f62d822dfd8b60867f62d8241e98b608b7a62d8219e8000000005218241dd48608b775218219dd42607f7750981e9dd48609073521822dcd4860867350981fdcd42607a734f181e1cd4860906f521822dbd4860866f50981fdbd42607a6f4f181e1bd3c60746f4e98241a93a608b6a4e98219a8000000000000000013660776a4d981cda936606f6a728be419dca2f8b67728be199d35607f674d581e99dca2f9064728be2d91ca2f86644d581fd9135607a644d181a191ca2f9061728be2d85ca2f86614d581fd8535607a614d181a18534606561,0x8c582462e316091868c5823219e6609080799822e01e66086806458241e991608b7a6458219e8000000005d50641e175418b785d50619e15460807854581e9e1754190745d5062dd1754186745518201d151607a7453181e5d16c41906e5b1062db96c41866e5098201b80000000054169e1b9505a746e5b10641a96c418b6a5b10619a94260806a000000001505a786a54169d1a941606f6a744be419dd12f8b67744be199d464e806750181e99dd12f9064744be2d91d12f86645193a019140607a644fd81a191d12f9061744be2d85d12f86615193a018540607a614fd81a1853f606561,0x8c982462e326091868c9823219924a90806492a2e01924a86806498241e992608b7a6498219e8000000005558241e155608b785558219e15448807855169e9e155609074555822dd1556086745512201d1545a7a7453581e5d17135906f5c4d62dbd7135866f000000001425b7a6f54d21e1bd5348746f5c50641a971418b6a5c50619a9424e806a000000001535a786a54d69d1a945606f6a748be419dd22f8b67748be199d444a806751181e99dd22f9064748be2d91d22f86645112a019144607a6450d81a191d22f9061748be2d85d22f86615112a018544607a6150d81a18543606561,0x8cd82462e336091868cd8232199560907f655822dfd9560867f6558241e995608b7a6558219e8000000007509e41e1d4278b787509e19e14b517f7852d45e9e1d42790747509e2dd1d427867452d45fdd14b517a74000000001d42f906e750be2db9d42f866e52d81fdb94b607a6e4f569e1b93d5a746e750be41a9d42f8b6a750be19a94b607f6a52d81e9a93d5a786a4f569d1a80000000074cbe419dd32f8b6774cbe199d4a607f6752981e99dd32f906474cbe2d91d32f866452981fd914a607a6452581a191d32f906174cbe2d85d32f866152981fd854a607a6152581a18549606561,0x8d182462e346091868d1823219e760908079d822e01e76086806598241e996608b7a6598219e8000000005c8ea41e5723a8b795c8ea19e54d51807953145e9e56b3c90745acf22dd16b3c86744f16201d00000000052d45e5d1db2f906e76cbe2db9db2f866e54d3a01b950607a6e5595de5b93e5a746e76cbe41a9db2f8b6a76cbe19a9534e806a54181e9a95657796a4f969d1a800000000768be419dda2f8b67768be199d524e806753d81e99dda2f9064768be2d91da2f86645493a01914f607a6453981a191da2f9061768be2d85da2f86615493a01854f607a6153981a1854e606561,0x919824a32356091868d5823219f66091807d9823201e86086806898245e9a2608c7a0000000017860807a66c8a45d99b228c765a58219d9be4e807658181e9d99b22917266c8a31c9696086726f93a01c960607a7257981ddc99b22916e66c8a31b96960866e6f93a01b960607a6e57981ddb95e60736e66c8a45a99b228c6a5a58219a9be4e806a58181e9a95e60776a57981cda95e606f6a6648a45a199228c6856d8219a1b34e806856581e9a1992291656648a31955b6086656cd3a019559607a6556181a595982291616608a3185114186610000000000000000055d81a18557606561,0x91d824a32366091868d9823219f76091807dd823201e960868068d8245e9a3608c7a0000000017c60807a6708a45d99c228c765a98219d9c04d807658581e9d99c2291726708a31c96a6086727013601c961607a7257d81ddc99c22916e6708a31b96a60866e7013601b961607a6e57d81ddb95f60736e6708a45a99c228c6a5a98219a9c04d806a58581e9a95f60776a57d81cda95f606f6a6688a45a59a228c694750219a5b74c806957579e9a6081491658205231955b268665000000001595f7a656d931a595991b91616646e3185184186616cd3a01840000000057179a5855a606561,0x921824a32376091868dd823219f86091807e1823201ea6086806918245e9a4608c7a0000000018960807a67c8a45dd9f228c7751cfa19dd706080775b96de9dd9f22917367c8a31cd473e86735c18201cd6e5b7a735cd65e1cd9f22916f67c8a31bd473e866f5c18201bd6e5b7a6f5cd65e1bd7359746f6748a45a99d228c6a4e50619a80000000059d81e9a96560776a59581cda965606f6a6706e45a19c1b8c684e10619a1c04d806858d81e9a19c1b91656706e31953841866570136019563607a6559175a5959b1b916166c6e3185374186616f93a01840000000058981a18562606561,0x925824a32386091868e1823219f96091807e5823201eb6086806958245e9a5608c7a0000000018b60807a6808a45dda0228c775c58219ddcf4e80775b181e9dda02291736808a31cd7160867373d3a01cd6c607a735ad81e1cda022916f6808a31bd7160866f73d3a01bd6c607a6f5ad81e1bd6b60746f6788a45a99e228c6a4e90619a8000000000000000016860776a5a181cda968606f6a7d03a459df40e8c674e4be199dc94e806759d81e99df40e91647d03a3191392f86647253a019167607a6459981a191f40e91617d03a3185392f86617253a018567607a6159981a18566606561,0x929824a32396091868e5823219fa6091807e9823201ec6086806998245e9a6608c7a0000000019260807a6848a45e1a1228c78554a219e1dc4880785d569e9e1a12291746848a31d1552886747712201d1755a7a745c981e5d21e13916f8784e31bd7124866f0000000016c5b7a6f76d21e1bddb48746f6806e45a9a01b8c6a5210619a9cf4e806a000000001745a786a5d169d1a96f606f6a7d43a459df50e8c6751cbe199dd04a80675b981e99df50e91647d43a3191472f86647412a01916e607a645b581a191f50e91617d43a3185472f86617412a01856e607a615b581a1856d606561,0x92d824a31fb6091857ed823215fb6091807ed823201ed60868069d8245e9a7608c7a000000000000000006318245d98c608c767893a15d9e24e807661581e9d98c6091726318231c9e24e85727893a01c985607a7260581ddc98c60916e6318231b9e24e856e7893a01b985607a6e60581ddb98160736e6318245a98c608c6a7893a15a9e24e806a61581e9a98160776a60581cda981606f6a6018245a580608c697813a15a5e04e80695fd81e9a5796091645e5823191de4e85647793a019177607a645d981a591796091615e5823185de4e85617793a018577607a615d981a58400000000,0x931824a31fc6091857f1823215fc6091807f1823201ee6086806a18245e9a8608c7a000000000000000006906e45d9a41b8c766258215d98960807661981e9d9a41b91726906e31c9896085726258201c986607a7260981ddc9a41b916e6906e31b98960856e6258201b986607a6e60981ddb98260736e6906e45a9a41b8c6a6258215a98960806a61981e9a98260776a60981cda982606f6a68c6e45a1a31b8c685f18215a17c6080685ed81e9a1a31b916568c6e31957c6085655f18201957b607a655fd75a595a21b91616886e3185786085615e1820184000000005dd81a18577606561,0x935824a32016092857f5823216016092807f5823201ef6086806b58249e9a9608c7a0000000000000000063d8249d98d608c766298215d98a60807661d81e9d98f6092726358231c98a6085726298201c987607a7260d81ddc98f60926e6358231b98a60856e6298201b987607a6e60d81ddb98360736e63d8249a98d608c6a6298215a98a60806a61d81e9a98360776a60d81cda983606f6a5f98249a17d608c688d85215a23614806868c69e9a17e6092655f5823196361485658d8520195a31a7a6560175a5957a609261000000002351385618d44e0185a21b7a615e581a18579606561,0x939824a31fe6091857f9823215fe6091807f9823201f06086806a98245e9aa608c7a0000000000000000065d8245e197608c7879d3a15e1e74e807865981e9e19760917465d8231d1e74e857479d3a01d196607a7465581e5d18e60916e6398231b9e44e856e7913a01b988607a6e61181e1b98460746e6398245a98e608c6a7913a15a9e44e806a62181e9a98460786a61181d1a80000000060d82459d83608c677853a159de14e806760981e99d8360916460d823191e14e85647853a019182607a6460581a1918360916160d823185e14e85617853a018582607a6160581a18581606561,0x93d824a31ff6091857fd823215ff6091807fd823201f16086806ad8245e9ab608c7a000000000000000006986e45dda61b8c776498215dd9260807764581e9dda61b91736986e31cd926085736498201cd91607a7365965e1cda61b916f6986e31bd9260856f6498201bd91607a6f65965e1bd9659746f6946e45a9a51b8c6a62d8215a98b60806a0000000018860776a62181cda988606f6a61d82459d87608c677953a159de54e806761981e99d8760916461d823191e54e85647953a019186607a6461581a1918760916161d823185e54e85617953a018586607a6161581a18585606561,0x941824a320260928580182321602609280801823201f26086806b98249e9ac608c7a000000000000000006518249dd93608c778e44e15de3913807769861e9dd9460927364d8231ce391385738e44e01cda6187a7365d65e1cd9460926f64d8231be3913856f8e44e01bda6187a6f65d65e1bd9759746f6418249a8000000008e05615aa3815806a6946de9a98e60776a63981cda98e606f6a63c36499d8d608c678dc56159e371580676906de99d8f0d9264635823192371585648dc560191a41b7a6463181a1918f0d9261635823186371585618dc560185a41b7a6163181a1858c606561,0x80d824a2a036092857cd822e16036092807cd822e01f36086806bd8249e800000000000000000000000006b83649d9ac208a766b08215d9ac2080766ad81e9d9ae0d92726b08229c9ac2085726b08201c9ab607a726a981ddc9ae0d926e6b08229b9ac20856e6b08201b9ab607a6e6a981ddb9aa60736e6b83649a9ac208a6a6b08215a9ac20806a6ad81e9a9aa60776a6a981cda9aa606f6a6b436499da91f8a676a47e159da91f80676a181e99dad0d92646a47e2991a91f85646a47e0191a8607a6469d81a191ad0d92616a47e2985a91f85616a47e0185a8607a6169d81a185a7606561,0x945824a31791e91855e47a3215791e91805e47a3200000000008906e45ea241b8c7a7798215e9de60807a83c6e45da0f1b8c767158215d9c56080766f581e9da0f1b917283c6e31c9c56085727158201c9bd607a726e181ddca0f1b916e83c6e31b9c560856e7158201b9bd607a6e6e181ddb9b860736e83c6e45aa0f1b8c6a7158215a9c560806a6f581e9a9b860776a6e181cda9b8606f6a8246e45a6091b8c696d98215a5b66080696d181e9a6071b916581c6e31955a4d8565569360195b2607a656c57da596041b91618106e3185574e856155d3a0184000000006c181a58400000000,0x949824a317d1e91855f47a32157d1e91805f47a3200000000008986e45ea261b8c7a77d8215e9df60807a8406e45da101b8c767198215d9c66080766fd81e9da101b91728406e31c9c66085727198201c9bf607a726e581ddca101b916e8406e31b9c660856e7198201b9bf607a6e6e581ddb9b960736e8406e45aa101b8c6a7198215a9c660806a6fd81e9a9b960776a6e581cda9b9606f6a8286e45a60a1b8c696dd8215a5b76080696d581e9a6061b91648186e3191b36085646cd820190000000006d179a592061b91618186e3185b36085616cd820184000000006d179a585b2606561,0x94d824a31801e91856007a3215801e91806007a3200000000008a06e45ea281b8c7a7818215e9e060807a8446e45da111b8c7671d8215d9c760807670581e9da111b91728446e31c9c760857271d8201c9c1607a726e981ddca111b916e8446e31b9c760856e71d8201b9c1607a6e6e981ddb9ba60736e8446e45aa111b8c6a71d8215a9c760806a70581e9a9ba60776a6e981cda9ba606f6a8146645a605198c695612e15a5584b8069000000002090e91648243a31915c4e85645713a0191b4607a646c579a592090e91618243a31855c4e85615713a0185b4607a616c579a58400000000,0x951824a31831e918560c7a3215831e918060c7a3200000000008a86e45ea2a1b8c7a7858215e9e160807a8806e45e2201b8c787698215e1da60807875d81e9e2201b91748806e31d1da6085747698201d1d7607a7474d81e5d2121b916e8486e31b9c860856e7218201b9c3607a6e6ed81e1b9bb60746e8486e45aa121b8c6a7218215a9c860806a70d81e9a9bb60786a6ed81d1a8000000008306e45a20c1b8c6857d3615a15f4d80686e581e9a20c1b91658306e31955f4d856557d360195b9607a656e975a5960b1b916182c6e31855e4e85615793a0184000000006e181a185b8606561,0x955824a318c1e91856307a32158c1e91806307a3200000000008b06e45ea2c1b8c7a7898215e9e260807a8686e45de1a1b8c775b52a15dd6d4a807773181e9de1a1b91738686e31cd6d4a85735b52a01cdcc607a7375965e1ce1a1b916f8686e31bd6d4a856f5b52a01bdcc607a6f75965e1bdd659746f84c6e45aa131b8c6a5993a15a9664e806a000000001c260776a70981cda9c2606f6a8443a45a6110e8c695913a15a5644e806970581e9a60f0e916483c3a3191624e85645893a0191bd607a646f181a5920f0e916183c3a3185624e85615893a0185bd607a616f181a58400000000,0x959824a318d1e91856347a32158d1e91806347a3200000000008b46e45ea2d1b8c7a78d8215e9e360807a86c6e45de1b1b8c777418215ddd060807773581e9de1b1b917386c6e31cdd06085737418201cdcd607a7375d65e1ce1b1b916f86c6e31bdd060856f7418201bdcd607a6f75d65e1bdd759746f8506e45aa141b8c6a7258215a9c960806a000000001c360776a70d81cda9c3606f6a8386e45a20e1b8c687018215a1c06080686fd81e9a20e1b91658386e3195c0608565701820195bf607a6570575a5960d1b91618346e3185be6085616f9820184000000006f581a185bd606561,0x95d824a318e1e91856387a32158e1e91806387a3200000000008b86e45ea2e1b8c7a7918215e9e460807a8846e45e2211b8c7876d8215e1db60807876181e9e2211b91748846e31d1db60857476d8201d1d8607a7475181e5d21c1b916f8706e31bd6f4a856f5bd2a01bdce607a6f72d6de1bdcb5b746f8546e45aa151b8c6a5a13a15a9684e806a000000001c460786a71181d1a8000000008483a459e120e8c675953a159d654e806770d81e99e120e91648483a3191654e85645953a0191c3607a6470981a192120e91618483a3185654e85615953a0185c3607a6170981a185c2606561,0x961824a318a1c9186628723219871e918061c7a3200000000007e08a45e9f8228c7a7a98219e9e560807a7d48a45ddf5228c777498219ddd16080777416de9ddf52291737d48a31cdd26086737458201cdd05b7a7376965e1cdf522916f7d48a31bdd260866f7458201bdd05b7a6f76965e1bdda59746f7d08a45a9f4228c6a7298219a80000000072581e9a9c860776a72181cda9c8606f6a85c6e45a2171b8c685a8ba19a1614d806871981e9a2171b916585c6e31956a2e8665585360195c6607a6571d75a596161b91618586e3185692f86615813a01840000000071581a185c5606561,0x965824a31931e918564c7a3215931e918064c7a3200000000008c46e45ea311b8c7a7998215e9e660807a8886e45e2221b8c787718215e1dc60807876581e9e2221b91748886e31d1dc6085747718201d1d9607a7475581e5d2191b916e8646e31b9cf60856e73d8201b80000000076169e1b9d85a746e8646e45aa191b8c6a73d8215a9cf60806a000000001d85a786a76169d1a9ce606f6a8743a459e1d0e8c675c13a159d704e806773581e99e1d0e91648743a3191704e85645c13a0191cd607a6473181a1921d0e91618743a3185704e85615c13a0185cd607a6173181a185cc606561,0x969824a31971e918565c7a3215971e918065c7a3200000000008d06e45ea341b8c7a79d8215e9e760807a87c5a45e61f168c795c90a15e57242807975545e9e6181791748605e31d16b4785745ad1e01d00000000075145e5d2210e916e8843a31b9744e856e5d13a01b9d8607a6e7755de5b9cb5a746e8843a45aa210e8c6a5d13a15a9744e806a76181e9a9dd57796a72d69d1a8000000008803a459e200e8c675cd3a159d734e806775d81e99e200e91648803a3191734e85645cd3a0191d7607a6475981a192200e91618803a3185734e85615cd3a0185d7607a6175981a185d6606561,0x96d824a31fd1c91867f4723219a91e91806a47a3200000000007f08a45e9fc228c7a7b98219e8000000008dc6e45da371b8c767a90619d9e560807678d81e9da371b91728dc6e31c9ea4186727958201c9e3607a7278581ddca371b916e8dc6e31b9ea41866e7958201b9e3607a6e78581ddb9e160736e8dc6e45aa371b8c6a7a90619a9e560806a78d81e9a9e160776a78581cda9e1606f6a8d86e45a2361b8c687a50619a17c4d806877d81e9a2361b91658d86e3195e94186655f1360195df607a6578175a596351b91618d46e3185e84186615e13a01840000000077981a185de606561,0x971824a32001c9186800723219ac1e91806b07a3200000000007fc8a45e9ff228c7a7c58219e8000000008e46e45de391b8c777b10619dd924a807779981e9de391b91738e46e31cdec4186736492a01cde6607a7379d65e1ce391b916f8e46e31bdec41866f6492a01bde6607a6f79d65e1bde759746f8e06e45aa381b8c6a7ad0619a98b4e806a000000001e460776a79181cda9e4606f6a6293a459d8a4e8c677a8be199d894e806778d81e99d8a4e91646293a3191ea2f86646253a0191e3607a6478981a1918a4e91616293a3185ea2f86616253a0185e3607a6178981a185e2606561,0x975824a31f36091847cd823211f360917f7cd8231fc000000007cd8245e9f3608c7a000000000000000007c98245d9f2608c767c58211d9f1607f767c581e9d9f26091727c98231c9f16084727c581fdc9f1607a727c181ddc9f260916e7c98231b9f160846e7c581fdb9f1607a6e7c181ddb9f060736e7c98245a9f2608c6a7c58211a9f1607f6a7c581e9a9f060776a7c181cda9f0606f6a7bd82459def608c677b982119dee607f677b981e99def6091647bd823191ee6084647b981fd91ee607a647b581a191ef6091617bd823185ee6084617b981fd85ee607a617b581a185ed606561,0x8ec864a323b6092868e982321a030c9280000000001f34e868080c3649e9f3228c7a000000000000000008083649da00608c768008619d9ff2180767fd81e9da020d92728018231ca002186727fc8601c9ff607a727f981ddca020d926e8018231ba0021866e7fc8601b9ff607a6e7f981ddb9fe60736e8083649aa00608c6a8008619a9ff21806a7fd81e9a9fe60776a7f981cda9fe606f6a80436499dfd608c677f486199dfc2180677f181e99e010d92647f5823191fd2186647f0860191fc607a647ed81a192010d92617f5823185fd2186617f0860185fc607a617ed81a185fb606561,0x5e81e4a2d7a079286000000002460b927f8d5822dfe3560867f9182e49ea35608b7a8d58219ea2560807a8fc2e49da16608b768598219da0d607f7683581e9da3f0b9272859822dca1660867283581fdca0d607a7282d81ddca3f0b926e859822dba1660866e83581fdba0d607a6e82d81ddba0b60736e8fc2e49aa16608b6a8598219aa0d607f6a83581e9aa0b60776a82d81cdaa0b606f6a8f42e49a208608b688218219a206607f6881981e9a23d0b9265821822d960860866581981fd9606607a6581581a5963c0b9261660be2d85982f86610000000000000000081181a18604606561,0x5f81e4a2d7e079286000000002470a92808d9362e02364d868091c2e49ea36608b7a8d98219ea2760807a9002e49da17608b7685d8219da0e4d807683981e9da400b927285d822dca176086728393601ca0e607a7283181ddca400b926e85d822dba1760866e8393601ba0e607a6e83181ddba0c60736e9002e49aa17608b6a85d8219aa0e4d806a83981e9aa0c60776a83181cdaa0c606f6a8f82e49a59a2c8b69668b219a60a4c806982979e9a63d0292656649a2d9599268665000000002065f7a6582531a5963d009261664be2d85992f86618193a01840000000082579a58607606561,0x63c1e4a2d8f079286000000002580b9280628722e018a1c86809202e49ea37608b7a8dd8219ea2f60807a90c2e49ddf53e8b777d4fa19de1d60807786d6de9de430b92737d4fa2dcdf53e86738758201ce1b5b7a7388165e1ce430b926f7d4fa2dbdf53e866f8758201be1b5b7a6f88165e1be2059746f9042e49a9f4418b6a7d10619a80000000085181e9aa1260776a84981cdaa12606f6a9000e49a19c2e8b68670ba19a20e4d806884181e9a240039265670ba2d959c2e866583936019610607a6584575a5963f00926166cbe2d859b2f86618353a01840000000083d81a1860f606561,0x6401e4a2d90079286000000002490b927f8e1822dfe3860867f9242e49ea38608b7a8e18219ea3060807a9102e49de1e608b778798219de19607f7786581e9de440b9273879822dce1e60867386581fdce19607a7386181e1ce440b926f879822dbe1e60866f86581fdbe19607a6f86181e1be1860746f9082e49a99e2f8b6a678be19a8000000000000000021560776a85581cdaa15606f6a90402499d9d2f8b67674be199e14607f6785181e99e41009264674be2d919d2f866485181fd9214607a6484d81a19241009261674be2d859d2f866185181fd8614607a6184d81a18613606561,0x6501e4a2d940792860000000024a0992808e52a2e02394a86809282e49ea39608b7a8e58219ea3260807a9142e49e1a1288b78684a219e22248807888969e9e2450b9274684a22dd1a12886748892201d2225a7a7487d81e5d24401926f680922dbda024866f000000002195b7a6f88521e1be2148746f9100e49a9a02f8b6a680be19aa194e806a000000002215a786a88569d1aa1c606f6a90c02499d9f2f8b6767cbe199e1b4a806786d81e99e4300926467cbe2d919f2f866486d2a01921b607a6486981a1924300926167cbe2d859f2f866186d2a01861b607a6186981a1861a606561,0x92c1e4a2e4b0792860000000024b0b927f7ed062dfdfb41867f92c2e49e9fb418b7a7ed0619e8000000009540249da2c118b768b04619da2c607f768b181e9da550092728b0462dca2c1186728b181fdca2c607a728a581ddca5500926e8b0462dba2c11866e8b181fdba2c607a6e8a581ddba2960736e9540249aa2c118b6a8b04619aa2c607f6a8b181e9aa2960776a8a581cdaa29606f6a94c0249a628118b698a04619a628607f698a181e9a651009264890462d922411866489181fd9224607a6488d81a59251009261890462d862411866189181fd8624607a6188d81a58400000000,0x9341e4a2e4d0792860000000025b0b92807f4722e01fd1c86809302e49e9fc418b7a7f10619e8000000009200e49d9f8418b767e10619da2f6080768b581e9da480392727e1062dc9f84186728bd8201ca2d607a728a981ddca4803926e7e1062db9f841866e8bd8201ba2d607a6e8a981ddba2a60736e9200e49a9f8418b6a7e10619aa2f60806a8b581e9aa2a60776a8a981cdaa2a606f6a91c0e49a1f7418b687dd0619a22760806889981e9a2470392657dd062d95f741866589d82019626607a658a175a596460392617d9062d85f64186618958201840000000089181a18624606561,0x9381e4a2e4e0792860000000024e0b927f7f9062dfdfe41867f9382e49e9fe418b7a7f90619e8000000009680249e234118b788d04619e234607f788d181e9e25a0092748d0462dd2341186748d181fdd234607a748cd81e5d25700926e8b8462dba2e11866e8b981fdba2e607a6e8ad81e1ba2b60746e95c0249aa2e118b6a8b84619aa2e607f6a8b981e9aa2b60786a8ad81d1a80000000095002499e2a118b678a846199e2a607f678a981e99e540092648a8462d922a1186648a981fd922a607a648a581a192540092618a8462d862a1186618a981fd862a607a618a581a18629606561,0x9401e4a2e500792860000000025c0b9280800722e02001c868093c2e49e9ff418b7a7fd0619e8000000009280e49ddfa418b777e90619de326080778c581e9de4a0392737e9062dcdfa4186738c98201ce31607a738d165e1ce4a03926f7e9062dbdfa41866f8c98201be31607a6f8d165e1be3459746f9240e49a9f9418b6a7e50619aa3060806a0000000022e60776a8b981cdaa2e606f6a96002499df81d8b677e076199e2f4e80678b581e99e580092647e0762d91f81d86648bd3a01922d607a648b181a192580092617e0762d85f81d86618bd3a01862d607a618b181a1862c606561,0x23b2191858ec8632163b2191808ec8632025d60868080c6e45ea031b8c7a000000000000000009418245da50608c769713a15da5c4e807693d81e9da506091729418231ca5c4e85729713a01ca4f607a7293981ddca5060916e9418231ba5c4e856e9713a01ba4f607a6e93981ddba4e60736e9418245aa50608c6a9713a15aa5c4e806a93d81e9aa4e60776a93981cdaa4e606f6a93582459e4d608c6796d3a159e5b4e806793181e99e4d6091649358231925b4e856496d3a01924c607a6492d81a1924d6091619358231865b4e856196d3a01864c607a6192d81a1864b606561,0x2011291858044a3216011291808044a32000000000096c2245ea5b088c7a96d8215ea5b60807a9602245da58088c769618215da5860807695981e9da580891729602231ca586085729618201ca56607a7295181ddca5808916e9602231ba5860856e9618201ba56607a6e95181ddba5460736e9602245aa58088c6a9618215aa5860806a95981e9aa5460776a95181cdaa54606f6a91c1645a247058c6891d3615a2474d806894981e9a24705916591c163196474d856591d36019652607a6594d75a596460691619181a3186464e85619193a01840000000094581a18651606561,0x2021291858084a3216021291808084a3200000000009702245ea5c088c7a9718215ea5c60807a9281245de4a048c779292a15de4a4a807796581e9de4a0491739281231ce4a4a85739292a01ce59607a7396965e1ce4a04916f9281231be4a4a856f9292a01be59607a6f96965e1be5a59746f9241a45aa49068c6a9253a15aa494e806a0000000025760776a95d81cdaa57606f6a9201a459e48068c679213a159e484e806795981e99e480691649201a3192484e85649213a019256607a6495581a192480691619201a3186484e85619213a018656607a6195581a18655606561]]
def routeWidths : Array Nat := #[27,29,31,34]
def witness (k r e : Nat) : List Nat × Nat :=
  let word := ((routeData[k]!)[r]!).shiftRight (routeWidths[k]!*e) % (2^(routeWidths[k]!))
  ([word % 256, word.shiftRight 8 % 256,
    word.shiftRight 16 % 256], word.shiftRight 24)
def parentChecker (k r : Nat) : Bool :=
  checkParent edgeCount generatorCount actions (layer k r) (count (k+1))
    (layer (k+1)) (witness k r)
def generatorChecker (g : Nat) : Bool :=
  NumericPermutations.check 12 (values g) &&
    NumericPermutations.checkAction edgeCount pairs (values g) (actions g)
def baseEdges : Finset (Sym2 (Fin 12)) := represented (NumericPermutations.rawEdge (by decide) pairs) (List.range edgeCount)
def representative (k j : Nat) : Finset (Sym2 (Fin 12)) := represented (NumericPermutations.rawEdge (by decide) pairs) (layer k j)
def graph (k j : Nat) : SimpleGraph (Fin 12) := NumericPermutations.remainingGraph baseEdges (representative k j)
def baseRows : Array Nat := #[3974,3973,3971,4080,4072,4056,4024,3967,3839,3583,3071,2047]
def sourceRows (k j u : Nat) : Nat := DeletionRows.remaining 12 (fun v => baseRows[v]!) (DeletionRows.row pairs (layer k j)) u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock0 : CheckedBlocks.block (generatorChecker) 147 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock1 : CheckedBlocks.block (generatorChecker) 147 8 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock2 : CheckedBlocks.block (generatorChecker) 147 8 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock3 : CheckedBlocks.block (generatorChecker) 147 8 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock4 : CheckedBlocks.block (generatorChecker) 147 8 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock5 : CheckedBlocks.block (generatorChecker) 147 8 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock6 : CheckedBlocks.block (generatorChecker) 147 8 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock7 : CheckedBlocks.block (generatorChecker) 147 8 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock8 : CheckedBlocks.block (generatorChecker) 147 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock9 : CheckedBlocks.block (generatorChecker) 147 8 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock10 : CheckedBlocks.block (generatorChecker) 147 8 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock11 : CheckedBlocks.block (generatorChecker) 147 8 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock12 : CheckedBlocks.block (generatorChecker) 147 8 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock13 : CheckedBlocks.block (generatorChecker) 147 8 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock14 : CheckedBlocks.block (generatorChecker) 147 8 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock15 : CheckedBlocks.block (generatorChecker) 147 8 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock16 : CheckedBlocks.block (generatorChecker) 147 8 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock17 : CheckedBlocks.block (generatorChecker) 147 8 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock18 : CheckedBlocks.block (generatorChecker) 147 8 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGenerators : (List.range 147).all (generatorChecker) = true := by
  apply CheckedBlocks.all_of_blocks (generatorChecker) 147 8 19 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact allGeneratorsBlock0
  · exact allGeneratorsBlock1
  · exact allGeneratorsBlock2
  · exact allGeneratorsBlock3
  · exact allGeneratorsBlock4
  · exact allGeneratorsBlock5
  · exact allGeneratorsBlock6
  · exact allGeneratorsBlock7
  · exact allGeneratorsBlock8
  · exact allGeneratorsBlock9
  · exact allGeneratorsBlock10
  · exact allGeneratorsBlock11
  · exact allGeneratorsBlock12
  · exact allGeneratorsBlock13
  · exact allGeneratorsBlock14
  · exact allGeneratorsBlock15
  · exact allGeneratorsBlock16
  · exact allGeneratorsBlock17
  · exact allGeneratorsBlock18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedEdges : NumericPermutations.checkEdgeBounds 12 edgeCount pairs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedGenerators : NumericPermutations.checkGenerators 12 edgeCount generatorCount pairs values actions = true :=
  Bool.and_eq_true_iff.mpr ⟨checkedEdges, allGenerators⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer0Block0 : CheckedBlocks.block (parentChecker 0) 1 4 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer0 : (List.range 1).all (parentChecker 0) = true := by
  apply CheckedBlocks.all_of_blocks (parentChecker 0) 1 4 1 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedLayer0Block0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer1Block0 : CheckedBlocks.block (parentChecker 1) 5 4 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer1Block1 : CheckedBlocks.block (parentChecker 1) 5 4 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer1 : (List.range 5).all (parentChecker 1) = true := by
  apply CheckedBlocks.all_of_blocks (parentChecker 1) 5 4 2 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedLayer1Block0
  · exact checkedLayer1Block1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block0 : CheckedBlocks.block (parentChecker 2) 26 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block1 : CheckedBlocks.block (parentChecker 2) 26 1 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block2 : CheckedBlocks.block (parentChecker 2) 26 1 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block3 : CheckedBlocks.block (parentChecker 2) 26 1 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block4 : CheckedBlocks.block (parentChecker 2) 26 1 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block5 : CheckedBlocks.block (parentChecker 2) 26 1 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block6 : CheckedBlocks.block (parentChecker 2) 26 1 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block7 : CheckedBlocks.block (parentChecker 2) 26 1 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block8 : CheckedBlocks.block (parentChecker 2) 26 1 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block9 : CheckedBlocks.block (parentChecker 2) 26 1 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block10 : CheckedBlocks.block (parentChecker 2) 26 1 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block11 : CheckedBlocks.block (parentChecker 2) 26 1 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block12 : CheckedBlocks.block (parentChecker 2) 26 1 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block13 : CheckedBlocks.block (parentChecker 2) 26 1 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block14 : CheckedBlocks.block (parentChecker 2) 26 1 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block15 : CheckedBlocks.block (parentChecker 2) 26 1 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block16 : CheckedBlocks.block (parentChecker 2) 26 1 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block17 : CheckedBlocks.block (parentChecker 2) 26 1 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block18 : CheckedBlocks.block (parentChecker 2) 26 1 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block19 : CheckedBlocks.block (parentChecker 2) 26 1 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block20 : CheckedBlocks.block (parentChecker 2) 26 1 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block21 : CheckedBlocks.block (parentChecker 2) 26 1 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block22 : CheckedBlocks.block (parentChecker 2) 26 1 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block23 : CheckedBlocks.block (parentChecker 2) 26 1 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block24 : CheckedBlocks.block (parentChecker 2) 26 1 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block25 : CheckedBlocks.block (parentChecker 2) 26 1 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2 : (List.range 26).all (parentChecker 2) = true := by
  apply CheckedBlocks.all_of_blocks (parentChecker 2) 26 1 26 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedLayer2Block0
  · exact checkedLayer2Block1
  · exact checkedLayer2Block2
  · exact checkedLayer2Block3
  · exact checkedLayer2Block4
  · exact checkedLayer2Block5
  · exact checkedLayer2Block6
  · exact checkedLayer2Block7
  · exact checkedLayer2Block8
  · exact checkedLayer2Block9
  · exact checkedLayer2Block10
  · exact checkedLayer2Block11
  · exact checkedLayer2Block12
  · exact checkedLayer2Block13
  · exact checkedLayer2Block14
  · exact checkedLayer2Block15
  · exact checkedLayer2Block16
  · exact checkedLayer2Block17
  · exact checkedLayer2Block18
  · exact checkedLayer2Block19
  · exact checkedLayer2Block20
  · exact checkedLayer2Block21
  · exact checkedLayer2Block22
  · exact checkedLayer2Block23
  · exact checkedLayer2Block24
  · exact checkedLayer2Block25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block0 : CheckedBlocks.block (parentChecker 3) 128 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block1 : CheckedBlocks.block (parentChecker 3) 128 1 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block2 : CheckedBlocks.block (parentChecker 3) 128 1 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block3 : CheckedBlocks.block (parentChecker 3) 128 1 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block4 : CheckedBlocks.block (parentChecker 3) 128 1 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block5 : CheckedBlocks.block (parentChecker 3) 128 1 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block6 : CheckedBlocks.block (parentChecker 3) 128 1 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block7 : CheckedBlocks.block (parentChecker 3) 128 1 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block8 : CheckedBlocks.block (parentChecker 3) 128 1 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block9 : CheckedBlocks.block (parentChecker 3) 128 1 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block10 : CheckedBlocks.block (parentChecker 3) 128 1 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block11 : CheckedBlocks.block (parentChecker 3) 128 1 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block12 : CheckedBlocks.block (parentChecker 3) 128 1 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block13 : CheckedBlocks.block (parentChecker 3) 128 1 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block14 : CheckedBlocks.block (parentChecker 3) 128 1 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block15 : CheckedBlocks.block (parentChecker 3) 128 1 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block16 : CheckedBlocks.block (parentChecker 3) 128 1 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block17 : CheckedBlocks.block (parentChecker 3) 128 1 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block18 : CheckedBlocks.block (parentChecker 3) 128 1 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block19 : CheckedBlocks.block (parentChecker 3) 128 1 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block20 : CheckedBlocks.block (parentChecker 3) 128 1 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block21 : CheckedBlocks.block (parentChecker 3) 128 1 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block22 : CheckedBlocks.block (parentChecker 3) 128 1 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block23 : CheckedBlocks.block (parentChecker 3) 128 1 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block24 : CheckedBlocks.block (parentChecker 3) 128 1 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block25 : CheckedBlocks.block (parentChecker 3) 128 1 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block26 : CheckedBlocks.block (parentChecker 3) 128 1 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block27 : CheckedBlocks.block (parentChecker 3) 128 1 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block28 : CheckedBlocks.block (parentChecker 3) 128 1 28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block29 : CheckedBlocks.block (parentChecker 3) 128 1 29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block30 : CheckedBlocks.block (parentChecker 3) 128 1 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block31 : CheckedBlocks.block (parentChecker 3) 128 1 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block32 : CheckedBlocks.block (parentChecker 3) 128 1 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block33 : CheckedBlocks.block (parentChecker 3) 128 1 33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block34 : CheckedBlocks.block (parentChecker 3) 128 1 34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block35 : CheckedBlocks.block (parentChecker 3) 128 1 35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block36 : CheckedBlocks.block (parentChecker 3) 128 1 36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block37 : CheckedBlocks.block (parentChecker 3) 128 1 37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block38 : CheckedBlocks.block (parentChecker 3) 128 1 38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block39 : CheckedBlocks.block (parentChecker 3) 128 1 39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block40 : CheckedBlocks.block (parentChecker 3) 128 1 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block41 : CheckedBlocks.block (parentChecker 3) 128 1 41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block42 : CheckedBlocks.block (parentChecker 3) 128 1 42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block43 : CheckedBlocks.block (parentChecker 3) 128 1 43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block44 : CheckedBlocks.block (parentChecker 3) 128 1 44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block45 : CheckedBlocks.block (parentChecker 3) 128 1 45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block46 : CheckedBlocks.block (parentChecker 3) 128 1 46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block47 : CheckedBlocks.block (parentChecker 3) 128 1 47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block48 : CheckedBlocks.block (parentChecker 3) 128 1 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block49 : CheckedBlocks.block (parentChecker 3) 128 1 49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block50 : CheckedBlocks.block (parentChecker 3) 128 1 50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block51 : CheckedBlocks.block (parentChecker 3) 128 1 51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block52 : CheckedBlocks.block (parentChecker 3) 128 1 52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block53 : CheckedBlocks.block (parentChecker 3) 128 1 53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block54 : CheckedBlocks.block (parentChecker 3) 128 1 54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block55 : CheckedBlocks.block (parentChecker 3) 128 1 55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block56 : CheckedBlocks.block (parentChecker 3) 128 1 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block57 : CheckedBlocks.block (parentChecker 3) 128 1 57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block58 : CheckedBlocks.block (parentChecker 3) 128 1 58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block59 : CheckedBlocks.block (parentChecker 3) 128 1 59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block60 : CheckedBlocks.block (parentChecker 3) 128 1 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block61 : CheckedBlocks.block (parentChecker 3) 128 1 61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block62 : CheckedBlocks.block (parentChecker 3) 128 1 62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block63 : CheckedBlocks.block (parentChecker 3) 128 1 63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block64 : CheckedBlocks.block (parentChecker 3) 128 1 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block65 : CheckedBlocks.block (parentChecker 3) 128 1 65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block66 : CheckedBlocks.block (parentChecker 3) 128 1 66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block67 : CheckedBlocks.block (parentChecker 3) 128 1 67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block68 : CheckedBlocks.block (parentChecker 3) 128 1 68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block69 : CheckedBlocks.block (parentChecker 3) 128 1 69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block70 : CheckedBlocks.block (parentChecker 3) 128 1 70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block71 : CheckedBlocks.block (parentChecker 3) 128 1 71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block72 : CheckedBlocks.block (parentChecker 3) 128 1 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block73 : CheckedBlocks.block (parentChecker 3) 128 1 73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block74 : CheckedBlocks.block (parentChecker 3) 128 1 74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block75 : CheckedBlocks.block (parentChecker 3) 128 1 75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block76 : CheckedBlocks.block (parentChecker 3) 128 1 76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block77 : CheckedBlocks.block (parentChecker 3) 128 1 77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block78 : CheckedBlocks.block (parentChecker 3) 128 1 78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block79 : CheckedBlocks.block (parentChecker 3) 128 1 79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block80 : CheckedBlocks.block (parentChecker 3) 128 1 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block81 : CheckedBlocks.block (parentChecker 3) 128 1 81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block82 : CheckedBlocks.block (parentChecker 3) 128 1 82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block83 : CheckedBlocks.block (parentChecker 3) 128 1 83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block84 : CheckedBlocks.block (parentChecker 3) 128 1 84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block85 : CheckedBlocks.block (parentChecker 3) 128 1 85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block86 : CheckedBlocks.block (parentChecker 3) 128 1 86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block87 : CheckedBlocks.block (parentChecker 3) 128 1 87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block88 : CheckedBlocks.block (parentChecker 3) 128 1 88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block89 : CheckedBlocks.block (parentChecker 3) 128 1 89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block90 : CheckedBlocks.block (parentChecker 3) 128 1 90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block91 : CheckedBlocks.block (parentChecker 3) 128 1 91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block92 : CheckedBlocks.block (parentChecker 3) 128 1 92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block93 : CheckedBlocks.block (parentChecker 3) 128 1 93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block94 : CheckedBlocks.block (parentChecker 3) 128 1 94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block95 : CheckedBlocks.block (parentChecker 3) 128 1 95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block96 : CheckedBlocks.block (parentChecker 3) 128 1 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block97 : CheckedBlocks.block (parentChecker 3) 128 1 97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block98 : CheckedBlocks.block (parentChecker 3) 128 1 98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block99 : CheckedBlocks.block (parentChecker 3) 128 1 99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block100 : CheckedBlocks.block (parentChecker 3) 128 1 100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block101 : CheckedBlocks.block (parentChecker 3) 128 1 101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block102 : CheckedBlocks.block (parentChecker 3) 128 1 102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block103 : CheckedBlocks.block (parentChecker 3) 128 1 103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block104 : CheckedBlocks.block (parentChecker 3) 128 1 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block105 : CheckedBlocks.block (parentChecker 3) 128 1 105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block106 : CheckedBlocks.block (parentChecker 3) 128 1 106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block107 : CheckedBlocks.block (parentChecker 3) 128 1 107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block108 : CheckedBlocks.block (parentChecker 3) 128 1 108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block109 : CheckedBlocks.block (parentChecker 3) 128 1 109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block110 : CheckedBlocks.block (parentChecker 3) 128 1 110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block111 : CheckedBlocks.block (parentChecker 3) 128 1 111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block112 : CheckedBlocks.block (parentChecker 3) 128 1 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block113 : CheckedBlocks.block (parentChecker 3) 128 1 113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block114 : CheckedBlocks.block (parentChecker 3) 128 1 114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block115 : CheckedBlocks.block (parentChecker 3) 128 1 115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block116 : CheckedBlocks.block (parentChecker 3) 128 1 116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block117 : CheckedBlocks.block (parentChecker 3) 128 1 117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block118 : CheckedBlocks.block (parentChecker 3) 128 1 118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block119 : CheckedBlocks.block (parentChecker 3) 128 1 119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block120 : CheckedBlocks.block (parentChecker 3) 128 1 120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block121 : CheckedBlocks.block (parentChecker 3) 128 1 121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block122 : CheckedBlocks.block (parentChecker 3) 128 1 122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block123 : CheckedBlocks.block (parentChecker 3) 128 1 123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block124 : CheckedBlocks.block (parentChecker 3) 128 1 124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block125 : CheckedBlocks.block (parentChecker 3) 128 1 125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block126 : CheckedBlocks.block (parentChecker 3) 128 1 126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block127 : CheckedBlocks.block (parentChecker 3) 128 1 127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3 : (List.range 128).all (parentChecker 3) = true := by
  apply CheckedBlocks.all_of_blocks (parentChecker 3) 128 1 128 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedLayer3Block0
  · exact checkedLayer3Block1
  · exact checkedLayer3Block2
  · exact checkedLayer3Block3
  · exact checkedLayer3Block4
  · exact checkedLayer3Block5
  · exact checkedLayer3Block6
  · exact checkedLayer3Block7
  · exact checkedLayer3Block8
  · exact checkedLayer3Block9
  · exact checkedLayer3Block10
  · exact checkedLayer3Block11
  · exact checkedLayer3Block12
  · exact checkedLayer3Block13
  · exact checkedLayer3Block14
  · exact checkedLayer3Block15
  · exact checkedLayer3Block16
  · exact checkedLayer3Block17
  · exact checkedLayer3Block18
  · exact checkedLayer3Block19
  · exact checkedLayer3Block20
  · exact checkedLayer3Block21
  · exact checkedLayer3Block22
  · exact checkedLayer3Block23
  · exact checkedLayer3Block24
  · exact checkedLayer3Block25
  · exact checkedLayer3Block26
  · exact checkedLayer3Block27
  · exact checkedLayer3Block28
  · exact checkedLayer3Block29
  · exact checkedLayer3Block30
  · exact checkedLayer3Block31
  · exact checkedLayer3Block32
  · exact checkedLayer3Block33
  · exact checkedLayer3Block34
  · exact checkedLayer3Block35
  · exact checkedLayer3Block36
  · exact checkedLayer3Block37
  · exact checkedLayer3Block38
  · exact checkedLayer3Block39
  · exact checkedLayer3Block40
  · exact checkedLayer3Block41
  · exact checkedLayer3Block42
  · exact checkedLayer3Block43
  · exact checkedLayer3Block44
  · exact checkedLayer3Block45
  · exact checkedLayer3Block46
  · exact checkedLayer3Block47
  · exact checkedLayer3Block48
  · exact checkedLayer3Block49
  · exact checkedLayer3Block50
  · exact checkedLayer3Block51
  · exact checkedLayer3Block52
  · exact checkedLayer3Block53
  · exact checkedLayer3Block54
  · exact checkedLayer3Block55
  · exact checkedLayer3Block56
  · exact checkedLayer3Block57
  · exact checkedLayer3Block58
  · exact checkedLayer3Block59
  · exact checkedLayer3Block60
  · exact checkedLayer3Block61
  · exact checkedLayer3Block62
  · exact checkedLayer3Block63
  · exact checkedLayer3Block64
  · exact checkedLayer3Block65
  · exact checkedLayer3Block66
  · exact checkedLayer3Block67
  · exact checkedLayer3Block68
  · exact checkedLayer3Block69
  · exact checkedLayer3Block70
  · exact checkedLayer3Block71
  · exact checkedLayer3Block72
  · exact checkedLayer3Block73
  · exact checkedLayer3Block74
  · exact checkedLayer3Block75
  · exact checkedLayer3Block76
  · exact checkedLayer3Block77
  · exact checkedLayer3Block78
  · exact checkedLayer3Block79
  · exact checkedLayer3Block80
  · exact checkedLayer3Block81
  · exact checkedLayer3Block82
  · exact checkedLayer3Block83
  · exact checkedLayer3Block84
  · exact checkedLayer3Block85
  · exact checkedLayer3Block86
  · exact checkedLayer3Block87
  · exact checkedLayer3Block88
  · exact checkedLayer3Block89
  · exact checkedLayer3Block90
  · exact checkedLayer3Block91
  · exact checkedLayer3Block92
  · exact checkedLayer3Block93
  · exact checkedLayer3Block94
  · exact checkedLayer3Block95
  · exact checkedLayer3Block96
  · exact checkedLayer3Block97
  · exact checkedLayer3Block98
  · exact checkedLayer3Block99
  · exact checkedLayer3Block100
  · exact checkedLayer3Block101
  · exact checkedLayer3Block102
  · exact checkedLayer3Block103
  · exact checkedLayer3Block104
  · exact checkedLayer3Block105
  · exact checkedLayer3Block106
  · exact checkedLayer3Block107
  · exact checkedLayer3Block108
  · exact checkedLayer3Block109
  · exact checkedLayer3Block110
  · exact checkedLayer3Block111
  · exact checkedLayer3Block112
  · exact checkedLayer3Block113
  · exact checkedLayer3Block114
  · exact checkedLayer3Block115
  · exact checkedLayer3Block116
  · exact checkedLayer3Block117
  · exact checkedLayer3Block118
  · exact checkedLayer3Block119
  · exact checkedLayer3Block120
  · exact checkedLayer3Block121
  · exact checkedLayer3Block122
  · exact checkedLayer3Block123
  · exact checkedLayer3Block124
  · exact checkedLayer3Block125
  · exact checkedLayer3Block126
  · exact checkedLayer3Block127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedCoverage : checkCoverage edgeCount generatorCount depth actions count layer witness = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  apply List.all_eq_true.mpr
  intro k hk
  have hk := List.mem_range.mp hk
  change k < 4 at hk
  interval_cases k
  · exact checkedLayer0
  · exact checkedLayer1
  · exact checkedLayer2
  · exact checkedLayer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem packedCoverage (d : Finset (Sym2 (Fin 12)))
    (hd : d ⊆ baseEdges) (hk : d.card ≤ depth) :
    ∃ (p : Equiv.Perm (Fin 12)) (j : Nat),
      baseEdges.map (NumericPermutations.sym2Perm p).toEmbedding = baseEdges ∧
      j < count d.card ∧ representative d.card j = d.map (NumericPermutations.sym2Perm p).toEmbedding :=
  NumericPermutations.checked_vertex_orbit_coverage 12 edgeCount generatorCount depth
    (by decide) pairs values actions count layer witness checkedGenerators closedCoverage d hd hk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validLayersChecked : (List.range (depth+1)).all (fun k =>
    (List.range (count k)).all (fun j => valid edgeCount (layer k j))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem layer_index_bound (k j : Nat) (hk : k ≤ depth) (hj : j < count k) :
    ∀ i ∈ layer k j, i < edgeCount := by
  have h := List.all_eq_true.mp validLayersChecked k (List.mem_range.mpr (by omega))
  exact (valid_iff _ _).mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedNoLoops : NumericPermutations.checkNoLoops edgeCount pairs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedBaseRows : (List.range 12).all (fun u => baseRows[u]! == DeletionRows.row pairs (List.range edgeCount) u) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseRow_value (u : Nat) (hu : u < 12) :
    baseRows[u]! = DeletionRows.row pairs (List.range edgeCount) u := by
  simpa using List.all_eq_true.mp checkedBaseRows u (List.mem_range.mpr hu)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem graph_adj_iff (k j : Nat) (hk : k ≤ depth) (hj : j < count k) (u v : Fin 12) :
    (graph k j).Adj u v ↔ (sourceRows k j u.val).testBit v.val = true := by
  have h := NumericPermutations.deleted_graph_row (by decide : 0 < 12) pairs
    (List.range edgeCount) (layer k j)
    (fun i hi => NumericPermutations.checked_edge_bounds checkedEdges (List.mem_range.mp hi))
    (fun i hi => NumericPermutations.checked_edge_bounds checkedEdges (layer_index_bound k j hk hj i hi))
    (fun i hi => NumericPermutations.checked_no_loops checkedNoLoops (List.mem_range.mp hi)) u v
  change (graph k j).Adj u v ↔
    (DeletionRows.remaining 12 (DeletionRows.row pairs (List.range edgeCount))
      (DeletionRows.row pairs (layer k j)) u.val).testBit v.val = true at h
  simpa only [sourceRows, DeletionRows.remaining, baseRow_value u.val u.isLt] using h
end Order12MiddleOrbit.A03405

-- fixed host family and direct clique obstruction
namespace ContainmentCertificate

def rowGraph (n : Nat) (rows : Nat → Nat) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((rows u.val).testBit v.val = true ∨
    (rows v.val).testBit u.val = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by intro u; simp⟩
instance (n : Nat) (rows : Nat → Nat) : DecidableRel (rowGraph n rows).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((rows u.val).testBit v.val = true ∨
    (rows v.val).testBit u.val = true)))

def check (n m : Nat) (source target image : Nat → Nat) : Bool :=
  (List.range n).all fun u => decide (image u < m) &&
    (List.range n).all fun v =>
      decide (image u = image v → u = v) &&
      decide ((source u).testBit v = true → (target (image u)).testBit (image v) = true)

theorem contained_of_check {n m : Nat} (source target image : Nat → Nat)
    (G : SimpleGraph (Fin m))
    (rows : ∀ u v : Fin m, G.Adj u v ↔ (target u.val).testBit v.val = true)
    (checked : check n m source target image = true) :
    ∃ e : Fin n ↪ Fin m, ∀ u v, (rowGraph n source).Adj u v → G.Adj (e u) (e v) := by
  have hc (u : Fin n) := List.all_eq_true.mp checked u.val (List.mem_range.mpr u.isLt)
  have bound (u : Fin n) : image u.val < m :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (hc u)).1
  let e : Fin n ↪ Fin m := ⟨fun u => ⟨image u.val, bound u⟩, by
    intro u v huv
    apply Fin.ext
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hc u)).2
      v.val (List.mem_range.mpr v.isLt)
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) (congrArg Fin.val huv)⟩
  have edges (u v : Fin n) (h : (source u.val).testBit v.val = true) : G.Adj (e u) (e v) := by
    apply (rows (e u) (e v)).mpr
    have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hc u)).2
      v.val (List.mem_range.mpr v.isLt)
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp h').2) h
  refine ⟨e, ?_⟩
  intro u v h
  rcases h.2 with h | h
  · exact edges u v h
  · exact (edges v u h).symm

theorem no_embedding_of_contained {V W X : Type*}
    (P : SimpleGraph V) (G : SimpleGraph W) (H : SimpleGraph X)
    (contained : ∃ e : V ↪ W, ∀ u v, P.Adj u v → G.Adj (e u) (e v))
    (rejected : ¬ ∃ f : V ↪ X, ∀ u v, P.Adj u v → H.Adj (f u) (f v)) :
    ¬ ∃ f : W ↪ X, ∀ u v, G.Adj u v → H.Adj (f u) (f v) := by
  obtain ⟨e,he⟩ := contained
  rintro ⟨f,hf⟩
  exact rejected ⟨e.trans f,fun u v h => hf _ _ (he _ _ h)⟩

end ContainmentCertificate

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
theorem checked : BoolCliqueCover.check rawAdj accept 7 (List.range 23) [] = true := by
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
theorem pair_check : listedSets.filter (fun s =>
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
theorem checked_triangles :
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
theorem listed_maps : finListed.image (fun s => s.map Fin.valEmbedding) = listedSets := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem listed_good : finListed.filter (fun s => ¬ target.IsNClique 7 s) = ∅ := by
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

theorem host_eq_published : host = publishedHost := by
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

/-! Two-clique intersection obstructions to injective graph homomorphisms.
For a triangle-free host C, instantiate the target graph below with Cᶜ.
The source and target cliques are finite sets, so injectivity preserves
their cardinalities, distinctness, and intersection cardinalities exactly.
-/
namespace CliqueIntersection

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every bound on intersections of distinct target k-cliques also holds for
source k-cliques under an injective adjacency-preserving map. -/
theorem intersection_bound (f : V ↪ W)
    (hom : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (k b : ℕ)
    (bound : ∀ a c : Finset W, H.IsNClique k a → H.IsNClique k c →
      a ≠ c → (a ∩ c).card ≤ b)
    {s t : Finset V} (hs : G.IsNClique k s) (ht : G.IsNClique k t)
    (hne : s ≠ t) : (s ∩ t).card ≤ b := by
  have hmap : G.map f ≤ H := by
    rw [SimpleGraph.map_le_iff_le_comap]
    exact hom
  have hs' : H.IsNClique k (s.map f) := SimpleGraph.IsNClique.mono hmap hs.map
  have ht' : H.IsNClique k (t.map f) := SimpleGraph.IsNClique.mono hmap ht.map
  have hne' : s.map f ≠ t.map f := fun he => hne (Finset.map_injective f he)
  have hb := bound (s.map f) (t.map f) hs' ht' hne'
  simpa only [← Finset.map_inter, Finset.card_map] using hb

/-- A single pair of overlapping cliques can certify nonembedding, avoiding
an exhaustive search over vertex placements. -/
theorem no_embedding_of_clique_pair (k b : ℕ)
    (bound : ∀ a c : Finset W, H.IsNClique k a → H.IsNClique k c →
      a ≠ c → (a ∩ c).card ≤ b)
    {s t : Finset V} (hs : G.IsNClique k s) (ht : G.IsNClique k t)
    (hne : s ≠ t) (large : b < (s ∩ t).card) :
    ¬ ∃ f : V ↪ W, ∀ u v, G.Adj u v → H.Adj (f u) (f v) := by
  rintro ⟨f, hf⟩
  exact (Nat.not_lt_of_ge (intersection_bound f hf k b bound hs ht hne)) large

/-- The numerical obstruction used in the order-12 pilot: two distinct K7s
intersecting in at least four vertices cannot map into a graph whose
distinct K7s intersect in at most three vertices. -/
theorem no_embedding_two_seven_cliques
    (bound : ∀ a c : Finset W, H.IsNClique 7 a → H.IsNClique 7 c →
      a ≠ c → (a ∩ c).card ≤ 3)
    {s t : Finset V} (hs : G.IsNClique 7 s) (ht : G.IsNClique 7 t)
    (hne : s ≠ t) (large : 4 ≤ (s ∩ t).card) :
    ¬ ∃ f : V ↪ W, ∀ u v, G.Adj u v → H.Adj (f u) (f v) :=
  no_embedding_of_clique_pair 7 3 bound hs ht hne
    (lt_of_lt_of_le (by decide : 3 < 4) large)

/-- Finite host data need only give a covering list of all k-cliques and
check the intersection bound on distinct members of that list. -/
theorem bound_of_covering_family (k b : ℕ) (cliques : Finset (Finset W))
    (cover : ∀ a, H.IsNClique k a → a ∈ cliques)
    (checked : ∀ a ∈ cliques, ∀ c ∈ cliques, a ≠ c → (a ∩ c).card ≤ b) :
    ∀ a c : Finset W, H.IsNClique k a → H.IsNClique k c →
      a ≠ c → (a ∩ c).card ≤ b := by
  intro a c ha hc hne
  exact checked a (cover a ha) c (cover c hc) hne


end CliqueIntersection
namespace Order12MiddleLeaves
open ContainmentCertificate
def patternRows : Array (List Nat) := #[[998,997,995,224,224,799,799,799,743,487],[478,445,499,499,367,478,445,367,255],[1984,1984,1984,1984,1984,1984,1727,1407,1727,1407,1023],[430,349,507,503,430,349,430,349,255],[1920,1920,1920,1920,1920,1920,1920,1407,1791,1407,1023],[3974,3973,3971,496,4072,4056,4024,3199,1663,3447,3063,1783],[1984,1984,1960,1892,2016,2012,1851,1847,1279,1279,1023],[2816,3968,3968,3936,3808,3992,3992,3446,3823,3455,1022,1023],[3968,3968,3968,3936,3936,4056,4024,3943,3327,3327,1023,1023],[3974,3973,3971,880,4072,4056,4024,3703,3199,3327,1015,1015],[254,253,251,247,239,223,63,63]]
def patternSize (p : Nat) : Nat := (patternRows[p]!).length
def patternRow (p u : Nat) : Nat := (patternRows[p]!).getD u 0
def patternGraph (p : Nat) : SimpleGraph (Fin (patternSize p)) := rowGraph (patternSize p) (patternRow p)
instance (p : Nat) : DecidableRel (patternGraph p).Adj := inferInstanceAs (DecidableRel (rowGraph _ _).Adj)
def originalRows : Array (List Nat) := #[[32256,7553024,7118848,2327168,4886784,5572864,3933312,4225096,2123312,6029577,4424001,2785441,3473553,1245573,819587,1068060,537642,273434,152164,84564,45666,6478,1718],[4244416,4195312,4209712,4209712,3194894,3194894,1248259,2895875,2895875,1248259,2884172,2884172,1245580,1245580,983089,983089,6353472,6353472,5295488,5295488,799344,200112,983055],[254080,139008,7868544,3940608,6046208,7111680,7669760,265989,4309130,2203794,1138850,581826,385030,4201993,2104593,1055521,530241,8126467,135416,198716,164956,148076,139636],[1257728,1397760,1746944,1884672,6295296,1052608,7274528,7274528,835633,208952,696370,348212,6818307,6555141,6424842,6358284,35523,18117,10698,5580,6291503,1110224,1110224],[7766016,7946240,5592064,6989824,4798720,4798720,4601344,4601344,3571760,3752128,2656452,1328184,2130164,1065208,174598,87305,164406,82377,526789,263738,11015,5899,255],[7373824,984064,561328,1116272,2236684,4473356,585736,1140740,4478992,2242592,30723,558984,1115972,4458192,2229728,460869,6328458,5292562,3186978,7342150,921737,868881,729377]]
def targetRows : Array (List Nat) := #[[8356350,835581,1269755,6061431,3501807,2815711,4455231,4163383,6265039,2358518,3963582,5601118,4910958,7134842,7552636,7287779,7785429,7984101,7974299,7779755,7294365,6284977,4192585],[4144190,4193293,4178891,4178887,5193697,5193681,7140284,5492604,5492476,7139836,5503411,5502387,7138931,7134835,7389134,7372750,1969599,1904063,2830975,2568831,6540687,6091343,3211248],[8134526,8249597,520059,4447991,2342383,1276895,718783,8122490,4079221,6184301,7248733,7804733,7999481,4178422,6267630,7300318,7792830,131068,7991047,7665603,7175075,6143379,4054667],[7130878,6990845,6641659,6503927,2093295,7335967,1114015,1113951,7552718,8179143,7691213,8038347,1566204,1825274,1947381,1997555,8287548,8239418,8115765,7858739,1048528,5181231,3084079],[622590,442365,2796539,1398775,3589871,3589855,3787199,3787135,4816591,4635967,5731131,7058375,6254347,7315207,8197625,8268534,8158665,8175158,7599674,7600581,7329016,6285556,4194048],[1014782,7404541,7827275,7272327,6151907,3915219,7802807,7247739,3909359,6145503,8356860,7827575,7268539,3922223,6142495,7894970,1994613,2964973,4939485,522169,6418294,5422574,3464926]]
def hostRow (i u : Nat) : Nat := (originalRows[i]!).getD u 0
def targetRow (i u : Nat) : Nat := (targetRows[i]!).getD u 0
def hosts (i : Fin 6) : SimpleGraph (Fin 23) := rowGraph 23 (hostRow i.val)
instance (i : Fin 6) : DecidableRel (hosts i).Adj := inferInstanceAs (DecidableRel (rowGraph _ _).Adj)
def targets (i : Fin 6) : SimpleGraph (Fin 23) := (hosts i)ᶜ
instance (i : Fin 6) : DecidableRel (targets i).Adj := inferInstanceAs (DecidableRel ((hosts i)ᶜ).Adj)
def targetIds : Array Nat := #[0,1,1,2,3,4,1,1,4,4,5]
def targetId (p : Nat) : Fin 6 := ⟨(targetIds[p]!)%6,Nat.mod_lt _ (by decide)⟩
def masks : Fin 6 → Nat := fun i => #[0x20000080000200000320000980003500005500010e0002e000020660080f000f01202a84804a9100470501b280039a000007e00,0xa00001400003000006000001e00003c000098000130000580000b00000986002c30005860004c30018600030c00080786100f0c2001f840c3c0,0x3e00000800002000008000020000005e00011c0004580010d00041c000081e01d42003642005c4200784201e0420010f8003e080,0x60000000000000000000000000000c20001880003200006800000aa0002a8000198000cc000de0001bc0000807e0600f003984006aa000aaa00133100,0x200000000000200000200000a000082000208000288000a22001ca0003680008c6c0118d80249c80493900d55001555003ca000768000,0xe00000c00002800006000000e00008800022000011000011000001e00111c0044580022d00023c002221002221002210e02242c078200708400][i.val]!
def encoded (mask : Nat) : SimpleGraph (Fin 23) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val*23+(max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by intro i; simp⟩
instance (mask : Nat) : DecidableRel (encoded mask).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ mask.testBit ((min i j).val*23+(max i j).val) = true))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem patternRowsChecked : ∀ p : Fin 11, ∀ u v : Fin (patternSize p.val),
    (patternGraph p.val).Adj u v ↔ (patternRow p.val u.val).testBit v.val = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pattern_adj_iff (p : Nat) (hp : p < 11) (u v : Fin (patternSize p)) :
    (patternGraph p).Adj u v ↔ (patternRow p u.val).testBit v.val = true :=
  patternRowsChecked ⟨p,hp⟩ u v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked0 : ∀ u v : Fin 23,
    (targets 0).Adj u v ↔ (targetRow 0 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked0 : ∀ u v : Fin 23,
    (hosts 0).Adj u v ↔ (hostRow 0 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked0 : BoolCliqueCover.check
    (fun u v => (hostRow 0 u).testBit v) (fun _ => false) 3 (List.range 23) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked0 : ∀ u v : Fin 23,
    (hosts 0).Adj u v ↔ (encoded (masks 0)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked1 : ∀ u v : Fin 23,
    (targets 1).Adj u v ↔ (targetRow 1 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked1 : ∀ u v : Fin 23,
    (hosts 1).Adj u v ↔ (hostRow 1 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked1 : BoolCliqueCover.check
    (fun u v => (hostRow 1 u).testBit v) (fun _ => false) 3 (List.range 23) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked1 : ∀ u v : Fin 23,
    (hosts 1).Adj u v ↔ (encoded (masks 1)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked2 : ∀ u v : Fin 23,
    (targets 2).Adj u v ↔ (targetRow 2 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked2 : ∀ u v : Fin 23,
    (hosts 2).Adj u v ↔ (hostRow 2 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked2 : BoolCliqueCover.check
    (fun u v => (hostRow 2 u).testBit v) (fun _ => false) 3 (List.range 23) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked2 : ∀ u v : Fin 23,
    (hosts 2).Adj u v ↔ (encoded (masks 2)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked3 : ∀ u v : Fin 23,
    (targets 3).Adj u v ↔ (targetRow 3 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked3 : ∀ u v : Fin 23,
    (hosts 3).Adj u v ↔ (hostRow 3 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked3 : BoolCliqueCover.check
    (fun u v => (hostRow 3 u).testBit v) (fun _ => false) 3 (List.range 23) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked3 : ∀ u v : Fin 23,
    (hosts 3).Adj u v ↔ (encoded (masks 3)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked4 : ∀ u v : Fin 23,
    (targets 4).Adj u v ↔ (targetRow 4 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked4 : ∀ u v : Fin 23,
    (hosts 4).Adj u v ↔ (hostRow 4 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked4 : BoolCliqueCover.check
    (fun u v => (hostRow 4 u).testBit v) (fun _ => false) 3 (List.range 23) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked4 : ∀ u v : Fin 23,
    (hosts 4).Adj u v ↔ (encoded (masks 4)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked5 : ∀ u v : Fin 23,
    (targets 5).Adj u v ↔ (targetRow 5 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked5 : ∀ u v : Fin 23,
    (hosts 5).Adj u v ↔ (hostRow 5 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked5 : BoolCliqueCover.check
    (fun u v => (hostRow 5 u).testBit v) (fun _ => false) 3 (List.range 23) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked5 : ∀ u v : Fin 23,
    (hosts 5).Adj u v ↔ (encoded (masks 5)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_adj_iff (i : Fin 6) (u v : Fin 23) :
    (targets i).Adj u v ↔ (targetRow i.val u.val).testBit v.val = true := by
  fin_cases i
  · exact targetRowsChecked0 u v
  · exact targetRowsChecked1 u v
  · exact targetRowsChecked2 u v
  · exact targetRowsChecked3 u v
  · exact targetRowsChecked4 u v
  · exact targetRowsChecked5 u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem host_adj_iff (i : Fin 6) (u v : Fin 23) :
    (hosts i).Adj u v ↔ (hostRow i.val u.val).testBit v.val = true := by
  fin_cases i
  · exact hostRowsChecked0 u v
  · exact hostRowsChecked1 u v
  · exact hostRowsChecked2 u v
  · exact hostRowsChecked3 u v
  · exact hostRowsChecked4 u v
  · exact hostRowsChecked5 u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem triangles_checked (i : Fin 6) : BoolCliqueCover.check
    (fun u v => (hostRow i.val u).testBit v) (fun _ => false) 3 (List.range 23) [] = true := by
  fin_cases i
  · exact trianglesChecked0
  · exact trianglesChecked1
  · exact trianglesChecked2
  · exact trianglesChecked3
  · exact trianglesChecked4
  · exact trianglesChecked5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hosts_triangle_free (i : Fin 6) : (hosts i).CliqueFree 3 := by
  intro s hs
  have sub : s.map Fin.valEmbedding ⊆ (List.range 23).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    simp only [List.mem_toFinset, List.mem_range]
    exact a.isLt
  have edges (v w : Nat) (h : ((hosts i).map Fin.valEmbedding).Adj v w) :
      (hostRow i.val v).testBit w = true := by
    obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj Fin.valEmbedding (hosts i) v w).mp h
    exact (host_adj_iff i a b).mp hab
  obtain ⟨out,ha,_⟩ := BoolCliqueCover.complete ((hosts i).map Fin.valEmbedding)
    (fun u v => (hostRow i.val u).testBit v) edges (fun _ => false) 3 (List.range 23) []
    (s.map Fin.valEmbedding) (triangles_checked i) sub hs.map
  cases ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hosts_eq_encoded (i : Fin 6) : hosts i = encoded (masks i) := by
  ext u v
  fin_cases i
  · exact maskChecked0 u v
  · exact maskChecked1 u v
  · exact maskChecked2 u v
  · exact maskChecked3 u v
  · exact maskChecked4 u v
  · exact maskChecked5 u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encoded_triangle_free (i : Fin 6) : (encoded (masks i)).CliqueFree 3 := by
  rw [← hosts_eq_encoded]
  exact hosts_triangle_free i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem host5_eq : hosts 5 = HostOneCliques.publishedHost := by
  have h : ∀ u v : Fin 23, (hosts 5).Adj u v ↔ HostOneCliques.publishedHost.Adj u v := by decide +kernel
  ext u v
  exact h u v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def patternTenGraph : SimpleGraph (Fin 8) := patternGraph 10
instance : DecidableRel patternTenGraph.Adj := inferInstanceAs
  (DecidableRel (rowGraph 8 (patternRow 10)).Adj)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pattern10_rejected : ¬ ∃ f : Fin (patternSize 10) ↪ Fin 23,
    ∀ u v, (patternGraph 10).Adj u v → (targets (targetId 10)).Adj (f u) (f v) := by
  change ¬ ∃ f : Fin 8 ↪ Fin 23,
    ∀ u v, patternTenGraph.Adj u v → (hosts 5)ᶜ.Adj (f u) (f v)
  rw [host5_eq]
  exact CliqueIntersection.no_embedding_two_seven_cliques HostOneCliques.published_pair_bound
    (s := {0,1,2,3,4,5,6}) (t := {0,1,2,3,4,5,7})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Order12MiddleLeaves

-- all representative containment maps
namespace Order12MiddleLeaves
open ContainmentCertificate Order12MiddleOrbit.A03405
def containmentData : Array (Array (Nat × Nat)) := #[#[(0,801421668880)],#[(0,715522114883),(0,715522184515),(0,801421668880),(0,801421738512),(0,728944095760)],#[(0,715522114883),(0,715522184515),(0,715522184515),(0,715522778435),(0,715522778435),(0,715522114883),(0,801421461075),(0,801421530707),(0,801421668880),(0,784527852867),(0,784527852867),(0,801421738512),(0,784526873923),(0,801421738512),(0,801421808144),(0,801421808144),(0,801421668880),(0,801421668880),(0,715522114883),(0,715522184515),(0,728944095760),(0,728944165392),(0,801421668880),(0,715522184515),(0,801421738512),(0,784241591619)],#[(0,715522184515),(0,715522184515),(0,715522184515),(0,715522114883),(0,715522184515),(0,715522180419),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522774339),(0,509649945923),(0,715522774339),(0,578369037635),(0,647071737155),(0,801421461075),(0,801421530707),(0,801421530707),(0,801421665875),(0,801421665875),(0,801421461075),(0,801421461076),(0,801421530708),(0,801421668880),(0,784527852867),(0,784527852867),(0,784527922499),(0,784527852867),(0,784527918403),(0,784527852867),(0,801421461076),(0,801421530708),(0,801421738512),(0,784526873923),(0,784527271235),(0,784526804291),(0,801421530708),(0,801421461076),(0,801421530708),(0,801421738512),(0,784510096707),(0,784510559555),(0,801421530708),(0,801421738512),(0,801421668880),(0,801421738512),(0,801421668880),(0,801421734416),(0,784527852867),(0,784527852867),(0,801421808144),(0,801421808144),(1,24569878083),(1,24569878083),(0,801421808144),(0,784526873923),(1,24587695683),(0,801421808144),(1,33123113043),(1,33123113043),(0,801421738512),(0,801421808144),(0,801421808144),(1,28844922963),(1,28844922963),(0,801421804048),(0,788823028240),(1,28861699923),(0,801421804048),(0,793117086224),(0,797395276304),(0,801421668880),(0,715522114883),(0,715522184515),(0,715522184515),(0,715522778435),(0,715522778435),(0,715522114883),(0,728943887955),(0,728943957587),(0,728944095760),(0,784527852867),(0,784527852867),(0,728944165392),(0,784526873923),(0,728944165392),(0,728944235024),(0,728944235024),(0,728944095760),(0,728944095760),(0,715522184515),(0,715522778435),(0,784526873923),(0,724665975312),(0,724665975312),(0,715522114883),(0,715522184515),(0,715522114883),(0,801421668880),(0,801421738512),(0,801421668880),(0,784241591619),(0,715522184515),(0,715522778435),(0,715522114883),(0,801421530707),(0,784527852867),(0,784527852867),(0,801421738512),(0,784526873923),(0,801421808144),(0,801421668880),(0,715522184515),(0,801421738512),(0,801421668880),(0,716075763011),(0,784241661251),(0,647340107075),(0,784526873923),(0,793117016592),(0,793117016592),(0,784241591619),(0,784241661251),(1,24348559203),(0,784527852867),(0,715522114883),(0,715522184515),(1,20241356883)],#[(0,715522184515),(0,715522184515),(0,715522184515),(0,715522184515),(0,715522184515),(0,715522184515),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522184515),(0,715522778435),(0,715522774339),(0,715522770243),(0,509649945923),(0,509650015555),(0,578369033539),(0,715522770243),(0,578369037635),(0,578369037635),(0,715522774339),(0,647071737155),(0,647071737155),(0,647071143235),(0,715522778435),(0,801421530707),(0,801421530707),(0,801421530707),(0,801421461075),(0,801421530707),(0,801421526611),(0,801421665875),(0,801421665875),(0,801421665875),(0,801421665875),(0,801421661779),(0,788822820435),(0,801421661779),(0,793116943955),(0,797395134035),(0,801421461076),(0,801421530708),(0,801421530708),(0,801421600340),(0,801421600340),(0,801421461076),(0,801421461076),(0,801421530708),(0,784527852867),(0,784527922499),(0,784527922499),(0,784527852867),(0,784527922499),(0,784527852867),(0,784527852867),(0,784527922499),(0,784527918403),(0,784528254275),(0,784527852867),(0,784527852867),(0,784527852867),(0,784527852867),(0,784528246083),(0,801421461076),(0,801421530708),(0,801421530708),(0,788822820436),(0,793116808788),(0,801421461076),(0,801421461076),(0,801421530708),(0,801421738512),(0,784526873923),(0,784526869827),(0,784527271235),(0,784527271235),(0,784527267139),(0,509936207171),(0,784526873923),(0,784527271235),(0,801421530708),(0,793116878420),(0,801421461076),(0,801421530708),(0,801421461076),(0,801421530708),(0,801421530708),(0,788822820436),(0,793116808788),(0,801421461076),(0,801421461076),(0,801421530708),(0,801421738512),(0,784510096707),(0,784510096707),(0,784510559555),(0,784510559555),(0,784510096707),(0,784510555459),(0,578654119235),(0,801421530708),(0,797395068500),(0,801421530708),(0,793116808788),(0,801421530708),(0,655963137620),(0,801421461076),(0,801421530708),(0,801421461076),(0,801421530708),(0,801421738512),(0,784241661251),(0,784242189635),(0,647340107075),(0,801421530708),(0,728944027220),(0,801421530708),(0,801421738512),(2,8498000966160),(2,8498002084641),(0,801421668880),(0,801421738512),(2,8498002084368),(3,46042420803),(0,801421738512),(3,46059255363),(0,801421738512),(2,8498000966160),(2,8498002084641),(0,801421738512),(0,801421738512),(2,8498002080272),(4,0x9b8a6543210),(0,801421734416),(0,784527852867),(0,784527852867),(0,784527922499),(0,784527852867),(0,784527918403),(0,784527852867),(3,37440742803),(3,37440742803),(0,801421808144),(4,0x9b8a7654210),(4,0x9b8a7654210),(0,801421808144),(3,46061348163),(0,801421808144),(0,801421808144),(4,0x9b7a8654321),(1,24569878083),(1,24569878083),(1,24569878083),(1,24569878083),(1,24569878083),(1,24569878083),(4,0x9b7a8654210),(4,0x9b8a7653210),(0,801421808144),(0,784526873923),(0,784527271235),(0,784526804291),(3,33162552723),(10,1891276833),(10,1891276833),(0,801421808144),(1,24586651203),(1,24586651203),(1,24587695683),(1,24587695683),(1,24587695683),(7,0xb7a896534210),(3,46046602563),(3,46046602563),(0,801421808144),(0,784510096707),(0,784510559555),(0,801421808144),(0,801421808144),(1,24605390403),(1,24605390403),(3,33179592003),(0,801421738512),(0,801421808144),(1,33123113043),(1,33123113043),(1,33123113043),(1,33123113043),(1,33123113043),(1,33123113043),(2,8498002084368),(3,46026496083),(3,46043273043),(0,801421738512),(0,801421668880),(3,46026496083),(3,46026496083),(0,801421808144),(1,41749734723),(1,41749734723),(0,801421808144),(3,46043273043),(1,33177625923),(1,28844922963),(1,28844922963),(1,28844922963),(1,28844922963),(1,28844922963),(1,28844922963),(4,0x9b8a6543210),(4,0x9b8a6543210),(3,46044321363),(0,801421804048),(0,801421668880),(0,801421799952),(0,784527852867),(0,784527852867),(0,788823028240),(0,788823097872),(0,793117082128),(0,801421804048),(0,788823028240),(0,793117082128),(1,28861699923),(1,28861699923),(1,28861699923),(3,46028592723),(3,46028592723),(4,0x9b7a8654321),(0,801421799952),(3,46028592723),(3,46028592723),(0,793117086224),(0,793117086224),(3,45287446083),(0,784526873923),(0,801421804048),(0,793117086224),(1,28878473043),(1,28878473043),(3,46046410323),(0,801421804048),(0,797395276304),(1,28864845123),(1,28864845123),(0,797395276304),(3,46046410323),(0,797395206672),(0,797395276304),(1,28882478403),(0,801421808144),(2,8498000966160),(3,45993990243),(0,801421738512),(0,801421668880),(0,801421738512),(0,801421734416),(0,788823028240),(3,45995038563),(0,801421738512),(0,801421734416),(0,788823028240),(0,793117086224),(0,801421738512),(0,655963345424),(0,728944235024),(0,715522184515),(0,715522184515),(0,715522184515),(0,715522114883),(0,715522184515),(0,715522180419),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522774339),(0,784527852867),(0,715522774339),(0,784527852867),(0,647071737155),(0,728943887955),(0,728943957587),(0,728943957587),(0,728944092755),(0,728944092755),(0,728943887955),(0,728943887956),(0,728943957588),(0,728944095760),(0,784527852867),(0,784527852867),(0,784527922499),(0,784527852867),(0,784527918403),(0,784527852867),(0,728943887956),(0,728943957588),(0,728944165392),(0,784526873923),(0,509936207171),(0,784526804291),(0,728943957588),(0,728943887956),(0,728943957588),(0,728944165392),(0,784510096707),(0,784510559555),(0,728943957588),(0,728944165392),(0,728944095760),(0,728944165392),(0,728944095760),(0,728944161296),(0,784527852867),(0,784527852867),(0,728944235024),(0,728944235024),(6,0x9ba87564310),(6,0x9ba87564321),(0,728944235024),(0,784526873923),(3,46046602563),(0,728944165392),(1,41713043283),(1,41713043283),(0,728944165392),(0,728944235024),(0,728944235024),(2,0x9b8a7643210),(3,45289346643),(0,728944230928),(0,784527852867),(3,45289346643),(0,728944230928),(10,2277151248),(0,728944235024),(0,728944095760),(0,715522184515),(0,715522184515),(0,715522778435),(0,715522778435),(0,715522778435),(0,715522774339),(0,578369037635),(0,724665767507),(0,724665767507),(0,784527922499),(0,784527918403),(0,784526873923),(0,784527271235),(0,784526804291),(0,724665767508),(0,724665697876),(0,724665767508),(0,724665975312),(0,784510096707),(0,578653656387),(0,724665975312),(0,724666044944),(3,46062331203),(3,46062331203),(0,724665975312),(0,784526873923),(0,724666044944),(0,724665975312),(1,28861699923),(0,724665975312),(0,724666044944),(0,715522114883),(0,715522184515),(0,715522184515),(0,715522114883),(0,715522114883),(0,715522778435),(0,715522778435),(0,715522114883),(0,715522114883),(0,715522114883),(0,715522114883),(0,801421461075),(0,801421530707),(0,801421461075),(0,801421668880),(0,784527852867),(0,784527852867),(0,784527922499),(0,801421738512),(0,784526873923),(0,784526873923),(0,801421738512),(0,784241591619),(0,784241591619),(0,801421668880),(0,715522114883),(0,801421668880),(0,801421808144),(0,801421808144),(0,801421668880),(0,801421668880),(0,801421668880),(0,801421668880),(0,801421668880),(0,784241661251),(0,647071143235),(0,647071737155),(0,784510096707),(0,784510559555),(0,655963067988),(0,655963275792),(1,24319080003),(0,655963275792),(0,655963275792),(0,578368443715),(0,578368443715),(0,784526873923),(0,793117016592),(0,793117016592),(0,784241591619),(0,784241661251),(0,784241591619),(4,0x9b8a6543210),(0,784527852867),(0,784241591619),(0,715522114883),(10,2746844756),(0,784527852867),(0,715522184515),(0,715522180419),(0,715522778435),(0,715522778435),(0,715522774339),(0,509649945923),(0,715522774339),(0,578654119235),(0,801421530707),(0,801421665875),(0,801421461075),(0,801421530708),(0,784527852867),(0,784527852867),(0,784527922499),(0,784527852867),(0,784527918403),(0,784527852867),(0,801421461076),(0,801421530708),(0,801421738512),(0,784526873923),(0,647373530435),(0,784526804291),(0,801421530708),(0,801421530708),(0,801421530708),(0,801421734416),(0,784527852867),(0,784527852867),(0,801421808144),(0,801421808144),(3,45559014723),(0,784526873923),(6,8498001101601),(1,33123113043),(0,801421738512),(0,801421808144),(1,28844922963),(1,28844922963),(0,801421804048),(0,788823028240),(3,45558822483),(0,801421804048),(0,788823028240),(0,801421668880),(0,715522184515),(0,715522778435),(0,715522114883),(0,801421530707),(0,784527852867),(0,784527852867),(0,801421738512),(0,784526873923),(0,801421808144),(0,801421668880),(0,715522184515),(0,715522778435),(0,784526873923),(0,801421738512),(0,801421808144),(0,715522114883),(0,715522184515),(0,715522114883),(0,801421668880),(0,801421738512),(0,801421668880),(0,784241591619),(0,797394998868),(3,33195320643),(0,784241661251),(0,784526873923),(0,784526873923),(2,0xba987654210),(3,50088863043),(0,716075763011),(0,716075832643),(0,716075763011),(4,0xba986543210),(0,784527852867),(0,784241591619),(0,715522114883),(5,0xba9876543210),(0,784526804291),(0,784241661251),(0,784241661251),(0,647340107075),(0,647340107075),(0,784510096707),(0,647340102979),(0,578369037635),(0,793116808787),(0,793116808787),(0,784527922499),(0,784527918403),(0,784526873923),(0,784527271235),(0,784526804291),(0,793116808788),(0,793116739156),(0,793116808788),(0,793117016592),(0,784510096707),(0,716059518275),(0,793117016592),(0,793117086224),(1,24301385283),(1,24301385283),(0,793117016592),(0,784526873923),(0,793117086224),(0,793117016592),(1,28593207123),(0,793117016592),(0,793117086224),(0,784241591619),(0,784241661251),(0,784241661251),(0,647340107075),(0,647340107075),(0,784241591619),(1,24348559203),(1,24348559203),(2,0xba897543210),(0,784527852867),(0,784527852867),(2,0xba897654210),(0,784526873923),(2,0xba897654210),(0,784527852867),(6,0xba987564310),(1,50034476883),(2,0xba897643210),(0,784241661251),(0,578368443715),(0,784526873923),(0,793117016592),(0,793117016592),(0,784241591619),(0,716075763011),(0,715522184515),(0,715522778435),(0,578653656387),(0,578653656387),(0,578653656387),(0,655963067988),(0,655963275792),(1,24587695683),(0,655963275792),(0,655963275792),(0,715522184515),(0,715522778435),(1,20242405203),(2,9593470403088),(7,0xab9876543102),(0,715522114883),(0,715522184515),(0,715522114883),(4,0x9b8a6543210),(0,647374112067),(0,784241591619),(0,715522184515),(0,715522778435),(0,715522114883),(1,24549955683),(1,20241356883),(1,20241356883),(2,8493975552528),(0,647373133123),(8,0xba9876543210),(1,28844922963),(0,715522184515),(9,0xba9876543210),(0,715522114883)]]
def selectedPattern (k j : Nat) : Nat := ((containmentData[k]!)[j]!).1
def selectedImage (k j u : Nat) : Nat := (((containmentData[k]!)[j]!).2).shiftRight (4*u)%16
def containmentCheck (k j : Nat) : Bool :=
  decide (selectedPattern k j < 11) &&
    ContainmentCertificate.check (patternSize (selectedPattern k j)) 12
      (patternRow (selectedPattern k j)) (sourceRows k j) (selectedImage k j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer0Block0 : CheckedBlocks.block (containmentCheck 0) 1 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer0 : (List.range 1).all (containmentCheck 0) = true := by
  apply CheckedBlocks.all_of_blocks (containmentCheck 0) 1 4 1 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedContainmentLayer0Block0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer1Block0 : CheckedBlocks.block (containmentCheck 1) 5 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer1Block1 : CheckedBlocks.block (containmentCheck 1) 5 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer1 : (List.range 5).all (containmentCheck 1) = true := by
  apply CheckedBlocks.all_of_blocks (containmentCheck 1) 5 4 2 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedContainmentLayer1Block0
  · exact checkedContainmentLayer1Block1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block0 : CheckedBlocks.block (containmentCheck 2) 26 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block1 : CheckedBlocks.block (containmentCheck 2) 26 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block2 : CheckedBlocks.block (containmentCheck 2) 26 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block3 : CheckedBlocks.block (containmentCheck 2) 26 4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block4 : CheckedBlocks.block (containmentCheck 2) 26 4 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block5 : CheckedBlocks.block (containmentCheck 2) 26 4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block6 : CheckedBlocks.block (containmentCheck 2) 26 4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2 : (List.range 26).all (containmentCheck 2) = true := by
  apply CheckedBlocks.all_of_blocks (containmentCheck 2) 26 4 7 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedContainmentLayer2Block0
  · exact checkedContainmentLayer2Block1
  · exact checkedContainmentLayer2Block2
  · exact checkedContainmentLayer2Block3
  · exact checkedContainmentLayer2Block4
  · exact checkedContainmentLayer2Block5
  · exact checkedContainmentLayer2Block6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block0 : CheckedBlocks.block (containmentCheck 3) 128 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block1 : CheckedBlocks.block (containmentCheck 3) 128 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block2 : CheckedBlocks.block (containmentCheck 3) 128 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block3 : CheckedBlocks.block (containmentCheck 3) 128 4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block4 : CheckedBlocks.block (containmentCheck 3) 128 4 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block5 : CheckedBlocks.block (containmentCheck 3) 128 4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block6 : CheckedBlocks.block (containmentCheck 3) 128 4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block7 : CheckedBlocks.block (containmentCheck 3) 128 4 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block8 : CheckedBlocks.block (containmentCheck 3) 128 4 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block9 : CheckedBlocks.block (containmentCheck 3) 128 4 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block10 : CheckedBlocks.block (containmentCheck 3) 128 4 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block11 : CheckedBlocks.block (containmentCheck 3) 128 4 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block12 : CheckedBlocks.block (containmentCheck 3) 128 4 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block13 : CheckedBlocks.block (containmentCheck 3) 128 4 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block14 : CheckedBlocks.block (containmentCheck 3) 128 4 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block15 : CheckedBlocks.block (containmentCheck 3) 128 4 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block16 : CheckedBlocks.block (containmentCheck 3) 128 4 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block17 : CheckedBlocks.block (containmentCheck 3) 128 4 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block18 : CheckedBlocks.block (containmentCheck 3) 128 4 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block19 : CheckedBlocks.block (containmentCheck 3) 128 4 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block20 : CheckedBlocks.block (containmentCheck 3) 128 4 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block21 : CheckedBlocks.block (containmentCheck 3) 128 4 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block22 : CheckedBlocks.block (containmentCheck 3) 128 4 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block23 : CheckedBlocks.block (containmentCheck 3) 128 4 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block24 : CheckedBlocks.block (containmentCheck 3) 128 4 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block25 : CheckedBlocks.block (containmentCheck 3) 128 4 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block26 : CheckedBlocks.block (containmentCheck 3) 128 4 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block27 : CheckedBlocks.block (containmentCheck 3) 128 4 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block28 : CheckedBlocks.block (containmentCheck 3) 128 4 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block29 : CheckedBlocks.block (containmentCheck 3) 128 4 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block30 : CheckedBlocks.block (containmentCheck 3) 128 4 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block31 : CheckedBlocks.block (containmentCheck 3) 128 4 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3 : (List.range 128).all (containmentCheck 3) = true := by
  apply CheckedBlocks.all_of_blocks (containmentCheck 3) 128 4 32 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedContainmentLayer3Block0
  · exact checkedContainmentLayer3Block1
  · exact checkedContainmentLayer3Block2
  · exact checkedContainmentLayer3Block3
  · exact checkedContainmentLayer3Block4
  · exact checkedContainmentLayer3Block5
  · exact checkedContainmentLayer3Block6
  · exact checkedContainmentLayer3Block7
  · exact checkedContainmentLayer3Block8
  · exact checkedContainmentLayer3Block9
  · exact checkedContainmentLayer3Block10
  · exact checkedContainmentLayer3Block11
  · exact checkedContainmentLayer3Block12
  · exact checkedContainmentLayer3Block13
  · exact checkedContainmentLayer3Block14
  · exact checkedContainmentLayer3Block15
  · exact checkedContainmentLayer3Block16
  · exact checkedContainmentLayer3Block17
  · exact checkedContainmentLayer3Block18
  · exact checkedContainmentLayer3Block19
  · exact checkedContainmentLayer3Block20
  · exact checkedContainmentLayer3Block21
  · exact checkedContainmentLayer3Block22
  · exact checkedContainmentLayer3Block23
  · exact checkedContainmentLayer3Block24
  · exact checkedContainmentLayer3Block25
  · exact checkedContainmentLayer3Block26
  · exact checkedContainmentLayer3Block27
  · exact checkedContainmentLayer3Block28
  · exact checkedContainmentLayer3Block29
  · exact checkedContainmentLayer3Block30
  · exact checkedContainmentLayer3Block31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block0 : CheckedBlocks.block (containmentCheck 4) 606 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block1 : CheckedBlocks.block (containmentCheck 4) 606 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block2 : CheckedBlocks.block (containmentCheck 4) 606 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block3 : CheckedBlocks.block (containmentCheck 4) 606 4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block4 : CheckedBlocks.block (containmentCheck 4) 606 4 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block5 : CheckedBlocks.block (containmentCheck 4) 606 4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block6 : CheckedBlocks.block (containmentCheck 4) 606 4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block7 : CheckedBlocks.block (containmentCheck 4) 606 4 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block8 : CheckedBlocks.block (containmentCheck 4) 606 4 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block9 : CheckedBlocks.block (containmentCheck 4) 606 4 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block10 : CheckedBlocks.block (containmentCheck 4) 606 4 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block11 : CheckedBlocks.block (containmentCheck 4) 606 4 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block12 : CheckedBlocks.block (containmentCheck 4) 606 4 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block13 : CheckedBlocks.block (containmentCheck 4) 606 4 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block14 : CheckedBlocks.block (containmentCheck 4) 606 4 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block15 : CheckedBlocks.block (containmentCheck 4) 606 4 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block16 : CheckedBlocks.block (containmentCheck 4) 606 4 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block17 : CheckedBlocks.block (containmentCheck 4) 606 4 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block18 : CheckedBlocks.block (containmentCheck 4) 606 4 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block19 : CheckedBlocks.block (containmentCheck 4) 606 4 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block20 : CheckedBlocks.block (containmentCheck 4) 606 4 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block21 : CheckedBlocks.block (containmentCheck 4) 606 4 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block22 : CheckedBlocks.block (containmentCheck 4) 606 4 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block23 : CheckedBlocks.block (containmentCheck 4) 606 4 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block24 : CheckedBlocks.block (containmentCheck 4) 606 4 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block25 : CheckedBlocks.block (containmentCheck 4) 606 4 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block26 : CheckedBlocks.block (containmentCheck 4) 606 4 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block27 : CheckedBlocks.block (containmentCheck 4) 606 4 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block28 : CheckedBlocks.block (containmentCheck 4) 606 4 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block29 : CheckedBlocks.block (containmentCheck 4) 606 4 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block30 : CheckedBlocks.block (containmentCheck 4) 606 4 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block31 : CheckedBlocks.block (containmentCheck 4) 606 4 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block32 : CheckedBlocks.block (containmentCheck 4) 606 4 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block33 : CheckedBlocks.block (containmentCheck 4) 606 4 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block34 : CheckedBlocks.block (containmentCheck 4) 606 4 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block35 : CheckedBlocks.block (containmentCheck 4) 606 4 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block36 : CheckedBlocks.block (containmentCheck 4) 606 4 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block37 : CheckedBlocks.block (containmentCheck 4) 606 4 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block38 : CheckedBlocks.block (containmentCheck 4) 606 4 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block39 : CheckedBlocks.block (containmentCheck 4) 606 4 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block40 : CheckedBlocks.block (containmentCheck 4) 606 4 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block41 : CheckedBlocks.block (containmentCheck 4) 606 4 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block42 : CheckedBlocks.block (containmentCheck 4) 606 4 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block43 : CheckedBlocks.block (containmentCheck 4) 606 4 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block44 : CheckedBlocks.block (containmentCheck 4) 606 4 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block45 : CheckedBlocks.block (containmentCheck 4) 606 4 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block46 : CheckedBlocks.block (containmentCheck 4) 606 4 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block47 : CheckedBlocks.block (containmentCheck 4) 606 4 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block48 : CheckedBlocks.block (containmentCheck 4) 606 4 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block49 : CheckedBlocks.block (containmentCheck 4) 606 4 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block50 : CheckedBlocks.block (containmentCheck 4) 606 4 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block51 : CheckedBlocks.block (containmentCheck 4) 606 4 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block52 : CheckedBlocks.block (containmentCheck 4) 606 4 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block53 : CheckedBlocks.block (containmentCheck 4) 606 4 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block54 : CheckedBlocks.block (containmentCheck 4) 606 4 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block55 : CheckedBlocks.block (containmentCheck 4) 606 4 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block56 : CheckedBlocks.block (containmentCheck 4) 606 4 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block57 : CheckedBlocks.block (containmentCheck 4) 606 4 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block58 : CheckedBlocks.block (containmentCheck 4) 606 4 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block59 : CheckedBlocks.block (containmentCheck 4) 606 4 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block60 : CheckedBlocks.block (containmentCheck 4) 606 4 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block61 : CheckedBlocks.block (containmentCheck 4) 606 4 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block62 : CheckedBlocks.block (containmentCheck 4) 606 4 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block63 : CheckedBlocks.block (containmentCheck 4) 606 4 63 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block64 : CheckedBlocks.block (containmentCheck 4) 606 4 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block65 : CheckedBlocks.block (containmentCheck 4) 606 4 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block66 : CheckedBlocks.block (containmentCheck 4) 606 4 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block67 : CheckedBlocks.block (containmentCheck 4) 606 4 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block68 : CheckedBlocks.block (containmentCheck 4) 606 4 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block69 : CheckedBlocks.block (containmentCheck 4) 606 4 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block70 : CheckedBlocks.block (containmentCheck 4) 606 4 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block71 : CheckedBlocks.block (containmentCheck 4) 606 4 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block72 : CheckedBlocks.block (containmentCheck 4) 606 4 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block73 : CheckedBlocks.block (containmentCheck 4) 606 4 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block74 : CheckedBlocks.block (containmentCheck 4) 606 4 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block75 : CheckedBlocks.block (containmentCheck 4) 606 4 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block76 : CheckedBlocks.block (containmentCheck 4) 606 4 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block77 : CheckedBlocks.block (containmentCheck 4) 606 4 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block78 : CheckedBlocks.block (containmentCheck 4) 606 4 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block79 : CheckedBlocks.block (containmentCheck 4) 606 4 79 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block80 : CheckedBlocks.block (containmentCheck 4) 606 4 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block81 : CheckedBlocks.block (containmentCheck 4) 606 4 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block82 : CheckedBlocks.block (containmentCheck 4) 606 4 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block83 : CheckedBlocks.block (containmentCheck 4) 606 4 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block84 : CheckedBlocks.block (containmentCheck 4) 606 4 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block85 : CheckedBlocks.block (containmentCheck 4) 606 4 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block86 : CheckedBlocks.block (containmentCheck 4) 606 4 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block87 : CheckedBlocks.block (containmentCheck 4) 606 4 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block88 : CheckedBlocks.block (containmentCheck 4) 606 4 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block89 : CheckedBlocks.block (containmentCheck 4) 606 4 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block90 : CheckedBlocks.block (containmentCheck 4) 606 4 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block91 : CheckedBlocks.block (containmentCheck 4) 606 4 91 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block92 : CheckedBlocks.block (containmentCheck 4) 606 4 92 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block93 : CheckedBlocks.block (containmentCheck 4) 606 4 93 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block94 : CheckedBlocks.block (containmentCheck 4) 606 4 94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block95 : CheckedBlocks.block (containmentCheck 4) 606 4 95 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block96 : CheckedBlocks.block (containmentCheck 4) 606 4 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block97 : CheckedBlocks.block (containmentCheck 4) 606 4 97 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block98 : CheckedBlocks.block (containmentCheck 4) 606 4 98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block99 : CheckedBlocks.block (containmentCheck 4) 606 4 99 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block100 : CheckedBlocks.block (containmentCheck 4) 606 4 100 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block101 : CheckedBlocks.block (containmentCheck 4) 606 4 101 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block102 : CheckedBlocks.block (containmentCheck 4) 606 4 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block103 : CheckedBlocks.block (containmentCheck 4) 606 4 103 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block104 : CheckedBlocks.block (containmentCheck 4) 606 4 104 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block105 : CheckedBlocks.block (containmentCheck 4) 606 4 105 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block106 : CheckedBlocks.block (containmentCheck 4) 606 4 106 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block107 : CheckedBlocks.block (containmentCheck 4) 606 4 107 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block108 : CheckedBlocks.block (containmentCheck 4) 606 4 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block109 : CheckedBlocks.block (containmentCheck 4) 606 4 109 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block110 : CheckedBlocks.block (containmentCheck 4) 606 4 110 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block111 : CheckedBlocks.block (containmentCheck 4) 606 4 111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block112 : CheckedBlocks.block (containmentCheck 4) 606 4 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block113 : CheckedBlocks.block (containmentCheck 4) 606 4 113 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block114 : CheckedBlocks.block (containmentCheck 4) 606 4 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block115 : CheckedBlocks.block (containmentCheck 4) 606 4 115 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block116 : CheckedBlocks.block (containmentCheck 4) 606 4 116 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block117 : CheckedBlocks.block (containmentCheck 4) 606 4 117 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block118 : CheckedBlocks.block (containmentCheck 4) 606 4 118 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block119 : CheckedBlocks.block (containmentCheck 4) 606 4 119 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block120 : CheckedBlocks.block (containmentCheck 4) 606 4 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block121 : CheckedBlocks.block (containmentCheck 4) 606 4 121 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block122 : CheckedBlocks.block (containmentCheck 4) 606 4 122 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block123 : CheckedBlocks.block (containmentCheck 4) 606 4 123 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block124 : CheckedBlocks.block (containmentCheck 4) 606 4 124 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block125 : CheckedBlocks.block (containmentCheck 4) 606 4 125 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block126 : CheckedBlocks.block (containmentCheck 4) 606 4 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block127 : CheckedBlocks.block (containmentCheck 4) 606 4 127 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block128 : CheckedBlocks.block (containmentCheck 4) 606 4 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block129 : CheckedBlocks.block (containmentCheck 4) 606 4 129 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block130 : CheckedBlocks.block (containmentCheck 4) 606 4 130 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block131 : CheckedBlocks.block (containmentCheck 4) 606 4 131 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block132 : CheckedBlocks.block (containmentCheck 4) 606 4 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block133 : CheckedBlocks.block (containmentCheck 4) 606 4 133 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block134 : CheckedBlocks.block (containmentCheck 4) 606 4 134 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block135 : CheckedBlocks.block (containmentCheck 4) 606 4 135 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block136 : CheckedBlocks.block (containmentCheck 4) 606 4 136 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block137 : CheckedBlocks.block (containmentCheck 4) 606 4 137 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block138 : CheckedBlocks.block (containmentCheck 4) 606 4 138 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block139 : CheckedBlocks.block (containmentCheck 4) 606 4 139 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block140 : CheckedBlocks.block (containmentCheck 4) 606 4 140 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block141 : CheckedBlocks.block (containmentCheck 4) 606 4 141 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block142 : CheckedBlocks.block (containmentCheck 4) 606 4 142 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block143 : CheckedBlocks.block (containmentCheck 4) 606 4 143 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block144 : CheckedBlocks.block (containmentCheck 4) 606 4 144 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block145 : CheckedBlocks.block (containmentCheck 4) 606 4 145 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block146 : CheckedBlocks.block (containmentCheck 4) 606 4 146 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block147 : CheckedBlocks.block (containmentCheck 4) 606 4 147 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block148 : CheckedBlocks.block (containmentCheck 4) 606 4 148 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block149 : CheckedBlocks.block (containmentCheck 4) 606 4 149 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block150 : CheckedBlocks.block (containmentCheck 4) 606 4 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block151 : CheckedBlocks.block (containmentCheck 4) 606 4 151 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4 : (List.range 606).all (containmentCheck 4) = true := by
  apply CheckedBlocks.all_of_blocks (containmentCheck 4) 606 4 152 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact checkedContainmentLayer4Block0
  · exact checkedContainmentLayer4Block1
  · exact checkedContainmentLayer4Block2
  · exact checkedContainmentLayer4Block3
  · exact checkedContainmentLayer4Block4
  · exact checkedContainmentLayer4Block5
  · exact checkedContainmentLayer4Block6
  · exact checkedContainmentLayer4Block7
  · exact checkedContainmentLayer4Block8
  · exact checkedContainmentLayer4Block9
  · exact checkedContainmentLayer4Block10
  · exact checkedContainmentLayer4Block11
  · exact checkedContainmentLayer4Block12
  · exact checkedContainmentLayer4Block13
  · exact checkedContainmentLayer4Block14
  · exact checkedContainmentLayer4Block15
  · exact checkedContainmentLayer4Block16
  · exact checkedContainmentLayer4Block17
  · exact checkedContainmentLayer4Block18
  · exact checkedContainmentLayer4Block19
  · exact checkedContainmentLayer4Block20
  · exact checkedContainmentLayer4Block21
  · exact checkedContainmentLayer4Block22
  · exact checkedContainmentLayer4Block23
  · exact checkedContainmentLayer4Block24
  · exact checkedContainmentLayer4Block25
  · exact checkedContainmentLayer4Block26
  · exact checkedContainmentLayer4Block27
  · exact checkedContainmentLayer4Block28
  · exact checkedContainmentLayer4Block29
  · exact checkedContainmentLayer4Block30
  · exact checkedContainmentLayer4Block31
  · exact checkedContainmentLayer4Block32
  · exact checkedContainmentLayer4Block33
  · exact checkedContainmentLayer4Block34
  · exact checkedContainmentLayer4Block35
  · exact checkedContainmentLayer4Block36
  · exact checkedContainmentLayer4Block37
  · exact checkedContainmentLayer4Block38
  · exact checkedContainmentLayer4Block39
  · exact checkedContainmentLayer4Block40
  · exact checkedContainmentLayer4Block41
  · exact checkedContainmentLayer4Block42
  · exact checkedContainmentLayer4Block43
  · exact checkedContainmentLayer4Block44
  · exact checkedContainmentLayer4Block45
  · exact checkedContainmentLayer4Block46
  · exact checkedContainmentLayer4Block47
  · exact checkedContainmentLayer4Block48
  · exact checkedContainmentLayer4Block49
  · exact checkedContainmentLayer4Block50
  · exact checkedContainmentLayer4Block51
  · exact checkedContainmentLayer4Block52
  · exact checkedContainmentLayer4Block53
  · exact checkedContainmentLayer4Block54
  · exact checkedContainmentLayer4Block55
  · exact checkedContainmentLayer4Block56
  · exact checkedContainmentLayer4Block57
  · exact checkedContainmentLayer4Block58
  · exact checkedContainmentLayer4Block59
  · exact checkedContainmentLayer4Block60
  · exact checkedContainmentLayer4Block61
  · exact checkedContainmentLayer4Block62
  · exact checkedContainmentLayer4Block63
  · exact checkedContainmentLayer4Block64
  · exact checkedContainmentLayer4Block65
  · exact checkedContainmentLayer4Block66
  · exact checkedContainmentLayer4Block67
  · exact checkedContainmentLayer4Block68
  · exact checkedContainmentLayer4Block69
  · exact checkedContainmentLayer4Block70
  · exact checkedContainmentLayer4Block71
  · exact checkedContainmentLayer4Block72
  · exact checkedContainmentLayer4Block73
  · exact checkedContainmentLayer4Block74
  · exact checkedContainmentLayer4Block75
  · exact checkedContainmentLayer4Block76
  · exact checkedContainmentLayer4Block77
  · exact checkedContainmentLayer4Block78
  · exact checkedContainmentLayer4Block79
  · exact checkedContainmentLayer4Block80
  · exact checkedContainmentLayer4Block81
  · exact checkedContainmentLayer4Block82
  · exact checkedContainmentLayer4Block83
  · exact checkedContainmentLayer4Block84
  · exact checkedContainmentLayer4Block85
  · exact checkedContainmentLayer4Block86
  · exact checkedContainmentLayer4Block87
  · exact checkedContainmentLayer4Block88
  · exact checkedContainmentLayer4Block89
  · exact checkedContainmentLayer4Block90
  · exact checkedContainmentLayer4Block91
  · exact checkedContainmentLayer4Block92
  · exact checkedContainmentLayer4Block93
  · exact checkedContainmentLayer4Block94
  · exact checkedContainmentLayer4Block95
  · exact checkedContainmentLayer4Block96
  · exact checkedContainmentLayer4Block97
  · exact checkedContainmentLayer4Block98
  · exact checkedContainmentLayer4Block99
  · exact checkedContainmentLayer4Block100
  · exact checkedContainmentLayer4Block101
  · exact checkedContainmentLayer4Block102
  · exact checkedContainmentLayer4Block103
  · exact checkedContainmentLayer4Block104
  · exact checkedContainmentLayer4Block105
  · exact checkedContainmentLayer4Block106
  · exact checkedContainmentLayer4Block107
  · exact checkedContainmentLayer4Block108
  · exact checkedContainmentLayer4Block109
  · exact checkedContainmentLayer4Block110
  · exact checkedContainmentLayer4Block111
  · exact checkedContainmentLayer4Block112
  · exact checkedContainmentLayer4Block113
  · exact checkedContainmentLayer4Block114
  · exact checkedContainmentLayer4Block115
  · exact checkedContainmentLayer4Block116
  · exact checkedContainmentLayer4Block117
  · exact checkedContainmentLayer4Block118
  · exact checkedContainmentLayer4Block119
  · exact checkedContainmentLayer4Block120
  · exact checkedContainmentLayer4Block121
  · exact checkedContainmentLayer4Block122
  · exact checkedContainmentLayer4Block123
  · exact checkedContainmentLayer4Block124
  · exact checkedContainmentLayer4Block125
  · exact checkedContainmentLayer4Block126
  · exact checkedContainmentLayer4Block127
  · exact checkedContainmentLayer4Block128
  · exact checkedContainmentLayer4Block129
  · exact checkedContainmentLayer4Block130
  · exact checkedContainmentLayer4Block131
  · exact checkedContainmentLayer4Block132
  · exact checkedContainmentLayer4Block133
  · exact checkedContainmentLayer4Block134
  · exact checkedContainmentLayer4Block135
  · exact checkedContainmentLayer4Block136
  · exact checkedContainmentLayer4Block137
  · exact checkedContainmentLayer4Block138
  · exact checkedContainmentLayer4Block139
  · exact checkedContainmentLayer4Block140
  · exact checkedContainmentLayer4Block141
  · exact checkedContainmentLayer4Block142
  · exact checkedContainmentLayer4Block143
  · exact checkedContainmentLayer4Block144
  · exact checkedContainmentLayer4Block145
  · exact checkedContainmentLayer4Block146
  · exact checkedContainmentLayer4Block147
  · exact checkedContainmentLayer4Block148
  · exact checkedContainmentLayer4Block149
  · exact checkedContainmentLayer4Block150
  · exact checkedContainmentLayer4Block151
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_containment_checked (k j : Nat) (hk : k ≤ depth) (hj : j < count k) :
    containmentCheck k j = true := by
  change k ≤ 4 at hk
  interval_cases k
  · exact List.all_eq_true.mp checkedContainmentLayer0 j (List.mem_range.mpr hj)
  · exact List.all_eq_true.mp checkedContainmentLayer1 j (List.mem_range.mpr hj)
  · exact List.all_eq_true.mp checkedContainmentLayer2 j (List.mem_range.mpr hj)
  · exact List.all_eq_true.mp checkedContainmentLayer3 j (List.mem_range.mpr hj)
  · exact List.all_eq_true.mp checkedContainmentLayer4 j (List.mem_range.mpr hj)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def PatternRejected (p : Nat) : Prop := ¬ ∃ f : Fin (patternSize p) ↪ Fin 23,
  ∀ u v, (patternGraph p).Adj u v → (targets (targetId p)).Adj (f u) (f v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rejected_from_search (search : ∀ p, p < 10 → PatternRejected p)
    (p : Nat) (hp : p < 11) : PatternRejected p := by
  by_cases h : p < 10
  · exact search p h
  · have he : p = 10 := by omega
    subst p
    exact pattern10_rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rejected_of_rows (search : ∀ p, p < 10 → PatternRejected p)
    (G : SimpleGraph (Fin 12)) (k j : Nat) (hk : k ≤ depth) (hj : j < count k)
    (hrow : ∀ u v : Fin 12, G.Adj u v ↔ (sourceRows k j u.val).testBit v.val = true) :
    ∃ i : Fin 6, ¬ ∃ f : Fin 12 → Fin 23, Function.Injective f ∧
      ∀ u v, G.Adj u v → (targets i).Adj (f u) (f v) := by
  have hcheck := Bool.and_eq_true_iff.mp (all_containment_checked k j hk hj)
  have hp : selectedPattern k j < 11 := of_decide_eq_true hcheck.1
  have hc := ContainmentCertificate.contained_of_check (patternRow (selectedPattern k j))
    (sourceRows k j) (selectedImage k j) G hrow hcheck.2
  have hn := ContainmentCertificate.no_embedding_of_contained
    (patternGraph (selectedPattern k j)) G (targets (targetId (selectedPattern k j)))
    hc (rejected_from_search search _ hp)
  refine ⟨targetId (selectedPattern k j), ?_⟩
  rintro ⟨f,hf,ha⟩
  exact hn ⟨⟨f,hf⟩,ha⟩

end Order12MiddleLeaves

-- finite-family deletion transport
namespace Problem14.H3
open SimpleGraph Finset

theorem family_orbit_reject {V W : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] {r : ℕ}
    (T : Fin r → SimpleGraph W)
    (q K : ℕ) (E : Finset (Sym2 V)) (hE : E = B.edgeFinset)
    (hK : E.card - q ≤ K) (count : ℕ → ℕ)
    (rep : ℕ → ℕ → Finset (Sym2 V))
    (coverage : ∀ d : Finset (Sym2 V), d ⊆ E → d.card ≤ K →
      ∃ (p : Equiv.Perm V) (j : ℕ),
        E.map (NumericPermutations.sym2Perm p).toEmbedding = E ∧
        j < count d.card ∧
        rep d.card j = d.map (NumericPermutations.sym2Perm p).toEmbedding)
    (leaves : ∀ k, k ≤ K → ∀ j, j < count k → ∃ i : Fin r,
      ¬ ∃ f : V → W, Function.Injective f ∧
        ∀ u v, (NumericPermutations.remainingGraph E (rep k j)).Adj u v →
          (T i).Adj (f u) (f v)) :
    ∀ F : SimpleGraph V, F ≤ B → q ≤ F.edgeSet.ncard →
      ∃ i : Fin r, ¬ ∃ f : V ↪ W, ∀ u v, F.Adj u v →
        (T i).Adj (f u) (f v) := by
  classical
  intro F hFB hq
  let d := E \ F.edgeFinset
  have hFE : F.edgeFinset ⊆ E := by
    rw [hE]
    exact edgeFinset_mono hFB
  have hd : d ⊆ E := Finset.sdiff_subset
  have hq' : q ≤ F.edgeFinset.card := (edge_ncard_eq_card F) ▸ hq
  have hdK : d.card ≤ K := by
    dsimp [d]
    rw [Finset.card_sdiff_of_subset hFE]
    exact (Nat.sub_le_sub_left hq' E.card).trans hK
  obtain ⟨p,j,hp,hj,hr⟩ := coverage d hd hdK
  obtain ⟨i,hi⟩ := leaves d.card hdK j hj
  refine ⟨i,?_⟩
  rintro ⟨f,hf⟩
  have hrestore : NumericPermutations.remainingGraph E d = F := by
    unfold NumericPermutations.remainingGraph
    have hs : E \ d = F.edgeFinset := Finset.sdiff_sdiff_eq_self hFE
    rw [hs, F.coe_edgeFinset, fromEdgeSet_edgeSet]
  apply NumericPermutations.no_embedding_of_permuted p E d (rep d.card j) (T i) hp hr.symm hi
  refine ⟨f,f.injective,?_⟩
  intro u v huv
  exact hf u v (hrestore ▸ huv)

end Problem14.H3

-- canonical identity and exact density-child assembly
namespace Problem14.H3
open SimpleGraph Finset

def A03405_middle_base : SimpleGraph (Fin 12) := flatCanonical cycle5 ![0,3,4,0,5]
instance : DecidableRel A03405_middle_base.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,3,4,0,5])).symm i).1
    ((finSigmaFinEquiv (n := ![0,3,4,0,5])).symm j).1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A03405_middle_baseEdges :
    Order12MiddleOrbit.A03405.baseEdges = A03405_middle_base.edgeFinset := by
  have h : ∀ i j : Fin 12, s(i,j) ∈ Order12MiddleOrbit.A03405.baseEdges ↔
      A03405_middle_base.Adj i j := by decide +kernel
  apply Finset.ext
  intro e
  refine Sym2.ind ?_ e
  intro i j
  exact (h i j).trans
    (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet A03405_middle_base)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A03405_middle_depth : Order12MiddleOrbit.A03405.baseEdges.card - 50 ≤
    Order12MiddleOrbit.A03405.depth := by decide +kernel

def MiddleReject12 (T : Fin 6 → SimpleGraph (Fin 23)) (a : Fin 5 → ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin (∑ i, a i)), G ≤ flatCanonical cycle5 a →
    50 ≤ G.edgeSet.ncard → ∃ i : Fin 6,
    ¬ ∃ f : Fin (∑ i, a i) ↪ Fin 23, ∀ u v, G.Adj u v → (T i).Adj (f u) (f v)

theorem A03405_middle_reject (T : Fin 6 → SimpleGraph (Fin 23))
    (leaves : ∀ k, k ≤ Order12MiddleOrbit.A03405.depth →
      ∀ j, j < Order12MiddleOrbit.A03405.count k → ∃ i : Fin 6,
      ¬ ∃ f : Fin 12 → Fin 23, Function.Injective f ∧ ∀ u v,
        (Order12MiddleOrbit.A03405.graph k j).Adj u v → (T i).Adj (f u) (f v)) :
    MiddleReject12 T ![0,3,4,0,5] :=
  family_orbit_reject A03405_middle_base T 50
    Order12MiddleOrbit.A03405.depth Order12MiddleOrbit.A03405.baseEdges
    A03405_middle_baseEdges A03405_middle_depth Order12MiddleOrbit.A03405.count
    Order12MiddleOrbit.A03405.representative Order12MiddleOrbit.A03405.packedCoverage leaves

theorem middle12_canonical (T : Fin 6 → SimpleGraph (Fin 23))
    (hc : MiddleReject12 T ![0,3,4,0,5])
    (b : Fin 5 → Fin 6) (hb : b ∈ allocationLists 2) :
    (52 ≤ (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard ∧
      (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard ≤ 54) →
      MiddleReject12 T (fun i => (b i).val) := by
  change b ∈ {![0,1,5,1,5], ![0,2,5,0,5], ![0,3,4,0,5], ![0,3,5,0,4],
    ![0,4,0,4,4], ![0,4,1,2,5], ![0,4,2,1,5], ![0,5,1,1,5]} at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv : (fun i : Fin 5 => ((![0,1,5,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,1,5,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    simp only [flatCanonical_ncard] at h
    have hn : ¬ (52 ≤ ((∑ i : Fin 5, (![0,1,5,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,1,5,1,5] : Fin 5 → ℕ) i * (![0,1,5,1,5] : Fin 5 → ℕ) (i+1)) ∧
        ((∑ i : Fin 5, (![0,1,5,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,1,5,1,5] : Fin 5 → ℕ) i * (![0,1,5,1,5] : Fin 5 → ℕ) (i+1)) ≤ 54) := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,2,5,0,5] : Fin 5 → Fin 6) i).val) =
        (![0,2,5,0,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    simp only [flatCanonical_ncard] at h
    have hn : ¬ (52 ≤ ((∑ i : Fin 5, (![0,2,5,0,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,2,5,0,5] : Fin 5 → ℕ) i * (![0,2,5,0,5] : Fin 5 → ℕ) (i+1)) ∧
        ((∑ i : Fin 5, (![0,2,5,0,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,2,5,0,5] : Fin 5 → ℕ) i * (![0,2,5,0,5] : Fin 5 → ℕ) (i+1)) ≤ 54) := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,3,4,0,5] : Fin 5 → Fin 6) i).val) =
        (![0,3,4,0,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact hc
  · have hv : (fun i : Fin 5 => ((![0,3,5,0,4] : Fin 5 → Fin 6) i).val) =
        (![0,3,5,0,4] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    simp only [flatCanonical_ncard] at h
    have hn : ¬ (52 ≤ ((∑ i : Fin 5, (![0,3,5,0,4] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,3,5,0,4] : Fin 5 → ℕ) i * (![0,3,5,0,4] : Fin 5 → ℕ) (i+1)) ∧
        ((∑ i : Fin 5, (![0,3,5,0,4] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,3,5,0,4] : Fin 5 → ℕ) i * (![0,3,5,0,4] : Fin 5 → ℕ) (i+1)) ≤ 54) := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,4,0,4,4] : Fin 5 → Fin 6) i).val) =
        (![0,4,0,4,4] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    simp only [flatCanonical_ncard] at h
    have hn : ¬ (52 ≤ ((∑ i : Fin 5, (![0,4,0,4,4] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,4,0,4,4] : Fin 5 → ℕ) i * (![0,4,0,4,4] : Fin 5 → ℕ) (i+1)) ∧
        ((∑ i : Fin 5, (![0,4,0,4,4] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,4,0,4,4] : Fin 5 → ℕ) i * (![0,4,0,4,4] : Fin 5 → ℕ) (i+1)) ≤ 54) := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,4,1,2,5] : Fin 5 → Fin 6) i).val) =
        (![0,4,1,2,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    simp only [flatCanonical_ncard] at h
    have hn : ¬ (52 ≤ ((∑ i : Fin 5, (![0,4,1,2,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,4,1,2,5] : Fin 5 → ℕ) i * (![0,4,1,2,5] : Fin 5 → ℕ) (i+1)) ∧
        ((∑ i : Fin 5, (![0,4,1,2,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,4,1,2,5] : Fin 5 → ℕ) i * (![0,4,1,2,5] : Fin 5 → ℕ) (i+1)) ≤ 54) := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,4,2,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,4,2,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    simp only [flatCanonical_ncard] at h
    have hn : ¬ (52 ≤ ((∑ i : Fin 5, (![0,4,2,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,4,2,1,5] : Fin 5 → ℕ) i * (![0,4,2,1,5] : Fin 5 → ℕ) (i+1)) ∧
        ((∑ i : Fin 5, (![0,4,2,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,4,2,1,5] : Fin 5 → ℕ) i * (![0,4,2,1,5] : Fin 5 → ℕ) (i+1)) ≤ 54) := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,5,1,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,5,1,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    simp only [flatCanonical_ncard] at h
    have hn : ¬ (52 ≤ ((∑ i : Fin 5, (![0,5,1,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,5,1,1,5] : Fin 5 → ℕ) i * (![0,5,1,1,5] : Fin 5 → ℕ) (i+1)) ∧
        ((∑ i : Fin 5, (![0,5,1,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,5,1,1,5] : Fin 5 → ℕ) i * (![0,5,1,1,5] : Fin 5 → ℕ) (i+1)) ≤ 54) := by
      decide +kernel
    exact False.elim (hn h)

theorem middle12_bound (T : Fin 6 → SimpleGraph (Fin 23))
    (hc : MiddleReject12 T ![0,3,4,0,5])
    (G : SimpleGraph (Fin 12)) (f0 : Fin 12 ↪ Fin 23)
    (hG : G ≤ (balancedHost 23)ᶜ.comap f0)
    (hbase : 52 ≤ ((balancedHost 23)ᶜ.comap f0).edgeSet.ncard ∧
      ((balancedHost 23)ᶜ.comap f0).edgeSet.ncard ≤ 54)
    (hplace : ∀ i : Fin 6, ∃ f : Fin 12 ↪ Fin 23, G ≤ (T i).comap f) :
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
  have hbcard : 52 ≤ (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard ∧
      (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard ≤ 54 := by
    simp only [← edge_ncard_iso _ _ iso]
    exact hbase
  have hecard : 50 ≤ (G.map e.toEmbedding).edgeSet.ncard := by
    rw [edge_ncard_equiv_map]
    exact h50
  obtain ⟨i,hi⟩ := middle12_canonical T hc b hb hbcard (G.map e.toEmbedding) he hecard
  obtain ⟨f,hf⟩ := hplace i
  apply hi
  refine ⟨e.symm.toEmbedding.trans f, ?_⟩
  intro u v huv
  exact map_placement G (T i) e f hf huv

def middleEncoded (mask : Nat) : SimpleGraph (Fin 23) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val*23+(max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [min_comm j i,max_comm j i] using h.2⟩⟩
  loopless := ⟨by intro i; simp⟩

theorem middle12_from_host_family (T : Fin 6 → SimpleGraph (Fin 23))
    (masks : Fin 6 → Nat) (hgood : ∀ i, (middleEncoded (masks i)).CliqueFree 3)
    (heq : ∀ i, (middleEncoded (masks i))ᶜ = T i)
    (hc : MiddleReject12 T ![0,3,4,0,5]) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  refine ⟨6, masks, hgood, ?_⟩
  intro f0 f B D hbase _
  have hb : B = (balancedHost 23)ᶜ.comap f0 := by
    dsimp only [B]
    rw [mathlib_cycleGraph_eq]
    rfl
  have hD : D ≤ (balancedHost 23)ᶜ.comap f0 := by
    rw [← hb]
    exact inf_le_left
  apply middle12_bound T hc D f0 hD
  · rwa [← hb]
  · intro i
    refine ⟨f i,?_⟩
    rw [← heq i]
    exact inf_le_right.trans (iInf_le _ i)

end Problem14.H3

namespace Problem14.H3
theorem middle12_exact_from_patterns
    (search : ∀ p, p < 10 → Order12MiddleLeaves.PatternRejected p) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  apply middle12_from_host_family Order12MiddleLeaves.targets Order12MiddleLeaves.masks
  · exact Order12MiddleLeaves.encoded_triangle_free
  · intro i
    change (Order12MiddleLeaves.encoded (Order12MiddleLeaves.masks i))ᶜ = _
    rw [← Order12MiddleLeaves.hosts_eq_encoded]
    rfl
  · apply A03405_middle_reject
    intro k hk j hj
    exact Order12MiddleLeaves.rejected_of_rows search
      (Order12MiddleOrbit.A03405.graph k j) k j hk hj
      (Order12MiddleOrbit.A03405.graph_adj_iff k j hk hj)
end Problem14.H3


namespace EmbeddingDFS
open Finset SimpleGraph
def available (m w : ℕ) : ℕ := (2^m-1) ^^^ 2^w

theorem available_testBit (m w x : ℕ) (hx : x < m) (hne : x ≠ w) :
    (available m w).testBit x = true := by
  simp [available, Nat.testBit_xor, Nat.testBit_two_pow, hx, Ne.symm hne]

def unionMask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,dom)::rest => dom ||| unionMask rest

theorem unionMask_bit_of_mem (todo : List (ℕ × ℕ)) (v dom x : ℕ)
    (hmem : (v,dom) ∈ todo) (hbit : dom.testBit x = true) :
    (unionMask todo).testBit x = true := by
  induction todo with
  | nil => simp at hmem
  | cons pair rest ih =>
    rcases pair with ⟨u,d⟩
    rcases List.mem_cons.mp hmem with h | h
    · cases h
      simp [unionMask, Nat.testBit_or, hbit]
    · simp [unionMask, Nat.testBit_or, ih h]

def withNat {α : Sort*} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | d+1 => k (d+1)

theorem withNat_eq {α : Sort*} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

def withDomains {α : Sort*} : List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], k => k []
  | (v,d)::rest, k => withNat d (fun d => withDomains rest (fun rest => k ((v,d)::rest)))

theorem withDomains_eq {α : Sort*} (todo : List (Nat × Nat))
    (k : List (Nat × Nat) → α) : withDomains todo k = k todo := by
  induction todo generalizing k with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v,d⟩
    simp only [withDomains, withNat_eq, ih]

def capacity (m : ℕ) (todo : List (ℕ × ℕ)) : ℕ :=
  withNat (unionMask todo) (fun mask => ((List.range m).filter mask.testBit).length)

def feasible (m : ℕ) (todo : List (ℕ × ℕ)) : Bool :=
  (todo.all fun p => decide (p.2 ≠ 0)) && decide (todo.length ≤ capacity m todo)

theorem feasible_of_embedding (m : ℕ) (valid : ℕ → Prop) (f : ℕ → ℕ)
    (hinj : ∀ u, valid u → ∀ v, valid v → u ≠ v → f u ≠ f v)
    (todo : List (ℕ × ℕ)) (hn : (todo.map Prod.fst).Nodup)
    (hv : ∀ v dom, (v,dom) ∈ todo → valid v)
    (hd : ∀ v dom, (v,dom) ∈ todo → f v < m ∧ dom.testBit (f v) = true) :
    feasible m todo = true := by
  have hvalid : ∀ v ∈ todo.map Prod.fst, valid v := by
    intro v hmem
    obtain ⟨⟨u,dom⟩,hu,heq⟩ := List.mem_map.mp hmem
    cases heq
    exact hv u dom hu
  have himage : ((todo.map Prod.fst).map f).Nodup := by
    apply List.Nodup.map_on _ hn
    intro u hu v hv' heq
    by_contra hne
    exact hinj u (hvalid u hu) v (hvalid v hv') hne heq
  have hsub : ((todo.map Prod.fst).map f) ⊆
      (List.range m).filter (unionMask todo).testBit := by
    intro x hx
    obtain ⟨v,hvkey,rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨u,dom⟩,hu,heq⟩ := List.mem_map.mp hvkey
    cases heq
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hd u dom hu).1,
      unionMask_bit_of_mem todo u dom (f u) hu (hd u dom hu).2⟩
  unfold feasible
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_eq_true, decide_eq_true_eq]
    rintro ⟨v,dom⟩ hmem hz
    have hbit := (hd v dom hmem).2
    change dom = 0 at hz
    rw [hz] at hbit
    simpa only [Nat.zero_testBit, Bool.false_eq_true] using hbit
  · apply decide_eq_true_eq.mpr
    simpa only [List.length_map, capacity, withNat_eq] using himage.length_le_of_subset hsub

def extendMap {n m : ℕ} (f : Fin n ↪ Fin m) (v : ℕ) : ℕ :=
  if h : v < n then (f ⟨v,h⟩).val else 0


end EmbeddingDFS

namespace TwinSorted
open Finset SimpleGraph

def score {n m : ℕ} (f : Fin n → Fin m) : ℤ :=
  ∑ i, (i.val : ℤ) * (f i).val

theorem score_swap {n m : ℕ} (f : Fin n → Fin m) (i j : Fin n) (hne : i ≠ j) :
    score (f ∘ Equiv.swap i j) = score f +
      ((j.val : ℤ) - i.val) * ((f i).val - (f j).val) := by
  have ht (x : Fin n) :
      (x.val : ℤ) * (f (Equiv.swap i j x)).val =
        (x.val : ℤ) * (f x).val +
        (if x = i then (i.val : ℤ) * ((f j).val - (f i).val) else 0) +
        (if x = j then (j.val : ℤ) * ((f i).val - (f j).val) else 0) := by
    by_cases hi : x = i
    · subst x
      simp only [Equiv.swap_apply_left, ite_true, if_neg hne]
      ring
    by_cases hj : x = j
    · subst x
      simp only [Equiv.swap_apply_right, ite_true, if_neg hne.symm]
      ring
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    simp only [if_neg hi, if_neg hj, add_zero]
  unfold score
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl (fun x _ => ht x)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring


end TwinSorted


namespace TwinSorted
open Finset SimpleGraph

def imageSum {n m : ℕ} (f : Fin n → Fin m) : ℤ := ∑ i, ((f i).val : ℤ)

theorem imageSum_source_swap {n m : ℕ} (f : Fin n → Fin m) (i j : Fin n) :
    imageSum (f ∘ Equiv.swap i j) = imageSum f := by
  simpa only [imageSum, Function.comp_apply] using
    (Equiv.sum_comp (Equiv.swap i j) (fun x => ((f x).val : ℤ)))

theorem target_swap_eq_source {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) (i j : Fin n) :
    Equiv.swap (f i) (f j) ∘ f = f ∘ Equiv.swap i j := by
  funext x
  simp only [Function.comp_apply]
  by_cases hi : x = i
  · subst x; simp
  by_cases hj : x = j
  · subst x; simp
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,
    Equiv.swap_apply_of_ne_of_ne (hf.ne hi) (hf.ne hj)]

theorem imageSum_target_unused {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) (a b : Fin m) (i : Fin n)
    (hi : f i = b) (ha : ∀ x, f x ≠ a) :
    imageSum (Equiv.swap a b ∘ f) = imageSum f + (a.val : ℤ) - b.val := by
  have pointwise (x : Fin n) :
      (((Equiv.swap a b) (f x)).val : ℤ) =
        ((f x).val : ℤ) + if x = i then (a.val : ℤ) - b.val else 0 := by
    by_cases hx : x = i
    · subst x; rw [hi]; simp
    have hb : f x ≠ b := by simpa only [← hi] using hf.ne hx
    rw [Equiv.swap_apply_of_ne_of_ne (ha x) hb]
    simp only [if_neg hx, add_zero]
  unfold imageSum
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl (fun x _ => pointwise x)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem exists_normalized_embedding {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (R : Fin n → Fin n → Prop) (T : Fin m → Fin m → Prop)
    (hsource : ∀ i j, R i j → ∀ u v,
      G.Adj u v → G.Adj (Equiv.swap i j u) (Equiv.swap i j v))
    (htarget : ∀ a b, T a b → ∀ u v,
      H.Adj u v → H.Adj (Equiv.swap a b u) (Equiv.swap a b v))
    (hex : ∃ f : Fin n ↪ Fin m, ∀ u v, G.Adj u v → H.Adj (f u) (f v)) :
    ∃ f : Fin n ↪ Fin m,
      (∀ u v, G.Adj u v → H.Adj (f u) (f v)) ∧
      (∀ i j, R i j → i < j → f i < f j) ∧
      (∀ i j, T (f i) (f j) → i < j → f i < f j) ∧
      (∀ a b, T a b → a < b → b ∈ Set.range f → a ∈ Set.range f) := by
  classical
  let valid (f : Fin n → Fin m) : Prop :=
    Function.Injective f ∧ ∀ u v, G.Adj u v → H.Adj (f u) (f v)
  let S := Finset.univ.filter valid
  have hS : S.Nonempty := by
    obtain ⟨f,hf⟩ := hex
    exact ⟨f, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨f.injective,hf⟩⟩
  obtain ⟨f0,hf0,hmin⟩ := Finset.exists_min_image S imageSum hS
  let M := S.filter fun f => imageSum f = imageSum f0
  have hM : M.Nonempty := ⟨f0, Finset.mem_filter.mpr ⟨hf0,rfl⟩⟩
  obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image M score hM
  have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
  have hvalid : valid f := (Finset.mem_filter.mp hfS).2
  have hfSum : imageSum f = imageSum f0 := (Finset.mem_filter.mp hf).2
  have minimal (g : Fin n → Fin m) (hg : valid g) : imageSum f ≤ imageSum g := by
    rw [hfSum]
    exact hmin g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
  have maximal (g : Fin n → Fin m) (hg : valid g)
      (heq : imageSum g = imageSum f) : score g ≤ score f := by
    apply hmax g
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,heq.trans hfSum⟩
  have ordered (i j : Fin n) (hlt : i < j)
      (hg : valid (f ∘ Equiv.swap i j)) : f i < f j := by
    by_contra hnlt
    have hne : i ≠ j := ne_of_lt hlt
    have hfi : f j < f i := lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm (hvalid.1.ne hne))
    have hle := maximal (f ∘ Equiv.swap i j) hg (imageSum_source_swap f i j)
    have hiZ : (i.val : ℤ) < j.val := by exact_mod_cast hlt
    have hfZ : ((f j).val : ℤ) < (f i).val := by exact_mod_cast hfi
    have hp : 0 < ((j.val : ℤ) - i.val) * ((f i).val - (f j).val) :=
      mul_pos (sub_pos.mpr hiZ) (sub_pos.mpr hfZ)
    have he := score_swap f i j hne
    omega
  refine ⟨⟨f,hvalid.1⟩,hvalid.2,?_,?_,?_⟩
  · intro i j hij hlt
    apply ordered i j hlt
    refine ⟨hvalid.1.comp (Equiv.swap i j).injective, ?_⟩
    intro u v huv
    exact hvalid.2 _ _ (hsource i j hij u v huv)
  · intro i j hij hlt
    apply ordered i j hlt
    rw [← target_swap_eq_source f hvalid.1 i j]
    refine ⟨(Equiv.swap (f i) (f j)).injective.comp hvalid.1, ?_⟩
    intro u v huv
    exact htarget (f i) (f j) hij _ _ (hvalid.2 u v huv)
  · intro a b hab hlt hb
    obtain ⟨i,hi⟩ := hb
    by_contra ha
    have hnone : ∀ x, f x ≠ a := by
      intro x hx
      exact ha ⟨x,hx⟩
    let g : Fin n → Fin m := Equiv.swap a b ∘ f
    have hg : valid g := by
      refine ⟨(Equiv.swap a b).injective.comp hvalid.1, ?_⟩
      intro u v huv
      exact htarget a b hab _ _ (hvalid.2 u v huv)
    have hm := minimal g hg
    have he := imageSum_target_unused f hvalid.1 a b i hi hnone
    have hz : (a.val : ℤ) < b.val := by exact_mod_cast hlt
    change imageSum f ≤ imageSum (Equiv.swap a b ∘ f) at hm
    omega

end TwinSorted

namespace TwinEmbedding
open EmbeddingDFS SimpleGraph Finset

def orderMask (twins : Nat → Nat → Bool) (m v u w : Nat) : Nat :=
  if v < u then
    if twins v u then (2^m-1) ^^^ (2^(w+1)-1) else 2^m-1
  else
    if twins u v then 2^w-1 else 2^m-1

theorem orderMask_bit (twins : Nat → Nat → Bool) (m v u w x : Nat)
    (hx : x < m) (hne : u ≠ v)
    (forward : v < u → twins v u = true → w < x)
    (backward : u < v → twins u v = true → x < w) :
    (orderMask twins m v u w).testBit x = true := by
  by_cases h : v < u
  · by_cases ht : twins v u = true
    · have hb := forward h ht
      have hn : ¬ x < w+1 := by omega
      simp [orderMask,h,ht,Nat.testBit_xor,hx,hn]
    · have ht' : twins v u = false := Bool.eq_false_iff.mpr ht
      simp [orderMask,h,ht',hx]
  · have huv : u < v := by omega
    by_cases ht : twins u v = true
    · have hb := backward huv ht
      simp [orderMask,h,ht,hb]
    · have ht' : twins u v = false := Bool.eq_false_iff.mpr ht
      simp [orderMask,h,ht',hx]

def propagate (source target : Nat → Nat) (twins : Nat → Nat → Bool) (m v w : Nat)
    (todo : List (Nat × Nat)) : List (Nat × Nat) :=
  todo.map fun (u,dom) =>
    (u, ((if (source v).testBit u then dom &&& target w else dom) &&& available m w)
      &&& orderMask twins m v u w)

@[simp] theorem propagate_keys (source target : ℕ → ℕ) (twins : ℕ → ℕ → Bool) (m v w : ℕ)
    (todo : List (ℕ × ℕ)) :
    (propagate source target twins m v w todo).map Prod.fst = todo.map Prod.fst := by
  simp [propagate, List.map_map]


end TwinEmbedding

namespace NormalizedEmbedding
open EmbeddingDFS SimpleGraph Finset
abbrev propagate := TwinEmbedding.propagate

def canonical (targetTwins : Nat → Nat) (unused w : Nat) : Bool :=
  decide (unused &&& targetTwins w &&& (2^w-1) = 0)

theorem canonical_of_normalized (targetTwins : Nat → Nat) (m : Nat)
    (valid : Nat → Prop) (f : Nat → Nat) (v dom unused : Nat)
    (rest : List (Nat × Nat))
    (hv : valid v) (hf : f v < m)
    (hsorted : (((v,dom)::rest).map Prod.fst).Pairwise (· < ·))
    (hbound : ∀ x, unused.testBit x = true → x < m)
    (hunused : ∀ u, valid u → unused.testBit (f u) = true →
      u ∈ (((v,dom)::rest).map Prod.fst))
    (horder : ∀ u, valid u → ∀ z, valid z →
      ((targetTwins (f u)).testBit (f z) = true ∨
       (targetTwins (f z)).testBit (f u) = true) → u < z → f u < f z)
    (hprefix : ∀ x y, x < m → y < m →
      ((targetTwins x).testBit y = true ∨ (targetTwins y).testBit x = true) →
      x < y → (∃ u, valid u ∧ f u = y) → ∃ u, valid u ∧ f u = x) :
    canonical targetTwins unused (f v) = true := by
  unfold canonical
  apply decide_eq_true_eq.mpr
  by_contra hne
  obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero hne
  have hb : (unused.testBit x = true ∧ (targetTwins (f v)).testBit x = true) ∧
      x < f v := by
    simpa only [Nat.testBit_and, Bool.and_eq_true_iff,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hx
  obtain ⟨u,hu,he⟩ := hprefix x (f v) (hbound x hb.1.1) hf
    (Or.inr hb.1.2) hb.2 ⟨v,hv,rfl⟩
  have hum := hunused u hu (by rw [he]; exact hb.1.1)
  change u ∈ v :: rest.map Prod.fst at hum
  rcases List.mem_cons.mp hum with huv | hum
  · subst u
    omega
  · have hvu := (List.pairwise_cons.mp hsorted).1 u hum
    have hrel : (targetTwins (f v)).testBit (f u) = true := by
      rw [he]
      exact hb.1.2
    have ht := horder v hv u hu (Or.inl hrel) hvu
    omega

def bitSearch (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m : Nat) :
    Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _ => true
  | _+1, _, [] => true
  | fuel+1, unused, (v,dom)::rest =>
    if feasible m ((v,dom)::rest) then
      (List.range m).any fun w => dom.testBit w &&
        (canonical targetTwins unused w &&
        withDomains (propagate source target twins m v w rest) (fun child =>
          feasible m (child.filter fun pair => (source v).testBit pair.1) &&
          bitSearch source target twins targetTwins m fuel (unused &&& available m w) child))
    else false

theorem bitSearch_complete (source target : ℕ → ℕ) (twins : ℕ → ℕ → Bool) (targetTwins : Nat → Nat) (m : ℕ)
    (valid : ℕ → Prop) (f : ℕ → ℕ)
    (hinj : ∀ u, valid u → ∀ v, valid v → u ≠ v → f u ≠ f v)
    (hadj : ∀ u, valid u → ∀ v, valid v →
      (source u).testBit v = true → (target (f u)).testBit (f v) = true)
    (hordered : ∀ u, valid u → ∀ v, valid v →
      twins u v = true → u < v → f u < f v)
    (htargetOrder : ∀ u, valid u → ∀ v, valid v →
      ((targetTwins (f u)).testBit (f v) = true ∨
       (targetTwins (f v)).testBit (f u) = true) → u < v → f u < f v)
    (hprefix : ∀ x y, x < m → y < m →
      ((targetTwins x).testBit y = true ∨ (targetTwins y).testBit x = true) →
      x < y → (∃ u, valid u ∧ f u = y) → ∃ u, valid u ∧ f u = x)
    (fuel unused : ℕ) (todo : List (ℕ × ℕ))
    (hn : (todo.map Prod.fst).Nodup)
    (hsorted : (todo.map Prod.fst).Pairwise (· < ·))
    (hbound : ∀ x, unused.testBit x = true → x < m)
    (hunused : ∀ u, valid u → unused.testBit (f u) = true → u ∈ todo.map Prod.fst)
    (hv : ∀ v dom, (v,dom) ∈ todo → valid v)
    (hd : ∀ v dom, (v,dom) ∈ todo → f v < m ∧ dom.testBit (f v) = true) :
    bitSearch source target twins targetTwins m fuel unused todo = true := by
  induction fuel generalizing todo unused with
  | zero => rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons pair rest =>
      rcases pair with ⟨v,dom⟩
      have hhead : (v,dom) ∈ (v,dom)::rest := by simp
      have hdom := hd v dom hhead
      have hfeasible := feasible_of_embedding m valid f hinj ((v,dom)::rest) hn hv hd
      let child := propagate source target twins m v (f v) rest
      have hnc : (child.map Prod.fst).Nodup := by
        simpa [child, propagate, TwinEmbedding.propagate_keys] using hn.tail
      have hsc : (child.map Prod.fst).Pairwise (· < ·) := by
        simpa only [child, propagate, TwinEmbedding.propagate_keys] using (List.pairwise_cons.mp hsorted).2
      have hbc : ∀ x, (unused &&& available m (f v)).testBit x = true → x < m := by
        intro x hx
        rw [Nat.testBit_and, Bool.and_eq_true_iff] at hx
        exact hbound x hx.1
      have huc : ∀ u, valid u → (unused &&& available m (f v)).testBit (f u) = true →
          u ∈ child.map Prod.fst := by
        intro u hu hx
        rw [Nat.testBit_and, Bool.and_eq_true_iff] at hx
        have hum := hunused u hu hx.1
        change u ∈ v :: rest.map Prod.fst at hum
        rcases List.mem_cons.mp hum with he | hum
        · subst u
          have hz : (available m (f v)).testBit (f v) = false := by
            simp [available, Nat.testBit_xor, hdom.1]
          rw [hz] at hx
          cases hx.2
        · simpa only [child, propagate, TwinEmbedding.propagate_keys] using hum
      have hvc : ∀ u d, (u,d) ∈ child → valid u := by
        intro u d hu
        obtain ⟨⟨x,dx⟩,hx,hpair⟩ := List.mem_map.mp hu
        cases hpair
        exact hv u dx (by simp [hx])
      have hdc : ∀ u d, (u,d) ∈ child → f u < m ∧ d.testBit (f u) = true := by
        intro u d hu
        obtain ⟨⟨x,dx⟩,hx,hpair⟩ := List.mem_map.mp hu
        cases hpair
        have hxall : (u,dx) ∈ (v,dom)::rest := by simp [hx]
        have hdx := hd u dx hxall
        have hxne : u ≠ v := by
          intro h
          subst u
          have hmem : v ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(v,dx),hx,rfl⟩
          exact (List.nodup_cons.mp hn).1 hmem
        have hfn := hinj u (hv u dx hxall) v (hv v dom hhead) hxne
        refine ⟨hdx.1, ?_⟩
        have hord : (TwinEmbedding.orderMask twins m v u (f v)).testBit (f u) = true :=
          TwinEmbedding.orderMask_bit twins m v u (f v) (f u) hdx.1 hxne
            (fun hlt ht => hordered v (hv v dom hhead) u (hv u dx hxall) ht hlt)
            (fun hlt ht => hordered u (hv u dx hxall) v (hv v dom hhead) ht hlt)
        rw [Nat.testBit_and, hord, Bool.and_true]
        rw [Nat.testBit_and, available_testBit m (f v) (f u) hdx.1 hfn]
        simp only [Bool.and_true]
        split
        · rename_i hsource
          rw [Nat.testBit_and, hdx.2, hadj v (hv v dom hhead) u (hv u dx hxall) hsource]
          rfl
        · exact hdx.2
      have hneighbor : feasible m (child.filter fun pair => (source v).testBit pair.1) = true := by
        apply feasible_of_embedding m valid f hinj
        · exact hnc.sublist (List.filter_sublist.map Prod.fst)
        · intro u d hmem
          exact hvc u d (List.mem_of_mem_filter hmem)
        · intro u d hmem
          exact hdc u d (List.mem_of_mem_filter hmem)
      have hcanon := canonical_of_normalized targetTwins m valid f v dom unused rest
        (hv v dom hhead) hdom.1 hsorted hbound hunused htargetOrder hprefix
      rw [bitSearch, if_pos hfeasible, List.any_eq_true]
      refine ⟨f v, List.mem_range.mpr hdom.1, Bool.and_eq_true_iff.mpr ⟨hdom.2, ?_⟩⟩
      apply Bool.and_eq_true_iff.mpr
      refine ⟨hcanon,?_⟩
      rw [withDomains_eq]
      exact Bool.and_eq_true_iff.mpr
        ⟨hneighbor, ih (todo := child) (unused := unused &&& available m (f v)) hnc hsc hbc huc hvc hdc⟩

theorem bitSearch_false_no_embedding {n m : Nat}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (source target : Nat → Nat) (twins : Nat → Nat → Bool) (targetTwins : Nat → Nat)
    (hg : ∀ u v : Fin n, G.Adj u v ↔ (source u.val).testBit v.val = true)
    (hh : ∀ u v : Fin m, H.Adj u v ↔ (target u.val).testBit v.val = true)
    (hswap : ∀ i j : Fin n, twins i.val j.val = true → ∀ u v,
      G.Adj u v → G.Adj (Equiv.swap i j u) (Equiv.swap i j v))
    (htswap : ∀ i j : Fin m,
      ((targetTwins i.val).testBit j.val = true ∨
       (targetTwins j.val).testBit i.val = true) → ∀ u v,
      H.Adj u v → H.Adj (Equiv.swap i j u) (Equiv.swap i j v))
    (fuel : Nat)
    (hfalse : bitSearch source target twins targetTwins m fuel (2^m-1)
      ((List.range n).map fun v => (v,2^m-1)) = false) :
    ¬ ∃ f : Fin n ↪ Fin m, ∀ u v, G.Adj u v → H.Adj (f u) (f v) := by
  intro hex
  obtain ⟨f,ha,hsort,htsort,hprefix⟩ := TwinSorted.exists_normalized_embedding G H
    (fun i j => twins i.val j.val = true)
    (fun i j => (targetTwins i.val).testBit j.val = true ∨
      (targetTwins j.val).testBit i.val = true) hswap htswap hex
  have hi : ∀ u, u < n → ∀ v, v < n → u ≠ v → extendMap f u ≠ extendMap f v := by
    intro u hu v hv hne heq
    simp only [extendMap, dif_pos hu, dif_pos hv] at heq
    exact hne (congrArg Fin.val (f.injective (Fin.ext heq)))
  have hadj : ∀ u, u < n → ∀ v, v < n →
      (source u).testBit v = true → (target (extendMap f u)).testBit (extendMap f v) = true := by
    intro u hu v hv hbit
    simp only [extendMap, dif_pos hu, dif_pos hv]
    exact (hh _ _).mp (ha _ _ ((hg ⟨u,hu⟩ ⟨v,hv⟩).mpr hbit))
  have ho : ∀ u, u < n → ∀ v, v < n →
      twins u v = true → u < v → extendMap f u < extendMap f v := by
    intro u hu v hv ht hlt
    simp only [extendMap, dif_pos hu, dif_pos hv]
    exact hsort ⟨u,hu⟩ ⟨v,hv⟩ ht hlt
  have hto : ∀ u, u < n → ∀ v, v < n →
      ((targetTwins (extendMap f u)).testBit (extendMap f v) = true ∨
       (targetTwins (extendMap f v)).testBit (extendMap f u) = true) →
      u < v → extendMap f u < extendMap f v := by
    intro u hu v hv ht hlt
    simp only [extendMap, dif_pos hu, dif_pos hv] at ht ⊢
    exact htsort ⟨u,hu⟩ ⟨v,hv⟩ ht hlt
  have hp : ∀ x y, x < m → y < m →
      ((targetTwins x).testBit y = true ∨ (targetTwins y).testBit x = true) →
      x < y → (∃ u, u < n ∧ extendMap f u = y) →
      ∃ u, u < n ∧ extendMap f u = x := by
    intro x y hx hy hrel hlt hyf
    obtain ⟨u,hu,he⟩ := hyf
    have hr : (⟨y,hy⟩ : Fin m) ∈ Set.range f := by
      refine ⟨⟨u,hu⟩,Fin.ext ?_⟩
      simpa only [extendMap,dif_pos hu] using he
    obtain ⟨a,ha'⟩ := hprefix ⟨x,hx⟩ ⟨y,hy⟩ hrel hlt hr
    refine ⟨a.val,a.isLt,?_⟩
    simpa only [extendMap,dif_pos a.isLt] using congrArg Fin.val ha'
  have htrue := bitSearch_complete source target twins targetTwins m (fun v => v < n)
    (extendMap f) hi hadj ho hto hp fuel (2^m-1)
    ((List.range n).map fun v => (v,2^m-1))
    (by simpa [List.map_map, Function.comp_def] using (List.nodup_range (n := n)))
    (by simpa [List.map_map, Function.comp_def] using (List.pairwise_lt_range (n := n)))
    (by intro x hx; simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hx)
    (by intro u hu _; simpa [List.map_map,Function.comp_def] using (List.mem_range.mpr hu))
    (by intro v dom hmem; obtain ⟨x,hx,h⟩ := List.mem_map.mp hmem; cases h; exact List.mem_range.mp hx)
    (by
      intro v dom hmem
      obtain ⟨x,hx,h⟩ := List.mem_map.mp hmem
      cases h
      have hv : v < n := List.mem_range.mp hx
      have hb : extendMap f v < m := by simpa [extendMap,hv] using (f ⟨v,hv⟩).isLt
      exact ⟨hb,by simp [Nat.testBit_two_pow_sub_one,hb]⟩)
  rw [hfalse] at htrue
  contradiction

def branch (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m fuel unused v dom : Nat)
    (rest : List (Nat × Nat)) (w : Nat) : Bool :=
  dom.testBit w && (canonical targetTwins unused w &&
    withDomains (propagate source target twins m v w rest) (fun child =>
    feasible m (child.filter fun pair => (source v).testBit pair.1) &&
    bitSearch source target twins targetTwins m fuel (unused &&& available m w) child))

theorem branch_false_of_child (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m fuel unused v dom : Nat)
    (rest : List (Nat × Nat)) (w : Nat)
    (h : bitSearch source target twins targetTwins m fuel (unused &&& available m w)
      (propagate source target twins m v w rest) = false) :
    branch source target twins targetTwins m fuel unused v dom rest w = false := by
  simp only [branch,withDomains_eq,h,Bool.and_false]

theorem bitSearch_false_of_branches (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m fuel unused v dom : Nat) (rest : List (Nat × Nat))
    (h : ∀ w ∈ List.range m, branch source target twins targetTwins m fuel unused v dom rest w = false) :
    bitSearch source target twins targetTwins m (fuel+1) unused ((v,dom)::rest) = false := by
  change (if feasible m ((v,dom)::rest) then
    (List.range m).any (branch source target twins targetTwins m fuel unused v dom rest) else false) = false
  split
  · exact List.any_eq_false.mpr (fun w hw => by simp only [h w hw,Bool.false_eq_true,not_false_eq_true])
  · rfl

def coveredBranch (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m fuel unused v dom : Nat) (rest : List (Nat × Nat))
    (known : List (Nat × List (Nat × Nat))) (w : Nat) : Bool :=
  known.contains (unused &&& available m w,propagate source target twins m v w rest) ||
    !(branch source target twins targetTwins m fuel unused v dom rest w)

theorem bitSearch_false_of_known_children (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m fuel unused v dom : Nat) (rest : List (Nat × Nat))
    (known : List (Nat × List (Nat × Nat)))
    (hknown : ∀ s ∈ known, bitSearch source target twins targetTwins m fuel s.1 s.2 = false)
    (hcovered : (List.range m).all
      (coveredBranch source target twins targetTwins m fuel unused v dom rest known) = true) :
    bitSearch source target twins targetTwins m (fuel+1) unused ((v,dom)::rest) = false := by
  apply bitSearch_false_of_branches
  intro w hw
  have hc := (List.all_eq_true.mp hcovered) w hw
  simp only [coveredBranch,Bool.or_eq_true,Bool.not_eq_true'] at hc
  rcases hc with hk | hb
  · apply branch_false_of_child
    exact hknown _ (by simpa using hk)
  · exact hb

theorem bitSearch_false_of_certified_children (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m fuel unused v dom : Nat) (rest : List (Nat × Nat))
    (known : List {s : Nat × List (Nat × Nat) //
      bitSearch source target twins targetTwins m fuel s.1 s.2 = false})
    (hcovered : (List.range m).all
      (coveredBranch source target twins targetTwins m fuel unused v dom rest (known.map Subtype.val)) = true) :
    bitSearch source target twins targetTwins m (fuel+1) unused ((v,dom)::rest) = false := by
  apply bitSearch_false_of_known_children source target twins targetTwins m fuel unused v dom rest
    (known.map Subtype.val) _ hcovered
  intro s hs
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hs
  subst s
  exact a.property

end NormalizedEmbedding

namespace NormalizedEmbedding
structure Problem where
  source : Nat → Nat
  target : Nat → Nat
  twins : Nat → Nat → Bool
  targetTwins : Nat → Nat
  targetSize : Nat

def Problem.Cert (P : Problem) (fuel : Nat) :=
  {s : Nat × List (Nat × Nat) //
    bitSearch P.source P.target P.twins P.targetTwins P.targetSize fuel s.1 s.2 = false}

def Problem.step (P : Problem) (fuel unused v dom : Nat) (rest : List (Nat × Nat))
    (known : List (P.Cert fuel))
    (checked : (List.range P.targetSize).all
      (coveredBranch P.source P.target P.twins P.targetTwins P.targetSize fuel unused v dom rest
        (known.map Subtype.val)) = true) : P.Cert (fuel+1) :=
  ⟨(unused,(v,dom)::rest),bitSearch_false_of_certified_children P.source P.target P.twins
    P.targetTwins P.targetSize fuel unused v dom rest known checked⟩

theorem swap_edges_of_twins {V : Type*} [DecidableEq V] (G : SimpleGraph V) (i j : V)
    (h : ∀ x, x ≠ i → x ≠ j → (G.Adj i x ↔ G.Adj j x)) :
    ∀ u v, G.Adj u v → G.Adj (Equiv.swap i j u) (Equiv.swap i j v) := by
  intro u v huv
  by_cases hi : u = i
  · subst u
    by_cases hj : v = j
    · subst v
      simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using G.symm.symm i j huv
    · have hv : v ≠ i := (G.ne_of_adj huv).symm
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hv hj]
      exact (h v hv hj).mp huv
  by_cases hj : u = j
  · subst u
    by_cases hv : v = i
    · subst v
      simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using G.symm.symm j i huv
    · have hvj : v ≠ j := (G.ne_of_adj huv).symm
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hv hvj]
      exact (h v hv hvj).mpr huv
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  by_cases hvi : v = i
  · subst v
    rw [Equiv.swap_apply_left]
    exact G.symm.symm j u ((h u hi hj).mp (G.symm.symm u i huv))
  by_cases hvj : v = j
  · subst v
    rw [Equiv.swap_apply_right]
    exact G.symm.symm i u ((h u hi hj).mpr (G.symm.symm u j huv))
  rw [Equiv.swap_apply_of_ne_of_ne hvi hvj]
  exact huv

theorem swaps_of_rows {n : Nat} (G : SimpleGraph (Fin n)) (rows : Nat → Nat)
    (hrow : ∀ u v : Fin n, G.Adj u v ↔ (rows u.val).testBit v.val = true)
    (R : Fin n → Fin n → Prop)
    (checked : ∀ i j, R i j → ∀ x, x ≠ i → x ≠ j →
      (rows i.val).testBit x.val = (rows j.val).testBit x.val) :
    ∀ i j, R i j → ∀ u v, G.Adj u v → G.Adj (Equiv.swap i j u) (Equiv.swap i j v) := by
  intro i j hij
  apply swap_edges_of_twins G i j
  intro x hxi hxj
  rw [hrow i x,hrow j x,checked i j hij x hxi hxj]
end NormalizedEmbedding

namespace NormalizedEmbedding
open EmbeddingDFS

def coveredBranchFast (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m fuel unused v dom : Nat) (rest : List (Nat × Nat))
    (known : List (Nat × List (Nat × Nat))) (w : Nat) : Bool :=
  if dom.testBit w && canonical targetTwins unused w then
    withNat (unused &&& available m w) (fun next =>
      withDomains (propagate source target twins m v w rest) (fun child =>
        known.contains (next, child) ||
          !(feasible m (child.filter fun pair => (source v).testBit pair.1) &&
            bitSearch source target twins targetTwins m fuel next child)))
  else true

theorem coveredBranchFast_eq (source target : Nat → Nat) (twins : Nat → Nat → Bool)
    (targetTwins : Nat → Nat) (m fuel unused v dom : Nat) (rest : List (Nat × Nat))
    (known : List (Nat × List (Nat × Nat))) (w : Nat) :
    coveredBranchFast source target twins targetTwins m fuel unused v dom rest known w =
      coveredBranch source target twins targetTwins m fuel unused v dom rest known w := by
  simp only [coveredBranchFast,withNat_eq,withDomains_eq,coveredBranch,branch]
  cases hd : dom.testBit w <;> cases hc : canonical targetTwins unused w <;> simp [hd,hc]

def Problem.fastStep (P : Problem) (fuel unused v dom : Nat) (rest : List (Nat × Nat))
    (known : List (P.Cert fuel))
    (checked : (List.range P.targetSize).all
      (coveredBranchFast P.source P.target P.twins P.targetTwins P.targetSize fuel unused v dom rest
        (known.map Subtype.val)) = true) : P.Cert (fuel+1) :=
  P.step fuel unused v dom rest known (by
    apply List.all_eq_true.mpr
    intro w hw
    rw [← coveredBranchFast_eq]
    exact List.all_eq_true.mp checked w hw)

end NormalizedEmbedding

namespace NormalizedEmbedding
def Problem.run (P : Problem) (fuel : Nat) (s : Nat × List (Nat × Nat)) : Bool :=
  bitSearch P.source P.target P.twins P.targetTwins P.targetSize fuel s.1 s.2
end NormalizedEmbedding

namespace Middle12Search0
open NormalizedEmbedding
def sourceRows : List Nat := [926,925,923,919,911,896,896,127,127,127]
def targetRows : List Nat := [8356350,835581,1269755,6061431,3501807,2815711,4455231,4163383,6265039,2358518,3963582,5601118,4910958,7134842,7552636,7287779,7785429,7984101,7974299,7779755,7294365,6284977,4192585]
def sourceTwinRows : List Nat := [31,31,31,31,31,96,96,896,896,896]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def orderImages : List Nat := [9,1,2,0,8,3,4,6,5,7]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388606,d 1 [8356350,8356350,8356350,8356350,8388606,8388606,8356350,8356350,8356350]),(8388605,d 1 [835580,835580,835580,835580,8388605,8388605,835581,835581,835581]),(8388603,d 1 [1269752,1269752,1269752,1269752,8388603,8388603,1269755,1269755,1269755]),(8388599,d 1 [6061424,6061424,6061424,6061424,8388599,8388599,6061431,6061431,6061431]),(8388591,d 1 [3501792,3501792,3501792,3501792,8388591,8388591,3501807,3501807,3501807]),(8388575,d 1 [2815680,2815680,2815680,2815680,8388575,8388575,2815711,2815711,2815711]),(8388543,d 1 [4455168,4455168,4455168,4455168,8388543,8388543,4455231,4455231,4455231]),(8388479,d 1 [4163328,4163328,4163328,4163328,8388479,8388479,4163383,4163383,4163383])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 9 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 8 → Nat × List (Nat × Nat) := ![(8388351,d 1 [6264832,6264832,6264832,6264832,8388351,8388351,6265039,6265039,6265039]),(8388095,d 1 [2358272,2358272,2358272,2358272,8388095,8388095,2358518,2358518,2358518]),(8387583,d 1 [3962880,3962880,3962880,3962880,8387583,8387583,3963582,3963582,3963582]),(8386559,d 1 [5599232,5599232,5599232,5599232,8386559,8386559,5601118,5601118,5601118]),(8384511,d 1 [4907008,4907008,4907008,4907008,8384511,8384511,4910958,4910958,4910958]),(8380415,d 1 [7127040,7127040,7127040,7127040,8380415,8380415,7134842,7134842,7134842]),(8372223,d 1 [7536640,7536640,7536640,7536640,8372223,8372223,7552636,7552636,7552636]),(8355839,d 1 [7274496,7274496,7274496,7274496,8355839,8355839,7287779,7287779,7287779])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 8) : problem.run 9 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 9 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 6 → Nat × List (Nat × Nat) := ![(8323071,d 1 [7733248,7733248,7733248,7733248,8323071,8323071,7785429,7785429,7785429]),(8257535,d 1 [7864320,7864320,7864320,7864320,8257535,8257535,7984101,7984101,7984101]),(8126463,d 1 [7864320,7864320,7864320,7864320,8126463,8126463,7974299,7974299,7974299]),(7864319,d 1 [7340032,7340032,7340032,7340032,7864319,7864319,7779755,7779755,7779755]),(7340031,d 1 [6291456,6291456,6291456,6291456,7340031,7340031,7294365,7294365,7294365]),(6291455,d 1 [4194304,4194304,4194304,4194304,6291455,6291455,6284977,6284977,6284977])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 6) : problem.run 9 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 6) : problem.Cert 9 := ⟨sb2 i,hb2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 10 := ![
  problem.fastStep 9 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4,b2 5] (by decide +kernel)]
def finalCert : problem.Cert 10 := b3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 10,
    (ContainmentCertificate.rowGraph 10 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 10,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 10 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 10 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 10 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 10
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 10
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 10).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search0

namespace Middle12Search1
open NormalizedEmbedding
def sourceRows : List Nat := [502,505,505,502,463,463,447,127,127]
def targetRows : List Nat := [4144190,4193293,4178891,4178887,5193697,5193681,7140284,5492604,5492476,7139836,5503411,5502387,7138931,7134835,7389134,7372750,1969599,1904063,2830975,2568831,6540687,6091343,3211248]
def sourceTwinRows : List Nat := [9,6,6,9,48,48,64,384,384]
def targetTwinRows : List Nat := [1,2,12,12,48,48,576,384,384,576,3072,3072,12288,12288,49152,49152,196608,196608,786432,786432,1048576,2097152,4194304]
def orderImages : List Nat := [3,0,5,2,7,4,8,6,1]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388604,d 2 [4144188,4193292,4144140,4144140,4144140,4144140,4144140]),(8388602,d 2 [4144184,4178890,4128778,4128778,4128778,4128778,4128778]),(8388590,d 2 [4144160,5193696,998432,998432,998432,998432,998432]),(8387582,d 2 [4143104,5503410,1259570,1259570,1259570,1259570,1259570]),(8384510,d 2 [4136960,7138930,2894898,2894898,2894898,2894898,2894898]),(8323070,d 2 [4063232,1969598,1969214,1969214,1969214,1969214,1969214]),(8126462,d 2 [3670016,2830974,2830398,2830398,2830398,2830398,2830398]),(7340030,d 2 [2097152,6540686,2296846,2296846,2296846,2296846,2296846])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 7 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 7 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 8 → Nat × List (Nat × Nat) := ![(6291454,d 2 [0,6091342,1847310,1847310,1847310,1847310,1847310]),(8388604,d 2 [4193292,4144188,4144140,4144140,4144140,4144140,4144140]),(8388601,d 2 [4193288,4178888,4177929,4177929,4177929,4177929,4177929]),(8387581,d 2 [4192256,5503408,1308673,1308673,1308673,1308673,1308673]),(8384509,d 2 [4186112,7138928,2944001,2944001,2944001,2944001,2944001]),(8372221,d 2 [4161536,7389132,3193868,3193868,3193868,3193868,3193868]),(8323069,d 2 [4063232,1969596,1969165,1969165,1969165,1969165,1969165]),(8126461,d 2 [3670016,2830972,2830349,2830349,2830349,2830349,2830349])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 8) : problem.run 7 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 7 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 8 → Nat × List (Nat × Nat) := ![(7340029,d 2 [2097152,6540684,2345997,2345997,2345997,2345997,2345997]),(6291453,d 2 [0,6091340,1896461,1896461,1896461,1896461,1896461]),(8388602,d 2 [4178890,4144184,4128778,4128778,4128778,4128778,4128778]),(8388601,d 2 [4178888,4193288,4177929,4177929,4177929,4177929,4177929]),(8388595,d 2 [4178880,4178880,4178883,4178883,4178883,4178883,4178883]),(8388539,d 2 [4178816,7140280,2933640,2933640,2933640,2933640,2933640]),(8388475,d 2 [4178688,5492600,1295176,1295176,1295176,1295176,1295176]),(8372219,d 2 [4161536,7389128,3179466,3179466,3179466,3179466,3179466])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 8) : problem.run 7 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 7 := ⟨sb2 i,hb2 i⟩
def sb3 : Fin 8 → Nat × List (Nat × Nat) := ![(8323067,d 2 [4063232,1969592,1966475,1966475,1966475,1966475,1966475]),(8126459,d 2 [3670016,2830968,2818635,2818635,2818635,2818635,2818635]),(7340027,d 2 [2097152,6540680,2343307,2343307,2343307,2343307,2343307]),(6291451,d 2 [0,6091336,1884747,1884747,1884747,1884747,1884747]),(8388590,d 2 [5193696,4144160,998432,998432,998432,998432,998432]),(8388559,d 2 [5193664,5193664,5193665,5193665,5193665,5193665,5193665]),(8388527,d 2 [5193600,7140256,4993952,4993952,4993952,4993952,4993952]),(8388463,d 2 [5193472,5492576,4394848,4394848,4394848,4394848,4394848])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb3 (i : Fin 8) : problem.run 7 (sb3 i) = false := by
  fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 7 := ⟨sb3 i,hb3 i⟩
def sb4 : Fin 8 → Nat × List (Nat × Nat) := ![(8387567,d 2 [5191680,5503392,4405665,4405665,4405665,4405665,4405665]),(8384495,d 2 [5185536,7138912,4992609,4992609,4992609,4992609,4992609]),(8323055,d 2 [5111808,1969568,920993,920993,920993,920993,920993]),(8126447,d 2 [4718592,2830944,733793,733793,733793,733793,733793]),(4194287,d 2 [0,3211232,16352,16352,16352,16352,16352]),(8388539,d 2 [7140280,4178816,2933640,2933640,2933640,2933640,2933640]),(8388527,d 2 [7140256,5193600,4993952,4993952,4993952,4993952,4993952]),(8388415,d 2 [7140096,5492480,4244284,4244284,4244284,4244284,4244284])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb4 (i : Fin 8) : problem.run 7 (sb4 i) = false := by
  fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 7 := ⟨sb4 i,hb4 i⟩
def sb5 : Fin 8 → Nat × List (Nat × Nat) := ![(8388031,d 2 [7139328,7139712,7139772,7139772,7139772,7139772,7139772]),(8384447,d 2 [7135232,7138816,7135792,7135792,7135792,7135792,7135792]),(8372159,d 2 [7110656,7389056,6337420,6337420,6337420,6337420,6337420]),(8126399,d 2 [6815744,2830848,2634300,2634300,2634300,2634300,2634300]),(6291391,d 2 [4194304,6091264,5042700,5042700,5042700,5042700,5042700]),(4194239,d 2 [0,3211136,2159536,2159536,2159536,2159536,2159536]),(8388475,d 2 [5492600,4178688,1295176,1295176,1295176,1295176,1295176]),(8388463,d 2 [5492576,5193472,4394848,4394848,4394848,4394848,4394848])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb5 (i : Fin 8) : problem.run 7 (sb5 i) = false := by
  fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 7 := ⟨sb5 i,hb5 i⟩
def sb6 : Fin 8 → Nat × List (Nat × Nat) := ![(8388415,d 2 [5492480,7140096,4244284,4244284,4244284,4244284,4244284]),(8388223,d 2 [5492224,5492224,5492348,5492348,5492348,5492348,5492348]),(8387455,d 2 [5490688,5503232,5490992,5490992,5490992,5490992,5490992]),(8372095,d 2 [5472256,7388928,5279564,5279564,5279564,5279564,5279564]),(8322943,d 2 [5373952,1969408,1183036,1183036,1183036,1183036,1183036]),(7339903,d 2 [4194304,6540544,4443404,4443404,4443404,4443404,4443404]),(4194175,d 2 [0,3211008,1101680,1101680,1101680,1101680,1101680]),(8387582,d 2 [5503410,4143104,1259570,1259570,1259570,1259570,1259570])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb6 (i : Fin 8) : problem.run 7 (sb6 i) = false := by
  fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 7 := ⟨sb6 i,hb6 i⟩
def sb7 : Fin 8 → Nat × List (Nat × Nat) := ![(8387581,d 2 [5503408,4192256,1308673,1308673,1308673,1308673,1308673]),(8387567,d 2 [5503392,5191680,4405665,4405665,4405665,4405665,4405665]),(8387455,d 2 [5503232,5490688,5490992,5490992,5490992,5490992,5490992]),(8385535,d 2 [5500928,5500928,5501363,5501363,5501363,5501363,5501363]),(8383487,d 2 [5496832,7137280,4253747,4253747,4253747,4253747,4253747]),(8371199,d 2 [5472256,7387136,5290370,5290370,5290370,5290370,5290370]),(8322047,d 2 [5373952,1968128,1182131,1182131,1182131,1182131,1182131]),(7339007,d 2 [4194304,6539264,4442499,4442499,4442499,4442499,4442499])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb7 (i : Fin 8) : problem.run 7 (sb7 i) = false := by
  fin_cases i <;> decide +kernel
def b7 (i : Fin 8) : problem.Cert 7 := ⟨sb7 i,hb7 i⟩
def sb8 : Fin 8 → Nat × List (Nat × Nat) := ![(4193279,d 2 [0,3209216,1112496,1112496,1112496,1112496,1112496]),(8384510,d 2 [7138930,4136960,2894898,2894898,2894898,2894898,2894898]),(8384509,d 2 [7138928,4186112,2944001,2944001,2944001,2944001,2944001]),(8384495,d 2 [7138912,5185536,4992609,4992609,4992609,4992609,4992609]),(8384447,d 2 [7138816,7135232,7135792,7135792,7135792,7135792,7135792]),(8383487,d 2 [7137280,5496832,4253747,4253747,4253747,4253747,4253747]),(8376319,d 2 [7127040,7127040,7130739,7130739,7130739,7130739,7130739]),(8368127,d 2 [7110656,7380992,6336066,6336066,6336066,6336066,6336066])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb8 (i : Fin 8) : problem.run 7 (sb8 i) = false := by
  fin_cases i <;> decide +kernel
def b8 (i : Fin 8) : problem.Cert 7 := ⟨sb8 i,hb8 i⟩
def sb9 : Fin 8 → Nat × List (Nat × Nat) := ![(8122367,d 2 [6815744,2826240,2630259,2630259,2630259,2630259,2630259]),(6287359,d 2 [4194304,6086656,5038659,5038659,5038659,5038659,5038659]),(4190207,d 2 [0,3203072,2158192,2158192,2158192,2158192,2158192]),(8372221,d 2 [7389132,4161536,3193868,3193868,3193868,3193868,3193868]),(8372219,d 2 [7389128,4161536,3179466,3179466,3179466,3179466,3179466]),(8372159,d 2 [7389056,7110656,6337420,6337420,6337420,6337420,6337420]),(8372095,d 2 [7388928,5472256,5279564,5279564,5279564,5279564,5279564]),(8371199,d 2 [7387136,5472256,5290370,5290370,5290370,5290370,5290370])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb9 (i : Fin 8) : problem.run 7 (sb9 i) = false := by
  fin_cases i <;> decide +kernel
def b9 (i : Fin 8) : problem.Cert 7 := ⟨sb9 i,hb9 i⟩
def sb10 : Fin 5 → Nat × List (Nat × Nat) := ![(8368127,d 2 [7380992,7110656,6336066,6336066,6336066,6336066,6336066]),(8339455,d 2 [7340032,7340032,7356366,7356366,7356366,7356366,7356366]),(7323647,d 2 [6291456,6520832,6327694,6327694,6327694,6327694,6327694]),(6275071,d 2 [4194304,6062080,5288526,5288526,5288526,5288526,5288526]),(4177919,d 2 [0,3178496,3194816,3194816,3194816,3194816,3194816])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb10 (i : Fin 5) : problem.run 7 (sb10 i) = false := by
  fin_cases i <;> decide +kernel
def b10 (i : Fin 5) : problem.Cert 7 := ⟨sb10 i,hb10 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11 : Fin 8 → problem.Cert 8 := ![
  problem.fastStep 7 8388606 1 4144190 (d 2 [4144190,8388606,4144190,4144190,4144190,4144190,4144190]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0] (by decide +kernel),
  problem.fastStep 7 8388605 1 4193293 (d 2 [4193293,8388604,4193293,4193293,4193293,4193293,4193293]) [b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1] (by decide +kernel),
  problem.fastStep 7 8388603 1 4178891 (d 2 [4178891,8388600,4178891,4178891,4178891,4178891,4178891]) [b2 2,b2 3,b2 4,b2 5,b2 6,b2 7,b3 0,b3 1,b3 2,b3 3] (by decide +kernel),
  problem.fastStep 7 8388591 1 5193697 (d 2 [5193697,8388576,5193697,5193697,5193697,5193697,5193697]) [b3 4,b3 5,b3 6,b3 7,b4 0,b4 1,b4 2,b4 3,b4 4] (by decide +kernel),
  problem.fastStep 7 8388543 1 7140284 (d 2 [7140284,8388480,7140284,7140284,7140284,7140284,7140284]) [b4 5,b4 6,b4 7,b5 0,b5 1,b5 2,b5 3,b5 4,b5 5] (by decide +kernel),
  problem.fastStep 7 8388479 1 5492604 (d 2 [5492604,8388352,5492604,5492604,5492604,5492604,5492604]) [b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4,b6 5,b6 6] (by decide +kernel),
  problem.fastStep 7 8387583 1 5503411 (d 2 [5503411,8386560,5503411,5503411,5503411,5503411,5503411]) [b6 7,b7 0,b7 1,b7 2,b7 3,b7 4,b7 5,b7 6,b7 7,b8 0] (by decide +kernel),
  problem.fastStep 7 8384511 1 7138931 (d 2 [7138931,8380416,7138931,7138931,7138931,7138931,7138931]) [b8 1,b8 2,b8 3,b8 4,b8 5,b8 6,b8 7,b9 0,b9 1,b9 2] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12 : Fin 6 → problem.Cert 8 := ![
  problem.fastStep 7 8372223 1 7389134 (d 2 [7389134,8355840,7389134,7389134,7389134,7389134,7389134]) [b9 3,b9 4,b9 5,b9 6,b9 7,b10 0,b10 1,b10 2,b10 3,b10 4] (by decide +kernel),
  ⟨(8323071,d 1 [1969599,1969599,8257536,1969599,1969599,1969599,1969599,1969599]),by decide +kernel⟩,
  ⟨(8126463,d 1 [2830975,2830975,7864320,2830975,2830975,2830975,2830975,2830975]),by decide +kernel⟩,
  ⟨(7340031,d 1 [6540687,6540687,6291456,6540687,6540687,6540687,6540687,6540687]),by decide +kernel⟩,
  ⟨(6291455,d 1 [6091343,6091343,4194304,6091343,6091343,6091343,6091343,6091343]),by decide +kernel⟩,
  ⟨(4194303,d 1 [3211248,3211248,0,3211248,3211248,3211248,3211248,3211248]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : Fin 1 → problem.Cert 9 := ![
  problem.fastStep 8 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b11 0,b11 1,b11 2,b11 3,b11 4,b11 5,b11 6,b11 7,b12 0,b12 1,b12 2,b12 3,b12 4,b12 5] (by decide +kernel)]
def finalCert : problem.Cert 9 := b13 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 9,
    (ContainmentCertificate.rowGraph 9 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 9,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 9 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 9 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 9 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 9
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 9
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 9).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search1

namespace Middle12Search2
open NormalizedEmbedding
def sourceRows : List Nat := [2044,2044,2035,2035,2031,31,31,31,31,31,31]
def targetRows : List Nat := [4144190,4193293,4178891,4178887,5193697,5193681,7140284,5492604,5492476,7139836,5503411,5502387,7138931,7134835,7389134,7372750,1969599,1904063,2830975,2568831,6540687,6091343,3211248]
def sourceTwinRows : List Nat := [3,3,12,12,16,2016,2016,2016,2016,2016,2016]
def targetTwinRows : List Nat := [1,2,12,12,48,48,576,384,384,576,3072,3072,12288,12288,49152,49152,196608,196608,786432,786432,1048576,2097152,4194304]
def orderImages : List Nat := [7,9,6,8,10,0,1,2,3,4,5]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388606,d 1 [8388606,4144190,4144190,4144190,4144190,4144190,4144190,4144190,4144190,4144190]),(8388605,d 1 [8388604,4193293,4193293,4193293,4193293,4193293,4193293,4193293,4193293,4193293]),(8388603,d 1 [8388600,4178891,4178891,4178891,4178891,4178891,4178891,4178891,4178891,4178891]),(8388591,d 1 [8388576,5193697,5193697,5193697,5193697,5193697,5193697,5193697,5193697,5193697]),(8388543,d 1 [8388480,7140284,7140284,7140284,7140284,7140284,7140284,7140284,7140284,7140284]),(8388479,d 1 [8388352,5492604,5492604,5492604,5492604,5492604,5492604,5492604,5492604,5492604]),(8387583,d 1 [8386560,5503411,5503411,5503411,5503411,5503411,5503411,5503411,5503411,5503411]),(8384511,d 1 [8380416,7138931,7138931,7138931,7138931,7138931,7138931,7138931,7138931,7138931])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 10 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 6 → Nat × List (Nat × Nat) := ![(8372223,d 1 [8355840,7389134,7389134,7389134,7389134,7389134,7389134,7389134,7389134,7389134]),(8323071,d 1 [8257536,1969599,1969599,1969599,1969599,1969599,1969599,1969599,1969599,1969599]),(8126463,d 1 [7864320,2830975,2830975,2830975,2830975,2830975,2830975,2830975,2830975,2830975]),(7340031,d 1 [6291456,6540687,6540687,6540687,6540687,6540687,6540687,6540687,6540687,6540687]),(6291455,d 1 [4194304,6091343,6091343,6091343,6091343,6091343,6091343,6091343,6091343,6091343]),(4194303,d 1 [0,3211248,3211248,3211248,3211248,3211248,3211248,3211248,3211248,3211248])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 6) : problem.run 10 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 6) : problem.Cert 10 := ⟨sb1 i,hb1 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : Fin 1 → problem.Cert 11 := ![
  problem.fastStep 10 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5] (by decide +kernel)]
def finalCert : problem.Cert 11 := b2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 11,
    (ContainmentCertificate.rowGraph 11 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 11,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 11).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search2

namespace Middle12Search3
open NormalizedEmbedding
def sourceRows : List Nat := [504,504,504,503,495,479,63,63,63]
def targetRows : List Nat := [8134526,8249597,520059,4447991,2342383,1276895,718783,8122490,4079221,6184301,7248733,7804733,7999481,4178422,6267630,7300318,7792830,131068,7991047,7665603,7175075,6143379,4054667]
def sourceTwinRows : List Nat := [7,7,7,56,56,56,448,448,448]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def orderImages : List Nat := [0,4,6,2,3,8,1,5,7]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388604,d 2 [8388604,8126588,8126588,8126588,8126588,8126588,8126588]),(8388602,d 2 [8388600,266106,266106,266106,266106,266106,266106]),(8388598,d 2 [8388592,4202102,4202102,4202102,4202102,4202102,4202102]),(8388590,d 2 [8388576,2104686,2104686,2104686,2104686,2104686,2104686]),(8388574,d 2 [8388544,1055582,1055582,1055582,1055582,1055582,1055582]),(8388542,d 2 [8388480,530238,530238,530238,530238,530238,530238]),(8388478,d 2 [8388352,7868538,7868538,7868538,7868538,7868538,7868538]),(8388350,d 2 [8388096,3939956,3939956,3939956,3939956,3939956,3939956])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 7 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 7 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 8 → Nat × List (Nat × Nat) := ![(8388094,d 2 [8387584,6036844,6036844,6036844,6036844,6036844,6036844]),(8387582,d 2 [8386560,7084892,7084892,7084892,7084892,7084892,7084892]),(8386558,d 2 [8384512,7608124,7608124,7608124,7608124,7608124,7608124]),(8384510,d 2 [8380416,7868280,7868280,7868280,7868280,7868280,7868280]),(8380414,d 2 [8372224,3932534,3932534,3932534,3932534,3932534,3932534]),(8372222,d 2 [8355840,6029934,6029934,6029934,6029934,6029934,6029934]),(8355838,d 2 [8323072,7079006,7079006,7079006,7079006,7079006,7079006]),(8323070,d 2 [8257536,7604286,7604286,7604286,7604286,7604286,7604286])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 8) : problem.run 7 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 7 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 8 → Nat × List (Nat × Nat) := ![(8257534,d 2 [8126464,8060,8060,8060,8060,8060,8060]),(8126462,d 2 [7864320,7868166,7868166,7868166,7868166,7868166,7868166]),(7864318,d 2 [7340032,7608130,7608130,7608130,7608130,7608130,7608130]),(7340030,d 2 [6291456,7084834,7084834,7084834,7084834,7084834,7084834]),(6291454,d 2 [4194304,6036754,6036754,6036754,6036754,6036754,6036754]),(4194302,d 2 [0,3939850,3939850,3939850,3939850,3939850,3939850]),(8388601,d 2 [8388600,385145,385145,385145,385145,385145,385145]),(8388597,d 2 [8388592,4309237,4309237,4309237,4309237,4309237,4309237])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 8) : problem.run 7 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 7 := ⟨sb2 i,hb2 i⟩
def sb3 : Fin 8 → Nat × List (Nat × Nat) := ![(8388589,d 2 [8388576,2203885,2203885,2203885,2203885,2203885,2203885]),(8388573,d 2 [8388544,1138909,1138909,1138909,1138909,1138909,1138909]),(8388541,d 2 [8388480,581821,581821,581821,581821,581821,581821]),(8388477,d 2 [8388352,7987320,7987320,7987320,7987320,7987320,7987320]),(8388349,d 2 [8388096,3940469,3940469,3940469,3940469,3940469,3940469]),(8388093,d 2 [8387584,6045805,6045805,6045805,6045805,6045805,6045805]),(8387581,d 2 [8386560,7110749,7110749,7110749,7110749,7110749,7110749]),(8386557,d 2 [8384512,7667773,7667773,7667773,7667773,7667773,7667773])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb3 (i : Fin 8) : problem.run 7 (sb3 i) = false := by
  fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 7 := ⟨sb3 i,hb3 i⟩
def sb4 : Fin 8 → Nat × List (Nat × Nat) := ![(8384509,d 2 [8380416,7864569,7864569,7864569,7864569,7864569,7864569]),(8380413,d 2 [8372224,4047092,4047092,4047092,4047092,4047092,4047092]),(8372221,d 2 [8355840,6136044,6136044,6136044,6136044,6136044,6136044]),(8355837,d 2 [8323072,7168220,7168220,7168220,7168220,7168220,7168220]),(8323069,d 2 [8257536,7659708,7659708,7659708,7659708,7659708,7659708]),(8257533,d 2 [8126464,123132,123132,123132,123132,123132,123132]),(8126461,d 2 [7864320,7987205,7987205,7987205,7987205,7987205,7987205]),(7864317,d 2 [7340032,7659713,7659713,7659713,7659713,7659713,7659713])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb4 (i : Fin 8) : problem.run 7 (sb4 i) = false := by
  fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 7 := ⟨sb4 i,hb4 i⟩
def sb5 : Fin 8 → Nat × List (Nat × Nat) := ![(7340029,d 2 [6291456,7168161,7168161,7168161,7168161,7168161,7168161]),(6291453,d 2 [4194304,6135953,6135953,6135953,6135953,6135953,6135953]),(4194301,d 2 [0,4046985,4046985,4046985,4046985,4046985,4046985]),(8388595,d 2 [8388592,249459,249459,249459,249459,249459,249459]),(8388587,d 2 [8388576,241003,241003,241003,241003,241003,241003]),(8388571,d 2 [8388544,224091,224091,224091,224091,224091,224091]),(8388539,d 2 [8388480,190267,190267,190267,190267,190267,190267]),(8388475,d 2 [8388352,254074,254074,254074,254074,254074,254074])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb5 (i : Fin 8) : problem.run 7 (sb5 i) = false := by
  fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 7 := ⟨sb5 i,hb5 i⟩
def sb6 : Fin 8 → Nat × List (Nat × Nat) := ![(8388347,d 2 [8388096,405105,405105,405105,405105,405105,405105]),(8388091,d 2 [8387584,413033,413033,413033,413033,413033,413033]),(8387579,d 2 [8386560,428889,428889,428889,428889,428889,428889]),(8386555,d 2 [8384512,460601,460601,460601,460601,460601,460601]),(8384507,d 2 [8380416,135033,135033,135033,135033,135033,135033]),(8380411,d 2 [8372224,508274,508274,508274,508274,508274,508274]),(8372219,d 2 [8355840,500330,500330,500330,500330,500330,500330]),(8355835,d 2 [8323072,484442,484442,484442,484442,484442,484442])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb6 (i : Fin 8) : problem.run 7 (sb6 i) = false := by
  fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 7 := ⟨sb6 i,hb6 i⟩
def sb7 : Fin 8 → Nat × List (Nat × Nat) := ![(8323067,d 2 [8257536,452666,452666,452666,452666,452666,452666]),(8257531,d 2 [8126464,126840,126840,126840,126840,126840,126840]),(8126459,d 2 [7864320,126723,126723,126723,126723,126723,126723]),(7864315,d 2 [7340032,321347,321347,321347,321347,321347,321347]),(7340027,d 2 [6291456,355107,355107,355107,355107,355107,355107]),(6291451,d 2 [4194304,371987,371987,371987,371987,371987,371987]),(4194299,d 2 [0,380427,380427,380427,380427,380427,380427]),(8388583,d 2 [8388576,236775,236775,236775,236775,236775,236775])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb7 (i : Fin 8) : problem.run 7 (sb7 i) = false := by
  fin_cases i <;> decide +kernel
def b7 (i : Fin 8) : problem.Cert 7 := ⟨sb7 i,hb7 i⟩
def sb8 : Fin 8 → Nat × List (Nat × Nat) := ![(8388567,d 2 [8388544,219863,219863,219863,219863,219863,219863]),(8388535,d 2 [8388480,186039,186039,186039,186039,186039,186039]),(8388471,d 2 [8388352,4444274,4444274,4444274,4444274,4444274,4444274]),(8388343,d 2 [8388096,138869,138869,138869,138869,138869,138869]),(8388087,d 2 [8387584,4349029,4349029,4349029,4349029,4349029,4349029]),(8387575,d 2 [8386560,4364885,4364885,4364885,4364885,4364885,4364885]),(8386551,d 2 [8384512,4396597,4396597,4396597,4396597,4396597,4396597]),(8384503,d 2 [8380416,4329201,4329201,4329201,4329201,4329201,4329201])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb8 (i : Fin 8) : problem.run 7 (sb8 i) = false := by
  fin_cases i <;> decide +kernel
def b8 (i : Fin 8) : problem.Cert 7 := ⟨sb8 i,hb8 i⟩
def sb9 : Fin 8 → Nat × List (Nat × Nat) := ![(8380407,d 2 [8372224,246006,246006,246006,246006,246006,246006]),(8372215,d 2 [8355840,4424422,4424422,4424422,4424422,4424422,4424422]),(8355831,d 2 [8323072,4408534,4408534,4408534,4408534,4408534,4408534]),(8323063,d 2 [8257536,4376758,4376758,4376758,4376758,4376758,4376758]),(8257527,d 2 [8126464,122612,122612,122612,122612,122612,122612]),(8126455,d 2 [7864320,4312583,4312583,4312583,4312583,4312583,4312583]),(7864311,d 2 [7340032,4249283,4249283,4249283,4249283,4249283,4249283]),(7340023,d 2 [6291456,4283043,4283043,4283043,4283043,4283043,4283043])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb9 (i : Fin 8) : problem.run 7 (sb9 i) = false := by
  fin_cases i <;> decide +kernel
def b9 (i : Fin 8) : problem.Cert 7 := ⟨sb9 i,hb9 i⟩
def sb10 : Fin 8 → Nat × List (Nat × Nat) := ![(6291447,d 2 [4194304,4299923,4299923,4299923,4299923,4299923,4299923]),(4194295,d 2 [0,122499,122499,122499,122499,122499,122499]),(8388559,d 2 [8388544,211407,211407,211407,211407,211407,211407]),(8388527,d 2 [8388480,177583,177583,177583,177583,177583,177583]),(8388463,d 2 [8388352,2338922,2338922,2338922,2338922,2338922,2338922]),(8388335,d 2 [8388096,2243685,2243685,2243685,2243685,2243685,2243685]),(8388079,d 2 [8387584,138605,138605,138605,138605,138605,138605]),(8387567,d 2 [8386560,2267469,2267469,2267469,2267469,2267469,2267469])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb10 (i : Fin 8) : problem.run 7 (sb10 i) = false := by
  fin_cases i <;> decide +kernel
def b10 (i : Fin 8) : problem.Cert 7 := ⟨sb10 i,hb10 i⟩
def sb11 : Fin 8 → Nat × List (Nat × Nat) := ![(8386543,d 2 [8384512,2299181,2299181,2299181,2299181,2299181,2299181]),(8384495,d 2 [8380416,2231785,2231785,2231785,2231785,2231785,2231785]),(8380399,d 2 [8372224,2327014,2327014,2327014,2327014,2327014,2327014]),(8372207,d 2 [8355840,237806,237806,237806,237806,237806,237806]),(8355823,d 2 [8323072,2303182,2303182,2303182,2303182,2303182,2303182]),(8323055,d 2 [8257536,2271406,2271406,2271406,2271406,2271406,2271406]),(8257519,d 2 [8126464,114156,114156,114156,114156,114156,114156]),(8126447,d 2 [7864320,2206983,2206983,2206983,2206983,2206983,2206983])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb11 (i : Fin 8) : problem.run 7 (sb11 i) = false := by
  fin_cases i <;> decide +kernel
def b11 (i : Fin 8) : problem.Cert 7 := ⟨sb11 i,hb11 i⟩
def sb12 : Fin 8 → Nat × List (Nat × Nat) := ![(7864303,d 2 [7340032,2143683,2143683,2143683,2143683,2143683,2143683]),(7340015,d 2 [6291456,2177443,2177443,2177443,2177443,2177443,2177443]),(6291439,d 2 [4194304,114051,114051,114051,114051,114051,114051]),(4194287,d 2 [0,2202763,2202763,2202763,2202763,2202763,2202763]),(8388511,d 2 [8388480,160671,160671,160671,160671,160671,160671]),(8388447,d 2 [8388352,1273946,1273946,1273946,1273946,1273946,1273946]),(8388319,d 2 [8388096,1194581,1194581,1194581,1194581,1194581,1194581]),(8388063,d 2 [8387584,1202509,1202509,1202509,1202509,1202509,1202509])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb12 (i : Fin 8) : problem.run 7 (sb12 i) = false := by
  fin_cases i <;> decide +kernel
def b12 (i : Fin 8) : problem.Cert 7 := ⟨sb12 i,hb12 i⟩
def sb13 : Fin 8 → Nat × List (Nat × Nat) := ![(8387551,d 2 [8386560,138077,138077,138077,138077,138077,138077]),(8386527,d 2 [8384512,1250077,1250077,1250077,1250077,1250077,1250077]),(8384479,d 2 [8380416,1182681,1182681,1182681,1182681,1182681,1182681]),(8380383,d 2 [8372224,1262038,1262038,1262038,1262038,1262038,1262038]),(8372191,d 2 [8355840,1254094,1254094,1254094,1254094,1254094,1254094]),(8355807,d 2 [8323072,221406,221406,221406,221406,221406,221406]),(8323039,d 2 [8257536,1206430,1206430,1206430,1206430,1206430,1206430]),(8257503,d 2 [8126464,97244,97244,97244,97244,97244,97244])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb13 (i : Fin 8) : problem.run 7 (sb13 i) = false := by
  fin_cases i <;> decide +kernel
def b13 (i : Fin 8) : problem.Cert 7 := ⟨sb13 i,hb13 i⟩
def sb14 : Fin 8 → Nat × List (Nat × Nat) := ![(8126431,d 2 [7864320,1141511,1141511,1141511,1141511,1141511,1141511]),(7864287,d 2 [7340032,1078211,1078211,1078211,1078211,1078211,1078211]),(7339999,d 2 [6291456,97155,97155,97155,97155,97155,97155]),(6291423,d 2 [4194304,1128851,1128851,1128851,1128851,1128851,1128851]),(4194271,d 2 [0,1137291,1137291,1137291,1137291,1137291,1137291]),(8388415,d 2 [8388352,716858,716858,716858,716858,716858,716858]),(8388287,d 2 [8388096,669237,669237,669237,669237,669237,669237]),(8388031,d 2 [8387584,677165,677165,677165,677165,677165,677165])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb14 (i : Fin 8) : problem.run 7 (sb14 i) = false := by
  fin_cases i <;> decide +kernel
def b14 (i : Fin 8) : problem.Cert 7 := ⟨sb14 i,hb14 i⟩
def sb15 : Fin 8 → Nat × List (Nat × Nat) := ![(8387519,d 2 [8386560,693021,693021,693021,693021,693021,693021]),(8386495,d 2 [8384512,137021,137021,137021,137021,137021,137021]),(8384447,d 2 [8380416,657337,657337,657337,657337,657337,657337]),(8380351,d 2 [8372224,704950,704950,704950,704950,704950,704950]),(8372159,d 2 [8355840,697006,697006,697006,697006,697006,697006]),(8355775,d 2 [8323072,681118,681118,681118,681118,681118,681118]),(8323007,d 2 [8257536,188606,188606,188606,188606,188606,188606]),(8257471,d 2 [8126464,63420,63420,63420,63420,63420,63420])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb15 (i : Fin 8) : problem.run 7 (sb15 i) = false := by
  fin_cases i <;> decide +kernel
def b15 (i : Fin 8) : problem.Cert 7 := ⟨sb15 i,hb15 i⟩
def sb16 : Fin 8 → Nat × List (Nat × Nat) := ![(8126399,d 2 [7864320,583431,583431,583431,583431,583431,583431]),(7864255,d 2 [7340032,63363,63363,63363,63363,63363,63363]),(7339967,d 2 [6291456,553891,553891,553891,553891,553891,553891]),(6291391,d 2 [4194304,570771,570771,570771,570771,570771,570771]),(4194239,d 2 [0,579211,579211,579211,579211,579211,579211]),(8388223,d 2 [8388096,3813488,3813488,3813488,3813488,3813488,3813488]),(8387967,d 2 [8387584,5918824,5918824,5918824,5918824,5918824,5918824]),(8387455,d 2 [8386560,6983768,6983768,6983768,6983768,6983768,6983768])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb16 (i : Fin 8) : problem.run 7 (sb16 i) = false := by
  fin_cases i <;> decide +kernel
def b16 (i : Fin 8) : problem.Cert 7 := ⟨sb16 i,hb16 i⟩
def sb17 : Fin 8 → Nat × List (Nat × Nat) := ![(8386431,d 2 [8384512,7540792,7540792,7540792,7540792,7540792,7540792]),(8384383,d 2 [8380416,7995512,7995512,7995512,7995512,7995512,7995512]),(8380287,d 2 [8372224,3915890,3915890,3915890,3915890,3915890,3915890]),(8372095,d 2 [8355840,6004842,6004842,6004842,6004842,6004842,6004842]),(8355711,d 2 [8323072,7037018,7037018,7037018,7037018,7037018,7037018]),(8322943,d 2 [8257536,7528506,7528506,7528506,7528506,7528506,7528506]),(8257407,d 2 [8126464,127096,127096,127096,127096,127096,127096]),(8126335,d 2 [7864320,7987202,7987202,7987202,7987202,7987202,7987202])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb17 (i : Fin 8) : problem.run 7 (sb17 i) = false := by
  fin_cases i <;> decide +kernel
def b17 (i : Fin 8) : problem.Cert 7 := ⟨sb17 i,hb17 i⟩
def sb18 : Fin 8 → Nat × List (Nat × Nat) := ![(7864191,d 2 [7340032,7401538,7401538,7401538,7401538,7401538,7401538]),(7339903,d 2 [6291456,6909986,6909986,6909986,6909986,6909986,6909986]),(6291327,d 2 [4194304,5877778,5877778,5877778,5877778,5877778,5877778]),(4194175,d 2 [0,3788810,3788810,3788810,3788810,3788810,3788810]),(8387839,d 2 [8387584,1973349,1973349,1973349,1973349,1973349,1973349]),(8387327,d 2 [8386560,3021397,3021397,3021397,3021397,3021397,3021397]),(8386303,d 2 [8384512,3544629,3544629,3544629,3544629,3544629,3544629]),(8384255,d 2 [8380416,3804785,3804785,3804785,3804785,3804785,3804785])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb18 (i : Fin 8) : problem.run 7 (sb18 i) = false := by
  fin_cases i <;> decide +kernel
def b18 (i : Fin 8) : problem.Cert 7 := ⟨sb18 i,hb18 i⟩
def sb19 : Fin 8 → Nat × List (Nat × Nat) := ![(8380159,d 2 [8372224,4063348,4063348,4063348,4063348,4063348,4063348]),(8371967,d 2 [8355840,1974884,1974884,1974884,1974884,1974884,1974884]),(8355583,d 2 [8323072,3023956,3023956,3023956,3023956,3023956,3023956]),(8322815,d 2 [8257536,3549236,3549236,3549236,3549236,3549236,3549236]),(8257279,d 2 [8126464,15988,15988,15988,15988,15988,15988]),(8126207,d 2 [7864320,3681797,3681797,3681797,3681797,3681797,3681797]),(7864063,d 2 [7340032,3421761,3421761,3421761,3421761,3421761,3421761]),(7339775,d 2 [6291456,2898465,2898465,2898465,2898465,2898465,2898465])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb19 (i : Fin 8) : problem.run 7 (sb19 i) = false := by
  fin_cases i <;> decide +kernel
def b19 (i : Fin 8) : problem.Cert 7 := ⟨sb19 i,hb19 i⟩
def sb20 : Fin 2 → Nat × List (Nat × Nat) := ![(6291199,d 2 [4194304,1850385,1850385,1850385,1850385,1850385,1850385]),(4194047,d 2 [0,3939841,3939841,3939841,3939841,3939841,3939841])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb20 (i : Fin 2) : problem.run 7 (sb20 i) = false := by
  fin_cases i <;> decide +kernel
def b20 (i : Fin 2) : problem.Cert 7 := ⟨sb20 i,hb20 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21 : Fin 8 → problem.Cert 8 := ![
  problem.fastStep 7 8388606 1 8388606 (d 2 [8388606,8134526,8134526,8134526,8134526,8134526,8134526]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4,b2 5] (by decide +kernel),
  problem.fastStep 7 8388605 1 8388604 (d 2 [8388604,8249597,8249597,8249597,8249597,8249597,8249597]) [b2 6,b2 7,b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6,b3 7,b4 0,b4 1,b4 2,b4 3,b4 4,b4 5,b4 6,b4 7,b5 0,b5 1,b5 2] (by decide +kernel),
  problem.fastStep 7 8388603 1 8388600 (d 2 [8388600,520059,520059,520059,520059,520059,520059]) [b5 3,b5 4,b5 5,b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4,b6 5,b6 6,b6 7,b7 0,b7 1,b7 2,b7 3,b7 4,b7 5,b7 6] (by decide +kernel),
  problem.fastStep 7 8388599 1 8388592 (d 2 [8388592,4447991,4447991,4447991,4447991,4447991,4447991]) [b7 7,b8 0,b8 1,b8 2,b8 3,b8 4,b8 5,b8 6,b8 7,b9 0,b9 1,b9 2,b9 3,b9 4,b9 5,b9 6,b9 7,b10 0,b10 1] (by decide +kernel),
  problem.fastStep 7 8388591 1 8388576 (d 2 [8388576,2342383,2342383,2342383,2342383,2342383,2342383]) [b10 2,b10 3,b10 4,b10 5,b10 6,b10 7,b11 0,b11 1,b11 2,b11 3,b11 4,b11 5,b11 6,b11 7,b12 0,b12 1,b12 2,b12 3] (by decide +kernel),
  problem.fastStep 7 8388575 1 8388544 (d 2 [8388544,1276895,1276895,1276895,1276895,1276895,1276895]) [b12 4,b12 5,b12 6,b12 7,b13 0,b13 1,b13 2,b13 3,b13 4,b13 5,b13 6,b13 7,b14 0,b14 1,b14 2,b14 3,b14 4] (by decide +kernel),
  problem.fastStep 7 8388543 1 8388480 (d 2 [8388480,718783,718783,718783,718783,718783,718783]) [b14 5,b14 6,b14 7,b15 0,b15 1,b15 2,b15 3,b15 4,b15 5,b15 6,b15 7,b16 0,b16 1,b16 2,b16 3,b16 4] (by decide +kernel),
  problem.fastStep 7 8388479 1 8388352 (d 2 [8388352,8122490,8122490,8122490,8122490,8122490,8122490]) [b16 5,b16 6,b16 7,b17 0,b17 1,b17 2,b17 3,b17 4,b17 5,b17 6,b17 7,b18 0,b18 1,b18 2,b18 3] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b22 : Fin 8 → problem.Cert 8 := ![
  problem.fastStep 7 8388351 1 8388096 (d 2 [8388096,4079221,4079221,4079221,4079221,4079221,4079221]) [b18 4,b18 5,b18 6,b18 7,b19 0,b19 1,b19 2,b19 3,b19 4,b19 5,b19 6,b19 7,b20 0,b20 1] (by decide +kernel),
  ⟨(8388095,d 1 [8387584,8387584,6184301,6184301,6184301,6184301,6184301,6184301]),by decide +kernel⟩,
  ⟨(8387583,d 1 [8386560,8386560,7248733,7248733,7248733,7248733,7248733,7248733]),by decide +kernel⟩,
  ⟨(8386559,d 1 [8384512,8384512,7804733,7804733,7804733,7804733,7804733,7804733]),by decide +kernel⟩,
  ⟨(8384511,d 1 [8380416,8380416,7999481,7999481,7999481,7999481,7999481,7999481]),by decide +kernel⟩,
  ⟨(8380415,d 1 [8372224,8372224,4178422,4178422,4178422,4178422,4178422,4178422]),by decide +kernel⟩,
  ⟨(8372223,d 1 [8355840,8355840,6267630,6267630,6267630,6267630,6267630,6267630]),by decide +kernel⟩,
  ⟨(8355839,d 1 [8323072,8323072,7300318,7300318,7300318,7300318,7300318,7300318]),by decide +kernel⟩]
def sb23 : Fin 7 → Nat × List (Nat × Nat) := ![(8323071,d 1 [8257536,8257536,7792830,7792830,7792830,7792830,7792830,7792830]),(8257535,d 1 [8126464,8126464,131068,131068,131068,131068,131068,131068]),(8126463,d 1 [7864320,7864320,7991047,7991047,7991047,7991047,7991047,7991047]),(7864319,d 1 [7340032,7340032,7665603,7665603,7665603,7665603,7665603,7665603]),(7340031,d 1 [6291456,6291456,7175075,7175075,7175075,7175075,7175075,7175075]),(6291455,d 1 [4194304,4194304,6143379,6143379,6143379,6143379,6143379,6143379]),(4194303,d 1 [0,0,4054667,4054667,4054667,4054667,4054667,4054667])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb23 (i : Fin 7) : problem.run 8 (sb23 i) = false := by
  fin_cases i <;> decide +kernel
def b23 (i : Fin 7) : problem.Cert 8 := ⟨sb23 i,hb23 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24 : Fin 1 → problem.Cert 9 := ![
  problem.fastStep 8 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b21 0,b21 1,b21 2,b21 3,b21 4,b21 5,b21 6,b21 7,b22 0,b22 1,b22 2,b22 3,b22 4,b22 5,b22 6,b22 7,b23 0,b23 1,b23 2,b23 3,b23 4,b23 5,b23 6] (by decide +kernel)]
def finalCert : problem.Cert 9 := b24 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 9,
    (ContainmentCertificate.rowGraph 9 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 9,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 9 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 9 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 9 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 9
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 9
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 9).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search3

namespace Middle12Search4
open NormalizedEmbedding
def sourceRows : List Nat := [2044,2044,2043,2039,15,15,15,15,15,15,15]
def targetRows : List Nat := [7130878,6990845,6641659,6503927,2093295,7335967,1114015,1113951,7552718,8179143,7691213,8038347,1566204,1825274,1947381,1997555,8287548,8239418,8115765,7858739,1048528,5181231,3084079]
def sourceTwinRows : List Nat := [3,3,12,12,2032,2032,2032,2032,2032,2032,2032]
def targetTwinRows : List Nat := [1,2,4,8,16,32,192,192,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,6291456,6291456]
def orderImages : List Nat := [9,7,10,8,0,1,2,3,4,5,6]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388606,d 1 [8388606,7130878,7130878,7130878,7130878,7130878,7130878,7130878,7130878,7130878]),(8388605,d 1 [8388604,6990845,6990845,6990845,6990845,6990845,6990845,6990845,6990845,6990845]),(8388603,d 1 [8388600,6641659,6641659,6641659,6641659,6641659,6641659,6641659,6641659,6641659]),(8388599,d 1 [8388592,6503927,6503927,6503927,6503927,6503927,6503927,6503927,6503927,6503927]),(8388591,d 1 [8388576,2093295,2093295,2093295,2093295,2093295,2093295,2093295,2093295,2093295]),(8388575,d 1 [8388544,7335967,7335967,7335967,7335967,7335967,7335967,7335967,7335967,7335967]),(8388543,d 1 [8388480,1114015,1114015,1114015,1114015,1114015,1114015,1114015,1114015,1114015]),(8388351,d 1 [8388096,7552718,7552718,7552718,7552718,7552718,7552718,7552718,7552718,7552718])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 10 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 8 → Nat × List (Nat × Nat) := ![(8388095,d 1 [8387584,8179143,8179143,8179143,8179143,8179143,8179143,8179143,8179143,8179143]),(8387583,d 1 [8386560,7691213,7691213,7691213,7691213,7691213,7691213,7691213,7691213,7691213]),(8386559,d 1 [8384512,8038347,8038347,8038347,8038347,8038347,8038347,8038347,8038347,8038347]),(8384511,d 1 [8380416,1566204,1566204,1566204,1566204,1566204,1566204,1566204,1566204,1566204]),(8380415,d 1 [8372224,1825274,1825274,1825274,1825274,1825274,1825274,1825274,1825274,1825274]),(8372223,d 1 [8355840,1947381,1947381,1947381,1947381,1947381,1947381,1947381,1947381,1947381]),(8355839,d 1 [8323072,1997555,1997555,1997555,1997555,1997555,1997555,1997555,1997555,1997555]),(8323071,d 1 [8257536,8287548,8287548,8287548,8287548,8287548,8287548,8287548,8287548,8287548])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 8) : problem.run 10 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 10 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 5 → Nat × List (Nat × Nat) := ![(8257535,d 1 [8126464,8239418,8239418,8239418,8239418,8239418,8239418,8239418,8239418,8239418]),(8126463,d 1 [7864320,8115765,8115765,8115765,8115765,8115765,8115765,8115765,8115765,8115765]),(7864319,d 1 [7340032,7858739,7858739,7858739,7858739,7858739,7858739,7858739,7858739,7858739]),(7340031,d 1 [6291456,1048528,1048528,1048528,1048528,1048528,1048528,1048528,1048528,1048528]),(6291455,d 1 [4194304,5181231,5181231,5181231,5181231,5181231,5181231,5181231,5181231,5181231])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 5) : problem.run 10 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 5) : problem.Cert 10 := ⟨sb2 i,hb2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 11 := ![
  problem.fastStep 10 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4] (by decide +kernel)]
def finalCert : problem.Cert 11 := b3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 11,
    (ContainmentCertificate.rowGraph 11 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 11,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 11).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search4

namespace Middle12Search5
open NormalizedEmbedding
def sourceRows : List Nat := [4088,2044,4082,2035,2031,2271,2239,2175,1567,1311,799,229]
def targetRows : List Nat := [622590,442365,2796539,1398775,3589871,3589855,3787199,3787135,4816591,4635967,5731131,7058375,6254347,7315207,8197625,8268534,8158665,8175158,7599674,7600581,7329016,6285556,4194048]
def sourceTwinRows : List Nat := [1,2,4,8,16,224,224,224,1792,1792,1792,2048]
def targetTwinRows : List Nat := [1,2,4,8,48,48,192,192,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def orderImages : List Nat := [8,11,7,9,10,4,5,6,0,1,2,3]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388604,d 2 [442364,16380,16380,16380,16380,16380,16380,16380,16380,622588]),(8388602,d 2 [2796538,535546,535546,535546,535546,535546,535546,535546,535546,622586]),(8388598,d 2 [1398774,88054,88054,88054,88054,88054,88054,88054,88054,622582]),(8388590,d 2 [3589870,18158,18158,18158,18158,18158,18158,18158,18158,622574]),(8388542,d 2 [3787198,608702,608702,608702,608702,608702,608702,608702,608702,622526]),(8388350,d 2 [4816590,622286,622286,622286,622286,622286,622286,622286,622286,622334]),(8388094,d 2 [4635966,15678,15678,15678,15678,15678,15678,15678,15678,622078]),(8387582,d 2 [5731130,95034,95034,95034,95034,95034,95034,95034,95034,621566])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 10 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 8 → Nat × List (Nat × Nat) := ![(8386558,d 2 [7058374,603078,603078,603078,603078,603078,603078,603078,603078,620542]),(8384510,d 2 [6254346,618250,618250,618250,618250,618250,618250,618250,618250,618494]),(8380414,d 2 [7315206,597766,597766,597766,597766,597766,597766,597766,597766,614398]),(8372222,d 2 [8197624,595448,595448,595448,595448,595448,595448,595448,595448,606206]),(8355838,d 2 [8268534,535286,535286,535286,535286,535286,535286,535286,535286,622590]),(8323070,d 2 [8158664,556488,556488,556488,556488,556488,556488,556488,556488,557054]),(8257534,d 2 [8175158,540214,540214,540214,540214,540214,540214,540214,540214,622590]),(8126462,d 2 [7599674,95802,95802,95802,95802,95802,95802,95802,95802,622590])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 8) : problem.run 10 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 10 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 8 → Nat × List (Nat × Nat) := ![(7864318,d 2 [7600580,96708,96708,96708,96708,96708,96708,96708,96708,98302]),(7340030,d 2 [7329016,611576,611576,611576,611576,611576,611576,611576,611576,622590]),(6291454,d 2 [6285556,616692,616692,616692,616692,616692,616692,616692,616692,622590]),(4194302,d 2 [4194048,622336,622336,622336,622336,622336,622336,622336,622336,622590]),(8388604,d 2 [622588,16380,16380,16380,16380,16380,16380,16380,16380,442364]),(8388601,d 2 [2796537,175097,175097,175097,175097,175097,175097,175097,175097,442361]),(8388597,d 2 [1398773,268277,268277,268277,268277,268277,268277,268277,268277,442357]),(8388589,d 2 [3589869,427757,427757,427757,427757,427757,427757,427757,427757,442349])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 8) : problem.run 10 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 10 := ⟨sb2 i,hb2 i⟩
def sb3 : Fin 8 → Nat × List (Nat × Nat) := ![(8388541,d 2 [3787197,35261,35261,35261,35261,35261,35261,35261,35261,442301]),(8388349,d 2 [4816589,16077,16077,16077,16077,16077,16077,16077,16077,442109]),(8388093,d 2 [4635965,441661,441661,441661,441661,441661,441661,441661,441661,441853]),(8387581,d 2 [5731129,406329,406329,406329,406329,406329,406329,406329,406329,441341]),(8386557,d 2 [7058373,177093,177093,177093,177093,177093,177093,177093,177093,440317]),(8384509,d 2 [6254345,405257,405257,405257,405257,405257,405257,405257,405257,438269]),(8380413,d 2 [7315205,433925,433925,433925,433925,433925,433925,433925,433925,434173]),(8372221,d 2 [8197625,267769,267769,267769,267769,267769,267769,267769,267769,442365])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb3 (i : Fin 8) : problem.run 10 (sb3 i) = false := by
  fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 10 := ⟨sb3 i,hb3 i⟩
def sb4 : Fin 8 → Nat × List (Nat × Nat) := ![(8355837,d 2 [8268532,404212,404212,404212,404212,404212,404212,404212,404212,409597]),(8323069,d 2 [8158665,277961,277961,277961,277961,277961,277961,277961,277961,442365]),(8257533,d 2 [8175156,310836,310836,310836,310836,310836,310836,310836,310836,311293]),(8126461,d 2 [7599672,177720,177720,177720,177720,177720,177720,177720,177720,180221]),(7864317,d 2 [7600581,178629,178629,178629,178629,178629,178629,178629,178629,442365]),(7340029,d 2 [7329016,431352,431352,431352,431352,431352,431352,431352,431352,442365]),(6291453,d 2 [6285556,436468,436468,436468,436468,436468,436468,436468,436468,442365]),(4194301,d 2 [4194048,442112,442112,442112,442112,442112,442112,442112,442112,442365])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb4 (i : Fin 8) : problem.run 10 (sb4 i) = false := by
  fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 10 := ⟨sb4 i,hb4 i⟩
def sb5 : Fin 8 → Nat × List (Nat × Nat) := ![(8388602,d 2 [622586,535546,535546,535546,535546,535546,535546,535546,535546,2796538]),(8388601,d 2 [442361,175097,175097,175097,175097,175097,175097,175097,175097,2796537]),(8388595,d 2 [1398771,1011,1011,1011,1011,1011,1011,1011,1011,2796531]),(8388587,d 2 [3589867,2261739,2261739,2261739,2261739,2261739,2261739,2261739,2261739,2796523]),(8388539,d 2 [3787195,2656699,2656699,2656699,2656699,2656699,2656699,2656699,2656699,2796475]),(8388347,d 2 [4816587,535243,535243,535243,535243,535243,535243,535243,535243,2796283]),(8388091,d 2 [4635963,174395,174395,174395,174395,174395,174395,174395,174395,2796027]),(8387579,d 2 [5731131,140091,140091,140091,140091,140091,140091,140091,140091,2796539])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb5 (i : Fin 8) : problem.run 10 (sb5 i) = false := by
  fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 10 := ⟨sb5 i,hb5 i⟩
def sb6 : Fin 8 → Nat × List (Nat × Nat) := ![(8386555,d 2 [7058371,2794435,2794435,2794435,2794435,2794435,2794435,2794435,2794435,2794491]),(8384507,d 2 [6254347,666379,666379,666379,666379,666379,666379,666379,666379,2796539]),(8380411,d 2 [7315203,2788099,2788099,2788099,2788099,2788099,2788099,2788099,2788099,2788347]),(8372219,d 2 [8197625,2621945,2621945,2621945,2621945,2621945,2621945,2621945,2621945,2796539]),(8355835,d 2 [8268530,2763506,2763506,2763506,2763506,2763506,2763506,2763506,2763506,2763771]),(8323067,d 2 [8158665,2632137,2632137,2632137,2632137,2632137,2632137,2632137,2632137,2796539]),(8257531,d 2 [8175154,2665010,2665010,2665010,2665010,2665010,2665010,2665010,2665010,2665467]),(8126459,d 2 [7599674,2269754,2269754,2269754,2269754,2269754,2269754,2269754,2269754,2796539])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb6 (i : Fin 8) : problem.run 10 (sb6 i) = false := by
  fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 10 := ⟨sb6 i,hb6 i⟩
def sb7 : Fin 8 → Nat × List (Nat × Nat) := ![(7864315,d 2 [7600577,2271681,2271681,2271681,2271681,2271681,2271681,2271681,2271681,2272251]),(7340027,d 2 [7329016,2785528,2785528,2785528,2785528,2785528,2785528,2785528,2785528,2796539]),(6291451,d 2 [6285552,698608,698608,698608,698608,698608,698608,698608,698608,699387]),(4194299,d 2 [4194048,2796288,2796288,2796288,2796288,2796288,2796288,2796288,2796288,2796539]),(8388598,d 2 [622582,88054,88054,88054,88054,88054,88054,88054,88054,1398774]),(8388597,d 2 [442357,268277,268277,268277,268277,268277,268277,268277,268277,1398773]),(8388595,d 2 [2796531,1011,1011,1011,1011,1011,1011,1011,1011,1398771]),(8388583,d 2 [3589863,1328871,1328871,1328871,1328871,1328871,1328871,1328871,1328871,1398759])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb7 (i : Fin 8) : problem.run 10 (sb7 i) = false := by
  fin_cases i <;> decide +kernel
def b7 (i : Fin 8) : problem.Cert 10 := ⟨sb7 i,hb7 i⟩
def sb8 : Fin 8 → Nat × List (Nat × Nat) := ![(8388535,d 2 [3787191,1130935,1130935,1130935,1130935,1130935,1130935,1130935,1130935,1398711]),(8388343,d 2 [4816583,87751,87751,87751,87751,87751,87751,87751,87751,1398519]),(8388087,d 2 [4635959,267575,267575,267575,267575,267575,267575,267575,267575,1398263]),(8387575,d 2 [5731123,1397555,1397555,1397555,1397555,1397555,1397555,1397555,1397555,1397751]),(8386551,d 2 [7058375,70599,70599,70599,70599,70599,70599,70599,70599,1398775]),(8384503,d 2 [6254339,1394435,1394435,1394435,1394435,1394435,1394435,1394435,1394435,1394679]),(8380407,d 2 [7315207,333575,333575,333575,333575,333575,333575,333575,333575,1398775]),(8372215,d 2 [8197617,1381873,1381873,1381873,1381873,1381873,1381873,1381873,1381873,1382391])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb8 (i : Fin 8) : problem.run 10 (sb8 i) = false := by
  fin_cases i <;> decide +kernel
def b8 (i : Fin 8) : problem.Cert 10 := ⟨sb8 i,hb8 i⟩
def sb9 : Fin 8 → Nat × List (Nat × Nat) := ![(8355831,d 2 [8268534,1311478,1311478,1311478,1311478,1311478,1311478,1311478,1311478,1398775]),(8323063,d 2 [8158657,1332673,1332673,1332673,1332673,1332673,1332673,1332673,1332673,1333239]),(8257527,d 2 [8175158,1316406,1316406,1316406,1316406,1316406,1316406,1316406,1316406,1398775]),(8126455,d 2 [7599666,1136178,1136178,1136178,1136178,1136178,1136178,1136178,1136178,1136631]),(7864311,d 2 [7600581,1135045,1135045,1135045,1135045,1135045,1135045,1135045,1135045,1398775]),(7340023,d 2 [7329008,349424,349424,349424,349424,349424,349424,349424,349424,350199]),(6291447,d 2 [6285556,1392884,1392884,1392884,1392884,1392884,1392884,1392884,1392884,1398775]),(4194295,d 2 [4194048,1398528,1398528,1398528,1398528,1398528,1398528,1398528,1398528,1398775])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb9 (i : Fin 8) : problem.run 10 (sb9 i) = false := by
  fin_cases i <;> decide +kernel
def b9 (i : Fin 8) : problem.Cert 10 := ⟨sb9 i,hb9 i⟩
def sb10 : Fin 8 → Nat × List (Nat × Nat) := ![(8388590,d 2 [622574,18158,18158,18158,18158,18158,18158,18158,18158,3589870]),(8388589,d 2 [442349,427757,427757,427757,427757,427757,427757,427757,427757,3589869]),(8388587,d 2 [2796523,2261739,2261739,2261739,2261739,2261739,2261739,2261739,2261739,3589867]),(8388583,d 2 [1398759,1328871,1328871,1328871,1328871,1328871,1328871,1328871,1328871,3589863]),(8388559,d 2 [3589839,3589839,3589839,3589839,3589839,3589839,3589839,3589839,3589839,3589839]),(8388527,d 2 [3787183,3195055,3195055,3195055,3195055,3195055,3195055,3195055,3195055,3589807]),(8388335,d 2 [4816591,18127,18127,18127,18127,18127,18127,18127,18127,3589871]),(8388079,d 2 [4635951,427055,427055,427055,427055,427055,427055,427055,427055,3589359])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb10 (i : Fin 8) : problem.run 10 (sb10 i) = false := by
  fin_cases i <;> decide +kernel
def b10 (i : Fin 8) : problem.Cert 10 := ⟨sb10 i,hb10 i⟩
def sb11 : Fin 8 → Nat × List (Nat × Nat) := ![(8387567,d 2 [5731115,1458731,1458731,1458731,1458731,1458731,1458731,1458731,1458731,3588847]),(8386543,d 2 [7058375,2261703,2261703,2261703,2261703,2261703,2261703,2261703,2261703,3589871]),(8384495,d 2 [6254347,1459723,1459723,1459723,1459723,1459723,1459723,1459723,1459723,3589871]),(8380399,d 2 [7315207,2524679,2524679,2524679,2524679,2524679,2524679,2524679,2524679,3589871]),(8372207,d 2 [8197609,3409129,3409129,3409129,3409129,3409129,3409129,3409129,3409129,3573487]),(8355823,d 2 [8268518,3539686,3539686,3539686,3539686,3539686,3539686,3539686,3539686,3557103]),(8323055,d 2 [8158665,3425481,3425481,3425481,3425481,3425481,3425481,3425481,3425481,3589871]),(8257519,d 2 [8175142,3442214,3442214,3442214,3442214,3442214,3442214,3442214,3442214,3458799])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb11 (i : Fin 8) : problem.run 10 (sb11 i) = false := by
  fin_cases i <;> decide +kernel
def b11 (i : Fin 8) : problem.Cert 10 := ⟨sb11 i,hb11 i⟩
def sb12 : Fin 8 → Nat × List (Nat × Nat) := ![(8126447,d 2 [7599658,3327530,3327530,3327530,3327530,3327530,3327530,3327530,3327530,3327727]),(7864303,d 2 [7600581,3326149,3326149,3326149,3326149,3326149,3326149,3326149,3326149,3589871]),(7340015,d 2 [7329000,2540776,2540776,2540776,2540776,2540776,2540776,2540776,2540776,2541295]),(6291439,d 2 [6285540,1491172,1491172,1491172,1491172,1491172,1491172,1491172,1491172,1492719]),(4194287,d 2 [4194048,3589632,3589632,3589632,3589632,3589632,3589632,3589632,3589632,3589871]),(8388542,d 2 [622526,608702,608702,608702,608702,608702,608702,608702,608702,3787198]),(8388541,d 2 [442301,35261,35261,35261,35261,35261,35261,35261,35261,3787197]),(8388539,d 2 [2796475,2656699,2656699,2656699,2656699,2656699,2656699,2656699,2656699,3787195])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb12 (i : Fin 8) : problem.run 10 (sb12 i) = false := by
  fin_cases i <;> decide +kernel
def b12 (i : Fin 8) : problem.Cert 10 := ⟨sb12 i,hb12 i⟩
def sb13 : Fin 8 → Nat × List (Nat × Nat) := ![(8388535,d 2 [1398711,1130935,1130935,1130935,1130935,1130935,1130935,1130935,1130935,3787191]),(8388527,d 2 [3589807,3195055,3195055,3195055,3195055,3195055,3195055,3195055,3195055,3787183]),(8388415,d 2 [3787071,3787071,3787071,3787071,3787071,3787071,3787071,3787071,3787071,3787071]),(8388287,d 2 [4816527,608399,608399,608399,608399,608399,608399,608399,608399,3786943]),(8388031,d 2 [4635967,35135,35135,35135,35135,35135,35135,35135,35135,3787199]),(8387519,d 2 [5731131,1130811,1130811,1130811,1130811,1130811,1130811,1130811,1130811,3787199]),(8386495,d 2 [7058311,2720135,2720135,2720135,2720135,2720135,2720135,2720135,2720135,3785151]),(8384447,d 2 [6254347,1657099,1657099,1657099,1657099,1657099,1657099,1657099,1657099,3787199])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb13 (i : Fin 8) : problem.run 10 (sb13 i) = false := by
  fin_cases i <;> decide +kernel
def b13 (i : Fin 8) : problem.Cert 10 := ⟨sb13 i,hb13 i⟩
def sb14 : Fin 8 → Nat × List (Nat × Nat) := ![(8380351,d 2 [7315207,2722055,2722055,2722055,2722055,2722055,2722055,2722055,2722055,3787199]),(8372159,d 2 [8197561,3735993,3735993,3735993,3735993,3735993,3735993,3735993,3735993,3770815]),(8355775,d 2 [8268470,3672246,3672246,3672246,3672246,3672246,3672246,3672246,3672246,3754431]),(8323007,d 2 [8158601,3688841,3688841,3688841,3688841,3688841,3688841,3688841,3688841,3721663]),(8257471,d 2 [8175158,3704886,3704886,3704886,3704886,3704886,3704886,3704886,3704886,3787199]),(8126399,d 2 [7599674,3260474,3260474,3260474,3260474,3260474,3260474,3260474,3260474,3787199]),(7864255,d 2 [7600517,3262853,3262853,3262853,3262853,3262853,3262853,3262853,3262853,3262911]),(7339967,d 2 [7328952,2736312,2736312,2736312,2736312,2736312,2736312,2736312,2736312,2738623])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb14 (i : Fin 8) : problem.run 10 (sb14 i) = false := by
  fin_cases i <;> decide +kernel
def b14 (i : Fin 8) : problem.Cert 10 := ⟨sb14 i,hb14 i⟩
def sb15 : Fin 8 → Nat × List (Nat × Nat) := ![(6291391,d 2 [6285492,1689780,1689780,1689780,1689780,1689780,1689780,1689780,1689780,1690047]),(4194239,d 2 [4194048,3787008,3787008,3787008,3787008,3787008,3787008,3787008,3787008,3787199]),(8388350,d 2 [622334,622286,622286,622286,622286,622286,622286,622286,622286,4816590]),(8388349,d 2 [442109,16077,16077,16077,16077,16077,16077,16077,16077,4816589]),(8388347,d 2 [2796283,535243,535243,535243,535243,535243,535243,535243,535243,4816587]),(8388343,d 2 [1398519,87751,87751,87751,87751,87751,87751,87751,87751,4816583]),(8388335,d 2 [3589871,18127,18127,18127,18127,18127,18127,18127,18127,4816591]),(8388287,d 2 [3786943,608399,608399,608399,608399,608399,608399,608399,608399,4816527])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb15 (i : Fin 8) : problem.run 10 (sb15 i) = false := by
  fin_cases i <;> decide +kernel
def b15 (i : Fin 8) : problem.Cert 10 := ⟨sb15 i,hb15 i⟩
def sb16 : Fin 8 → Nat × List (Nat × Nat) := ![(8387839,d 2 [4635711,4209679,4209679,4209679,4209679,4209679,4209679,4209679,4209679,4816079]),(8387327,d 2 [5730875,4289035,4289035,4289035,4289035,4289035,4289035,4289035,4289035,4815567]),(8386303,d 2 [7058119,4797127,4797127,4797127,4797127,4797127,4797127,4797127,4797127,4814543]),(8384255,d 2 [6254091,4812299,4812299,4812299,4812299,4812299,4812299,4812299,4812299,4812495]),(8380159,d 2 [7314951,4791815,4791815,4791815,4791815,4791815,4791815,4791815,4791815,4808399]),(8371967,d 2 [8197369,4789449,4789449,4789449,4789449,4789449,4789449,4789449,4789449,4800207]),(8355583,d 2 [8268534,4729542,4729542,4729542,4729542,4729542,4729542,4729542,4729542,4816591]),(8322815,d 2 [8158409,4750537,4750537,4750537,4750537,4750537,4750537,4750537,4750537,4751055])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb16 (i : Fin 8) : problem.run 10 (sb16 i) = false := by
  fin_cases i <;> decide +kernel
def b16 (i : Fin 8) : problem.Cert 10 := ⟨sb16 i,hb16 i⟩
def sb17 : Fin 8 → Nat × List (Nat × Nat) := ![(8257279,d 2 [8175158,4734470,4734470,4734470,4734470,4734470,4734470,4734470,4734470,4816591]),(8126207,d 2 [7599674,4290058,4290058,4290058,4290058,4290058,4290058,4290058,4290058,4816591]),(7864063,d 2 [7600325,4290757,4290757,4290757,4290757,4290757,4290757,4290757,4290757,4292303]),(7339775,d 2 [7329016,4805832,4805832,4805832,4805832,4805832,4805832,4805832,4805832,4816591]),(6291199,d 2 [6285556,4810948,4810948,4810948,4810948,4810948,4810948,4810948,4810948,4816591]),(4194047,d 2 [4193792,622080,622080,622080,622080,622080,622080,622080,622080,622287]),(8388094,d 2 [622078,15678,15678,15678,15678,15678,15678,15678,15678,4635966]),(8388093,d 2 [441853,441661,441661,441661,441661,441661,441661,441661,441661,4635965])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb17 (i : Fin 8) : problem.run 10 (sb17 i) = false := by
  fin_cases i <;> decide +kernel
def b17 (i : Fin 8) : problem.Cert 10 := ⟨sb17 i,hb17 i⟩
def sb18 : Fin 8 → Nat × List (Nat × Nat) := ![(8388091,d 2 [2796027,174395,174395,174395,174395,174395,174395,174395,174395,4635963]),(8388087,d 2 [1398263,267575,267575,267575,267575,267575,267575,267575,267575,4635959]),(8388079,d 2 [3589359,427055,427055,427055,427055,427055,427055,427055,427055,4635951]),(8388031,d 2 [3787199,35135,35135,35135,35135,35135,35135,35135,35135,4635967]),(8387839,d 2 [4816079,4209679,4209679,4209679,4209679,4209679,4209679,4209679,4209679,4635711]),(8387071,d 2 [5730619,4600123,4600123,4600123,4600123,4600123,4600123,4600123,4600123,4634943]),(8386047,d 2 [7057863,4370695,4370695,4370695,4370695,4370695,4370695,4370695,4370695,4633919]),(8383999,d 2 [6253835,4599051,4599051,4599051,4599051,4599051,4599051,4599051,4599051,4631871])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb18 (i : Fin 8) : problem.run 10 (sb18 i) = false := by
  fin_cases i <;> decide +kernel
def b18 (i : Fin 8) : problem.Cert 10 := ⟨sb18 i,hb18 i⟩
def sb19 : Fin 8 → Nat × List (Nat × Nat) := ![(8379903,d 2 [7314695,4627719,4627719,4627719,4627719,4627719,4627719,4627719,4627719,4627775]),(8371711,d 2 [8197625,4461881,4461881,4461881,4461881,4461881,4461881,4461881,4461881,4635967]),(8355327,d 2 [8268022,4597814,4597814,4597814,4597814,4597814,4597814,4597814,4597814,4603199]),(8322559,d 2 [8158665,4472073,4472073,4472073,4472073,4472073,4472073,4472073,4472073,4635967]),(8257023,d 2 [8174646,4504630,4504630,4504630,4504630,4504630,4504630,4504630,4504630,4504895]),(8125951,d 2 [7599162,4371514,4371514,4371514,4371514,4371514,4371514,4371514,4371514,4373823]),(7863807,d 2 [7600581,4372741,4372741,4372741,4372741,4372741,4372741,4372741,4372741,4635967]),(7339519,d 2 [7329016,4625464,4625464,4625464,4625464,4625464,4625464,4625464,4625464,4635967])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb19 (i : Fin 8) : problem.run 10 (sb19 i) = false := by
  fin_cases i <;> decide +kernel
def b19 (i : Fin 8) : problem.Cert 10 := ⟨sb19 i,hb19 i⟩
def sb20 : Fin 8 → Nat × List (Nat × Nat) := ![(6290943,d 2 [6285556,4630580,4630580,4630580,4630580,4630580,4630580,4630580,4630580,4635967]),(4193791,d 2 [4193536,441600,441600,441600,441600,441600,441600,441600,441600,441663]),(8387582,d 2 [621566,95034,95034,95034,95034,95034,95034,95034,95034,5731130]),(8387581,d 2 [441341,406329,406329,406329,406329,406329,406329,406329,406329,5731129]),(8387579,d 2 [2796539,140091,140091,140091,140091,140091,140091,140091,140091,5731131]),(8387575,d 2 [1397751,1397555,1397555,1397555,1397555,1397555,1397555,1397555,1397555,5731123]),(8387567,d 2 [3588847,1458731,1458731,1458731,1458731,1458731,1458731,1458731,1458731,5731115]),(8387519,d 2 [3787199,1130811,1130811,1130811,1130811,1130811,1130811,1130811,1130811,5731131])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb20 (i : Fin 8) : problem.run 10 (sb20 i) = false := by
  fin_cases i <;> decide +kernel
def b20 (i : Fin 8) : problem.Cert 10 := ⟨sb20 i,hb20 i⟩
def sb21 : Fin 8 → Nat × List (Nat × Nat) := ![(8387327,d 2 [4815567,4289035,4289035,4289035,4289035,4289035,4289035,4289035,4289035,5730875]),(8387071,d 2 [4634943,4600123,4600123,4600123,4600123,4600123,4600123,4600123,4600123,5730619]),(8385535,d 2 [7058375,4403971,4403971,4403971,4403971,4403971,4403971,4403971,4403971,5731131]),(8383487,d 2 [6253323,5726987,5726987,5726987,5726987,5726987,5726987,5726987,5726987,5727035]),(8379391,d 2 [7314183,4657923,4657923,4657923,4657923,4657923,4657923,4657923,4657923,5722939]),(8371199,d 2 [8196601,5574969,5574969,5574969,5574969,5574969,5574969,5574969,5574969,5714747]),(8354815,d 2 [8268534,5644850,5644850,5644850,5644850,5644850,5644850,5644850,5644850,5731131]),(8322047,d 2 [8157641,5533961,5533961,5533961,5533961,5533961,5533961,5533961,5533961,5665595])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb21 (i : Fin 8) : problem.run 10 (sb21 i) = false := by
  fin_cases i <;> decide +kernel
def b21 (i : Fin 8) : problem.Cert 10 := ⟨sb21 i,hb21 i⟩
def sb22 : Fin 8 → Nat × List (Nat × Nat) := ![(8256511,d 2 [8174134,5517874,5517874,5517874,5517874,5517874,5517874,5517874,5517874,5600059]),(8125439,d 2 [7598650,5468730,5468730,5468730,5468730,5468730,5468730,5468730,5468730,5468987]),(7863295,d 2 [7600581,5468417,5468417,5468417,5468417,5468417,5468417,5468417,5468417,5731131]),(7339007,d 2 [7327992,4673592,4673592,4673592,4673592,4673592,4673592,4673592,4673592,4682555]),(6290431,d 2 [6285556,5726256,5726256,5726256,5726256,5726256,5726256,5726256,5726256,5731131]),(4193279,d 2 [4193024,1536768,1536768,1536768,1536768,1536768,1536768,1536768,1536768,1536827]),(8386558,d 2 [620542,603078,603078,603078,603078,603078,603078,603078,603078,7058374]),(8386557,d 2 [440317,177093,177093,177093,177093,177093,177093,177093,177093,7058373])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb22 (i : Fin 8) : problem.run 10 (sb22 i) = false := by
  fin_cases i <;> decide +kernel
def b22 (i : Fin 8) : problem.Cert 10 := ⟨sb22 i,hb22 i⟩
def sb23 : Fin 8 → Nat × List (Nat × Nat) := ![(8386555,d 2 [2794491,2794435,2794435,2794435,2794435,2794435,2794435,2794435,2794435,7058371]),(8386551,d 2 [1398775,70599,70599,70599,70599,70599,70599,70599,70599,7058375]),(8386543,d 2 [3589871,2261703,2261703,2261703,2261703,2261703,2261703,2261703,2261703,7058375]),(8386495,d 2 [3785151,2720135,2720135,2720135,2720135,2720135,2720135,2720135,2720135,7058311]),(8386303,d 2 [4814543,4797127,4797127,4797127,4797127,4797127,4797127,4797127,4797127,7058119]),(8386047,d 2 [4633919,4370695,4370695,4370695,4370695,4370695,4370695,4370695,4370695,7057863]),(8385535,d 2 [5731131,4403971,4403971,4403971,4403971,4403971,4403971,4403971,4403971,7058375]),(8382463,d 2 [6252299,4924163,4924163,4924163,4924163,4924163,4924163,4924163,4924163,7054279])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb23 (i : Fin 8) : problem.run 10 (sb23 i) = false := by
  fin_cases i <;> decide +kernel
def b23 (i : Fin 8) : problem.Cert 10 := ⟨sb23 i,hb23 i⟩
def sb24 : Fin 8 → Nat × List (Nat × Nat) := ![(8378367,d 2 [7313159,7049991,7049991,7049991,7049991,7049991,7049991,7049991,7049991,7050183]),(8370175,d 2 [8197625,6885825,6885825,6885825,6885825,6885825,6885825,6885825,6885825,7058375]),(8353791,d 2 [8266486,6955718,6955718,6955718,6955718,6955718,6955718,6955718,6955718,7025607]),(8321023,d 2 [8156617,6828481,6828481,6828481,6828481,6828481,6828481,6828481,6828481,6992839]),(8255487,d 2 [8173110,6861318,6861318,6861318,6861318,6861318,6861318,6861318,6861318,6927303]),(8124415,d 2 [7599674,6533634,6533634,6533634,6533634,6533634,6533634,6533634,6533634,7058375]),(7862271,d 2 [7598533,6533573,6533573,6533573,6533573,6533573,6533573,6533573,6533573,6534087]),(7337983,d 2 [7329016,7049408,7049408,7049408,7049408,7049408,7049408,7049408,7049408,7058375])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb24 (i : Fin 8) : problem.run 10 (sb24 i) = false := by
  fin_cases i <;> decide +kernel
def b24 (i : Fin 8) : problem.Cert 10 := ⟨sb24 i,hb24 i⟩
def sb25 : Fin 8 → Nat × List (Nat × Nat) := ![(6289407,d 2 [6283508,4956356,4956356,4956356,4956356,4956356,4956356,4956356,4956356,4961223]),(4192255,d 2 [4192000,2863872,2863872,2863872,2863872,2863872,2863872,2863872,2863872,2864071]),(8384510,d 2 [618494,618250,618250,618250,618250,618250,618250,618250,618250,6254346]),(8384509,d 2 [438269,405257,405257,405257,405257,405257,405257,405257,405257,6254345]),(8384507,d 2 [2796539,666379,666379,666379,666379,666379,666379,666379,666379,6254347]),(8384503,d 2 [1394679,1394435,1394435,1394435,1394435,1394435,1394435,1394435,1394435,6254339]),(8384495,d 2 [3589871,1459723,1459723,1459723,1459723,1459723,1459723,1459723,1459723,6254347]),(8384447,d 2 [3787199,1657099,1657099,1657099,1657099,1657099,1657099,1657099,1657099,6254347])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb25 (i : Fin 8) : problem.run 10 (sb25 i) = false := by
  fin_cases i <;> decide +kernel
def b25 (i : Fin 8) : problem.Cert 10 := ⟨sb25 i,hb25 i⟩
def sb26 : Fin 8 → Nat × List (Nat × Nat) := ![(8384255,d 2 [4812495,4812299,4812299,4812299,4812299,4812299,4812299,4812299,4812299,6254091]),(8383999,d 2 [4631871,4599051,4599051,4599051,4599051,4599051,4599051,4599051,4599051,6253835]),(8383487,d 2 [5727035,5726987,5726987,5726987,5726987,5726987,5726987,5726987,5726987,6253323]),(8382463,d 2 [7054279,4924163,4924163,4924163,4924163,4924163,4924163,4924163,4924163,6252299]),(8376319,d 2 [7311111,5181187,5181187,5181187,5181187,5181187,5181187,5181187,5181187,6246155]),(8368127,d 2 [8193529,6096137,6096137,6096137,6096137,6096137,6096137,6096137,6096137,6237963]),(8351743,d 2 [8268534,6171138,6171138,6171138,6171138,6171138,6171138,6171138,6171138,6254347]),(8318975,d 2 [8154569,6057225,6057225,6057225,6057225,6057225,6057225,6057225,6057225,6188811])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb26 (i : Fin 8) : problem.run 10 (sb26 i) = false := by
  fin_cases i <;> decide +kernel
def b26 (i : Fin 8) : problem.Cert 10 := ⟨sb26 i,hb26 i⟩
def sb27 : Fin 8 → Nat × List (Nat × Nat) := ![(8253439,d 2 [8171062,6041090,6041090,6041090,6041090,6041090,6041090,6041090,6041090,6123275]),(8122367,d 2 [7595578,5465610,5465610,5465610,5465610,5465610,5465610,5465610,5465610,5992203]),(7860223,d 2 [7596485,5466369,5466369,5466369,5466369,5466369,5466369,5466369,5466369,5730059]),(7335935,d 2 [7324920,5194760,5194760,5194760,5194760,5194760,5194760,5194760,5194760,5205771]),(6287359,d 2 [6285556,6252544,6252544,6252544,6252544,6252544,6252544,6252544,6252544,6254347]),(4190207,d 2 [4189952,2060032,2060032,2060032,2060032,2060032,2060032,2060032,2060032,2060043]),(8380414,d 2 [614398,597766,597766,597766,597766,597766,597766,597766,597766,7315206]),(8380413,d 2 [434173,433925,433925,433925,433925,433925,433925,433925,433925,7315205])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb27 (i : Fin 8) : problem.run 10 (sb27 i) = false := by
  fin_cases i <;> decide +kernel
def b27 (i : Fin 8) : problem.Cert 10 := ⟨sb27 i,hb27 i⟩
def sb28 : Fin 8 → Nat × List (Nat × Nat) := ![(8380411,d 2 [2788347,2788099,2788099,2788099,2788099,2788099,2788099,2788099,2788099,7315203]),(8380407,d 2 [1398775,333575,333575,333575,333575,333575,333575,333575,333575,7315207]),(8380399,d 2 [3589871,2524679,2524679,2524679,2524679,2524679,2524679,2524679,2524679,7315207]),(8380351,d 2 [3787199,2722055,2722055,2722055,2722055,2722055,2722055,2722055,2722055,7315207]),(8380159,d 2 [4808399,4791815,4791815,4791815,4791815,4791815,4791815,4791815,4791815,7314951]),(8379903,d 2 [4627775,4627719,4627719,4627719,4627719,4627719,4627719,4627719,4627719,7314695]),(8379391,d 2 [5722939,4657923,4657923,4657923,4657923,4657923,4657923,4657923,4657923,7314183]),(8378367,d 2 [7050183,7049991,7049991,7049991,7049991,7049991,7049991,7049991,7049991,7313159])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb28 (i : Fin 8) : problem.run 10 (sb28 i) = false := by
  fin_cases i <;> decide +kernel
def b28 (i : Fin 8) : problem.Cert 10 := ⟨sb28 i,hb28 i⟩
def sb29 : Fin 8 → Nat × List (Nat × Nat) := ![(8376319,d 2 [6246155,5181187,5181187,5181187,5181187,5181187,5181187,5181187,5181187,7311111]),(8364031,d 2 [8197625,7148801,7148801,7148801,7148801,7148801,7148801,7148801,7148801,7315207]),(8347647,d 2 [8260342,7211526,7211526,7211526,7211526,7211526,7211526,7211526,7211526,7282439]),(8314879,d 2 [8150473,7085313,7085313,7085313,7085313,7085313,7085313,7085313,7085313,7249671]),(8249343,d 2 [8166966,7118342,7118342,7118342,7118342,7118342,7118342,7118342,7118342,7184135]),(8118271,d 2 [7591482,6526466,6526466,6526466,6526466,6526466,6526466,6526466,6526466,7053063]),(7856127,d 2 [7592389,6527237,6527237,6527237,6527237,6527237,6527237,6527237,6527237,6790919]),(7331839,d 2 [7329016,7312384,7312384,7312384,7312384,7312384,7312384,7312384,7312384,7315207])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb29 (i : Fin 8) : problem.run 10 (sb29 i) = false := by
  fin_cases i <;> decide +kernel
def b29 (i : Fin 8) : problem.Cert 10 := ⟨sb29 i,hb29 i⟩
def sb30 : Fin 8 → Nat × List (Nat × Nat) := ![(6283263,d 2 [6277364,5212164,5212164,5212164,5212164,5212164,5212164,5212164,5212164,5218055]),(4186111,d 2 [4185856,3120896,3120896,3120896,3120896,3120896,3120896,3120896,3120896,3120903]),(8372222,d 2 [606206,595448,595448,595448,595448,595448,595448,595448,595448,8197624]),(8372221,d 2 [442365,267769,267769,267769,267769,267769,267769,267769,267769,8197625]),(8372219,d 2 [2796539,2621945,2621945,2621945,2621945,2621945,2621945,2621945,2621945,8197625]),(8372215,d 2 [1382391,1381873,1381873,1381873,1381873,1381873,1381873,1381873,1381873,8197617]),(8372207,d 2 [3573487,3409129,3409129,3409129,3409129,3409129,3409129,3409129,3409129,8197609]),(8372159,d 2 [3770815,3735993,3735993,3735993,3735993,3735993,3735993,3735993,3735993,8197561])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb30 (i : Fin 8) : problem.run 10 (sb30 i) = false := by
  fin_cases i <;> decide +kernel
def b30 (i : Fin 8) : problem.Cert 10 := ⟨sb30 i,hb30 i⟩
def sb31 : Fin 8 → Nat × List (Nat × Nat) := ![(8371967,d 2 [4800207,4789449,4789449,4789449,4789449,4789449,4789449,4789449,4789449,8197369]),(8371711,d 2 [4635967,4461881,4461881,4461881,4461881,4461881,4461881,4461881,4461881,8197625]),(8371199,d 2 [5714747,5574969,5574969,5574969,5574969,5574969,5574969,5574969,5574969,8196601]),(8370175,d 2 [7058375,6885825,6885825,6885825,6885825,6885825,6885825,6885825,6885825,8197625]),(8368127,d 2 [6237963,6096137,6096137,6096137,6096137,6096137,6096137,6096137,6096137,8193529]),(8364031,d 2 [7315207,7148801,7148801,7148801,7148801,7148801,7148801,7148801,7148801,8197625]),(8339455,d 2 [8268534,8126704,8126704,8126704,8126704,8126704,8126704,8126704,8126704,8197625]),(8306687,d 2 [8142281,8132041,8132041,8132041,8132041,8132041,8132041,8132041,8132041,8132089])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb31 (i : Fin 8) : problem.run 10 (sb31 i) = false := by
  fin_cases i <;> decide +kernel
def b31 (i : Fin 8) : problem.Cert 10 := ⟨sb31 i,hb31 i⟩
def sb32 : Fin 8 → Nat × List (Nat × Nat) := ![(8241151,d 2 [8175158,8131632,8131632,8131632,8131632,8131632,8131632,8131632,8131632,8197625]),(8110079,d 2 [7583290,7410744,7410744,7410744,7410744,7410744,7410744,7410744,7410744,7935481]),(7847935,d 2 [7584197,7410113,7410113,7410113,7410113,7410113,7410113,7410113,7410113,7673337]),(7323647,d 2 [7312632,7148792,7148792,7148792,7148792,7148792,7148792,7148792,7148792,7149049]),(6275071,d 2 [6269172,6095088,6095088,6095088,6095088,6095088,6095088,6095088,6095088,6100473]),(4177919,d 2 [4177664,4003072,4003072,4003072,4003072,4003072,4003072,4003072,4003072,4003321]),(8355838,d 2 [622590,535286,535286,535286,535286,535286,535286,535286,535286,8268534]),(8355837,d 2 [409597,404212,404212,404212,404212,404212,404212,404212,404212,8268532])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb32 (i : Fin 8) : problem.run 10 (sb32 i) = false := by
  fin_cases i <;> decide +kernel
def b32 (i : Fin 8) : problem.Cert 10 := ⟨sb32 i,hb32 i⟩
def sb33 : Fin 8 → Nat × List (Nat × Nat) := ![(8355835,d 2 [2763771,2763506,2763506,2763506,2763506,2763506,2763506,2763506,2763506,8268530]),(8355831,d 2 [1398775,1311478,1311478,1311478,1311478,1311478,1311478,1311478,1311478,8268534]),(8355823,d 2 [3557103,3539686,3539686,3539686,3539686,3539686,3539686,3539686,3539686,8268518]),(8355775,d 2 [3754431,3672246,3672246,3672246,3672246,3672246,3672246,3672246,3672246,8268470]),(8355583,d 2 [4816591,4729542,4729542,4729542,4729542,4729542,4729542,4729542,4729542,8268534]),(8355327,d 2 [4603199,4597814,4597814,4597814,4597814,4597814,4597814,4597814,4597814,8268022]),(8354815,d 2 [5731131,5644850,5644850,5644850,5644850,5644850,5644850,5644850,5644850,8268534]),(8353791,d 2 [7025607,6955718,6955718,6955718,6955718,6955718,6955718,6955718,6955718,8266486])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb33 (i : Fin 8) : problem.run 10 (sb33 i) = false := by
  fin_cases i <;> decide +kernel
def b33 (i : Fin 8) : problem.Cert 10 := ⟨sb33 i,hb33 i⟩
def sb34 : Fin 8 → Nat × List (Nat × Nat) := ![(8351743,d 2 [6254347,6171138,6171138,6171138,6171138,6171138,6171138,6171138,6171138,8268534]),(8347647,d 2 [7282439,7211526,7211526,7211526,7211526,7211526,7211526,7211526,7211526,8260342]),(8339455,d 2 [8197625,8126704,8126704,8126704,8126704,8126704,8126704,8126704,8126704,8268534]),(8290303,d 2 [8158665,8136896,8136896,8136896,8136896,8136896,8136896,8136896,8136896,8268534]),(8224767,d 2 [8142390,8137270,8137270,8137270,8137270,8137270,8137270,8137270,8137270,8137462]),(8093695,d 2 [7566906,7479858,7479858,7479858,7479858,7479858,7479858,7479858,7479858,8006390]),(7831551,d 2 [7567813,7481540,7481540,7481540,7481540,7481540,7481540,7481540,7481540,7744246]),(7307263,d 2 [7296248,7209200,7209200,7209200,7209200,7209200,7209200,7209200,7209200,7219958])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb34 (i : Fin 8) : problem.run 10 (sb34 i) = false := by
  fin_cases i <;> decide +kernel
def b34 (i : Fin 8) : problem.Cert 10 := ⟨sb34 i,hb34 i⟩
def sb35 : Fin 8 → Nat × List (Nat × Nat) := ![(6258687,d 2 [6252788,6170868,6170868,6170868,6170868,6170868,6170868,6170868,6170868,6171382]),(4161535,d 2 [4161280,4073984,4073984,4073984,4073984,4073984,4073984,4073984,4073984,4074230]),(8323070,d 2 [557054,556488,556488,556488,556488,556488,556488,556488,556488,8158664]),(8323069,d 2 [442365,277961,277961,277961,277961,277961,277961,277961,277961,8158665]),(8323067,d 2 [2796539,2632137,2632137,2632137,2632137,2632137,2632137,2632137,2632137,8158665]),(8323063,d 2 [1333239,1332673,1332673,1332673,1332673,1332673,1332673,1332673,1332673,8158657]),(8323055,d 2 [3589871,3425481,3425481,3425481,3425481,3425481,3425481,3425481,3425481,8158665]),(8323007,d 2 [3721663,3688841,3688841,3688841,3688841,3688841,3688841,3688841,3688841,8158601])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb35 (i : Fin 8) : problem.run 10 (sb35 i) = false := by
  fin_cases i <;> decide +kernel
def b35 (i : Fin 8) : problem.Cert 10 := ⟨sb35 i,hb35 i⟩
def sb36 : Fin 8 → Nat × List (Nat × Nat) := ![(8322815,d 2 [4751055,4750537,4750537,4750537,4750537,4750537,4750537,4750537,4750537,8158409]),(8322559,d 2 [4635967,4472073,4472073,4472073,4472073,4472073,4472073,4472073,4472073,8158665]),(8322047,d 2 [5665595,5533961,5533961,5533961,5533961,5533961,5533961,5533961,5533961,8157641]),(8321023,d 2 [6992839,6828481,6828481,6828481,6828481,6828481,6828481,6828481,6828481,8156617]),(8318975,d 2 [6188811,6057225,6057225,6057225,6057225,6057225,6057225,6057225,6057225,8154569]),(8314879,d 2 [7249671,7085313,7085313,7085313,7085313,7085313,7085313,7085313,7085313,8150473]),(8306687,d 2 [8132089,8132041,8132041,8132041,8132041,8132041,8132041,8132041,8132041,8142281]),(8290303,d 2 [8268534,8136896,8136896,8136896,8136896,8136896,8136896,8136896,8136896,8158665])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb36 (i : Fin 8) : problem.run 10 (sb36 i) = false := by
  fin_cases i <;> decide +kernel
def b36 (i : Fin 8) : problem.Cert 10 := ⟨sb36 i,hb36 i⟩
def sb37 : Fin 8 → Nat × List (Nat × Nat) := ![(8191999,d 2 [8175158,8141824,8141824,8141824,8141824,8141824,8141824,8141824,8141824,8158665]),(8060927,d 2 [7534138,7369736,7369736,7369736,7369736,7369736,7369736,7369736,7369736,7896521]),(7798783,d 2 [7535045,7371201,7371201,7371201,7371201,7371201,7371201,7371201,7371201,7634377]),(7274495,d 2 [7263480,7099592,7099592,7099592,7099592,7099592,7099592,7099592,7099592,7110089]),(6225919,d 2 [6220020,6056128,6056128,6056128,6056128,6056128,6056128,6056128,6056128,6061513]),(4128767,d 2 [4128512,3964160,3964160,3964160,3964160,3964160,3964160,3964160,3964160,3964361]),(8257534,d 2 [622590,540214,540214,540214,540214,540214,540214,540214,540214,8175158]),(8257533,d 2 [311293,310836,310836,310836,310836,310836,310836,310836,310836,8175156])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb37 (i : Fin 8) : problem.run 10 (sb37 i) = false := by
  fin_cases i <;> decide +kernel
def b37 (i : Fin 8) : problem.Cert 10 := ⟨sb37 i,hb37 i⟩
def sb38 : Fin 8 → Nat × List (Nat × Nat) := ![(8257531,d 2 [2665467,2665010,2665010,2665010,2665010,2665010,2665010,2665010,2665010,8175154]),(8257527,d 2 [1398775,1316406,1316406,1316406,1316406,1316406,1316406,1316406,1316406,8175158]),(8257519,d 2 [3458799,3442214,3442214,3442214,3442214,3442214,3442214,3442214,3442214,8175142]),(8257471,d 2 [3787199,3704886,3704886,3704886,3704886,3704886,3704886,3704886,3704886,8175158]),(8257279,d 2 [4816591,4734470,4734470,4734470,4734470,4734470,4734470,4734470,4734470,8175158]),(8257023,d 2 [4504895,4504630,4504630,4504630,4504630,4504630,4504630,4504630,4504630,8174646]),(8256511,d 2 [5600059,5517874,5517874,5517874,5517874,5517874,5517874,5517874,5517874,8174134]),(8255487,d 2 [6927303,6861318,6861318,6861318,6861318,6861318,6861318,6861318,6861318,8173110])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb38 (i : Fin 8) : problem.run 10 (sb38 i) = false := by
  fin_cases i <;> decide +kernel
def b38 (i : Fin 8) : problem.Cert 10 := ⟨sb38 i,hb38 i⟩
def sb39 : Fin 8 → Nat × List (Nat × Nat) := ![(8253439,d 2 [6123275,6041090,6041090,6041090,6041090,6041090,6041090,6041090,6041090,8171062]),(8249343,d 2 [7184135,7118342,7118342,7118342,7118342,7118342,7118342,7118342,7118342,8166966]),(8241151,d 2 [8197625,8131632,8131632,8131632,8131632,8131632,8131632,8131632,8131632,8175158]),(8224767,d 2 [8137462,8137270,8137270,8137270,8137270,8137270,8137270,8137270,8137270,8142390]),(8191999,d 2 [8158665,8141824,8141824,8141824,8141824,8141824,8141824,8141824,8141824,8175158]),(7995391,d 2 [7468602,7386674,7386674,7386674,7386674,7386674,7386674,7386674,7386674,7913014]),(7733247,d 2 [7469509,7387140,7387140,7387140,7387140,7387140,7387140,7387140,7387140,7650870]),(7208959,d 2 [7197944,7115824,7115824,7115824,7115824,7115824,7115824,7115824,7115824,7126582])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb39 (i : Fin 8) : problem.run 10 (sb39 i) = false := by
  fin_cases i <;> decide +kernel
def b39 (i : Fin 8) : problem.Cert 10 := ⟨sb39 i,hb39 i⟩
def sb40 : Fin 8 → Nat × List (Nat × Nat) := ![(6160383,d 2 [6154484,6072372,6072372,6072372,6072372,6072372,6072372,6072372,6072372,6078006]),(4063231,d 2 [4062976,3980800,3980800,3980800,3980800,3980800,3980800,3980800,3980800,3980854]),(8126462,d 2 [622590,95802,95802,95802,95802,95802,95802,95802,95802,7599674]),(8126461,d 2 [180221,177720,177720,177720,177720,177720,177720,177720,177720,7599672]),(8126459,d 2 [2796539,2269754,2269754,2269754,2269754,2269754,2269754,2269754,2269754,7599674]),(8126455,d 2 [1136631,1136178,1136178,1136178,1136178,1136178,1136178,1136178,1136178,7599666]),(8126447,d 2 [3327727,3327530,3327530,3327530,3327530,3327530,3327530,3327530,3327530,7599658]),(8126399,d 2 [3787199,3260474,3260474,3260474,3260474,3260474,3260474,3260474,3260474,7599674])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb40 (i : Fin 8) : problem.run 10 (sb40 i) = false := by
  fin_cases i <;> decide +kernel
def b40 (i : Fin 8) : problem.Cert 10 := ⟨sb40 i,hb40 i⟩
def sb41 : Fin 8 → Nat × List (Nat × Nat) := ![(8126207,d 2 [4816591,4290058,4290058,4290058,4290058,4290058,4290058,4290058,4290058,7599674]),(8125951,d 2 [4373823,4371514,4371514,4371514,4371514,4371514,4371514,4371514,4371514,7599162]),(8125439,d 2 [5468987,5468730,5468730,5468730,5468730,5468730,5468730,5468730,5468730,7598650]),(8124415,d 2 [7058375,6533634,6533634,6533634,6533634,6533634,6533634,6533634,6533634,7599674]),(8122367,d 2 [5992203,5465610,5465610,5465610,5465610,5465610,5465610,5465610,5465610,7595578]),(8118271,d 2 [7053063,6526466,6526466,6526466,6526466,6526466,6526466,6526466,6526466,7591482]),(8110079,d 2 [7935481,7410744,7410744,7410744,7410744,7410744,7410744,7410744,7410744,7583290]),(8093695,d 2 [8006390,7479858,7479858,7479858,7479858,7479858,7479858,7479858,7479858,7566906])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb41 (i : Fin 8) : problem.run 10 (sb41 i) = false := by
  fin_cases i <;> decide +kernel
def b41 (i : Fin 8) : problem.Cert 10 := ⟨sb41 i,hb41 i⟩
def sb42 : Fin 8 → Nat × List (Nat × Nat) := ![(8060927,d 2 [7896521,7369736,7369736,7369736,7369736,7369736,7369736,7369736,7369736,7534138]),(7995391,d 2 [7913014,7386674,7386674,7386674,7386674,7386674,7386674,7386674,7386674,7468602]),(7602175,d 2 [7600581,7598080,7598080,7598080,7598080,7598080,7598080,7598080,7598080,7599674]),(7077887,d 2 [7066872,6542392,6542392,6542392,6542392,6542392,6542392,6542392,6542392,6551098]),(6029311,d 2 [6023412,5496880,5496880,5496880,5496880,5496880,5496880,5496880,5496880,5502522]),(3932159,d 2 [3931904,3405312,3405312,3405312,3405312,3405312,3405312,3405312,3405312,3405370]),(7864318,d 2 [98302,96708,96708,96708,96708,96708,96708,96708,96708,7600580]),(7864317,d 2 [442365,178629,178629,178629,178629,178629,178629,178629,178629,7600581])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb42 (i : Fin 8) : problem.run 10 (sb42 i) = false := by
  fin_cases i <;> decide +kernel
def b42 (i : Fin 8) : problem.Cert 10 := ⟨sb42 i,hb42 i⟩
def sb43 : Fin 8 → Nat × List (Nat × Nat) := ![(7864315,d 2 [2272251,2271681,2271681,2271681,2271681,2271681,2271681,2271681,2271681,7600577]),(7864311,d 2 [1398775,1135045,1135045,1135045,1135045,1135045,1135045,1135045,1135045,7600581]),(7864303,d 2 [3589871,3326149,3326149,3326149,3326149,3326149,3326149,3326149,3326149,7600581]),(7864255,d 2 [3262911,3262853,3262853,3262853,3262853,3262853,3262853,3262853,3262853,7600517]),(7864063,d 2 [4292303,4290757,4290757,4290757,4290757,4290757,4290757,4290757,4290757,7600325]),(7863807,d 2 [4635967,4372741,4372741,4372741,4372741,4372741,4372741,4372741,4372741,7600581]),(7863295,d 2 [5731131,5468417,5468417,5468417,5468417,5468417,5468417,5468417,5468417,7600581]),(7862271,d 2 [6534087,6533573,6533573,6533573,6533573,6533573,6533573,6533573,6533573,7598533])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb43 (i : Fin 8) : problem.run 10 (sb43 i) = false := by
  fin_cases i <;> decide +kernel
def b43 (i : Fin 8) : problem.Cert 10 := ⟨sb43 i,hb43 i⟩
def sb44 : Fin 8 → Nat × List (Nat × Nat) := ![(7860223,d 2 [5730059,5466369,5466369,5466369,5466369,5466369,5466369,5466369,5466369,7596485]),(7856127,d 2 [6790919,6527237,6527237,6527237,6527237,6527237,6527237,6527237,6527237,7592389]),(7847935,d 2 [7673337,7410113,7410113,7410113,7410113,7410113,7410113,7410113,7410113,7584197]),(7831551,d 2 [7744246,7481540,7481540,7481540,7481540,7481540,7481540,7481540,7481540,7567813]),(7798783,d 2 [7634377,7371201,7371201,7371201,7371201,7371201,7371201,7371201,7371201,7535045]),(7733247,d 2 [7650870,7387140,7387140,7387140,7387140,7387140,7387140,7387140,7387140,7469509]),(7602175,d 2 [7599674,7598080,7598080,7598080,7598080,7598080,7598080,7598080,7598080,7600581]),(6815743,d 2 [6804728,6541504,6541504,6541504,6541504,6541504,6541504,6541504,6541504,6552005])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb44 (i : Fin 8) : problem.run 10 (sb44 i) = false := by
  fin_cases i <;> decide +kernel
def b44 (i : Fin 8) : problem.Cert 10 := ⟨sb44 i,hb44 i⟩
def sb45 : Fin 8 → Nat × List (Nat × Nat) := ![(5767167,d 2 [5761268,5499076,5499076,5499076,5499076,5499076,5499076,5499076,5499076,5503429]),(3670015,d 2 [3669760,3406080,3406080,3406080,3406080,3406080,3406080,3406080,3406080,3406277]),(7340030,d 2 [622590,611576,611576,611576,611576,611576,611576,611576,611576,7329016]),(7340029,d 2 [442365,431352,431352,431352,431352,431352,431352,431352,431352,7329016]),(7340027,d 2 [2796539,2785528,2785528,2785528,2785528,2785528,2785528,2785528,2785528,7329016]),(7340023,d 2 [350199,349424,349424,349424,349424,349424,349424,349424,349424,7329008]),(7340015,d 2 [2541295,2540776,2540776,2540776,2540776,2540776,2540776,2540776,2540776,7329000]),(7339967,d 2 [2738623,2736312,2736312,2736312,2736312,2736312,2736312,2736312,2736312,7328952])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb45 (i : Fin 8) : problem.run 10 (sb45 i) = false := by
  fin_cases i <;> decide +kernel
def b45 (i : Fin 8) : problem.Cert 10 := ⟨sb45 i,hb45 i⟩
def sb46 : Fin 8 → Nat × List (Nat × Nat) := ![(7339775,d 2 [4816591,4805832,4805832,4805832,4805832,4805832,4805832,4805832,4805832,7329016]),(7339519,d 2 [4635967,4625464,4625464,4625464,4625464,4625464,4625464,4625464,4625464,7329016]),(7339007,d 2 [4682555,4673592,4673592,4673592,4673592,4673592,4673592,4673592,4673592,7327992]),(7337983,d 2 [7058375,7049408,7049408,7049408,7049408,7049408,7049408,7049408,7049408,7329016]),(7335935,d 2 [5205771,5194760,5194760,5194760,5194760,5194760,5194760,5194760,5194760,7324920]),(7331839,d 2 [7315207,7312384,7312384,7312384,7312384,7312384,7312384,7312384,7312384,7329016]),(7323647,d 2 [7149049,7148792,7148792,7148792,7148792,7148792,7148792,7148792,7148792,7312632]),(7307263,d 2 [7219958,7209200,7209200,7209200,7209200,7209200,7209200,7209200,7209200,7296248])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb46 (i : Fin 8) : problem.run 10 (sb46 i) = false := by
  fin_cases i <;> decide +kernel
def b46 (i : Fin 8) : problem.Cert 10 := ⟨sb46 i,hb46 i⟩
def sb47 : Fin 8 → Nat × List (Nat × Nat) := ![(7274495,d 2 [7110089,7099592,7099592,7099592,7099592,7099592,7099592,7099592,7099592,7263480]),(7208959,d 2 [7126582,7115824,7115824,7115824,7115824,7115824,7115824,7115824,7115824,7197944]),(7077887,d 2 [6551098,6542392,6542392,6542392,6542392,6542392,6542392,6542392,6542392,7066872]),(6815743,d 2 [6552005,6541504,6541504,6541504,6541504,6541504,6541504,6541504,6541504,6804728]),(5242879,d 2 [5236980,5226736,5226736,5226736,5226736,5226736,5226736,5226736,5226736,5231864]),(3145727,d 2 [3145472,3134464,3134464,3134464,3134464,3134464,3134464,3134464,3134464,3134712]),(6291454,d 2 [622590,616692,616692,616692,616692,616692,616692,616692,616692,6285556]),(6291453,d 2 [442365,436468,436468,436468,436468,436468,436468,436468,436468,6285556])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb47 (i : Fin 8) : problem.run 10 (sb47 i) = false := by
  fin_cases i <;> decide +kernel
def b47 (i : Fin 8) : problem.Cert 10 := ⟨sb47 i,hb47 i⟩
def sb48 : Fin 8 → Nat × List (Nat × Nat) := ![(6291451,d 2 [699387,698608,698608,698608,698608,698608,698608,698608,698608,6285552]),(6291447,d 2 [1398775,1392884,1392884,1392884,1392884,1392884,1392884,1392884,1392884,6285556]),(6291439,d 2 [1492719,1491172,1491172,1491172,1491172,1491172,1491172,1491172,1491172,6285540]),(6291391,d 2 [1690047,1689780,1689780,1689780,1689780,1689780,1689780,1689780,1689780,6285492]),(6291199,d 2 [4816591,4810948,4810948,4810948,4810948,4810948,4810948,4810948,4810948,6285556]),(6290943,d 2 [4635967,4630580,4630580,4630580,4630580,4630580,4630580,4630580,4630580,6285556]),(6290431,d 2 [5731131,5726256,5726256,5726256,5726256,5726256,5726256,5726256,5726256,6285556]),(6289407,d 2 [4961223,4956356,4956356,4956356,4956356,4956356,4956356,4956356,4956356,6283508])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb48 (i : Fin 8) : problem.run 10 (sb48 i) = false := by
  fin_cases i <;> decide +kernel
def b48 (i : Fin 8) : problem.Cert 10 := ⟨sb48 i,hb48 i⟩
def sb49 : Fin 8 → Nat × List (Nat × Nat) := ![(6287359,d 2 [6254347,6252544,6252544,6252544,6252544,6252544,6252544,6252544,6252544,6285556]),(6283263,d 2 [5218055,5212164,5212164,5212164,5212164,5212164,5212164,5212164,5212164,6277364]),(6275071,d 2 [6100473,6095088,6095088,6095088,6095088,6095088,6095088,6095088,6095088,6269172]),(6258687,d 2 [6171382,6170868,6170868,6170868,6170868,6170868,6170868,6170868,6170868,6252788]),(6225919,d 2 [6061513,6056128,6056128,6056128,6056128,6056128,6056128,6056128,6056128,6220020]),(6160383,d 2 [6078006,6072372,6072372,6072372,6072372,6072372,6072372,6072372,6072372,6154484]),(6029311,d 2 [5502522,5496880,5496880,5496880,5496880,5496880,5496880,5496880,5496880,6023412]),(5767167,d 2 [5503429,5499076,5499076,5499076,5499076,5499076,5499076,5499076,5499076,5761268])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb49 (i : Fin 8) : problem.run 10 (sb49 i) = false := by
  fin_cases i <;> decide +kernel
def b49 (i : Fin 8) : problem.Cert 10 := ⟨sb49 i,hb49 i⟩
def sb50 : Fin 2 → Nat × List (Nat × Nat) := ![(5242879,d 2 [5231864,5226736,5226736,5226736,5226736,5226736,5226736,5226736,5226736,5236980]),(2097151,d 2 [2096896,2091008,2091008,2091008,2091008,2091008,2091008,2091008,2091008,2091252])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb50 (i : Fin 2) : problem.run 10 (sb50 i) = false := by
  fin_cases i <;> decide +kernel
def b50 (i : Fin 2) : problem.Cert 10 := ⟨sb50 i,hb50 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b51 : Fin 8 → problem.Cert 11 := ![
  problem.fastStep 10 8388606 1 8388606 (d 2 [8388606,622590,622590,622590,622590,622590,622590,622590,622590,622590]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3] (by decide +kernel),
  problem.fastStep 10 8388605 1 8388605 (d 2 [8388605,442365,442365,442365,442365,442365,442365,442365,442365,442365]) [b2 4,b2 5,b2 6,b2 7,b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6,b3 7,b4 0,b4 1,b4 2,b4 3,b4 4,b4 5,b4 6,b4 7] (by decide +kernel),
  problem.fastStep 10 8388603 1 8388603 (d 2 [8388603,2796539,2796539,2796539,2796539,2796539,2796539,2796539,2796539,2796539]) [b5 0,b5 1,b5 2,b5 3,b5 4,b5 5,b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4,b6 5,b6 6,b6 7,b7 0,b7 1,b7 2,b7 3] (by decide +kernel),
  problem.fastStep 10 8388599 1 8388599 (d 2 [8388599,1398775,1398775,1398775,1398775,1398775,1398775,1398775,1398775,1398775]) [b7 4,b7 5,b7 6,b7 7,b8 0,b8 1,b8 2,b8 3,b8 4,b8 5,b8 6,b8 7,b9 0,b9 1,b9 2,b9 3,b9 4,b9 5,b9 6,b9 7] (by decide +kernel),
  problem.fastStep 10 8388591 1 8388591 (d 2 [8388591,3589871,3589871,3589871,3589871,3589871,3589871,3589871,3589871,3589871]) [b10 0,b10 1,b10 2,b10 3,b10 4,b10 5,b10 6,b10 7,b11 0,b11 1,b11 2,b11 3,b11 4,b11 5,b11 6,b11 7,b12 0,b12 1,b12 2,b12 3,b12 4] (by decide +kernel),
  problem.fastStep 10 8388543 1 8388543 (d 2 [8388543,3787199,3787199,3787199,3787199,3787199,3787199,3787199,3787199,3787199]) [b12 5,b12 6,b12 7,b13 0,b13 1,b13 2,b13 3,b13 4,b13 5,b13 6,b13 7,b14 0,b14 1,b14 2,b14 3,b14 4,b14 5,b14 6,b14 7,b15 0,b15 1] (by decide +kernel),
  problem.fastStep 10 8388351 1 8388351 (d 2 [8388351,4816591,4816591,4816591,4816591,4816591,4816591,4816591,4816591,4816591]) [b15 2,b15 3,b15 4,b15 5,b15 6,b15 7,b16 0,b16 1,b16 2,b16 3,b16 4,b16 5,b16 6,b16 7,b17 0,b17 1,b17 2,b17 3,b17 4,b17 5] (by decide +kernel),
  problem.fastStep 10 8388095 1 8388095 (d 2 [8388095,4635967,4635967,4635967,4635967,4635967,4635967,4635967,4635967,4635967]) [b17 6,b17 7,b18 0,b18 1,b18 2,b18 3,b18 4,b18 5,b18 6,b18 7,b19 0,b19 1,b19 2,b19 3,b19 4,b19 5,b19 6,b19 7,b20 0,b20 1] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b52 : Fin 8 → problem.Cert 11 := ![
  problem.fastStep 10 8387583 1 8387583 (d 2 [8387583,5731131,5731131,5731131,5731131,5731131,5731131,5731131,5731131,5731131]) [b20 2,b20 3,b20 4,b20 5,b20 6,b20 7,b21 0,b21 1,b21 2,b21 3,b21 4,b21 5,b21 6,b21 7,b22 0,b22 1,b22 2,b22 3,b22 4,b22 5] (by decide +kernel),
  problem.fastStep 10 8386559 1 8386559 (d 2 [8386559,7058375,7058375,7058375,7058375,7058375,7058375,7058375,7058375,7058375]) [b22 6,b22 7,b23 0,b23 1,b23 2,b23 3,b23 4,b23 5,b23 6,b23 7,b24 0,b24 1,b24 2,b24 3,b24 4,b24 5,b24 6,b24 7,b25 0,b25 1] (by decide +kernel),
  problem.fastStep 10 8384511 1 8384511 (d 2 [8384511,6254347,6254347,6254347,6254347,6254347,6254347,6254347,6254347,6254347]) [b25 2,b25 3,b25 4,b25 5,b25 6,b25 7,b26 0,b26 1,b26 2,b26 3,b26 4,b26 5,b26 6,b26 7,b27 0,b27 1,b27 2,b27 3,b27 4,b27 5] (by decide +kernel),
  problem.fastStep 10 8380415 1 8380415 (d 2 [8380415,7315207,7315207,7315207,7315207,7315207,7315207,7315207,7315207,7315207]) [b27 6,b27 7,b28 0,b28 1,b28 2,b28 3,b28 4,b28 5,b28 6,b28 7,b29 0,b29 1,b29 2,b29 3,b29 4,b29 5,b29 6,b29 7,b30 0,b30 1] (by decide +kernel),
  problem.fastStep 10 8372223 1 8372223 (d 2 [8372223,8197625,8197625,8197625,8197625,8197625,8197625,8197625,8197625,8197625]) [b30 2,b30 3,b30 4,b30 5,b30 6,b30 7,b31 0,b31 1,b31 2,b31 3,b31 4,b31 5,b31 6,b31 7,b32 0,b32 1,b32 2,b32 3,b32 4,b32 5] (by decide +kernel),
  problem.fastStep 10 8355839 1 8355839 (d 2 [8355839,8268534,8268534,8268534,8268534,8268534,8268534,8268534,8268534,8268534]) [b32 6,b32 7,b33 0,b33 1,b33 2,b33 3,b33 4,b33 5,b33 6,b33 7,b34 0,b34 1,b34 2,b34 3,b34 4,b34 5,b34 6,b34 7,b35 0,b35 1] (by decide +kernel),
  problem.fastStep 10 8323071 1 8323071 (d 2 [8323071,8158665,8158665,8158665,8158665,8158665,8158665,8158665,8158665,8158665]) [b35 2,b35 3,b35 4,b35 5,b35 6,b35 7,b36 0,b36 1,b36 2,b36 3,b36 4,b36 5,b36 6,b36 7,b37 0,b37 1,b37 2,b37 3,b37 4,b37 5] (by decide +kernel),
  problem.fastStep 10 8257535 1 8257535 (d 2 [8257535,8175158,8175158,8175158,8175158,8175158,8175158,8175158,8175158,8175158]) [b37 6,b37 7,b38 0,b38 1,b38 2,b38 3,b38 4,b38 5,b38 6,b38 7,b39 0,b39 1,b39 2,b39 3,b39 4,b39 5,b39 6,b39 7,b40 0,b40 1] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b53 : Fin 5 → problem.Cert 11 := ![
  problem.fastStep 10 8126463 1 8126463 (d 2 [8126463,7599674,7599674,7599674,7599674,7599674,7599674,7599674,7599674,7599674]) [b40 2,b40 3,b40 4,b40 5,b40 6,b40 7,b41 0,b41 1,b41 2,b41 3,b41 4,b41 5,b41 6,b41 7,b42 0,b42 1,b42 2,b42 3,b42 4,b42 5] (by decide +kernel),
  problem.fastStep 10 7864319 1 7864319 (d 2 [7864319,7600581,7600581,7600581,7600581,7600581,7600581,7600581,7600581,7600581]) [b42 6,b42 7,b43 0,b43 1,b43 2,b43 3,b43 4,b43 5,b43 6,b43 7,b44 0,b44 1,b44 2,b44 3,b44 4,b44 5,b44 6,b44 7,b45 0,b45 1] (by decide +kernel),
  problem.fastStep 10 7340031 1 7340031 (d 2 [7340031,7329016,7329016,7329016,7329016,7329016,7329016,7329016,7329016,7329016]) [b45 2,b45 3,b45 4,b45 5,b45 6,b45 7,b46 0,b46 1,b46 2,b46 3,b46 4,b46 5,b46 6,b46 7,b47 0,b47 1,b47 2,b47 3,b47 4,b47 5] (by decide +kernel),
  problem.fastStep 10 6291455 1 6291455 (d 2 [6291455,6285556,6285556,6285556,6285556,6285556,6285556,6285556,6285556,6285556]) [b47 6,b47 7,b48 0,b48 1,b48 2,b48 3,b48 4,b48 5,b48 6,b48 7,b49 0,b49 1,b49 2,b49 3,b49 4,b49 5,b49 6,b49 7,b50 0,b50 1] (by decide +kernel),
  ⟨(4194303,d 1 [4194303,4194303,4194048,4194048,4194048,4194048,4194048,4194048,4194048,4194048,4194048]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b54 : Fin 1 → problem.Cert 12 := ![
  problem.fastStep 11 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b51 0,b51 1,b51 2,b51 3,b51 4,b51 5,b51 6,b51 7,b52 0,b52 1,b52 2,b52 3,b52 4,b52 5,b52 6,b52 7,b53 0,b53 1,b53 2,b53 3,b53 4] (by decide +kernel)]
def finalCert : problem.Cert 12 := b54 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 12,
    (ContainmentCertificate.rowGraph 12 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 12,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 12 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 12 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 12 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 12
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 12
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 12).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search5

namespace Middle12Search6
open NormalizedEmbedding
def sourceRows : List Nat := [2044,2044,2043,231,1991,1871,447,95,119,55,55]
def targetRows : List Nat := [4144190,4193293,4178891,4178887,5193697,5193681,7140284,5492604,5492476,7139836,5503411,5502387,7138931,7134835,7389134,7372750,1969599,1904063,2830975,2568831,6540687,6091343,3211248]
def sourceTwinRows : List Nat := [3,3,4,8,16,32,64,128,256,1536,1536]
def targetTwinRows : List Nat := [1,2,12,12,48,48,576,384,384,576,3072,3072,12288,12288,49152,49152,196608,196608,786432,786432,1048576,2097152,4194304]
def orderImages : List Nat := [9,8,10,2,6,7,5,3,4,0,1]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8339453,d 3 [3161100,3161100,3161100,3161100,3161100,3161100,3161100,3161100]),(8339451,d 3 [3146698,3146698,3146698,3146698,3146698,3146698,3146698,3146698]),(8339391,d 3 [6304652,6304652,6304652,6304652,6304652,6304652,6304652,6304652]),(8339327,d 3 [5246796,5246796,5246796,5246796,5246796,5246796,5246796,5246796]),(8338431,d 3 [5257602,5257602,5257602,5257602,5257602,5257602,5257602,5257602]),(8335359,d 3 [6303298,6303298,6303298,6303298,6303298,6303298,6303298,6303298]),(7290879,d 3 [6294926,6294926,6294926,6294926,6294926,6294926,6294926,6294926]),(6242303,d 3 [5255758,5255758,5255758,5255758,5255758,5255758,5255758,5255758])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 8 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 8 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 1 → Nat × List (Nat × Nat) := ![(4145151,d 3 [3162048,3162048,3162048,3162048,3162048,3162048,3162048,3162048])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 1) : problem.run 8 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 1) : problem.Cert 8 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 8 → Nat × List (Nat × Nat) := ![(8388595,d 2 [4178883,4178883,4178883,4178883,4178883,4178883,4178883,4178883,4178883]),(8388587,d 2 [984001,984001,984001,984001,984001,984001,984001,984001,984001]),(8388539,d 2 [2933640,2933640,2933640,2933640,2933640,2933640,2933640,2933640,2933640]),(8388475,d 2 [1295176,1295176,1295176,1295176,1295176,1295176,1295176,1295176,1295176]),(8387579,d 2 [1294723,1294723,1294723,1294723,1294723,1294723,1294723,1294723,1294723]),(8384507,d 2 [2933315,2933315,2933315,2933315,2933315,2933315,2933315,2933315,2933315]),(8372219,d 2 [3179466,3179466,3179466,3179466,3179466,3179466,3179466,3179466,3179466]),(8323067,d 2 [1966475,1966475,1966475,1966475,1966475,1966475,1966475,1966475,1966475])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 8) : problem.run 9 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 9 := ⟨sb2 i,hb2 i⟩
def sb3 : Fin 8 → Nat × List (Nat × Nat) := ![(8126459,d 2 [2818635,2818635,2818635,2818635,2818635,2818635,2818635,2818635,2818635]),(7340027,d 2 [2343307,2343307,2343307,2343307,2343307,2343307,2343307,2343307,2343307]),(6291451,d 2 [1884747,1884747,1884747,1884747,1884747,1884747,1884747,1884747,1884747]),(8388559,d 2 [5193665,5193665,5193665,5193665,5193665,5193665,5193665,5193665,5193665]),(8388527,d 2 [4993952,4993952,4993952,4993952,4993952,4993952,4993952,4993952,4993952]),(8388463,d 2 [4394848,4394848,4394848,4394848,4394848,4394848,4394848,4394848,4394848]),(8387567,d 2 [4405665,4405665,4405665,4405665,4405665,4405665,4405665,4405665,4405665]),(8384495,d 2 [4992609,4992609,4992609,4992609,4992609,4992609,4992609,4992609,4992609])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb3 (i : Fin 8) : problem.run 9 (sb3 i) = false := by
  fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 9 := ⟨sb3 i,hb3 i⟩
def sb4 : Fin 8 → Nat × List (Nat × Nat) := ![(8372207,d 2 [4210624,4210624,4210624,4210624,4210624,4210624,4210624,4210624,4210624]),(8323055,d 2 [920993,920993,920993,920993,920993,920993,920993,920993,920993]),(8126447,d 2 [733793,733793,733793,733793,733793,733793,733793,733793,733793]),(4194287,d 2 [16352,16352,16352,16352,16352,16352,16352,16352,16352]),(8388415,d 2 [4244284,4244284,4244284,4244284,4244284,4244284,4244284,4244284,4244284]),(8388031,d 2 [7139772,7139772,7139772,7139772,7139772,7139772,7139772,7139772,7139772]),(8387519,d 2 [4256176,4256176,4256176,4256176,4256176,4256176,4256176,4256176,4256176]),(8384447,d 2 [7135792,7135792,7135792,7135792,7135792,7135792,7135792,7135792,7135792])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb4 (i : Fin 8) : problem.run 9 (sb4 i) = false := by
  fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 9 := ⟨sb4 i,hb4 i⟩
def sb5 : Fin 8 → Nat × List (Nat × Nat) := ![(8372159,d 2 [6337420,6337420,6337420,6337420,6337420,6337420,6337420,6337420,6337420]),(8126399,d 2 [2634300,2634300,2634300,2634300,2634300,2634300,2634300,2634300,2634300]),(6291391,d 2 [5042700,5042700,5042700,5042700,5042700,5042700,5042700,5042700,5042700]),(4194239,d 2 [2159536,2159536,2159536,2159536,2159536,2159536,2159536,2159536,2159536]),(8388223,d 2 [5492348,5492348,5492348,5492348,5492348,5492348,5492348,5492348,5492348]),(8387455,d 2 [5490992,5490992,5490992,5490992,5490992,5490992,5490992,5490992,5490992]),(8384383,d 2 [4247152,4247152,4247152,4247152,4247152,4247152,4247152,4247152,4247152]),(8372095,d 2 [5279564,5279564,5279564,5279564,5279564,5279564,5279564,5279564,5279564])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb5 (i : Fin 8) : problem.run 9 (sb5 i) = false := by
  fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 9 := ⟨sb5 i,hb5 i⟩
def sb6 : Fin 8 → Nat × List (Nat × Nat) := ![(8322943,d 2 [1183036,1183036,1183036,1183036,1183036,1183036,1183036,1183036,1183036]),(7339903,d 2 [4443404,4443404,4443404,4443404,4443404,4443404,4443404,4443404,4443404]),(4194175,d 2 [1101680,1101680,1101680,1101680,1101680,1101680,1101680,1101680,1101680]),(8385535,d 2 [5501363,5501363,5501363,5501363,5501363,5501363,5501363,5501363,5501363]),(8383487,d 2 [4253747,4253747,4253747,4253747,4253747,4253747,4253747,4253747,4253747]),(8371199,d 2 [5290370,5290370,5290370,5290370,5290370,5290370,5290370,5290370,5290370]),(8322047,d 2 [1182131,1182131,1182131,1182131,1182131,1182131,1182131,1182131,1182131]),(7339007,d 2 [4442499,4442499,4442499,4442499,4442499,4442499,4442499,4442499,4442499])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb6 (i : Fin 8) : problem.run 9 (sb6 i) = false := by
  fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 9 := ⟨sb6 i,hb6 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7 : Fin 8 → problem.Cert 9 := ![
  ⟨(4193279,d 2 [1112496,1112496,1112496,1112496,1112496,1112496,1112496,1112496,1112496]),by decide +kernel⟩,
  ⟨(8376319,d 2 [7130739,7130739,7130739,7130739,7130739,7130739,7130739,7130739,7130739]),by decide +kernel⟩,
  ⟨(8368127,d 2 [6336066,6336066,6336066,6336066,6336066,6336066,6336066,6336066,6336066]),by decide +kernel⟩,
  ⟨(8122367,d 2 [2630259,2630259,2630259,2630259,2630259,2630259,2630259,2630259,2630259]),by decide +kernel⟩,
  ⟨(6287359,d 2 [5038659,5038659,5038659,5038659,5038659,5038659,5038659,5038659,5038659]),by decide +kernel⟩,
  ⟨(4190207,d 2 [2158192,2158192,2158192,2158192,2158192,2158192,2158192,2158192,2158192]),by decide +kernel⟩,
  problem.fastStep 8 8339455 2 7356366 (d 3 [7356366,7356366,7356366,7356366,7356366,7356366,7356366,7356366]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0] (by decide +kernel),
  ⟨(7323647,d 2 [6327694,6327694,6327694,6327694,6327694,6327694,6327694,6327694,6327694]),by decide +kernel⟩]
def sb8 : Fin 2 → Nat × List (Nat × Nat) := ![(6275071,d 2 [5288526,5288526,5288526,5288526,5288526,5288526,5288526,5288526,5288526]),(4177919,d 2 [3194816,3194816,3194816,3194816,3194816,3194816,3194816,3194816,3194816])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb8 (i : Fin 2) : problem.run 9 (sb8 i) = false := by
  fin_cases i <;> decide +kernel
def b8 (i : Fin 2) : problem.Cert 9 := ⟨sb8 i,hb8 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : Fin 8 → problem.Cert 10 := ![
  ⟨(8388606,d 1 [8388606,4144190,4144190,4144190,4144190,4144190,4144190,4144190,4144190,4144190]),by decide +kernel⟩,
  ⟨(8388605,d 1 [8388604,4193293,4193293,4193293,4193293,4193293,4193293,4193293,4193293,4193293]),by decide +kernel⟩,
  problem.fastStep 9 8388603 1 8388600 (d 2 [4178891,4178891,4178891,4178891,4178891,4178891,4178891,4178891,4178891]) [b2 0,b2 1,b2 2,b2 3,b2 4,b2 5,b2 6,b2 7,b3 0,b3 1,b3 2] (by decide +kernel),
  problem.fastStep 9 8388591 1 8388576 (d 2 [5193697,5193697,5193697,5193697,5193697,5193697,5193697,5193697,5193697]) [b3 3,b3 4,b3 5,b3 6,b3 7,b4 0,b4 1,b4 2,b4 3] (by decide +kernel),
  problem.fastStep 9 8388543 1 8388480 (d 2 [7140284,7140284,7140284,7140284,7140284,7140284,7140284,7140284,7140284]) [b4 4,b4 5,b4 6,b4 7,b5 0,b5 1,b5 2,b5 3] (by decide +kernel),
  problem.fastStep 9 8388479 1 8388352 (d 2 [5492604,5492604,5492604,5492604,5492604,5492604,5492604,5492604,5492604]) [b5 4,b5 5,b5 6,b5 7,b6 0,b6 1,b6 2] (by decide +kernel),
  problem.fastStep 9 8387583 1 8386560 (d 2 [5503411,5503411,5503411,5503411,5503411,5503411,5503411,5503411,5503411]) [b6 3,b6 4,b6 5,b6 6,b6 7,b7 0] (by decide +kernel),
  problem.fastStep 9 8384511 1 8380416 (d 2 [7138931,7138931,7138931,7138931,7138931,7138931,7138931,7138931,7138931]) [b7 1,b7 2,b7 3,b7 4,b7 5] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10 : Fin 6 → problem.Cert 10 := ![
  problem.fastStep 9 8372223 1 8355840 (d 2 [7389134,7389134,7389134,7389134,7389134,7389134,7389134,7389134,7389134]) [b7 6,b7 7,b8 0,b8 1] (by decide +kernel),
  ⟨(8323071,d 1 [8257536,1969599,1969599,1969599,1969599,1969599,1969599,1969599,1969599,1969599]),by decide +kernel⟩,
  ⟨(8126463,d 1 [7864320,2830975,2830975,2830975,2830975,2830975,2830975,2830975,2830975,2830975]),by decide +kernel⟩,
  ⟨(7340031,d 1 [6291456,6540687,6540687,6540687,6540687,6540687,6540687,6540687,6540687,6540687]),by decide +kernel⟩,
  ⟨(6291455,d 1 [4194304,6091343,6091343,6091343,6091343,6091343,6091343,6091343,6091343,6091343]),by decide +kernel⟩,
  ⟨(4194303,d 1 [0,3211248,3211248,3211248,3211248,3211248,3211248,3211248,3211248,3211248]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11 : Fin 1 → problem.Cert 11 := ![
  problem.fastStep 10 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b9 0,b9 1,b9 2,b9 3,b9 4,b9 5,b9 6,b9 7,b10 0,b10 1,b10 2,b10 3,b10 4,b10 5] (by decide +kernel)]
def finalCert : problem.Cert 11 := b11 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 11,
    (ContainmentCertificate.rowGraph 11 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 11,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 11).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search6

namespace Middle12Search7
open NormalizedEmbedding
def sourceRows : List Nat := [2238,4085,4075,3573,3435,2015,2238,111,62,38,62,95]
def targetRows : List Nat := [4144190,4193293,4178891,4178887,5193697,5193681,7140284,5492604,5492476,7139836,5503411,5502387,7138931,7134835,7389134,7372750,1969599,1904063,2830975,2568831,6540687,6091343,3211248]
def sourceTwinRows : List Nat := [65,2,4,8,16,32,65,128,1280,512,1280,2048]
def targetTwinRows : List Nat := [1,2,12,12,48,48,576,384,384,576,3072,3072,12288,12288,49152,49152,196608,196608,786432,786432,1048576,2097152,4194304]
def orderImages : List Nat := [6,11,9,10,7,8,5,3,1,0,2,4]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388604,d 2 [4144140,4144188,4144140,4144140,4193292,4144140,4193292,4193292,4193292,4144140]),(8388602,d 2 [4128778,4144186,4128778,4128778,4178890,4128778,4178890,4178890,4178890,4128778]),(8388590,d 2 [998432,4144174,998432,998432,5193696,998432,5193696,5193696,5193696,998432]),(8387582,d 2 [1259570,4143166,1259570,1259570,5503410,1259570,5503410,5503410,5503410,1259570]),(8384510,d 2 [2894898,4140094,2894898,2894898,7138930,2894898,7138930,7138930,7138930,2894898]),(8323070,d 2 [1969214,4078654,1969214,1969214,1969598,1969214,1969598,1969598,1969598,1969214]),(8126462,d 2 [2830398,3882046,2830398,2830398,2830974,2830398,2830974,2830974,2830974,2830398]),(7340030,d 2 [2296846,3095614,2296846,2296846,6540686,2296846,6540686,6540686,6540686,2296846])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 10 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 8 → Nat × List (Nat × Nat) := ![(6291454,d 2 [1847310,2047038,1847310,1847310,6091342,1847310,6091342,6091342,6091342,1847310]),(8388604,d 2 [4144140,4193292,4144140,4144140,4144188,4144140,4144188,4144188,4144188,4144140]),(8388601,d 2 [4177929,4193289,4177929,4177929,4178888,4177929,4178889,4178889,4178889,4177929]),(8387581,d 2 [1308673,4192269,1308673,1308673,5503408,1308673,5503409,5503409,5503409,1308673]),(8384509,d 2 [2944001,4189197,2944001,2944001,7138928,2944001,7138929,7138929,7138929,2944001]),(8372221,d 2 [3193868,4176909,3193868,3193868,7389132,3193868,7389132,7389132,7389132,3193868]),(8323069,d 2 [1969165,4127757,1969165,1969165,1969596,1969165,1969597,1969597,1969597,1969165]),(8126461,d 2 [2830349,3931149,2830349,2830349,2830972,2830349,2830973,2830973,2830973,2830349])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 8) : problem.run 10 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 10 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 8 → Nat × List (Nat × Nat) := ![(7340029,d 2 [2345997,3144717,2345997,2345997,6540684,2345997,6540685,6540685,6540685,2345997]),(6291453,d 2 [1896461,2096141,1896461,1896461,6091340,1896461,6091341,6091341,6091341,1896461]),(8388602,d 2 [4128778,4178890,4128778,4128778,4144184,4128778,4144186,4144186,4144186,4128778]),(8388601,d 2 [4177929,4178889,4177929,4177929,4193288,4177929,4193289,4193289,4193289,4177929]),(8388595,d 2 [4178883,4178883,4178883,4178883,4178880,4178883,4178883,4178883,4178883,4178883]),(8388539,d 2 [2933640,4178827,2933640,2933640,7140280,2933640,7140280,7140280,7140280,2933640]),(8388475,d 2 [1295176,4178763,1295176,1295176,5492600,1295176,5492600,5492600,5492600,1295176]),(8372219,d 2 [3179466,4162507,3179466,3179466,7389128,3179466,7389130,7389130,7389130,3179466])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 8) : problem.run 10 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 10 := ⟨sb2 i,hb2 i⟩
def sb3 : Fin 8 → Nat × List (Nat × Nat) := ![(8323067,d 2 [1966475,4113355,1966475,1966475,1969592,1966475,1969595,1969595,1969595,1966475]),(8126459,d 2 [2818635,3916747,2818635,2818635,2830968,2818635,2830971,2830971,2830971,2818635]),(7340027,d 2 [2343307,3130315,2343307,2343307,6540680,2343307,6540683,6540683,6540683,2343307]),(6291451,d 2 [1884747,2081739,1884747,1884747,6091336,1884747,6091339,6091339,6091339,1884747]),(8388590,d 2 [998432,5193696,998432,998432,4144160,998432,4144174,4144174,4144174,998432]),(8388559,d 2 [5193665,5193665,5193665,5193665,5193664,5193665,5193665,5193665,5193665,5193665]),(8388527,d 2 [4993952,5193633,4993952,4993952,7140256,4993952,7140268,7140268,7140268,4993952]),(8388463,d 2 [4394848,5193569,4394848,4394848,5492576,4394848,5492588,5492588,5492588,4394848])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb3 (i : Fin 8) : problem.run 10 (sb3 i) = false := by
  fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 10 := ⟨sb3 i,hb3 i⟩
def sb4 : Fin 8 → Nat × List (Nat × Nat) := ![(8387567,d 2 [4405665,5192673,4405665,4405665,5503392,4405665,5503395,5503395,5503395,4405665]),(8384495,d 2 [4992609,5189601,4992609,4992609,7138912,4992609,7138915,7138915,7138915,4992609]),(8323055,d 2 [920993,5128161,920993,920993,1969568,920993,1969583,1969583,1969583,920993]),(8126447,d 2 [733793,4931553,733793,733793,2830944,733793,2830959,2830959,2830959,733793]),(4194287,d 2 [16352,999393,16352,16352,3211232,16352,3211232,3211232,3211232,16352]),(8388539,d 2 [2933640,7140280,2933640,2933640,4178816,2933640,4178827,4178827,4178827,2933640]),(8388527,d 2 [4993952,7140268,4993952,4993952,5193600,4993952,5193633,5193633,5193633,4993952]),(8388415,d 2 [4244284,7140156,4244284,4244284,5492480,4244284,5492540,5492540,5492540,4244284])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb4 (i : Fin 8) : problem.run 10 (sb4 i) = false := by
  fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 10 := ⟨sb4 i,hb4 i⟩
def sb5 : Fin 8 → Nat × List (Nat × Nat) := ![(8388031,d 2 [7139772,7139772,7139772,7139772,7139712,7139772,7139772,7139772,7139772,7139772]),(8384447,d 2 [7135792,7136188,7135792,7135792,7138816,7135792,7138867,7138867,7138867,7135792]),(8372159,d 2 [6337420,7123900,6337420,6337420,7389056,6337420,7389070,7389070,7389070,6337420]),(8126399,d 2 [2634300,6878140,2634300,2634300,2830848,2634300,2830911,2830911,2830911,2634300]),(6291391,d 2 [5042700,5043132,5042700,5042700,6091264,5042700,6091279,6091279,6091279,5042700]),(4194239,d 2 [2159536,2945980,2159536,2159536,3211136,2159536,3211184,3211184,3211184,2159536]),(8388475,d 2 [1295176,5492600,1295176,1295176,4178688,1295176,4178763,4178763,4178763,1295176]),(8388463,d 2 [4394848,5492588,4394848,4394848,5193472,4394848,5193569,5193569,5193569,4394848])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb5 (i : Fin 8) : problem.run 10 (sb5 i) = false := by
  fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 10 := ⟨sb5 i,hb5 i⟩
def sb6 : Fin 8 → Nat × List (Nat × Nat) := ![(8388415,d 2 [4244284,5492540,4244284,4244284,7140096,4244284,7140156,7140156,7140156,4244284]),(8388223,d 2 [5492348,5492348,5492348,5492348,5492224,5492348,5492348,5492348,5492348,5492348]),(8387455,d 2 [5490992,5491580,5490992,5490992,5503232,5490992,5503283,5503283,5503283,5490992]),(8372095,d 2 [5279564,5476220,5279564,5279564,7388928,5279564,7389006,7389006,7389006,5279564]),(8322943,d 2 [1183036,5427068,1183036,1183036,1969408,1183036,1969471,1969471,1969471,1183036]),(7339903,d 2 [4443404,4444028,4443404,4443404,6540544,4443404,6540559,6540559,6540559,4443404]),(4194175,d 2 [1101680,1298300,1101680,1101680,3211008,1101680,3211120,3211120,3211120,1101680]),(8387582,d 2 [1259570,5503410,1259570,1259570,4143104,1259570,4143166,4143166,4143166,1259570])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb6 (i : Fin 8) : problem.run 10 (sb6 i) = false := by
  fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 10 := ⟨sb6 i,hb6 i⟩
def sb7 : Fin 8 → Nat × List (Nat × Nat) := ![(8387581,d 2 [1308673,5503409,1308673,1308673,4192256,1308673,4192269,4192269,4192269,1308673]),(8387567,d 2 [4405665,5503395,4405665,4405665,5191680,4405665,5192673,5192673,5192673,4405665]),(8387455,d 2 [5490992,5503283,5490992,5490992,5490688,5490992,5491580,5491580,5491580,5490992]),(8385535,d 2 [5501363,5501363,5501363,5501363,5500928,5501363,5501363,5501363,5501363,5501363]),(8383487,d 2 [4253747,5499315,4253747,4253747,7137280,4253747,7137907,7137907,7137907,4253747]),(8371199,d 2 [5290370,5487027,5290370,5290370,7387136,5290370,7388110,7388110,7388110,5290370]),(8322047,d 2 [1182131,5437875,1182131,1182131,1968128,1182131,1968575,1968575,1968575,1182131]),(7339007,d 2 [4442499,4454835,4442499,4442499,6539264,4442499,6539663,6539663,6539663,4442499])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb7 (i : Fin 8) : problem.run 10 (sb7 i) = false := by
  fin_cases i <;> decide +kernel
def b7 (i : Fin 8) : problem.Cert 10 := ⟨sb7 i,hb7 i⟩
def sb8 : Fin 8 → Nat × List (Nat × Nat) := ![(4193279,d 2 [1112496,1309107,1112496,1112496,3209216,1112496,3210224,3210224,3210224,1112496]),(8384510,d 2 [2894898,7138930,2894898,2894898,4136960,2894898,4140094,4140094,4140094,2894898]),(8384509,d 2 [2944001,7138929,2944001,2944001,4186112,2944001,4189197,4189197,4189197,2944001]),(8384495,d 2 [4992609,7138915,4992609,4992609,5185536,4992609,5189601,5189601,5189601,4992609]),(8384447,d 2 [7135792,7138867,7135792,7135792,7135232,7135792,7136188,7136188,7136188,7135792]),(8383487,d 2 [4253747,7137907,4253747,4253747,5496832,4253747,5499315,5499315,5499315,4253747]),(8376319,d 2 [7130739,7130739,7130739,7130739,7127040,7130739,7130739,7130739,7130739,7130739]),(8368127,d 2 [6336066,7122547,6336066,6336066,7380992,6336066,7385038,7385038,7385038,6336066])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb8 (i : Fin 8) : problem.run 10 (sb8 i) = false := by
  fin_cases i <;> decide +kernel
def b8 (i : Fin 8) : problem.Cert 10 := ⟨sb8 i,hb8 i⟩
def sb9 : Fin 8 → Nat × List (Nat × Nat) := ![(8122367,d 2 [2630259,6876787,2630259,2630259,2826240,2630259,2826879,2826879,2826879,2630259]),(6287359,d 2 [5038659,5041779,5038659,5038659,6086656,5038659,6087247,6087247,6087247,5038659]),(4190207,d 2 [2158192,2944627,2158192,2158192,3203072,2158192,3207152,3207152,3207152,2158192]),(8372221,d 2 [3193868,7389132,3193868,3193868,4161536,3193868,4176909,4176909,4176909,3193868]),(8372219,d 2 [3179466,7389130,3179466,3179466,4161536,3179466,4162507,4162507,4162507,3179466]),(8372159,d 2 [6337420,7389070,6337420,6337420,7110656,6337420,7123900,7123900,7123900,6337420]),(8372095,d 2 [5279564,7389006,5279564,5279564,5472256,5279564,5476220,5476220,5476220,5279564]),(8371199,d 2 [5290370,7388110,5290370,5290370,5472256,5290370,5487027,5487027,5487027,5290370])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb9 (i : Fin 8) : problem.run 10 (sb9 i) = false := by
  fin_cases i <;> decide +kernel
def b9 (i : Fin 8) : problem.Cert 10 := ⟨sb9 i,hb9 i⟩
def sb10 : Fin 8 → Nat × List (Nat × Nat) := ![(8368127,d 2 [6336066,7385038,6336066,6336066,7110656,6336066,7122547,7122547,7122547,6336066]),(8339455,d 2 [7356366,7356366,7356366,7356366,7340032,7356366,7356366,7356366,7356366,7356366]),(7323647,d 2 [6327694,6340558,6327694,6327694,6520832,6327694,6524303,6524303,6524303,6327694]),(6275071,d 2 [5288526,5291982,5288526,5288526,6062080,5288526,6074959,6074959,6074959,5288526]),(4177919,d 2 [3194816,3194830,3194816,3194816,3178496,3194816,3194864,3194864,3194864,3194816]),(8323070,d 2 [1969214,1969598,1969214,1969214,4063232,1969214,4078654,4078654,4078654,1969214]),(8323069,d 2 [1969165,1969597,1969165,1969165,4063232,1969165,4127757,4127757,4127757,1969165]),(8323067,d 2 [1966475,1969595,1966475,1966475,4063232,1966475,4113355,4113355,4113355,1966475])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb10 (i : Fin 8) : problem.run 10 (sb10 i) = false := by
  fin_cases i <;> decide +kernel
def b10 (i : Fin 8) : problem.Cert 10 := ⟨sb10 i,hb10 i⟩
def sb11 : Fin 8 → Nat × List (Nat × Nat) := ![(8323055,d 2 [920993,1969583,920993,920993,5111808,920993,5128161,5128161,5128161,920993]),(8322943,d 2 [1183036,1969471,1183036,1183036,5373952,1183036,5427068,5427068,5427068,1183036]),(8322047,d 2 [1182131,1968575,1182131,1182131,5373952,1182131,5437875,5437875,5437875,1182131]),(8191999,d 2 [1838527,1838527,1838527,1838527,1835008,1838527,1838527,1838527,1838527,1838527]),(8060927,d 2 [655423,1707455,655423,655423,2752512,655423,2765439,2765439,2765439,655423]),(7274495,d 2 [134543,921023,134543,134543,6422528,134543,6475151,6475151,6475151,134543]),(8126462,d 2 [2830398,2830974,2830398,2830398,3670016,2830398,3882046,3882046,3882046,2830398]),(8126461,d 2 [2830349,2830973,2830349,2830349,3670016,2830349,3931149,3931149,3931149,2830349])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb11 (i : Fin 8) : problem.run 10 (sb11 i) = false := by
  fin_cases i <;> decide +kernel
def b11 (i : Fin 8) : problem.Cert 10 := ⟨sb11 i,hb11 i⟩
def sb12 : Fin 7 → Nat × List (Nat × Nat) := ![(8126459,d 2 [2818635,2830971,2818635,2818635,3670016,2818635,3916747,3916747,3916747,2818635]),(8126447,d 2 [733793,2830959,733793,733793,4718592,733793,4931553,4931553,4931553,733793]),(8126399,d 2 [2634300,2830911,2634300,2634300,6815744,2634300,6878140,6878140,6878140,2634300]),(8122367,d 2 [2630259,2826879,2630259,2630259,6815744,2630259,6876787,6876787,6876787,2630259]),(8060927,d 2 [655423,2765439,655423,655423,1572864,655423,1707455,1707455,1707455,655423]),(7602175,d 2 [2306687,2306687,2306687,2306687,2097152,2306687,2306687,2306687,2306687,2306687]),(6029311,d 2 [537167,733823,537167,537167,5767168,537167,5829199,5829199,5829199,537167])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb12 (i : Fin 7) : problem.run 10 (sb12 i) = false := by
  fin_cases i <;> decide +kernel
def b12 (i : Fin 7) : problem.Cert 10 := ⟨sb12 i,hb12 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : Fin 8 → problem.Cert 11 := ![
  problem.fastStep 10 8388606 1 4144190 (d 2 [4144190,4144190,4144190,4144190,8388606,4144190,8388606,8388606,8388606,4144190]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0] (by decide +kernel),
  problem.fastStep 10 8388605 1 4193293 (d 2 [4193293,4193293,4193293,4193293,8388604,4193293,8388605,8388605,8388605,4193293]) [b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1] (by decide +kernel),
  problem.fastStep 10 8388603 1 4178891 (d 2 [4178891,4178891,4178891,4178891,8388600,4178891,8388603,8388603,8388603,4178891]) [b2 2,b2 3,b2 4,b2 5,b2 6,b2 7,b3 0,b3 1,b3 2,b3 3] (by decide +kernel),
  problem.fastStep 10 8388591 1 5193697 (d 2 [5193697,5193697,5193697,5193697,8388576,5193697,8388591,8388591,8388591,5193697]) [b3 4,b3 5,b3 6,b3 7,b4 0,b4 1,b4 2,b4 3,b4 4] (by decide +kernel),
  problem.fastStep 10 8388543 1 7140284 (d 2 [7140284,7140284,7140284,7140284,8388480,7140284,8388543,8388543,8388543,7140284]) [b4 5,b4 6,b4 7,b5 0,b5 1,b5 2,b5 3,b5 4,b5 5] (by decide +kernel),
  problem.fastStep 10 8388479 1 5492604 (d 2 [5492604,5492604,5492604,5492604,8388352,5492604,8388479,8388479,8388479,5492604]) [b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4,b6 5,b6 6] (by decide +kernel),
  problem.fastStep 10 8387583 1 5503411 (d 2 [5503411,5503411,5503411,5503411,8386560,5503411,8387583,8387583,8387583,5503411]) [b6 7,b7 0,b7 1,b7 2,b7 3,b7 4,b7 5,b7 6,b7 7,b8 0] (by decide +kernel),
  problem.fastStep 10 8384511 1 7138931 (d 2 [7138931,7138931,7138931,7138931,8380416,7138931,8384511,8384511,8384511,7138931]) [b8 1,b8 2,b8 3,b8 4,b8 5,b8 6,b8 7,b9 0,b9 1,b9 2] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14 : Fin 6 → problem.Cert 11 := ![
  problem.fastStep 10 8372223 1 7389134 (d 2 [7389134,7389134,7389134,7389134,8355840,7389134,8372223,8372223,8372223,7389134]) [b9 3,b9 4,b9 5,b9 6,b9 7,b10 0,b10 1,b10 2,b10 3,b10 4] (by decide +kernel),
  problem.fastStep 10 8323071 1 1969599 (d 2 [1969599,1969599,1969599,1969599,8257536,1969599,8323071,8323071,8323071,1969599]) [b10 5,b10 6,b10 7,b11 0,b11 1,b11 2,b11 3,b11 4,b11 5] (by decide +kernel),
  problem.fastStep 10 8126463 1 2830975 (d 2 [2830975,2830975,2830975,2830975,7864320,2830975,8126463,8126463,8126463,2830975]) [b11 6,b11 7,b12 0,b12 1,b12 2,b12 3,b12 4,b12 5,b12 6] (by decide +kernel),
  ⟨(7340031,d 1 [6540687,6540687,6540687,6540687,6540687,6291456,6540687,7340031,7340031,7340031,6540687]),by decide +kernel⟩,
  ⟨(6291455,d 1 [6091343,6091343,6091343,6091343,6091343,4194304,6091343,6291455,6291455,6291455,6091343]),by decide +kernel⟩,
  ⟨(4194303,d 1 [3211248,3211248,3211248,3211248,3211248,0,3211248,4194303,4194303,4194303,3211248]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : Fin 1 → problem.Cert 12 := ![
  problem.fastStep 11 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b13 0,b13 1,b13 2,b13 3,b13 4,b13 5,b13 6,b13 7,b14 0,b14 1,b14 2,b14 3,b14 4,b14 5] (by decide +kernel)]
def finalCert : problem.Cert 12 := b15 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 12,
    (ContainmentCertificate.rowGraph 12 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 12,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 12 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 12 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 12 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 12
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 12
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 12).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search7

namespace Middle12Search8
open NormalizedEmbedding
def sourceRows : List Nat := [4092,4092,4083,4083,3695,479,447,111,111,31,31,31]
def targetRows : List Nat := [622590,442365,2796539,1398775,3589871,3589855,3787199,3787135,4816591,4635967,5731131,7058375,6254347,7315207,8197625,8268534,8158665,8175158,7599674,7600581,7329016,6285556,4194048]
def sourceTwinRows : List Nat := [3,3,12,12,16,96,96,384,384,3584,3584,3584]
def targetTwinRows : List Nat := [1,2,4,8,48,48,192,192,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def orderImages : List Nat := [8,9,10,11,7,5,6,3,4,0,1,2]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388606,d 1 [8388606,622590,622590,622590,622590,622590,622590,622590,622590,622590,622590]),(8388605,d 1 [8388604,442365,442365,442365,442365,442365,442365,442365,442365,442365,442365]),(8388603,d 1 [8388600,2796539,2796539,2796539,2796539,2796539,2796539,2796539,2796539,2796539,2796539]),(8388599,d 1 [8388592,1398775,1398775,1398775,1398775,1398775,1398775,1398775,1398775,1398775,1398775]),(8388591,d 1 [8388576,3589871,3589871,3589871,3589871,3589871,3589871,3589871,3589871,3589871,3589871]),(8388543,d 1 [8388480,3787199,3787199,3787199,3787199,3787199,3787199,3787199,3787199,3787199,3787199]),(8388351,d 1 [8388096,4816591,4816591,4816591,4816591,4816591,4816591,4816591,4816591,4816591,4816591]),(8388095,d 1 [8387584,4635967,4635967,4635967,4635967,4635967,4635967,4635967,4635967,4635967,4635967])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 11 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 11 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 8 → Nat × List (Nat × Nat) := ![(8387583,d 1 [8386560,5731131,5731131,5731131,5731131,5731131,5731131,5731131,5731131,5731131,5731131]),(8386559,d 1 [8384512,7058375,7058375,7058375,7058375,7058375,7058375,7058375,7058375,7058375,7058375]),(8384511,d 1 [8380416,6254347,6254347,6254347,6254347,6254347,6254347,6254347,6254347,6254347,6254347]),(8380415,d 1 [8372224,7315207,7315207,7315207,7315207,7315207,7315207,7315207,7315207,7315207,7315207]),(8372223,d 1 [8355840,8197625,8197625,8197625,8197625,8197625,8197625,8197625,8197625,8197625,8197625]),(8355839,d 1 [8323072,8268534,8268534,8268534,8268534,8268534,8268534,8268534,8268534,8268534,8268534]),(8323071,d 1 [8257536,8158665,8158665,8158665,8158665,8158665,8158665,8158665,8158665,8158665,8158665]),(8257535,d 1 [8126464,8175158,8175158,8175158,8175158,8175158,8175158,8175158,8175158,8175158,8175158])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 8) : problem.run 11 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 11 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 5 → Nat × List (Nat × Nat) := ![(8126463,d 1 [7864320,7599674,7599674,7599674,7599674,7599674,7599674,7599674,7599674,7599674,7599674]),(7864319,d 1 [7340032,7600581,7600581,7600581,7600581,7600581,7600581,7600581,7600581,7600581,7600581]),(7340031,d 1 [6291456,7329016,7329016,7329016,7329016,7329016,7329016,7329016,7329016,7329016,7329016]),(6291455,d 1 [4194304,6285556,6285556,6285556,6285556,6285556,6285556,6285556,6285556,6285556,6285556]),(4194303,d 1 [0,4194048,4194048,4194048,4194048,4194048,4194048,4194048,4194048,4194048,4194048])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 5) : problem.run 11 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 5) : problem.Cert 11 := ⟨sb2 i,hb2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 12 := ![
  problem.fastStep 11 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4] (by decide +kernel)]
def finalCert : problem.Cert 12 := b3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 12,
    (ContainmentCertificate.rowGraph 12 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 12,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 12 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 12 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 12 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 12
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 12
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 12).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search8

namespace Middle12Search9
open NormalizedEmbedding
def sourceRows : List Nat := [4092,4088,4025,4007,4007,2271,2211,2175,1567,1311,799,255]
def targetRows : List Nat := [622590,442365,2796539,1398775,3589871,3589855,3787199,3787135,4816591,4635967,5731131,7058375,6254347,7315207,8197625,8268534,8158665,8175158,7599674,7600581,7329016,6285556,4194048]
def sourceTwinRows : List Nat := [1,2,4,24,24,2208,64,2208,1792,1792,1792,2208]
def targetTwinRows : List Nat := [1,2,4,8,48,48,192,192,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def orderImages : List Nat := [9,8,7,10,11,4,3,6,0,1,2,5]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,23⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def sb0 : Fin 8 → Nat × List (Nat × Nat) := ![(8388590,d 2 [3589870,18158,18158,18158,18158,18158,18158,18158,18158,18158]),(8388589,d 2 [3589869,427757,427757,427757,427757,427757,427757,427757,427757,427757]),(8388587,d 2 [3589867,2261739,2261739,2261739,2261739,2261739,2261739,2261739,2261739,2261739]),(8388583,d 2 [3589863,1328871,1328871,1328871,1328871,1328871,1328871,1328871,1328871,1328871]),(8388559,d 2 [3589839,3589839,3589839,3589839,3589839,3589839,3589839,3589839,3589839,3589839]),(8388527,d 2 [3589807,3195055,3195055,3195055,3195055,3195055,3195055,3195055,3195055,3195055]),(8388335,d 2 [3589871,18127,18127,18127,18127,18127,18127,18127,18127,18127]),(8388079,d 2 [3589359,427055,427055,427055,427055,427055,427055,427055,427055,427055])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb0 (i : Fin 8) : problem.run 10 (sb0 i) = false := by
  fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨sb0 i,hb0 i⟩
def sb1 : Fin 8 → Nat × List (Nat × Nat) := ![(8387567,d 2 [3588847,1458731,1458731,1458731,1458731,1458731,1458731,1458731,1458731,1458731]),(8386543,d 2 [3589871,2261703,2261703,2261703,2261703,2261703,2261703,2261703,2261703,2261703]),(8384495,d 2 [3589871,1459723,1459723,1459723,1459723,1459723,1459723,1459723,1459723,1459723]),(8380399,d 2 [3589871,2524679,2524679,2524679,2524679,2524679,2524679,2524679,2524679,2524679]),(8372207,d 2 [3573487,3409129,3409129,3409129,3409129,3409129,3409129,3409129,3409129,3409129]),(8355823,d 2 [3557103,3539686,3539686,3539686,3539686,3539686,3539686,3539686,3539686,3539686]),(8323055,d 2 [3589871,3425481,3425481,3425481,3425481,3425481,3425481,3425481,3425481,3425481]),(8257519,d 2 [3458799,3442214,3442214,3442214,3442214,3442214,3442214,3442214,3442214,3442214])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb1 (i : Fin 8) : problem.run 10 (sb1 i) = false := by
  fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 10 := ⟨sb1 i,hb1 i⟩
def sb2 : Fin 8 → Nat × List (Nat × Nat) := ![(8126447,d 2 [3327727,3327530,3327530,3327530,3327530,3327530,3327530,3327530,3327530,3327530]),(7864303,d 2 [3589871,3326149,3326149,3326149,3326149,3326149,3326149,3326149,3326149,3326149]),(7340015,d 2 [2541295,2540776,2540776,2540776,2540776,2540776,2540776,2540776,2540776,2540776]),(6291439,d 2 [1492719,1491172,1491172,1491172,1491172,1491172,1491172,1491172,1491172,1491172]),(8388542,d 2 [3787198,608702,608702,608702,608702,608702,608702,608702,608702,608702]),(8388541,d 2 [3787197,35261,35261,35261,35261,35261,35261,35261,35261,35261]),(8388539,d 2 [3787195,2656699,2656699,2656699,2656699,2656699,2656699,2656699,2656699,2656699]),(8388535,d 2 [3787191,1130935,1130935,1130935,1130935,1130935,1130935,1130935,1130935,1130935])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb2 (i : Fin 8) : problem.run 10 (sb2 i) = false := by
  fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 10 := ⟨sb2 i,hb2 i⟩
def sb3 : Fin 8 → Nat × List (Nat × Nat) := ![(8388527,d 2 [3787183,3195055,3195055,3195055,3195055,3195055,3195055,3195055,3195055,3195055]),(8388415,d 2 [3787071,3787071,3787071,3787071,3787071,3787071,3787071,3787071,3787071,3787071]),(8388287,d 2 [3786943,608399,608399,608399,608399,608399,608399,608399,608399,608399]),(8388031,d 2 [3787199,35135,35135,35135,35135,35135,35135,35135,35135,35135]),(8387519,d 2 [3787199,1130811,1130811,1130811,1130811,1130811,1130811,1130811,1130811,1130811]),(8386495,d 2 [3785151,2720135,2720135,2720135,2720135,2720135,2720135,2720135,2720135,2720135]),(8384447,d 2 [3787199,1657099,1657099,1657099,1657099,1657099,1657099,1657099,1657099,1657099]),(8380351,d 2 [3787199,2722055,2722055,2722055,2722055,2722055,2722055,2722055,2722055,2722055])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb3 (i : Fin 8) : problem.run 10 (sb3 i) = false := by
  fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 10 := ⟨sb3 i,hb3 i⟩
def sb4 : Fin 8 → Nat × List (Nat × Nat) := ![(8372159,d 2 [3770815,3735993,3735993,3735993,3735993,3735993,3735993,3735993,3735993,3735993]),(8355775,d 2 [3754431,3672246,3672246,3672246,3672246,3672246,3672246,3672246,3672246,3672246]),(8323007,d 2 [3721663,3688841,3688841,3688841,3688841,3688841,3688841,3688841,3688841,3688841]),(8257471,d 2 [3787199,3704886,3704886,3704886,3704886,3704886,3704886,3704886,3704886,3704886]),(8126399,d 2 [3787199,3260474,3260474,3260474,3260474,3260474,3260474,3260474,3260474,3260474]),(7864255,d 2 [3262911,3262853,3262853,3262853,3262853,3262853,3262853,3262853,3262853,3262853]),(7339967,d 2 [2738623,2736312,2736312,2736312,2736312,2736312,2736312,2736312,2736312,2736312]),(6291391,d 2 [1690047,1689780,1689780,1689780,1689780,1689780,1689780,1689780,1689780,1689780])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb4 (i : Fin 8) : problem.run 10 (sb4 i) = false := by
  fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 10 := ⟨sb4 i,hb4 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b5 : Fin 8 → problem.Cert 11 := ![
  ⟨(8388606,d 1 [8388606,622590,622590,622590,622590,622590,622590,622590,622590,622590,622590]),by decide +kernel⟩,
  ⟨(8388605,d 1 [8388605,442365,442365,442365,442365,442365,442365,442365,442365,442365,442365]),by decide +kernel⟩,
  ⟨(8388603,d 1 [8388603,2796539,2796539,2796539,2796539,2796539,2796539,2796539,2796539,2796539,2796539]),by decide +kernel⟩,
  ⟨(8388599,d 1 [8388599,1398775,1398775,1398775,1398775,1398775,1398775,1398775,1398775,1398775,1398775]),by decide +kernel⟩,
  problem.fastStep 10 8388591 1 8388591 (d 2 [3589871,3589871,3589871,3589871,3589871,3589871,3589871,3589871,3589871,3589871]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3] (by decide +kernel),
  problem.fastStep 10 8388543 1 8388543 (d 2 [3787199,3787199,3787199,3787199,3787199,3787199,3787199,3787199,3787199,3787199]) [b2 4,b2 5,b2 6,b2 7,b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6,b3 7,b4 0,b4 1,b4 2,b4 3,b4 4,b4 5,b4 6,b4 7] (by decide +kernel),
  ⟨(8388351,d 1 [8388351,4816591,4816591,4816591,4816591,4816591,4816591,4816591,4816591,4816591,4816591]),by decide +kernel⟩,
  ⟨(8388095,d 1 [8388095,4635967,4635967,4635967,4635967,4635967,4635967,4635967,4635967,4635967,4635967]),by decide +kernel⟩]
def sb6 : Fin 8 → Nat × List (Nat × Nat) := ![(8387583,d 1 [8387583,5731131,5731131,5731131,5731131,5731131,5731131,5731131,5731131,5731131,5731131]),(8386559,d 1 [8386559,7058375,7058375,7058375,7058375,7058375,7058375,7058375,7058375,7058375,7058375]),(8384511,d 1 [8384511,6254347,6254347,6254347,6254347,6254347,6254347,6254347,6254347,6254347,6254347]),(8380415,d 1 [8380415,7315207,7315207,7315207,7315207,7315207,7315207,7315207,7315207,7315207,7315207]),(8372223,d 1 [8372223,8197625,8197625,8197625,8197625,8197625,8197625,8197625,8197625,8197625,8197625]),(8355839,d 1 [8355839,8268534,8268534,8268534,8268534,8268534,8268534,8268534,8268534,8268534,8268534]),(8323071,d 1 [8323071,8158665,8158665,8158665,8158665,8158665,8158665,8158665,8158665,8158665,8158665]),(8257535,d 1 [8257535,8175158,8175158,8175158,8175158,8175158,8175158,8175158,8175158,8175158,8175158])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb6 (i : Fin 8) : problem.run 11 (sb6 i) = false := by
  fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 11 := ⟨sb6 i,hb6 i⟩
def sb7 : Fin 5 → Nat × List (Nat × Nat) := ![(8126463,d 1 [8126463,7599674,7599674,7599674,7599674,7599674,7599674,7599674,7599674,7599674,7599674]),(7864319,d 1 [7864319,7600581,7600581,7600581,7600581,7600581,7600581,7600581,7600581,7600581,7600581]),(7340031,d 1 [7340031,7329016,7329016,7329016,7329016,7329016,7329016,7329016,7329016,7329016,7329016]),(6291455,d 1 [6291455,6285556,6285556,6285556,6285556,6285556,6285556,6285556,6285556,6285556,6285556]),(4194303,d 1 [4194303,4194048,4194048,4194048,4194048,4194048,4194048,4194048,4194048,4194048,4194048])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hb7 (i : Fin 5) : problem.run 11 (sb7 i) = false := by
  fin_cases i <;> decide +kernel
def b7 (i : Fin 5) : problem.Cert 11 := ⟨sb7 i,hb7 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : Fin 1 → problem.Cert 12 := ![
  problem.fastStep 11 8388607 0 8388607 (d 1 [8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607,8388607]) [b5 0,b5 1,b5 2,b5 3,b5 4,b5 5,b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4,b6 5,b6 6,b6 7,b7 0,b7 1,b7 2,b7 3,b7 4] (by decide +kernel)]
def finalCert : problem.Cert 12 := b8 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_row_iff : ∀ u v : Fin 12,
    (ContainmentCertificate.rowGraph 12 source).Adj u v ↔ (source u.val).testBit v.val = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_swaps_checked : ∀ i j : Fin 12,twins i.val j.val = true → ∀ x,
    x ≠ i → x ≠ j → (source i.val).testBit x.val = (source j.val).testBit x.val := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_swaps_checked : ∀ i j : Fin 23,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 23))
    (hh : ∀ u v : Fin 23,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 12 ↪ Fin 23,∀ u v,
      (ContainmentCertificate.rowGraph 12 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 12 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 12
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 23 12
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^23-1,(List.range 12).map fun v => (v,2^23-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle12Search9

namespace Middle12Search0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 0).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 0) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 0).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 0)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 10 source) (Order12MiddleLeaves.patternGraph 0)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 0))
  · exact ContainmentCertificate.contained_of_check (n := 10) source
      (Order12MiddleLeaves.patternRow 0) orderImage (Order12MiddleLeaves.patternGraph 0)
      (Order12MiddleLeaves.pattern_adj_iff 0 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 0))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search0

namespace Middle12Search1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 1).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 1) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 1).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 1)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 9 source) (Order12MiddleLeaves.patternGraph 1)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 1))
  · exact ContainmentCertificate.contained_of_check (n := 9) source
      (Order12MiddleLeaves.patternRow 1) orderImage (Order12MiddleLeaves.patternGraph 1)
      (Order12MiddleLeaves.pattern_adj_iff 1 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 1))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search1

namespace Middle12Search2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 2).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 2) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 2).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 2)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order12MiddleLeaves.patternGraph 2)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 2))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order12MiddleLeaves.patternRow 2) orderImage (Order12MiddleLeaves.patternGraph 2)
      (Order12MiddleLeaves.pattern_adj_iff 2 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 2))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search2

namespace Middle12Search3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 3).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 3) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 3).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 3)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 9 source) (Order12MiddleLeaves.patternGraph 3)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 3))
  · exact ContainmentCertificate.contained_of_check (n := 9) source
      (Order12MiddleLeaves.patternRow 3) orderImage (Order12MiddleLeaves.patternGraph 3)
      (Order12MiddleLeaves.pattern_adj_iff 3 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 3))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search3

namespace Middle12Search4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 4).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 4) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 4).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 4)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order12MiddleLeaves.patternGraph 4)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 4))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order12MiddleLeaves.patternRow 4) orderImage (Order12MiddleLeaves.patternGraph 4)
      (Order12MiddleLeaves.pattern_adj_iff 4 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 4))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search4

namespace Middle12Search5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 5).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 5) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 5).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 5)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 12 source) (Order12MiddleLeaves.patternGraph 5)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 5))
  · exact ContainmentCertificate.contained_of_check (n := 12) source
      (Order12MiddleLeaves.patternRow 5) orderImage (Order12MiddleLeaves.patternGraph 5)
      (Order12MiddleLeaves.pattern_adj_iff 5 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 5))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search5

namespace Middle12Search6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 6).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 6) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 6).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 6)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order12MiddleLeaves.patternGraph 6)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 6))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order12MiddleLeaves.patternRow 6) orderImage (Order12MiddleLeaves.patternGraph 6)
      (Order12MiddleLeaves.pattern_adj_iff 6 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 6))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search6

namespace Middle12Search7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 7).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 7) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 7).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 7)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 12 source) (Order12MiddleLeaves.patternGraph 7)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 7))
  · exact ContainmentCertificate.contained_of_check (n := 12) source
      (Order12MiddleLeaves.patternRow 7) orderImage (Order12MiddleLeaves.patternGraph 7)
      (Order12MiddleLeaves.pattern_adj_iff 7 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 7))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search7

namespace Middle12Search8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 8).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 8) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 8).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 8)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 12 source) (Order12MiddleLeaves.patternGraph 8)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 8))
  · exact ContainmentCertificate.contained_of_check (n := 12) source
      (Order12MiddleLeaves.patternRow 8) orderImage (Order12MiddleLeaves.patternGraph 8)
      (Order12MiddleLeaves.pattern_adj_iff 8 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 8))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search8

namespace Middle12Search9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 23, targetLiteralRow u.val =
    Order12MiddleLeaves.targetRow (Order12MiddleLeaves.targetId 9).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order12MiddleLeaves.patternSize 9) ↪ Fin 23,
    ∀ u v, (Order12MiddleLeaves.patternGraph 9).Adj u v →
      (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 9)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 12 source) (Order12MiddleLeaves.patternGraph 9)
    (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 9))
  · exact ContainmentCertificate.contained_of_check (n := 12) source
      (Order12MiddleLeaves.patternRow 9) orderImage (Order12MiddleLeaves.patternGraph 9)
      (Order12MiddleLeaves.pattern_adj_iff 9 (by decide)) (by decide +kernel)
  · apply reject (Order12MiddleLeaves.targets (Order12MiddleLeaves.targetId 9))
    intro u v
    rw [Order12MiddleLeaves.target_adj_iff, target_rows_match u]
end Middle12Search9

namespace Order12MiddleLeaves
 theorem all_patterns (p : Nat) (hp : p < 10) : PatternRejected p := by
  interval_cases p
  · exact Middle12Search0.original_reject
  · exact Middle12Search1.original_reject
  · exact Middle12Search2.original_reject
  · exact Middle12Search3.original_reject
  · exact Middle12Search4.original_reject
  · exact Middle12Search5.original_reject
  · exact Middle12Search6.original_reject
  · exact Middle12Search7.original_reject
  · exact Middle12Search8.original_reject
  · exact Middle12Search9.original_reject
end Order12MiddleLeaves

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 :=
  Problem14.H3.middle12_exact_from_patterns Order12MiddleLeaves.all_patterns
