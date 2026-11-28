import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
def allocationCheck11 : AllocationCheck 11 42 (capacities 1) (allocationLists 1) := by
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
namespace Order11MiddleOrbit.A03305
open ListEncodedOrbit
def edgeCount : Nat := 46
def depth : Nat := 4
def generatorCount : Nat := 120
def edgePairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,6),(0,7),(0,8),(0,9),(0,10),(1,2),(1,6),(1,7),(1,8),(1,9),(1,10),(2,6),(2,7),(2,8),(2,9),(2,10),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10),(9,10)]
def pairs (i : Nat) : Nat × Nat := edgePairs[i]!
def vertexWords : Array Nat := #[7325189681680,8424181154320,8424181215745,8424684532240,9253898371600,9253898433025,9253898433040,9305740030480,9322601132560,9523676004880,9523676066305,9523927724560,0x98a67543210,0x9a876543210,0xa6987543210,0xa7698354210,0xa7698543021,0xa7698543210,0xa7869543210,0xa7968534210,0xa7968543201,0xa7968543210,0xa7986354210,0xa7986534210,0xa7986543021,0xa7986543201,0xa7986543210,0xa8679543210,0xa8697543210,0xa8769543210,0xa8796534210,0xa8796543210,0xa8967543210,0xa8976543210,0xa9678435210,0xa9678534210,0xa9678543102,0xa9678543201,0xa9687354210,0xa9687453210,0xa9687534201,0xa9687534210,0xa9687543021,0xa9687543120,0xa9687543201,0xa9687543210,0xa9768345210,0xa9768354210,0xa9768435210,0xa9768534210,0xa9768543012,0xa9768543021,0xa9768543102,0xa9768543201,0xa9786354210,0xa9786435210,0xa9786534210,0xa9786543021,0xa9786543120,0xa9786543210,0xa9867354210,0xa9867435210,0xa9867534201,0xa9867534210,0xa9867543021,0xa9867543102,0xa9867543201,0xa9867543210,0xa9876354210,0xa9876435210,0xa9876453210,0xa9876534210,0xa9876543021,0xa9876543102,0xa9876543120,0xa9876543201,0xa9876543210,0xa9876543210,0xa9876543201,0xa9876543012,0xa9876543201,0xa9876543210,0xa9876543120,0xa9876543012,0xa9876543120,0xa9876543210,0xa9876543210,0xa9876534210,0xa9876345210,0xa9876534210,0xa9876543210,0xa9876453210,0xa9876345210,0xa9876453210,0xa9876543210,0xa9876543210,0xa9867543210,0xa9678543210,0xa6879543210,7251957133840,0xa9867543210,0xa9876543210,0xa9786543210,0xa7896543210,8352206959120,0xa9678543210,0xa9786543210,0xa9876543210,0xa8976543210,9459503215120,0xa6879543210,0xa7896543210,0xa8976543210,0xa9876543210,0x9a876543210,7251957133840,8352206959120,9459503215120,0x9a876543210,0xa9876543210]
def edgeIndices : Array Nat := #[0x61440c2baeb8102e,0xc2ca248baeb87b80,0x1140f38dbaebae1c1,0x185d65544d2baebae,0x1e75c6da66e4aebae,0x238a181fb994eebae,0x279a592e7da50d202,0x2aa68ba481b54e243,0x2caeea2585c58f284,0x2dbaba6689d5d02c5,0x2eb6caa78de611306]
def values (g v : Nat) : Nat := (vertexWords[g]!).shiftRight (4*v) % 16
def edgeActionWords : Array Nat := #[0x9e6b65b2b92aa687e38a181a79d71b6546175954d235140f38830b2891c2185103040,0xaa9b649e6a2cae582389f8556175164db79d69c65239140d3c930b20a1c3185084040,0xaa9b649e6a2cae582389f85b79d69c6556175164d239140d3c318508404930b20a1c0,0xaa9b68b2b9279a58238a17db79d71a6556175944d239140f34930b2881c3185102040,0x96c9eb9ada24aa985f8e28165185d54dc69e75b6523cd45038a20c2c91c4086143040,0x96c9eb9ada24aa985f8e281c69e75b6565185d54d23cd45038408614304a20c2c91c0,0x96c9eb9ada24aa985f8e281c69e75b6565185d54d23cd45038a20c2c91c4086143040,0xa2592caa7ae99ad8607e389c6da79d6565546174d23ce35140a24830b1c40c2185040,0xa2caaba6d9649e68608e27dc6de75a6565585d44d23ce45034a24c2c81c40c6142040,0xb2bb659e6a2aa6486389f8166175154dc79d69b6523d140d38a30b2091c4185083040,0xb2bb659e6a2aa6486389f81c79d69b6566175154d23d140d38418508304a30b2091c0,0xb2bb68aa99679a48638a07dc79d6da6566175544d23d140e34a30b2481c41850c2040,0xaedb26967a68aa48a18df81d71e69b6575985154d240f44d38b28c2091c5106083040,0xb6bb29aa89a79648a38607dd79c6da6576165544d24113ce34b30a2481c51840c2040,0x9ed9ac96baa4a688df8a181e69d71b6585175954d244d40f38c20b2891c6085103040,0xaa792da66b2896b6155175a381f8a14de6da75c49944e3503cc2482ca1c60c2144040,0xaa792da66b2896b8e07e285e6da75c6585545d64d218308511138d40f04c2482ca007,0xaa792da66b2896b8e07e285e6da75c6585545d64d244e3503cc2482ca1c60c2144040,0xaaca27925b69ae68e085f89e6dc69d6585565174d244e3cd40c24a20b1c60c4085040,0xaada67926b28ae58e089f8585575164de6dd69c65244e40d3cc24b20a1c60c5084040,0xaada67926b28ae58e089f85e6dd69c6585575164d244e40d3c60c508404c24b20a1c0,0xaada67926b28ae58e089f85e6dd69c6585575164d244e40d3cc24b20a1c60c5084040,0xaada6ca2b9e49a56155d652382285f4de6dd71a49944e40f34c24b2881c60c5102040,0xaada6ca2b9e49a58e08a17d85575944de6dd71a65244e40f34c24b2881c60c5102040,0xaada6ca2b9e49a58e08a17de6dd71a6585575944d21831440913903cd04c24b288007,0xaada6ca2b9e49a58e08a17de6dd71a6585575944d244e40f3460c510204c24b2881c0,0xaada6ca2b9e49a58e08a17de6dd71a6585575944d244e40f34c24b2881c60c5102040,0xb2796aa24b6b9a98e17e089e71a6dd6585945574d244f34e40c28824b1c61020c5040,0xb2796dae6aa89298e17e281e71a75b6585945d54d244f35038c2882c91c6102143040,0xb2aa27964b6ba668e181f89e71b69d6585955174d244f38d40c28920b1c6103085040,0xb2aa2dae99e59268e18227d85955d44de71b75a65244f39034c2892c81c6103142040,0xb2aa2dae99e59268e18227de71b75a6585955d44d244f39034c2892c81c6103142040,0xb2dae7966aa8a648e189f81e71d69b6585975154d244f40d38c28b2091c6105083040,0xb2daeaa299e59a48e18a07de71d6da6585975544d244f40e34c28b2481c61050c2040,0xb679aaa64b2b96879d69b7185d45564a389f82165345034e3cc2c824a1c61420c4040,0xb679aaa64b2b9688e27e08585d45564de75a6dc65245034e3cc2c824a1c61420c4040,0xb679aaa64b2b9688e27e085e75a6dc6585d45564d230b2092861420c401140d38f1c1,0xb679aaa64b2b9688e27e085e75a6dc6585d45564d245034e3c61420c404c2c824a1c0,0xb679acae5aa992861751656389f8604de75a71b49945034f38c2c82891c6142103040,0xb679acae5aa992879d69c6e389f8606585d459549345034f38c2c82891c6142103040,0xb679acae5aa99288e27e18185d45954de75a71b65245034f38614210304c2c82891c0,0xb679acae5aa99288e27e18185d45954de75a71b65245034f38c2c82891c6142103040,0xb679acae5aa99288e27e181e75a71b6585d45954d21850840d140d3ce04c2c8289007,0xb679acae5aa99288e27e181e75a71b6585d45954d230b20a25140d3ce1c6142103001,0xb679acae5aa99288e27e181e75a71b6585d45954d245034f38614210304c2c82891c0,0xb679acae5aa99288e27e181e75a71b6585d45954d245034f38c2c82891c6142103040,0xb6aa679a4b2ba2561755459e75b69c4a38a07e14d945038d3cc2c920a1c6143084040,0xb6aa679a4b2ba256175545a38a07e14de75b69c49945038d3cc2c920a1c6143084040,0xb6aa679a4b2ba2579d6da7185d55164a38a07e165345038d3cc2c920a1c6143084040,0xb6aa679a4b2ba258e281f8585d55164de75b69c65245038d3cc2c920a1c6143084040,0xb6aa679a4b2ba258e281f85e75b69c6585d55164d21850c210c2c920a01140e34f047,0xb6aa679a4b2ba258e281f85e75b69c6585d55164d21850c211140e34f04c2c920a007,0xb6aa679a4b2ba258e281f85e75b69c6585d55164d230b24828614308401140e34f1c1,0xb6aa679a4b2ba258e281f85e75b69c6585d55164d245038d3c614308404c2c920a1c0,0xb6aa6cae89e69256175565238a085f4de75b71a49945038f34c2c92881c6143102040,0xb6aa6cae89e692579d6dc6985d55944a38a085f65345038f34c2c92881c6143102040,0xb6aa6cae89e69258e28217d85d55944de75b71a65245038f34c2c92881c6143102040,0xb6aa6cae89e69258e28217de75b71a6585d55944d21850c409140e3cd04c2c9288007,0xb6aa6cae89e69258e28217de75b71a6585d55944d230b24a21140e3cd1c6143102001,0xb6aa6cae89e69258e28217de75b71a6585d55944d245038f34c2c92881c6143102040,0xb6cae79a5aa9a246175945638a17e04de75c69b4994503cd38c2ca2091c6144083040,0xb6cae79a5aa9a2479d71a6d85d65154a38a17e06534503cd38c2ca2091c6144083040,0xb6cae79a5aa9a248e285f8185d65154de75c69b6524503cd38614408304c2ca2091c0,0xb6cae79a5aa9a248e285f8185d65154de75c69b6524503cd38c2ca2091c6144083040,0xb6cae79a5aa9a248e285f81e75c69b6585d65154d21851020d140f34e04c2ca209007,0xb6cae79a5aa9a248e285f81e75c69b6585d65154d230b28824614408301140f34e1c1,0xb6cae79a5aa9a248e285f81e75c69b6585d65154d24503cd38614408304c2ca2091c0,0xb6cae79a5aa9a248e285f81e75c69b6585d65154d24503cd38c2ca2091c6144083040,0xb6caeaa689e69646175955238a181f4de75c6da4994503ce34c2ca2481c61440c2040,0xb6caeaa689e696479d71b6985d65544a38a181f6534503ce34c2ca2481c61440c2040,0xb6caeaa689e696479d71b6a38a181f6585d65544934503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607d85d65544de75c6da6524503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d218510309140f38d04c2ca248007,0xb6caeaa689e69648e28607de75c6da6585d65544d230b2892061440c201140f38d1c1,0xb6caeaa689e69648e28607de75c6da6585d65544d230b28921140f38d1c61440c2001,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce3461440c204c2ca2481c0,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce3461440c204c2ca2481c0,0xb6caeaa689e69648e28607de75c6da6585d65544d218510308c2ca24801140f38d047,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce3461440c204c2ca2481c0,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d230b28921140f38d1c61440c2001,0xb6caeaa689e69648e28607de75c6da6585d65544d218510308c2ca24801140f38d047,0xb6caeaa689e69648e28607de75c6da6585d65544d230b28921140f38d1c61440c2001,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607d85d65544de75c6da6524503ce34c2ca2481c61440c2040,0xb6caeaa689e696461759551e75c6da4a38a181f4d94503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607d85d65544de75c6da6524503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6caeaa689e696479d71b6a38a181f6585d65544934503ce34c2ca2481c61440c2040,0xb6caeaa689e696461759551e75c6da4a38a181f4d94503ce34c2ca2481c61440c2040,0xb6caeaa689e696479d71b6a38a181f6585d65544934503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6cae79a5aa9a248e285f81e75c69b6585d65154d24503cd38c2ca2091c6144083040,0xb679aaa64b2b9688e27e085e75a6dc6585d45564d245034e3cc2c824a1c61420c4040,0x9ec96a928b66ae98df86089e69c6dd6585165574d244d3ce40c20a24b1c60840c5040,0x9a5ae4a689edb2a7e28608da75c6de6545d65584d23503ce4482ca24c1c21440c6040,0xb6cae79a5aa9a248e285f81e75c69b6585d65154d24503cd38c2ca2091c6144083040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6aa6cae89e69258e28217de75b71a6585d55944d245038f34c2c92881c6143102040,0xaaca2da6b9e49668e08627de6dc75a6585565d44d244e3d034c24a2c81c60c4142040,0xa68aeab6c9269678228637db75c79a6555d66144d23903d13492ca3081c3144182040,0xb679aaa64b2b9688e27e085e75a6dc6585d45564d245034e3cc2c824a1c61420c4040,0xb6aa6cae89e69258e28217de75b71a6585d55944d245038f34c2c92881c6143102040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb2daeaa299e59a48e18a07de71d6da6585975544d244f40e34c28b2481c61050c2040,0xaecb68a6a9669e48628e07dc75e6da6565d85544d23d044e34a2cc2481c41460c2040,0x9ec96a928b66ae98df86089e69c6dd6585165574d244d3ce40c20a24b1c60840c5040,0xaaca2da6b9e49668e08627de6dc75a6585565d44d244e3d034c24a2c81c60c4142040,0xb2daeaa299e59a48e18a07de71d6da6585975544d244f40e34c28b2481c61050c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0xb6bb29aa89a79648a38607dd79c6da6576165544d24113ce34b30a2481c51840c2040,0x9a5ae4a689edb2a7e28608da75c6de6545d65584d23503ce4482ca24c1c21440c6040,0xa68aeab6c9269678228637db75c79a6555d66144d23903d13492ca3081c3144182040,0xaecb68a6a9669e48628e07dc75e6da6565d85544d23d044e34a2cc2481c41460c2040,0xb6bb29aa89a79648a38607dd79c6da6576165544d24113ce34b30a2481c51840c2040,0xb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]
def actions (g i : Nat) : Nat := (edgeActionWords[g]!).shiftRight (6*i) % 64
def layerData : Array (Array (List Nat)) := #[#[[]],#[[0],[2],[18],[20],[36]],#[[1,0],[2,0],[3,2],[8,2],[9,2],[13,0],[18,0],[18,2],[19,18],[20,0],[20,2],[20,18],[21,2],[21,20],[26,20],[27,20],[31,18],[36,0],[36,2],[36,18],[36,20],[37,36],[40,2],[40,20],[43,36]],#[[2,1,0],[3,2,0],[4,3,2],[7,1,0],[7,3,2],[8,1,0],[8,2,0],[8,3,2],[9,2,0],[10,3,2],[13,2,0],[13,8,2],[14,2,0],[14,8,2],[15,9,2],[18,1,0],[18,2,0],[18,3,2],[18,8,2],[18,9,2],[18,13,0],[19,18,0],[19,18,2],[20,1,0],[20,2,0],[20,3,2],[20,8,2],[20,9,2],[20,13,0],[20,18,0],[20,18,2],[20,19,18],[21,2,0],[21,8,2],[21,13,0],[21,18,2],[21,20,0],[21,20,2],[21,20,18],[22,3,2],[22,9,2],[22,21,2],[22,21,20],[25,19,18],[25,21,20],[26,19,18],[26,20,0],[26,20,2],[26,20,18],[26,21,20],[27,20,0],[27,20,2],[27,20,18],[27,21,2],[28,21,2],[28,21,20],[31,18,0],[31,18,2],[31,20,18],[31,26,20],[32,18,2],[32,20,18],[32,26,20],[33,27,20],[36,1,0],[36,2,0],[36,3,2],[36,8,2],[36,9,2],[36,13,0],[36,18,0],[36,18,2],[36,19,18],[36,20,0],[36,20,2],[36,20,18],[36,21,2],[36,21,20],[36,26,20],[36,27,20],[36,31,18],[37,3,2],[37,9,2],[37,21,2],[37,21,20],[37,27,20],[37,36,0],[37,36,2],[37,36,5],[37,36,18],[37,36,20],[37,36,23],[38,37,36],[40,2,0],[40,8,2],[40,13,0],[40,18,2],[40,20,0],[40,20,2],[40,20,18],[40,21,2],[40,26,20],[40,31,18],[40,36,2],[40,36,20],[40,37,36],[41,37,36],[43,3,2],[43,9,2],[43,21,2],[43,21,20],[43,27,20],[43,36,0],[43,36,2],[43,36,18],[43,36,20],[45,37,36],[45,40,2],[45,40,20]],#[[3,2,1,0],[4,3,2,0],[5,4,3,2],[7,2,1,0],[7,3,2,0],[7,4,3,2],[8,2,1,0],[8,3,2,0],[8,4,3,2],[8,7,3,2],[9,2,1,0],[9,8,3,2],[10,3,2,0],[10,7,3,2],[10,8,3,2],[11,4,3,2],[11,10,3,2],[13,3,2,0],[13,8,1,0],[13,8,2,0],[13,8,3,2],[13,9,2,0],[14,8,1,0],[14,8,2,0],[14,8,3,2],[15,3,2,0],[15,8,3,2],[15,9,2,0],[15,10,3,2],[16,10,3,2],[18,2,1,0],[18,3,2,0],[18,4,3,2],[18,7,1,0],[18,7,3,2],[18,8,1,0],[18,8,2,0],[18,8,3,2],[18,9,2,0],[18,10,3,2],[18,13,2,0],[18,13,8,2],[18,14,2,0],[18,14,8,2],[18,15,9,2],[19,18,1,0],[19,18,2,0],[19,18,3,2],[19,18,8,2],[19,18,9,2],[19,18,13,0],[20,2,1,0],[20,3,2,0],[20,4,3,2],[20,7,1,0],[20,7,3,2],[20,8,1,0],[20,8,2,0],[20,8,3,2],[20,9,2,0],[20,10,3,2],[20,13,2,0],[20,13,8,2],[20,14,2,0],[20,14,8,2],[20,15,9,2],[20,18,1,0],[20,18,2,0],[20,18,3,2],[20,18,8,2],[20,18,9,2],[20,18,13,0],[20,19,18,0],[20,19,18,2],[21,2,1,0],[21,8,1,0],[21,8,2,0],[21,8,3,2],[21,13,2,0],[21,13,8,2],[21,14,2,0],[21,14,8,2],[21,18,2,0],[21,18,8,2],[21,18,13,0],[21,19,18,2],[21,20,1,0],[21,20,2,0],[21,20,3,2],[21,20,8,2],[21,20,9,2],[21,20,13,0],[21,20,18,0],[21,20,18,2],[21,20,19,18],[22,3,2,0],[22,7,3,2],[22,8,3,2],[22,9,2,0],[22,10,3,2],[22,14,2,0],[22,14,8,2],[22,18,3,2],[22,18,9,2],[22,20,3,2],[22,20,9,2],[22,21,2,0],[22,21,8,2],[22,21,13,0],[22,21,18,2],[22,21,20,0],[22,21,20,2],[22,21,20,18],[23,4,3,2],[23,10,3,2],[23,15,9,2],[23,22,3,2],[23,22,9,2],[23,22,21,2],[23,22,21,20],[25,19,18,0],[25,19,18,2],[25,20,19,18],[25,21,20,0],[25,21,20,2],[25,21,20,18],[25,22,21,2],[25,22,21,20],[26,19,18,0],[26,19,18,2],[26,20,1,0],[26,20,2,0],[26,20,3,2],[26,20,8,2],[26,20,9,2],[26,20,13,0],[26,20,18,0],[26,20,18,2],[26,20,19,18],[26,21,20,0],[26,21,20,2],[26,21,20,18],[26,22,21,2],[26,22,21,20],[26,25,21,20],[27,19,18,2],[27,20,1,0],[27,20,2,0],[27,20,3,2],[27,20,8,2],[27,20,9,2],[27,20,13,0],[27,20,18,0],[27,20,18,2],[27,20,19,18],[27,21,2,0],[27,21,8,2],[27,21,13,0],[27,21,18,2],[27,21,20,2],[27,22,21,2],[27,26,21,20],[28,20,3,2],[28,20,9,2],[28,21,2,0],[28,21,8,2],[28,21,13,0],[28,21,18,2],[28,21,20,0],[28,21,20,2],[28,21,20,18],[28,22,3,2],[28,22,9,2],[28,25,21,20],[28,26,21,20],[29,22,3,2],[29,22,9,2],[29,22,21,2],[29,22,21,20],[29,28,21,20],[31,18,1,0],[31,18,2,0],[31,18,3,2],[31,18,8,2],[31,18,9,2],[31,18,13,0],[31,20,18,0],[31,20,18,2],[31,21,18,2],[31,21,20,18],[31,26,19,18],[31,26,20,0],[31,26,20,2],[31,26,20,18],[31,26,21,20],[31,27,20,18],[32,18,2,0],[32,18,8,2],[32,18,13,0],[32,20,18,0],[32,20,18,2],[32,21,18,2],[32,26,19,18],[32,26,20,0],[32,26,20,2],[32,26,20,18],[32,26,21,20],[32,27,20,2],[32,27,21,2],[33,18,3,2],[33,18,9,2],[33,21,18,2],[33,21,20,18],[33,26,21,20],[33,27,20,0],[33,27,20,2],[33,27,20,18],[33,27,21,2],[33,28,21,20],[34,28,21,2],[34,28,21,20],[36,2,1,0],[36,3,2,0],[36,4,3,2],[36,7,1,0],[36,7,3,2],[36,8,1,0],[36,8,2,0],[36,8,3,2],[36,9,2,0],[36,10,3,2],[36,13,2,0],[36,13,8,2],[36,14,2,0],[36,14,8,2],[36,15,9,2],[36,18,1,0],[36,18,2,0],[36,18,3,2],[36,18,8,2],[36,18,9,2],[36,18,13,0],[36,19,18,0],[36,19,18,2],[36,20,1,0],[36,20,2,0],[36,20,3,2],[36,20,8,2],[36,20,9,2],[36,20,13,0],[36,20,18,0],[36,20,18,2],[36,20,19,18],[36,21,2,0],[36,21,8,2],[36,21,13,0],[36,21,18,2],[36,21,20,0],[36,21,20,2],[36,21,20,18],[36,22,3,2],[36,22,9,2],[36,22,21,2],[36,22,21,20],[36,25,19,18],[36,25,21,20],[36,26,19,18],[36,26,20,0],[36,26,20,2],[36,26,20,18],[36,26,21,20],[36,27,20,0],[36,27,20,2],[36,27,20,18],[36,27,21,2],[36,28,21,2],[36,28,21,20],[36,31,18,0],[36,31,18,2],[36,31,20,18],[36,31,26,20],[36,32,18,2],[36,32,20,18],[36,32,26,20],[36,33,27,20],[37,3,2,0],[37,7,3,2],[37,8,3,2],[37,9,2,0],[37,10,3,2],[37,14,2,0],[37,14,8,2],[37,18,3,2],[37,18,9,2],[37,20,3,2],[37,20,9,2],[37,21,2,0],[37,21,8,2],[37,21,13,0],[37,21,18,2],[37,21,20,0],[37,21,20,2],[37,21,20,18],[37,22,3,2],[37,22,9,2],[37,25,21,20],[37,26,21,20],[37,27,20,0],[37,27,20,2],[37,27,20,18],[37,27,21,2],[37,28,21,20],[37,32,18,2],[37,32,20,18],[37,32,26,20],[37,36,1,0],[37,36,2,0],[37,36,3,2],[37,36,5,0],[37,36,6,5],[37,36,8,2],[37,36,9,2],[37,36,11,5],[37,36,12,5],[37,36,13,0],[37,36,16,0],[37,36,18,0],[37,36,18,2],[37,36,18,5],[37,36,19,18],[37,36,20,0],[37,36,20,2],[37,36,20,5],[37,36,20,18],[37,36,21,2],[37,36,21,5],[37,36,21,20],[37,36,23,0],[37,36,23,5],[37,36,23,18],[37,36,24,5],[37,36,24,23],[37,36,26,20],[37,36,27,20],[37,36,29,23],[37,36,30,23],[37,36,31,18],[37,36,34,18],[38,4,3,2],[38,10,3,2],[38,15,9,2],[38,22,3,2],[38,22,9,2],[38,22,21,2],[38,22,21,20],[38,28,21,2],[38,28,21,20],[38,33,27,20],[38,37,3,2],[38,37,9,2],[38,37,21,2],[38,37,21,20],[38,37,27,20],[38,37,36,0],[38,37,36,2],[38,37,36,5],[38,37,36,18],[38,37,36,20],[38,37,36,23],[39,37,36,5],[39,37,36,23],[39,38,37,36],[40,2,1,0],[40,8,1,0],[40,8,2,0],[40,8,3,2],[40,13,2,0],[40,13,8,2],[40,14,2,0],[40,14,8,2],[40,18,2,0],[40,18,8,2],[40,18,13,0],[40,19,18,2],[40,20,1,0],[40,20,2,0],[40,20,3,2],[40,20,8,2],[40,20,9,2],[40,20,13,0],[40,20,18,0],[40,20,18,2],[40,20,19,18],[40,21,2,0],[40,21,8,2],[40,21,13,0],[40,21,18,2],[40,21,20,2],[40,22,21,2],[40,26,19,18],[40,26,20,0],[40,26,20,2],[40,26,20,18],[40,26,21,20],[40,27,20,2],[40,27,21,2],[40,28,21,2],[40,31,18,0],[40,31,18,2],[40,31,20,18],[40,31,26,20],[40,32,18,2],[40,32,20,18],[40,32,26,20],[40,36,2,0],[40,36,8,2],[40,36,13,0],[40,36,18,2],[40,36,20,0],[40,36,20,2],[40,36,20,18],[40,36,21,2],[40,36,26,20],[40,36,31,18],[40,37,3,2],[40,37,9,2],[40,37,21,2],[40,37,21,20],[40,37,27,20],[40,37,36,0],[40,37,36,2],[40,37,36,5],[40,37,36,18],[40,37,36,20],[40,37,36,23],[40,38,37,36],[41,22,21,2],[41,28,21,2],[41,37,3,2],[41,37,9,2],[41,37,21,2],[41,37,21,20],[41,37,27,20],[41,37,36,0],[41,37,36,2],[41,37,36,5],[41,37,36,18],[41,37,36,20],[41,37,36,23],[42,37,36,5],[42,37,36,23],[42,38,37,36],[43,3,2,0],[43,7,3,2],[43,8,3,2],[43,9,2,0],[43,10,3,2],[43,14,2,0],[43,14,8,2],[43,18,3,2],[43,18,9,2],[43,20,3,2],[43,20,9,2],[43,21,2,0],[43,21,8,2],[43,21,13,0],[43,21,18,2],[43,21,20,0],[43,21,20,2],[43,21,20,18],[43,22,3,2],[43,22,9,2],[43,25,21,20],[43,26,21,20],[43,27,20,0],[43,27,20,2],[43,27,20,18],[43,27,21,2],[43,28,21,20],[43,32,18,2],[43,32,20,18],[43,32,26,20],[43,36,1,0],[43,36,2,0],[43,36,3,2],[43,36,8,2],[43,36,9,2],[43,36,13,0],[43,36,18,0],[43,36,18,2],[43,36,19,18],[43,36,20,0],[43,36,20,2],[43,36,20,18],[43,36,21,2],[43,36,21,20],[43,36,26,20],[43,36,27,20],[43,36,31,18],[43,37,3,2],[43,37,9,2],[43,37,21,2],[43,37,21,20],[43,37,27,20],[43,41,37,36],[44,41,37,36],[45,4,3,2],[45,10,3,2],[45,15,9,2],[45,22,3,2],[45,22,9,2],[45,22,21,2],[45,22,21,20],[45,28,21,2],[45,28,21,20],[45,33,27,20],[45,37,3,2],[45,37,9,2],[45,37,21,2],[45,37,21,20],[45,37,27,20],[45,37,36,0],[45,37,36,2],[45,37,36,5],[45,37,36,18],[45,37,36,20],[45,37,36,23],[45,40,2,0],[45,40,8,2],[45,40,13,0],[45,40,18,2],[45,40,20,0],[45,40,20,2],[45,40,20,18],[45,40,21,2],[45,40,26,20],[45,40,31,18],[45,40,36,2],[45,40,36,20],[45,40,37,36]]]
def count (k : Nat) : Nat := (layerData[k]!).size
def layer (k j : Nat) : List Nat := (layerData[k]!)[j]!
def routeData : Array (Array Nat) := #[#[0x933a6e933a699337e9933a649337e4933564933a5f9337df93355f9332df7339dc73375c7334dc73325c732fdc7339d97337597334d9733259732fd9532ed97339d67337567334d6733256732fd6532ed6532d563339d33337533334d3333253332fd33339d03337503334d0333250332fd0132a503339cd33374d3334cd33324d332fcd132a4d1328cd],#[0x8cce9ba333a698ccdfa6333a648ccdf923335648cce97e3337df8ccd57e3332df4cce77133375c4ccd37133325c4ccbf713339d94ccdd653334d94ccc965332fd934cbb653339d64ccdd593334d64ccc959332fd634cbb58d32d562cce754b337552ccd354b332552ccbf543339d00ccdd403334d00ccc940332fd004cab403339cd0ccdd343334cd0ccc934332fcd04cab34000000,0xb4cebbed33aeab4ce1aad33ae5b4ce196d335e594ce97e5337df94cd57e5332df64ce9719337dc64cd5719332dc54cbf71933a5964cdf6593355964ccb65532fd93ccbb65933a5664cdf5993355664ccb59532fd63ccbb58f32d5624ce9509337d424cd5509332d41ccbf50933a5124cdf4493355124ccb44732fd12c9ab44533a4d14cdf3453354d14ccb340000000cca9343328cd,0x9cce9ba733a699ccdfa6733a649ccdf927335649cce97e7337df9ccd57e7332df84ce77a13375e84cd37a13325e84cbf797339d95ccdd657334d95ccc965732fd944cbd657339d65ccdd597334d65ccc959732fd644cbd580000003cce74cf337533ccd34cf332533ccbf4cf339d03ccdd40f334d03ccc940f32fd034ca940f339cd3ccdd34f334cd3ccc934f32fcd34ca934d328cd,0xbccebbef33aeabcce1aaf33ae5bcce196f335e5a4ce97e9337dfa4cd57e9332df7cce975f337dd7ccd575f332dd74cbf75f33a5a7ccdf69f3355a7cccb69d32fda845bd69b33a566ccdf59b335566cccb580000005ccbb59732d56643e94d90f7d3643d54d90f2d354cbf4d90fa50643df4190f550643cb41532fd04cca94190fa4d643df3590f54d643cb35532fcd4cca9353328cd,0xc4cedc3133b6bc4ce3aeb33ae4acce192b335e4acceb7eb3385faccd77c000000badeb72eb785cbadd77293325ca4cbf72eb7ad9bade166eb75d9a4cc966932fd99ccbb66eb7ad6bade15aeb75d6a4cc95a932fd69ccbb5a732d56b2deb4ecb7853b2dd74e53325394cbf4ecb7ad0b2de142cb75d094cc942532fd08cca942cb7acdb2de136cb75cd94cc936532fcd8cca9363328cd],#[0x8133a6e8133a6981337e98133a6481337e481335648133a5f81337df813355f81332df2f339dc2f3375c2f334dc2f3325c2f32fdc2f339d92f337592f334d92f332592f32fd91f32ed92f339d62f337562f334d62f332562f32fd61f32ed61f32d560b339d40b337540b334d40b332540b32fd40b339d10b337510b334d10b332510b32fd10732ad101339cd013374d01334cd013324d0132fcd00000000000000,0xbb33aefbb33aeabb3386abb33ae5bb33865bb335e58333a5f83337df833355f83332df4133a5c41337dc413355c41332dc3132fdc4133a5941337d9413355941332d93132fd92132ed94133a5641337d6413355641332d63132fd62132ed62132d561933a5519337d5193355519332d51532fd51133a5111337d1113355111332d10d32fd10b2ead10333a4d03337cd033354d03332cd00000000132acd0000000,0xd733b70d733b6bd7338eba333ae4a333864a3335e4a333adfa33385fa3335df85332df4f33adc4f3385c4f335dc333325c3332fdc4f33ad94f338594f335d933332593332fd92332ed94f33ad64f338564f335d633332563332fd62332ed62332d561333ad4133385413335d40f332540f32fd41333ad1133385113335d10f332510f32fd10932ad10533acd053384d05335cd000000000000000332a4d03328cd,0xbd33aefbd33aeabd3386abd33ae5bd33865bd335e58733a5f87337df873355f87332df4333a5c43337dc433355c43332dc3532fdc4333a5943337d9433355943332d93532fd92532ed94333a5643337d6433355643332d63532fd62532ed62532d561b33a551b337d51b335551b332d51732fd50f33a500f337d00f335500f332d00000000152aad00f33a4d0f337cd0f3354d0f332cd0000000152aacd0d328cd,0xd933b70d933b6bd9338eba50bae5a50b865a50b5e5a533adfa53385fa5335df89332df5133adc513385c51335dc370b2dc3732fdc5133ad9513385951335d9370b2d93732fd92732ed95133ad6513385651335d6370b2d63732fd62732ed62732d561d33ad51d338551d335d51b072d51b2afd512d7ad112d785112d75d100000000f2efd11906ad112b7acd12b784d12b75cd0f0f2cd0000000192aacd11328cd,0xbf33aefbf33aeabf3386abf33ae5bf33865bf335e58b33a5f8b337df8b3355f8b332df4533a5c45337dc453355c45332dc3932fdc4533a5945337d9453355945332d93932fd92932ed94533a5645337d6453355645332d63932fd62932ed62932d560923a5509237d5092355509232d50000000190fa50190f7d0190f550190f2d01532fd00b2aad0190fa4d190f7cd190f54d190f2cd1532fcd0b2aacd0000000,0x8d33a6e8d33a698d337e98d33a648d337e48d335648d33a5f8d337df8d3355f8d332df71339de713375e71334de713325e7132fde3b339d93b337593b334d93b332593b32fd92b32f593b339d63b337563b334d63b332563b32fd62b32f56000000029339d5293375529334d529332552932fd521339d0213375021334d021332502132fd01f32ad021339cd213374d21334cd213324d2132fcd1f32acd0000000,0xc133aefc133aeac13386ac133ae5c133865c1335e58f33a5f8f337df8f3355f8f332df7933a5e79337de793355e79332de7332fde4733a5947337d9473355947332d93d32fd92d32f594733a5647337d6473355647332d63d32fd62d32f5600000002733a5427337d4273355427332d42532fd42733a5127337d1273355127332d12532fd12926ad12333a4d23337cd233354d23332cd00000002132a4d21328cd,0x9133a6e9133a6991337e99133a6491337e491335649133a5f91337df913355f91332df5b339dd5b3375d5b334dd5b3325d5b32fdd5b339da5b3375a5b334da5b3325a5b32fda5732f5a3f339d63f337563f334d63f332563f32fd6000000000000002d339d32d337532d334d32d332532d32fd32d339d02d337502d334d02d332502d32fd02b32a502d339cd2d3374d2d334cd2d3324d2d32fcd2b32a4d2b328cd,0xc333aefc333aeac33386ac333ae5c333865c3335e59333a5f93337df933355f93332df6533a5d65337dd653355d65332dd5d32fdd6533a5a65337da653355a65332da5d32fda7116f5a4933a5649337d6493355649332d600000003b32ed63b32d56450fa55450f7d5450f555450f2d53932fd5410fa50410f7d0410f550410f2d03132fd02f32ad0410fa4d410f7cd410f54d410f2cd3132fcd2f32acd0000000,0xc533aefc533aeac53386ac533ae5c533865c5335e59533a5f95337df953355f95332df6733a5d67337dd673355d67332dd5f32fdd6733a5a67337da673355a67332da5f32fda7316f5a4b33a564b337d64b335564b332d600000003d32ed63d32d563733a5437337d4373355437332d43532fd43733a5137337d1373355137332d13532fd13926ad13333a4d33337cd333354d33332cd00000003132a4d31328cd,0xc733aefc733aeac73386ac733ae5c733865c7335e59733a5f97337df973355f97332df7b33a5e7b337de7b3355e7b332de7532fde6933a5a69337da693355a69332da6132fda5b1ef5a4d33a564d337d64d335564d332d600000003f32f560000000470fa53470f7d3470f553470f2d33d32fd3470fa50470f7d0470f550470f2d03d32fd03b32a50470fa4d470f7cd470f54d470f2cd3d32fcd3b32a4d3b328cd,0xdb33b70db33b6bdb338ebc933ae5c933865c9335e5a733adfa73385fa7335df99332df6d33add6d3385d6d335dd6b332dd671efdd6d33ada6d3385a6d335da6b332da671efda7916f5a5333ad6533385653335d600000004b32fd64732ed64732d5650efad450ef85450ef5d4370b2d44332fd450efad150ef85150ef5d1370b2d14332fd14526ad14eb7acd4eb784d4eb75cd330f2cd00000004132a4d41328cd,0xdd33b70dd33b6bdd338eba933ae4a933864a9335e4a933adfa93385fa9335df9b332df6f33add6f3385d6f335dd633325d6332fdd6f33ada6f3385a6f335da633325a6332fda5932f5a5533ad6553385655335d6000000000000004d32ed64d32d5652b7ad352b785352b75d34b332534b32fd352b7ad052b785052b75d04b332504b32fd04932a5052b7acd52b784d52b75cd4b3324d4b32fcd4932a4d49328cd,0xcb33aefcb33aeacb3386acb33ae5cb33865cb335e59d33a5f9d337df9d3355f9d332df7d33a5e7d337de7d3355e7d332de7732fde6333a5963337d9633355963332d90000000751af596333a5663337d6633355663332d60000000751af566132d566b0fa536b0f7d36b0f5536b0f2d35f32fd36b0fa506b0f7d06b0f5506b0f2d05f32fd05d32a506b0fa4d6b0f7cd6b0f54d6b0f2cd5f32fcd5d32a4d5d328cd,0xdf33b70df33b6bdf338ebaaffae5aaff865aaff5e5ab33adfab3385fab335df9f332df7f33ade7f3385e7f335de7cf72de7d1afde6ec7ada6ec785a6ec75da0000000631efda7af6f5a6eefad66eef8566eef5d6630f2d600000007b1af566932d566cb7ad36cb78536cb75d366ff2d36732fd36cb7ad06cb78506cb75d066ff2d06732fd06532a506cb7acd6cb784d6cb75cd66ff2cd6732fcd6532a4d65328cd,0xcd33aefcd33aeacd3386acd33ae5cd33865cd335e5a133a5fa1337dfa13355fa1332df5913a5e59137de591355e59132de00000007b0fa597b0f7d97b0f5597b0f2d97532fd95b1af597b0fa567b0f7d67b0f5567b0f2d67532fd65b1af560000000790fa53790f7d3790f553790f2d37332fd3790fa50790f7d0790f550790f2d07332fd07132a50790fa4d790f7cd790f54d790f2cd7332fcd7132a4d71328cd,0xe133b70e133b6be1338ebad33ae4ad33864ad335e4ad33adfad3385fad335df0000000c2b7adcc2b785cc2b75dc933325c9332fdcc2b7ad9c2b7859c2b75d993332599332fd98d32ed9c2b7ad6c2b7856c2b75d693332569332fd68d32ed68d32d56beb7ad5beb7855beb75d58b332558b32fd5bab7ad0bab7850bab75d083332508332fd08132ad0bab7acdbab784dbab75cd833324d8332fcd8132acd0000000,0xe333b70e333b6be3338ebcf33ae5cf33865cf335e5af33adfaf3385faf335df0000000a6efadca6ef85ca6ef5dc99332dc9532fdca6efad9a6ef859a6ef5d999332d99532fd98f32ed9a6efad6a6ef856a6ef5d699332d69532fd68f32ed68f32d56a4efad4a4ef854a4ef5d489332d48732fd4a4efad1a4ef851a4ef5d189332d18732fd18b26ad1a2efacda2ef84da2ef5cd85332cd00000008332a4d83328cd,0xe533b70e533b6be5338ebb333ae4b333864b3335e4b333adfb33385fb3335df0000000ccb7adeccb785eccb75dea13325ea132fdec6b7ad9c6b7859c6b75d997332599732fd99132f59c6b7ad6c6b7856c6b75d697332569732fd69132f560000000c0b7ad3c0b7853c0b75d38f332538f32fd3c0b7ad0c0b7850c0b75d08f332508f32fd08d32a50c0b7acdc0b784dc0b75cd8f3324d8f32fcd8d32a4d8d328cd,0xe733b70e733b6be7338ebd133ae5d133865d1335e5b533adfb53385fb5335df0000000aaefaddaaef85daaef5dd9f332dd9d32fddaaefadaaaef85aaaef5da9f332da9d32fdaa116f5aa8efad6a8ef856a8ef5d69b332d600000009732ed69732d56c8b7ad3c8b7853c8b75d3990f2d39532fd3c8b7ad0c8b7850c8b75d0990f2d09532fd09332a50c8b7acdc8b784dc8b75cd990f2cd9532fcd9332a4d93328cd,0xe933bf1d533b6ad5338ead533b65d5338e5d3335e5b933b5fb9338df00000000000000b733b5cb7338dcd10f55cd10f2dcb532fdcb733b59b7338d9d10f559d10f2d9b532fd9b332ed9b733b56b7338d6d10f556d10f2d6b532fd6b332ed6b332d56b133b53b1338d3cf0f553cf0f2d3af32fd3b133b50b1338d0cf0f550cf0f2d0af32fd0ad32a50b133b4db1338cdcf0f54dcf0f2cdaf32fcdad32a4dad328cd,0xeb33bf1b077b6ab0778eab077b65b0778e50000000e26bb5fe26b8dfcf3355fcf332dfda6bb5cda6b8dcc93355cc9332dcc532fdcda6bb59da6b8d9c933559c9332d9c532fd9c132ed9da6bb56da6b8d6c933556c9332d6c532fd6c132ed6c132d56d86bb54d86b8d4a50b554a50b2d4bd32fd4d86bb51d86b8d1a50b551a50b2d1bd32fd1bf26ad1d66bb4dd66b8cda30f54da30f2cd0000000bb32a4dbb328cd,0xed33bf1b677b6ab6778eab677b65b6778e50000000e66bb5fe66b8dfd13355fd1332dfde6bb5dde6b8ddaaff55daaff2ddcb32fddde6bb5ade6b8daaaff55aaaff2dacb32fdacd16f5adc6bb56dc6b8d6a90f556a90f2d60000000c732ed6c732d56da3bb53da3b8d3a70f553a70f2d3c532fd3da3bb50da3b8d0a70f550a70f2d0c532fd0c332a50da3bb4dda3b8cda70f54da70f2cdc532fcdc332a4dc3328cd,0xe81fbf0e81fbeb0000000e82fbe4d4ef864d4ef5e4e82fbdfd4ef85fd4ef5df0000000ec03bdce64785ce6475dce73325ce732fdcec03bd9e647859e6475d9e733259e732fd9e532ed9ec03bd6e647856e6475d6e733256e732fd6e532ed6e532d56ea03bd3e247853e2475d3e333253e332fd3ea03bd0e247850e2475d0e333250e332fd0e132a50ea03bcde24784de2475cde33324de332fcde132a4de1328cd],#[0x17499d77ae933aea5d2670d4ba4ceb957499c32ae9335e5376674be6eccdf7cdd99aaf9bb332df12a674b8254cdf704a99aae095332dc0ce65fb8254ce9644a99bec8953355912a665b219ccbf641e9976c89533a5612a66fac254cd5584a9996b06732fd607a65dac0f4cb5580a99d2a015337d402a66aa8054ccb5006997ea01533a5102a66fa2054cd5440a9996880d32fd100e655a2004ce9340099be68013354d0026659a00000000000000000000000,0x1c499db838933b6b712671d68ecceb911d99c3223b335e4476675be8ecce17d1d99aef9bd332df17e675b82fcce1705f99aee0693325c0d265fb82fcceb645f99c2c8bf335d90d2664b21a4cbf641f9976c8bf33ad617e670ac2fccd758349992b06932fd607e65dac0fccb5581999d6a8333385506666baa08ccc95411997ea81933ad1032670a2064cd744079992880f32fd1012655a200cceb340199c26803335cd0000000000000000009956680000000,0x1fa99df8ab933b69572671d2ae4ced915c99c721bf33564572676beae4ce37cdf99aaf9bf332df1c6676b838cce3703599a6e06b3325c0d665fb838cced647199c6c86b334d90d6664b21accbf64209976c8e333b561c6671ac1accd358359992b06b32fd608265dac104cb5580f99daa01f338d4022669a8044cc95008997ea01f33b5103e671a2044cd344089992881132fd1016655a2014ced340299c668000000000000000000000000199526803328cd,0xe099d371c133a6938266fd2704ce990e099bf21c133564382674be704cdf7ce099aaf9c1332df0da673b81b4cdd703699a6e06d3325c0da65fb81b4ce7643699bac86d334d90da664b21b4cbf64219976c86d339d60da66eac1b4cd358369992b06d32fd608665dac10ccb5580399ce98073375300e669a601ccc94c03997e9807339d000e66ea001ccd340039992800732fd00000000001cce7340399ba6807334cd00e6649a01ccbf34000000000000000,0x1c599db838b33b6b716671d68f4ceb911e99c3223d335e447a675be8f4ce17d1e99aef9c3332df182675b8304ce1706099aee06f3325c0de65fb8304ceb646099c2c8c1335d90de664b21bccbf64229976c8c133ad6182670ac304cd758379992b06f32fd608a65dac114cb5580d99d6a01b3385403666ba804ccc95009997ea01b33ad1036670a206ccd744099992881332fd10000000002cceb340599c2680b335cd00000000000000000499526809328cd,0x17599d77aeb33aea5d6670d4bacceb957599c32aeb335e538a674be714cdf7ce299aaf9c5332df12e674b825ccdf704b99aae097332dc0e265fb825cce9644b99bec8973355912e665b21c4cbf64239976c89733a5612e66fac25ccd5584b9996b07132fd608e65dac11ccb5581699d2a82d337d505a66aaa0b4ccb5412997ea8092fa510125efa2024bd54404979688000000000e5d5a20543e9340a87be68150f54d02a1e59a034cbf34000000000000000,0x17699d77aed33aea5da670d4bb4ceb957699c32aed335e538e674be71ccdf7ce399aaf9c7332df132674b8264cdf704c99aae099332dc0e665fb8264ce9644c99bec89933559132665b21cccbf64249976c89933a5613266fac264cd5584c9996b07332fd609265dac124cb5581799d2a82f337d505e66aaa0bcccb5413997ea80f33a5001e66fa003ccd54007999680000000001a655a003cce9340799be680f3354d01e6659a00000000069956680000000,0x1c699db838d33b6b71a671d6bbcceb957799c32aef335e547e675be8fcce17d1f99aef9c9332df186675b830cce1706199aee09b332dc0ea65fb830cceb646199c2c8c3335d9136665b21d4cbf64259976c8c333ad6186670ac30ccd7584d9996b07532fd609665dac12ccb5581a99d6a8353385506a66baa0c4ccb5414997ea81d33ad103a670a2074cd7440b9996880000000026655a2044ceb340899c26811335cd0000000000000000119556680f328cd,0x1c799db838f33b6b71e671d69042eb952085c32a410b5e5482675be904ce17d2099aef9cb332df18a675b8314ce1706299aee0770b2dc0ee65fb8314ceb646299c2c8c5335d90ee165b21dccbf64269976c8c533ad618a670ac314cd7583b8596b07732fd609a65dac134cb5581b99d6a8373385506e66baa0ac2cb5415997ea818d7ad1031af0a20635d744000000000f2efd102a155a2063beb340c77c26818ef5cd01e1e59a000000000a9956680000000,0x1fb99df8b9133b6b722671d6aecced915d99c72243335e4576676beaecce37d2199aef9cd332df1ca676b8394ce3706399aee0793325c0f265fb8394ced647299c6c8c7335d90f2664b21e4cbf64279976c8e533b561ca671ac31ccd7583c9992b07932fd609e65dac13ccb5581d99daa83b338d507266baa0d4ac9541a957ea82133b51042671a2000000000e9992881d32fd1036655a2078eed340f1dc66810b75cd00000000000000001995566819328cd,0x17899d77af133aea5e2670d4bc4ceb957899c32af1335e539e674be73ccdf7ce799aaf9cf332df13a674b8274cdf704e99aae09d332dc0f665fb8274ce9644e99bec89d3355913a665b21eccbf64289976c89d33a5613a66fac274cd5584e9996b07b32fd60a265dac144cb5580991d2a813237d502646aaa04c8cb54000000002b33a5105666fa20accd544159996882732fd104a5d5a208cce9341199be68233354d0466659a00000000069556680000000,0x17999d77af333aea5e6670d4bccceb957999c32af3335e53a2674be744cdf7ce899aaf9d1332df13e674b827ccdf704f99aae09f332dc0fa65fb827cce9644f99bec89f3355913e665b21f4cbf64299976c89f33a5613e66fac27ccd5584f9996b07d32fd60a665dac14ccb5581499d29829337d305266aa60a4ccb4c000000002933a5005266fa00a4cd54014999680000000004e654a00a4ce9341499be68293354d0526659a000000001399526827328cd,0x1c999db839333b6b726671d6bd4ceb957a99c32af5335e548a675be914ce17d2299aef9d3332df192675b8324ce1706499aee0a1332dc0fe65fb8324ceb646499c2c8c9335d9142665b21fccbf642a9976c8c933ad6192670ac324cd758509996b07f32fd60aa65dac154cb5580d67d6a81acf8550359ebaa0000000009917ea836efad106ddf0a20dbbd744158596882f32fd105a5d5a20cbbeb341977c26832ef5cd0461e59a000000000a9556680000000,0x1ca99db839533b6b72a671d6bdcceb957b99c32af7335e548e675be91cce17d2399aef9d5332df196675b832cce1706599aee0a3332dc10265fb832cceb646599c2c8cb335d9146665b2204cbf642b9976c8cb33ad6196670ac32ccd758519996b08132fd60ae65dac15ccb5581c67d6a838cf8550719ebaa0000000014917ea834efad0069df0a00d3bd740189996800000000056555a00d3beb341a77c26834ef5cd0626659a00000000159556682f328cd,0x1fc99df8abcabb6b579571d6af42ed955e85c729d6d35e557a676beaf4ce37ceb75aef9d7332df1ce676b839cce3704155aee0830b2dc10665fb839cced647399c6c882ab5d9106165b220ccbf642c9976c8e733b561ce671ac20aad758418596b08332fd60b265dac164cb5581d21daa83a438d5000000000d32cb541a737ea83a53b51074a71a20d24d74400000000352efd106da55a20e9aed341d35c66834af5cd06a1e59a000000001b75566837328cd,0xec99d371d933a693b266fd2764ce990ec99bf21d9335643b2674be764cdf7cec99aaf9d9332df2d2673bc5a4cdd78b499a6f1693325e2d265fbc214ce7644299bac885334d910a664b2214cbf642d997ac885339d610a66eac214cd358429992b08532fd60b665eac000000002399cea0473375408e669a811ccc95023997ea047339d108e66ea211ccd344239992884732fd1086655a20f4ce7341e99ba683d334cd07a6649a0f4cbf34000000000000000,0x17c99d77af933aea5f2670d4be4ceb957c99c32af9335e53b6674be76ccdf7ced99aaf9db332df312674bc624cdf78c499aaf189332de2d665fbc294ce9645299bec8a53355914a665b221ccbf642e997ac8a533a5614a66fac294cd558529996b08732fd60ba65eac000000002a99d2a855337d50aa66aaa154ccb5428997ea84d33a5109a66fa2134cd544269996884932fd108e5d5a20fcce9341f99be683f3354d07e6659a000000001e9956680000000,0x1cb99db839733b6b72e671d6924ceb912499c32249335e4492675be924ce17d2499aef9dd332df346675bc68cce178d199aef16d3325e2da65fbc334ceb646699c2c8cd335d9112664b2224cbf642f997ac8cd33ad619a670ac334cd758449992b08932fd60be65eac000000002799d6a04f3385409e66ba812ccc95025997ea04f33ad109e670a213ccd744259992884b32fd108a655a2104ceb342099c26841335cd00000000000000001f9952683f328cd,0x17d99d77afb33aea5f6670d4becceb957d99c32afb335e53be674be77ccdf7cef99aaf9df332df316674bc62ccdf78c599aaf18b332de2de65fbc29cce9645399bec8a73355914e665b222ccbf6430997ac8a733a5614e66fac29ccd558539996b08b32fd60c265eac000000002b99d2a857337d50ae66aaa15cccb5429997ea84b33a5009666fa012ccd5402599968000000000a2555a012cce9342599be684b3354d0966659a000000002895566849328cd,0x1cc99db839933b6b732671d692c2eb952585c32a4b0b5e5496675be92cce17d2599aef9e1332df34a675bc694ce178d299aef1710b2de2e265fbc33cceb646799c2c8cf335d911a165b2234cbf6431997ac8cf33ad619e670ac33ccd758468596b08d32fd60c665eac000000002c99d6a859338550b266baa15c1cb542b957ea84ed7ad109daf0a213b5d744000000004b2efd10aa0d5a213bbeb342777c2684eef5cd0961e59a000000002a9556684d328cd,0x17e99d77afd33aea5fa670d4bf4ceb957e99c32afd335e53c6674be78ccdf7cf199aaf9e3332df31a674bc634cdf78c699aaf18d332de2e665fbc2a4ce9645499bec8a933559152665b223ccbf6432997ac8a933a5615266fac2a4cd558549996b08f32fd60ca65eac000000002291d2a845237d508a46aaa1148cb5400000000550fa500aa1efa01543d5402a8796805132fd008e555a01543e9342a87be68550f54d0aa1e59a144cbf34239556680000000,0xf299d371e533a693ca66fd2794ce990f299bf21e5335643ca674be794cdf7cf299aaf9e5332df202673ba404cdd748099a6e9013325d20265fba404ce7688099bad101334da202664b4404cbf6878997ad091339d612266eac244cd358489992b09132fd600000000000000003299cea865337550ca669aa194cc95432997ea85d339d00ba66ea0174cd3402e9992805d32fd00b6655a0174ce7342e99ba685d334cd0ba6649a174cbf342d9956680000000,0x17f99d77aff33aea5fe670d4bfcceb957f99c32aff335e53ce674be79ccdf7cf399aaf9e7332df246674ba48ccdf749199aae923332dd20665fba48cce9689199bed1233355a246665b440ccbf6879997ad0ab33a5615666fac2accd558559996b09332fd600000000000000003199d2a063337d40c666aa818cccb5030997ea06333a510c666fa218ccd544319996886132fd10ca4d5a217cce9342f99be685f3354d0be6659a000000002e9952685d328cd,0x18099d77b0133aea602670d4c04ceb958099c32b01335e53d2674be7a4cdf7cf499aaf9e9332df24a674ba494cdf749299aae925332dd20a65fba494ce9689299bed1253355a24a665b4414cbf68b48b7ad0ad33a5615a66fac2b4cd558569996b0000000010a65dac214cb5584b87d2a0970f7d412e1eaa825c3cb5038997ea0970fa5112e1efa225c3d5444b8796887132fd10da655a22543e9344a87be68950f54d12a1e59a19ccbf34000000000000000,0x18199d77b0333aea606670d4c0cceb958199c32b03335e53d6674be7accdf7cf599aaf9eb332df24e674ba49ccdf749399aae927332dd20e65fba49cce9689399bed1273355a24e665b441ccbf68b58b7ad0af33a5615e66fac2bccd558579996b0000000010e65dac21ccb5583f99d2a87f337d50fe66aaa1fcccb543d997ea87733a510ee66fa21dccd5443b9996887332fd10e25d5a21a4ce9343499be68693354d0d26659a00000000339956680000000,0x1cd99db839b33b6b736671d6c14ceb958299c32b05335e549a675be934ce17d2699aef9ed332df28a675ba514ce174a299aee929332dd21265fba514ceb68a299c2d145335da252665b4424cbf68b68b7ad0d133ad61a2670ac344cd758589996b0000000011265dac224cb5583c99d6a079338540f266ba826c3cb503a997ea07933ad10f2670a21e4cd7444d8796887532fd10de655a21acceb343599c2686b335cd00000000000000003499526869328cd,0x18399d77b0733aea60e670d4c1cceb958399c32b07335e53de674be7bccdf7cf799aaf9ef332df256674ba4accdf749599aae92b332dd21665fba4acce9689599bed12b3355a256665b442ccbf68b78b7ad0b333a5616666fac2cccd558599996b0000000011665dac22ccb5584099d2a881337d510266aaa204ccb543e997ea87533a500ea66fa01d4cd5403a99968000000000f6555a01d4ce9343a99be68753354d0ea6659a000000003d95566873328cd,0x1ce99db839d33b6b73a671d6c24ceb958499c32b09335e549e675be93cce17d2799aef9f1332df28e675ba51cce174a399aee92d332dd21a65fba51cceb68a399c2d147335da25a665b4434cbf68b88b7ad0d333ad61a6670ac34ccd7585a9996b0000000011a65dac234cb5584199d6a8833385510666baa28c1cb5440957ea8c6d7ad118daf0a231b5d74400000000752efd11420d5a21e3beb343c77c26878ef5cd1361e59a000000003f95566877328cd,0x18599d77b0b33aea616670d4c2cceb958599c32b0b335e53e6674be7cccdf7cf999aaf9f3332df25e674ba4bccdf749799aae92f332dd21e65fba4bcce9689799bed12f3355a25e665b443ccbf68b98b7ad0b733a5616e66fac2dccd5585b9996b0000000011e65dac23ccb5583791d2a86f237d50de46aaa1bc8cb5400000000a10fa501421efa02843d540508796807b32fd00e2555a02843e9345087be68a10f54d1421e59a1eccbf34389556680000000,0x18699d77b0d33aea61a670d4c34ceb958699c32b0d335e53ea674be7d4cdf7cfa99aaf9f5332df31e674bc63ccdf78c799aaf18f332de2ea65fbc4c4ce9689899bed1313355a262665b4444cbf68808f7ad0b933a5617266fac2e4cd5585c9996b0000000012265eac000000005487d2a8a90f7d51521eaaa2a43cb5447997ea8a50fa5014a1efa02943d540528796808732fd010a655a02943e9345287be68a50f54d14a1e59a21ccbf34429956680000000,0x18799d77b0f33aea61e670d4c3cceb958799c32b0f335e53ee674be7dccdf7cfb99aaf9f7332df322674bc644cdf78c899aaf191332de2ee65fbc4ccce9689999bed1333355a266665b444ccbf68818f7ad0bb33a5617666fac2eccd5585d9996b0000000012665eac000000004699d2a08d337d411a66aa8234ccb5045997ea08d33a5111a66fa2234cd544469996888b32fd111e4d5a2224ce9344499be68893354d1126659a000000004399526887328cd,0x18899d77b1133aea622670d4c44ceb958899c32b11335e53f2674be7e4cdf7cfc99aaf9f9332df26a674ba4d4cdf749a99aae935332dd22a65fba4d4ce9689a99bed1353355a26a665b4454cbf687a997ad0bd33a5617a66fac2f4cd5585e9996b0000000000000000000000005587d298ab0f7d31561eaa62ac3cb4c49997e98ab0fa501561efa02ac3d540558796809332fd0122654a02ac3e9345587be68ab0f54d1561e59a24ccbf344899526891328cd,0x1cf99db839f33b6b73e671d6c4cceb958999c32b13335e54a2675be944ce17d2899aef9fb332df292675ba524ce174a499aee937332dd24e3dfba524ceb68a499c2d149335da26e665b449c7bf68c48b7ad0d533ad61aa670ac354cd75800000000af32fd614a65dac294cb5586477d6a8c8ef855191debaa284ccb544e997ea8c4efad1189df0a2313bd7443b8596889932fd112e5d5a22fbbeb345f77c268beef5cd0d21e59a000000004a9956680000000,0x1d099db83a133b6b742671d6c54ceb958a99c32b15335e54a6675be94cce17d2999aef9fd332df296675ba52cce174a599aee939332dd2563dfba52cceb68a599c2d14b335da272665b44ac7bf68c58b7ad0d733ad61ae670ac35ccd75800000000b332fd614e65dac29ccb5586577d6a8caef855195debaa28cccb544f997ea8c2efad0185df0a030bbd7404d999680000000013a555a030bbeb346177c268c2ef5cd1366659a000000004e95566899328cd,0x1d199db83a333b6b746671d6c5cceb958b99c32b17335e54aa675be954ce17d2a99aef9ff332df29a675ba534ce174a699aee93b332dd25e3dfba534ceb68a699c2d14d335da276665b44bc7bf68c68b7ad0d933ad61b2670ac364cd75800000000b732fd615265dac2a4cb5586073d6a8c0e7855181cebaa1bc0cb5400000000c8b7ad01916f0a0322dd7403f8796809d32fd012e555a0322deb34645bc268c8b75cd0fe1e59a274cbf344b9556680000000,0x1d299db83a533b6b74a671d6c64ceb958c99c32b19335e54ae675be95cce17d2b99aefa01332df34e675bc69cce178d399aef193332de2f265fbc53cceb68a799c2d14f335da27a665b44cc7bf68918f7ad0db33ad61b6670ac36ccd75800000000bb32fd615665eac000000006777d6a0ceef85419ddeba82342cb5053997ea0ceefad119ddf0a233bbd74446859688a732fd11524d5a2333beb346677c268ccef5cd1121e59a0000000052995268a5328cd,0x1d399db83a733b6b74e671d6964ceb912c99c32259335e44b2675be964ce17d2c99aefa03332df2a2675ba544ce174a899aee9173325d22e65fba544ceb68a899c2d151335da22e664b445ccbf687b997ad0dd33ad61ba670ac374cd75800000000000000017265dac2e4cb5586c5bd6a8d8b78551b16ebaa2dccc9545b997ea8d4b7ad01a96f0a0352dd74057999280af32fd015a655a0352deb346a5bc268d4b75cd15e6649a2bccbf34569956680000000,0x1d499db83a933b6b752671d6c6cceb958d99c32b1b335e54b6675be96cce17d2d99aefa05332df2a6675ba54cce174a999aee93f332dd23265fba54cceb68a999c2d153335da27e665b4464cbf687c997ad0df33ad61be670ac37ccd75800000000000000017665dac2eccb5586977d6a0d2ef8541a5deba82d4ccb5059997ea0d2efad11a5df0a234bbd7445a999688b332fd116e4d5a2343beb346877c268d0ef5cd1626659a0000000057995268af328cd,0x1d599db83ab33b6b756671d6974ceb912e99c3225d335e44ba675be974ce17d2e99aefa07332df352675bc6a4ce178d499aef17b3325e2f665fbc554ceb68aa99c2d155335da236664b446ccbf687d997ad0e133ad61c2670ac384cd75800000000000000017a65eac000000006d5bd698dab78531b56eba62eccc94c5d997e98dab7ad01b56f0a036add7405d999280bb32fd0172654a036adeb346d5bc268dab75cd1766649a2eccbf345c995268b9328cd,0x1fd99df8bad33b6b75a671d6afcced915f99c7225f335e457e676beafcce37d2f99aefa09332df2be676ba57cce374ab99aee9451f25d28a3dfba57cced68af99c6d157335da28a3e4b45147bf68d18b7ad0e933b561d2671ac00000000689992b0d132fd619a65dac334cb5587243daa0e4878d418e66ba830ccc95061997ea0e487b511c90f1a231ccd74461999288c332fd1182655a2388eed34711dc6686ab75cd00000000000000005f995268bf328cd,0x1fe99df8baf33b6b75e671d6b042ed956085c72a610b5e5582676beb04ce37d3099aefa0b332df2c2676ba584ce374ac99aee946fb2dd28e3dfba584ced68b099c6d159335da28df65b451c7bf68d28b7ad0eb33b561d6671ac00000000698596b0d332fd619e65dac33ccb5587343daa8e6878d510556baa32c1cb5465957ea8e453b511c8a71a21e25d74400000000c32efd11920d5a2391aed347235c66878b75cd1861e59a0000000064955668c5328cd,0x1ff99df8b6933b6a6d2671d4da4ced95b499c72b1d335e5586676beb0cce37d0699aafa0d332df2c6676ba58cce374a099aae941332dd23a65fba58cced68b199c6d1413355a282665b4474cbf687e997ad0ed33b561da671ac0000000000000000df32fd61b665dac36ccb5587535daa0ea6b8d41a616aa834c2cb506b997ea0ea6bb511d4d71a234c2d54469859688d732fd11b24d5a23a1aed347435c668d10f54d1a21e59a000000006a995268d5328cd,0x20099df8ac533b6958a671d2b14ced916299c7220f3356458a676beb14ce37d0799aafa0f332df2ca676ba594ce3748f99a6e91f3325d23e65fba594ced68b299c6d11f334da23e664b447ccbf687f997ad0ef33b561de671ac000000000000000000000001c265dac384cb558761dda98ec3b8d31be669a637ccc94c6f997e98ec3bb501d8771a037ccd3406f999280df32fd01ba654a03b0eed34761dc668df334cd1be6649a37ccbf346e995268dd328cd,0x10899d3721133a6942266fd2844ce9910899bf221133564422674be844cdf7d0899aafa11332df1ea673b83d4cdd707a99a6e0f53325c1ea65fb83d4ce7647a99bac8f5334d91ea664b23d4cbf6400000000f5339d61ea66eac3d4cd3587a9992b0f532fd600000000000000007999ce98f3337531e6669a63cccc94c79997e98f3339d01e666ea03cccd34079999280f332fd01e2654a03ccce7347999ba68f3334cd1e66649a3cccbf3478995268f1328cd,0x1d899db83b133b6b762671d698cceb913199c32263335e44c6675be98cce17d3199aefa13332df2b6675ba56cce174ad99aee9213325d24265fba56cceb68ad99c2d15b335da242664b4484cbf6800000000ff33ad61fe670ac3fccd7580000000000000001f665dac3eccb5587e5bd698fcb78531f96eba63e4cc94c7c997e98fcb7ad01f96f0a03f2dd7407c999280f932fd01ee654a03f2deb347e5bc268fcb75cd1f26649a3e4cbf347b995268f7328cd,0x18f99d77b1f33aea63e670d4c7cceb958f99c32b1f335e542a674be854cdf7d0a99aafa15332df32a674bc654cdf78ca99aaf195332de2fa65fbc3ec7e9687d8fbed0fb1f55a1f63e5b4000000007a8f7ad1350fa5626a1efac4d43d5589a8796b11532fd600000000000000009187d299230f7d32461eaa648c3cb4c81997e99230fa502461efa048c3d540918796810332fd0202654a048c3e9349187be69230f54d2461e59a40ccbf348099526901328cd,0x19099d77b2133aea642670d4c84ceb959099c32b21335e542e674be85ccdf7d0b99aafa17332df32e674bc65ccdf78cb99aaf197332de2fe65fbc45cce9648b99bec9173355922e665b200000000ba8d7ac91733a5622e66fac45ccd5588b9996b000000002ea35eac444cb5589d87d2a93b0f7d52761eaaa4ec3cb5487997ea9370fa5026e1efa04dc3d5409b8796810732fd020a655a04dc3e9349b87be69370f54d26e1e59a41ccbf34829956680000000,0x19199d77b2333aea646670d4c8cceb959199c32b23335e5432674be864cdf7d0c99aafa19332df332674bc664cdf78cc99aaf199332de30265fbc464ce9648c99bec91933559232665b200000000bb8d7ac91933a5623266fac464cd5588c9996b000000002ee35eac44ccb5588699d2a10d337d421a66aa8434ccb5085997ea10d33a5121a66fa2434cd544869996890b32fd121e4d5a2424ce9348499be69093354d2126659a000000008399526907328cd,0x19299d77b2533aea64a670d4c94ceb959299c32b25335e5436674be86ccdf7d0d99aafa1b332df336674bc66ccdf78cd99aaf19b332de30665fbc46cce9648d99bec91b33559236665b2000000008a997ac91b33a5623666fac46ccd5588d9996b0000000022a65eac000000009e87d2993d0f7d327a1eaa64f43cb4c89997e993d0fa5027a1efa04f43d5409e8796811332fd0222654a04f43e9349e87be693d0f54d27a1e59a44ccbf348899526911328cd,0x1d999db83b333b6b766671d6c9cceb959399c32b27335e54ca675be994ce17d3299aefa1d332df356675bc6acce178d599aef19d332de30a65fbc574ceb68ae99c2d15d335da286665b40000000090997ad11f33ad623e670ac47ccd7580000000000000002f635eac46ccb558a05bd69940b78532816eba64fc3cb4c8c997e9940b7ad02816f0a0502dd7409f8796811932fd022e654a0502deb34a05bc26940b75cd27e1e59a464cbf348b99526917328cd,0x1da99db83b533b6b76a671d699bfeb95337fc32a66ff5e54ce675be99cce17d3399aefa1f332df35a675bc6b4ce178d699aef196f72de32e35fbc5431eb68a863c2d150c75da0000000045c7bf68c77b7ad150efad62a1df0ac543bd7588b8796b0000000031e35eac4c4cb558a65bd6a94cb78552996ebaa4bbfcb5497997ea948b7ad02916f0a0522dd740937f96812732fd024a655a0522deb34a45bc26948b75cd24dfe59a49ccbf34929956680000000,0x1db99db83b733b6b76e671d6ca4ceb959499c32b29335e54d2675be9a4ce17d3499aefa21332df35e675bc6bcce178d799aef19f332de33235fbc4747eb688e8fc2d11d1f5da000000004647bf68bc8b7ad152efad62a5df0ac54bbd7589f9996b0000000032235eac4cccb558a377d6a146ef85428ddeba84b4ccb5095997ea146efad128ddf0a251bbd744969996892b32fd125e4d5a2513beb34a277c26944ef5cd2526659a000000009399526927328cd,0x1dc99db83b933b6b772671d69abfeb95357fc32a6aff5e54d6675be9acce17d3599aefa23332df362675bc6c4ce178d899aef186ff2de30e65fbc5531eb68aa63c2d154c75da0000000046c7bf689a7f7ad154efad62a9df0ac553bd7588d8796b0000000026a65eac00000000a75bd6994eb785329d6eba64cbfcb4c99997e994eb7ad029d6f0a053add740997f96813332fd0262654a053adeb34a75bc2694eb75cd265fe59a4cccbf349899526931328cd,0x1dd99db83bb33b6b776671d6cacceb959599c32b2b335e54da675be9b4ce17d3699aefa25332df366675bc6ccce178d999aef1a1332de33e25fbc504ceb64a099c2c941335d9000000004fccbf64c98d7ac94133ad6282670ac504cd758000000013f32fd632635eac4f4cb558ac77d6a158ef8542b1deba84342cb509c997ea158efad12b1df0a2563bd744868596893932fd12764d5a255bbeb34ab77c26956ef5cd2121e59a000000009b99526937328cd,0x20199df8b6ae3b6b6d5c71d6dacced95b599c72b2d335e558e676beb1cce37d1371aefa27332df36e676bc6dcce378d96faef1b31b2de35e25fbc589eed68b13dc6d000000002823e5b454b8bf68d36f7ad16287b562c50f1ac503bd758000000015332fd634e35eac53ccb558b035daa1606b8d428d46ba851c2cb50a5997ea1606bb512c0d71a251a8d744a38596894b32fd129a4d5a2579aed34af35c66944a75cd28a1e59a00000000a499526949328cd,0x20299df8bbd33b6b77a671d6b24ced916499c7226f335e4592676beb24ce37d3799aefa29332df372676bc6e4ce378da99aef1ab1b25e35635fbc59cced68b399c6d000000002ba664b4574cbf68ad997ad16487b562c90f1ac47add75800000000000000035235eac554cb558b11dda99623b8d32396eba654ccc94ca9997e99623bb502c4771a0472dd740a99992815332fd02a2654a0588eed34b11dc6691cb75cd2a66649a54ccbf34a899526951328cd,0x19799d77b2f33aea65e670d4cbcceb959799c32b2f335e5456674be8accdf7d1599aafa2b332df1ee274bc3dc4df787b89aaf0f7132de0000000063c3e964c787bec98f0f55931e1e5b25d4cbf64808d7ac98f0fa5631e1efac63c3d558c78796b17532fd620235eac00000000c687d2a98d0f7d531a1eaaa6343cb54b9997ea9890fa503121efa06243d540c48796816b32fd02d2655a06243e934c487be69890f54d3121e59a5accbf34b49956680000000,0x19899d77b3133aea662670d4cc4ceb959899c32b31335e545a674be8b4cdf7d1699aafa2d332df1f2274bc3e44df787c89aaf0f9132de000000005e4ce964bc99bec979335592f2665b25dccbf64818d7ac97933a562f266fac5e4cd558bc9996b17732fd620635eac00000000b899d2a171337d42e266aa85c4ccb50b7997ea17133a512e266fa25c4cd544b89996896f32fd12e64d5a25b4ce934b699be696d3354d2da6659a00000000b59952696b328cd,0x19999d77b3333aea666670d4cccceb959999c32b33335e545e674be8bccdf7d1799aafa2f332df242274bc4844df789089aaf121132de0000000061cce968c399bed1873355a30e665b460ccbf68be8f7ad17b33a562f666fac5eccd558bd9996b0000000022a35eac00000000c987d299930f7d33261eaa664c3cb4cbb997e99930fa503261efa064c3d540c98796817732fd02ea654a064c3e934c987be69930f54d3261e59a5dccbf34ba99526975328cd,0x19a99d77b3533aea66a670d4cd4ceb959a99c32b35335e5462674be8c4cdf7d1899aafa31332df30a674b8614cdf70c299aae185332dc00000000614ce964c299bec9853355930a665b200000000c19976c98533a5630a66fac614cd558c29996b0000000030665dac60ccb558d087d299a10f7d33421eaa66843cb4cc0997e99a10fa503421efa06843d540d08796818132fd02fe654a06843e934d087be69a10f54d3421e59a604cbf34bf9952697f328cd,0x1df99db83bf33b6b77e671d6cdcceb959b99c32b37335e54e2675be9c4ce17d3899aefa33332df1fa275bc3f44e1787e89aef000000001f225fbc69bbeb64d377c2c9a6ef5d9326665b2644cbf64918d7ac9a6efad634ddf0ac69bbd758c99996b19132fd624635eac00000000d277d6a1a4ef854349deba85c42cb50c5997ea1a4efad1349df0a2693bd744b88596898b32fd131a4d5a268bbeb34d177c269a2ef5cd2da1e59a00000000c499526989328cd,0x1e099db83c133b6b782671d6ce4ceb959c99c32b39335e54e6675be9ccce17d3999aefa35332df2b57f5bc56afe178ad5faef0000000024225fbc6c3beb68d877c2d1b0ef5da30dfe5b466ccbf68ca8f7ad1a8efad6351df0ac6a3bd758bd8796b0000000026a35eac00000000d35bd699a6b785334d6eba65e43cb4cc8997e99a6b7ad034d6f0a069add740bc8796819132fd031e654a069adeb34d35bc269a6b75cd2f21e59a644cbf34c79952698f328cd,0x1e199db83c333b6b786671d6cecceb959d99c32b3b335e54ea675be9d4ce17d3a99aefa37332df3697f5bc6d2fe178da5faef0000000030a25fbc6abbeb64d577c2c9aaef5d933a665b200000000c38d7ac9aaefad6355df0ac6abbd758ce9996b0000000030e35eac66ccb558d95bd699b2b78533656eba667bccb4ccc997e99b2b7ad03656f0a06cadd740cf7996819932fd032e654a06cadeb34d95bc269b2b75cd33de659a664cbf34cb99526997328cd,0x20399df8aca9bb6b595371d6b2bfed95657fc72a38c35e5596676beb2cce37d1c4daefa39332df3707f6bc6e0fe37800000001aabb2de355b5fbc6e13ed68dc27c6d1aa8b5da000000006ac7bf68d8617ad1b86bb56370d71ac6aa7d758d58796b0000000036135eac6c4cb558db1dda99b63b8d335d36ba66bbfcb4cd7997e99b63bb5036c771a06ba6d740d77f9681af32fd035a654a06d8eed34db1dc669ae9b5cd35dfe59a6bccbf34d6995269ad328cd,0x1e299db83c533b6b78a671d69dcceb913b99c32277335e44ee675be9dcce17d3b99aef800000006016f5b8c02de171805baee1e93325c3d265fb8c02deb65805bc2cb00b75d93d2664b27a4cbf64ec9976cb00b7ad66016f0acc02dd758f49992b1e932fd63b265dac764cb559755bd6a2eab78545d56eba8714cc950e2997ea2eab7ad15d56f0a2baadd744e2999289c532fd1382655a2ba2deb35745bc26ae8b75cd3766649a6eccbf34000000000000000,0x1e399db83c733b6b78e671d6cf4ceb959e99c32b3d335e54f2675be9e4ce17d3c99aef800000004a1df5b8943be1712877aee1fb332dc3d665fb8943beb652877c2ca50ef5d93f6665b27accbf64ed9976ca50efad64a1df0ac943bd758fd9996b1eb32fd63b665dac76ccb5592277d6aa44ef855489debaa74cccb54e7997eaa40efad1481df0a2903bd744e5999689c732fd138a5d5a28ebbeb351d77c26a3aef5cd37a6659a00000000dd9956680000000,0x1e499db83c933b6b792671d69ecceb913d99c3227b335e44f6675be9ecce17d3d99aef80000000412675b8824ce1710499aee1ed3325c3da65fb8824ceb650499c2ca09335d93da664b27b4cbf64ee9976ca0933ad6412670ac824cd758f69992b1ed32fd63ba65dac774cb558e699d6a1cd3385439a66ba8724cc950e4997ea1cd33ad139a670a2734cd744e4999289c932fd1386655a26fcceb34df99c269bf335cd0000000000000000de995269bd328cd,0x1e599db83cb33b6b796671d6cfcceb959f99c32b3f335e5502675bea04ce17d4099aef800000004a5df5b894bbe1712977aee1fd332dc3de65fb894bbeb652977c2ca52ef5d93fa665b27bccbf64ef9976ca52efad64a5df0ac94bbd758fe9996b1ef32fd63be65dac77ccb5592377d6aa46ef85548ddebaa754ccb54e8997eaa3eefad047ddf0a08fbbd740e4999680000000039e555a08fbbeb351f77c26a3eef5cd3926659a00000000e7955669c7328cd,0x1e699db83cd33b6b79a671d6a0c2eb954185c32a830b5e5506675bea0cce17d4199aef80000000416675b882cce1710599aee1f10b2dc3e265fb882cceb650599c2ca0b335d93e2165b27c4cbf64f09976ca0b33ad6416670ac82ccd758f88596b1f132fd63c265dac784cb558eb99d6a9d7338553ae66baa7541cb54ea957eaa42d7ad1485af0a290b5d74400000001c92efd13a60d5a290bbeb352177c26a42ef5cd3921e59a00000000e9955669cb328cd,0x1e799db83cf33b6b79e671d6d04ceb95a099c32b41335e5512675bea24ce17d4499aef800000004a9df5b8953be1712a77aee1ff332dc3e665fb8953beb652a77c2ca54ef5d93fe665b27cccbf64f19976ca54efad64a9df0ac953bd758ff9996b1f332fd63c665dac78ccb5591e73d6aa3ce7855479cebaa70c8cb5400000002f4b7ad05e96f0a0bd2dd740e9879681cf32fd038a555a0bd2deb357a5bc26af4b75cd3a61e59a73ccbf34e29556680000000,0x1e899db83d133b6b7a2671d6a34ceb914699c3228d335e451a675bea34ce17d4699aef8000000065d6f5bccbade179975baef22b3325e45665fbcc32deb65865bc2cb0cb75d93ea664b27d4cbf64f2997acb0cb7ad66196f0acc32dd758fa9992b1f532fd63ca65eac000000017e5bd6aafcb78555f96ebaa78ccc954f1997eaaf8b7ad05f16f0a0be2dd740ed999281db32fd03b2655a0be2deb357c5bc26af8b75cd3b66649a76ccbf34ec9956680000000,0x1e999db83d333b6b7a6671d6d0cceb95a199c32b43335e551e675bea3cce17d4799aef800000004e1df5bc9c3be1793877aef233332de45a65fbc95bbeb652b77c2ca56ef5d9402665b27dccbf64f3997aca56efad64addf0ac95bbd759009996b1f732fd63ce65eac000000012577d6a24aef854495deba8784ccb50ef997ea24aefad1495df0a292bbd744f0999689df32fd13c64d5a2923beb352477c26a48ef5cd3ba6659a00000000ed995269db328cd,0x1ea99db83d533b6b7aa671d6a4cceb914999c32293335e4526675bea4cce17d4999aef8000000063d6f5bac7ade1758f5baeea153325d42a65fbac7adeb698f5bc2d31eb75da42a664b4854cbf6908997ad310b7ad66216f0acc42dd758fc9992b1f932fd600000000000000017f5bd69afeb78535fd6eba679ccc94cf3997e9afeb7ad05fd6f0a0bfadd740f3999281e732fd03ca654a0bfadeb357f5bc26afeb75cd3ce6649a79ccbf34f2995269e5328cd,0x1eb99db83d733b6b7ae671d6d14ceb95a299c32b45335e552a675bea54ce17d4a99aef800000004cddf5ba99bbe1753377aeea1f332dd42e65fba99bbeb693377c2d266ef5da43e665b485ccbf69158b7ad258efad64b1df0ac963bd759019996b000000003ea65dac7d4cb5598b5bd6ab16b785562d6ebaa7fc3cb54f9997eab12b7ad06256f0a0c4add740fd879681eb32fd03d2655a0c4adeb35895bc26b12b75cd3f61e59a7accbf34f49956680000000,0x1ec99db83d933b6b7b2671d6d1cceb95a399c32b47335e552e675bea5cce17d4b99aef800000004d1df5ba9a3be1753477aeea21332dd43265fba9a3beb693477c2d268ef5da442665b4864cbf69168b7ad25aefad64b5df0ac96bbd759029996b000000003ee65dac7dccb5592777d6a24eef85449ddeba87c4ccb50f7997ea24eefad149ddf0a293bbd744f8999689ef32fd13e64d5a2933beb352677c26a4cef5cd3da6659a00000000f5995269eb328cd,0x1ed99db83db33b6b7b6671d6d24ceb95a499c32b49335e5536675bea6cce17d4d99aef800000004e5df5bc9cbbe1793977aef235332de45e65fbc9abbeb693577c2d26aef5da446665b486ccbf690a8f7ad25cefad64b9df0ac973bd759039996b000000003f265eac000000018c5bd69b18b78536316eba68043cb4cfb997e9b18b7ad06316f0a0c62dd74100879681f732fd03ea654a0c62deb358c5bc26b18b75cd4021e59a7dccbf34fa995269f5328cd,0x1ee99db83dd33b6b7ba671d6d2cceb95a599c32b4b335e553a675bea74ce17d4e99aef8000000044e675ba89cce1751399aeea25332dd4423dfba89cceb691399c2d227335da44a665b48847bf69198b7ad20d33ad641a670ac834cd758000000020532fd640265dac804cb5593077d6a260ef8544c1deba87c42cb50fe997ea260efad14c1df0a2983bd744f8859689fd32fd13fe4d5a297bbeb352f77c26a5eef5cd3da1e59a00000000fd995269fb328cd,0x1ef99db83df33b6b7be671d6a84ceb915099c322a1335e4542675bea84ce17d5099aef80000000452675ba8a4ce1751499aeea1d3325d43a65fba8a4ceb691499c2d229335da43a664b4874cbf6909997ad20f33ad641e670ac83ccd75800000000000000040e65dac81ccb5598e5bd69b1cb78536396eba6814cc94d02997e9b1cb7ad06396f0a0c72dd741029992820532fd0406654a0c72deb358e5bc26b1cb75cd40a6649a814cbf350199526a03328cd,0x1f099db83e133b6b7c2671d6d34ceb95a699c32b4d335e555a675beab4ce17d5699aef800000004e9df5bc9d3be1793a77aef237332de46265fbc993beb653277c2ca64ef5d943a665b200000001178d7aca64efad64c9df0ac993bd7590e9996b0000000045e35eac86ccb559955bd69b2ab78536556eba68943cb4d0c997e9b2ab7ad06556f0a0caadd741128796821932fd042e654a0caadeb35955bc26b2ab75cd44a1e59a864cbf350b99526a17328cd,0x1f199db83e333b6b7c6671d6abbfeb95577fc32aaeff5e555e675beabcce17d5799aef80000000472675bc8e4ce1791c99aef236f72de46e35fbc9bb1eb693763c2d26ec75da000000008747bf691a7b7ad26eefad64dddf0ac9bbbd7590e8796b0000000046a35eac88ccb559965bd69b2cb78536596eba6883fcb4d10997e9b2cb7ad06596f0a0cb2dd741107f96822132fd043e654a0cb2deb35965bc26b2cb75cd441fe59a884cbf350f99526a1f328cd,0x1f299db83e533b6b7ca671d6d3cceb95a799c32b4f335e556a675bead4ce17d5a99aef800000004c5b75bc98b6e179316daef213132de00000000ce2deb659c5bc2cb38b75d946a1e5b28bccbf650a8d7acb38b7ad66716f0acce2dd7591a8796b22f32fd642a35eac000000019b5bd69b36b785366d6eba68cc3cb4d16997e9b36b7ad066d6f0a0cdadd741198796822d32fd0456654a0cdadeb359b5bc26b36b75cd4661e59a8b4cbf351599526a2b328cd,0x20499df8be733b6b7ce671d6db4ced95b699c72b51335e559a676beb34ce37c000000027b332df57d0f6b8afa1e3712f99aee3050f2dc49a65fb8afa1ed655f43c6ca5f335d960a1e5b2934cbf65249976cabe87b5657d0f1ac97ccd759828796b24d32fd649265dac924cb5595d43daa2ba878d448666ba8bbc3cb511f997ea2ba87b515750f1a290ccd7457787968a3f32fd147a655a2ae21ed355c43c669beef5cd00000000000000011d99526a3b328cd,0x20599df8be933b6b7d2671d6dbcced95b799c72b53335e559e676beb3cce37c0000000283332df5810f6b8b021e3713099aee3090b2dc49e65fb8b021ed656043c6ca61335d9612165b293ccbf65259976cac087b565810f1ac984cd759848596b24f32fd649665dac92ccb5595e43daaabc878d53add6baabdc1cb5523957eab9053b51720a71a290a5d744000000023f2efd15ea0d5a2ae9aed355d35c669ccef5cd5de1e59a000000012295566a41328cd,0x20699df8beb33b6b7d6671d6dc4ced95b899c72b55335e55a2676beb44ce37c000000029d332df58d0f6bab1a1e3751371aeea6d332dd4d23dfbab1a1ed696343c6d226e35da4da665b49a47bf69388b7ad2c287b565850f1ac833bd758000000025b32fd64ae65dac95ccb5596035daa2c06b8d4415deba8c242cb5129997ea2c06bb51580d71a282bbd7458485968a5332fd14aa4d5a2af9aed355f35c66a08ef5cd60a1e59a000000012899526a51328cd,0x20799df8bed33b6b7da671d6dccced95b999c72b57335e55a6676beb4cce37c00000002a1332df5910f6bab221e3753799aeeb270f2dd4ca65fbab221ed696443c6d26f335da64e1e5b4994cbf6931997ad2c487b565890f1ac83bbd7580000000000000004ba65dac974cb559b41dda9b683b8d34196eba6c6c3cb4d2d997e9b683bb506d0771a0832dd7418d8796825b32fd04b2654a0da0eed35b41dc66a0cb75cd6361e59a96ccbf352c99526a59328cd,0x20899df8bef33b6b7de671d6dd4ced95ba99c72b59335e55aa676beb54ce37c00000002af332df5950f6bcb2a1e3791c4daef33af72de4ea35fbcef13ed69de27c6d26e8f5da000000009947bf699c7b7ad2c86bb56590d71ac8a3bd759938796b000000004e635eac9accb559b51dda9b6a3b8d344d6eba6ca3fcb4d34997e9b6a3bb506d4771a089add741947f96826932fd04ce654a0da8eed35b51dc66a26b75cd651fe59a9a4cbf353399526a67328cd,0x20999df8b7733b6a6ee671d4ddcced95bb99c72b5b335e55ae676beb5cce37c000000000000000546676b8a8cce371a287aae3450f2dc52a65fb8a8cced655199c6cb450f55968a1e5b2a54cbf65469976caa333b56546671acd143d559a28796b29532fd651a65daca34cb5594599daaa8b338d56821eaaad043cb5544997eaa7d33b504fa671a0cf43d5419e8796827932fd04ee655a09f4ced353e99c66b3d0f54d67a1e59a9e4cbf353b9956680000000,0x20a99df8b7933b6a6f2671d4de4ced95bc99c72b5d335e55b2676beb64ce37c0000000000000005a0d76b8b41ae3714e99aae29d332dc52e65fb8b41aed656835c6ca9d3355953a665b2a5ccbf65479976cad06bb565a0d71aca74cd5594e9996b29732fd651e65daca3ccb5596735daa2ce6b8d450666aa8a0cccb5140997ea2ce6bb5159cd71a2a0ccd5454199968a8132fd15124d5a2b31aed356635c66a7b3354d4f66659a000000013c99526a79328cd,0x20b99df8b8333bea6f6671d4e0ccef95bd99c72b5f335e55c6677beb6cce37c000000000000000552677b8a94ce3714f99aae29f332dc53265fb8aa4cef655299c6ca9f3355953e665b2a64cbf65489976caa933bd654a671aca7ccd5594f9996b29932fd652265daca44cb5594399dea285338d47d0a6aa8fa14cb5167337ea28733bd150a671a2fa14d545f429968ace66fd15164d5a29fccef3400000003e64f54d7cc9e59ab31abf353e99526a7d328cd,0x20c99df8b7d33b6a6fa671d4df4ced95be99c72b61335e55ba676beb74ce37c00000000000000056e676bcadcce379a787aaf34f0f2de56a65fbca9cced655399c6cb490f5596921e5b2a6ccbf6549997acaa733b5654e671acd243d559a48796b29b32fd652665eac000000014899da9a91338d36861eaa6d0c3cb4d47997e9a9133b50522671a0d0c3d541a18796828f32fd051a654a0a44ced354899c66b430f54d6861e59aa3ccbf354699526a8d328cd,0x20d99df8b7f33b6a6fe671d4dfcced95bf99c72b63335e55be676beb7cce37c0000000000000005a8d76bab51ae3755799aaeaaf332dd55a65fbab51aed696a35c6d2af3355a55e665b4ab4cbf695a8b7ad2d26bb565a4d71aca84cd559509996b0000000053665daca6ccb5594c99da9a99338d36961eaa6d2c3cb4d4b997e9a9933b50532671a0d2c3d541a58796829732fd052a654a0a64ced354c99c66b4b0f54d6961e59aa5ccbf354a99526a95328cd,0x20e99df8b8533bea702671d4e14cef95c099c72b65335e55ca677beb84ce37c000000000000000566677baac4ce375f727aaebee4f2dd5a8bdfbaacccef695899c6d3ee4f55a7dc9e5b4b517bf695b8b7ad2ab33bd600000000fb15d559f62b96b2d26afd654e65daca9ccb559541bde9aa5338d37d4aeaa6fa95cb4d68357e9aa837bd054a671a0fa95d541f52b9682d06afd0546654a0aa0def355299c66bea5754d7d4ae59ab41abf355199526aa3328cd,0x1c399df7b8733bea6ce670d4e1ccef95b399c32b67335e55ce677be000000000000000000000005c86f7b8b81fdf71703faae2e07f2dc5be65fb8b90def65703fbecae07f5595c0fe5b2b7ccbf656e9976cae437bd65c0fefacb81fd559703f96b2df32fd65ba65dacb74cb559711bde9ada7b7d35b4f6aa6b69ecb4d6c997e9ae237bd05b4f6fa0b69ed5416d3d9682d932fd05ae654a0b88def356d3dbe6ada7b54d5b4f659ab64cbf356b99526ad7328cd,0x20f99df8a7c77b6a4f8ef1d49f1ded953e3bc728000000078cd76bef19ae37d9e99aafb3d332df73cd76b8e79ae3718999aae313332dc60665fb8e79aed65cf35c6cb1333559626665b2c0ccbf657c9976cb9e6bb5673cd71acc4ccd559899996b30332fd65f265dacbe4cb559c935daab926b8d55ea66aaabd4ccb5578997eab8e6bb5171cd71a29042d5452085968aed32fd15d65d5a2e21aed35c435c66a3b0f54d4761e59a00000001749956680000000,0x21099df8a8477b6a508ef1d4a11ded95423bc7280000000794d76bef29ae37d9f99aafb3f332df740d76b8e81ae3718a99aae315332dc60e65fb8e81aed65d035c6cb153355962a665b2c1ccbf657d9976cba06bb56740d71acc54cd5598a9996b30732fd65f665dacbeccb559ca35daab946b8d55ee66aaabdcccb5579997eab8c6bb50718d71a0bbccd5417799968000000005e2555a0e31aed35c635c66aef3354d5de6659a000000017895566aed328cd,0x21199df8a8a77b6a514ef1d4a29ded95453bc728000000079cd76bef39ae37da099aafb41332df744d76b8e89ae3718b99aae317332dc61665fb8e89aed65d135c6cb173355962e665b2c2ccbf657e9976cba26bb56744d71acc5ccd5598b9996b30b32fd65fa65dacbf4cb559c531daab8a638d547a06aaa8f40cb5400000003923bb50724771a09143d54122879682f132fd05d6555a0e48eed35c91dc66a450f54d48a1e59abc4cbf35759556680000000,0x21299df8a9077b6a520ef1d4a41ded95483bc72800000007a4d76bef49ae37da199aafb43332df77cd76bcef9ae3799b99aaf337332de66265fbce91aed65d235c6cb1933559632665b2c3ccbf657f997acba46bb56748d71acc64cd5598c9996b30f32fd65fe65eac00000001cc35daa3986b8d449616aa892c2cb517d997ea3986bb51730d71a292c2d5452585968afb32fd15fa4d5a2e59aed35cb35c66a490f54d4921e59a000000017c99526af9328cd,0x21399df8aa277b6a544ef1d4a89ded95513bc72800000007acd76bef59ae37da299aafb45332df768d76baed1ae375337faaea66ff2dd64265fbaed1aed69da35c6d266ff55a4cdfe5b4c84cbf69978b7ad3a66bb5674cd71ac9643d5592c8796b0000000061a65dacc34cb559d11ddaaba23b8d54aa1eaaa9543cb5585997eab9e3bb5073c771a09443d541288796830332fd0602655a0e78eed35cf1dc66a510f54d4a21e59ac0ccbf35809956680000000,0x21499df8aa477b6a548ef1d4a91ded95523bc72800000007b0d76bef61ae37da399aafb47332df76cd76baed9ae3759499aaeb29332dd64665fbaed9aed69db35c6d3293355a652665b4c8ccbf69988b7ad3a86bb56750d71acc6ccd5598d9996b0000000061e65dacc3ccb559ce35daa39c6b8d461266aa8c24ccb5183997ea39c6bb51738d71a2c24cd5458499968b0732fd16164d5a2e69aed35cd35c66b053354d60a6659a000000018199526b03328cd,0x21599df8aa677b6a54cef1d4a99ded95533bc72800000007b4d76bef69ae37da499aafb49332df780d76bcf01ae3799c99aaf339332de66665fbcee1aed69dc35c6d26aff55a4d5fe5b4c94cbf698f8f7ad3aa6bb56754d71ac9743d5592e8796b0000000062265eac00000001d21dda9ba43b8d34ae1eaa695c3cb4d87997e9ba43bb50748771a095c3d5412b8796830f32fd061a654a0e90eed35d21dc66a570f54d4ae1e59ac3ccbf358699526b0d328cd,0x21699df8a9e6fb6b53cdf1d6a61ded954c3bc72800000006e10f6bedc21e37daa99aefb4b332df6d50f6badaa1e3759699aeeb2b332dd6523dfbadaa1ed69b543c6d32d335da656665b4ca47bf699b8b7ad36887b566d10f1acc74cd758000000031b32fd663265dacc64cb559d735daa3ae6b8d44c166ba893c2cb518a997ea3ae6bb5175cd71a2982cd7452785968b1532fd162e4d5a2eb1aed35d635c66a5eb75cd49a1e59a000000018999526b13328cd,0x21799df8ab077b6a560ef1d4ac1ded95583bc72800000007c0d76bef81ae37da699aafb4d332df784d76bcf09ae3799d99aaf33b332de66a65fbcec9aed65d935c6cb273355964e665b200000001998d7acbb26bb56764d71acc9ccd559939996b0000000066635eacc94cb559dd1dda9bba3b8d34da1eaa69b43cb4d91997e9bba3bb50774771a09b43d541368796832332fd0642654a0ee8eed35dd1dc66a6d0f54d4da1e59ac8ccbf359099526b21328cd,0x21899df8ab677b6a56cef1d4ad9ded955b3bc72800000007c8d76bef91ae37da799aafb4f332df760b76bcec16e3793179aaf262f32de00000000f00eed65e01dc6ca730f5594e61e5b2ccccbf658f8d7acbc03bb56780771ac9cc3d559398796b33332fd663e35eac00000001df1dda9bbe3b8d34e21eaa69c43cb4d98997e9bbe3bb5077c771a09c43d541388796833132fd065e654a0ef8eed35df1dc66a710f54d4e21e59acc4cbf359799526b2f328cd,0x21999df8b7a6fb6b6f4df1d6b69ded956d3bc72800000006f10f6bede21e37dae99aef800000007d4d76b8fa9ae371aa77aee34b332dc68e65fb8fa9aed65f535c6cb54ef5d9696665b2d1ccbf65a19976cbea6bb567d4d71acd53bd759a59996b34732fd668665dacd0ccb559f435daa3e86b8d46a5deba8a0c2cb519f997ea3e86bb517d0d71a2d4bbd7454185968b3f32fd16824d5a2f99aed35f335c66b50ef5cd4f61e59a000000019e99526b3d328cd,0x21a99df8b806fb6b700df1d6b81ded95703bc72800000006fd0f6bedfa1e37db199aef800000007dcd76bafb9ae375ac77aeeaaeff2dd69a65fbafb9aed69f735c6d358ef5da55dfe5b4d34cbf69a78b7ad3ec6bb567d8d71acd5bbd759508796b0000000069265dacd24cb5594f87da9a9f0f8d36a96eba6a743cb4da3997e9a9f0fb5053e1f1a0d52dd7414e8796834732fd068a654a0a7c3ed354f87c66b54b75cd53a1e59ad1ccbf35a299526b45328cd,0x21b99df8b6733b696ce671d2d9cced91b399c72000000006ce676bed9cce37c0000000000000006ca676b8d94ce371b199a6e3633325c6c665fb8d94ced65b299c6cb63334d96c6664b2d8ccbf65b09976cb6533b566ca671acd8ccd359b19992b36332fd66c265dacd84cb559af99da9b5f338d36ba669a6d74cc94dae997e9b5f33b506be671a0d74cd341ae9992835d32fd06b6654a0d7cced35af99c66b5d334cd6ba6649ad74cbf35ad99526b5b328cd,0x1f941df8bf333beb7e2671d6e18cef9400000003670f5e570c6f7bed9a1e37c0000000000000007086f7b8e04ce371c041aee37e832dc6fe65fb8e10def65c099c6cb80835d96fd065b2dfccbf65be9976cb8437bd6702671ace020d759bf4196b37f32fd66fa65dacdf4cb559c11bde9b7b338d36f506ba6de20cb4dbc997e9b8237bd06f6671a0dea0d741bc4196837932fd06ee654a0e08def35bd99c66b7a835cd6f10659ade4cbf35bb99526b77328cd,0x13f0fdf827e1fbeb00000001020bef91f399c323e7335e48105f7bef9cce17df399aefbc9332df7f45f7b8eb4ce171d699aee39b3325c73665fb8fe8bef65d699c2cbad335d9736664b2e6ccbf65cb9976cbfa2fbd675a670aceb4cd759cd9992b39b32fd672e65dace5ccb559fb17dea3913385472266ba8e34cc951c6997ea3f62fbd1722670a2e44cd745c699928b8d32fd1716655a2fd0bef355c5bc26ab8b75cd0000000000000001c499526b89328cd,0x1430fdf82861fbeb00000001028aef95f485c32be90b5e58145f7befa4ce17df499aefbcd332df7f85f7b8ebcce171d799aee39d0b2dc73a65fb8ff0bef65d799c2cbaf335d973a165b2e74cbf65cc9976cbfc2fbd675e670acebccd759ce8596b39d32fd673265dace64cb559fc17deaabcab85557956baae541cb55ca957eabf60bbd15752f0a2aea5d744000000038d2efd17260d5a2fd80ef355d5bc26abab75cd71a1e59a00000001c995566b8f328cd,0x1540fdf82a81fbeb000000010b0bef954f37c32a9e6f5e58185f7befacce17df599aefbdd332df8045f7badab8e175b571aeebbb332dd76e3dfbb008bef69b571c2d36ae35da776665b4edc7bf69df8b7ad3fe2fbd66d1df0acda3bd75800000003a932fd674a65dace94cb559fe07dea2c0b385458166ba8e742cb51d0997ea3fc0fbd1581670a2b02cd745ce85968ba132fd17464d5a2fe80ef355f5bc26abeb75cd7361e59a00000001cf99526b9f328cd,0x1550fdf82aa1fbeb00000001038bef91f699c323ed335e481c5f7befb4ce17df699aefbdf332df8085f7baef4ce175de99aeebb33325d76665fbb010bef69de99c2d3bd335da766664b4ecccbf69d8997ad4002fbd65896f0acb12dd75800000000000000075665daceaccb559ff01de9ac2b78535856eba6ea4cc94dd4997e9bfe03bd05856f0a0b0add741d4999283a932fd074e654a0ff80ef35615bc26ac2b75cd7526649aea4cbf35d399526ba7328cd,0x1590fdf82b21fbeb000000010409ef95f77fc32beeff5e58205f7befbcce17df799aefbe3332df80c5f7bcb2a6e179654daef3c2f72de78635fbd0101ef696447c2d2c88f5da00000000ecc7bf69e07b7ad4040fbd65916f0acb22dd759d98796b0000000078235eacee4cb55a0101de9ac6b785358d6eba6edbfcb4ddb997e9c0203bd058d6f0a0b1add741db7f9683b732fd076a654a10080ef35635bc26ac6b75cd76dfe59aedccbf35da99526bb5328cd,0x2090fdf84121fbeb00000001048bef91bb77c32376ef5e48245f7beddbbe17dbb77aef8000000084c077b8f591e171eb23aee3d73325c7ae65fb90980ef65eb23c2cbd6475d97ae664b2f5ccbf65e89976cc2603bd67ac8f0acf591d759eb9992b3d732fd67a265dacf44cb55a1101deabce4785579c8ebaaf3ccc955e7997eac1e03bd078c8f0a0f191d741e3999283c732fd078a655a10780ef35e323c26bc6475cd78e6649af1ccbf35e29956680000000,0x20b0fdf84161fbeb000000010c8bef95bd37c32b7a6f5e58285f7bede3be17dbc77aef800000008181f7b8dc3be171b877aee3dd332dc7b265fb90303ef65b877c2cb70ef5d97ba665b2f64cbf65e99976cc0c0fbd66e1df0acdc3bd759ee9996b3d932fd67a665dacf4ccb55a0507dea36eef8546dddeba8f34ccb51e5997ea40a0fbd16dddf0a2dbbbd745e699968bcb32fd179e4d5a30203ef35b677c26b6cef5cd7926659a00000001e399526bc7328cd,0x20c0fdf84181fbeb00000001060bef91be77c3237cef5e48305f7bedf3be17dbe77aef80000000860077bcf911e179f223aef3e53325e7ca65fbd0a80ef65ed23c2cbda475d97b6664b2f6ccbf65ea997acc2a03bd67b48f0acf691d759ed9992b3db32fd67aa65eac000000021201de9bd2478537a48eba6f4ccc94de9997e9c2403bd07a48f0a0f491d741e9999283d332fd07a2654a10900ef35e923c26bd2475cd7a66649af4ccbf35e899526bd1328cd,0x20e0fdf841c1fbeb000000010d0bef95c037c32b806f5e58345f7bedfbbe17dbf77aef800000008201f7badd3be175ba77aeebe3332dd7c265fbb0403ef69ba77c2d374ef5da7c6665b4f84cbf69f28b7ad40e0fbd66e5df0acdcbbd759ef9996b000000007b665dacf6ccb55a1601de9b70738536e0e6ba6f743cb4dec997e9c2c03bd06e0e70a0dc1cd741ee879683d932fd07ae654a10b00ef35b839c26b70735cd7ba1e59af64cbf35eb99526bd7328cd,0x3f283b6a7e5071d4fca0ed95f941c72c37335e570cd76bee19ae37c00000000000000083a676b9074ce3721a87aae4350f2dc83665fb9074ced660e99c6cc350f55986a1e5b306ccbf660c9976cc1d33b5683a671ad0d43d55a1a8796b41b32fd683265dad064cb55a0b99da9c17338d38661eaa70cc3cb4e0a997e9c1733b5082e671a10cc3d542198796841532fd0826654a105cced360b99c66c330f54d8661e59b054cbf360999526c13328cd,0x3824bb6a704971d4e092ed95c125c7280000000864476bf0c88e37e1999aafc33332df858476b90b08e3721699aae42d332dc85265fb90b08ed661611c6cc2d3355985a665b30a4cbf66129976cc2c23b56858471ad0b4cd55a169996b42932fd684a65dad094cb55a050bdaa40a178d481616aa902c2cb5210997ea40a17b518142f1a302c2d5460585968c2132fd18464d5a30206ed36040dc66c090f54d8121e59a000000020f99526c1f328cd,0x3844bb6a708971d4e112ed95c225c7280000000868476bf0d08e37e1a99aafc35332df820276bb0404e376087faaec10ff2dd85e65fbb0404ed6a0809c6d410ff55a821fe5b50bccbf6a188b7ad40e1bb5681c371ad03c3d55a078796b0000000085665dad0accb55a060dda9c0c1b8d381a1eaa70343cb4e14997e9c0c1bb50818371a10343d542068796842932fd084e654a10306ed36060dc66c0d0f54d81a1e59b0a4cbf361399526c27328cd]]
def routeWidths : Array Nat := #[24,26,28,31]
def witness (k r e : Nat) : List Nat × Nat :=
  let word := ((routeData[k]!)[r]!).shiftRight (routeWidths[k]!*e) % (2^(routeWidths[k]!))
  ([word % 128, word.shiftRight 7 % 128,
    word.shiftRight 14 % 128], word.shiftRight 21)
def parentChecker (k r : Nat) : Bool :=
  checkParent edgeCount generatorCount actions (layer k r) (count (k+1))
    (layer (k+1)) (witness k r)
def generatorChecker (g : Nat) : Bool :=
  NumericPermutations.check 11 (values g) &&
    NumericPermutations.checkAction edgeCount pairs (values g) (actions g)
def baseEdges : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (List.range edgeCount)
def representative (k j : Nat) : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (layer k j)
def graph (k j : Nat) : SimpleGraph (Fin 11) := NumericPermutations.remainingGraph baseEdges (representative k j)
def baseRows : Array Nat := #[1990,1989,1987,2032,2024,2008,1983,1919,1791,1535,1023]
def sourceRows (k j u : Nat) : Nat := DeletionRows.remaining 11 (fun v => baseRows[v]!) (DeletionRows.row pairs (layer k j)) u

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock0 : CheckedBlocks.block (generatorChecker) 120 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock1 : CheckedBlocks.block (generatorChecker) 120 8 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock2 : CheckedBlocks.block (generatorChecker) 120 8 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock3 : CheckedBlocks.block (generatorChecker) 120 8 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock4 : CheckedBlocks.block (generatorChecker) 120 8 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock5 : CheckedBlocks.block (generatorChecker) 120 8 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock6 : CheckedBlocks.block (generatorChecker) 120 8 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock7 : CheckedBlocks.block (generatorChecker) 120 8 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock8 : CheckedBlocks.block (generatorChecker) 120 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock9 : CheckedBlocks.block (generatorChecker) 120 8 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock10 : CheckedBlocks.block (generatorChecker) 120 8 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock11 : CheckedBlocks.block (generatorChecker) 120 8 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock12 : CheckedBlocks.block (generatorChecker) 120 8 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock13 : CheckedBlocks.block (generatorChecker) 120 8 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock14 : CheckedBlocks.block (generatorChecker) 120 8 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGenerators : (List.range 120).all (generatorChecker) = true := by
  apply CheckedBlocks.all_of_blocks (generatorChecker) 120 8 15 (by decide) (by decide)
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedEdges : NumericPermutations.checkEdgeBounds 11 edgeCount pairs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedGenerators : NumericPermutations.checkGenerators 11 edgeCount generatorCount pairs values actions = true :=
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
theorem checkedLayer2Block0 : CheckedBlocks.block (parentChecker 2) 25 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block1 : CheckedBlocks.block (parentChecker 2) 25 1 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block2 : CheckedBlocks.block (parentChecker 2) 25 1 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block3 : CheckedBlocks.block (parentChecker 2) 25 1 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block4 : CheckedBlocks.block (parentChecker 2) 25 1 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block5 : CheckedBlocks.block (parentChecker 2) 25 1 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block6 : CheckedBlocks.block (parentChecker 2) 25 1 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block7 : CheckedBlocks.block (parentChecker 2) 25 1 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block8 : CheckedBlocks.block (parentChecker 2) 25 1 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block9 : CheckedBlocks.block (parentChecker 2) 25 1 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block10 : CheckedBlocks.block (parentChecker 2) 25 1 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block11 : CheckedBlocks.block (parentChecker 2) 25 1 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block12 : CheckedBlocks.block (parentChecker 2) 25 1 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block13 : CheckedBlocks.block (parentChecker 2) 25 1 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block14 : CheckedBlocks.block (parentChecker 2) 25 1 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block15 : CheckedBlocks.block (parentChecker 2) 25 1 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block16 : CheckedBlocks.block (parentChecker 2) 25 1 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block17 : CheckedBlocks.block (parentChecker 2) 25 1 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block18 : CheckedBlocks.block (parentChecker 2) 25 1 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block19 : CheckedBlocks.block (parentChecker 2) 25 1 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block20 : CheckedBlocks.block (parentChecker 2) 25 1 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block21 : CheckedBlocks.block (parentChecker 2) 25 1 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block22 : CheckedBlocks.block (parentChecker 2) 25 1 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block23 : CheckedBlocks.block (parentChecker 2) 25 1 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block24 : CheckedBlocks.block (parentChecker 2) 25 1 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2 : (List.range 25).all (parentChecker 2) = true := by
  apply CheckedBlocks.all_of_blocks (parentChecker 2) 25 1 25 (by decide) (by decide)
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block0 : CheckedBlocks.block (parentChecker 3) 119 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block1 : CheckedBlocks.block (parentChecker 3) 119 1 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block2 : CheckedBlocks.block (parentChecker 3) 119 1 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block3 : CheckedBlocks.block (parentChecker 3) 119 1 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block4 : CheckedBlocks.block (parentChecker 3) 119 1 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block5 : CheckedBlocks.block (parentChecker 3) 119 1 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block6 : CheckedBlocks.block (parentChecker 3) 119 1 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block7 : CheckedBlocks.block (parentChecker 3) 119 1 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block8 : CheckedBlocks.block (parentChecker 3) 119 1 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block9 : CheckedBlocks.block (parentChecker 3) 119 1 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block10 : CheckedBlocks.block (parentChecker 3) 119 1 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block11 : CheckedBlocks.block (parentChecker 3) 119 1 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block12 : CheckedBlocks.block (parentChecker 3) 119 1 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block13 : CheckedBlocks.block (parentChecker 3) 119 1 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block14 : CheckedBlocks.block (parentChecker 3) 119 1 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block15 : CheckedBlocks.block (parentChecker 3) 119 1 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block16 : CheckedBlocks.block (parentChecker 3) 119 1 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block17 : CheckedBlocks.block (parentChecker 3) 119 1 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block18 : CheckedBlocks.block (parentChecker 3) 119 1 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block19 : CheckedBlocks.block (parentChecker 3) 119 1 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block20 : CheckedBlocks.block (parentChecker 3) 119 1 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block21 : CheckedBlocks.block (parentChecker 3) 119 1 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block22 : CheckedBlocks.block (parentChecker 3) 119 1 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block23 : CheckedBlocks.block (parentChecker 3) 119 1 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block24 : CheckedBlocks.block (parentChecker 3) 119 1 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block25 : CheckedBlocks.block (parentChecker 3) 119 1 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block26 : CheckedBlocks.block (parentChecker 3) 119 1 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block27 : CheckedBlocks.block (parentChecker 3) 119 1 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block28 : CheckedBlocks.block (parentChecker 3) 119 1 28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block29 : CheckedBlocks.block (parentChecker 3) 119 1 29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block30 : CheckedBlocks.block (parentChecker 3) 119 1 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block31 : CheckedBlocks.block (parentChecker 3) 119 1 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block32 : CheckedBlocks.block (parentChecker 3) 119 1 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block33 : CheckedBlocks.block (parentChecker 3) 119 1 33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block34 : CheckedBlocks.block (parentChecker 3) 119 1 34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block35 : CheckedBlocks.block (parentChecker 3) 119 1 35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block36 : CheckedBlocks.block (parentChecker 3) 119 1 36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block37 : CheckedBlocks.block (parentChecker 3) 119 1 37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block38 : CheckedBlocks.block (parentChecker 3) 119 1 38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block39 : CheckedBlocks.block (parentChecker 3) 119 1 39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block40 : CheckedBlocks.block (parentChecker 3) 119 1 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block41 : CheckedBlocks.block (parentChecker 3) 119 1 41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block42 : CheckedBlocks.block (parentChecker 3) 119 1 42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block43 : CheckedBlocks.block (parentChecker 3) 119 1 43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block44 : CheckedBlocks.block (parentChecker 3) 119 1 44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block45 : CheckedBlocks.block (parentChecker 3) 119 1 45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block46 : CheckedBlocks.block (parentChecker 3) 119 1 46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block47 : CheckedBlocks.block (parentChecker 3) 119 1 47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block48 : CheckedBlocks.block (parentChecker 3) 119 1 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block49 : CheckedBlocks.block (parentChecker 3) 119 1 49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block50 : CheckedBlocks.block (parentChecker 3) 119 1 50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block51 : CheckedBlocks.block (parentChecker 3) 119 1 51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block52 : CheckedBlocks.block (parentChecker 3) 119 1 52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block53 : CheckedBlocks.block (parentChecker 3) 119 1 53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block54 : CheckedBlocks.block (parentChecker 3) 119 1 54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block55 : CheckedBlocks.block (parentChecker 3) 119 1 55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block56 : CheckedBlocks.block (parentChecker 3) 119 1 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block57 : CheckedBlocks.block (parentChecker 3) 119 1 57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block58 : CheckedBlocks.block (parentChecker 3) 119 1 58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block59 : CheckedBlocks.block (parentChecker 3) 119 1 59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block60 : CheckedBlocks.block (parentChecker 3) 119 1 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block61 : CheckedBlocks.block (parentChecker 3) 119 1 61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block62 : CheckedBlocks.block (parentChecker 3) 119 1 62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block63 : CheckedBlocks.block (parentChecker 3) 119 1 63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block64 : CheckedBlocks.block (parentChecker 3) 119 1 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block65 : CheckedBlocks.block (parentChecker 3) 119 1 65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block66 : CheckedBlocks.block (parentChecker 3) 119 1 66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block67 : CheckedBlocks.block (parentChecker 3) 119 1 67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block68 : CheckedBlocks.block (parentChecker 3) 119 1 68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block69 : CheckedBlocks.block (parentChecker 3) 119 1 69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block70 : CheckedBlocks.block (parentChecker 3) 119 1 70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block71 : CheckedBlocks.block (parentChecker 3) 119 1 71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block72 : CheckedBlocks.block (parentChecker 3) 119 1 72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block73 : CheckedBlocks.block (parentChecker 3) 119 1 73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block74 : CheckedBlocks.block (parentChecker 3) 119 1 74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block75 : CheckedBlocks.block (parentChecker 3) 119 1 75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block76 : CheckedBlocks.block (parentChecker 3) 119 1 76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block77 : CheckedBlocks.block (parentChecker 3) 119 1 77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block78 : CheckedBlocks.block (parentChecker 3) 119 1 78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block79 : CheckedBlocks.block (parentChecker 3) 119 1 79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block80 : CheckedBlocks.block (parentChecker 3) 119 1 80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block81 : CheckedBlocks.block (parentChecker 3) 119 1 81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block82 : CheckedBlocks.block (parentChecker 3) 119 1 82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block83 : CheckedBlocks.block (parentChecker 3) 119 1 83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block84 : CheckedBlocks.block (parentChecker 3) 119 1 84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block85 : CheckedBlocks.block (parentChecker 3) 119 1 85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block86 : CheckedBlocks.block (parentChecker 3) 119 1 86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block87 : CheckedBlocks.block (parentChecker 3) 119 1 87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block88 : CheckedBlocks.block (parentChecker 3) 119 1 88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block89 : CheckedBlocks.block (parentChecker 3) 119 1 89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block90 : CheckedBlocks.block (parentChecker 3) 119 1 90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block91 : CheckedBlocks.block (parentChecker 3) 119 1 91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block92 : CheckedBlocks.block (parentChecker 3) 119 1 92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block93 : CheckedBlocks.block (parentChecker 3) 119 1 93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block94 : CheckedBlocks.block (parentChecker 3) 119 1 94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block95 : CheckedBlocks.block (parentChecker 3) 119 1 95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block96 : CheckedBlocks.block (parentChecker 3) 119 1 96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block97 : CheckedBlocks.block (parentChecker 3) 119 1 97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block98 : CheckedBlocks.block (parentChecker 3) 119 1 98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block99 : CheckedBlocks.block (parentChecker 3) 119 1 99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block100 : CheckedBlocks.block (parentChecker 3) 119 1 100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block101 : CheckedBlocks.block (parentChecker 3) 119 1 101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block102 : CheckedBlocks.block (parentChecker 3) 119 1 102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block103 : CheckedBlocks.block (parentChecker 3) 119 1 103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block104 : CheckedBlocks.block (parentChecker 3) 119 1 104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block105 : CheckedBlocks.block (parentChecker 3) 119 1 105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block106 : CheckedBlocks.block (parentChecker 3) 119 1 106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block107 : CheckedBlocks.block (parentChecker 3) 119 1 107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block108 : CheckedBlocks.block (parentChecker 3) 119 1 108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block109 : CheckedBlocks.block (parentChecker 3) 119 1 109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block110 : CheckedBlocks.block (parentChecker 3) 119 1 110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block111 : CheckedBlocks.block (parentChecker 3) 119 1 111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block112 : CheckedBlocks.block (parentChecker 3) 119 1 112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block113 : CheckedBlocks.block (parentChecker 3) 119 1 113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block114 : CheckedBlocks.block (parentChecker 3) 119 1 114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block115 : CheckedBlocks.block (parentChecker 3) 119 1 115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block116 : CheckedBlocks.block (parentChecker 3) 119 1 116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block117 : CheckedBlocks.block (parentChecker 3) 119 1 117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3Block118 : CheckedBlocks.block (parentChecker 3) 119 1 118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer3 : (List.range 119).all (parentChecker 3) = true := by
  apply CheckedBlocks.all_of_blocks (parentChecker 3) 119 1 119 (by decide) (by decide)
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
theorem packedCoverage (d : Finset (Sym2 (Fin 11)))
    (hd : d ⊆ baseEdges) (hk : d.card ≤ depth) :
    ∃ (p : Equiv.Perm (Fin 11)) (j : Nat),
      baseEdges.map (NumericPermutations.sym2Perm p).toEmbedding = baseEdges ∧
      j < count d.card ∧ representative d.card j = d.map (NumericPermutations.sym2Perm p).toEmbedding :=
  NumericPermutations.checked_vertex_orbit_coverage 11 edgeCount generatorCount depth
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
theorem checkedBaseRows : (List.range 11).all (fun u => baseRows[u]! == DeletionRows.row pairs (List.range edgeCount) u) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseRow_value (u : Nat) (hu : u < 11) :
    baseRows[u]! = DeletionRows.row pairs (List.range edgeCount) u := by
  simpa using List.all_eq_true.mp checkedBaseRows u (List.mem_range.mpr hu)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem graph_adj_iff (k j : Nat) (hk : k ≤ depth) (hj : j < count k) (u v : Fin 11) :
    (graph k j).Adj u v ↔ (sourceRows k j u.val).testBit v.val = true := by
  have h := NumericPermutations.deleted_graph_row (by decide : 0 < 11) pairs
    (List.range edgeCount) (layer k j)
    (fun i hi => NumericPermutations.checked_edge_bounds checkedEdges (List.mem_range.mp hi))
    (fun i hi => NumericPermutations.checked_edge_bounds checkedEdges (layer_index_bound k j hk hj i hi))
    (fun i hi => NumericPermutations.checked_no_loops checkedNoLoops (List.mem_range.mp hi)) u v
  change (graph k j).Adj u v ↔
    (DeletionRows.remaining 11 (DeletionRows.row pairs (List.range edgeCount))
      (DeletionRows.row pairs (layer k j)) u.val).testBit v.val = true at h
  simpa only [sourceRows, DeletionRows.remaining, baseRow_value u.val u.isLt] using h
end Order11MiddleOrbit.A03305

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

namespace Order11MiddleLeaves
open ContainmentCertificate
def patternRows : Array (List Nat) := #[[254,313,313,503,495,479,313,313,254],[254,381,435,435,431,479,419,381,254],[898,993,888,756,1004,990,958,891,759,511],[900,900,995,992,992,924,924,895,767,511],[224,992,992,992,992,799,799,799,766,510],[1920,1856,1472,1760,992,2008,1470,1917,1783,1467,1007],[960,960,984,1012,1004,984,831,831,767,511],[1920,1984,1984,1920,1984,1984,1846,63,1663,1407,895],[1920,1472,960,1856,1984,1984,1726,1655,63,1277,763],[1408,1408,1984,2032,2024,2008,1084,1599,1599,1468,1023],[1920,1728,960,1888,2016,1496,1726,1399,1725,1375,1019],[1472,1728,960,1984,1984,1984,1087,831,1725,1470,891],[1792,1792,1792,1904,1992,1992,1976,1904,1279,1279,1023],[1920,1920,1920,1920,1920,1920,1792,1855,1279,1279,1023],[1926,1985,1985,1904,1992,1992,1854,1847,255,255,255],[992,992,992,992,992,799,799,799,255,255],[2032,2032,2032,2032,15,15,15,15,15,15,15],[2016,2016,2016,2016,2016,31,31,31,31,31,31],[126,125,123,119,111,95,63]]
def patternSize (p : Nat) : Nat := (patternRows[p]!).length
def patternRow (p u : Nat) : Nat := (patternRows[p]!).getD u 0
def patternGraph (p : Nat) : SimpleGraph (Fin (patternSize p)) := rowGraph (patternSize p) (patternRow p)
instance (p : Nat) : DecidableRel (patternGraph p).Adj := inferInstanceAs (DecidableRel (rowGraph _ _).Adj)
def originalRows : Array (List Nat) := #[[782,1777665,1490945,1841153,1095168,1134080,1647360,1360640,7361,131313,917808,172328,213272,280658,536740,592020,299106,7686,74892,50250,254],[61446,985089,985089,208944,836616,836616,348544,696896,696896,348544,208944,61446,1052233,1052041,1051249,1051057,1050190,1049998,1049206,1049014,1044480],[1984,6348,99602,25378,393828,1574040,1597459,491555,1966093,104473,30757,1967618,1967618,492616,492616,1598084,1598084,31120,31120,104800,104800],[126,1585281,1263617,950785,368897,1838081,22273,265986,1704144,1122504,229600,45220,460866,150034,827460,1068056,529940,13580,20664,82218,33574],[328464,413824,434240,330784,134337,132040,86068,106546,1087521,549921,1085976,549144,533826,1055364,1083970,542084,1573065,1572918,1572879,498176,484608],[1603596,1603596,491779,491779,1677824,1991680,1991680,1677824,1603596,418960,105056,394643,394643,99171,99171,25756,25756,6764,6764,499,499],[622692,1245384,393617,787234,1574468,1051785,6419,12838,25676,51352,102704,205408,410816,821632,1643264,1189377,281603,563206,1126412,155673,311346],[516096,410784,312464,365120,207108,111106,157960,533254,1315024,1181864,1120262,558672,541992,1048817,1052743,1050669,525369,524883,524559,1513600,583424],[126,1921,1199105,1151489,729345,319617,792577,1769506,1329170,925706,823302,106820,156744,1055280,528676,134184,264344,37524,67424,18128,8588]]
def targetRows : Array (List Nat) := #[[2096368,319484,606202,255990,1001967,963039,449727,736383,2089534,1965326,1178319,1922775,1879783,1808301,1544027,1472363,1732509,1958393,1760115,1522613,1048321],[2035704,1112060,1112058,1888199,1260519,1260503,1748543,1400127,1399999,1748095,1887183,2033657,1040822,1036918,1029518,1013326,981425,916081,785801,523849,4095],[2095166,2090801,1997545,2071765,1703307,523079,499628,1605468,130802,1992166,2065370,127485,125437,1596343,1588151,466299,433531,1934959,1803887,1468063,943775],[2097024,511868,833530,1146358,1728238,259038,2074814,1831037,392751,974135,1866527,2049883,1632189,1938925,1253307,996327,1501675,1952499,1814343,1490645,1015001],[1768686,1683325,1662907,1766359,1962798,1965079,2011019,1990477,1009374,1546718,1010151,1545959,1559229,1033595,996797,1522299,458550,393161,262128,1074687,563967],[493554,493553,1605368,1605364,419311,105439,105407,419199,493299,1677679,1991071,1700460,1698412,1989788,1981596,2038627,2005859,1959315,1828243,1572364,1048076],[1474458,851765,1703530,1309909,522667,1045334,2090668,2084185,2071219,2045287,1993423,1889695,1682239,1267327,437503,875006,1750012,1402873,708595,1417190,737229],[1581054,1686365,1784683,1732023,1890027,1986013,1939127,1563769,781871,914775,975865,1536431,1551063,1040142,1028024,1013714,1506246,1441196,1310448,59263,465151],[2097024,2095228,898042,945654,1367790,1777502,1304510,327517,767725,1170933,1272825,1988283,1936311,1033679,1552091,1930199,1767271,1928555,1767583,1554735,1039987]]
def hostRow (i u : Nat) : Nat := (originalRows[i]!).getD u 0
def targetRow (i u : Nat) : Nat := (targetRows[i]!).getD u 0
def hosts (i : Fin 9) : SimpleGraph (Fin 21) := rowGraph 21 (hostRow i.val)
instance (i : Fin 9) : DecidableRel (hosts i).Adj := inferInstanceAs (DecidableRel (rowGraph _ _).Adj)
def targets (i : Fin 9) : SimpleGraph (Fin 21) := (hosts i)ᶜ
instance (i : Fin 9) : DecidableRel (targets i).Adj := inferInstanceAs (DecidableRel ((hosts i)ᶜ).Adj)
def targetIds : Array Nat := #[0,1,2,3,4,5,0,2,5,2,5,5,2,2,0,6,7,6,8]
def targetId (p : Nat) : Fin 9 := ⟨(targetIds[p]!)%9,Nat.mod_lt _ (by decide)⟩
def masks : Fin 9 → Nat := fun i => #[0x40000480002000008800034000150003800004000001c00a6180648c0229c010b600e0c005b0003640000030e,0x800004000020000100000800004000020000100000078000cc000aa000aa2005510015460198800cc400198183c2001e10000f006,0x180000c00001e0000f0001e0000f000001e00033001e00003c00061800300900602600319006144003198007c0,0x80000800003200004800070000058000e000224001a000020780015c03818005a100741004d2003061000007e,0x6000030000180000400004200020000082000430004240010c801098000d0000540004078020cc0286101a8100ca10050310,0x60000300006000030000066000cc80187800ccd00799003cc80199a003c0801e04030f0198780c,0x4000010000040000900006400019000064000190000640001900006400019000064020190180640601901806426019098064,0x8000020000100000800008000040000200000840004400044600241001410004118009a40036400329002c920131240c89407e000,0x400001000020000200000260000d000324001c400144800d80003060009c100b21008c90049300000f000007e][i.val]!
def encoded (mask : Nat) : SimpleGraph (Fin 21) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val*21+(max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by intro i; simp⟩
instance (mask : Nat) : DecidableRel (encoded mask).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ mask.testBit ((min i j).val*21+(max i j).val) = true))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem patternRowsChecked : ∀ p : Fin 19, ∀ u v : Fin (patternSize p.val),
    (patternGraph p.val).Adj u v ↔ (patternRow p.val u.val).testBit v.val = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pattern_adj_iff (p : Nat) (hp : p < 19) (u v : Fin (patternSize p)) :
    (patternGraph p).Adj u v ↔ (patternRow p u.val).testBit v.val = true :=
  patternRowsChecked ⟨p,hp⟩ u v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked0 : ∀ u v : Fin 21,
    (targets 0).Adj u v ↔ (targetRow 0 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked0 : ∀ u v : Fin 21,
    (hosts 0).Adj u v ↔ (hostRow 0 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked0 : BoolCliqueCover.check
    (fun u v => (hostRow 0 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked0 : ∀ u v : Fin 21,
    (hosts 0).Adj u v ↔ (encoded (masks 0)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked1 : ∀ u v : Fin 21,
    (targets 1).Adj u v ↔ (targetRow 1 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked1 : ∀ u v : Fin 21,
    (hosts 1).Adj u v ↔ (hostRow 1 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked1 : BoolCliqueCover.check
    (fun u v => (hostRow 1 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked1 : ∀ u v : Fin 21,
    (hosts 1).Adj u v ↔ (encoded (masks 1)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked2 : ∀ u v : Fin 21,
    (targets 2).Adj u v ↔ (targetRow 2 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked2 : ∀ u v : Fin 21,
    (hosts 2).Adj u v ↔ (hostRow 2 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked2 : BoolCliqueCover.check
    (fun u v => (hostRow 2 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked2 : ∀ u v : Fin 21,
    (hosts 2).Adj u v ↔ (encoded (masks 2)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked3 : ∀ u v : Fin 21,
    (targets 3).Adj u v ↔ (targetRow 3 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked3 : ∀ u v : Fin 21,
    (hosts 3).Adj u v ↔ (hostRow 3 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked3 : BoolCliqueCover.check
    (fun u v => (hostRow 3 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked3 : ∀ u v : Fin 21,
    (hosts 3).Adj u v ↔ (encoded (masks 3)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked4 : ∀ u v : Fin 21,
    (targets 4).Adj u v ↔ (targetRow 4 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked4 : ∀ u v : Fin 21,
    (hosts 4).Adj u v ↔ (hostRow 4 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked4 : BoolCliqueCover.check
    (fun u v => (hostRow 4 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked4 : ∀ u v : Fin 21,
    (hosts 4).Adj u v ↔ (encoded (masks 4)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked5 : ∀ u v : Fin 21,
    (targets 5).Adj u v ↔ (targetRow 5 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked5 : ∀ u v : Fin 21,
    (hosts 5).Adj u v ↔ (hostRow 5 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked5 : BoolCliqueCover.check
    (fun u v => (hostRow 5 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked5 : ∀ u v : Fin 21,
    (hosts 5).Adj u v ↔ (encoded (masks 5)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked6 : ∀ u v : Fin 21,
    (targets 6).Adj u v ↔ (targetRow 6 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked6 : ∀ u v : Fin 21,
    (hosts 6).Adj u v ↔ (hostRow 6 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked6 : BoolCliqueCover.check
    (fun u v => (hostRow 6 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked6 : ∀ u v : Fin 21,
    (hosts 6).Adj u v ↔ (encoded (masks 6)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked7 : ∀ u v : Fin 21,
    (targets 7).Adj u v ↔ (targetRow 7 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked7 : ∀ u v : Fin 21,
    (hosts 7).Adj u v ↔ (hostRow 7 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked7 : BoolCliqueCover.check
    (fun u v => (hostRow 7 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked7 : ∀ u v : Fin 21,
    (hosts 7).Adj u v ↔ (encoded (masks 7)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem targetRowsChecked8 : ∀ u v : Fin 21,
    (targets 8).Adj u v ↔ (targetRow 8 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hostRowsChecked8 : ∀ u v : Fin 21,
    (hosts 8).Adj u v ↔ (hostRow 8 u.val).testBit v.val = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trianglesChecked8 : BoolCliqueCover.check
    (fun u v => (hostRow 8 u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maskChecked8 : ∀ u v : Fin 21,
    (hosts 8).Adj u v ↔ (encoded (masks 8)).Adj u v := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_adj_iff (i : Fin 9) (u v : Fin 21) :
    (targets i).Adj u v ↔ (targetRow i.val u.val).testBit v.val = true := by
  fin_cases i
  · exact targetRowsChecked0 u v
  · exact targetRowsChecked1 u v
  · exact targetRowsChecked2 u v
  · exact targetRowsChecked3 u v
  · exact targetRowsChecked4 u v
  · exact targetRowsChecked5 u v
  · exact targetRowsChecked6 u v
  · exact targetRowsChecked7 u v
  · exact targetRowsChecked8 u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem host_adj_iff (i : Fin 9) (u v : Fin 21) :
    (hosts i).Adj u v ↔ (hostRow i.val u.val).testBit v.val = true := by
  fin_cases i
  · exact hostRowsChecked0 u v
  · exact hostRowsChecked1 u v
  · exact hostRowsChecked2 u v
  · exact hostRowsChecked3 u v
  · exact hostRowsChecked4 u v
  · exact hostRowsChecked5 u v
  · exact hostRowsChecked6 u v
  · exact hostRowsChecked7 u v
  · exact hostRowsChecked8 u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem triangles_checked (i : Fin 9) : BoolCliqueCover.check
    (fun u v => (hostRow i.val u).testBit v) (fun _ => false) 3 (List.range 21) [] = true := by
  fin_cases i
  · exact trianglesChecked0
  · exact trianglesChecked1
  · exact trianglesChecked2
  · exact trianglesChecked3
  · exact trianglesChecked4
  · exact trianglesChecked5
  · exact trianglesChecked6
  · exact trianglesChecked7
  · exact trianglesChecked8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hosts_triangle_free (i : Fin 9) : (hosts i).CliqueFree 3 := by
  intro s hs
  have sub : s.map Fin.valEmbedding ⊆ (List.range 21).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    simp only [List.mem_toFinset, List.mem_range]
    exact a.isLt
  have edges (v w : Nat) (h : ((hosts i).map Fin.valEmbedding).Adj v w) :
      (hostRow i.val v).testBit w = true := by
    obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj Fin.valEmbedding (hosts i) v w).mp h
    exact (host_adj_iff i a b).mp hab
  obtain ⟨out,ha,_⟩ := BoolCliqueCover.complete ((hosts i).map Fin.valEmbedding)
    (fun u v => (hostRow i.val u).testBit v) edges (fun _ => false) 3 (List.range 21) []
    (s.map Fin.valEmbedding) (triangles_checked i) sub hs.map
  cases ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hosts_eq_encoded (i : Fin 9) : hosts i = encoded (masks i) := by
  ext u v
  fin_cases i
  · exact maskChecked0 u v
  · exact maskChecked1 u v
  · exact maskChecked2 u v
  · exact maskChecked3 u v
  · exact maskChecked4 u v
  · exact maskChecked5 u v
  · exact maskChecked6 u v
  · exact maskChecked7 u v
  · exact maskChecked8 u v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encoded_triangle_free (i : Fin 9) : (encoded (masks i)).CliqueFree 3 := by
  rw [← hosts_eq_encoded]
  exact hosts_triangle_free i

end Order11MiddleLeaves

namespace Order11MiddleLeaves
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target8_cliquesChecked : BoolCliqueCover.check
    (fun u v => (targetRow 8 u).testBit v) (fun _ => false) 7 (List.range 21) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target8_clique_free : (targets 8).CliqueFree 7 := by
  intro s hs
  have sub : s.map Fin.valEmbedding ⊆ (List.range 21).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    simp only [List.mem_toFinset, List.mem_range]
    exact a.isLt
  have edges (v w : Nat) (h : ((targets 8).map Fin.valEmbedding).Adj v w) :
      (targetRow 8 v).testBit w = true := by
    obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj Fin.valEmbedding (targets 8) v w).mp h
    exact (target_adj_iff 8 a b).mp hab
  obtain ⟨out,ha,_⟩ := BoolCliqueCover.complete ((targets 8).map Fin.valEmbedding)
    (fun u v => (targetRow 8 u).testBit v) edges (fun _ => false) 7 (List.range 21) []
    (s.map Fin.valEmbedding) target8_cliquesChecked sub hs.map
  cases ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pattern18Graph : SimpleGraph (Fin 7) := patternGraph 18
instance : DecidableRel pattern18Graph.Adj :=
  inferInstanceAs (DecidableRel (ContainmentCertificate.rowGraph 7 (patternRow 18)).Adj)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pattern18_clique : pattern18Graph.IsNClique 7 Finset.univ := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pattern18_rejected : ¬ ∃ f : Fin (patternSize 18) ↪ Fin 21,
    ∀ u v, (patternGraph 18).Adj u v → (targets (targetId 18)).Adj (f u) (f v) := by
  change ¬ ∃ f : Fin 7 ↪ Fin 21,
    ∀ u v, pattern18Graph.Adj u v → (targets 8).Adj (f u) (f v)
  rintro ⟨f,hf⟩
  have hm : pattern18Graph.map f ≤ targets 8 := by
    rw [SimpleGraph.map_le_iff_le_comap]
    exact hf
  exact target8_clique_free _ (SimpleGraph.IsNClique.mono hm pattern18_clique.map)
end Order11MiddleLeaves

-- all representative containment maps
namespace Order11MiddleLeaves
open ContainmentCertificate Order11MiddleOrbit.A03305
def containmentData : Array (Array (Nat × Nat)) := #[#[(18,159867408)],#[(18,177763872),(18,177762832),(18,159867408),(18,159867408),(18,177758736)],#[(18,177763873),(18,177763873),(18,177763873),(18,177762832),(18,159868227),(18,159868227),(18,177763872),(18,177762832),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,177762832),(18,159867408),(18,159867408),(18,159867408),(18,159867408),(18,177759555),(18,177762832),(18,177758736),(18,177758736),(18,177762832),(18,177694019),(18,177693200),(16,0xa5432109876)],#[(18,177763873),(18,177763873),(18,177763873),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,177762832),(18,159868227),(18,159868227),(18,159868227),(18,177763873),(18,177763873),(18,177763873),(18,177762832),(18,177763923),(18,177763923),(18,177763872),(18,177762832),(18,177763873),(18,177763873),(18,177763873),(18,177762832),(18,177763651),(18,177763651),(18,177763872),(18,177762832),(18,159867408),(18,177763873),(18,177762832),(18,177759555),(18,177762832),(18,177763872),(18,177762832),(18,159867408),(18,177763873),(18,177694019),(18,177762832),(18,159867408),(18,159867408),(18,159867408),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,177762832),(18,177762832),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,159867408),(18,177762832),(18,159867408),(18,159867408),(18,159867408),(18,177759555),(18,177759555),(18,177759555),(18,177762832),(18,177759555),(18,177759555),(16,0xa5432109876),(18,177762832),(18,177758736),(18,177763651),(18,177762832),(18,177758736),(18,177762832),(18,177758736),(18,177758736),(18,177758736),(18,177758736),(18,177694019),(18,177694019),(18,177762832),(18,177693200),(18,177693200),(18,177763651),(18,177762832),(18,177763651),(18,177762832),(18,177762832),(18,177762832),(18,177762832),(18,177694019),(18,177694019),(18,177694019),(16,6958686972295),(16,6958686972295),(16,6958686972295),(18,177693200),(18,177759555),(18,177693200),(18,177693200),(18,177759555),(18,177758736),(16,0xa5432109876),(16,0xa5432109876),(18,176645443),(18,176645443),(0,40074961432),(18,176644624),(18,176644624),(16,0xa5432109876),(1,32508171398),(16,0xa5432109876),(1,32558293382),(17,5785875290230),(16,6958686972295),(16,6958686972295)],#[(18,177763873),(18,177763873),(18,177763873),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,159868227),(18,177763873),(18,177763873),(18,177763873),(18,177763923),(18,177763923),(18,177763923),(18,177763923),(18,177763923),(18,177763923),(18,177763923),(18,177763923),(18,177762832),(18,177763923),(18,177763923),(18,177763923),(18,177763873),(18,177763873),(18,177763873),(18,177762832),(18,177763924),(18,177763924),(18,177763873),(18,177763873),(18,177763873),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(18,177762832),(18,177763651),(18,177763651),(18,177763651),(18,177763873),(18,177763873),(18,177763873),(18,177762832),(18,177763924),(18,177763924),(18,177763872),(18,177762832),(18,177763873),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177762832),(18,177759555),(18,177759555),(18,177763873),(18,177762832),(18,177763924),(18,177762832),(18,177763873),(18,177763873),(18,177763873),(18,177762832),(18,177763924),(18,177763924),(18,177763872),(18,177762832),(18,159867408),(18,177763873),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177763873),(18,177763924),(18,177763873),(18,177763924),(18,177763873),(18,177762832),(18,177763924),(18,177762832),(18,177763872),(18,177762832),(18,159867408),(18,177763873),(18,176645443),(18,176645443),(18,177763873),(18,177763924),(18,177762832),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,177762832),(18,159867408),(18,177763872),(18,177762832),(18,177763873),(18,177763873),(18,177763873),(18,177762832),(18,177763651),(18,177763651),(18,177763872),(18,177762832),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,177762832),(18,159867408),(18,159867408),(18,177762832),(18,177763873),(18,177763873),(18,177763873),(18,177762832),(3,728115578452),(3,654731258451),(18,177763872),(18,177762832),(18,159867408),(18,177763873),(18,177762832),(18,177759555),(18,177762832),(18,177762832),(18,177762832),(18,159867408),(18,177763873),(2,654621098785),(18,177763873),(18,177762832),(2,654888485634),(18,177762832),(18,177763872),(18,177762832),(18,159867408),(18,177763873),(18,177694019),(18,159867408),(18,159867408),(18,177763873),(2,453294506785),(18,177762832),(18,159867408),(18,159867408),(18,177763873),(18,177763873),(18,177763873),(18,177762832),(3,654784748064),(16,6958686972295),(18,177763872),(18,177762832),(18,177762832),(18,159867408),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,159867408),(18,159867408),(18,177763873),(18,177762832),(0,44082618633),(18,177763872),(18,177762832),(18,177762832),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,159867408),(18,177762832),(18,177762832),(18,177763873),(2,650326970421),(18,177762832),(18,159867408),(18,159867408),(18,177763872),(18,177762832),(18,159867408),(18,177762832),(18,159867408),(18,177762832),(18,159867408),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177759555),(18,177762832),(18,177759555),(18,177759555),(18,177759555),(16,0xa5432109876),(0,31199953430),(0,31199953430),(18,177762832),(0,31485166374),(0,31199953158),(16,0xa5432109876),(18,177762832),(18,177763651),(18,177763651),(18,177763651),(18,177762832),(18,177763651),(18,177763651),(0,31183175942),(18,177762832),(18,177758736),(18,177759555),(18,177762832),(18,177759555),(18,177762832),(0,31183175942),(18,177762832),(18,177758736),(0,31485166102),(3,728121033232),(18,177762832),(18,177758736),(18,177758736),(18,177758736),(18,177758736),(18,177763651),(18,177762832),(18,177758736),(18,177758736),(0,31451611398),(18,177762832),(18,177758736),(18,177762832),(18,177762832),(18,177758736),(0,30914740486),(18,177762832),(18,177758736),(18,177758736),(18,177762832),(18,177758736),(18,177758736),(18,177758736),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(0,35494916630),(0,35780129574),(18,177763651),(18,177763651),(0,35780129302),(18,177762832),(0,35780129030),(18,177762832),(0,35478139142),(18,177762832),(18,177693200),(18,177694019),(18,177694019),(18,177693200),(18,177693200),(0,35746574598),(18,177762832),(18,177693200),(18,177762832),(18,177693200),(18,177762832),(18,177693200),(18,177693200),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(18,177762832),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(18,177763651),(16,0xa5432109876),(18,177762832),(16,0x9543210a876),(18,177762832),(18,177763651),(18,177762832),(18,177763651),(18,177762832),(18,177762832),(4,728121033232),(18,177762832),(16,0x9543210a876),(16,0x9543210a876),(18,177762832),(4,728121033232),(18,177762832),(18,177762832),(18,177762832),(18,177762832),(18,177762832),(18,177762832),(18,177762832),(18,176645443),(18,176645443),(18,176645443),(0,40075031062),(5,0xa9876453210),(18,177762832),(18,176644624),(18,177762832),(18,176644624),(18,176644624),(18,177763651),(18,177763651),(18,177762832),(18,177762832),(18,177762832),(18,177763651),(18,177762832),(18,177763651),(18,177762832),(18,177762832),(18,177762832),(18,177763651),(18,177762832),(18,177762832),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(18,177694019),(16,6958686972295),(16,6958686972295),(16,6958686972295),(16,6958686972295),(16,6958686972295),(16,6958686972295),(0,35780125207),(16,6958686972295),(6,728121033504),(16,6958686972295),(16,6958686972295),(16,6958686972295),(18,177693200),(18,177759555),(18,177759555),(18,177759555),(0,35780125207),(0,35780125207),(0,35780125207),(18,177693200),(16,6958686972295),(16,6958686972295),(18,177693200),(18,177693200),(6,728120823891),(18,177759555),(3,727601780035),(16,6958686972295),(16,6958686972295),(18,177693200),(18,177693200),(0,35494912535),(18,177693200),(18,177693200),(18,177759555),(18,177759555),(18,177759555),(4,728120963605),(4,728120959237),(7,0xa9876543210),(18,177758736),(18,177759555),(18,177758736),(18,177758736),(18,177694019),(18,177694019),(8,0xa9876213540),(18,177693200),(18,177693200),(16,0xa5432109876),(4,728120963605),(16,0x9543210a876),(16,0xa5432109876),(4,728120959237),(16,0x9543210a876),(16,0xa5432109876),(0,40075026967),(5,0xa9687120543),(1,36803138678),(1,36819915894),(10,0xa9876543210),(1,36853260662),(1,36870037878),(16,0xa5432109876),(9,0xa8976543120),(9,0xa9867543120),(16,0xa5432109876),(9,0xa8976210453),(9,0xa9867210453),(16,0x9543210a876),(16,0x9543210a876),(17,5785875290230),(18,176645443),(18,176645443),(18,176645443),(18,176645443),(18,176645443),(18,176645443),(18,176645443),(0,39789748760),(0,40074961704),(0,40074961432),(6,719816311584),(0,40074961432),(12,0xa9874653210),(0,40074961160),(0,40074961432),(0,39772971272),(0,40074961432),(18,176644624),(18,177694019),(18,177694019),(18,176644624),(18,176644624),(0,40041406728),(6,719816101971),(18,176644624),(12,0xa9861720543),(18,176644624),(0,39789748760),(18,176644624),(18,176644624),(16,0xa5432109876),(1,32508171398),(1,32508171398),(1,32524948614),(1,32524948614),(1,32491394182),(16,0xa5432109876),(1,32508298118),(16,0xa5432109876),(1,32558420102),(13,0xa9876543210),(1,32558293382),(14,0xa9876543210),(1,32558293382),(1,32575070598),(1,32575070598),(1,32541516166),(18,177694019),(18,177694019),(4,719816311315),(18,177693200),(18,177693200),(16,0xa5432109876),(17,5785875290230),(18,159868227),(18,159868227),(18,159868227),(0,44367831577),(5,8411846608180),(0,44367831577),(18,159867408),(5,9515119686145),(18,159867408),(18,159867408),(1,37068428438),(1,37085205654),(10,8291050652500),(1,37118550422),(1,37135327638),(17,5785875290230),(15,728121033505),(11,0x987a6321054),(17,5785875290230),(15,728121033232),(11,0x987a6210354),(16,6958686972295),(16,6958686972295),(16,6958686972295),(16,6958686972295),(16,6958686972295),(16,6958686972295),(16,6958686972295),(10,7191810813985),(16,6958686972295),(16,6958686972295),(11,0xa8697321504),(11,0xa8697210534),(17,5785875290230)]]
def selectedPattern (k j : Nat) : Nat := ((containmentData[k]!)[j]!).1
def selectedImage (k j u : Nat) : Nat := (((containmentData[k]!)[j]!).2).shiftRight (4*u)%16
def containmentCheck (k j : Nat) : Bool :=
  decide (selectedPattern k j < 19) &&
    ContainmentCertificate.check (patternSize (selectedPattern k j)) 11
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
theorem checkedContainmentLayer2Block0 : CheckedBlocks.block (containmentCheck 2) 25 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block1 : CheckedBlocks.block (containmentCheck 2) 25 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block2 : CheckedBlocks.block (containmentCheck 2) 25 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block3 : CheckedBlocks.block (containmentCheck 2) 25 4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block4 : CheckedBlocks.block (containmentCheck 2) 25 4 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block5 : CheckedBlocks.block (containmentCheck 2) 25 4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2Block6 : CheckedBlocks.block (containmentCheck 2) 25 4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer2 : (List.range 25).all (containmentCheck 2) = true := by
  apply CheckedBlocks.all_of_blocks (containmentCheck 2) 25 4 7 (by decide) (by decide)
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
theorem checkedContainmentLayer3Block0 : CheckedBlocks.block (containmentCheck 3) 119 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block1 : CheckedBlocks.block (containmentCheck 3) 119 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block2 : CheckedBlocks.block (containmentCheck 3) 119 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block3 : CheckedBlocks.block (containmentCheck 3) 119 4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block4 : CheckedBlocks.block (containmentCheck 3) 119 4 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block5 : CheckedBlocks.block (containmentCheck 3) 119 4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block6 : CheckedBlocks.block (containmentCheck 3) 119 4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block7 : CheckedBlocks.block (containmentCheck 3) 119 4 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block8 : CheckedBlocks.block (containmentCheck 3) 119 4 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block9 : CheckedBlocks.block (containmentCheck 3) 119 4 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block10 : CheckedBlocks.block (containmentCheck 3) 119 4 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block11 : CheckedBlocks.block (containmentCheck 3) 119 4 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block12 : CheckedBlocks.block (containmentCheck 3) 119 4 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block13 : CheckedBlocks.block (containmentCheck 3) 119 4 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block14 : CheckedBlocks.block (containmentCheck 3) 119 4 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block15 : CheckedBlocks.block (containmentCheck 3) 119 4 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block16 : CheckedBlocks.block (containmentCheck 3) 119 4 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block17 : CheckedBlocks.block (containmentCheck 3) 119 4 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block18 : CheckedBlocks.block (containmentCheck 3) 119 4 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block19 : CheckedBlocks.block (containmentCheck 3) 119 4 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block20 : CheckedBlocks.block (containmentCheck 3) 119 4 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block21 : CheckedBlocks.block (containmentCheck 3) 119 4 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block22 : CheckedBlocks.block (containmentCheck 3) 119 4 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block23 : CheckedBlocks.block (containmentCheck 3) 119 4 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block24 : CheckedBlocks.block (containmentCheck 3) 119 4 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block25 : CheckedBlocks.block (containmentCheck 3) 119 4 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block26 : CheckedBlocks.block (containmentCheck 3) 119 4 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block27 : CheckedBlocks.block (containmentCheck 3) 119 4 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block28 : CheckedBlocks.block (containmentCheck 3) 119 4 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3Block29 : CheckedBlocks.block (containmentCheck 3) 119 4 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer3 : (List.range 119).all (containmentCheck 3) = true := by
  apply CheckedBlocks.all_of_blocks (containmentCheck 3) 119 4 30 (by decide) (by decide)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block0 : CheckedBlocks.block (containmentCheck 4) 540 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block1 : CheckedBlocks.block (containmentCheck 4) 540 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block2 : CheckedBlocks.block (containmentCheck 4) 540 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block3 : CheckedBlocks.block (containmentCheck 4) 540 4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block4 : CheckedBlocks.block (containmentCheck 4) 540 4 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block5 : CheckedBlocks.block (containmentCheck 4) 540 4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block6 : CheckedBlocks.block (containmentCheck 4) 540 4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block7 : CheckedBlocks.block (containmentCheck 4) 540 4 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block8 : CheckedBlocks.block (containmentCheck 4) 540 4 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block9 : CheckedBlocks.block (containmentCheck 4) 540 4 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block10 : CheckedBlocks.block (containmentCheck 4) 540 4 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block11 : CheckedBlocks.block (containmentCheck 4) 540 4 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block12 : CheckedBlocks.block (containmentCheck 4) 540 4 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block13 : CheckedBlocks.block (containmentCheck 4) 540 4 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block14 : CheckedBlocks.block (containmentCheck 4) 540 4 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block15 : CheckedBlocks.block (containmentCheck 4) 540 4 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block16 : CheckedBlocks.block (containmentCheck 4) 540 4 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block17 : CheckedBlocks.block (containmentCheck 4) 540 4 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block18 : CheckedBlocks.block (containmentCheck 4) 540 4 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block19 : CheckedBlocks.block (containmentCheck 4) 540 4 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block20 : CheckedBlocks.block (containmentCheck 4) 540 4 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block21 : CheckedBlocks.block (containmentCheck 4) 540 4 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block22 : CheckedBlocks.block (containmentCheck 4) 540 4 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block23 : CheckedBlocks.block (containmentCheck 4) 540 4 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block24 : CheckedBlocks.block (containmentCheck 4) 540 4 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block25 : CheckedBlocks.block (containmentCheck 4) 540 4 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block26 : CheckedBlocks.block (containmentCheck 4) 540 4 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block27 : CheckedBlocks.block (containmentCheck 4) 540 4 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block28 : CheckedBlocks.block (containmentCheck 4) 540 4 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block29 : CheckedBlocks.block (containmentCheck 4) 540 4 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block30 : CheckedBlocks.block (containmentCheck 4) 540 4 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block31 : CheckedBlocks.block (containmentCheck 4) 540 4 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block32 : CheckedBlocks.block (containmentCheck 4) 540 4 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block33 : CheckedBlocks.block (containmentCheck 4) 540 4 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block34 : CheckedBlocks.block (containmentCheck 4) 540 4 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block35 : CheckedBlocks.block (containmentCheck 4) 540 4 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block36 : CheckedBlocks.block (containmentCheck 4) 540 4 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block37 : CheckedBlocks.block (containmentCheck 4) 540 4 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block38 : CheckedBlocks.block (containmentCheck 4) 540 4 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block39 : CheckedBlocks.block (containmentCheck 4) 540 4 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block40 : CheckedBlocks.block (containmentCheck 4) 540 4 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block41 : CheckedBlocks.block (containmentCheck 4) 540 4 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block42 : CheckedBlocks.block (containmentCheck 4) 540 4 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block43 : CheckedBlocks.block (containmentCheck 4) 540 4 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block44 : CheckedBlocks.block (containmentCheck 4) 540 4 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block45 : CheckedBlocks.block (containmentCheck 4) 540 4 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block46 : CheckedBlocks.block (containmentCheck 4) 540 4 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block47 : CheckedBlocks.block (containmentCheck 4) 540 4 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block48 : CheckedBlocks.block (containmentCheck 4) 540 4 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block49 : CheckedBlocks.block (containmentCheck 4) 540 4 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block50 : CheckedBlocks.block (containmentCheck 4) 540 4 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block51 : CheckedBlocks.block (containmentCheck 4) 540 4 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block52 : CheckedBlocks.block (containmentCheck 4) 540 4 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block53 : CheckedBlocks.block (containmentCheck 4) 540 4 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block54 : CheckedBlocks.block (containmentCheck 4) 540 4 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block55 : CheckedBlocks.block (containmentCheck 4) 540 4 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block56 : CheckedBlocks.block (containmentCheck 4) 540 4 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block57 : CheckedBlocks.block (containmentCheck 4) 540 4 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block58 : CheckedBlocks.block (containmentCheck 4) 540 4 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block59 : CheckedBlocks.block (containmentCheck 4) 540 4 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block60 : CheckedBlocks.block (containmentCheck 4) 540 4 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block61 : CheckedBlocks.block (containmentCheck 4) 540 4 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block62 : CheckedBlocks.block (containmentCheck 4) 540 4 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block63 : CheckedBlocks.block (containmentCheck 4) 540 4 63 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block64 : CheckedBlocks.block (containmentCheck 4) 540 4 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block65 : CheckedBlocks.block (containmentCheck 4) 540 4 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block66 : CheckedBlocks.block (containmentCheck 4) 540 4 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block67 : CheckedBlocks.block (containmentCheck 4) 540 4 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block68 : CheckedBlocks.block (containmentCheck 4) 540 4 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block69 : CheckedBlocks.block (containmentCheck 4) 540 4 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block70 : CheckedBlocks.block (containmentCheck 4) 540 4 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block71 : CheckedBlocks.block (containmentCheck 4) 540 4 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block72 : CheckedBlocks.block (containmentCheck 4) 540 4 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block73 : CheckedBlocks.block (containmentCheck 4) 540 4 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block74 : CheckedBlocks.block (containmentCheck 4) 540 4 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block75 : CheckedBlocks.block (containmentCheck 4) 540 4 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block76 : CheckedBlocks.block (containmentCheck 4) 540 4 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block77 : CheckedBlocks.block (containmentCheck 4) 540 4 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block78 : CheckedBlocks.block (containmentCheck 4) 540 4 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block79 : CheckedBlocks.block (containmentCheck 4) 540 4 79 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block80 : CheckedBlocks.block (containmentCheck 4) 540 4 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block81 : CheckedBlocks.block (containmentCheck 4) 540 4 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block82 : CheckedBlocks.block (containmentCheck 4) 540 4 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block83 : CheckedBlocks.block (containmentCheck 4) 540 4 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block84 : CheckedBlocks.block (containmentCheck 4) 540 4 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block85 : CheckedBlocks.block (containmentCheck 4) 540 4 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block86 : CheckedBlocks.block (containmentCheck 4) 540 4 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block87 : CheckedBlocks.block (containmentCheck 4) 540 4 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block88 : CheckedBlocks.block (containmentCheck 4) 540 4 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block89 : CheckedBlocks.block (containmentCheck 4) 540 4 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block90 : CheckedBlocks.block (containmentCheck 4) 540 4 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block91 : CheckedBlocks.block (containmentCheck 4) 540 4 91 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block92 : CheckedBlocks.block (containmentCheck 4) 540 4 92 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block93 : CheckedBlocks.block (containmentCheck 4) 540 4 93 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block94 : CheckedBlocks.block (containmentCheck 4) 540 4 94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block95 : CheckedBlocks.block (containmentCheck 4) 540 4 95 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block96 : CheckedBlocks.block (containmentCheck 4) 540 4 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block97 : CheckedBlocks.block (containmentCheck 4) 540 4 97 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block98 : CheckedBlocks.block (containmentCheck 4) 540 4 98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block99 : CheckedBlocks.block (containmentCheck 4) 540 4 99 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block100 : CheckedBlocks.block (containmentCheck 4) 540 4 100 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block101 : CheckedBlocks.block (containmentCheck 4) 540 4 101 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block102 : CheckedBlocks.block (containmentCheck 4) 540 4 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block103 : CheckedBlocks.block (containmentCheck 4) 540 4 103 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block104 : CheckedBlocks.block (containmentCheck 4) 540 4 104 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block105 : CheckedBlocks.block (containmentCheck 4) 540 4 105 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block106 : CheckedBlocks.block (containmentCheck 4) 540 4 106 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block107 : CheckedBlocks.block (containmentCheck 4) 540 4 107 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block108 : CheckedBlocks.block (containmentCheck 4) 540 4 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block109 : CheckedBlocks.block (containmentCheck 4) 540 4 109 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block110 : CheckedBlocks.block (containmentCheck 4) 540 4 110 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block111 : CheckedBlocks.block (containmentCheck 4) 540 4 111 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block112 : CheckedBlocks.block (containmentCheck 4) 540 4 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block113 : CheckedBlocks.block (containmentCheck 4) 540 4 113 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block114 : CheckedBlocks.block (containmentCheck 4) 540 4 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block115 : CheckedBlocks.block (containmentCheck 4) 540 4 115 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block116 : CheckedBlocks.block (containmentCheck 4) 540 4 116 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block117 : CheckedBlocks.block (containmentCheck 4) 540 4 117 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block118 : CheckedBlocks.block (containmentCheck 4) 540 4 118 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block119 : CheckedBlocks.block (containmentCheck 4) 540 4 119 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block120 : CheckedBlocks.block (containmentCheck 4) 540 4 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block121 : CheckedBlocks.block (containmentCheck 4) 540 4 121 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block122 : CheckedBlocks.block (containmentCheck 4) 540 4 122 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block123 : CheckedBlocks.block (containmentCheck 4) 540 4 123 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block124 : CheckedBlocks.block (containmentCheck 4) 540 4 124 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block125 : CheckedBlocks.block (containmentCheck 4) 540 4 125 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block126 : CheckedBlocks.block (containmentCheck 4) 540 4 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block127 : CheckedBlocks.block (containmentCheck 4) 540 4 127 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block128 : CheckedBlocks.block (containmentCheck 4) 540 4 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block129 : CheckedBlocks.block (containmentCheck 4) 540 4 129 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block130 : CheckedBlocks.block (containmentCheck 4) 540 4 130 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block131 : CheckedBlocks.block (containmentCheck 4) 540 4 131 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block132 : CheckedBlocks.block (containmentCheck 4) 540 4 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block133 : CheckedBlocks.block (containmentCheck 4) 540 4 133 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4Block134 : CheckedBlocks.block (containmentCheck 4) 540 4 134 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkedContainmentLayer4 : (List.range 540).all (containmentCheck 4) = true := by
  apply CheckedBlocks.all_of_blocks (containmentCheck 4) 540 4 135 (by decide) (by decide)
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
def PatternRejected (p : Nat) : Prop := ¬ ∃ f : Fin (patternSize p) ↪ Fin 21,
  ∀ u v, (patternGraph p).Adj u v → (targets (targetId p)).Adj (f u) (f v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rejected_from_search (search : ∀ p, p < 18 → PatternRejected p)
    (p : Nat) (hp : p < 19) : PatternRejected p := by
  by_cases h : p < 18
  · exact search p h
  · have he : p = 18 := by omega
    subst p
    exact pattern18_rejected

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rejected_of_rows (search : ∀ p, p < 18 → PatternRejected p)
    (G : SimpleGraph (Fin 11)) (k j : Nat) (hk : k ≤ depth) (hj : j < count k)
    (hrow : ∀ u v : Fin 11, G.Adj u v ↔ (sourceRows k j u.val).testBit v.val = true) :
    ∃ i : Fin 9, ¬ ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
      ∀ u v, G.Adj u v → (targets i).Adj (f u) (f v) := by
  have hcheck := Bool.and_eq_true_iff.mp (all_containment_checked k j hk hj)
  have hp : selectedPattern k j < 19 := of_decide_eq_true hcheck.1
  have hc := ContainmentCertificate.contained_of_check (patternRow (selectedPattern k j))
    (sourceRows k j) (selectedImage k j) G hrow hcheck.2
  have hn := ContainmentCertificate.no_embedding_of_contained
    (patternGraph (selectedPattern k j)) G (targets (targetId (selectedPattern k j)))
    hc (rejected_from_search search _ hp)
  refine ⟨targetId (selectedPattern k j), ?_⟩
  rintro ⟨f,hf,ha⟩
  exact hn ⟨⟨f,hf⟩,ha⟩

end Order11MiddleLeaves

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

def A03305_middle_base : SimpleGraph (Fin 11) := flatCanonical cycle5 ![0,3,3,0,5]
instance : DecidableRel A03305_middle_base.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,3,3,0,5])).symm i).1
    ((finSigmaFinEquiv (n := ![0,3,3,0,5])).symm j).1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A03305_middle_baseEdges :
    Order11MiddleOrbit.A03305.baseEdges = A03305_middle_base.edgeFinset := by
  have h : ∀ i j : Fin 11, s(i,j) ∈ Order11MiddleOrbit.A03305.baseEdges ↔
      A03305_middle_base.Adj i j := by decide +kernel
  apply Finset.ext
  intro e
  refine Sym2.ind ?_ e
  intro i j
  exact (h i j).trans
    (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet A03305_middle_base)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A03305_middle_depth : Order11MiddleOrbit.A03305.baseEdges.card - 42 ≤
    Order11MiddleOrbit.A03305.depth := by decide +kernel

def MiddleReject11 (T : Fin 9 → SimpleGraph (Fin 21)) (a : Fin 5 → ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin (∑ i, a i)), G ≤ flatCanonical cycle5 a →
    42 ≤ G.edgeSet.ncard → ∃ i : Fin 9,
    ¬ ∃ f : Fin (∑ i, a i) ↪ Fin 21, ∀ u v, G.Adj u v → (T i).Adj (f u) (f v)

theorem A03305_middle_reject (T : Fin 9 → SimpleGraph (Fin 21))
    (leaves : ∀ k, k ≤ Order11MiddleOrbit.A03305.depth →
      ∀ j, j < Order11MiddleOrbit.A03305.count k → ∃ i : Fin 9,
      ¬ ∃ f : Fin 11 → Fin 21, Function.Injective f ∧ ∀ u v,
        (Order11MiddleOrbit.A03305.graph k j).Adj u v → (T i).Adj (f u) (f v)) :
    MiddleReject11 T ![0,3,3,0,5] :=
  family_orbit_reject A03305_middle_base T 42
    Order11MiddleOrbit.A03305.depth Order11MiddleOrbit.A03305.baseEdges
    A03305_middle_baseEdges A03305_middle_depth Order11MiddleOrbit.A03305.count
    Order11MiddleOrbit.A03305.representative Order11MiddleOrbit.A03305.packedCoverage leaves

theorem middle11_canonical (T : Fin 9 → SimpleGraph (Fin 21))
    (hc : MiddleReject11 T ![0,3,3,0,5])
    (b : Fin 5 → Fin 6) (hb : b ∈ allocationLists 1) :
    (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard = 46 →
      MiddleReject11 T (fun i => (b i).val) := by
  change b ∈ {![0,1,4,1,5], ![0,2,4,0,5], ![0,2,5,0,4], ![0,3,2,1,5],
    ![0,3,3,0,5], ![0,3,4,0,4], ![0,4,1,1,5]} at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv : (fun i : Fin 5 => ((![0,1,4,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,1,4,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ((∑ i : Fin 5, (![0,1,4,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,1,4,1,5] : Fin 5 → ℕ) i * (![0,1,4,1,5] : Fin 5 → ℕ) (i+1)) ≠ 46 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,2,4,0,5] : Fin 5 → Fin 6) i).val) =
        (![0,2,4,0,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ((∑ i : Fin 5, (![0,2,4,0,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,2,4,0,5] : Fin 5 → ℕ) i * (![0,2,4,0,5] : Fin 5 → ℕ) (i+1)) ≠ 46 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,2,5,0,4] : Fin 5 → Fin 6) i).val) =
        (![0,2,5,0,4] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ((∑ i : Fin 5, (![0,2,5,0,4] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,2,5,0,4] : Fin 5 → ℕ) i * (![0,2,5,0,4] : Fin 5 → ℕ) (i+1)) ≠ 46 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,3,2,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,3,2,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ((∑ i : Fin 5, (![0,3,2,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,3,2,1,5] : Fin 5 → ℕ) i * (![0,3,2,1,5] : Fin 5 → ℕ) (i+1)) ≠ 46 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,3,3,0,5] : Fin 5 → Fin 6) i).val) =
        (![0,3,3,0,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact hc
  · have hv : (fun i : Fin 5 => ((![0,3,4,0,4] : Fin 5 → Fin 6) i).val) =
        (![0,3,4,0,4] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ((∑ i : Fin 5, (![0,3,4,0,4] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,3,4,0,4] : Fin 5 → ℕ) i * (![0,3,4,0,4] : Fin 5 → ℕ) (i+1)) ≠ 46 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,4,1,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,4,1,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ((∑ i : Fin 5, (![0,4,1,1,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,4,1,1,5] : Fin 5 → ℕ) i * (![0,4,1,1,5] : Fin 5 → ℕ) (i+1)) ≠ 46 := by
      decide +kernel
    exact False.elim (hn h)

theorem middle11_bound (T : Fin 9 → SimpleGraph (Fin 21))
    (hc : MiddleReject11 T ![0,3,3,0,5])
    (G : SimpleGraph (Fin 11)) (f0 : Fin 11 ↪ Fin 21)
    (hG : G ≤ (balancedHost 21)ᶜ.comap f0)
    (hbase : ((balancedHost 21)ᶜ.comap f0).edgeSet.ncard = 46)
    (hplace : ∀ i : Fin 9, ∃ f : Fin 11 ↪ Fin 21, G ≤ (T i).comap f) :
    G.edgeSet.ncard ≤ 41 := by
  classical
  by_contra hbad
  have h42 : 42 ≤ G.edgeSet.ncard := Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hbad)
  have hcard : 42 ≤ G.edgeFinset.card := by rwa [edge_ncard_eq_card] at h42
  have hcapacity : ∀ i, fiberSize (@balancedColor 21) i ≤ capacities 1 i := by
    intro i
    exact le_of_eq (balanced_capacity 1 i)
  have hcap : ∀ i, capacities 1 i ≤ 5 := by decide +kernel
  obtain ⟨b,hb,⟨iso⟩⟩ := normalize_to_allowed_flat_iso 11 42 (by simp)
    (@balancedColor 21) (capacities 1) (allocationLists 1) hcapacity hcap
    allocationCheck11 f0 G hG hcard
  let e := iso.toEquiv
  have he : G.map e.toEmbedding ≤ flatCanonical cycle5 (fun i => (b i).val) := by
    rw [map_le_iff_le_comap]
    intro u v huv
    exact iso.map_rel_iff.mpr (hG huv)
  have hbcard : (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard = 46 := by
    rw [← edge_ncard_iso _ _ iso]
    exact hbase
  have hecard : 42 ≤ (G.map e.toEmbedding).edgeSet.ncard := by
    rw [edge_ncard_equiv_map]
    exact h42
  obtain ⟨i,hi⟩ := middle11_canonical T hc b hb hbcard (G.map e.toEmbedding) he hecard
  obtain ⟨f,hf⟩ := hplace i
  apply hi
  refine ⟨e.symm.toEmbedding.trans f, ?_⟩
  intro u v huv
  exact map_placement G (T i) e f hf huv

def middleEncoded11 (mask : Nat) : SimpleGraph (Fin 21) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val*21+(max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [min_comm j i,max_comm j i] using h.2⟩⟩
  loopless := ⟨by intro i; simp⟩

theorem middle11_from_host_family (T : Fin 9 → SimpleGraph (Fin 21))
    (masks : Fin 9 → Nat) (hgood : ∀ i, (middleEncoded11 (masks i)).CliqueFree 3)
    (heq : ∀ i, (middleEncoded11 (masks i))ᶜ = T i)
    (hc : MiddleReject11 T ![0,3,3,0,5]) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  refine ⟨9, masks, hgood, ?_⟩
  intro f0 f B D hbase _
  have hb : B = (balancedHost 21)ᶜ.comap f0 := by
    dsimp only [B]
    rw [mathlib_cycleGraph_eq]
    rfl
  have hD : D ≤ (balancedHost 21)ᶜ.comap f0 := by
    rw [← hb]
    exact inf_le_left
  apply middle11_bound T hc D f0 hD
  · rwa [← hb]
  · intro i
    refine ⟨f i,?_⟩
    rw [← heq i]
    exact inf_le_right.trans (iInf_le _ i)

end Problem14.H3

namespace Problem14.H3
theorem middle11_exact_from_patterns
    (search : ∀ p, p < 18 → Order11MiddleLeaves.PatternRejected p) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  apply middle11_from_host_family Order11MiddleLeaves.targets Order11MiddleLeaves.masks
  · exact Order11MiddleLeaves.encoded_triangle_free
  · intro i
    change (Order11MiddleLeaves.encoded (Order11MiddleLeaves.masks i))ᶜ = _
    rw [← Order11MiddleLeaves.hosts_eq_encoded]
    rfl
  · apply A03305_middle_reject
    intro k hk j hj
    exact Order11MiddleLeaves.rejected_of_rows search
      (Order11MiddleOrbit.A03305.graph k j) k j hk hj
      (Order11MiddleOrbit.A03305.graph_adj_iff k j hk hj)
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

namespace Middle11Search0
open NormalizedEmbedding
def sourceRows : List Nat := [510,509,507,487,487,31,31,31,31]
def targetRows : List Nat := [2096368,319484,606202,255990,1001967,963039,449727,736383,2089534,1965326,1178319,1922775,1879783,1808301,1544027,1472363,1732509,1958393,1760115,1522613,1048321]
def sourceTwinRows : List Nat := [7,7,7,24,24,480,480,480,480]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [3,4,5,0,8,1,2,6,7]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2096368,2096368,2096368,2096368,2096368,2096368,2096368,2096368]),(2097149,d 1 [319484,319484,319484,319484,319484,319484,319484,319484]),(2097147,d 1 [606200,606200,606202,606202,606202,606202,606202,606202]),(2097143,d 1 [255984,255984,255990,255990,255990,255990,255990,255990]),(2097135,d 1 [1001952,1001952,1001967,1001967,1001967,1001967,1001967,1001967]),(2097119,d 1 [963008,963008,963039,963039,963039,963039,963039,963039]),(2097087,d 1 [449664,449664,449727,449727,449727,449727,449727,449727]),(2097023,d 1 [736256,736256,736383,736383,736383,736383,736383,736383])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 8 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 8 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [2089472,2089472,2089534,2089534,2089534,2089534,2089534,2089534]),(2096639,d 1 [1965056,1965056,1965326,1965326,1965326,1965326,1965326,1965326]),(2096127,d 1 [1177600,1177600,1178319,1178319,1178319,1178319,1178319,1178319]),(2095103,d 1 [1921024,1921024,1922775,1922775,1922775,1922775,1922775,1922775]),(2093055,d 1 [1875968,1875968,1879783,1879783,1879783,1879783,1879783,1879783]),(2088959,d 1 [1802240,1802240,1808301,1808301,1808301,1808301,1808301,1808301]),(2080767,d 1 [1540096,1540096,1544027,1544027,1544027,1544027,1544027,1544027]),(2064383,d 1 [1441792,1441792,1472363,1472363,1472363,1472363,1472363,1472363])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 8 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 8 := ⟨s1 i,h1 i⟩
def s2 : Fin 4 → Nat × List (Nat × Nat) := ![(2031615,d 1 [1703936,1703936,1732509,1732509,1732509,1732509,1732509,1732509]),(1966079,d 1 [1835008,1835008,1958393,1958393,1958393,1958393,1958393,1958393]),(1835007,d 1 [1572864,1572864,1760115,1760115,1760115,1760115,1760115,1760115]),(1572863,d 1 [1048576,1048576,1522613,1522613,1522613,1522613,1522613,1522613])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 4) : problem.run 8 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 4) : problem.Cert 8 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 9 := ![problem.fastStep 8 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3] (by decide +kernel)]
def finalCert : problem.Cert 9 := b3 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 9 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 9 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 9 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 9
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 9
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 9).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search0

namespace Middle11Search1
open NormalizedEmbedding
def sourceRows : List Nat := [502,505,505,502,495,223,63,63,31]
def targetRows : List Nat := [2035704,1112060,1112058,1888199,1260519,1260503,1748543,1400127,1399999,1748095,1887183,2033657,1040822,1036918,1029518,1013326,981425,916081,785801,523849,4095]
def sourceTwinRows : List Nat := [9,6,6,9,16,32,192,192,256]
def targetTwinRows : List Nat := [2049,6,6,1032,48,48,576,384,384,576,1032,2049,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [0,1,7,8,5,4,2,3,6]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2035704,2035704,2097150,2035704,2035704,2035704,2035704,2035704]),(2097149,d 1 [1112060,1112060,2097148,1112060,1112060,1112060,1112060,1112060]),(2097143,d 1 [1888199,1888199,2097136,1888199,1888199,1888199,1888199,1888199]),(2097135,d 1 [1260519,1260519,2097120,1260519,1260519,1260519,1260519,1260519]),(2097087,d 1 [1748543,1748543,2097024,1748543,1748543,1748543,1748543,1748543]),(2097023,d 1 [1400127,1400127,2096896,1400127,1400127,1400127,1400127,1400127]),(2093055,d 1 [1040822,1040822,2088960,1040822,1040822,1040822,1040822,1040822]),(2088959,d 1 [1036918,1036918,2080768,1036918,1036918,1036918,1036918,1036918])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 8 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 8 := ⟨s0 i,h0 i⟩
def s1 : Fin 7 → Nat × List (Nat × Nat) := ![(2080767,d 1 [1029518,1029518,2064384,1029518,1029518,1029518,1029518,1029518]),(2064383,d 1 [1013326,1013326,2031616,1013326,1013326,1013326,1013326,1013326]),(2031615,d 1 [981425,981425,1966080,981425,981425,981425,981425,981425]),(1966079,d 1 [916081,916081,1835008,916081,916081,916081,916081,916081]),(1835007,d 1 [785801,785801,1572864,785801,785801,785801,785801,785801]),(1572863,d 1 [523849,523849,1048576,523849,523849,523849,523849,523849]),(1048575,d 1 [4095,4095,0,4095,4095,4095,4095,4095])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 7) : problem.run 8 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 7) : problem.Cert 8 := ⟨s1 i,h1 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : Fin 1 → problem.Cert 9 := ![problem.fastStep 8 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6] (by decide +kernel)]
def finalCert : problem.Cert 9 := b2 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 9 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 9 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 9 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 9
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 9
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 9).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search1

namespace Middle11Search2
open NormalizedEmbedding
def sourceRows : List Nat := [1022,509,507,999,423,415,655,639,63,201]
def targetRows : List Nat := [2095166,2090801,1997545,2071765,1703307,523079,499628,1605468,130802,1992166,2065370,127485,125437,1596343,1588151,466299,433531,1934959,1803887,1468063,943775]
def sourceTwinRows : List Nat := [1,6,6,8,16,32,64,128,256,512]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [9,5,6,7,2,4,1,8,3,0]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2095102,d 2 [127036,127036,127036,127036,127036,127036,127036,127484]),(2095099,d 2 [28904,28905,28905,28905,28905,28905,28905,127481]),(2095095,d 2 [102608,102613,102613,102613,102613,102613,102613,127477]),(2095087,d 2 [127360,127369,127369,127369,127369,127369,127369,127469]),(2095071,d 2 [127296,127301,127301,127301,127301,127301,127301,127453]),(2095039,d 2 [102784,102828,102828,102828,102828,102828,102828,127421]),(2094975,d 2 [28928,29020,29020,29020,29020,29020,29020,127357]),(2094847,d 2 [126976,127216,127216,127216,127216,127216,127216,127229])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 8 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 8 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2091007,d 2 [122880,123389,123389,123389,123389,123389,123389,123389]),(2086911,d 2 [16384,20917,20917,20917,20917,20917,20917,119293]),(2062335,d 2 [65536,70009,70009,70009,70009,70009,70009,94717]),(2088958,d 2 [1595446,1595446,1595446,1595446,1595446,1595446,1595446,1596342]),(2088957,d 2 [1590064,1590065,1590065,1590065,1590065,1590065,1590065,1596341]),(2088955,d 2 [1596064,1596065,1596065,1596065,1596065,1596065,1596065,1596339]),(2088943,d 2 [1595776,1595779,1595779,1595779,1595779,1595779,1595779,1596327]),(2088927,d 2 [23296,23303,23303,23303,23303,23303,23303,1596311])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 8 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 8 := ⟨s1 i,h1 i⟩
def s2 : Fin 8 → Nat × List (Nat × Nat) := ![(2088831,d 2 [1596160,1596180,1596180,1596180,1596180,1596180,1596180,1596215]),(2088703,d 2 [23040,23218,23218,23218,23218,23218,23218,1596087]),(2088447,d 2 [1589248,1589670,1589670,1589670,1589670,1589670,1589670,1595831]),(2086911,d 2 [20480,20917,20917,20917,20917,20917,20917,1594295]),(2072575,d 2 [1572864,1579959,1579959,1579959,1579959,1579959,1579959,1579959]),(1564671,d 2 [1048576,1065623,1065623,1065623,1065623,1065623,1065623,1072055]),(2064382,d 2 [464954,464954,464954,464954,464954,464954,464954,466298]),(2064381,d 2 [460080,460081,460081,460081,460081,460081,460081,466297])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 8) : problem.run 8 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 8 := ⟨s2 i,h2 i⟩
def s3 : Fin 8 → Nat × List (Nat × Nat) := ![(2064375,d 2 [466000,466001,466001,466001,466001,466001,466001,466291]),(2064367,d 2 [72960,72971,72971,72971,72971,72971,72971,466283]),(2064351,d 2 [465216,465219,465219,465219,465219,465219,465219,466267]),(2064319,d 2 [466176,466216,466216,466216,466216,466216,466216,466235]),(2064127,d 2 [72704,72818,72818,72818,72818,72818,72818,466043]),(2063359,d 2 [458752,459098,459098,459098,459098,459098,459098,465275]),(2062335,d 2 [69632,70009,70009,70009,70009,70009,70009,464251]),(1998847,d 2 [393216,400763,400763,400763,400763,400763,400763,400763])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 (i : Fin 8) : problem.run 8 (s3 i) = false := by fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 8 := ⟨s3 i,h3 i⟩
def s4 : Fin 8 → Nat × List (Nat × Nat) := ![(1933311,d 2 [262144,328811,328811,328811,328811,328811,328811,335227]),(1966078,d 2 [1933358,1933358,1933358,1933358,1933358,1933358,1933358,1934958]),(1966077,d 2 [1934880,1934881,1934881,1934881,1934881,1934881,1934881,1934957]),(1966075,d 2 [1835624,1835625,1835625,1835625,1835625,1835625,1835625,1934955]),(1966071,d 2 [1934400,1934405,1934405,1934405,1934405,1934405,1934405,1934951]),(1966047,d 2 [361024,361031,361031,361031,361031,361031,361031,1934927]),(1966015,d 2 [361984,362028,362028,362028,362028,362028,362028,1934895]),(1965567,d 2 [1836032,1836134,1836134,1836134,1836134,1836134,1836134,1934447])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 (i : Fin 8) : problem.run 8 (s4 i) = false := by fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 8 := ⟨s4 i,h4 i⟩
def s5 : Fin 8 → Nat × List (Nat × Nat) := ![(1965055,d 2 [1933312,1933898,1933898,1933898,1933898,1933898,1933898,1933935]),(1933311,d 2 [327680,328811,328811,328811,328811,328811,328811,1902191]),(1703935,d 2 [1572864,1672815,1672815,1672815,1672815,1672815,1672815,1672815]),(1441791,d 2 [1048576,1312271,1312271,1312271,1312271,1312271,1312271,1410671]),(1572862,d 2 [1466398,1466398,1466398,1466398,1466398,1466398,1466398,1468062]),(1572861,d 2 [1467920,1467921,1467921,1467921,1467921,1467921,1467921,1468061]),(1572859,d 2 [1467016,1467017,1467017,1467017,1467017,1467017,1467017,1468059]),(1572855,d 2 [1442960,1442965,1442965,1442965,1442965,1442965,1442965,1468055])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 (i : Fin 8) : problem.run 8 (s5 i) = false := by fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 8 := ⟨s5 i,h5 i⟩
def s6 : Fin 6 → Nat × List (Nat × Nat) := ![(1572847,d 2 [1074304,1074315,1074315,1074315,1074315,1074315,1074315,1468047]),(1572735,d 2 [1074688,1074716,1074716,1074716,1074716,1074716,1074716,1467935]),(1572351,d 2 [1467392,1467526,1467526,1467526,1467526,1467526,1467526,1467551]),(1571839,d 2 [1441792,1442458,1442458,1442458,1442458,1442458,1442458,1467039]),(1564671,d 2 [1064960,1065623,1065623,1065623,1065623,1065623,1065623,1459871]),(1441791,d 2 [1310720,1312271,1312271,1312271,1312271,1312271,1312271,1336991])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 (i : Fin 6) : problem.run 8 (s6 i) = false := by fin_cases i <;> decide +kernel
def b6 (i : Fin 6) : problem.Cert 8 := ⟨s6 i,h6 i⟩
def s7 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2095166,2095166,2095166,2095166,2095166,2095166,2095166,2095166,2095166]),(2097149,d 1 [2090801,2090801,2090801,2090801,2090801,2090801,2090801,2090801,2090801]),(2097147,d 1 [1997545,1997545,1997545,1997545,1997545,1997545,1997545,1997545,1997545]),(2097143,d 1 [2071765,2071765,2071765,2071765,2071765,2071765,2071765,2071765,2071765]),(2097135,d 1 [1703307,1703307,1703307,1703307,1703307,1703307,1703307,1703307,1703307]),(2097119,d 1 [523079,523079,523079,523079,523079,523079,523079,523079,523079]),(2097087,d 1 [499628,499628,499628,499628,499628,499628,499628,499628,499628]),(2097023,d 1 [1605468,1605468,1605468,1605468,1605468,1605468,1605468,1605468,1605468])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 (i : Fin 8) : problem.run 9 (s7 i) = false := by fin_cases i <;> decide +kernel
def b7 (i : Fin 8) : problem.Cert 9 := ⟨s7 i,h7 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : Fin 8 → problem.Cert 9 := ![⟨(2096895,d 1 [130802,130802,130802,130802,130802,130802,130802,130802,130802]),by decide +kernel⟩,⟨(2096639,d 1 [1992166,1992166,1992166,1992166,1992166,1992166,1992166,1992166,1992166]),by decide +kernel⟩,⟨(2096127,d 1 [2065370,2065370,2065370,2065370,2065370,2065370,2065370,2065370,2065370]),by decide +kernel⟩,problem.fastStep 8 2095103 1 127485 (d 2 [127485,127485,127485,127485,127485,127485,127485,127485]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2] (by decide +kernel),problem.fastStep 8 2088959 1 1596343 (d 2 [1596343,1596343,1596343,1596343,1596343,1596343,1596343,1596343]) [b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4,b2 5] (by decide +kernel),problem.fastStep 8 2064383 1 466299 (d 2 [466299,466299,466299,466299,466299,466299,466299,466299]) [b2 6,b2 7,b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6,b3 7,b4 0] (by decide +kernel),problem.fastStep 8 1966079 1 1934959 (d 2 [1934959,1934959,1934959,1934959,1934959,1934959,1934959,1934959]) [b4 1,b4 2,b4 3,b4 4,b4 5,b4 6,b4 7,b5 0,b5 1,b5 2,b5 3] (by decide +kernel),problem.fastStep 8 1572863 1 1468063 (d 2 [1468063,1468063,1468063,1468063,1468063,1468063,1468063,1468063]) [b5 4,b5 5,b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4,b6 5] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : Fin 1 → problem.Cert 10 := ![problem.fastStep 9 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b7 0,b7 1,b7 2,b7 3,b7 4,b7 5,b7 6,b7 7,b8 0,b8 1,b8 2,b8 3,b8 4,b8 5,b8 6,b8 7] (by decide +kernel)]
def finalCert : problem.Cert 10 := b9 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 10 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 10 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 10 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 10
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 10
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 10).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search2

namespace Middle11Search3
open NormalizedEmbedding
def sourceRows : List Nat := [1022,1021,1019,231,231,799,31,31,39,39]
def targetRows : List Nat := [2097024,511868,833530,1146358,1728238,259038,2074814,1831037,392751,974135,1866527,2049883,1632189,1938925,1253307,996327,1501675,1952499,1814343,1490645,1015001]
def sourceTwinRows : List Nat := [7,7,7,24,24,32,192,192,768,768]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [7,8,9,5,6,2,3,4,0,1]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2097024,2097024,2097024,2097024,2097024,2097024,2097024,2097024,2097024]),(2097149,d 1 [511868,511868,511868,511868,511868,511868,511868,511868,511868]),(2097147,d 1 [833528,833528,833530,833530,833530,833530,833530,833530,833530]),(2097143,d 1 [1146352,1146352,1146358,1146358,1146358,1146358,1146358,1146358,1146358]),(2097135,d 1 [1728224,1728224,1728238,1728238,1728238,1728238,1728238,1728238,1728238]),(2097119,d 1 [259008,259008,259038,259038,259038,259038,259038,259038,259038]),(2097087,d 1 [2074752,2074752,2074814,2074814,2074814,2074814,2074814,2074814,2074814]),(2097023,d 1 [1830912,1830912,1831037,1831037,1831037,1831037,1831037,1831037,1831037])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 9 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [392704,392704,392751,392751,392751,392751,392751,392751,392751]),(2096639,d 1 [973824,973824,974135,974135,974135,974135,974135,974135,974135]),(2096127,d 1 [1865728,1865728,1866527,1866527,1866527,1866527,1866527,1866527,1866527]),(2095103,d 1 [2048000,2048000,2049883,2049883,2049883,2049883,2049883,2049883,2049883]),(2093055,d 1 [1630208,1630208,1632189,1632189,1632189,1632189,1632189,1632189,1632189]),(2088959,d 1 [1933312,1933312,1938925,1938925,1938925,1938925,1938925,1938925,1938925]),(2080767,d 1 [1245184,1245184,1253307,1253307,1253307,1253307,1253307,1253307,1253307]),(2064383,d 1 [983040,983040,996327,996327,996327,996327,996327,996327,996327])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 9 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 9 := ⟨s1 i,h1 i⟩
def s2 : Fin 4 → Nat × List (Nat × Nat) := ![(2031615,d 1 [1441792,1441792,1501675,1501675,1501675,1501675,1501675,1501675,1501675]),(1966079,d 1 [1835008,1835008,1952499,1952499,1952499,1952499,1952499,1952499,1952499]),(1835007,d 1 [1572864,1572864,1814343,1814343,1814343,1814343,1814343,1814343,1814343]),(1572863,d 1 [1048576,1048576,1490645,1490645,1490645,1490645,1490645,1490645,1490645])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 4) : problem.run 9 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 4) : problem.Cert 9 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 10 := ![problem.fastStep 9 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3] (by decide +kernel)]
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 10 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 10 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 10 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 10
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 10
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 10).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search3

namespace Middle11Search4
open NormalizedEmbedding
def sourceRows : List Nat := [1016,1016,1016,503,495,31,31,31,31,7]
def targetRows : List Nat := [1768686,1683325,1662907,1766359,1962798,1965079,2011019,1990477,1009374,1546718,1010151,1545959,1559229,1033595,996797,1522299,458550,393161,262128,1074687,563967]
def sourceTwinRows : List Nat := [7,7,7,24,24,480,480,480,480,512]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [6,5,7,8,9,1,2,3,4,0]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2097150,2097150,1768686,1768686,1768686,1768686,1768686,1768686,1768686]),(2097149,d 1 [2097148,2097148,1683325,1683325,1683325,1683325,1683325,1683325,1683325]),(2097147,d 1 [2097144,2097144,1662907,1662907,1662907,1662907,1662907,1662907,1662907]),(2097143,d 1 [2097136,2097136,1766359,1766359,1766359,1766359,1766359,1766359,1766359]),(2097135,d 1 [2097120,2097120,1962798,1962798,1962798,1962798,1962798,1962798,1962798]),(2097119,d 1 [2097088,2097088,1965079,1965079,1965079,1965079,1965079,1965079,1965079]),(2097087,d 1 [2097024,2097024,2011019,2011019,2011019,2011019,2011019,2011019,2011019]),(2097023,d 1 [2096896,2096896,1990477,1990477,1990477,1990477,1990477,1990477,1990477])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 9 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [2096640,2096640,1009374,1009374,1009374,1009374,1009374,1009374,1009374]),(2096639,d 1 [2096128,2096128,1546718,1546718,1546718,1546718,1546718,1546718,1546718]),(2096127,d 1 [2095104,2095104,1010151,1010151,1010151,1010151,1010151,1010151,1010151]),(2095103,d 1 [2093056,2093056,1545959,1545959,1545959,1545959,1545959,1545959,1545959]),(2093055,d 1 [2088960,2088960,1559229,1559229,1559229,1559229,1559229,1559229,1559229]),(2088959,d 1 [2080768,2080768,1033595,1033595,1033595,1033595,1033595,1033595,1033595]),(2080767,d 1 [2064384,2064384,996797,996797,996797,996797,996797,996797,996797]),(2064383,d 1 [2031616,2031616,1522299,1522299,1522299,1522299,1522299,1522299,1522299])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 9 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 9 := ⟨s1 i,h1 i⟩
def s2 : Fin 5 → Nat × List (Nat × Nat) := ![(2031615,d 1 [1966080,1966080,458550,458550,458550,458550,458550,458550,458550]),(1966079,d 1 [1835008,1835008,393161,393161,393161,393161,393161,393161,393161]),(1835007,d 1 [1572864,1572864,262128,262128,262128,262128,262128,262128,262128]),(1572863,d 1 [1048576,1048576,1074687,1074687,1074687,1074687,1074687,1074687,1074687]),(1048575,d 1 [0,0,563967,563967,563967,563967,563967,563967,563967])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 5) : problem.run 9 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 5) : problem.Cert 9 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 10 := ![problem.fastStep 9 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4] (by decide +kernel)]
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 10 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 10 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 10 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 10
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 10
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 10).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search4

namespace Middle11Search5
open NormalizedEmbedding
def sourceRows : List Nat := [1006,1917,1531,1975,1774,223,55,61,15,27,30]
def targetRows : List Nat := [493554,493553,1605368,1605364,419311,105439,105407,419199,493299,1677679,1991071,1700460,1698412,1989788,1981596,2038627,2005859,1959315,1828243,1572364,1048076]
def sourceTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024]
def targetTwinRows : List Nat := [259,259,12,12,144,96,96,144,259,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [9,10,7,8,6,5,3,4,0,1,2]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097132,d 3 [394720,394720,394720,394720,394720,394720,493536,394720]),(2097116,d 3 [99280,99280,99280,99280,99280,99280,493520,99280]),(2096892,d 3 [493296,493296,493296,493296,493296,493296,493296,493296]),(2064380,d 3 [459616,459616,459616,459616,459616,459616,460784,459616]),(1966076,d 3 [361872,361872,361872,361872,361872,361872,362480,361872]),(1572851,d 3 [1080832,1080832,1080832,1080832,1081072,1080832,1080832,1080832]),(1572347,d 3 [1054728,1153032,1054728,1054728,1054824,1054728,1080328,1153032]),(1571835,d 3 [1073160,1466376,1073160,1073160,1073304,1073160,1079816,1466376])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 8 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 8 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(1570811,d 3 [1077768,1176072,1077768,1077768,1077864,1077768,1078792,1176072]),(1564667,d 3 [1072136,1465352,1072136,1072136,1072280,1072136,1072648,1465352]),(524283,d 3 [32264,523784,32264,32264,32264,32264,32264,523784]),(1572851,d 3 [1080832,1081072,1080832,1080832,1080832,1080832,1080832,1081072]),(1572347,d 3 [1054728,1054824,1054728,1054728,1153032,1054728,1080328,1054824]),(1571835,d 3 [1073160,1073304,1073160,1073160,1466376,1073160,1079816,1073304]),(1570811,d 3 [1077768,1077864,1077768,1077768,1176072,1077768,1078792,1077864]),(1564667,d 3 [1072136,1072280,1072136,1072136,1465352,1072136,1072648,1072280])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 8 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 8 := ⟨s1 i,h1 i⟩
def s2 : Fin 1 → Nat × List (Nat × Nat) := ![(524283,d 3 [32264,32264,32264,32264,523784,32264,32264,32264])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 1) : problem.run 8 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 1) : problem.Cert 8 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 8 → problem.Cert 9 := ![problem.fastStep 8 2097148 2 493552 (d 3 [493552,493552,493552,493552,493552,493552,493552,493552]) [b0 0,b0 1,b0 2,b0 3,b0 4] (by decide +kernel),⟨(2097134,d 2 [394722,394722,419310,394722,394722,493538,394722,394722,419310]),by decide +kernel⟩,⟨(2097118,d 2 [99282,99282,105438,99282,99282,493522,99282,99282,105438]),by decide +kernel⟩,⟨(2096638,d 2 [98658,98658,1677678,98658,98658,493042,98658,98658,1677678]),by decide +kernel⟩,⟨(2096126,d 2 [393618,393618,1991070,393618,393618,492530,393618,393618,1991070]),by decide +kernel⟩,⟨(2064382,d 2 [459618,459618,2038626,459618,459618,460786,459618,459618,2038626]),by decide +kernel⟩,⟨(1966078,d 2 [361874,361874,1959314,361874,361874,362482,361874,361874,1959314]),by decide +kernel⟩,⟨(2097139,d 2 [1605360,1605360,1605360,1605360,1605360,1605360,1605360,1605360,1605360]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4 : Fin 8 → problem.Cert 9 := ![⟨(2097131,d 2 [25832,25832,419307,25832,25832,1605352,25832,25832,419307]),by decide +kernel⟩,⟨(2097115,d 2 [6872,6872,105435,6872,6872,1605336,6872,6872,105435]),by decide +kernel⟩,⟨(2096635,d 2 [1579112,1579112,1677675,1579112,1579112,1604856,1579112,1579112,1677675]),by decide +kernel⟩,⟨(2096123,d 2 [1597592,1597592,1991067,1597592,1597592,1604344,1597592,1597592,1991067]),by decide +kernel⟩,⟨(2095099,d 2 [1602152,1602152,1700456,1602152,1602152,1603320,1602152,1602152,1700456]),by decide +kernel⟩,⟨(2088955,d 2 [1596568,1596568,1989784,1596568,1596568,1597176,1596568,1596568,1989784]),by decide +kernel⟩,problem.fastStep 8 1572859 2 1080840 (d 3 [1080840,1572360,1080840,1080840,1081080,1080840,1080840,1572360]) [b0 5,b0 6,b0 7,b1 0,b1 1,b1 2] (by decide +kernel),⟨(2097134,d 2 [394722,394722,493538,394722,394722,419310,394722,394722,493538]),by decide +kernel⟩]
def s5 : Fin 8 → Nat × List (Nat × Nat) := ![(2097131,d 2 [25832,25832,1605352,25832,25832,419307,25832,25832,1605352]),(2097103,d 2 [463,463,105423,463,463,419279,463,463,105423]),(2097007,d 2 [419183,419183,419183,419183,419183,419183,419183,419183,419183]),(2096111,d 2 [418191,418191,1991055,418191,418191,418287,418191,418191,1991055]),(2088943,d 2 [410764,410764,1989772,410764,410764,411119,410764,410764,1989772]),(1966063,d 2 [288131,288131,1959299,288131,288131,288239,288131,288131,1959299]),(2097118,d 2 [99282,99282,493522,99282,99282,105438,99282,99282,493522]),(2097115,d 2 [6872,6872,1605336,6872,6872,105435,6872,6872,1605336])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 (i : Fin 8) : problem.run 9 (s5 i) = false := by fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 9 := ⟨s5 i,h5 i⟩
def s6 : Fin 8 → Nat × List (Nat × Nat) := ![(2097103,d 2 [463,463,419279,463,463,105423,463,463,419279]),(2097055,d 2 [105375,105375,105375,105375,105375,105375,105375,105375,105375]),(2096607,d 2 [104783,104783,1677647,104783,104783,104927,104783,104783,1677647]),(2095071,d 2 [102988,102988,1700428,102988,102988,103391,102988,102988,1700428]),(2064351,d 2 [72515,72515,2038595,72515,72515,72671,72515,72515,2038595]),(2096638,d 2 [98658,98658,493042,98658,98658,1677678,98658,98658,493042]),(2096635,d 2 [1579112,1579112,1604856,1579112,1579112,1677675,1579112,1579112,1604856]),(2096607,d 2 [104783,104783,104927,104783,104783,1677647,104783,104783,104927])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 (i : Fin 8) : problem.run 9 (s6 i) = false := by fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 9 := ⟨s6 i,h6 i⟩
def s7 : Fin 8 → Nat × List (Nat × Nat) := ![(2094591,d 2 [1675372,1675372,1699948,1675372,1675372,1675631,1675372,1675372,1699948]),(2063871,d 2 [1644899,1644899,2038115,1644899,1644899,1644911,1644899,1644899,2038115]),(1572351,d 2 [1153036,1153036,1571852,1153036,1153036,1153391,1153036,1153036,1571852]),(2096126,d 2 [393618,393618,492530,393618,393618,1991070,393618,393618,492530]),(2096123,d 2 [1597592,1597592,1604344,1597592,1597592,1991067,1597592,1597592,1604344]),(2096111,d 2 [418191,418191,418287,418191,418191,1991055,418191,418191,418287]),(2087935,d 2 [1982620,1982620,1988764,1982620,1982620,1982879,1982620,1982620,1988764]),(1965055,d 2 [1859987,1859987,1958291,1859987,1859987,1859999,1859987,1859987,1958291])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 (i : Fin 8) : problem.run 9 (s7 i) = false := by fin_cases i <;> decide +kernel
def b7 (i : Fin 8) : problem.Cert 9 := ⟨s7 i,h7 i⟩
def s8 : Fin 8 → Nat × List (Nat × Nat) := ![(1571839,d 2 [1466380,1466380,1571340,1466380,1466380,1466783,1466380,1466380,1571340]),(2095099,d 2 [1602152,1602152,1603320,1602152,1602152,1700456,1602152,1602152,1603320]),(2095071,d 2 [102988,102988,103391,102988,102988,1700428,102988,102988,103391]),(2094591,d 2 [1675372,1675372,1675631,1675372,1675372,1699948,1675372,1675372,1675631]),(2091007,d 2 [1696364,1696364,1696364,1696364,1696364,1696364,1696364,1696364,1696364]),(2086911,d 2 [1593356,1593356,1987740,1593356,1593356,1692268,1593356,1593356,1987740]),(2062335,d 2 [1643104,1643104,2036579,1643104,1643104,1667692,1643104,1643104,2036579]),(1570815,d 2 [1176076,1176076,1570316,1176076,1176076,1176172,1176076,1176076,1570316])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 (i : Fin 8) : problem.run 9 (s8 i) = false := by fin_cases i <;> decide +kernel
def b8 (i : Fin 8) : problem.Cert 9 := ⟨s8 i,h8 i⟩
def s9 : Fin 8 → Nat × List (Nat × Nat) := ![(2088955,d 2 [1596568,1596568,1597176,1596568,1596568,1989784,1596568,1596568,1597176]),(2088943,d 2 [410764,410764,411119,410764,410764,1989772,410764,410764,411119]),(2087935,d 2 [1982620,1982620,1982879,1982620,1982620,1988764,1982620,1982620,1982879]),(2086911,d 2 [1593356,1593356,1692268,1593356,1593356,1987740,1593356,1593356,1692268]),(2072575,d 2 [1973404,1973404,1973404,1973404,1973404,1973404,1973404,1973404,1973404]),(1957887,d 2 [1852560,1852560,1951123,1852560,1852560,1858716,1852560,1852560,1951123]),(1564671,d 2 [1465356,1465356,1564172,1465356,1465356,1465500,1465356,1465356,1564172]),(2064382,d 2 [459618,459618,460786,459618,459618,2038626,459618,459618,460786])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 (i : Fin 8) : problem.run 9 (s9 i) = false := by fin_cases i <;> decide +kernel
def b9 (i : Fin 8) : problem.Cert 9 := ⟨s9 i,h9 i⟩
def s10 : Fin 8 → Nat × List (Nat × Nat) := ![(2064351,d 2 [72515,72515,72671,72515,72515,2038595,72515,72515,72671]),(2063871,d 2 [1644899,1644899,1644911,1644899,1644899,2038115,1644899,1644899,1644911]),(2062335,d 2 [1643104,1643104,1667692,1643104,1643104,2036579,1643104,1643104,1667692]),(1998847,d 2 [1973091,1973091,1973091,1973091,1973091,1973091,1973091,1973091,1973091]),(1933311,d 2 [1900803,1900803,1926547,1900803,1900803,1907555,1900803,1900803,1926547]),(1540095,d 2 [1513984,1513984,1539596,1513984,1513984,1514339,1513984,1513984,1539596]),(1966078,d 2 [361874,361874,362482,361874,361874,1959314,361874,361874,362482]),(1966063,d 2 [288131,288131,288239,288131,288131,1959299,288131,288131,288239])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 (i : Fin 8) : problem.run 9 (s10 i) = false := by fin_cases i <;> decide +kernel
def b10 (i : Fin 8) : problem.Cert 9 := ⟨s10 i,h10 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11 : Fin 8 → problem.Cert 9 := ![⟨(1965055,d 2 [1859987,1859987,1859999,1859987,1859987,1958291,1859987,1859987,1859999]),by decide +kernel⟩,⟨(1957887,d 2 [1852560,1852560,1858716,1852560,1852560,1951123,1852560,1852560,1858716]),by decide +kernel⟩,⟨(1933311,d 2 [1900803,1900803,1907555,1900803,1900803,1926547,1900803,1900803,1907555]),by decide +kernel⟩,⟨(1703935,d 2 [1697171,1697171,1697171,1697171,1697171,1697171,1697171,1697171,1697171]),by decide +kernel⟩,⟨(1441791,d 2 [1434624,1434624,1441292,1434624,1434624,1435027,1434624,1434624,1441292]),by decide +kernel⟩,problem.fastStep 8 1572859 2 1080840 (d 3 [1080840,1081080,1080840,1080840,1572360,1080840,1080840,1081080]) [b1 3,b1 4,b1 5,b1 6,b1 7,b2 0] (by decide +kernel),⟨(1572351,d 2 [1153036,1153036,1153391,1153036,1153036,1571852,1153036,1153036,1153391]),by decide +kernel⟩,⟨(1571839,d 2 [1466380,1466380,1466783,1466380,1466380,1571340,1466380,1466380,1466783]),by decide +kernel⟩]
def s12 : Fin 5 → Nat × List (Nat × Nat) := ![(1570815,d 2 [1176076,1176076,1176172,1176076,1176076,1570316,1176076,1176076,1176172]),(1564671,d 2 [1465356,1465356,1465500,1465356,1465356,1564172,1465356,1465356,1465500]),(1540095,d 2 [1513984,1513984,1514339,1513984,1513984,1539596,1513984,1513984,1514339]),(1441791,d 2 [1434624,1434624,1435027,1434624,1434624,1441292,1434624,1434624,1435027]),(524287,d 2 [523788,523788,523788,523788,523788,523788,523788,523788,523788])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 (i : Fin 5) : problem.run 9 (s12 i) = false := by fin_cases i <;> decide +kernel
def b12 (i : Fin 5) : problem.Cert 9 := ⟨s12 i,h12 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : Fin 8 → problem.Cert 10 := ![problem.fastStep 9 2097150 1 493554 (d 2 [493554,493554,2097150,493554,493554,493554,493554,493554,2097150]) [b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6] (by decide +kernel),problem.fastStep 9 2097147 1 1605368 (d 2 [1605368,1605368,2097147,1605368,1605368,1605368,1605368,1605368,2097147]) [b3 7,b4 0,b4 1,b4 2,b4 3,b4 4,b4 5,b4 6] (by decide +kernel),problem.fastStep 9 2097135 1 419311 (d 2 [419311,419311,2097135,419311,419311,419311,419311,419311,2097135]) [b4 7,b5 0,b5 1,b5 2,b5 3,b5 4,b5 5] (by decide +kernel),problem.fastStep 9 2097119 1 105439 (d 2 [105439,105439,2097119,105439,105439,105439,105439,105439,2097119]) [b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4] (by decide +kernel),problem.fastStep 9 2096639 1 1677679 (d 2 [1677679,1677679,2096639,1677679,1677679,1677679,1677679,1677679,2096639]) [b6 5,b6 6,b6 7,b7 0,b7 1,b7 2] (by decide +kernel),problem.fastStep 9 2096127 1 1991071 (d 2 [1991071,1991071,2096127,1991071,1991071,1991071,1991071,1991071,2096127]) [b7 3,b7 4,b7 5,b7 6,b7 7,b8 0] (by decide +kernel),problem.fastStep 9 2095103 1 1700460 (d 2 [1700460,1700460,2095103,1700460,1700460,1700460,1700460,1700460,2095103]) [b8 1,b8 2,b8 3,b8 4,b8 5,b8 6,b8 7] (by decide +kernel),problem.fastStep 9 2088959 1 1989788 (d 2 [1989788,1989788,2088959,1989788,1989788,1989788,1989788,1989788,2088959]) [b9 0,b9 1,b9 2,b9 3,b9 4,b9 5,b9 6] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b14 : Fin 3 → problem.Cert 10 := ![problem.fastStep 9 2064383 1 2038627 (d 2 [2038627,2038627,2064383,2038627,2038627,2038627,2038627,2038627,2064383]) [b9 7,b10 0,b10 1,b10 2,b10 3,b10 4,b10 5] (by decide +kernel),problem.fastStep 9 1966079 1 1959315 (d 2 [1959315,1959315,1966079,1959315,1959315,1959315,1959315,1959315,1966079]) [b10 6,b10 7,b11 0,b11 1,b11 2,b11 3,b11 4] (by decide +kernel),problem.fastStep 9 1572863 1 1572364 (d 2 [1572364,1572364,1572863,1572364,1572364,1572364,1572364,1572364,1572863]) [b11 5,b11 6,b11 7,b12 0,b12 1,b12 2,b12 3,b12 4] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b13 0,b13 1,b13 2,b13 3,b13 4,b13 5,b13 6,b13 7,b14 0,b14 1,b14 2] (by decide +kernel)]
def finalCert : problem.Cert 11 := b15 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search5

namespace Middle11Search6
open NormalizedEmbedding
def sourceRows : List Nat := [1020,1020,1019,1015,239,223,63,63,15,15]
def targetRows : List Nat := [2096368,319484,606202,255990,1001967,963039,449727,736383,2089534,1965326,1178319,1922775,1879783,1808301,1544027,1472363,1732509,1958393,1760115,1522613,1048321]
def sourceTwinRows : List Nat := [3,3,12,12,48,48,192,192,768,768]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [7,6,9,8,3,4,2,5,0,1]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2097150,2096368,2096368,2096368,2096368,2096368,2096368,2096368,2096368]),(2097149,d 1 [2097148,319484,319484,319484,319484,319484,319484,319484,319484]),(2097147,d 1 [2097144,606202,606202,606202,606202,606202,606202,606202,606202]),(2097143,d 1 [2097136,255990,255990,255990,255990,255990,255990,255990,255990]),(2097135,d 1 [2097120,1001967,1001967,1001967,1001967,1001967,1001967,1001967,1001967]),(2097119,d 1 [2097088,963039,963039,963039,963039,963039,963039,963039,963039]),(2097087,d 1 [2097024,449727,449727,449727,449727,449727,449727,449727,449727]),(2097023,d 1 [2096896,736383,736383,736383,736383,736383,736383,736383,736383])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 9 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [2096640,2089534,2089534,2089534,2089534,2089534,2089534,2089534,2089534]),(2096639,d 1 [2096128,1965326,1965326,1965326,1965326,1965326,1965326,1965326,1965326]),(2096127,d 1 [2095104,1178319,1178319,1178319,1178319,1178319,1178319,1178319,1178319]),(2095103,d 1 [2093056,1922775,1922775,1922775,1922775,1922775,1922775,1922775,1922775]),(2093055,d 1 [2088960,1879783,1879783,1879783,1879783,1879783,1879783,1879783,1879783]),(2088959,d 1 [2080768,1808301,1808301,1808301,1808301,1808301,1808301,1808301,1808301]),(2080767,d 1 [2064384,1544027,1544027,1544027,1544027,1544027,1544027,1544027,1544027]),(2064383,d 1 [2031616,1472363,1472363,1472363,1472363,1472363,1472363,1472363,1472363])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 9 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 9 := ⟨s1 i,h1 i⟩
def s2 : Fin 5 → Nat × List (Nat × Nat) := ![(2031615,d 1 [1966080,1732509,1732509,1732509,1732509,1732509,1732509,1732509,1732509]),(1966079,d 1 [1835008,1958393,1958393,1958393,1958393,1958393,1958393,1958393,1958393]),(1835007,d 1 [1572864,1760115,1760115,1760115,1760115,1760115,1760115,1760115,1760115]),(1572863,d 1 [1048576,1522613,1522613,1522613,1522613,1522613,1522613,1522613,1522613]),(1048575,d 1 [0,1048321,1048321,1048321,1048321,1048321,1048321,1048321,1048321])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 5) : problem.run 9 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 5) : problem.Cert 9 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 10 := ![problem.fastStep 9 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4] (by decide +kernel)]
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 10 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 10 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 10 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 10
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 10
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 10).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search6

namespace Middle11Search7
open NormalizedEmbedding
def sourceRows : List Nat := [2038,2037,2035,2016,487,31,31,31,31,15,15]
def targetRows : List Nat := [2095166,2090801,1997545,2071765,1703307,523079,499628,1605468,130802,1992166,2065370,127485,125437,1596343,1588151,466299,433531,1934959,1803887,1468063,943775]
def sourceTwinRows : List Nat := [7,7,7,8,16,480,480,480,480,1536,1536]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [8,9,10,7,6,1,2,4,5,0,3]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2095166,2095166,2097150,2095166,2095166,2095166,2095166,2095166,2095166,2095166]),(2097149,d 1 [2090800,2090800,2097149,2090801,2090801,2090801,2090801,2090801,2090801,2090801]),(2097147,d 1 [1997544,1997544,2097147,1997545,1997545,1997545,1997545,1997545,1997545,1997545]),(2097143,d 1 [2071760,2071760,2097143,2071765,2071765,2071765,2071765,2071765,2071765,2071765]),(2097135,d 1 [1703296,1703296,2097135,1703307,1703307,1703307,1703307,1703307,1703307,1703307]),(2097119,d 1 [523072,523072,2097119,523079,523079,523079,523079,523079,523079,523079]),(2097087,d 1 [499584,499584,2097087,499628,499628,499628,499628,499628,499628,499628]),(2097023,d 1 [1605376,1605376,2097023,1605468,1605468,1605468,1605468,1605468,1605468,1605468])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 10 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [130560,130560,2096895,130802,130802,130802,130802,130802,130802,130802]),(2096639,d 1 [1991680,1991680,2096639,1992166,1992166,1992166,1992166,1992166,1992166,1992166]),(2096127,d 1 [2064384,2064384,2096127,2065370,2065370,2065370,2065370,2065370,2065370,2065370]),(2095103,d 1 [126976,126976,2095103,127485,127485,127485,127485,127485,127485,127485]),(2088959,d 1 [1589248,1589248,2088959,1596343,1596343,1596343,1596343,1596343,1596343,1596343]),(2064383,d 1 [458752,458752,2064383,466299,466299,466299,466299,466299,466299,466299]),(1966079,d 1 [1835008,1835008,1966079,1934959,1934959,1934959,1934959,1934959,1934959,1934959]),(1572863,d 1 [1048576,1048576,1572863,1468063,1468063,1468063,1468063,1468063,1468063,1468063])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 10 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 10 := ⟨s1 i,h1 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7] (by decide +kernel)]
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search7

namespace Middle11Search8
open NormalizedEmbedding
def sourceRows : List Nat := [2016,1020,1530,1910,1774,31,31,23,15,27,29]
def targetRows : List Nat := [493554,493553,1605368,1605364,419311,105439,105407,419199,493299,1677679,1991071,1700460,1698412,1989788,1981596,2038627,2005859,1959315,1828243,1572364,1048076]
def sourceTwinRows : List Nat := [1,2,4,8,16,96,96,128,256,512,1024]
def targetTwinRows : List Nat := [259,259,12,12,144,96,96,144,259,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [8,7,6,10,9,4,5,2,1,0,3]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097132,d 3 [394720,394720,394720,394720,394720,394720,493536,394720]),(2097116,d 3 [99280,99280,99280,99280,99280,99280,493520,99280]),(2096892,d 3 [493296,493296,493296,493296,493296,493296,493296,493296]),(2064380,d 3 [459616,459616,459616,459616,459616,459616,460784,459616]),(1966076,d 3 [361872,361872,361872,361872,361872,361872,362480,361872]),(2095091,d 3 [1602144,1602144,1602144,1602144,1602144,1602144,1602144,1603312]),(2095067,d 3 [102984,102984,4680,4680,4680,4680,1602120,4824]),(2094587,d 3 [1675368,1675368,1577064,1577064,1577064,1577064,1601640,1577064])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 8 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 8 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2091003,d 3 [1696360,1696360,1598056,1598056,1598056,1598056,1598056,1598056]),(2086907,d 3 [1593352,1593352,1593352,1593352,1593352,1593352,1593960,1594520]),(2062331,d 3 [1643104,1643104,1577568,1577568,1577568,1577568,1602152,1577568]),(1570811,d 3 [1176072,1176072,1077768,1077768,1077768,1077768,1077864,1078792]),(2088947,d 3 [1596560,1596560,1596560,1596560,1596560,1596560,1596560,1597168]),(2088939,d 3 [410760,410760,17544,17544,17544,17544,1596552,17640]),(2087931,d 3 [1982616,1982616,1589400,1589400,1589400,1589400,1595544,1589400]),(2086907,d 3 [1593352,1593352,1593352,1593352,1593352,1593352,1594520,1593960])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 8 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 8 := ⟨s1 i,h1 i⟩
def s2 : Fin 8 → Nat × List (Nat × Nat) := ![(2072571,d 3 [1973400,1973400,1580184,1580184,1580184,1580184,1580184,1580184]),(1957883,d 3 [1852560,1852560,1590416,1590416,1590416,1590416,1596568,1590416]),(1564667,d 3 [1465352,1465352,1072136,1072136,1072136,1072136,1072280,1072648]),(1572851,d 3 [1080832,1080832,1080832,1080832,1080832,1080832,1080832,1081072]),(1572347,d 3 [1153032,1153032,1054728,1054728,1054728,1054728,1080328,1054824]),(1571835,d 3 [1466376,1466376,1073160,1073160,1073160,1073160,1079816,1073304]),(1570811,d 3 [1176072,1176072,1077768,1077768,1077768,1077768,1078792,1077864]),(1564667,d 3 [1465352,1465352,1072136,1072136,1072136,1072136,1072648,1072280])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 8) : problem.run 8 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 8 := ⟨s2 i,h2 i⟩
def s3 : Fin 8 → Nat × List (Nat × Nat) := ![(1540091,d 3 [1513984,1513984,1055232,1055232,1055232,1055232,1080840,1055328]),(1441787,d 3 [1434624,1434624,1074176,1074176,1074176,1074176,1080840,1074320]),(524283,d 3 [523784,523784,32264,32264,32264,32264,32264,32264]),(2095091,d 3 [1603312,1603312,1602144,1602144,1602144,1602144,1602144,1602144]),(2095083,d 3 [25832,25832,24680,24680,24680,24680,1602152,24680]),(2095067,d 3 [4824,4824,4680,4680,4680,4680,1602120,102984]),(2094587,d 3 [1577064,1577064,1577064,1577064,1577064,1577064,1601640,1675368]),(2094075,d 3 [1597592,1597592,1597448,1597448,1597448,1597448,1602152,1597448])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 (i : Fin 8) : problem.run 8 (s3 i) = false := by fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 8 := ⟨s3 i,h3 i⟩
def s4 : Fin 8 → Nat × List (Nat × Nat) := ![(2091003,d 3 [1598056,1598056,1598056,1598056,1598056,1598056,1598056,1696360]),(2086907,d 3 [1594520,1594520,1593352,1593352,1593352,1593352,1593960,1593352]),(1570811,d 3 [1078792,1078792,1077768,1077768,1077768,1077768,1077864,1176072]),(1570811,d 3 [1078792,1078792,1077768,1077768,1077768,1077768,1176072,1077864]),(1570303,d 3 [1150988,1150988,1150988,1150988,1150988,1150988,1175564,1151084]),(1569791,d 3 [1466380,1466380,1073164,1073164,1073164,1073164,1176076,1073164]),(1566719,d 3 [1171980,1171980,1171980,1171980,1171980,1171980,1171980,1172076]),(1562623,d 3 [1463308,1463308,1069068,1069068,1069068,1069068,1167884,1069068])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 (i : Fin 8) : problem.run 8 (s4 i) = false := by fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 8 := ⟨s4 i,h4 i⟩
def s5 : Fin 8 → Nat × List (Nat × Nat) := ![(1538047,d 3 [1511936,1511936,1118720,1118720,1118720,1118720,1143308,1118816]),(1439743,d 3 [1434624,1434624,1171456,1171456,1171456,1171456,1176076,1171456]),(522239,d 3 [521740,521740,127500,127500,127500,127500,127500,127500]),(2088947,d 3 [1597168,1597168,1596560,1596560,1596560,1596560,1596560,1596560]),(2088939,d 3 [17640,17640,17544,17544,17544,17544,1596552,410760]),(2088923,d 3 [6872,6872,6296,6296,6296,6296,1596568,6296]),(2088443,d 3 [1579112,1579112,1579016,1579016,1579016,1579016,1596568,1579016]),(2087931,d 3 [1589400,1589400,1589400,1589400,1589400,1589400,1595544,1982616])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 (i : Fin 8) : problem.run 8 (s5 i) = false := by fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 8 := ⟨s5 i,h5 i⟩
def s6 : Fin 8 → Nat × List (Nat × Nat) := ![(2086907,d 3 [1593960,1593960,1593352,1593352,1593352,1593352,1594520,1593352]),(2072571,d 3 [1580184,1580184,1580184,1580184,1580184,1580184,1580184,1973400]),(1564667,d 3 [1072648,1072648,1072136,1072136,1072136,1072136,1072280,1465352]),(1564667,d 3 [1072648,1072648,1072136,1072136,1072136,1072136,1465352,1072280]),(1564159,d 3 [1153036,1153036,1054732,1054732,1054732,1054732,1465356,1054732]),(1563647,d 3 [1458188,1458188,1458188,1458188,1458188,1458188,1464332,1458332]),(1562623,d 3 [1167884,1167884,1069068,1069068,1069068,1069068,1463308,1069068]),(1548287,d 3 [1448972,1448972,1448972,1448972,1448972,1448972,1448972,1449116])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 (i : Fin 8) : problem.run 8 (s6 i) = false := by fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 8 := ⟨s6 i,h6 i⟩
def s7 : Fin 8 → Nat × List (Nat × Nat) := ![(1531903,d 3 [1513984,1513984,1447936,1447936,1447936,1447936,1465356,1447936]),(1433599,d 3 [1426432,1426432,1328128,1328128,1328128,1328128,1334284,1328272]),(516095,d 3 [515596,515596,416780,416780,416780,416780,416780,416780]),(1572851,d 3 [1081072,1081072,1080832,1080832,1080832,1080832,1080832,1080832]),(1572843,d 3 [25832,25832,25608,25608,25608,25608,1080840,418824]),(1572827,d 3 [6872,6872,6664,6664,6664,6664,1080840,104968]),(1572347,d 3 [1054824,1054824,1054728,1054728,1054728,1054728,1080328,1153032]),(1571835,d 3 [1073304,1073304,1073160,1073160,1073160,1073160,1079816,1466376])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 (i : Fin 8) : problem.run 8 (s7 i) = false := by fin_cases i <;> decide +kernel
def b7 (i : Fin 8) : problem.Cert 8 := ⟨s7 i,h7 i⟩
def s8 : Fin 8 → Nat × List (Nat × Nat) := ![(1570811,d 3 [1077864,1077864,1077768,1077768,1077768,1077768,1078792,1176072]),(1564667,d 3 [1072280,1072280,1072136,1072136,1072136,1072136,1072648,1465352]),(524283,d 3 [32264,32264,32264,32264,32264,32264,32264,523784]),(1570811,d 3 [1077864,1077864,1077768,1077768,1077768,1077768,1176072,1078792]),(1570783,d 3 [102988,102988,102924,102924,102924,102924,1176076,102924]),(1570303,d 3 [1151084,1151084,1150988,1150988,1150988,1150988,1175564,1150988]),(1566719,d 3 [1172076,1172076,1171980,1171980,1171980,1171980,1171980,1171980]),(1562623,d 3 [1069068,1069068,1069068,1069068,1069068,1069068,1167884,1463308])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 (i : Fin 8) : problem.run 8 (s8 i) = false := by fin_cases i <;> decide +kernel
def b8 (i : Fin 8) : problem.Cert 8 := ⟨s8 i,h8 i⟩
def s9 : Fin 8 → Nat × List (Nat × Nat) := ![(1538047,d 3 [1118816,1118816,1118720,1118720,1118720,1118720,1143308,1511936]),(522239,d 3 [127500,127500,127500,127500,127500,127500,127500,521740]),(1564667,d 3 [1072280,1072280,1072136,1072136,1072136,1072136,1465352,1072648]),(1564655,d 3 [410764,410764,410636,410636,410636,410636,1465356,410636]),(1563647,d 3 [1458332,1458332,1458188,1458188,1458188,1458188,1464332,1458188]),(1562623,d 3 [1069068,1069068,1069068,1069068,1069068,1069068,1463308,1167884]),(1548287,d 3 [1449116,1449116,1448972,1448972,1448972,1448972,1448972,1448972]),(1433599,d 3 [1328272,1328272,1328128,1328128,1328128,1328128,1334284,1426432])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 (i : Fin 8) : problem.run 8 (s9 i) = false := by fin_cases i <;> decide +kernel
def b9 (i : Fin 8) : problem.Cert 8 := ⟨s9 i,h9 i⟩
def s10 : Fin 1 → Nat × List (Nat × Nat) := ![(516095,d 3 [416780,416780,416780,416780,416780,416780,416780,515596])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 (i : Fin 1) : problem.run 8 (s10 i) = false := by fin_cases i <;> decide +kernel
def b10 (i : Fin 1) : problem.Cert 8 := ⟨s10 i,h10 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11 : Fin 8 → problem.Cert 9 := ![problem.fastStep 8 2097148 2 493552 (d 3 [493552,493552,493552,493552,493552,493552,493552,493552]) [b0 0,b0 1,b0 2,b0 3,b0 4] (by decide +kernel),⟨(2097146,d 2 [1605368,1605368,1605368,1776,1776,1776,1776,1776,493554]),by decide +kernel⟩,⟨(2097134,d 2 [419310,419310,419310,394722,394722,394722,394722,394722,493538]),by decide +kernel⟩,⟨(2097118,d 2 [105438,105438,105438,99282,99282,99282,99282,99282,493522]),by decide +kernel⟩,⟨(2096638,d 2 [1677678,1677678,1677678,98658,98658,98658,98658,98658,493042]),by decide +kernel⟩,⟨(2096126,d 2 [1991070,1991070,1991070,393618,393618,393618,393618,393618,492530]),by decide +kernel⟩,⟨(2095102,d 2 [1700460,1700460,1700460,98912,98912,98912,98912,98912,493554]),by decide +kernel⟩,⟨(2088958,d 2 [1989788,1989788,1989788,394384,394384,394384,394384,394384,493554]),by decide +kernel⟩]
def s12 : Fin 8 → Nat × List (Nat × Nat) := ![(2064382,d 2 [2038626,2038626,2038626,459618,459618,459618,459618,459618,460786]),(1966078,d 2 [1959314,1959314,1959314,361874,361874,361874,361874,361874,362482]),(1572862,d 2 [1572364,1572364,1572364,493056,493056,493056,493056,493056,493554]),(2097146,d 2 [493554,493554,493554,1776,1776,1776,1776,1776,1605368]),(2097139,d 2 [1605360,1605360,1605360,1605360,1605360,1605360,1605360,1605360,1605360]),(2097131,d 2 [419307,419307,419307,25832,25832,25832,25832,25832,1605352]),(2097115,d 2 [105435,105435,105435,6872,6872,6872,6872,6872,1605336]),(2096635,d 2 [1677675,1677675,1677675,1579112,1579112,1579112,1579112,1579112,1604856])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 (i : Fin 8) : problem.run 9 (s12 i) = false := by fin_cases i <;> decide +kernel
def b12 (i : Fin 8) : problem.Cert 9 := ⟨s12 i,h12 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b13 : Fin 8 → problem.Cert 9 := ![⟨(2096123,d 2 [1991067,1991067,1991067,1597592,1597592,1597592,1597592,1597592,1604344]),by decide +kernel⟩,problem.fastStep 8 2095099 2 1700456 (d 3 [1700456,1700456,1602152,1602152,1602152,1602152,1602152,1603320]) [b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3] (by decide +kernel),problem.fastStep 8 2088955 2 1989784 (d 3 [1989784,1989784,1596568,1596568,1596568,1596568,1596568,1597176]) [b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2] (by decide +kernel),⟨(2064379,d 2 [2038627,2038627,2038627,1579616,1579616,1579616,1579616,1579616,1605368]),by decide +kernel⟩,⟨(1966075,d 2 [1959315,1959315,1959315,1598608,1598608,1598608,1598608,1598608,1605368]),by decide +kernel⟩,problem.fastStep 8 1572859 2 1572360 (d 3 [1572360,1572360,1080840,1080840,1080840,1080840,1080840,1081080]) [b2 3,b2 4,b2 5,b2 6,b2 7,b3 0,b3 1,b3 2] (by decide +kernel),⟨(2097134,d 2 [493538,493538,493538,394722,394722,394722,394722,394722,419310]),by decide +kernel⟩,⟨(2097131,d 2 [1605352,1605352,1605352,25832,25832,25832,25832,25832,419307]),by decide +kernel⟩]
def s14 : Fin 8 → Nat × List (Nat × Nat) := ![(2097103,d 2 [105423,105423,105423,463,463,463,463,463,419279]),(2097007,d 2 [419183,419183,419183,419183,419183,419183,419183,419183,419183]),(2096623,d 2 [1677679,1677679,1677679,367,367,367,367,367,419311]),(2096111,d 2 [1991055,1991055,1991055,418191,418191,418191,418191,418191,418287]),(2095087,d 2 [1700460,1700460,1700460,24684,24684,24684,24684,24684,419311]),(2088943,d 2 [1989772,1989772,1989772,410764,410764,410764,410764,410764,411119]),(2064367,d 2 [2038627,2038627,2038627,393571,393571,393571,393571,393571,419311]),(1966063,d 2 [1959299,1959299,1959299,288131,288131,288131,288131,288131,288239])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 (i : Fin 8) : problem.run 9 (s14 i) = false := by fin_cases i <;> decide +kernel
def b14 (i : Fin 8) : problem.Cert 9 := ⟨s14 i,h14 i⟩
def s15 : Fin 8 → Nat × List (Nat × Nat) := ![(1572847,d 2 [1572364,1572364,1572364,418828,418828,418828,418828,418828,419311]),(2097118,d 2 [493522,493522,493522,99282,99282,99282,99282,99282,105438]),(2097115,d 2 [1605336,1605336,1605336,6872,6872,6872,6872,6872,105435]),(2097103,d 2 [419279,419279,419279,463,463,463,463,463,105423]),(2097055,d 2 [105375,105375,105375,105375,105375,105375,105375,105375,105375]),(2096607,d 2 [1677647,1677647,1677647,104783,104783,104783,104783,104783,104927]),(2096095,d 2 [1991071,1991071,1991071,415,415,415,415,415,105439]),(2095071,d 2 [1700428,1700428,1700428,102988,102988,102988,102988,102988,103391])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 (i : Fin 8) : problem.run 9 (s15 i) = false := by fin_cases i <;> decide +kernel
def b15 (i : Fin 8) : problem.Cert 9 := ⟨s15 i,h15 i⟩
def s16 : Fin 8 → Nat × List (Nat × Nat) := ![(2088927,d 2 [1989788,1989788,1989788,6300,6300,6300,6300,6300,105439]),(2064351,d 2 [2038595,2038595,2038595,72515,72515,72515,72515,72515,72671]),(1966047,d 2 [1959315,1959315,1959315,98707,98707,98707,98707,98707,105439]),(1572831,d 2 [1572364,1572364,1572364,104972,104972,104972,104972,104972,105439]),(2096638,d 2 [493042,493042,493042,98658,98658,98658,98658,98658,1677678]),(2096635,d 2 [1604856,1604856,1604856,1579112,1579112,1579112,1579112,1579112,1677675]),(2096623,d 2 [419311,419311,419311,367,367,367,367,367,1677679]),(2096607,d 2 [104927,104927,104927,104783,104783,104783,104783,104783,1677647])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 (i : Fin 8) : problem.run 9 (s16 i) = false := by fin_cases i <;> decide +kernel
def b16 (i : Fin 8) : problem.Cert 9 := ⟨s16 i,h16 i⟩
def s17 : Fin 8 → Nat × List (Nat × Nat) := ![(2095615,d 2 [1991071,1991071,1991071,1573135,1573135,1573135,1573135,1573135,1677679]),(2094591,d 2 [1699948,1699948,1699948,1675372,1675372,1675372,1675372,1675372,1675631]),(2088447,d 2 [1989788,1989788,1989788,1579020,1579020,1579020,1579020,1579020,1677679]),(2063871,d 2 [2038115,2038115,2038115,1644899,1644899,1644899,1644899,1644899,1644911]),(1965567,d 2 [1959315,1959315,1959315,1671427,1671427,1671427,1671427,1671427,1677679]),(1572351,d 2 [1571852,1571852,1571852,1153036,1153036,1153036,1153036,1153036,1153391]),(2096126,d 2 [492530,492530,492530,393618,393618,393618,393618,393618,1991070]),(2096123,d 2 [1604344,1604344,1604344,1597592,1597592,1597592,1597592,1597592,1991067])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 (i : Fin 8) : problem.run 9 (s17 i) = false := by fin_cases i <;> decide +kernel
def b17 (i : Fin 8) : problem.Cert 9 := ⟨s17 i,h17 i⟩
def s18 : Fin 8 → Nat × List (Nat × Nat) := ![(2096111,d 2 [418287,418287,418287,418191,418191,418191,418191,418191,1991055]),(2096095,d 2 [105439,105439,105439,415,415,415,415,415,1991071]),(2095615,d 2 [1677679,1677679,1677679,1573135,1573135,1573135,1573135,1573135,1991071]),(2094079,d 2 [1700460,1700460,1700460,1597452,1597452,1597452,1597452,1597452,1991071]),(2087935,d 2 [1988764,1988764,1988764,1982620,1982620,1982620,1982620,1982620,1982879]),(2063359,d 2 [2038627,2038627,2038627,1966339,1966339,1966339,1966339,1966339,1991071]),(1965055,d 2 [1958291,1958291,1958291,1859987,1859987,1859987,1859987,1859987,1859999]),(1571839,d 2 [1571340,1571340,1571340,1466380,1466380,1466380,1466380,1466380,1466783])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 (i : Fin 8) : problem.run 9 (s18 i) = false := by fin_cases i <;> decide +kernel
def b18 (i : Fin 8) : problem.Cert 9 := ⟨s18 i,h18 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b19 : Fin 8 → problem.Cert 9 := ![⟨(2095102,d 2 [493554,493554,493554,98912,98912,98912,98912,98912,1700460]),by decide +kernel⟩,problem.fastStep 8 2095099 2 1603320 (d 3 [1603320,1603320,1602152,1602152,1602152,1602152,1602152,1700456]) [b3 3,b3 4,b3 5,b3 6,b3 7,b4 0,b4 1,b4 2] (by decide +kernel),⟨(2095087,d 2 [419311,419311,419311,24684,24684,24684,24684,24684,1700460]),by decide +kernel⟩,⟨(2095071,d 2 [103391,103391,103391,102988,102988,102988,102988,102988,1700428]),by decide +kernel⟩,⟨(2094591,d 2 [1675631,1675631,1675631,1675372,1675372,1675372,1675372,1675372,1699948]),by decide +kernel⟩,⟨(2094079,d 2 [1991071,1991071,1991071,1597452,1597452,1597452,1597452,1597452,1700460]),by decide +kernel⟩,⟨(2091007,d 2 [1696364,1696364,1696364,1696364,1696364,1696364,1696364,1696364,1696364]),by decide +kernel⟩,⟨(2086911,d 2 [1987740,1987740,1987740,1593356,1593356,1593356,1593356,1593356,1692268]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20 : Fin 8 → problem.Cert 9 := ![⟨(2062335,d 2 [2036579,2036579,2036579,1643104,1643104,1643104,1643104,1643104,1667692]),by decide +kernel⟩,⟨(1964031,d 2 [1959315,1959315,1959315,1695744,1695744,1695744,1695744,1695744,1700460]),by decide +kernel⟩,problem.fastStep 8 1570815 2 1570316 (d 3 [1570316,1570316,1176076,1176076,1176076,1176076,1176076,1176172]) [b4 3,b4 4,b4 5,b4 6,b4 7,b5 0,b5 1,b5 2] (by decide +kernel),⟨(2088958,d 2 [493554,493554,493554,394384,394384,394384,394384,394384,1989788]),by decide +kernel⟩,problem.fastStep 8 2088955 2 1597176 (d 3 [1597176,1597176,1596568,1596568,1596568,1596568,1596568,1989784]) [b5 3,b5 4,b5 5,b5 6,b5 7,b6 0,b6 1,b6 2] (by decide +kernel),⟨(2088943,d 2 [411119,411119,411119,410764,410764,410764,410764,410764,1989772]),by decide +kernel⟩,⟨(2088927,d 2 [105439,105439,105439,6300,6300,6300,6300,6300,1989788]),by decide +kernel⟩,⟨(2088447,d 2 [1677679,1677679,1677679,1579020,1579020,1579020,1579020,1579020,1989788]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b21 : Fin 8 → problem.Cert 9 := ![⟨(2087935,d 2 [1982879,1982879,1982879,1982620,1982620,1982620,1982620,1982620,1988764]),by decide +kernel⟩,⟨(2086911,d 2 [1692268,1692268,1692268,1593356,1593356,1593356,1593356,1593356,1987740]),by decide +kernel⟩,⟨(2072575,d 2 [1973404,1973404,1973404,1973404,1973404,1973404,1973404,1973404,1973404]),by decide +kernel⟩,⟨(2056191,d 2 [2038627,2038627,2038627,1972224,1972224,1972224,1972224,1972224,1989788]),by decide +kernel⟩,⟨(1957887,d 2 [1951123,1951123,1951123,1852560,1852560,1852560,1852560,1852560,1858716]),by decide +kernel⟩,problem.fastStep 8 1564671 2 1564172 (d 3 [1564172,1564172,1465356,1465356,1465356,1465356,1465356,1465500]) [b6 3,b6 4,b6 5,b6 6,b6 7,b7 0,b7 1,b7 2] (by decide +kernel),⟨(2064382,d 2 [460786,460786,460786,459618,459618,459618,459618,459618,2038626]),by decide +kernel⟩,⟨(2064379,d 2 [1605368,1605368,1605368,1579616,1579616,1579616,1579616,1579616,2038627]),by decide +kernel⟩]
def s22 : Fin 8 → Nat × List (Nat × Nat) := ![(2064367,d 2 [419311,419311,419311,393571,393571,393571,393571,393571,2038627]),(2064351,d 2 [72671,72671,72671,72515,72515,72515,72515,72515,2038595]),(2063871,d 2 [1644911,1644911,1644911,1644899,1644899,1644899,1644899,1644899,2038115]),(2063359,d 2 [1991071,1991071,1991071,1966339,1966339,1966339,1966339,1966339,2038627]),(2062335,d 2 [1667692,1667692,1667692,1643104,1643104,1643104,1643104,1643104,2036579]),(2056191,d 2 [1989788,1989788,1989788,1972224,1972224,1972224,1972224,1972224,2038627]),(1998847,d 2 [1973091,1973091,1973091,1973091,1973091,1973091,1973091,1973091,1973091]),(1933311,d 2 [1926547,1926547,1926547,1900803,1900803,1900803,1900803,1900803,1907555])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 (i : Fin 8) : problem.run 9 (s22 i) = false := by fin_cases i <;> decide +kernel
def b22 (i : Fin 8) : problem.Cert 9 := ⟨s22 i,h22 i⟩
def s23 : Fin 8 → Nat × List (Nat × Nat) := ![(1540095,d 2 [1539596,1539596,1539596,1513984,1513984,1513984,1513984,1513984,1514339]),(1966078,d 2 [362482,362482,362482,361874,361874,361874,361874,361874,1959314]),(1966075,d 2 [1605368,1605368,1605368,1598608,1598608,1598608,1598608,1598608,1959315]),(1966063,d 2 [288239,288239,288239,288131,288131,288131,288131,288131,1959299]),(1966047,d 2 [105439,105439,105439,98707,98707,98707,98707,98707,1959315]),(1965567,d 2 [1677679,1677679,1677679,1671427,1671427,1671427,1671427,1671427,1959315]),(1965055,d 2 [1859999,1859999,1859999,1859987,1859987,1859987,1859987,1859987,1958291]),(1964031,d 2 [1700460,1700460,1700460,1695744,1695744,1695744,1695744,1695744,1959315])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 (i : Fin 8) : problem.run 9 (s23 i) = false := by fin_cases i <;> decide +kernel
def b23 (i : Fin 8) : problem.Cert 9 := ⟨s23 i,h23 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b24 : Fin 8 → problem.Cert 9 := ![⟨(1957887,d 2 [1858716,1858716,1858716,1852560,1852560,1852560,1852560,1852560,1951123]),by decide +kernel⟩,⟨(1933311,d 2 [1907555,1907555,1907555,1900803,1900803,1900803,1900803,1900803,1926547]),by decide +kernel⟩,⟨(1703935,d 2 [1697171,1697171,1697171,1697171,1697171,1697171,1697171,1697171,1697171]),by decide +kernel⟩,⟨(1441791,d 2 [1441292,1441292,1441292,1434624,1434624,1434624,1434624,1434624,1435027]),by decide +kernel⟩,⟨(1572862,d 2 [493554,493554,493554,493056,493056,493056,493056,493056,1572364]),by decide +kernel⟩,problem.fastStep 8 1572859 2 1081080 (d 3 [1081080,1081080,1080840,1080840,1080840,1080840,1080840,1572360]) [b7 3,b7 4,b7 5,b7 6,b7 7,b8 0,b8 1,b8 2] (by decide +kernel),⟨(1572847,d 2 [419311,419311,419311,418828,418828,418828,418828,418828,1572364]),by decide +kernel⟩,⟨(1572831,d 2 [105439,105439,105439,104972,104972,104972,104972,104972,1572364]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b25 : Fin 7 → problem.Cert 9 := ![⟨(1572351,d 2 [1153391,1153391,1153391,1153036,1153036,1153036,1153036,1153036,1571852]),by decide +kernel⟩,⟨(1571839,d 2 [1466783,1466783,1466783,1466380,1466380,1466380,1466380,1466380,1571340]),by decide +kernel⟩,problem.fastStep 8 1570815 2 1176172 (d 3 [1176172,1176172,1176076,1176076,1176076,1176076,1176076,1570316]) [b8 3,b8 4,b8 5,b8 6,b8 7,b9 0,b9 1] (by decide +kernel),problem.fastStep 8 1564671 2 1465500 (d 3 [1465500,1465500,1465356,1465356,1465356,1465356,1465356,1564172]) [b9 2,b9 3,b9 4,b9 5,b9 6,b9 7,b10 0] (by decide +kernel),⟨(1540095,d 2 [1514339,1514339,1514339,1513984,1513984,1513984,1513984,1513984,1539596]),by decide +kernel⟩,⟨(1441791,d 2 [1435027,1435027,1435027,1434624,1434624,1434624,1434624,1434624,1441292]),by decide +kernel⟩,⟨(524287,d 2 [523788,523788,523788,523788,523788,523788,523788,523788,523788]),by decide +kernel⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26 : Fin 8 → problem.Cert 10 := ![problem.fastStep 9 2097150 1 2097150 (d 2 [2097150,2097150,2097150,493554,493554,493554,493554,493554,493554]) [b11 0,b11 1,b11 2,b11 3,b11 4,b11 5,b11 6,b11 7,b12 0,b12 1,b12 2] (by decide +kernel),problem.fastStep 9 2097147 1 2097147 (d 2 [2097147,2097147,2097147,1605368,1605368,1605368,1605368,1605368,1605368]) [b12 3,b12 4,b12 5,b12 6,b12 7,b13 0,b13 1,b13 2,b13 3,b13 4,b13 5] (by decide +kernel),problem.fastStep 9 2097135 1 2097135 (d 2 [2097135,2097135,2097135,419311,419311,419311,419311,419311,419311]) [b13 6,b13 7,b14 0,b14 1,b14 2,b14 3,b14 4,b14 5,b14 6,b14 7,b15 0] (by decide +kernel),problem.fastStep 9 2097119 1 2097119 (d 2 [2097119,2097119,2097119,105439,105439,105439,105439,105439,105439]) [b15 1,b15 2,b15 3,b15 4,b15 5,b15 6,b15 7,b16 0,b16 1,b16 2,b16 3] (by decide +kernel),problem.fastStep 9 2096639 1 2096639 (d 2 [2096639,2096639,2096639,1677679,1677679,1677679,1677679,1677679,1677679]) [b16 4,b16 5,b16 6,b16 7,b17 0,b17 1,b17 2,b17 3,b17 4,b17 5] (by decide +kernel),problem.fastStep 9 2096127 1 2096127 (d 2 [2096127,2096127,2096127,1991071,1991071,1991071,1991071,1991071,1991071]) [b17 6,b17 7,b18 0,b18 1,b18 2,b18 3,b18 4,b18 5,b18 6,b18 7] (by decide +kernel),problem.fastStep 9 2095103 1 2095103 (d 2 [2095103,2095103,2095103,1700460,1700460,1700460,1700460,1700460,1700460]) [b19 0,b19 1,b19 2,b19 3,b19 4,b19 5,b19 6,b19 7,b20 0,b20 1,b20 2] (by decide +kernel),problem.fastStep 9 2088959 1 2088959 (d 2 [2088959,2088959,2088959,1989788,1989788,1989788,1989788,1989788,1989788]) [b20 3,b20 4,b20 5,b20 6,b20 7,b21 0,b21 1,b21 2,b21 3,b21 4,b21 5] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b27 : Fin 3 → problem.Cert 10 := ![problem.fastStep 9 2064383 1 2064383 (d 2 [2064383,2064383,2064383,2038627,2038627,2038627,2038627,2038627,2038627]) [b21 6,b21 7,b22 0,b22 1,b22 2,b22 3,b22 4,b22 5,b22 6,b22 7,b23 0] (by decide +kernel),problem.fastStep 9 1966079 1 1966079 (d 2 [1966079,1966079,1966079,1959315,1959315,1959315,1959315,1959315,1959315]) [b23 1,b23 2,b23 3,b23 4,b23 5,b23 6,b23 7,b24 0,b24 1,b24 2,b24 3] (by decide +kernel),problem.fastStep 9 1572863 1 1572863 (d 2 [1572863,1572863,1572863,1572364,1572364,1572364,1572364,1572364,1572364]) [b24 4,b24 5,b24 6,b24 7,b25 0,b25 1,b25 2,b25 3,b25 4,b25 5,b25 6] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b26 0,b26 1,b26 2,b26 3,b26 4,b26 5,b26 6,b26 7,b27 0,b27 1,b27 2] (by decide +kernel)]
def finalCert : problem.Cert 11 := b28 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search8

namespace Middle11Search9
open NormalizedEmbedding
def sourceRows : List Nat := [1786,2045,1786,439,431,415,391,127,122,7,7]
def targetRows : List Nat := [2095166,2090801,1997545,2071765,1703307,523079,499628,1605468,130802,1992166,2065370,127485,125437,1596343,1588151,466299,433531,1934959,1803887,1468063,943775]
def sourceTwinRows : List Nat := [5,2,5,56,56,56,64,128,256,1536,1536]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [7,10,8,3,4,5,2,9,6,0,1]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097148,d 2 [2090800,2089008,2089008,2089008,2089008,2089008,2090800,2089008,2089008]),(2097146,d 2 [1997544,1996840,1996840,1996840,1996840,1996840,1997544,1996840,1996840]),(2097142,d 2 [2071764,2070548,2070548,2070548,2070548,2070548,2071764,2070548,2070548]),(2097134,d 2 [1703306,1701898,1701898,1701898,1701898,1701898,1703306,1701898,1701898]),(2097118,d 2 [523078,522246,522246,522246,522246,522246,523078,522246,522246]),(2095102,d 2 [127484,127036,127036,127036,127036,127036,127484,127036,127036]),(2088958,d 2 [1596342,1595446,1595446,1595446,1595446,1595446,1596342,1595446,1595446]),(2064382,d 2 [466298,464954,464954,464954,464954,464954,466298,464954,464954])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 9 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨s0 i,h0 i⟩
def s1 : Fin 2 → Nat × List (Nat × Nat) := ![(1966078,d 2 [1934958,1933358,1933358,1933358,1933358,1933358,1934958,1933358,1933358]),(1572862,d 2 [1468062,1466398,1466398,1466398,1466398,1466398,1468062,1466398,1466398])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 2) : problem.run 9 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 2) : problem.Cert 9 := ⟨s1 i,h1 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : Fin 8 → problem.Cert 10 := ![problem.fastStep 9 2097150 1 2095166 (d 2 [2097150,2095166,2095166,2095166,2095166,2095166,2097150,2095166,2095166]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1] (by decide +kernel),⟨(2097149,d 1 [2090801,2097148,2090801,2090801,2090801,2090801,2090801,2097149,2090801,2090801]),by decide +kernel⟩,⟨(2097147,d 1 [1997545,2097144,1997545,1997545,1997545,1997545,1997545,2097147,1997545,1997545]),by decide +kernel⟩,⟨(2097143,d 1 [2071765,2097136,2071765,2071765,2071765,2071765,2071765,2097143,2071765,2071765]),by decide +kernel⟩,⟨(2097135,d 1 [1703307,2097120,1703307,1703307,1703307,1703307,1703307,2097135,1703307,1703307]),by decide +kernel⟩,⟨(2097119,d 1 [523079,2097088,523079,523079,523079,523079,523079,2097119,523079,523079]),by decide +kernel⟩,⟨(2097087,d 1 [499628,2097024,499628,499628,499628,499628,499628,2097087,499628,499628]),by decide +kernel⟩,⟨(2097023,d 1 [1605468,2096896,1605468,1605468,1605468,1605468,1605468,2097023,1605468,1605468]),by decide +kernel⟩]
def s3 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [130802,2096640,130802,130802,130802,130802,130802,2096895,130802,130802]),(2096639,d 1 [1992166,2096128,1992166,1992166,1992166,1992166,1992166,2096639,1992166,1992166]),(2096127,d 1 [2065370,2095104,2065370,2065370,2065370,2065370,2065370,2096127,2065370,2065370]),(2095103,d 1 [127485,2093056,127485,127485,127485,127485,127485,2095103,127485,127485]),(2088959,d 1 [1596343,2080768,1596343,1596343,1596343,1596343,1596343,2088959,1596343,1596343]),(2064383,d 1 [466299,2031616,466299,466299,466299,466299,466299,2064383,466299,466299]),(1966079,d 1 [1934959,1835008,1934959,1934959,1934959,1934959,1934959,1966079,1934959,1934959]),(1572863,d 1 [1468063,1048576,1468063,1468063,1468063,1468063,1468063,1572863,1468063,1468063])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 (i : Fin 8) : problem.run 10 (s3 i) = false := by fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 10 := ⟨s3 i,h3 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b4 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b2 0,b2 1,b2 2,b2 3,b2 4,b2 5,b2 6,b2 7,b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6,b3 7] (by decide +kernel)]
def finalCert : problem.Cert 11 := b4 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search9

namespace Middle11Search10
open NormalizedEmbedding
def sourceRows : List Nat := [2040,124,1978,1015,1487,1743,187,125,29,45,53]
def targetRows : List Nat := [493554,493553,1605368,1605364,419311,105439,105407,419199,493299,1677679,1991071,1700460,1698412,1989788,1981596,2038627,2005859,1959315,1828243,1572364,1048076]
def sourceTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024]
def targetTwinRows : List Nat := [259,259,12,12,144,96,96,144,259,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [7,3,9,10,8,6,5,4,0,1,2]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097148,d 2 [493552,493552,493552,493552,493552,493552,493552,493552,493552]),(2097146,d 2 [1605368,1776,1776,1776,1776,493554,493554,493554,493554]),(2097134,d 2 [419310,394722,394722,394722,394722,493538,493538,493538,493538]),(2097118,d 2 [105438,99282,99282,99282,99282,493522,493522,493522,493522]),(2096638,d 2 [1677678,98658,98658,98658,98658,493042,493042,493042,493042]),(2096126,d 2 [1991070,393618,393618,393618,393618,492530,492530,492530,492530]),(2095102,d 2 [1700460,98912,98912,98912,98912,493554,493554,493554,493554]),(2088958,d 2 [1989788,394384,394384,394384,394384,493554,493554,493554,493554])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 9 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2064382,d 2 [2038626,459618,459618,459618,459618,460786,460786,460786,460786]),(1966078,d 2 [1959314,361874,361874,361874,361874,362482,362482,362482,362482]),(1572862,d 2 [1572364,493056,493056,493056,493056,493554,493554,493554,493554]),(2097146,d 2 [493554,1776,1776,1776,1776,1605368,1605368,1605368,1605368]),(2097139,d 2 [1605360,1605360,1605360,1605360,1605360,1605360,1605360,1605360,1605360]),(2097131,d 2 [419307,25832,25832,25832,25832,1605352,1605352,1605352,1605352]),(2097115,d 2 [105435,6872,6872,6872,6872,1605336,1605336,1605336,1605336]),(2096635,d 2 [1677675,1579112,1579112,1579112,1579112,1604856,1604856,1604856,1604856])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 9 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 9 := ⟨s1 i,h1 i⟩
def s2 : Fin 8 → Nat × List (Nat × Nat) := ![(2096123,d 2 [1991067,1597592,1597592,1597592,1597592,1604344,1604344,1604344,1604344]),(2095099,d 2 [1700456,1602152,1602152,1602152,1602152,1603320,1603320,1603320,1603320]),(2088955,d 2 [1989784,1596568,1596568,1596568,1596568,1597176,1597176,1597176,1597176]),(2064379,d 2 [2038627,1579616,1579616,1579616,1579616,1605368,1605368,1605368,1605368]),(1966075,d 2 [1959315,1598608,1598608,1598608,1598608,1605368,1605368,1605368,1605368]),(1572859,d 2 [1572360,1080840,1080840,1080840,1080840,1081080,1081080,1081080,1081080]),(2097134,d 2 [493538,394722,394722,394722,394722,419310,419310,419310,419310]),(2097131,d 2 [1605352,25832,25832,25832,25832,419307,419307,419307,419307])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 8) : problem.run 9 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 9 := ⟨s2 i,h2 i⟩
def s3 : Fin 8 → Nat × List (Nat × Nat) := ![(2097103,d 2 [105423,463,463,463,463,419279,419279,419279,419279]),(2097007,d 2 [419183,419183,419183,419183,419183,419183,419183,419183,419183]),(2096623,d 2 [1677679,367,367,367,367,419311,419311,419311,419311]),(2096111,d 2 [1991055,418191,418191,418191,418191,418287,418287,418287,418287]),(2095087,d 2 [1700460,24684,24684,24684,24684,419311,419311,419311,419311]),(2088943,d 2 [1989772,410764,410764,410764,410764,411119,411119,411119,411119]),(2064367,d 2 [2038627,393571,393571,393571,393571,419311,419311,419311,419311]),(1966063,d 2 [1959299,288131,288131,288131,288131,288239,288239,288239,288239])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 (i : Fin 8) : problem.run 9 (s3 i) = false := by fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 9 := ⟨s3 i,h3 i⟩
def s4 : Fin 8 → Nat × List (Nat × Nat) := ![(1572847,d 2 [1572364,418828,418828,418828,418828,419311,419311,419311,419311]),(2097118,d 2 [493522,99282,99282,99282,99282,105438,105438,105438,105438]),(2097115,d 2 [1605336,6872,6872,6872,6872,105435,105435,105435,105435]),(2097103,d 2 [419279,463,463,463,463,105423,105423,105423,105423]),(2097055,d 2 [105375,105375,105375,105375,105375,105375,105375,105375,105375]),(2096607,d 2 [1677647,104783,104783,104783,104783,104927,104927,104927,104927]),(2096095,d 2 [1991071,415,415,415,415,105439,105439,105439,105439]),(2095071,d 2 [1700428,102988,102988,102988,102988,103391,103391,103391,103391])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 (i : Fin 8) : problem.run 9 (s4 i) = false := by fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 9 := ⟨s4 i,h4 i⟩
def s5 : Fin 8 → Nat × List (Nat × Nat) := ![(2088927,d 2 [1989788,6300,6300,6300,6300,105439,105439,105439,105439]),(2064351,d 2 [2038595,72515,72515,72515,72515,72671,72671,72671,72671]),(1966047,d 2 [1959315,98707,98707,98707,98707,105439,105439,105439,105439]),(1572831,d 2 [1572364,104972,104972,104972,104972,105439,105439,105439,105439]),(2096638,d 2 [493042,98658,98658,98658,98658,1677678,1677678,1677678,1677678]),(2096635,d 2 [1604856,1579112,1579112,1579112,1579112,1677675,1677675,1677675,1677675]),(2096623,d 2 [419311,367,367,367,367,1677679,1677679,1677679,1677679]),(2096607,d 2 [104927,104783,104783,104783,104783,1677647,1677647,1677647,1677647])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 (i : Fin 8) : problem.run 9 (s5 i) = false := by fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 9 := ⟨s5 i,h5 i⟩
def s6 : Fin 8 → Nat × List (Nat × Nat) := ![(2095615,d 2 [1991071,1573135,1573135,1573135,1573135,1677679,1677679,1677679,1677679]),(2094591,d 2 [1699948,1675372,1675372,1675372,1675372,1675631,1675631,1675631,1675631]),(2088447,d 2 [1989788,1579020,1579020,1579020,1579020,1677679,1677679,1677679,1677679]),(2063871,d 2 [2038115,1644899,1644899,1644899,1644899,1644911,1644911,1644911,1644911]),(1965567,d 2 [1959315,1671427,1671427,1671427,1671427,1677679,1677679,1677679,1677679]),(1572351,d 2 [1571852,1153036,1153036,1153036,1153036,1153391,1153391,1153391,1153391]),(2096126,d 2 [492530,393618,393618,393618,393618,1991070,1991070,1991070,1991070]),(2096123,d 2 [1604344,1597592,1597592,1597592,1597592,1991067,1991067,1991067,1991067])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 (i : Fin 8) : problem.run 9 (s6 i) = false := by fin_cases i <;> decide +kernel
def b6 (i : Fin 8) : problem.Cert 9 := ⟨s6 i,h6 i⟩
def s7 : Fin 8 → Nat × List (Nat × Nat) := ![(2096111,d 2 [418287,418191,418191,418191,418191,1991055,1991055,1991055,1991055]),(2096095,d 2 [105439,415,415,415,415,1991071,1991071,1991071,1991071]),(2095615,d 2 [1677679,1573135,1573135,1573135,1573135,1991071,1991071,1991071,1991071]),(2094079,d 2 [1700460,1597452,1597452,1597452,1597452,1991071,1991071,1991071,1991071]),(2087935,d 2 [1988764,1982620,1982620,1982620,1982620,1982879,1982879,1982879,1982879]),(2063359,d 2 [2038627,1966339,1966339,1966339,1966339,1991071,1991071,1991071,1991071]),(1965055,d 2 [1958291,1859987,1859987,1859987,1859987,1859999,1859999,1859999,1859999]),(1571839,d 2 [1571340,1466380,1466380,1466380,1466380,1466783,1466783,1466783,1466783])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 (i : Fin 8) : problem.run 9 (s7 i) = false := by fin_cases i <;> decide +kernel
def b7 (i : Fin 8) : problem.Cert 9 := ⟨s7 i,h7 i⟩
def s8 : Fin 8 → Nat × List (Nat × Nat) := ![(2095102,d 2 [493554,98912,98912,98912,98912,1700460,1700460,1700460,1700460]),(2095099,d 2 [1603320,1602152,1602152,1602152,1602152,1700456,1700456,1700456,1700456]),(2095087,d 2 [419311,24684,24684,24684,24684,1700460,1700460,1700460,1700460]),(2095071,d 2 [103391,102988,102988,102988,102988,1700428,1700428,1700428,1700428]),(2094591,d 2 [1675631,1675372,1675372,1675372,1675372,1699948,1699948,1699948,1699948]),(2094079,d 2 [1991071,1597452,1597452,1597452,1597452,1700460,1700460,1700460,1700460]),(2091007,d 2 [1696364,1696364,1696364,1696364,1696364,1696364,1696364,1696364,1696364]),(2086911,d 2 [1987740,1593356,1593356,1593356,1593356,1692268,1692268,1692268,1692268])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 (i : Fin 8) : problem.run 9 (s8 i) = false := by fin_cases i <;> decide +kernel
def b8 (i : Fin 8) : problem.Cert 9 := ⟨s8 i,h8 i⟩
def s9 : Fin 8 → Nat × List (Nat × Nat) := ![(2062335,d 2 [2036579,1643104,1643104,1643104,1643104,1667692,1667692,1667692,1667692]),(1964031,d 2 [1959315,1695744,1695744,1695744,1695744,1700460,1700460,1700460,1700460]),(1570815,d 2 [1570316,1176076,1176076,1176076,1176076,1176172,1176172,1176172,1176172]),(2088958,d 2 [493554,394384,394384,394384,394384,1989788,1989788,1989788,1989788]),(2088955,d 2 [1597176,1596568,1596568,1596568,1596568,1989784,1989784,1989784,1989784]),(2088943,d 2 [411119,410764,410764,410764,410764,1989772,1989772,1989772,1989772]),(2088927,d 2 [105439,6300,6300,6300,6300,1989788,1989788,1989788,1989788]),(2088447,d 2 [1677679,1579020,1579020,1579020,1579020,1989788,1989788,1989788,1989788])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 (i : Fin 8) : problem.run 9 (s9 i) = false := by fin_cases i <;> decide +kernel
def b9 (i : Fin 8) : problem.Cert 9 := ⟨s9 i,h9 i⟩
def s10 : Fin 8 → Nat × List (Nat × Nat) := ![(2087935,d 2 [1982879,1982620,1982620,1982620,1982620,1988764,1988764,1988764,1988764]),(2086911,d 2 [1692268,1593356,1593356,1593356,1593356,1987740,1987740,1987740,1987740]),(2072575,d 2 [1973404,1973404,1973404,1973404,1973404,1973404,1973404,1973404,1973404]),(2056191,d 2 [2038627,1972224,1972224,1972224,1972224,1989788,1989788,1989788,1989788]),(1957887,d 2 [1951123,1852560,1852560,1852560,1852560,1858716,1858716,1858716,1858716]),(1564671,d 2 [1564172,1465356,1465356,1465356,1465356,1465500,1465500,1465500,1465500]),(2064382,d 2 [460786,459618,459618,459618,459618,2038626,2038626,2038626,2038626]),(2064379,d 2 [1605368,1579616,1579616,1579616,1579616,2038627,2038627,2038627,2038627])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 (i : Fin 8) : problem.run 9 (s10 i) = false := by fin_cases i <;> decide +kernel
def b10 (i : Fin 8) : problem.Cert 9 := ⟨s10 i,h10 i⟩
def s11 : Fin 8 → Nat × List (Nat × Nat) := ![(2064367,d 2 [419311,393571,393571,393571,393571,2038627,2038627,2038627,2038627]),(2064351,d 2 [72671,72515,72515,72515,72515,2038595,2038595,2038595,2038595]),(2063871,d 2 [1644911,1644899,1644899,1644899,1644899,2038115,2038115,2038115,2038115]),(2063359,d 2 [1991071,1966339,1966339,1966339,1966339,2038627,2038627,2038627,2038627]),(2062335,d 2 [1667692,1643104,1643104,1643104,1643104,2036579,2036579,2036579,2036579]),(2056191,d 2 [1989788,1972224,1972224,1972224,1972224,2038627,2038627,2038627,2038627]),(1998847,d 2 [1973091,1973091,1973091,1973091,1973091,1973091,1973091,1973091,1973091]),(1933311,d 2 [1926547,1900803,1900803,1900803,1900803,1907555,1907555,1907555,1907555])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 (i : Fin 8) : problem.run 9 (s11 i) = false := by fin_cases i <;> decide +kernel
def b11 (i : Fin 8) : problem.Cert 9 := ⟨s11 i,h11 i⟩
def s12 : Fin 8 → Nat × List (Nat × Nat) := ![(1540095,d 2 [1539596,1513984,1513984,1513984,1513984,1514339,1514339,1514339,1514339]),(1966078,d 2 [362482,361874,361874,361874,361874,1959314,1959314,1959314,1959314]),(1966075,d 2 [1605368,1598608,1598608,1598608,1598608,1959315,1959315,1959315,1959315]),(1966063,d 2 [288239,288131,288131,288131,288131,1959299,1959299,1959299,1959299]),(1966047,d 2 [105439,98707,98707,98707,98707,1959315,1959315,1959315,1959315]),(1965567,d 2 [1677679,1671427,1671427,1671427,1671427,1959315,1959315,1959315,1959315]),(1965055,d 2 [1859999,1859987,1859987,1859987,1859987,1958291,1958291,1958291,1958291]),(1964031,d 2 [1700460,1695744,1695744,1695744,1695744,1959315,1959315,1959315,1959315])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 (i : Fin 8) : problem.run 9 (s12 i) = false := by fin_cases i <;> decide +kernel
def b12 (i : Fin 8) : problem.Cert 9 := ⟨s12 i,h12 i⟩
def s13 : Fin 8 → Nat × List (Nat × Nat) := ![(1957887,d 2 [1858716,1852560,1852560,1852560,1852560,1951123,1951123,1951123,1951123]),(1933311,d 2 [1907555,1900803,1900803,1900803,1900803,1926547,1926547,1926547,1926547]),(1703935,d 2 [1697171,1697171,1697171,1697171,1697171,1697171,1697171,1697171,1697171]),(1441791,d 2 [1441292,1434624,1434624,1434624,1434624,1435027,1435027,1435027,1435027]),(1572862,d 2 [493554,493056,493056,493056,493056,1572364,1572364,1572364,1572364]),(1572859,d 2 [1081080,1080840,1080840,1080840,1080840,1572360,1572360,1572360,1572360]),(1572847,d 2 [419311,418828,418828,418828,418828,1572364,1572364,1572364,1572364]),(1572831,d 2 [105439,104972,104972,104972,104972,1572364,1572364,1572364,1572364])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 (i : Fin 8) : problem.run 9 (s13 i) = false := by fin_cases i <;> decide +kernel
def b13 (i : Fin 8) : problem.Cert 9 := ⟨s13 i,h13 i⟩
def s14 : Fin 7 → Nat × List (Nat × Nat) := ![(1572351,d 2 [1153391,1153036,1153036,1153036,1153036,1571852,1571852,1571852,1571852]),(1571839,d 2 [1466783,1466380,1466380,1466380,1466380,1571340,1571340,1571340,1571340]),(1570815,d 2 [1176172,1176076,1176076,1176076,1176076,1570316,1570316,1570316,1570316]),(1564671,d 2 [1465500,1465356,1465356,1465356,1465356,1564172,1564172,1564172,1564172]),(1540095,d 2 [1514339,1513984,1513984,1513984,1513984,1539596,1539596,1539596,1539596]),(1441791,d 2 [1435027,1434624,1434624,1434624,1434624,1441292,1441292,1441292,1441292]),(524287,d 2 [523788,523788,523788,523788,523788,523788,523788,523788,523788])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 (i : Fin 7) : problem.run 9 (s14 i) = false := by fin_cases i <;> decide +kernel
def b14 (i : Fin 7) : problem.Cert 9 := ⟨s14 i,h14 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b15 : Fin 8 → problem.Cert 10 := ![problem.fastStep 9 2097150 1 2097150 (d 2 [2097150,493554,493554,493554,493554,493554,493554,493554,493554]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2] (by decide +kernel),problem.fastStep 9 2097147 1 2097147 (d 2 [2097147,1605368,1605368,1605368,1605368,1605368,1605368,1605368,1605368]) [b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4,b2 5] (by decide +kernel),problem.fastStep 9 2097135 1 2097135 (d 2 [2097135,419311,419311,419311,419311,419311,419311,419311,419311]) [b2 6,b2 7,b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6,b3 7,b4 0] (by decide +kernel),problem.fastStep 9 2097119 1 2097119 (d 2 [2097119,105439,105439,105439,105439,105439,105439,105439,105439]) [b4 1,b4 2,b4 3,b4 4,b4 5,b4 6,b4 7,b5 0,b5 1,b5 2,b5 3] (by decide +kernel),problem.fastStep 9 2096639 1 2096639 (d 2 [2096639,1677679,1677679,1677679,1677679,1677679,1677679,1677679,1677679]) [b5 4,b5 5,b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4,b6 5] (by decide +kernel),problem.fastStep 9 2096127 1 2096127 (d 2 [2096127,1991071,1991071,1991071,1991071,1991071,1991071,1991071,1991071]) [b6 6,b6 7,b7 0,b7 1,b7 2,b7 3,b7 4,b7 5,b7 6,b7 7] (by decide +kernel),problem.fastStep 9 2095103 1 2095103 (d 2 [2095103,1700460,1700460,1700460,1700460,1700460,1700460,1700460,1700460]) [b8 0,b8 1,b8 2,b8 3,b8 4,b8 5,b8 6,b8 7,b9 0,b9 1,b9 2] (by decide +kernel),problem.fastStep 9 2088959 1 2088959 (d 2 [2088959,1989788,1989788,1989788,1989788,1989788,1989788,1989788,1989788]) [b9 3,b9 4,b9 5,b9 6,b9 7,b10 0,b10 1,b10 2,b10 3,b10 4,b10 5] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16 : Fin 3 → problem.Cert 10 := ![problem.fastStep 9 2064383 1 2064383 (d 2 [2064383,2038627,2038627,2038627,2038627,2038627,2038627,2038627,2038627]) [b10 6,b10 7,b11 0,b11 1,b11 2,b11 3,b11 4,b11 5,b11 6,b11 7,b12 0] (by decide +kernel),problem.fastStep 9 1966079 1 1966079 (d 2 [1966079,1959315,1959315,1959315,1959315,1959315,1959315,1959315,1959315]) [b12 1,b12 2,b12 3,b12 4,b12 5,b12 6,b12 7,b13 0,b13 1,b13 2,b13 3] (by decide +kernel),problem.fastStep 9 1572863 1 1572863 (d 2 [1572863,1572364,1572364,1572364,1572364,1572364,1572364,1572364,1572364]) [b13 4,b13 5,b13 6,b13 7,b14 0,b14 1,b14 2,b14 3,b14 4,b14 5,b14 6] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b17 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b15 0,b15 1,b15 2,b15 3,b15 4,b15 5,b15 6,b15 7,b16 0,b16 1,b16 2] (by decide +kernel)]
def finalCert : problem.Cert 11 := b17 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search10

namespace Middle11Search11
open NormalizedEmbedding
def sourceRows : List Nat := [2040,2020,1018,1525,1773,31,31,31,15,23,27]
def targetRows : List Nat := [493554,493553,1605368,1605364,419311,105439,105407,419199,493299,1677679,1991071,1700460,1698412,1989788,1981596,2038627,2005859,1959315,1828243,1572364,1048076]
def sourceTwinRows : List Nat := [1,2,4,8,16,224,224,224,256,512,1024]
def targetTwinRows : List Nat := [259,259,12,12,144,96,96,144,259,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [7,6,10,9,8,4,3,5,1,0,2]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097148,d 2 [493552,493552,493552,493552,493552,493552,493552,493552,493552]),(2097146,d 2 [1605368,493554,493554,1776,1776,1776,1776,1776,1776]),(2097134,d 2 [419310,493538,493538,394722,394722,394722,394722,394722,394722]),(2097118,d 2 [105438,493522,493522,99282,99282,99282,99282,99282,99282]),(2096638,d 2 [1677678,493042,493042,98658,98658,98658,98658,98658,98658]),(2096126,d 2 [1991070,492530,492530,393618,393618,393618,393618,393618,393618]),(2095102,d 2 [1700460,493554,493554,98912,98912,98912,98912,98912,98912]),(2088958,d 2 [1989788,493554,493554,394384,394384,394384,394384,394384,394384])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 9 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2064382,d 2 [2038626,460786,460786,459618,459618,459618,459618,459618,459618]),(1966078,d 2 [1959314,362482,362482,361874,361874,361874,361874,361874,361874]),(1572862,d 2 [1572364,493554,493554,493056,493056,493056,493056,493056,493056]),(2097146,d 2 [493554,1605368,1605368,1776,1776,1776,1776,1776,1776]),(2097139,d 2 [1605360,1605360,1605360,1605360,1605360,1605360,1605360,1605360,1605360]),(2097131,d 2 [419307,1605352,1605352,25832,25832,25832,25832,25832,25832]),(2097115,d 2 [105435,1605336,1605336,6872,6872,6872,6872,6872,6872]),(2096635,d 2 [1677675,1604856,1604856,1579112,1579112,1579112,1579112,1579112,1579112])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 9 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 9 := ⟨s1 i,h1 i⟩
def s2 : Fin 8 → Nat × List (Nat × Nat) := ![(2096123,d 2 [1991067,1604344,1604344,1597592,1597592,1597592,1597592,1597592,1597592]),(2095099,d 2 [1700456,1603320,1603320,1602152,1602152,1602152,1602152,1602152,1602152]),(2088955,d 2 [1989784,1597176,1597176,1596568,1596568,1596568,1596568,1596568,1596568]),(2064379,d 2 [2038627,1605368,1605368,1579616,1579616,1579616,1579616,1579616,1579616]),(1966075,d 2 [1959315,1605368,1605368,1598608,1598608,1598608,1598608,1598608,1598608]),(1572859,d 2 [1572360,1081080,1081080,1080840,1080840,1080840,1080840,1080840,1080840]),(2095102,d 2 [493554,1700460,1700460,98912,98912,98912,98912,98912,98912]),(2095099,d 2 [1603320,1700456,1700456,1602152,1602152,1602152,1602152,1602152,1602152])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 8) : problem.run 9 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 8) : problem.Cert 9 := ⟨s2 i,h2 i⟩
def s3 : Fin 8 → Nat × List (Nat × Nat) := ![(2095087,d 2 [419311,1700460,1700460,24684,24684,24684,24684,24684,24684]),(2095071,d 2 [103391,1700428,1700428,102988,102988,102988,102988,102988,102988]),(2094591,d 2 [1675631,1699948,1699948,1675372,1675372,1675372,1675372,1675372,1675372]),(2094079,d 2 [1991071,1700460,1700460,1597452,1597452,1597452,1597452,1597452,1597452]),(2091007,d 2 [1696364,1696364,1696364,1696364,1696364,1696364,1696364,1696364,1696364]),(2086911,d 2 [1987740,1692268,1692268,1593356,1593356,1593356,1593356,1593356,1593356]),(2062335,d 2 [2036579,1667692,1667692,1643104,1643104,1643104,1643104,1643104,1643104]),(1964031,d 2 [1959315,1700460,1700460,1695744,1695744,1695744,1695744,1695744,1695744])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 (i : Fin 8) : problem.run 9 (s3 i) = false := by fin_cases i <;> decide +kernel
def b3 (i : Fin 8) : problem.Cert 9 := ⟨s3 i,h3 i⟩
def s4 : Fin 8 → Nat × List (Nat × Nat) := ![(1570815,d 2 [1570316,1176172,1176172,1176076,1176076,1176076,1176076,1176076,1176076]),(2088958,d 2 [493554,1989788,1989788,394384,394384,394384,394384,394384,394384]),(2088955,d 2 [1597176,1989784,1989784,1596568,1596568,1596568,1596568,1596568,1596568]),(2088943,d 2 [411119,1989772,1989772,410764,410764,410764,410764,410764,410764]),(2088927,d 2 [105439,1989788,1989788,6300,6300,6300,6300,6300,6300]),(2088447,d 2 [1677679,1989788,1989788,1579020,1579020,1579020,1579020,1579020,1579020]),(2087935,d 2 [1982879,1988764,1988764,1982620,1982620,1982620,1982620,1982620,1982620]),(2086911,d 2 [1692268,1987740,1987740,1593356,1593356,1593356,1593356,1593356,1593356])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 (i : Fin 8) : problem.run 9 (s4 i) = false := by fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 9 := ⟨s4 i,h4 i⟩
def s5 : Fin 8 → Nat × List (Nat × Nat) := ![(2072575,d 2 [1973404,1973404,1973404,1973404,1973404,1973404,1973404,1973404,1973404]),(2056191,d 2 [2038627,1989788,1989788,1972224,1972224,1972224,1972224,1972224,1972224]),(1957887,d 2 [1951123,1858716,1858716,1852560,1852560,1852560,1852560,1852560,1852560]),(1564671,d 2 [1564172,1465500,1465500,1465356,1465356,1465356,1465356,1465356,1465356]),(1572862,d 2 [493554,1572364,1572364,493056,493056,493056,493056,493056,493056]),(1572859,d 2 [1081080,1572360,1572360,1080840,1080840,1080840,1080840,1080840,1080840]),(1572847,d 2 [419311,1572364,1572364,418828,418828,418828,418828,418828,418828]),(1572831,d 2 [105439,1572364,1572364,104972,104972,104972,104972,104972,104972])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 (i : Fin 8) : problem.run 9 (s5 i) = false := by fin_cases i <;> decide +kernel
def b5 (i : Fin 8) : problem.Cert 9 := ⟨s5 i,h5 i⟩
def s6 : Fin 7 → Nat × List (Nat × Nat) := ![(1572351,d 2 [1153391,1571852,1571852,1153036,1153036,1153036,1153036,1153036,1153036]),(1571839,d 2 [1466783,1571340,1571340,1466380,1466380,1466380,1466380,1466380,1466380]),(1570815,d 2 [1176172,1570316,1570316,1176076,1176076,1176076,1176076,1176076,1176076]),(1564671,d 2 [1465500,1564172,1564172,1465356,1465356,1465356,1465356,1465356,1465356]),(1540095,d 2 [1514339,1539596,1539596,1513984,1513984,1513984,1513984,1513984,1513984]),(1441791,d 2 [1435027,1441292,1441292,1434624,1434624,1434624,1434624,1434624,1434624]),(524287,d 2 [523788,523788,523788,523788,523788,523788,523788,523788,523788])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 (i : Fin 7) : problem.run 9 (s6 i) = false := by fin_cases i <;> decide +kernel
def b6 (i : Fin 7) : problem.Cert 9 := ⟨s6 i,h6 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b7 : Fin 8 → problem.Cert 10 := ![problem.fastStep 9 2097150 1 2097150 (d 2 [2097150,493554,493554,493554,493554,493554,493554,493554,493554]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2] (by decide +kernel),problem.fastStep 9 2097147 1 2097147 (d 2 [2097147,1605368,1605368,1605368,1605368,1605368,1605368,1605368,1605368]) [b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4,b2 5] (by decide +kernel),⟨(2097135,d 1 [2097135,2097135,419311,419311,419311,419311,419311,419311,419311,419311]),by decide +kernel⟩,⟨(2097119,d 1 [2097119,2097119,105439,105439,105439,105439,105439,105439,105439,105439]),by decide +kernel⟩,⟨(2096639,d 1 [2096639,2096639,1677679,1677679,1677679,1677679,1677679,1677679,1677679,1677679]),by decide +kernel⟩,⟨(2096127,d 1 [2096127,2096127,1991071,1991071,1991071,1991071,1991071,1991071,1991071,1991071]),by decide +kernel⟩,problem.fastStep 9 2095103 1 2095103 (d 2 [2095103,1700460,1700460,1700460,1700460,1700460,1700460,1700460,1700460]) [b2 6,b2 7,b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6,b3 7,b4 0] (by decide +kernel),problem.fastStep 9 2088959 1 2088959 (d 2 [2088959,1989788,1989788,1989788,1989788,1989788,1989788,1989788,1989788]) [b4 1,b4 2,b4 3,b4 4,b4 5,b4 6,b4 7,b5 0,b5 1,b5 2,b5 3] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b8 : Fin 3 → problem.Cert 10 := ![⟨(2064383,d 1 [2064383,2064383,2038627,2038627,2038627,2038627,2038627,2038627,2038627,2038627]),by decide +kernel⟩,⟨(1966079,d 1 [1966079,1966079,1959315,1959315,1959315,1959315,1959315,1959315,1959315,1959315]),by decide +kernel⟩,problem.fastStep 9 1572863 1 1572863 (d 2 [1572863,1572364,1572364,1572364,1572364,1572364,1572364,1572364,1572364]) [b5 4,b5 5,b5 6,b5 7,b6 0,b6 1,b6 2,b6 3,b6 4,b6 5,b6 6] (by decide +kernel)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b9 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b7 0,b7 1,b7 2,b7 3,b7 4,b7 5,b7 6,b7 7,b8 0,b8 1,b8 2] (by decide +kernel)]
def finalCert : problem.Cert 11 := b9 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search11

namespace Middle11Search12
open NormalizedEmbedding
def sourceRows : List Nat := [2044,2044,2043,231,231,223,63,63,7,7,7]
def targetRows : List Nat := [2095166,2090801,1997545,2071765,1703307,523079,499628,1605468,130802,1992166,2065370,127485,125437,1596343,1588151,466299,433531,1934959,1803887,1468063,943775]
def sourceTwinRows : List Nat := [3,3,4,24,24,32,192,192,1792,1792,1792]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [8,9,10,5,4,6,3,7,0,1,2]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2097150,2095166,2095166,2095166,2095166,2095166,2095166,2095166,2095166,2095166]),(2097149,d 1 [2097148,2090801,2090801,2090801,2090801,2090801,2090801,2090801,2090801,2090801]),(2097147,d 1 [2097144,1997545,1997545,1997545,1997545,1997545,1997545,1997545,1997545,1997545]),(2097143,d 1 [2097136,2071765,2071765,2071765,2071765,2071765,2071765,2071765,2071765,2071765]),(2097135,d 1 [2097120,1703307,1703307,1703307,1703307,1703307,1703307,1703307,1703307,1703307]),(2097119,d 1 [2097088,523079,523079,523079,523079,523079,523079,523079,523079,523079]),(2097087,d 1 [2097024,499628,499628,499628,499628,499628,499628,499628,499628,499628]),(2097023,d 1 [2096896,1605468,1605468,1605468,1605468,1605468,1605468,1605468,1605468,1605468])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 10 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [2096640,130802,130802,130802,130802,130802,130802,130802,130802,130802]),(2096639,d 1 [2096128,1992166,1992166,1992166,1992166,1992166,1992166,1992166,1992166,1992166]),(2096127,d 1 [2095104,2065370,2065370,2065370,2065370,2065370,2065370,2065370,2065370,2065370]),(2095103,d 1 [2093056,127485,127485,127485,127485,127485,127485,127485,127485,127485]),(2088959,d 1 [2080768,1596343,1596343,1596343,1596343,1596343,1596343,1596343,1596343,1596343]),(2064383,d 1 [2031616,466299,466299,466299,466299,466299,466299,466299,466299,466299]),(1966079,d 1 [1835008,1934959,1934959,1934959,1934959,1934959,1934959,1934959,1934959,1934959]),(1572863,d 1 [1048576,1468063,1468063,1468063,1468063,1468063,1468063,1468063,1468063,1468063])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 10 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 10 := ⟨s1 i,h1 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b2 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7] (by decide +kernel)]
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search12

namespace Middle11Search13
open NormalizedEmbedding
def sourceRows : List Nat := [2044,2044,2043,1015,15,15,15,15,15,15,7]
def targetRows : List Nat := [2095166,2090801,1997545,2071765,1703307,523079,499628,1605468,130802,1992166,2065370,127485,125437,1596343,1588151,466299,433531,1934959,1803887,1468063,943775]
def sourceTwinRows : List Nat := [3,3,4,8,1008,1008,1008,1008,1008,1008,1024]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,6144,6144,24576,24576,98304,98304,393216,393216,1572864,1572864]
def orderImages : List Nat := [9,8,10,7,3,1,0,2,4,5,6]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 1 → Nat × List (Nat × Nat) := ![(2097151,d 0 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 1) : problem.run 11 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 1) : problem.Cert 11 := ⟨s0 i,h0 i⟩
def finalCert : problem.Cert 11 := b0 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search13

namespace Middle11Search14
open NormalizedEmbedding
def sourceRows : List Nat := [2040,2040,2040,615,1991,1871,63,1303,183,63,183]
def targetRows : List Nat := [2096368,319484,606202,255990,1001967,963039,449727,736383,2089534,1965326,1178319,1922775,1879783,1808301,1544027,1472363,1732509,1958393,1760115,1522613,1048321]
def sourceTwinRows : List Nat := [7,7,7,8,16,32,576,128,1280,576,1280]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [10,8,9,3,7,6,4,0,1,5,2]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097148,d 2 [2097148,318704,318704,318704,318704,318704,318704,318704,318704]),(2097146,d 2 [2097144,605424,605424,605424,605424,605424,605424,605424,605424]),(2097142,d 2 [2097136,255216,255216,255216,255216,255216,255216,255216,255216]),(2097134,d 2 [2097120,1001696,1001696,1001696,1001696,1001696,1001696,1001696,1001696]),(2097118,d 2 [2097088,962768,962768,962768,962768,962768,962768,962768,962768]),(2097086,d 2 [2097024,449712,449712,449712,449712,449712,449712,449712,449712]),(2097022,d 2 [2096896,736368,736368,736368,736368,736368,736368,736368,736368]),(2096894,d 2 [2096640,2089008,2089008,2089008,2089008,2089008,2089008,2089008,2089008])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 9 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096638,d 2 [2096128,1965056,1965056,1965056,1965056,1965056,1965056,1965056,1965056]),(2096126,d 2 [2095104,1177792,1177792,1177792,1177792,1177792,1177792,1177792,1177792]),(2095102,d 2 [2093056,1922256,1922256,1922256,1922256,1922256,1922256,1922256,1922256]),(2093054,d 2 [2088960,1879264,1879264,1879264,1879264,1879264,1879264,1879264,1879264]),(2088958,d 2 [2080768,1807520,1807520,1807520,1807520,1807520,1807520,1807520,1807520]),(2080766,d 2 [2064384,1543248,1543248,1543248,1543248,1543248,1543248,1543248,1543248]),(2064382,d 2 [2031616,1471584,1471584,1471584,1471584,1471584,1471584,1471584,1471584]),(2031614,d 2 [1966080,1731728,1731728,1731728,1731728,1731728,1731728,1731728,1731728])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 9 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 9 := ⟨s1 i,h1 i⟩
def s2 : Fin 4 → Nat × List (Nat × Nat) := ![(1966078,d 2 [1835008,1958128,1958128,1958128,1958128,1958128,1958128,1958128,1958128]),(1835006,d 2 [1572864,1759344,1759344,1759344,1759344,1759344,1759344,1759344,1759344]),(1572862,d 2 [1048576,1521840,1521840,1521840,1521840,1521840,1521840,1521840,1521840]),(1048574,d 2 [0,1047552,1047552,1047552,1047552,1047552,1047552,1047552,1047552])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 4) : problem.run 9 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 4) : problem.Cert 9 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 8 → problem.Cert 10 := ![problem.fastStep 9 2097150 1 2097150 (d 2 [2097150,2096368,2096368,2096368,2096368,2096368,2096368,2096368,2096368]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3] (by decide +kernel),⟨(2097149,d 1 [2097148,2097148,319484,319484,319484,319484,319484,319484,319484,319484]),by decide +kernel⟩,⟨(2097147,d 1 [2097144,2097144,606202,606202,606202,606202,606202,606202,606202,606202]),by decide +kernel⟩,⟨(2097143,d 1 [2097136,2097136,255990,255990,255990,255990,255990,255990,255990,255990]),by decide +kernel⟩,⟨(2097135,d 1 [2097120,2097120,1001967,1001967,1001967,1001967,1001967,1001967,1001967,1001967]),by decide +kernel⟩,⟨(2097119,d 1 [2097088,2097088,963039,963039,963039,963039,963039,963039,963039,963039]),by decide +kernel⟩,⟨(2097087,d 1 [2097024,2097024,449727,449727,449727,449727,449727,449727,449727,449727]),by decide +kernel⟩,⟨(2097023,d 1 [2096896,2096896,736383,736383,736383,736383,736383,736383,736383,736383]),by decide +kernel⟩]
def s4 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [2096640,2096640,2089534,2089534,2089534,2089534,2089534,2089534,2089534,2089534]),(2096639,d 1 [2096128,2096128,1965326,1965326,1965326,1965326,1965326,1965326,1965326,1965326]),(2096127,d 1 [2095104,2095104,1178319,1178319,1178319,1178319,1178319,1178319,1178319,1178319]),(2095103,d 1 [2093056,2093056,1922775,1922775,1922775,1922775,1922775,1922775,1922775,1922775]),(2093055,d 1 [2088960,2088960,1879783,1879783,1879783,1879783,1879783,1879783,1879783,1879783]),(2088959,d 1 [2080768,2080768,1808301,1808301,1808301,1808301,1808301,1808301,1808301,1808301]),(2080767,d 1 [2064384,2064384,1544027,1544027,1544027,1544027,1544027,1544027,1544027,1544027]),(2064383,d 1 [2031616,2031616,1472363,1472363,1472363,1472363,1472363,1472363,1472363,1472363])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 (i : Fin 8) : problem.run 10 (s4 i) = false := by fin_cases i <;> decide +kernel
def b4 (i : Fin 8) : problem.Cert 10 := ⟨s4 i,h4 i⟩
def s5 : Fin 5 → Nat × List (Nat × Nat) := ![(2031615,d 1 [1966080,1966080,1732509,1732509,1732509,1732509,1732509,1732509,1732509,1732509]),(1966079,d 1 [1835008,1835008,1958393,1958393,1958393,1958393,1958393,1958393,1958393,1958393]),(1835007,d 1 [1572864,1572864,1760115,1760115,1760115,1760115,1760115,1760115,1760115,1760115]),(1572863,d 1 [1048576,1048576,1522613,1522613,1522613,1522613,1522613,1522613,1522613,1522613]),(1048575,d 1 [0,0,1048321,1048321,1048321,1048321,1048321,1048321,1048321,1048321])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 (i : Fin 5) : problem.run 10 (s5 i) = false := by fin_cases i <;> decide +kernel
def b5 (i : Fin 5) : problem.Cert 10 := ⟨s5 i,h5 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b6 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b3 0,b3 1,b3 2,b3 3,b3 4,b3 5,b3 6,b3 7,b4 0,b4 1,b4 2,b4 3,b4 4,b4 5,b4 6,b4 7,b5 0,b5 1,b5 2,b5 3,b5 4] (by decide +kernel)]
def finalCert : problem.Cert 11 := b6 0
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search14

namespace Middle11Search15
open NormalizedEmbedding
def sourceRows : List Nat := [998,1017,1017,998,998,31,31,31,31,31]
def targetRows : List Nat := [1474458,851765,1703530,1309909,522667,1045334,2090668,2084185,2071219,2045287,1993423,1889695,1682239,1267327,437503,875006,1750012,1402873,708595,1417190,737229]
def sourceTwinRows : List Nat := [25,6,6,25,25,992,992,992,992,992]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [5,9,8,6,7,0,1,2,3,4]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [1474458,1474458,2097150,2097150,1474458,1474458,1474458,1474458,1474458]),(2097149,d 1 [851765,851765,2097148,2097148,851765,851765,851765,851765,851765]),(2097147,d 1 [1703530,1703530,2097144,2097144,1703530,1703530,1703530,1703530,1703530]),(2097143,d 1 [1309909,1309909,2097136,2097136,1309909,1309909,1309909,1309909,1309909]),(2097135,d 1 [522667,522667,2097120,2097120,522667,522667,522667,522667,522667]),(2097119,d 1 [1045334,1045334,2097088,2097088,1045334,1045334,1045334,1045334,1045334]),(2097087,d 1 [2090668,2090668,2097024,2097024,2090668,2090668,2090668,2090668,2090668]),(2097023,d 1 [2084185,2084185,2096896,2096896,2084185,2084185,2084185,2084185,2084185])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 9 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 9 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [2071219,2071219,2096640,2096640,2071219,2071219,2071219,2071219,2071219]),(2096639,d 1 [2045287,2045287,2096128,2096128,2045287,2045287,2045287,2045287,2045287]),(2096127,d 1 [1993423,1993423,2095104,2095104,1993423,1993423,1993423,1993423,1993423]),(2095103,d 1 [1889695,1889695,2093056,2093056,1889695,1889695,1889695,1889695,1889695]),(2093055,d 1 [1682239,1682239,2088960,2088960,1682239,1682239,1682239,1682239,1682239]),(2088959,d 1 [1267327,1267327,2080768,2080768,1267327,1267327,1267327,1267327,1267327]),(2080767,d 1 [437503,437503,2064384,2064384,437503,437503,437503,437503,437503]),(2064383,d 1 [875006,875006,2031616,2031616,875006,875006,875006,875006,875006])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 9 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 9 := ⟨s1 i,h1 i⟩
def s2 : Fin 5 → Nat × List (Nat × Nat) := ![(2031615,d 1 [1750012,1750012,1966080,1966080,1750012,1750012,1750012,1750012,1750012]),(1966079,d 1 [1402873,1402873,1835008,1835008,1402873,1402873,1402873,1402873,1402873]),(1835007,d 1 [708595,708595,1572864,1572864,708595,708595,708595,708595,708595]),(1572863,d 1 [1417190,1417190,1048576,1048576,1417190,1417190,1417190,1417190,1417190]),(1048575,d 1 [737229,737229,0,0,737229,737229,737229,737229,737229])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 5) : problem.run 9 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 5) : problem.Cert 9 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 10 := ![problem.fastStep 9 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4] (by decide +kernel)]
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 10 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 10 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 10 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 10
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 10
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 10).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search15

namespace Middle11Search16
open NormalizedEmbedding
def sourceRows : List Nat := [2032,2032,2032,2032,15,15,15,15,15,15,15]
def targetRows : List Nat := [1581054,1686365,1784683,1732023,1890027,1986013,1939127,1563769,781871,914775,975865,1536431,1551063,1040142,1028024,1013714,1506246,1441196,1310448,59263,465151]
def sourceTwinRows : List Nat := [15,15,15,15,2032,2032,2032,2032,2032,2032,2032]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [0,1,2,3,4,5,6,7,8,9,10]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2097150,2097150,2097150,1581054,1581054,1581054,1581054,1581054,1581054,1581054]),(2097149,d 1 [2097148,2097148,2097148,1686365,1686365,1686365,1686365,1686365,1686365,1686365]),(2097147,d 1 [2097144,2097144,2097144,1784683,1784683,1784683,1784683,1784683,1784683,1784683]),(2097143,d 1 [2097136,2097136,2097136,1732023,1732023,1732023,1732023,1732023,1732023,1732023]),(2097135,d 1 [2097120,2097120,2097120,1890027,1890027,1890027,1890027,1890027,1890027,1890027]),(2097119,d 1 [2097088,2097088,2097088,1986013,1986013,1986013,1986013,1986013,1986013,1986013]),(2097087,d 1 [2097024,2097024,2097024,1939127,1939127,1939127,1939127,1939127,1939127,1939127]),(2097023,d 1 [2096896,2096896,2096896,1563769,1563769,1563769,1563769,1563769,1563769,1563769])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 10 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [2096640,2096640,2096640,781871,781871,781871,781871,781871,781871,781871]),(2096639,d 1 [2096128,2096128,2096128,914775,914775,914775,914775,914775,914775,914775]),(2096127,d 1 [2095104,2095104,2095104,975865,975865,975865,975865,975865,975865,975865]),(2095103,d 1 [2093056,2093056,2093056,1536431,1536431,1536431,1536431,1536431,1536431,1536431]),(2093055,d 1 [2088960,2088960,2088960,1551063,1551063,1551063,1551063,1551063,1551063,1551063]),(2088959,d 1 [2080768,2080768,2080768,1040142,1040142,1040142,1040142,1040142,1040142,1040142]),(2080767,d 1 [2064384,2064384,2064384,1028024,1028024,1028024,1028024,1028024,1028024,1028024]),(2064383,d 1 [2031616,2031616,2031616,1013714,1013714,1013714,1013714,1013714,1013714,1013714])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 10 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 10 := ⟨s1 i,h1 i⟩
def s2 : Fin 5 → Nat × List (Nat × Nat) := ![(2031615,d 1 [1966080,1966080,1966080,1506246,1506246,1506246,1506246,1506246,1506246,1506246]),(1966079,d 1 [1835008,1835008,1835008,1441196,1441196,1441196,1441196,1441196,1441196,1441196]),(1835007,d 1 [1572864,1572864,1572864,1310448,1310448,1310448,1310448,1310448,1310448,1310448]),(1572863,d 1 [1048576,1048576,1048576,59263,59263,59263,59263,59263,59263,59263]),(1048575,d 1 [0,0,0,465151,465151,465151,465151,465151,465151,465151])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 5) : problem.run 10 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 5) : problem.Cert 10 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4] (by decide +kernel)]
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search16

namespace Middle11Search17
open NormalizedEmbedding
def sourceRows : List Nat := [2016,2016,2016,2016,2016,31,31,31,31,31,31]
def targetRows : List Nat := [1474458,851765,1703530,1309909,522667,1045334,2090668,2084185,2071219,2045287,1993423,1889695,1682239,1267327,437503,875006,1750012,1402873,708595,1417190,737229]
def sourceTwinRows : List Nat := [31,31,31,31,31,2016,2016,2016,2016,2016,2016]
def targetTwinRows : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def orderImages : List Nat := [0,1,2,3,4,5,6,7,8,9,10]
def source (v : Nat) : Nat := sourceRows.getD v 0
def targetLiteralRow (v : Nat) : Nat := targetRows.getD v 0
def twins (u v : Nat) : Bool := (sourceTwinRows.getD u 0).testBit v
def targetTwins (v : Nat) : Nat := targetTwinRows.getD v 0
def orderImage (v : Nat) : Nat := orderImages.getD v 0
def problem : Problem := ⟨source,targetLiteralRow,twins,targetTwins,21⟩
def d : Nat → List Nat → List (Nat × Nat)
  | _,[] => []
  | v,a::rest => (v,a)::d (v+1) rest
def s0 : Fin 8 → Nat × List (Nat × Nat) := ![(2097150,d 1 [2097150,2097150,2097150,2097150,1474458,1474458,1474458,1474458,1474458,1474458]),(2097149,d 1 [2097148,2097148,2097148,2097148,851765,851765,851765,851765,851765,851765]),(2097147,d 1 [2097144,2097144,2097144,2097144,1703530,1703530,1703530,1703530,1703530,1703530]),(2097143,d 1 [2097136,2097136,2097136,2097136,1309909,1309909,1309909,1309909,1309909,1309909]),(2097135,d 1 [2097120,2097120,2097120,2097120,522667,522667,522667,522667,522667,522667]),(2097119,d 1 [2097088,2097088,2097088,2097088,1045334,1045334,1045334,1045334,1045334,1045334]),(2097087,d 1 [2097024,2097024,2097024,2097024,2090668,2090668,2090668,2090668,2090668,2090668]),(2097023,d 1 [2096896,2096896,2096896,2096896,2084185,2084185,2084185,2084185,2084185,2084185])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 (i : Fin 8) : problem.run 10 (s0 i) = false := by fin_cases i <;> decide +kernel
def b0 (i : Fin 8) : problem.Cert 10 := ⟨s0 i,h0 i⟩
def s1 : Fin 8 → Nat × List (Nat × Nat) := ![(2096895,d 1 [2096640,2096640,2096640,2096640,2071219,2071219,2071219,2071219,2071219,2071219]),(2096639,d 1 [2096128,2096128,2096128,2096128,2045287,2045287,2045287,2045287,2045287,2045287]),(2096127,d 1 [2095104,2095104,2095104,2095104,1993423,1993423,1993423,1993423,1993423,1993423]),(2095103,d 1 [2093056,2093056,2093056,2093056,1889695,1889695,1889695,1889695,1889695,1889695]),(2093055,d 1 [2088960,2088960,2088960,2088960,1682239,1682239,1682239,1682239,1682239,1682239]),(2088959,d 1 [2080768,2080768,2080768,2080768,1267327,1267327,1267327,1267327,1267327,1267327]),(2080767,d 1 [2064384,2064384,2064384,2064384,437503,437503,437503,437503,437503,437503]),(2064383,d 1 [2031616,2031616,2031616,2031616,875006,875006,875006,875006,875006,875006])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 (i : Fin 8) : problem.run 10 (s1 i) = false := by fin_cases i <;> decide +kernel
def b1 (i : Fin 8) : problem.Cert 10 := ⟨s1 i,h1 i⟩
def s2 : Fin 5 → Nat × List (Nat × Nat) := ![(2031615,d 1 [1966080,1966080,1966080,1966080,1750012,1750012,1750012,1750012,1750012,1750012]),(1966079,d 1 [1835008,1835008,1835008,1835008,1402873,1402873,1402873,1402873,1402873,1402873]),(1835007,d 1 [1572864,1572864,1572864,1572864,708595,708595,708595,708595,708595,708595]),(1572863,d 1 [1048576,1048576,1048576,1048576,1417190,1417190,1417190,1417190,1417190,1417190]),(1048575,d 1 [0,0,0,0,737229,737229,737229,737229,737229,737229])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 (i : Fin 5) : problem.run 10 (s2 i) = false := by fin_cases i <;> decide +kernel
def b2 (i : Fin 5) : problem.Cert 10 := ⟨s2 i,h2 i⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b3 : Fin 1 → problem.Cert 11 := ![problem.fastStep 10 2097151 0 2097151 (d 1 [2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151,2097151]) [b0 0,b0 1,b0 2,b0 3,b0 4,b0 5,b0 6,b0 7,b1 0,b1 1,b1 2,b1 3,b1 4,b1 5,b1 6,b1 7,b2 0,b2 1,b2 2,b2 3,b2 4] (by decide +kernel)]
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
theorem target_swaps_checked : ∀ i j : Fin 21,
    ((targetTwins i.val).testBit j.val = true ∨ (targetTwins j.val).testBit i.val = true) →
    ∀ x,x ≠ i → x ≠ j →
      (targetLiteralRow i.val).testBit x.val = (targetLiteralRow j.val).testBit x.val := by
  decide +kernel

theorem reject (H : SimpleGraph (Fin 21))
    (hh : ∀ u v : Fin 21,H.Adj u v ↔ (targetLiteralRow u.val).testBit v.val = true) :
    ¬ ∃ f : Fin 11 ↪ Fin 21,∀ u v,
      (ContainmentCertificate.rowGraph 11 source).Adj u v → H.Adj (f u) (f v) := by
  apply NormalizedEmbedding.bitSearch_false_no_embedding
    (ContainmentCertificate.rowGraph 11 source) H source targetLiteralRow twins targetTwins
    source_row_iff hh
    (swaps_of_rows _ source source_row_iff _ source_swaps_checked)
    (swaps_of_rows H targetLiteralRow hh _ target_swaps_checked) 11
  have h := finalCert.property
  change bitSearch source targetLiteralRow twins targetTwins 21 11
    finalCert.val.1 finalCert.val.2 = false at h
  have he : finalCert.val = (2^21-1,(List.range 11).map fun v => (v,2^21-1)) := by
    decide +kernel
  rw [he] at h
  exact h
end Middle11Search17

namespace Middle11Search0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 0).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 0) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 0).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 0)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 9 source) (Order11MiddleLeaves.patternGraph 0)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 0))
  · exact ContainmentCertificate.contained_of_check (n := 9) source
      (Order11MiddleLeaves.patternRow 0) orderImage (Order11MiddleLeaves.patternGraph 0)
      (Order11MiddleLeaves.pattern_adj_iff 0 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 0))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search0

namespace Middle11Search1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 1).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 1) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 1).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 1)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 9 source) (Order11MiddleLeaves.patternGraph 1)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 1))
  · exact ContainmentCertificate.contained_of_check (n := 9) source
      (Order11MiddleLeaves.patternRow 1) orderImage (Order11MiddleLeaves.patternGraph 1)
      (Order11MiddleLeaves.pattern_adj_iff 1 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 1))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search1

namespace Middle11Search2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 2).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 2) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 2).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 2)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 10 source) (Order11MiddleLeaves.patternGraph 2)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 2))
  · exact ContainmentCertificate.contained_of_check (n := 10) source
      (Order11MiddleLeaves.patternRow 2) orderImage (Order11MiddleLeaves.patternGraph 2)
      (Order11MiddleLeaves.pattern_adj_iff 2 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 2))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search2

namespace Middle11Search3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 3).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 3) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 3).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 3)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 10 source) (Order11MiddleLeaves.patternGraph 3)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 3))
  · exact ContainmentCertificate.contained_of_check (n := 10) source
      (Order11MiddleLeaves.patternRow 3) orderImage (Order11MiddleLeaves.patternGraph 3)
      (Order11MiddleLeaves.pattern_adj_iff 3 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 3))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search3

namespace Middle11Search4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 4).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 4) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 4).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 4)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 10 source) (Order11MiddleLeaves.patternGraph 4)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 4))
  · exact ContainmentCertificate.contained_of_check (n := 10) source
      (Order11MiddleLeaves.patternRow 4) orderImage (Order11MiddleLeaves.patternGraph 4)
      (Order11MiddleLeaves.pattern_adj_iff 4 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 4))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search4

namespace Middle11Search5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 5).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 5) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 5).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 5)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 5)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 5))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 5) orderImage (Order11MiddleLeaves.patternGraph 5)
      (Order11MiddleLeaves.pattern_adj_iff 5 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 5))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search5

namespace Middle11Search6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 6).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 6) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 6).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 6)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 10 source) (Order11MiddleLeaves.patternGraph 6)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 6))
  · exact ContainmentCertificate.contained_of_check (n := 10) source
      (Order11MiddleLeaves.patternRow 6) orderImage (Order11MiddleLeaves.patternGraph 6)
      (Order11MiddleLeaves.pattern_adj_iff 6 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 6))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search6

namespace Middle11Search7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 7).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 7) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 7).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 7)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 7)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 7))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 7) orderImage (Order11MiddleLeaves.patternGraph 7)
      (Order11MiddleLeaves.pattern_adj_iff 7 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 7))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search7

namespace Middle11Search8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 8).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 8) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 8).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 8)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 8)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 8))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 8) orderImage (Order11MiddleLeaves.patternGraph 8)
      (Order11MiddleLeaves.pattern_adj_iff 8 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 8))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search8

namespace Middle11Search9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 9).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 9) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 9).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 9)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 9)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 9))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 9) orderImage (Order11MiddleLeaves.patternGraph 9)
      (Order11MiddleLeaves.pattern_adj_iff 9 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 9))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search9

namespace Middle11Search10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 10).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 10) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 10).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 10)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 10)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 10))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 10) orderImage (Order11MiddleLeaves.patternGraph 10)
      (Order11MiddleLeaves.pattern_adj_iff 10 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 10))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search10

namespace Middle11Search11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 11).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 11) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 11).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 11)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 11)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 11))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 11) orderImage (Order11MiddleLeaves.patternGraph 11)
      (Order11MiddleLeaves.pattern_adj_iff 11 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 11))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search11

namespace Middle11Search12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 12).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 12) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 12).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 12)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 12)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 12))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 12) orderImage (Order11MiddleLeaves.patternGraph 12)
      (Order11MiddleLeaves.pattern_adj_iff 12 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 12))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search12

namespace Middle11Search13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 13).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 13) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 13).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 13)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 13)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 13))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 13) orderImage (Order11MiddleLeaves.patternGraph 13)
      (Order11MiddleLeaves.pattern_adj_iff 13 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 13))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search13

namespace Middle11Search14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 14).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 14) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 14).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 14)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 14)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 14))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 14) orderImage (Order11MiddleLeaves.patternGraph 14)
      (Order11MiddleLeaves.pattern_adj_iff 14 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 14))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search14

namespace Middle11Search15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 15).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 15) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 15).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 15)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 10 source) (Order11MiddleLeaves.patternGraph 15)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 15))
  · exact ContainmentCertificate.contained_of_check (n := 10) source
      (Order11MiddleLeaves.patternRow 15) orderImage (Order11MiddleLeaves.patternGraph 15)
      (Order11MiddleLeaves.pattern_adj_iff 15 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 15))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search15

namespace Middle11Search16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 16).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 16) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 16).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 16)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 16)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 16))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 16) orderImage (Order11MiddleLeaves.patternGraph 16)
      (Order11MiddleLeaves.pattern_adj_iff 16 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 16))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search16

namespace Middle11Search17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem target_rows_match : ∀ u : Fin 21, targetLiteralRow u.val =
    Order11MiddleLeaves.targetRow (Order11MiddleLeaves.targetId 17).val u.val := by decide +kernel

theorem original_reject : ¬ ∃ f : Fin (Order11MiddleLeaves.patternSize 17) ↪ Fin 21,
    ∀ u v, (Order11MiddleLeaves.patternGraph 17).Adj u v →
      (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 17)).Adj (f u) (f v) := by
  apply ContainmentCertificate.no_embedding_of_contained
    (ContainmentCertificate.rowGraph 11 source) (Order11MiddleLeaves.patternGraph 17)
    (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 17))
  · exact ContainmentCertificate.contained_of_check (n := 11) source
      (Order11MiddleLeaves.patternRow 17) orderImage (Order11MiddleLeaves.patternGraph 17)
      (Order11MiddleLeaves.pattern_adj_iff 17 (by decide)) (by decide +kernel)
  · apply reject (Order11MiddleLeaves.targets (Order11MiddleLeaves.targetId 17))
    intro u v
    rw [Order11MiddleLeaves.target_adj_iff,target_rows_match u]
end Middle11Search17


namespace Order11MiddleLeaves
theorem all_patterns (p : Nat) (hp : p < 18) : PatternRejected p := by
  interval_cases p
  · exact Middle11Search0.original_reject
  · exact Middle11Search1.original_reject
  · exact Middle11Search2.original_reject
  · exact Middle11Search3.original_reject
  · exact Middle11Search4.original_reject
  · exact Middle11Search5.original_reject
  · exact Middle11Search6.original_reject
  · exact Middle11Search7.original_reject
  · exact Middle11Search8.original_reject
  · exact Middle11Search9.original_reject
  · exact Middle11Search10.original_reject
  · exact Middle11Search11.original_reject
  · exact Middle11Search12.original_reject
  · exact Middle11Search13.original_reject
  · exact Middle11Search14.original_reject
  · exact Middle11Search15.original_reject
  · exact Middle11Search16.original_reject
  · exact Middle11Search17.original_reject
end Order11MiddleLeaves

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  Problem14.H3.middle11_exact_from_patterns Order11MiddleLeaves.all_patterns
