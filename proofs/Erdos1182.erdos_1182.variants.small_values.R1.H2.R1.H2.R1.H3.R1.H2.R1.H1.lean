import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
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
def allocationCheck11 : AllocationCheck 11 42 (capacities 1) (allocationLists 1) := by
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



namespace Order11LowOrbit.A01415
open ListEncodedOrbit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeCount : Nat := 42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def depth : Nat := 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorCount : Nat := 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgePairs : Array (Nat × Nat) := #[(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(1,9),(1,10),(2,3),(2,4),(2,6),(2,7),(2,8),(2,9),(2,10),(3,4),(3,6),(3,7),(3,8),(3,9),(3,10),(4,6),(4,7),(4,8),(4,9),(4,10),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10),(9,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairs (i : Nat) : Nat × Nat := edgePairs[i]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vertexWords : Array Nat := #[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeIndices : Array Nat := #[0x510308102aaaaaaa,0xd30b289a881c6aaa,0x144d2450a8f3aa1aa,0x1a6585d6a95a8e1ea,0x1f79d71baaa54f22a,0x2aaaaaaaaaaaaaa80,0x238a182aa9b590241,0x26964aa0a9c5d1282,0x289ea921a9d6122c3,0x29aa7962a9e653304,0x2aa689a3a9f694345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values (g v : Nat) : Nat := (vertexWords[g]!).shiftRight (4*v) % 16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeActionWords : Array Nat := #[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def actions (g i : Nat) : Nat := (edgeActionWords[g]!).shiftRight (6*i) % 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layerData : Array (Array (List Nat)) := #[#[[]]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count (k : Nat) : Nat := (layerData[k]!).size
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layer (k j : Nat) : List Nat := (layerData[k]!)[j]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeData : Array (Array Nat) := #[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeWidths : Array Nat := #[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness (k r e : Nat) : List Nat × Nat :=
  let word := ((routeData[k]!)[r]!).shiftRight (routeWidths[k]!*e) % (2^(routeWidths[k]!))
  ([word % 2, word.shiftRight 1 % 2,
    word.shiftRight 2 % 2], word.shiftRight 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentChecker (k r : Nat) : Bool :=
  checkParent edgeCount generatorCount actions (layer k r) (count (k+1))
    (layer (k+1)) (witness k r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorChecker (g : Nat) : Bool :=
  NumericPermutations.check 11 (values g) &&
    NumericPermutations.checkAction edgeCount pairs (values g) (actions g)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseEdges : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (List.range edgeCount)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def representative (k j : Nat) : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (layer k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def graph (k j : Nat) : SimpleGraph (Fin 11) := NumericPermutations.remainingGraph baseEdges (representative k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseRows : Array Nat := #[2016,2012,2010,2006,1998,1,1951,1887,1759,1503,991]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sourceRows (k j u : Nat) : Nat := DeletionRows.remaining 11 (fun v => baseRows[v]!) (DeletionRows.row pairs (layer k j)) u



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGenerators : (List.range 0).all (generatorChecker) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedEdges : NumericPermutations.checkEdgeBounds 11 edgeCount pairs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedGenerators : NumericPermutations.checkGenerators 11 edgeCount generatorCount pairs values actions = true :=
  Bool.and_eq_true_iff.mpr ⟨checkedEdges, allGenerators⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedCoverage : checkCoverage edgeCount generatorCount depth actions count layer witness = true  := by decide +kernel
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
end Order11LowOrbit.A01415


namespace Order11LowOrbit.A02504
open ListEncodedOrbit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeCount : Nat := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def depth : Nat := 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorCount : Nat := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgePairs : Array (Nat × Nat) := #[(0,1),(0,7),(0,8),(0,9),(0,10),(1,7),(1,8),(1,9),(1,10),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10),(9,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairs (i : Nat) : Nat × Nat := edgePairs[i]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vertexWords : Array Nat := #[8424684532240,9322601132560,9523927724560,0x987a6543210,0xa7986543210,0xa8796542310,0xa8796543201,0xa8976543210,0xa9786532410,0xa9786542310,0xa9786543201,0xa9786543210,0xa9874326510,0xa9874653210,0xa9875463210,0xa9876325410,0xa9876453210,0xa9876524310,0xa9876532410,0xa9876534210,0xa9876542310,0xa9876543201,0xa9876543210,0xa9876543210,0xa9876543201,0xa9876543201,0xa9876543210,0xa9876543210,0xa9876542310,0xa9876523410,0xa9876243510,0xa9872543610,0xa9876542310,0xa9876543210,0xa9876534210,0xa9876345210,0xa9873546210,0xa9876523410,0xa9876534210,0xa9876543210,0xa9876453210,0xa9874563210,0xa9876243510,0xa9876345210,0xa9876453210,0xa9876543210,0xa9875643210,0xa9872543610,0xa9873546210,0xa9874563210,0xa9875643210,0xa9876543210,0xa9876543210,0xa9786543210,0xa7896543210,8352206959120,0xa9786543210,0xa9876543210,0xa8976543210,9459503215120,0xa7896543210,0xa8976543210,0xa9876543210,0x9a876543210,8352206959120,9459503215120,0x9a876543210,0xa9876543210]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeIndices : Array Nat := #[0x40c206db6db6d02d,0x81c616db6db6db40,0x103ce34c2ca26db6d,0x17595513491b49b6d,0x1d71b69962d44ab6d,0x228607deb5848bb6d,0x269648ed7994ccb6d,0x29a27b637da50d141,0x2baad9e481b54e182,0x2cb6aa2585c58f1c3,0x2db2ba6689d5d0204]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values (g v : Nat) : Nat := (vertexWords[g]!).shiftRight (4*v) % 16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeActionWords : Array Nat := #[0x29a2c9ebaa39a591f8a181e69d71b6585175954d244d40f38c2ca245207181103080,0x27ae9aa8b248e69607e285e6da75c6585545d64d244e3503cc2ca2461481c20440c0,0x2baac9e9a249a58e08a17de6dd71a6585575944d244e40f34c2ca246207142103040,0x2aa27b2ba659239a181f89e71b69d6585955174d244f38d40c2ca247185203081100,0x29b28ae7aa68e59227e181e75a71b6585d45954d245034f38c2ca248147184043080,0x2ba67b2aa2692396281f85e75b69c65840e34f30b2975545934912481851c40810c0,0x2ba67b2aa2692396281f85e75b69c6585d55164d245038d3cc2ca2440810c81851c0,0x2bb2aa67a269258e28217de75b71a6585d55944d245038f34c2ca248187144083040,0x2ca68aea9e696392285f81e5d65154d240f34e30b25d71a6d96112881c51840c1080,0x2ca68aea9e696392285f81e75c69b65840f34e30b2975945534912481c51840c1080,0x2ca68aea9e696392285f81e75c69b6585d65154d24503cd38c2ca2440c10881c5180,0x2ca68aea9e696392285f81e75c69b6585d65154d24503cd38c2ca2481c51840c1080,0x2caeaa689dd71b69759551140f38d2899a59236533228607d848b7881c61440c2040,0x2caeaa689dd71b6a69648d98a181f61e5d65544534903ce34a30b2481c61440c2040,0x2caeaa689e28607dd71b6989a59237995d65544914d03ce34b28c2481c61440c2040,0x2caeaa689e69648d759551340f38d3098a181f7922dd71b69944a6081c61440c2040,0x2caeaa689e69648dd71b6998a181f7985d65544d14903ce34c28b2481c61440c2040,0x2caeaa689e69648e28607de40f38d30b75c6da6582975955134894481c61440c2040,0x2caeaa689e69648e28607de5d65544d240f38d30b25d71b6996112881c61440c2040,0x2caeaa689e69648e28607de5d65544d275c6da6584503ce34c2c92881c61440c2040,0x2caeaa689e69648e28607de75c6da65840f38d30b2975955134912481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2440c20481c6140,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2440c20481c6140,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2440c20481c6140,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da65840f38d30b2975955134912481c61440c2040,0x2caeaa689e69648e28607de40f38d30b5d65544d225d71b69960a4481c61440c2040,0x2caeaa689e69648d03ce34c75c6da64a5d65544c94628607de2d84881c61440c2040,0x2caeaa689d03ce3628607cb75c6da2985d65542524669648cc7994c81c61440c2040,0x2caeaa689e69648e28607de75c6da65840f38d30b2975955134912481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de5d65544d275c6da6584503ce34c2c92881c61440c2040,0x2caeaa689e69648d759551375c6da6518a181f7926103ce34c24a2c81c61440c2040,0x2caeaa689d75955228607d275c6da4589a59234de6503ce3492ca3081c61440c2040,0x2caeaa689e69648e28607de40f38d30b5d65544d225d71b69960a4481c61440c2040,0x2caeaa689e69648e28607de5d65544d275c6da6584503ce34c2c92881c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648dd71b6998a181f7985d65544d14903ce34c28b2481c61440c2040,0x2caeaa689dd71b6a28607d89a592365e5d65544524d03ce34a2cc2481c61440c2040,0x2caeaa689e69648d03ce34c75c6da64a5d65544c94628607de2d84881c61440c2040,0x2caeaa689e69648d759551375c6da6518a181f7926103ce34c24a2c81c61440c2040,0x2caeaa689e69648dd71b6998a181f7985d65544d14903ce34c28b2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e28607e69648de75c6da6195d65544934503ce34b30a2481c61440c2040,0x2caeaa689d03ce3628607cb75c6da2985d65542524669648cc7994c81c61440c2040,0x2caeaa689d75955228607d275c6da4589a59234de6503ce3492ca3081c61440c2040,0x2caeaa689dd71b6a28607d89a592365e5d65544524d03ce34a2cc2481c61440c2040,0x2caeaa689e28607e69648de75c6da6195d65544934503ce34b30a2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2ca68aea9e696392285f81e75c69b6585d65154d24503cd38c2ca2481c51840c1080,0x29ae7b28aa68e49627e085e75a6dc6585d45564d245034e3cc2ca2481461c40420c0,0x289eaa6cae396499f86089e69c6dd6585165574d244d3ce40c2ca2451c62010c2100,0x2ca68aea9e696392285f81e75c69b6585d65154d24503cd38c2ca2481c51840c1080,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2bb2aa67a269258e28217de75b71a6585d55944d245038f34c2ca248187144083040,0x2aaec9e8a649668e08627de6dc75a6585565d44d244e3d034c2ca2461c81420c4040,0x29ae7b28aa68e49627e085e75a6dc6585d45564d245034e3cc2ca2481461c40420c0,0x2bb2aa67a269258e28217de75b71a6585d55944d245038f34c2ca248187144083040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caaba299e59a48e18a07de71d6da6585975544d244f40e34c2ca247206143102040,0x289eaa6cae396499f86089e69c6dd6585165574d244d3ce40c2ca2451c62010c2100,0x2aaec9e8a649668e08627de6dc75a6585565d44d244e3d034c2ca2461c81420c4040,0x2caaba299e59a48e18a07de71d6da6585975544d244f40e34c2ca247206143102040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def actions (g i : Nat) : Nat := (edgeActionWords[g]!).shiftRight (6*i) % 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layerData : Array (Array (List Nat)) := #[#[[]],#[[0],[1],[9],[13],[39]],#[[1,0],[2,1],[5,1],[6,1],[9,0],[9,1],[10,9],[13,0],[13,1],[13,9],[14,1],[14,13],[20,13],[21,13],[24,9],[26,9],[39,0],[39,1],[39,9],[39,13],[40,39],[42,1],[42,13],[44,39]],#[[2,1,0],[3,2,1],[5,1,0],[5,2,1],[6,1,0],[7,2,1],[9,1,0],[9,2,1],[9,5,1],[9,6,1],[10,9,0],[10,9,1],[11,10,9],[13,1,0],[13,2,1],[13,5,1],[13,6,1],[13,9,0],[13,9,1],[13,10,9],[14,1,0],[14,5,1],[14,9,1],[14,13,0],[14,13,1],[14,13,9],[15,2,1],[15,6,1],[15,14,1],[15,14,13],[17,10,9],[17,14,13],[18,10,9],[20,10,9],[20,13,0],[20,13,1],[20,13,9],[20,14,13],[21,13,0],[21,13,1],[21,13,9],[21,14,1],[22,14,1],[22,14,13],[24,9,0],[24,9,1],[24,13,9],[24,20,13],[24,21,13],[26,9,0],[26,9,1],[26,13,9],[26,20,13],[27,9,1],[27,13,9],[27,20,13],[28,21,13],[30,10,9],[31,10,9],[35,24,9],[39,1,0],[39,2,1],[39,5,1],[39,6,1],[39,9,0],[39,9,1],[39,10,9],[39,13,0],[39,13,1],[39,13,9],[39,14,1],[39,14,13],[39,20,13],[39,21,13],[39,24,9],[39,26,9],[40,2,1],[40,6,1],[40,14,1],[40,14,13],[40,21,13],[40,39,0],[40,39,1],[40,39,4],[40,39,9],[40,39,13],[40,39,16],[41,40,39],[42,1,0],[42,5,1],[42,9,1],[42,13,0],[42,13,1],[42,13,9],[42,14,1],[42,20,13],[42,26,9],[42,39,1],[42,39,13],[42,40,39],[43,40,39],[44,2,1],[44,6,1],[44,14,1],[44,14,13],[44,21,13],[44,39,0],[44,39,1],[44,39,9],[44,39,13]]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count (k : Nat) : Nat := (layerData[k]!).size
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layer (k j : Nat) : List Nat := (layerData[k]!)[j]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeData : Array (Array Nat) := #[#[0x85a0bc85a0b8859eb885a0b4859eb4859cb465a02f659e2f659c2f659a2f65a02a659e2a659c2a659a2a45982a65a025659e25659c25659a254598254595a565a020659e20659c20659a204598204595a045932065a01b659e1b659c1b659a1b45981b45959b45931b45909b25a019259e19259c19259a1925a017259e17259c17259a17058d17],#[0x205a0bc81682e2059eb881682d2059eb481672d0e5a02f39678bce59c2f39668bce5a02a39678a8e59c2a39668a885982a3968094e59e253967094e59a2521660948595a53968080e59e203967080e59a2021660808595a02164c80e5a01b396786ce59c1b396686c85981b216566c85931b216426c05a0190167864059c19016686405a017016785c059c17016685c000000,0x2a5a13da9684e6a59f3989682d2259eb489672d145a0af5167abd459caf41668bd45a0aa5167aa9459caa41668a8a5982a5168295459ea55167295059a252966094a595a55168281459ea05167281059a202966080a595a02964c8145a09b5167a6d459c9b416686ca5981b296566ca5931b296426c65a09a1967a68659c9a116686825a0970967a5c259c970000000058d17,0x245a0bc91682e2459eb891682d2459eb491672d1e5a03179678c5e59c3179668c5e5a02c79678b1e59c2c79668b1c5992c796809de59e27796709de59a27716649dc596a74968081259e204967081259a203166280c596203164e8125a01b496786d259c1b496686cc5989b316586cc5939b0000000a5a0192967864a59c192966864a5a017296785ca59c17296685c858d17,0x2c5a13db1684e6c59f3999682d2659eb499672d1a5a0b06967ac1a59cb061668c1a5a0ab6967aada59cab61668ade498ab6968299a59ea66967299859a267926299e496266968285a59ea16967285859a217926285e496217924e8565a09b5967a6d659c9b000000125981b496566d25931b496426d42e09950b7a6542dc99416686542e09750b7a5d42dc97416685ce58d17,0x2e5a1bea1684e2859f38a1684d2859f340000002c1212fb047cbe659c2f99668bec1212ab047caa659c2a99668aa45982ab048496c11f259967096659a2591660964595a5b048482c11f209967082659a2091660824595a09164c82c1211bb047c6e659c1b996686e45981b916566e45931b916426ea12119a847c66259c198966866a12117a847c5e259c17896685e058d17],#[0xb05a13db05a139b059f39785a0b47859eb47859cb4285a0af2859eaf2859caf1a59a2f285a0aa2859eaa2859caa1a59a2a0c5982a285a0a52859ea52859ca51a59a250c598250c595a5285a0a02859ea02859ca01a59a200c598200c595a00c59320285a09b2859e9b2859c9b1a59a1b0c5981b0c5959b0c5931b0c5909b085a09a0859e9a0859c9a0459a1a005a0970059e970059c9700000000000000,0xca5a1be985a1389859f38985a1349859f347a59cb4345a12f3459f2f1c59c2f1c59a2f345a12a3459f2a1c59c2a1c59a2a0e5982a345a1253459f251c59c251c59a250e598250e595a5345a1203459f201c59c201c59a200e598200e595a00e59320345a11b3459f1b1c59c1b1c59a1b0e5981b0e5959b0e5931b0e5909b0a5a11a0a59f1a0659c1a0659a1a025a1170259f17000000000000000058d17,0xb25a13db25a139b259f397c5a0b47c59eb47c59cb42a5a0af2a59eaf2a59caf1e59a2f2a5a0aa2a59eaa2a59caa1e59a2a105982a2a5a0a52a59ea52a59ca51e59a25105982510595a52a5a0a02a59ea02a59ca01e59a20105982010595a010593202a5a09b2a59e9b2a59c9b1e59a1b105981b105959b105931b105909b065a0990659e990659c990000000065a0970659e970659c9700000000458d17,0xcc5a1be9a2a1399a29f399a5a1349a59f347e59cb4365a12f3659f2f2029caf2059a2f365a12a3659f2a2029caa2059a2a125982a365a1253659f252029ca52059a25125982512595a5365a1203659f202029ca02059a20125982012595a01259320365a11b3659f1b2029c9b2059a1b125981b125959b125931b125909b0a1a11a0a19f1a00000000655a1a0a121170a11f17062dc9700000000858d17,0x805a0bc805a0b88059eb8805a0b48059eb48059cb4625a0316259e316259c316259a31625a02c6259e2c6259c2c6259a2c585992c625a0276259e276259c276259a27585992758596a7225a0202259e202259c202259a2014598a0145962014593a0225a01b2259e1b2259c1b2259a1b145989b145961b145939b00000000c5a0190c59e190c59c190c59a190c5a0170c59e170c59c170c59a170000000,0xb45a13db45a139b459f39825a0b48259eb48259cb46a5a0b16a59eb16a59cb16459a316a5a0ac6a59eac6a59cac6459a2c5a5992c6a5a0a76a59ea76a59ca76459a275a599275a596a72c5a0a02c59ea02c59ca02459a2016598a0165962016593a02c5a09b2c59e9b2c59c9b2459a1b165989b165961b165939b0000000125a09a1259e9a1259c9a1059a1a0e5a0970e59e970e59c9700000000c58d17,0x845a0bc845a0b88459eb8845a0b48459eb48459cb4745a0327459e327459c327459a32745a02d7459e2d7459c2d7459a2d72599ad425a0264259e264259c264259a26405992640596a6425a0214259e214259c214259a21405992140596a13c593a1265a01b2659e1b2659c1b2659a1b185991b185969b00000000000000165a0191659e191659c191659a19165a0171659e171659c171659a171458d17,0xb65a13db65a139b659f39865a0b48659eb48659cb44c5a0b04c59eb04c59cb04459a304c5a0ab4c59eab4c59cab4459a2b62498ab4c5a0a64c59ea64c59ca64459a2662498a662496264c5a0a14c59ea14c59ca14459a2162498a1624962162493a12e5a09b2e59e9b2e59c9b0000000225981b225959b225931b225909b282e099282de99282dc991a59a19282e097282de97282dc971a59a170000000,0xb85a13db85a139b859f39885a0b48859eb48859cb44e5a0b04e59eb04e59cb04659a304e5a0ab4e59eab4e59cab4659a2b64498ab4e5a0a64e59ea64e59ca64659a2664498a664496264e5a0a14e59ea14e59ca14659a2164498a1644962164493a1305a09b3059e9b3059c9b0000000245981b245959b245931b245909b205a09a2059e9a2059c9a1e59a1a1c5a0971c59e971c59c9700000001a58d17,0xba5a13dba5a139ba59f398a5a0b48a59eb48a59cb46c5a0b16c59eb16c59cb16659a316c5a0ac6c59eac6c59cac6659a2c5c5992c6c5a0a76c59ea76c59ca76659a275c599275c596a7505a0a15059ea15059ca14859a2142518a1425162142513a1325a09b3259e9b3259c9b0000000265989b265961b265939b00000002c2e0992c2de992c2dc992459a192c2e0972c2de972c2dc972459a172258d17,0xce5a1bebc5a139bc59f399c5a1349c59f348c59cb4545a1305459f305259cb04e51a30545a12b5459f2b5259cab4e51a2b6a498ab545a1265459f265259ca64e51a266a498a66a49626545a1215459f215259ca14e51a216a498a16a496216a493a1385a11b3859f1b00000003059a1b2c5981b2c5959b2c5931b2c5909b361e11a361df1a2029c9a2a59a1a34121173411f171c2dc9700000002858d17,0xd05a1be9e5a1389e59f389e5a1349e59f348e59cb4565a1305659f304a59c304a59a30565a12b5659f2b4a59c2b4a59a2b3e598ab565a1265659f264a59c264a59a263e598a63e59626565a1215659f214a59c214a59a213e598a13e596213e593a13a5a11b3a59f1b00000000000000325981b325959b325931b325909b38121193811f193059c193059a1938121173811f173059c173059a172e58d17,0xbe5a13dbe5a139be59f39905a0b49059eb49059cb46e5a0b16e59eb16e59cb16859a316e5a0ac6e59eac6e59cac6859a2c5e5992c6e5a0a76e59ea76e59ca76859a275e599275e596a74a5a0a04a59ea04a59ca00000000664d8a0664d620664d3a04a5a09b4a59e9b4a59c9b0000000664d89b664d61b664d39b485909b522e099522de99522dc994659a19522e097522de97522dc974659a174458d17,0xd25a1bea026139a025f39a05a134a059f349259cb4705a1317059f316e21cb16e4da31705a12c7059f2c6e21cac6e4da2c605992c705a1277059f276e21ca76e4da27605992760596a756161215615f2100000004a51a216c218a16c216216c213a1561e11b561df1b4a2dc9b00000006c4d89b6c4d61b6c4d39b505909b54121195411f194e25c994e59a1954121175411f174e25c974e59a174c58d17,0x945a0bc945a0b89459eb8945a0b49459eb49459cb4765a0337659e337659c337659a335c3e02c5c3de2c5c3dc2c5c3da2c72319ac5c3e0275c3de275c3dc275c3da2772319a700000005c5a0205c59e205c59c205c59a2072359a0404d620404d3a05c5a01b5c59e1b5c59c1b5c59a1b723599b404d61b404d39b00000005a5a0195a59e195a59c195a59a195a5a0175a59e175a59c175a59a175858d17,0xc05a13dc05a139c059f39965a0b49659eb49659cb4603e0b2603deb2603dcb25e3da32603e0ad603dead603dcad5e3da2d76399ad3e460a73e45ea73e45ca700000005c3d9275c3d6a76c2e0a06c2dea06c2dca06659a20744192074416a0424d3a06c2e09b6c2de9b6c2dc9b6659a1b744191b744169b424d39b00000006a2e0996a2de996a2dc996459a196a2e0976a2de976a2dc976459a176258d17,0xd45a1bea25a138a259f38a25a134a259f340000000b61212fb611f2f8659c2f8659a2fb61212ab611f2a8659c2a8659a2a805982ab612125b611f258659c258659a25805982580595a5b612120b611f208659c208659a20805982080595a08059320b61211bb611f1b8659c1b8659a1b805981b805959b805931b805909bb012119b011f197859c197859a19b012117b011f177859c177859a170000000,0xd65a1bec25a139c259f39a45a134a459f3400000009c1e12f9c1df2f8c59caf8859a2f9c1e12a9c1df2a8c59caa8859a2a825982a9c1e1259c1df258c59ca58859a25825982582595a59c1e1209c1df208c59ca08859a20825982082595a082593209c1e11b9c1df1b8c59c9b8859a1b825981b825959b825931b825909b9a1e11a9a1df1a7e59c9a7c59a1a981e117981df177a59c9700000007858d17,0xd85a1bea85a138a859f38a85a134a859f340000000c012131c011f319659c319659a31c01212cc011f2c9659c2c9659a2c945992cc012127c011f279659c279659a27945992794596a7ba12120ba11f208a59c208a59a2084598a0845962084593a0ba1211bba11f1b8a59c1b8a59a1b845989b845961b845939b0000000b412119b411f198259c198259a19b412117b411f178259c178259a178058d17,0xda5a1bec45a139c459f39aa5a134aa59f340000000a01e130a01df309259cb09059a30a01e12ba01df2b9259cab9059a2b96498aba01e126a01df269259ca69059a2696498a69649626a01e121a01df219259ca19059a2196498a1964962196493a19e1e11b9e1df1b8e59c9b00000008a5981b8a5959b8a5931b8a5909bbc12119bc11f198c2dc998859a19bc12117bc11f178c2dc978859a178658d17,0xc85a1bdc85a1b9c659f39ae5a1b400000000000000ac5a1afc42deafc42dcafaa59a2fac5a1aac42deaac42dcaaaa59a2aa85982aac5a1a5c42dea5c42dca5aa59a25a859825a8595a5ac5a1a0c42dea0c42dca0aa59a20a859820a8595a0a859320ac5a19bc42de9bc42dc9baa59a1ba85981ba85959ba85931ba85909ba65a199c22de99c22dc99a459a19a65a197c22de97c22dc97a459a17a258d17,0xa60e1bda60e1b90000000d60a1b4c259eb4c259cb4ce0a1afbc59eafbc59cafb859a2fce0a1aabc59eaabc59caab859a2ab45982ace0a1a5bc59ea5bc59ca5b859a25b459825b4595a5ce0a1a0bc59ea0bc59ca0b859a20b459820b4595a0b459320ce0a19bbc59e9bbc59c9bb859a1bb45981bb45959bb45931bb45909bcc0a19a9a29e9a9a29c9ab259a1aca0a197982de97982dc970000000b058d17,0xac0e1bdac0e1b90000000da0a1b4c459eb4c459cb4d20a1b0a025eb0a025cb0be59a30d20a1aba025eaba025cabbe59a2bc0498abd20a1a6a025ea6a025ca6be59a26c0498a6c049626d20a1a1a025ea1a025ca1be59a21c0498a1c049621c0493a1d00a19b9e2de9b9e2dc9b0000000ba5981bba5959bba5931bba5909bce021999c2de999c2dc99b859a19ce021979c2de979c2dc97b859a17b658d17,0xc81e138c81df38c81e134c81df340000000da0612fda05f2fda59c2fda59a2fda0612ada05f2ada59c2ada59a2ad85982ada06125da05f25da59c25da59a25d859825d8595a5da06120da05f20da59c20da59a20d859820d8595a0d859320da0611bda05f1bda59c1bda59a1bd85981bd85959bd85931bd85909bd606119d605f19d659c19d659a19d606117d605f17d659c17d659a17d458d17]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeWidths : Array Nat := #[24,26,28]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness (k r e : Nat) : List Nat × Nat :=
  let word := ((routeData[k]!)[r]!).shiftRight (routeWidths[k]!*e) % (2^(routeWidths[k]!))
  ([word % 128, word.shiftRight 7 % 128,
    word.shiftRight 14 % 128], word.shiftRight 21)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentChecker (k r : Nat) : Bool :=
  checkParent edgeCount generatorCount actions (layer k r) (count (k+1))
    (layer (k+1)) (witness k r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorChecker (g : Nat) : Bool :=
  NumericPermutations.check 11 (values g) &&
    NumericPermutations.checkAction edgeCount pairs (values g) (actions g)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseEdges : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (List.range edgeCount)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def representative (k j : Nat) : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (layer k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def graph (k j : Nat) : SimpleGraph (Fin 11) := NumericPermutations.remainingGraph baseEdges (representative k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseRows : Array Nat := #[1922,1921,2040,2036,2028,2012,1980,1919,1791,1535,1023]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sourceRows (k j u : Nat) : Nat := DeletionRows.remaining 11 (fun v => baseRows[v]!) (DeletionRows.row pairs (layer k j)) u



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock0 : CheckedBlocks.block (generatorChecker) 68 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock1 : CheckedBlocks.block (generatorChecker) 68 8 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock2 : CheckedBlocks.block (generatorChecker) 68 8 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock3 : CheckedBlocks.block (generatorChecker) 68 8 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock4 : CheckedBlocks.block (generatorChecker) 68 8 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock5 : CheckedBlocks.block (generatorChecker) 68 8 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock6 : CheckedBlocks.block (generatorChecker) 68 8 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock7 : CheckedBlocks.block (generatorChecker) 68 8 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock8 : CheckedBlocks.block (generatorChecker) 68 8 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGenerators : (List.range 68).all (generatorChecker) = true := by
  apply CheckedBlocks.all_of_blocks (generatorChecker) 68 8 9 (by decide) (by decide)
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
theorem checkedLayer2Block0 : CheckedBlocks.block (parentChecker 2) 24 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block1 : CheckedBlocks.block (parentChecker 2) 24 1 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block2 : CheckedBlocks.block (parentChecker 2) 24 1 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block3 : CheckedBlocks.block (parentChecker 2) 24 1 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block4 : CheckedBlocks.block (parentChecker 2) 24 1 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block5 : CheckedBlocks.block (parentChecker 2) 24 1 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block6 : CheckedBlocks.block (parentChecker 2) 24 1 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block7 : CheckedBlocks.block (parentChecker 2) 24 1 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block8 : CheckedBlocks.block (parentChecker 2) 24 1 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block9 : CheckedBlocks.block (parentChecker 2) 24 1 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block10 : CheckedBlocks.block (parentChecker 2) 24 1 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block11 : CheckedBlocks.block (parentChecker 2) 24 1 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block12 : CheckedBlocks.block (parentChecker 2) 24 1 12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block13 : CheckedBlocks.block (parentChecker 2) 24 1 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block14 : CheckedBlocks.block (parentChecker 2) 24 1 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block15 : CheckedBlocks.block (parentChecker 2) 24 1 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block16 : CheckedBlocks.block (parentChecker 2) 24 1 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block17 : CheckedBlocks.block (parentChecker 2) 24 1 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block18 : CheckedBlocks.block (parentChecker 2) 24 1 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block19 : CheckedBlocks.block (parentChecker 2) 24 1 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block20 : CheckedBlocks.block (parentChecker 2) 24 1 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block21 : CheckedBlocks.block (parentChecker 2) 24 1 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block22 : CheckedBlocks.block (parentChecker 2) 24 1 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2Block23 : CheckedBlocks.block (parentChecker 2) 24 1 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedLayer2 : (List.range 24).all (parentChecker 2) = true := by
  apply CheckedBlocks.all_of_blocks (parentChecker 2) 24 1 24 (by decide) (by decide)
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedCoverage : checkCoverage edgeCount generatorCount depth actions count layer witness = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  apply List.all_eq_true.mpr
  intro k hk
  have hk := List.mem_range.mp hk
  change k < 3 at hk
  interval_cases k
  · exact checkedLayer0
  · exact checkedLayer1
  · exact checkedLayer2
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
end Order11LowOrbit.A02504


namespace Order11LowOrbit.A03215
open ListEncodedOrbit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeCount : Nat := 42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def depth : Nat := 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorCount : Nat := 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgePairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,2),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,4),(3,6),(3,7),(3,8),(3,9),(3,10),(4,6),(4,7),(4,8),(4,9),(4,10),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10),(9,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairs (i : Nat) : Nat × Nat := edgePairs[i]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vertexWords : Array Nat := #[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeIndices : Array Nat := #[0x71851030aaa8102a,0xe34c2ca26aa88a80,0x144d24503eaaaa201,0x1a6585d6a95aaaaaa,0x1f79d71baaa56aaaa,0x2aaaaaaaaaaa8f242,0x238a182aa9b590283,0x26964aa0a9c5d12c4,0x289ea921a9d612305,0x29aa7962a9e653346,0x2aa689a3a9f694387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values (g v : Nat) : Nat := (vertexWords[g]!).shiftRight (4*v) % 16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeActionWords : Array Nat := #[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def actions (g i : Nat) : Nat := (edgeActionWords[g]!).shiftRight (6*i) % 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layerData : Array (Array (List Nat)) := #[#[[]]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count (k : Nat) : Nat := (layerData[k]!).size
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layer (k j : Nat) : List Nat := (layerData[k]!)[j]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeData : Array (Array Nat) := #[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeWidths : Array Nat := #[]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness (k r e : Nat) : List Nat × Nat :=
  let word := ((routeData[k]!)[r]!).shiftRight (routeWidths[k]!*e) % (2^(routeWidths[k]!))
  ([word % 2, word.shiftRight 1 % 2,
    word.shiftRight 2 % 2], word.shiftRight 3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentChecker (k r : Nat) : Bool :=
  checkParent edgeCount generatorCount actions (layer k r) (count (k+1))
    (layer (k+1)) (witness k r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorChecker (g : Nat) : Bool :=
  NumericPermutations.check 11 (values g) &&
    NumericPermutations.checkAction edgeCount pairs (values g) (actions g)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseEdges : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (List.range edgeCount)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def representative (k j : Nat) : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (layer k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def graph (k j : Nat) : SimpleGraph (Fin 11) := NumericPermutations.remainingGraph baseEdges (representative k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseRows : Array Nat := #[2022,2021,2019,2000,1992,7,1951,1887,1759,1503,991]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sourceRows (k j u : Nat) : Nat := DeletionRows.remaining 11 (fun v => baseRows[v]!) (DeletionRows.row pairs (layer k j)) u



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGenerators : (List.range 0).all (generatorChecker) = true := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedEdges : NumericPermutations.checkEdgeBounds 11 edgeCount pairs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedGenerators : NumericPermutations.checkGenerators 11 edgeCount generatorCount pairs values actions = true :=
  Bool.and_eq_true_iff.mpr ⟨checkedEdges, allGenerators⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedCoverage : checkCoverage edgeCount generatorCount depth actions count layer witness = true  := by decide +kernel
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
end Order11LowOrbit.A03215


namespace Order11LowOrbit.A03404
open ListEncodedOrbit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeCount : Nat := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def depth : Nat := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorCount : Nat := 42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgePairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,7),(0,8),(0,9),(0,10),(1,2),(1,7),(1,8),(1,9),(1,10),(2,7),(2,8),(2,9),(2,10),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,6),(5,7),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10),(9,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairs (i : Nat) : Nat × Nat := edgePairs[i]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vertexWords : Array Nat := #[0xa9876543210,0xa9876543210,0xa9876543201,0xa9876543012,0xa9876543201,0xa9876543210,0xa9876543120,0xa9876543012,0xa9876543120,0xa9876543210,0xa9876543210,0xa9876534210,0xa9876345210,0xa9873546210,0xa9876534210,0xa9876543210,0xa9876453210,0xa9874563210,0xa9876345210,0xa9876453210,0xa9876543210,0xa9875643210,0xa9873546210,0xa9874563210,0xa9875643210,0xa9876543210,0xa9876543210,0xa9786543210,0xa7896543210,8352206959120,0xa9786543210,0xa9876543210,0xa8976543210,9459503215120,0xa7896543210,0xa8976543210,0xa9876543210,0x9a876543210,8352206959120,9459503215120,0x9a876543210,0xa9876543210]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeIndices : Array Nat := #[0x51030abaebac102b,0xa2481ebaebac6ac0,0xe34c2ebaebaeb181,0x1551349140faebaeb,0x1b6996175ab3ebaeb,0x207de75cad642baeb,0x248e286b71746baeb,0x279a5ae175848b1c2,0x29a2b9627994cc203,0x2aae89a37da50d244,0x2baa99e481b54e285]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values (g v : Nat) : Nat := (vertexWords[g]!).shiftRight (4*v) % 16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeActionWords : Array Nat := #[0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2c5103081289207180,0x2aa689e69648e28607de75c6da6585d65544d24503c510308a2481c038d30b046,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2c5103081289207180,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ca2481ce34c2c61440c2001,0x2aa689e69648e28607de75c6da6585d65544d24503c510308a2481c038d30b046,0x2aa689e69648e28607de75c6da6585d65544d24503ca2481ce34c2c61440c2001,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c5544d24506da6585d63ce34c2ca2481c61440c2040,0x2aa689e69648e28555134916da6585cf81f79d71058e34c2ca2481c61440c2040,0x2aa689e69555134a07de7506da6583d69238a145c5ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c5544d24506da6585d63ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa689e69648e285b69961781f79d7165544d244f40e34c2ca2481c61440c2040,0x2aa689e695b6996207de7569238a15dc5544d23d044e34c2ca2481c61440c2040,0x2aa689e69648e28555134916da6585cf81f79d71058e34c2ca2481c61440c2040,0x2aa689e69648e285b69961781f79d7165544d244f40e34c2ca2481c61440c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa689e69607de7648e285c6da6585975544d24113ce34c2ca2481c61440c2040,0x2aa689e69555134a07de7506da6583d69238a145c5ce34c2ca2481c61440c2040,0x2aa689e695b6996207de7569238a15dc5544d23d044e34c2ca2481c61440c2040,0x2aa689e69607de7648e285c6da6585975544d24113ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2a9e6a689648e18a07dd79c6da6195d65544934503ce34b30a247206144083040,0x27a65aa6a248628e075e7dc6d865a5d65524d44503ce2cc34a1c82461420c4040,0x269689eaa618e291d7de81c61a65b5d64944d54503cb34c3872482860840c5040,0x2a9e6a689648e18a07dd79c6da6195d65544934503ce34b30a247206144083040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x29aa89e59a48a386079f75c6d96985d65535124503ce30d2ca2091c6143102040,0x28a6a9669e28e485e7e075c65a6d85d64d45524503cc34e2c824a1c60c4142040,0x27a65aa6a248628e075e7dc6d865a5d65524d44503ce2cc34a1c82461420c4040,0x29aa89e59a48a386079f75c6d96985d65535124503ce30d2ca2091c6143102040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2aa299a796392285f81e75c69b6585d65154d24503cd38c2c92881c61050c2040,0x269689eaa618e291d7de81c61a65b5d64944d54503cb34c3872482860840c5040,0x28a6a9669e28e485e7e075c65a6d85d64d45524503cc34e2c824a1c60c4142040,0x2aa299a796392285f81e75c69b6585d65154d24503cd38c2c92881c61050c2040,0x2aa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def actions (g i : Nat) : Nat := (edgeActionWords[g]!).shiftRight (6*i) % 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layerData : Array (Array (List Nat)) := #[#[[]],#[[0],[2],[15],[18],[37]]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count (k : Nat) : Nat := (layerData[k]!).size
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layer (k j : Nat) : List Nat := (layerData[k]!)[j]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeData : Array (Array Nat) := #[#[0x40278a013bd008de804ed40236a00fb4c09966044b301e5980d2cc099260449301e4980d24805d2604c730223980f1cc068e402e720133981314c088a603c5301a2900b94804ca401e510261c8110e40787203439026108110840784203420008108130240881203c0901a040040200141]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeWidths : Array Nat := #[21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness (k r e : Nat) : List Nat × Nat :=
  let word := ((routeData[k]!)[r]!).shiftRight (routeWidths[k]!*e) % (2^(routeWidths[k]!))
  ([word % 64, word.shiftRight 6 % 64,
    word.shiftRight 12 % 64], word.shiftRight 18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentChecker (k r : Nat) : Bool :=
  checkParent edgeCount generatorCount actions (layer k r) (count (k+1))
    (layer (k+1)) (witness k r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorChecker (g : Nat) : Bool :=
  NumericPermutations.check 11 (values g) &&
    NumericPermutations.checkAction edgeCount pairs (values g) (actions g)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseEdges : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (List.range edgeCount)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def representative (k j : Nat) : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (layer k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def graph (k j : Nat) : SimpleGraph (Fin 11) := NumericPermutations.remainingGraph baseEdges (representative k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseRows : Array Nat := #[1926,1925,1923,2032,2024,2008,1976,1919,1791,1535,1023]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sourceRows (k j u : Nat) : Nat := DeletionRows.remaining 11 (fun v => baseRows[v]!) (DeletionRows.row pairs (layer k j)) u



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock0 : CheckedBlocks.block (generatorChecker) 42 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock1 : CheckedBlocks.block (generatorChecker) 42 8 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock2 : CheckedBlocks.block (generatorChecker) 42 8 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock3 : CheckedBlocks.block (generatorChecker) 42 8 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock4 : CheckedBlocks.block (generatorChecker) 42 8 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock5 : CheckedBlocks.block (generatorChecker) 42 8 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGenerators : (List.range 42).all (generatorChecker) = true := by
  apply CheckedBlocks.all_of_blocks (generatorChecker) 42 8 6 (by decide) (by decide)
  intro b hb
  interval_cases b
  · exact allGeneratorsBlock0
  · exact allGeneratorsBlock1
  · exact allGeneratorsBlock2
  · exact allGeneratorsBlock3
  · exact allGeneratorsBlock4
  · exact allGeneratorsBlock5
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
theorem closedCoverage : checkCoverage edgeCount generatorCount depth actions count layer witness = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  apply List.all_eq_true.mpr
  intro k hk
  have hk := List.mem_range.mp hk
  change k < 1 at hk
  interval_cases k
  · exact checkedLayer0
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
end Order11LowOrbit.A03404


namespace Order11LowOrbit.A04115
open ListEncodedOrbit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeCount : Nat := 45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def depth : Nat := 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorCount : Nat := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgePairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,2),(1,3),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,3),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,6),(4,7),(4,8),(4,9),(4,10),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9),(8,10),(9,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pairs (i : Nat) : Nat × Nat := edgePairs[i]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def vertexWords : Array Nat := #[7325189681680,9305740030480,9523927724560,0xa6987543210,0xa7698543210,0xa7986543210,0xa8769543210,0xa9687543210,0xa9768543201,0xa9786543210,0xa9867543102,0xa9867543201,0xa9867543210,0xa9876540132,0xa9876541032,0xa9876542310,0xa9876543021,0xa9876543102,0xa9876543120,0xa9876543201,0xa9876543210,0xa9876543210,0xa9876543201,0xa9876543012,0xa9876540213,0xa9876543201,0xa9876543210,0xa9876543120,0xa9876541230,0xa9876543012,0xa9876543120,0xa9876543210,0xa9876542310,0xa9876540213,0xa9876541230,0xa9876542310,0xa9876543210,0xa9876543210,0xa9876543210,0xa9876543210,0xa9867543210,0xa9678543210,0xa6879543210,7251957133840,0xa9867543210,0xa9876543210,0xa9786543210,0xa7896543210,8352206959120,0xa9678543210,0xa9786543210,0xa9876543210,0xa8976543210,9459503215120,0xa6879543210,0xa7896543210,0xa8976543210,0xa9876543210,0x9a876543210,7251957133840,8352206959120,9459503215120,0x9a876543210,0xa9876543210]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeIndices : Array Nat := #[0x81c61440ed08102d,0x103ce34c2ed289b40,0x175955134ad46d241,0x1d71b69962db51282,0x228607deb6db6db6d,0x2db6db6db6d6122c3,0x269648edb5e653304,0x29a27b63b5f694345,0x2baad9e4b606d5386,0x2cb6aa25b617163c7,0x2db2ba66b62757408]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def values (g v : Nat) : Nat := (vertexWords[g]!).shiftRight (4*v) % 16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def edgeActionWords : Array Nat := #[0x2696c92baa3a689de8a181f65d71b6984d759551244c40f38d2ca2442071850c2040,0x27923ae99aaa25b207de8a16da65d7185544d759244e34c40f2ca2461442070c2040,0x2baac9e9a249a58e08a17de6dd71a6585575944d244e40f34c2ca2462071440c2040,0x26b25ae4aa98e89e27a181f75971b6985d359551245030f38d2ca2481071850c2040,0x299a3b2896b9e4aa27de86075a65c6d85d44d655245034c3ce2ca2481441c60c2040,0x29b28ae7aa68e59227e181e75a71b6585d45954d245034f38c2ca2481471840c2040,0x2ba679a48ecaa896281f7a175b6997185d551359245038d30f2ca2481851070c2040,0x2c9a5aea929a239e285e81f75c65b6985d64d55124503cc38d2ca2481c41850c2040,0x2ca689a58ebaa792285f7a075c6996d85d65135524481c51060c20503cd30e2ca240,0x2ca68aea9e696392285f81e75c69b6585d65154d24503cd38c2ca2481c51840c2040,0x2caea9a5929a278e286079f75c6d969840f38c34b2881c61050c20175954d4491241,0x2caea9a5929a278e286079f75c6d96985d65535124481c61050c20503ce30d2ca240,0x2caea9a5929a278e286079f75c6d96985d65535124503ce30d2ca2481c61050c2040,0x2caeaa689e69648e28607de20718510340f38d30b01d71b699602297595513481251,0x2caeaa689e69648e28607de40f38d30b20718510301d71b69960a097595513489051,0x2caeaa689e69648e28607de5d65544d275c6da6584503ce34c2c92881c61440c1080,0x2caeaa689e69648e28607de75c6da6582071851030975955134910503ce34c2ca009,0x2caeaa689e69648e28607de75c6da65840f38d30b2881c61440c2017595513491241,0x2caeaa689e69648e28607de75c6da65840f38d30b2975955134912481c61440c2001,0x2caeaa689e69648e28607de75c6da6585d65544d24481c61440c20503ce34c2ca240,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24481c61440c20503ce34c2ca240,0x2caeaa689e69648e28607de75c6da6582071851030903ce34c2ca017595513491049,0x2caeaa689e69648e28607de2071851035d65544d20503ce34c2c025d71b69960244a,0x2caeaa689e69648e28607de75c6da6585d65544d24481c61440c20503ce34c2ca240,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da65840f38d30b2975955134912481c61440c2001,0x2caeaa689e69648e28607de40f38d30b5d65544d225d71b69960a4481c61440c0042,0x2caeaa689e69648e28607de75c6da6582071851030903ce34c2ca017595513491049,0x2caeaa689e69648e28607de75c6da65840f38d30b2975955134912481c61440c2001,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de5d65544d275c6da6584503ce34c2c92881c61440c1080,0x2caeaa689e69648e28607de2071851035d65544d20503ce34c2c025d71b69960244a,0x2caeaa689e69648e28607de40f38d30b5d65544d225d71b69960a4481c61440c0042,0x2caeaa689e69648e28607de5d65544d275c6da6584503ce34c2c92881c61440c1080,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caea9a5929a278e286079f75c6d96985d65535124503ce30d2ca2481c61050c2040,0x2c9a5a688ebaa49e285e7e075c65a6d85d64d45524503cc34e2ca2481c41460c2040,0x26ae4a639ec96aa227a07e17596da7185d355459245030e34f2ca2481061470c2040,0x2592a8e89e6b2ba5e8607e265c6da7584d65545d244c3ce3502ca2441c61480c2040,0x2caea9a5929a278e286079f75c6d96985d65535124503ce30d2ca2481c61050c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2ca68aea9e696392285f81e75c69b6585d65154d24503cd38c2ca2481c51840c2040,0x29ae7b28aa68e49627e085e75a6dc6585d45564d245034e3cc2ca2481461c40c2040,0x289eaa6cae396499f86089e69c6dd6585165574d244d3ce40c2ca2451c62040c2040,0x2c9a5a688ebaa49e285e7e075c65a6d85d64d45524503cc34e2ca2481c41460c2040,0x2ca68aea9e696392285f81e75c69b6585d65154d24503cd38c2ca2481c51840c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2bb2aa67a269258e28217de75b71a6585d55944d245038f34c2ca2481871440c2040,0x2aaec9e8a649668e08627de6dc75a6585565d44d244e3d034c2ca2461c81440c2040,0x26ae4a639ec96aa227a07e17596da7185d355459245030e34f2ca2481061470c2040,0x29ae7b28aa68e49627e085e75a6dc6585d45564d245034e3cc2ca2481461c40c2040,0x2bb2aa67a269258e28217de75b71a6585d55944d245038f34c2ca2481871440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040,0x2caaba299e59a48e18a07de71d6da6585975544d244f40e34c2ca2472061440c2040,0x2592a8e89e6b2ba5e8607e265c6da7584d65545d244c3ce3502ca2441c61480c2040,0x289eaa6cae396499f86089e69c6dd6585165574d244d3ce40c2ca2451c62040c2040,0x2aaec9e8a649668e08627de6dc75a6585565d44d244e3d034c2ca2461c81440c2040,0x2caaba299e59a48e18a07de71d6da6585975544d244f40e34c2ca2472061440c2040,0x2caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def actions (g i : Nat) : Nat := (edgeActionWords[g]!).shiftRight (6*i) % 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layerData : Array (Array (List Nat)) := #[#[[]],#[[0],[3],[4],[30],[35]],#[[1,0],[3,0],[4,0],[4,3],[5,4],[11,3],[12,3],[12,4],[13,4],[17,0],[18,0],[19,0],[30,0],[30,3],[30,4],[31,4],[31,30],[35,0],[35,3],[35,4],[35,30],[36,35],[39,4],[39,30],[42,35]],#[[2,1,0],[3,1,0],[4,1,0],[4,3,0],[5,4,0],[5,4,3],[6,5,4],[9,1,0],[9,4,3],[9,5,4],[10,1,0],[11,1,0],[11,3,0],[11,4,3],[11,5,4],[12,1,0],[12,3,0],[12,4,0],[12,4,3],[12,5,4],[13,4,0],[13,4,3],[14,5,4],[17,3,0],[17,4,0],[17,11,3],[17,12,3],[17,12,4],[17,13,4],[18,3,0],[18,4,0],[18,11,3],[19,3,0],[19,4,0],[19,11,3],[19,12,3],[19,12,4],[20,4,0],[20,12,3],[20,12,4],[21,13,4],[24,1,0],[25,1,0],[30,1,0],[30,3,0],[30,4,0],[30,4,3],[30,5,4],[30,11,3],[30,12,3],[30,12,4],[30,13,4],[30,17,0],[30,18,0],[30,19,0],[31,4,0],[31,4,3],[31,12,3],[31,12,4],[31,19,0],[31,30,0],[31,30,3],[31,30,4],[32,5,4],[32,13,4],[32,31,4],[32,31,30],[35,1,0],[35,3,0],[35,4,0],[35,4,3],[35,5,4],[35,11,3],[35,12,3],[35,12,4],[35,13,4],[35,17,0],[35,18,0],[35,19,0],[35,30,0],[35,30,3],[35,30,4],[35,31,4],[35,31,30],[36,5,4],[36,13,4],[36,31,4],[36,31,30],[36,35,0],[36,35,3],[36,35,4],[36,35,7],[36,35,30],[36,35,33],[37,36,35],[39,4,0],[39,4,3],[39,12,3],[39,12,4],[39,19,0],[39,30,0],[39,30,3],[39,30,4],[39,31,4],[39,35,4],[39,35,30],[39,36,35],[40,36,35],[42,5,4],[42,13,4],[42,31,4],[42,31,30],[42,35,0],[42,35,3],[42,35,4],[42,35,30],[44,36,35],[44,39,4],[44,39,30]]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def count (k : Nat) : Nat := (layerData[k]!).size
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def layer (k j : Nat) : List Nat := (layerData[k]!)[j]!
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeData : Array (Array Nat) := #[#[0x114f368a798c537c629e5914dec8a656453c9e29bcf14ca78a5b3b53b95a9b4ad4c656a592b5279529dc294da14a630a52c85293c2549a14a76ea53675298ba94b1d4a4ee9526742913a94ed94a6cca5316529632949d92a4cc85226428f3294ed54a6caa531552962a949d52a4ca85225428f2a14695],#[0x454f368a9e631537c62a796454dec8a9959153c9e2a6f3c54ca78a96cec53b958a6d2b14c6562964ac527956a771ad4da35a98c6b52c8d6a4f1a949a35a9dbeb5367d6a62fad4b1f5a93bea5267d2a48f894ed9129b322531644a58c8949d90a93320523640a3ec894ed5129b2a2531544a58a8949d50a932a0523540a3ea800000,0x494f36929e632537c64a796494dec929959253c9e4a6f3c94ca79296ced53b95aa6d2b54c656a964ad52794ca771194da23298c4652c88ca4f11549a2329dbc653678ca62f194b1e3293bc55267948c6f194eda329b34653168ca58d1949da2a9334a4636948bed0d4ed51a9b2a3531546a58a8d49d50000001522542a3ca854695,0x594f77b29ee56538caca7b6d94e2db299db353c9e6a6f3cd4ca79a96cef53c95ea6f2bd4ca57a96cae527950a791214de2429944852d88ea4f11939a2429e3c8537790a64f214b5e3a93bc64e67968c6f214f1a429bb48532690a5ad1d49da327334b4636968bed114f15229baa4532548a5aa8000001a932a2522544a3ca894695,0x5d4f77ba9ee57538caea7b6dd4e2dba99db453c9e8a6f3d14ca7a296cf053c960a6f2c14ca58296ca000001e6790bccde1799942f32d85ca4f0b549a1799e3af33775e664ebccb5d7293bad526758a44ebccf19799bb2f33265e65acb949d96a9332c522658a3ccbccf15799baaf33255e65aab949d56a932ac522558a3cab14695,0x614fb8c29f678539ceaa7b6554e2caa99d9553d9eaa713d54ce700000171fd96e3f12dc7ce5a2964b452796c3fb0d87e21b0f9c3352c866a4f0c949a1b0febb61f876c3e6ecd4b1d9a93bb2526762a44ed87f59b0fc3361f3666a58ccd49d99293331522662a3ccd87f55b0fc2b61f3566a58acd49d592932b1522562a3cac54695],#[0x10d4f3686a798c3537c61a9e590d4dec86a6564353c9e1a9bcf0d4ca786a5b3ab53b955a9b4aad4c6556a592ab52795529dc8a94da454a6322a52c915293c8a549a41ea76f0f536787a98bc3d4b1e1ea4ef0b5267852923c3d4eda1ea6cd0f531687a96343d49da16a4cd0a524683a8fb4094ed504a6ca825315412962a0949d502a4ca8052454000000000000,0x1114f3688a798c4537c6229e59114dec88a6564453c9e229bcf114ca788a5b3ac53b95629b4ab14c6558a592ac52795029dc6814da340a631a052c8d0293c67549a340a76fa05367d0298be814b1f40a4ef9d5267cba923e414eda20a6cd10531688296344149da18a4cd0b4e3685a6fb40d4ed506a6ca83531541a962a0d49d500000001523540a8faa000000,0x17d4f77bea7b95f538cafa9edb7d4e2dbea676c553c9e2a9bcf154ca78aa5b3b753c95ba9bcadd4ca56ea5b2ad527952a9e46954de34aa651a552d8d0a93c67949a34aa78fa55377d2a993e954b5f42a4ef9e5267cc2923e514f1a28a6ed1453268a296b44549da209ccd0f4e3687a6fb4114f1508a6ea84532542296aa00000006a4ca8252354128faa000000,0x1814f77c0a7b960538cb029edb814e2dc0a676c653c9e329bcf194ca78ca5b3b853c95c29bcae14ca570a5b2ae52794aa9e44554de22aa6511552d889293c43549a22aa78f1553778aa993c554b5e24a4ef0d526784291bc554f1a2aa6ed1553268aa96b44949da1aa4cd0852368428fb4154f150aa6ea85532542a96aa00000000000003522541a8f2a0d4695,0x1b14fb8d8a7d9ec539cea29ed9514e2ca8a6765453d9ea29c4f514ce78ea5b3bf53d95fa9c4afd4ce55ea592af52794b29ec4594e222ca6711352c889a93c43949a22ca7af1653878b299bc4d4b1e26a4ef0e526784a91bc594f5a2ca70d16533689a96344d49da1ca4cd09523684a8fb4194f550ca70a86533540000000000000aa4ca8452254228f2a114695,0x1214f3690a798c8537c6429e59214dec90a6564853c9e429bcf214ca790a5b3b053b95829b4ac14c6560a592b052795129dc6894da344a631a252c8d1293c67d49a344a76fa25367d1298be894b1f44a4ef9f5267cca923e354ed91aa6cc8d531646a96323549d90000001d4a364ea4fb2354ed51aa6ca8d531546a962a3549d50000001d4a354ea4faa314695,0x1854f77c2a7b961538cb0a9edb854e2dc2a676c953c9e4a9bcf254ca792a5b3b953c95ca9bcae54ca572a5b2b152795329e46994de34ca651a652d8d1a93c68929a34ca78fa65377d32993e994b5f46a4efa24a67cd2923e393f1a1c9eed0e4f2687276b40000001a9ccd1e46368f22fb454cf152a66ea9533254a996aa4949d5000000204a355024faa414695,0x1894f77c4a7b962538cb129edb894e2dc4a676ca53c9e529bcf294ca794a5b3ba53c95d29bcae94ca574a5b2b2527953a9e469d4de34ea651a752d8d2293c68d09a34ea78fa75377d3a993e9d4b5f48a4efa34267cda923e4d4f1926a6ec93532649a96b200000024a4cca14a3650a4fb24d4f1526a6ea93532549a96aa00000024a4caa14a3550a4faa454695,0x1b54fb8daa7d9ed539cea97edb54be2daa5e76d553d9eaa9c4f554ce796a5b3c053d96029c4b014ce5665db2b352795429ec6a14e2350a671a72ad8d3a53c69909a350a7afa85387d4299be9cab5f4e94efa64267ce2923e588f5a2c470d16233680000004d39da2a5ccd252a369294fb4587f552c3f0a961f3549996aa0000002aa4caa54a3552a4faa514695,0x1314f3698a798cc537c6629e59314dec98a6564c53c9e629bcf314ca798a5b3b453b95a29b4ad14c6568a592b452794c1ddc660eda3307631983ac8cc1d3c65ce9a330776f983b67cc1d8be60eb1f3074ef973a67c000000614ed930a6cc9853164c296326149d92ea4cc8a4a364524fb2614ed530a6ca9853154c2962a6149d52ea4ca8a4a354524faa000000,0x1354f369aa798cd537c66a9e59354dec9aa6564d53c9e6a9bcf354ca79aa5b3b553b95aa9b4ad54c656aa592b552794d1ddc868eda43476321a3ac90d1d3c864e9a410876f884367c4218be210b1f1084ef8000000b9d23e794ed93ca6cc9e53164f296327949d93aa4cca93e4645a4fb2794ed53ca6ca9e53154f2962a7949d53aa4caa93e4545a4faa000000,0x18d4f77c6a7b963538cb1a9edb8d4e2dc6a676ce53c9e729bcf394ca79ca5b3bb53c95da9bcaed4ca576a5b2b652794e1de4870ede43876521c3ad90d9d3c868d9a412878f894377c4a193e250b5f000000084267cc1d23e94cf194a66eca5332652996b28549d940a4ccaa3e4647a4fb294cf154a66eaa5332552996aa8549d540a4caaa3e4547a4faa000000,0x1914f77c8a7b964538cb229edb914e2dc8a676cf53c9e7a9bcf3d4ca79ea5b3bc53c95e29bcaf14ca578a5b28000001d99e46eccde3766651bb32d8db293c6d549a376678fbb3377dd9993eeccb5f6ca4efb55267da2923edccf196e66ecb733265b996b2b549d958a4ccab523655a8fb2dccf156e66eab733255b996aab549d558a4caab523555a8faa000000,0x1954f77caa7b965538cb2a9edb954e2dcaa676d053c9e829bcf414ca7a0a5b3bd53c95ea9bcaf54ca57aa5b28000001c99e44e4cde27266513932d898a93c4c149a272678f3933779c9993ce4cb5e62a4ef3052679aa31bce4cf1a7266ed3933269c996b4c549da60a4cd3546369aa2fb4e0cf157066eab833255c196aab949d50000002c52255628f2ab14695,0x1994f77cca7b966538cb329edb994e2dcca676d153c9e8a9bcf454ca7a2a5b3be53c95f29bcaf94ca57ca5b280000019a9e44cd4de266a6513352d899293c4c539a266a78f33537799a993ccd4b5e64a4ef314e679b231bccd4f1a66a6ed33532699a96b4c949da629ccd3646369b22fb4bd4f155ea6eaaf532557a96aa0000005ca4caad522556a8f2ab54695,0x1b94fb8dca7d9ee539cf3a9edb9d4e2dcea676d653d9eb29c4f594ce7a4a5b3c153d960a9c4b054ce50000003e52796013ec5009e22804e71332ed89d293c4e539a2804faf402787a0139bcccbb5e74a4ef394e679da31bd009f5a804f0d40273699976b4e949da729ccd3b46369da2fb4fc7f557e3f0abf1f3557996aa00000070a4cab752255ba8f2add4695,0x1bd4fb8dea7d9ef539ceba9ed95d4e2caea6765753d9eba9c4f5d4ce7a6a5b3c253d96129c4b094ce5000000000000208fec3047e21823e70be52c85f293c2f549a1823faec11f87608f9baf94b1d7ca4eebd52675e2913b047f59823f0cc11f365f29632f949d97aa4ccbc52265e28f33047f55823f0ac11f355f2962af949d57aa4cabc52255e28f2af14695,0x1c14fb8e0a7d9f0539cec29ed9614e2cb0a6765853d9ec29c4f614ce7000000641fd9720fc4b907ce59ea592cf5279718fec78c7e23c63e71ce52c8e7293c73549a3c63fafe31f87f18f9bf394b1f9ca4efcd5267e62923f7c7f59be3f0cdf1f3662a96331549d988a4ccc3523661a8fb37c7f55be3f0adf1f3562a962b1549d588a4cac3523561a8faa000000,0x1c54fb8e2a7d9f1539ceca9ed9654e2cb2a6765953d9eca9c4f654ce7000000651fd9728fc4b947ce5a0a592d05279708fec5847e22c23e714952c8a4a93c52149a2c23faf611f87b08f9bd254b1e92a4ef485267a6a31bd847f5ac23f0d611f36a4a96352549da90a4cd4d4636a6a2fb5807f55c03f0ae01f35632962b1949d50000004452256228f2b114695,0x1c94fb8e4a7d9f2539cf429edba14e2dd0a676da53d9ed29c4f694ce70000005627d96b13c4b589ce5a4a5b2d152796a93ec5549e22aa4e714b52d8a5293c52539a2aa4faf552787aa939bd2d4b5e94a4ef494e67a7231bd549f5aaa4f0d552736a5a96b52949da929ccd4e4636a722fb5509f55a84f0ad4273563a96aa0000008ca4cac5522562a8f2b154695,0x1cd4fb8e6a7d9f3539cf4a9edba54e2dd2a676dc53d9ee29c4f714ce70000005727d96b93c4b5c9ce5a6a5b2800000338fec39c7e21ce3e70d232d868a93c34149a1ce3faee71f87738f9bb48cb5da2a4eed0526767a913b9c7f59ce3f0ce71f3669196b34549d9a0a4cccf522667a8f339c7f55ce3f0ae71f3569196ab4549d5a0a4cacf522567a8f2b3d4695,0x1d14ff9d6a7d96b539cb5a9f5bad4e6dd4a676de53e9ef29cce0000000000005d53e96ea9ccba4cca5d265b2dc52796da9f436d4e61d06650e832d86d293c36549a1b6a7cedb5397741993ba0cb5db4a4eed952676c2913b6d4f99b6a72ce8332674196b36949d9b2a4ccd852266c28f336d4f95b6a72ae8332574196ab6949d5b2a4cad852256c28f2b614695,0x1d54ff9b637d95b1b9cad8df5b6c6e6d0000007217e9f90bccfa14ca7d0a5b3ee17e9770bccb9d4ca5cea5b2e65279768bf45b45e62aa5e51552ed8b1293c58539a2da2fcf6d1797aa9793d54bb5ec4a4ef614e67b1a31bdb45f9ada2f2d552f26aa976b58949dac29ccd634636b1a2fb5b05f95d82f2ad433256a196aa000000c0a4cadf52256fa8f2b7d4695,0x1d94ff9ba37d95d1b9cae8df5b746e6d0000007317e9f98bccfa54ca7d2a5b3ef17e9778bccb5ccca5ae65b28000003707f43b83e61ac6650d632d873293c39549a1dc1fceee0f976b1993b58cb5dcca4eee55267722913bb83f99dc1f2cd633266b196b39949d9caa4cce452267228f33b83f95dc1f2ad633256b196ab9949d5caa4cae452257228f2b914695,0x1d01ff8e80ff98000003a05fd9ac9e2cd64e76740bf9f593c4fac9ce70000007603f97989c4bcc4ce5e6a592f352797a81fc3c84e21e42670f252c879293c3c549a1ea07eef2138779099bbc94b1de4a4eef15267782913bd40fd9e4270cf213367929633c949d9e2a4ccf052267828f33d40fd5e4270af21335792962bc949d5e2a4caf052257828f2bc14695]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def routeWidths : Array Nat := #[21,23,25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def witness (k r e : Nat) : List Nat × Nat :=
  let word := ((routeData[k]!)[r]!).shiftRight (routeWidths[k]!*e) % (2^(routeWidths[k]!))
  ([word % 64, word.shiftRight 6 % 64,
    word.shiftRight 12 % 64], word.shiftRight 18)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def parentChecker (k r : Nat) : Bool :=
  checkParent edgeCount generatorCount actions (layer k r) (count (k+1))
    (layer (k+1)) (witness k r)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def generatorChecker (g : Nat) : Bool :=
  NumericPermutations.check 11 (values g) &&
    NumericPermutations.checkAction edgeCount pairs (values g) (actions g)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseEdges : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (List.range edgeCount)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def representative (k j : Nat) : Finset (Sym2 (Fin 11)) := represented (NumericPermutations.rawEdge (by decide) pairs) (layer k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def graph (k j : Nat) : SimpleGraph (Fin 11) := NumericPermutations.remainingGraph baseEdges (representative k j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def baseRows : Array Nat := #[2030,2029,2027,2023,1984,15,1951,1887,1759,1503,991]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sourceRows (k j u : Nat) : Nat := DeletionRows.remaining 11 (fun v => baseRows[v]!) (DeletionRows.row pairs (layer k j)) u



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock0 : CheckedBlocks.block (generatorChecker) 64 8 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock1 : CheckedBlocks.block (generatorChecker) 64 8 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock2 : CheckedBlocks.block (generatorChecker) 64 8 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock3 : CheckedBlocks.block (generatorChecker) 64 8 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock4 : CheckedBlocks.block (generatorChecker) 64 8 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock5 : CheckedBlocks.block (generatorChecker) 64 8 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock6 : CheckedBlocks.block (generatorChecker) 64 8 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGeneratorsBlock7 : CheckedBlocks.block (generatorChecker) 64 8 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allGenerators : (List.range 64).all (generatorChecker) = true := by
  apply CheckedBlocks.all_of_blocks (generatorChecker) 64 8 8 (by decide) (by decide)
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
theorem closedCoverage : checkCoverage edgeCount generatorCount depth actions count layer witness = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_⟩
  apply List.all_eq_true.mpr
  intro k hk
  have hk := List.mem_range.mp hk
  change k < 3 at hk
  interval_cases k
  · exact checkedLayer0
  · exact checkedLayer1
  · exact checkedLayer2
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
end Order11LowOrbit.A04115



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


namespace CrossObstruction
open Finset SimpleGraph

def crossCount {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : Finset V) : Nat :=
  ((s ×ˢ t).filter fun p => G.Adj p.1 p.2).card

def prodEmbedding {V W : Type*} (f : V ↪ W) : V × V ↪ W × W where
  toFun p := (f p.1, f p.2)
  inj' := by
    intro a b h
    exact Prod.ext (f.injective (congrArg Prod.fst h))
      (f.injective (congrArg Prod.snd h))

theorem crossCount_map_le {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V ↪ W) (hom : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (s t : Finset V) : crossCount G s t ≤ crossCount H (s.map f) (t.map f) := by
  have sub : (((s ×ˢ t).filter fun p => G.Adj p.1 p.2).map (prodEmbedding f)) ⊆
      (((s.map f) ×ˢ (t.map f)).filter fun p => H.Adj p.1 p.2) := by
    intro p hp
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_map.mp hp
    obtain ⟨huv,hadj⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_map.mpr ⟨u,hu,rfl⟩,mem_map.mpr ⟨v,hv,rfl⟩⟩,hom u v hadj⟩
  simpa only [card_map, crossCount] using card_le_card sub

theorem clique_pair_cross_bound {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V ↪ W) (hom : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (k overlap bound : Nat)
    (host_bound : ∀ a b : Finset W, H.IsNClique k a → H.IsNClique k b →
      (a ∩ b).card = overlap → crossCount H (a \ b) (b \ a) ≤ bound)
    {s t : Finset V} (hs : G.IsNClique k s) (ht : G.IsNClique k t)
    (hi : (s ∩ t).card = overlap) : crossCount G (s \ t) (t \ s) ≤ bound := by
  have hmap : G.map f ≤ H := by
    rw [map_le_iff_le_comap]
    exact hom
  have hb := host_bound (s.map f) (t.map f)
    (IsNClique.mono hmap hs.map) (IsNClique.mono hmap ht.map)
    (by simpa only [← Finset.map_inter, card_map] using hi)
  have hc := crossCount_map_le G H f hom (s \ t) (t \ s)
  rw [← Finset.map_sdiff, ← Finset.map_sdiff] at hb
  exact hc.trans hb

theorem no_embedding_clique_pair {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k overlap bound : Nat)
    (host_bound : ∀ a b : Finset W, H.IsNClique k a → H.IsNClique k b →
      (a ∩ b).card = overlap → crossCount H (a \ b) (b \ a) ≤ bound)
    {s t : Finset V} (hs : G.IsNClique k s) (ht : G.IsNClique k t)
    (hi : (s ∩ t).card = overlap) (large : bound < crossCount G (s \ t) (t \ s)) :
    ¬ ∃ f : V ↪ W, ∀ u v, G.Adj u v → H.Adj (f u) (f v) := by
  rintro ⟨f,hf⟩
  exact (Nat.not_lt_of_ge (clique_pair_cross_bound G H f hf k overlap bound
    host_bound hs ht hi)) large

def maskList (n mask : Nat) : List Nat := (List.range n).filter mask.testBit

def maskSet (n mask : Nat) : Finset Nat := (maskList n mask).toFinset

def listMask : List Nat → Nat
  | [] => 0
  | v::rest => 2^v ||| listMask rest

theorem listMask_bit (xs : List Nat) (v : Nat) :
    (listMask xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [listMask]
  | cons x xs ih =>
    rw [listMask, Nat.testBit_or, Nat.testBit_two_pow]
    rw [Bool.or_eq_true_iff, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem mem_maskSet (n mask v : Nat) :
    v ∈ maskSet n mask ↔ v < n ∧ mask.testBit v = true := by
  simp [maskSet, maskList]

theorem maskSet_and (n a b : Nat) : maskSet n (a &&& b) = maskSet n a ∩ maskSet n b := by
  ext v
  simp [mem_maskSet, Nat.testBit_and, and_assoc]
  exact fun hv _ _ => hv

def minusMask (n a b : Nat) : Nat := a &&& ((2^n-1) ^^^ b)

theorem maskSet_minus (n a b : Nat) :
    maskSet n (minusMask n a b) = maskSet n a \ maskSet n b := by
  ext v
  by_cases hv : v < n
  · simp [mem_maskSet, minusMask, Nat.testBit_and, Nat.testBit_xor, hv]
  · simp [mem_maskSet, hv]

theorem maskList_nodup (n mask : Nat) : (maskList n mask).Nodup :=
  (List.nodup_range (n := n)).filter _

theorem maskList_length (n mask : Nat) : (maskList n mask).length = (maskSet n mask).card :=
  (List.toFinset_card_of_nodup (maskList_nodup n mask)).symm

def rawCross (rows : Nat → Nat) (n a b : Nat) : Nat :=
  (((maskList n a) ×ˢ (maskList n b)).filter fun p => (rows p.1).testBit p.2).length

theorem rawCross_eq (G : SimpleGraph Nat) [DecidableRel G.Adj]
    (rows : Nat → Nat) (n a b : Nat)
    (edges : ∀ u v, u < n → v < n → (G.Adj u v ↔ (rows u).testBit v = true)) :
    rawCross rows n a b = crossCount G (maskSet n a) (maskSet n b) := by
  have heq : (((maskList n a) ×ˢ (maskList n b)).filter
      fun p => (rows p.1).testBit p.2).toFinset =
      (((maskSet n a) ×ˢ (maskSet n b)).filter fun p => G.Adj p.1 p.2) := by
    ext p
    rcases p with ⟨u,v⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_product, mem_filter, mem_product,
      maskSet]
    constructor
    · rintro ⟨⟨hu,hv⟩,he⟩
      exact ⟨⟨hu,hv⟩,(edges u v ((List.mem_filter.mp hu).1 |> List.mem_range.mp)
        ((List.mem_filter.mp hv).1 |> List.mem_range.mp)).mpr he⟩
    · rintro ⟨⟨hu,hv⟩,he⟩
      exact ⟨⟨hu,hv⟩,(edges u v ((List.mem_filter.mp hu).1 |> List.mem_range.mp)
        ((List.mem_filter.mp hv).1 |> List.mem_range.mp)).mp he⟩
  have hn := ((maskList_nodup n a).product (maskList_nodup n b)).filter
    (fun p => (rows p.1).testBit p.2)
  have hc := List.toFinset_card_of_nodup hn
  rw [heq] at hc
  exact hc.symm

end CrossObstruction


namespace CommonObstruction
open Finset SimpleGraph

def commonSet {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (domain s : Finset V) : Finset V :=
  domain.filter fun v => ∀ u ∈ s, G.Adj u v

theorem commonSet_map_le {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V ↪ W) (hom : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (domain : Finset V) (targetDomain : Finset W) (s : Finset V)
    (domain_sub : ∀ v ∈ domain, f v ∈ targetDomain) :
    (commonSet G domain s).card ≤ (commonSet H targetDomain (s.map f)).card := by
  have sub : (commonSet G domain s).map f ⊆ commonSet H targetDomain (s.map f) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    obtain ⟨hvd,hvadj⟩ := mem_filter.mp hv
    apply mem_filter.mpr
    refine ⟨domain_sub v hvd, ?_⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    exact hom u v (hvadj u hu)
  simpa only [card_map] using card_le_card sub

theorem no_embedding_common {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k bound : Nat)
    (host_bound : ∀ s : Finset W, H.IsNClique k s → (commonSet H univ s).card ≤ bound)
    {s : Finset V} (hs : G.IsNClique k s) (large : bound < (commonSet G univ s).card) :
    ¬ ∃ f : V ↪ W, ∀ u v, G.Adj u v → H.Adj (f u) (f v) := by
  rintro ⟨f,hom⟩
  have hmap : G.map f ≤ H := by
    rw [map_le_iff_le_comap]
    exact hom
  have hb := host_bound (s.map f) (IsNClique.mono hmap hs.map)
  have hc := commonSet_map_le G H f hom univ univ s (by simp)
  exact (Nat.not_lt_of_ge (hc.trans hb)) large

def commonMask (n : Nat) (rows : Nat → Nat) : List Nat → Nat
  | [] => 2^n-1
  | v::rest => rows v &&& commonMask n rows rest

theorem commonMask_bit (n : Nat) (rows : Nat → Nat) (xs : List Nat) (v : Nat) :
    (commonMask n rows xs).testBit v = true ↔
      v < n ∧ ∀ u ∈ xs, (rows u).testBit v = true := by
  induction xs with
  | nil => simp [commonMask]
  | cons u xs ih =>
    simp [commonMask, Nat.testBit_and, ih, and_assoc, and_left_comm, and_comm]

end CommonObstruction

namespace Order11LowHost
open CrossObstruction CommonObstruction Finset SimpleGraph
def rows : List Nat := [2097024, 2095228, 898042, 945654, 1367790, 1777502, 1304510, 327517, 767725, 1170933, 1272825, 1988283, 1936311, 1033679, 1552091, 1930199, 1767271, 1928555, 1767583, 1554735, 1039987]
def row (i : Nat) : Nat := rows.getD i 0
def target : SimpleGraph (Fin 21) where
  Adj i j := (row i.val).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel target.Adj := fun i j =>
  inferInstanceAs (Decidable ((row i.val).testBit j.val = true))
abbrev natTarget : SimpleGraph Nat := target.map Fin.valEmbedding
def rawAdj (u v : Nat) : Bool := (row u).testBit v

theorem nat_edges (u v : Nat) (h : natTarget.Adj u v) : rawAdj u v = true := by
  obtain ⟨a,b,hab,rfl,rfl⟩ := (map_adj Fin.valEmbedding target u v).mp h
  exact hab

theorem nat_edges_iff (u v : Nat) (hu : u < 21) (hv : v < 21) :
    natTarget.Adj u v ↔ (row u).testBit v = true := by
  constructor
  · exact nat_edges u v
  · intro h
    exact (map_adj Fin.valEmbedding target u v).mpr
      ⟨⟨u,hu⟩,⟨v,hv⟩,h,rfl,rfl⟩

theorem mask_common_eq (xs : List Nat) (hb : ∀ u ∈ xs, u < 21) :
    maskSet 21 (commonMask 21 row xs) = commonSet natTarget (range 21) xs.toFinset := by
  classical
  ext v
  rw [mem_maskSet, commonMask_bit, commonSet, mem_filter, mem_range]
  constructor
  · rintro ⟨hv,_,hall⟩
    refine ⟨hv,?_⟩
    intro u hu
    have hul : u ∈ xs := List.mem_toFinset.mp hu
    exact (nat_edges_iff u v (hb u hul) hv).mpr (hall u hul)
  · rintro ⟨hv,hall⟩
    refine ⟨hv,hv,?_⟩
    intro u hu
    exact (nat_edges_iff u v (hb u hu) hv).mp (hall u (List.mem_toFinset.mpr hu))

def accept (bound : Nat) (picked : List Nat) : Bool :=
  decide ((maskList 21 (commonMask 21 row picked)).length ≤ bound)

theorem common_bound_of_checked (k bound : Nat)
    (checked : BoolCliqueCover.check rawAdj (accept bound) k (List.range 21) [] = true)
    (s : Finset (Fin 21)) (hs : target.IsNClique k s) :
    (commonSet target univ s).card ≤ bound := by
  classical
  have sub : s.map Fin.valEmbedding ⊆ (List.range 21).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    simpa using a.isLt
  obtain ⟨out,ha,he⟩ := BoolCliqueCover.complete natTarget rawAdj nat_edges (accept bound) k
    (List.range 21) [] (s.map Fin.valEmbedding) checked sub hs.map
  have he' : out.toFinset = s.map Fin.valEmbedding := by simpa using he
  have hb : ∀ v ∈ out, v < 21 := by
    intro v hv
    have hm : v ∈ s.map Fin.valEmbedding := he' ▸ List.mem_toFinset.mpr hv
    obtain ⟨u,_,rfl⟩ := mem_map.mp hm
    exact u.isLt
  have hbound : (maskList 21 (commonMask 21 row out)).length ≤ bound := of_decide_eq_true ha
  rw [maskList_length,mask_common_eq out hb,he'] at hbound
  have hmap : ∀ u v, target.Adj u v → natTarget.Adj
      (Fin.valEmbedding u) (Fin.valEmbedding v) := by
    intro u v huv
    exact (map_adj Fin.valEmbedding target _ _).mpr ⟨u,v,huv,rfl,rfl⟩
  have hc := commonSet_map_le target natTarget Fin.valEmbedding hmap univ (range 21) s
    (by intro v _; exact mem_range.mpr v.isLt)
  exact hc.trans hbound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked6 : BoolCliqueCover.check rawAdj (accept 0) 6 (List.range 21) [] = true := by
  decide +kernel

theorem bound6 (s : Finset (Fin 21)) (hs : target.IsNClique 6 s) :
    (commonSet target univ s).card ≤ 0 := common_bound_of_checked 6 0 checked6 s hs

theorem target_cliqueFree7 : target.CliqueFree 7 := by
  classical
  intro s hs
  obtain ⟨v,hv⟩ : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; decide)
  have hb := bound6 (s.erase v) (hs.erase_of_mem hv)
  have he : commonSet target univ (s.erase v) = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
  have hm : v ∈ commonSet target univ (s.erase v) := by
    simp only [commonSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u hu
    exact hs.isClique (Finset.mem_erase.mp hu).2 hv (Finset.mem_erase.mp hu).1
  simpa only [he,Finset.notMem_empty] using hm

def originalRows : List Nat := [126, 1921, 1199105, 1151489, 729345, 319617, 792577, 1769506, 1329170, 925706, 823302, 106820, 156744, 1055280, 528676, 134184, 264344, 37524, 67424, 18128, 8588]
def rawHostAdj (v w : Nat) : Bool := (originalRows.getD v 0).testBit w

def host : SimpleGraph (Fin 21) := targetᶜ
instance : DecidableRel host.Adj := fun i j =>
  inferInstanceAs (Decidable ((targetᶜ).Adj i j))

set_option maxRecDepth 100000 in
theorem checked_triangles :
    BoolCliqueCover.check rawHostAdj (fun _ => false) 3 (List.range 21) [] = true := by
  decide +kernel

theorem edge_check : ∀ i j : Fin 21, host.Adj i j → rawHostAdj i.val j.val = true := by
  decide +kernel

theorem host_edges (v w : Nat) (h : (host.map Fin.valEmbedding).Adj v w) :
    rawHostAdj v w = true := by
  obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj Fin.valEmbedding host v w).mp h
  exact edge_check a b hab

theorem host_triangle_free : host.CliqueFree 3 := by
  intro s hs
  have sub : s.map Fin.valEmbedding ⊆ (List.range 21).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    simp only [List.mem_toFinset, List.mem_range]
    exact a.isLt
  obtain ⟨out,ha,_⟩ := BoolCliqueCover.complete (host.map Fin.valEmbedding)
    rawHostAdj host_edges (fun _ => false) 3 (List.range 21) []
    (s.map Fin.valEmbedding) checked_triangles sub hs.map
  cases ha

def encoded (mask : Nat) : SimpleGraph (Fin 21) where
  Adj i j := i ≠ j ∧ mask.testBit ((min i j).val*21+(max i j).val) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by intro i; simp⟩
instance (mask : Nat) : DecidableRel (encoded mask).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ mask.testBit ((min i j).val*21+(max i j).val) = true))
def mask0 : Nat := 36695986604860730732453308616399994785438343836763730505207114887327769591745532471124430138581648203055230

theorem encoded0_eq : host = encoded mask0 := by
  have h : ∀ i j : Fin 21, host.Adj i j ↔ (encoded mask0).Adj i j := by decide +kernel
  ext i j
  exact h i j
theorem encoded0_triangle_free : (encoded mask0).CliqueFree 3 := by
  rw [← encoded0_eq]
  exact host_triangle_free

end Order11LowHost
namespace Order11LowPair
open CrossObstruction Finset SimpleGraph
abbrev row := Order11LowHost.row
abbrev target := Order11LowHost.target
abbrev natTarget := Order11LowHost.natTarget
abbrev rawAdj := Order11LowHost.rawAdj
def listedMasks : List Nat := [37761, 20097, 319617, 103169, 206081, 626945, 631041, 729345, 1068545, 1132033, 1151489, 1163777, 1199105, 222209, 1262593, 1841153, 1460225, 1968129, 1675265, 1871873, 126, 794638, 299030, 593958, 106566, 626694, 823302, 630790, 827398, 280602, 657450, 155722, 411658, 919562, 417802, 925706, 1054770, 1097810, 1316882, 1329170, 1347602, 1359890, 1245282, 1579042, 1706018, 1642530, 1769506, 122946, 221250, 1163330, 1261634, 1841154, 1460226, 1968130, 1675266, 1871874, 8652, 33492, 37524, 299156, 66404, 70436, 594212, 33732, 41412, 99140, 106820, 37764, 103172, 626948, 631044, 17624, 19608, 280728, 132456, 9672, 25800, 140616, 156744, 1050224, 1052208, 1055280, 18128, 49872, 1066576, 1098320, 20112, 1068560, 67424, 197984, 1115744, 1246304, 206144, 1132096, 1163840, 222272, 1262656]
def accept (picked : List Nat) : Bool := listedMasks.contains (listMask picked)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cover_checked : BoolCliqueCover.check rawAdj accept 6 (List.range 21) [] = true := by
  decide +kernel

theorem nat_edges (u v : Nat) (h : natTarget.Adj u v) : rawAdj u v = true := by
  obtain ⟨a,b,hab,rfl,rfl⟩ := (map_adj Fin.valEmbedding target u v).mp h
  exact hab

theorem nat_edges_iff (u v : Nat) (hu : u < 21) (hv : v < 21) :
    natTarget.Adj u v ↔ (row u).testBit v = true := by
  constructor
  · exact nat_edges u v
  · intro h
    exact (map_adj Fin.valEmbedding target u v).mpr
      ⟨⟨u,hu⟩,⟨v,hv⟩,h,rfl,rfl⟩

theorem cover {s : Finset (Fin 21)} (hs : target.IsNClique 6 s) :
    ∃ a ∈ listedMasks, s.map Fin.valEmbedding = maskSet 21 a := by
  have sub : s.map Fin.valEmbedding ⊆ (List.range 21).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    simpa using a.isLt
  obtain ⟨out,ha,he⟩ := BoolCliqueCover.complete natTarget rawAdj nat_edges accept 6
    (List.range 21) [] (s.map Fin.valEmbedding) cover_checked sub hs.map
  have he' : out.toFinset = s.map Fin.valEmbedding := by simpa using he
  have hb : ∀ v ∈ out, v < 21 := by
    intro v hv
    have hm : v ∈ s.map Fin.valEmbedding := he' ▸ List.mem_toFinset.mpr hv
    obtain ⟨u,_,rfl⟩ := mem_map.mp hm
    exact u.isLt
  have hm : maskSet 21 (listMask out) = out.toFinset := by
    ext v
    simp only [mem_maskSet, listMask_bit, List.mem_toFinset]
    exact ⟨And.right,fun hv => ⟨hb v hv,hv⟩⟩
  exact ⟨listMask out,List.mem_of_elem_eq_true ha,he'.symm.trans hm.symm⟩

def pairRow (a : Nat) : Bool := listedMasks.all fun b =>
  if (maskList 21 (a &&& b)).length = 3 then
    decide (rawCross row 21 (minusMask 21 a b) (minusMask 21 b a) ≤ 5)
  else true

def pairCheck : Bool := listedMasks.all pairRow
def chunk0 : List Nat := [37761, 20097, 319617, 103169, 206081, 626945, 631041, 729345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0_checked : chunk0.all pairRow = true := by decide +kernel
def chunk1 : List Nat := [1068545, 1132033, 1151489, 1163777, 1199105, 222209, 1262593, 1841153]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1_checked : chunk1.all pairRow = true := by decide +kernel
def chunk2 : List Nat := [1460225, 1968129, 1675265, 1871873, 126, 794638, 299030, 593958]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2_checked : chunk2.all pairRow = true := by decide +kernel
def chunk3 : List Nat := [106566, 626694, 823302, 630790, 827398, 280602, 657450, 155722]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3_checked : chunk3.all pairRow = true := by decide +kernel
def chunk4 : List Nat := [411658, 919562, 417802, 925706, 1054770, 1097810, 1316882, 1329170]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4_checked : chunk4.all pairRow = true := by decide +kernel
def chunk5 : List Nat := [1347602, 1359890, 1245282, 1579042, 1706018, 1642530, 1769506, 122946]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5_checked : chunk5.all pairRow = true := by decide +kernel
def chunk6 : List Nat := [221250, 1163330, 1261634, 1841154, 1460226, 1968130, 1675266, 1871874]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6_checked : chunk6.all pairRow = true := by decide +kernel
def chunk7 : List Nat := [8652, 33492, 37524, 299156, 66404, 70436, 594212, 33732]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7_checked : chunk7.all pairRow = true := by decide +kernel
def chunk8 : List Nat := [41412, 99140, 106820, 37764, 103172, 626948, 631044, 17624]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk8_checked : chunk8.all pairRow = true := by decide +kernel
def chunk9 : List Nat := [19608, 280728, 132456, 9672, 25800, 140616, 156744, 1050224]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk9_checked : chunk9.all pairRow = true := by decide +kernel
def chunk10 : List Nat := [1052208, 1055280, 18128, 49872, 1066576, 1098320, 20112, 1068560]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk10_checked : chunk10.all pairRow = true := by decide +kernel
def chunk11 : List Nat := [67424, 197984, 1115744, 1246304, 206144, 1132096, 1163840, 222272]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk11_checked : chunk11.all pairRow = true := by decide +kernel
def chunk12 : List Nat := [1262656]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk12_checked : chunk12.all pairRow = true := by decide +kernel
def chunks : List (List Nat) := [chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12]
theorem listed_flatten : listedMasks = chunks.flatten := by decide +kernel

theorem chunks_checked : ∀ c ∈ chunks, c.all pairRow = true := by
  intro c hc
  change c ∈ ([chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12] : List (List Nat)) at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk0_checked
  · exact chunk1_checked
  · exact chunk2_checked
  · exact chunk3_checked
  · exact chunk4_checked
  · exact chunk5_checked
  · exact chunk6_checked
  · exact chunk7_checked
  · exact chunk8_checked
  · exact chunk9_checked
  · exact chunk10_checked
  · exact chunk11_checked
  · exact chunk12_checked

theorem pair_checked : pairCheck = true := by
  apply List.all_eq_true.mpr
  intro a ha
  rw [listed_flatten] at ha
  obtain ⟨c,hc,ha⟩ := List.mem_flatten.mp ha
  exact List.all_eq_true.mp (chunks_checked c hc) a ha

theorem pair_nat (a b : Nat) (ha : a ∈ listedMasks) (hb : b ∈ listedMasks)
    (hi : (maskSet 21 a ∩ maskSet 21 b).card = 3) :
    crossCount natTarget (maskSet 21 a \ maskSet 21 b) (maskSet 21 b \ maskSet 21 a) ≤ 5 := by
  classical
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp pair_checked a ha) b hb
  have hi' : (maskList 21 (a &&& b)).length = 3 := by
    rw [maskList_length, maskSet_and]
    exact hi
  rw [if_pos hi', decide_eq_true_eq] at hcheck
  rw [rawCross_eq natTarget row 21 _ _ nat_edges_iff, maskSet_minus, maskSet_minus] at hcheck
  exact hcheck

theorem pair_bound (s t : Finset (Fin 21))
    (hs : target.IsNClique 6 s) (ht : target.IsNClique 6 t)
    (hi : (s ∩ t).card = 3) : crossCount target (s \ t) (t \ s) ≤ 5 := by
  classical
  obtain ⟨a,ha,hsa⟩ := cover hs
  obtain ⟨b,hb,htb⟩ := cover ht
  have hib : (maskSet 21 a ∩ maskSet 21 b).card = 3 := by
    rw [← hsa, ← htb, ← Finset.map_inter, card_map]
    exact hi
  have bound := pair_nat a b ha hb hib
  have hmap : ∀ u v, target.Adj u v → natTarget.Adj
      (Fin.valEmbedding u) (Fin.valEmbedding v) := by
    intro u v huv
    exact (map_adj Fin.valEmbedding target _ _).mpr ⟨u,v,huv,rfl,rfl⟩
  have hc := crossCount_map_le target natTarget Fin.valEmbedding hmap (s \ t) (t \ s)
  rw [Finset.map_sdiff,Finset.map_sdiff,hsa,htb] at hc
  exact hc.trans bound

end Order11LowPair

namespace Order11LowLeaves
open Finset SimpleGraph CommonObstruction

def rowGraph (rows : List Nat) : SimpleGraph (Fin 11) where
  Adj i j := i ≠ j ∧ ((rows.getD i.val 0).testBit j.val = true ∨
    (rows.getD j.val 0).testBit i.val = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by intro i; simp⟩
instance (rows : List Nat) : DecidableRel (rowGraph rows).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((rows.getD i.val 0).testBit j.val = true ∨
    (rows.getD j.val 0).testBit i.val = true)))

theorem rowGraph_eq (G : SimpleGraph (Fin 11)) (rows : List Nat)
    (hrow : ∀ i j, G.Adj i j ↔ (rows.getD i.val 0).testBit j.val = true) :
    rowGraph rows = G := by
  ext i j
  constructor
  · rintro ⟨_,h|h⟩
    · exact (hrow i j).mpr h
    · exact G.symm.symm j i ((hrow j i).mpr h)
  · intro h
    exact ⟨G.ne_of_adj h, Or.inl ((hrow i j).mp h)⟩

def NoEmbed (G : SimpleGraph (Fin 11)) (H : SimpleGraph (Fin 21)) : Prop :=
  ¬ ∃ f : Fin 11 ↪ Fin 21, ∀ u v, G.Adj u v → H.Adj (f u) (f v)

theorem bad_of_rows (G : SimpleGraph (Fin 11)) (source : Nat → Nat)
    (hrow : ∀ u v : Fin 11, G.Adj u v ↔ (source u.val).testBit v.val = true)
    (rows : List Nat) (he : ∀ u : Fin 11, rows.getD u.val 0 = source u.val)
    (h : NoEmbed (rowGraph rows) Order11LowHost.target) :
    ¬ ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
      ∀ u v, G.Adj u v → Order11LowHost.target.Adj (f u) (f v) := by
  have hg : rowGraph rows = G := by
    apply rowGraph_eq
    intro u v
    rw [hrow u v, he u]
  have hn : NoEmbed G Order11LowHost.target := by
    rw [← hg]
    exact h
  rintro ⟨f,hf,ha⟩
  exact hn ⟨⟨f,hf⟩,ha⟩

def rows_A01415_0_0 : List Nat := [2016, 2012, 2010, 2006, 1998, 1, 1951, 1887, 1759, 1503, 991]
theorem reject_A01415_0_0 : NoEmbed (rowGraph rows_A01415_0_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A01415_0_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,4,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_0_0 : List Nat := [1922, 1921, 2040, 2036, 2028, 2012, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_0_0 : NoEmbed (rowGraph rows_A02504_0_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_0_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_1_0 : List Nat := [1920, 1920, 2040, 2036, 2028, 2012, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_1_0 : NoEmbed (rowGraph rows_A02504_1_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_1_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_1_1 : List Nat := [1794, 1921, 2040, 2036, 2028, 2012, 1980, 1918, 1791, 1535, 1023]
theorem reject_A02504_1_1 : NoEmbed (rowGraph rows_A02504_1_1) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_1_1) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_1_2 : List Nat := [1922, 1921, 2032, 2032, 2028, 2012, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_1_2 : NoEmbed (rowGraph rows_A02504_1_2) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_1_2) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_1_3 : List Nat := [1922, 1921, 1912, 2036, 2028, 2012, 1980, 1915, 1791, 1535, 1023]
theorem reject_A02504_1_3 : NoEmbed (rowGraph rows_A02504_1_3) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_1_3) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_1_4 : List Nat := [1922, 1921, 2040, 2036, 2028, 2012, 1980, 1663, 1663, 1535, 1023]
theorem reject_A02504_1_4 : NoEmbed (rowGraph rows_A02504_1_4) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_1_4) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_0 : List Nat := [1792, 1920, 2040, 2036, 2028, 2012, 1980, 1918, 1791, 1535, 1023]
theorem reject_A02504_2_0 : NoEmbed (rowGraph rows_A02504_2_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_1 : List Nat := [1538, 1921, 2040, 2036, 2028, 2012, 1980, 1918, 1790, 1535, 1023]
theorem reject_A02504_2_1 : NoEmbed (rowGraph rows_A02504_2_1) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_1) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_2 : List Nat := [1794, 1793, 2040, 2036, 2028, 2012, 1980, 1916, 1791, 1535, 1023]
theorem reject_A02504_2_2 : NoEmbed (rowGraph rows_A02504_2_2) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_2) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_3 : List Nat := [1794, 1665, 2040, 2036, 2028, 2012, 1980, 1918, 1789, 1535, 1023]
theorem reject_A02504_2_3 : NoEmbed (rowGraph rows_A02504_2_3) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_3) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_4 : List Nat := [1920, 1920, 2032, 2032, 2028, 2012, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_2_4 : NoEmbed (rowGraph rows_A02504_2_4) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_4) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_5 : List Nat := [1794, 1921, 2032, 2032, 2028, 2012, 1980, 1918, 1791, 1535, 1023]
theorem reject_A02504_2_5 : NoEmbed (rowGraph rows_A02504_2_5) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_5) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_6 : List Nat := [1922, 1921, 2016, 2032, 2024, 2012, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_2_6 : NoEmbed (rowGraph rows_A02504_2_6) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_6) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_7 : List Nat := [1920, 1920, 1912, 2036, 2028, 2012, 1980, 1915, 1791, 1535, 1023]
theorem reject_A02504_2_7 : NoEmbed (rowGraph rows_A02504_2_7) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_7) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_8 : List Nat := [1794, 1921, 1912, 2036, 2028, 2012, 1980, 1914, 1791, 1535, 1023]
theorem reject_A02504_2_8 : NoEmbed (rowGraph rows_A02504_2_8) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_8) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_9 : List Nat := [1922, 1921, 1904, 2032, 2028, 2012, 1980, 1915, 1791, 1535, 1023]
theorem reject_A02504_2_9 : NoEmbed (rowGraph rows_A02504_2_9) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_9) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_10 : List Nat := [1794, 1921, 1784, 2036, 2028, 2012, 1980, 1918, 1787, 1535, 1023]
theorem reject_A02504_2_10 : NoEmbed (rowGraph rows_A02504_2_10) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_10) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_11 : List Nat := [1922, 1921, 1656, 2036, 2028, 2012, 1980, 1915, 1787, 1535, 1023]
theorem reject_A02504_2_11 : NoEmbed (rowGraph rows_A02504_2_11) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_11) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_12 : List Nat := [1922, 1921, 1912, 1908, 2028, 2012, 1980, 1907, 1791, 1535, 1023]
theorem reject_A02504_2_12 : NoEmbed (rowGraph rows_A02504_2_12) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_12) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_13 : List Nat := [1922, 1921, 1912, 1780, 2028, 2012, 1980, 1915, 1783, 1535, 1023]
theorem reject_A02504_2_13 : NoEmbed (rowGraph rows_A02504_2_13) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_13) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_14 : List Nat := [1922, 1921, 2032, 2032, 1996, 1996, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_2_14 : NoEmbed (rowGraph rows_A02504_2_14) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_14) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_15 : List Nat := [1922, 1921, 2032, 2032, 1900, 2012, 1980, 1903, 1791, 1535, 1023]
theorem reject_A02504_2_15 : NoEmbed (rowGraph rows_A02504_2_15) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_15) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_16 : List Nat := [1920, 1920, 2040, 2036, 2028, 2012, 1980, 1663, 1663, 1535, 1023]
theorem reject_A02504_2_16 : NoEmbed (rowGraph rows_A02504_2_16) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_16) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_17 : List Nat := [1794, 1921, 2040, 2036, 2028, 2012, 1980, 1662, 1663, 1535, 1023]
theorem reject_A02504_2_17 : NoEmbed (rowGraph rows_A02504_2_17) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_17) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_18 : List Nat := [1922, 1921, 2032, 2032, 2028, 2012, 1980, 1663, 1663, 1535, 1023]
theorem reject_A02504_2_18 : NoEmbed (rowGraph rows_A02504_2_18) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_18) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_19 : List Nat := [1922, 1921, 1912, 2036, 2028, 2012, 1980, 1659, 1663, 1535, 1023]
theorem reject_A02504_2_19 : NoEmbed (rowGraph rows_A02504_2_19) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_19) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_20 : List Nat := [1922, 1921, 2040, 2036, 2028, 2012, 1980, 1151, 1663, 1407, 1023]
theorem reject_A02504_2_20 : NoEmbed (rowGraph rows_A02504_2_20) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_20) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_21 : List Nat := [1794, 1921, 2040, 2036, 2028, 2012, 1980, 1918, 1279, 1279, 1023]
theorem reject_A02504_2_21 : NoEmbed (rowGraph rows_A02504_2_21) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_21) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_22 : List Nat := [1922, 1921, 1912, 2036, 2028, 2012, 1980, 1915, 1279, 1279, 1023]
theorem reject_A02504_2_22 : NoEmbed (rowGraph rows_A02504_2_22) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_22) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_2_23 : List Nat := [1922, 1921, 2040, 2036, 2028, 2012, 1980, 1663, 1663, 511, 511]
theorem reject_A02504_2_23 : NoEmbed (rowGraph rows_A02504_2_23) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_2_23) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_0 : List Nat := [1536, 1920, 2040, 2036, 2028, 2012, 1980, 1918, 1790, 1535, 1023]
theorem reject_A02504_3_0 : NoEmbed (rowGraph rows_A02504_3_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_1 : List Nat := [1026, 1921, 2040, 2036, 2028, 2012, 1980, 1918, 1790, 1534, 1023]
theorem reject_A02504_3_1 : NoEmbed (rowGraph rows_A02504_3_1) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_1) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_2 : List Nat := [1792, 1792, 2040, 2036, 2028, 2012, 1980, 1916, 1791, 1535, 1023]
theorem reject_A02504_3_2 : NoEmbed (rowGraph rows_A02504_3_2) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_2) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_3 : List Nat := [1538, 1793, 2040, 2036, 2028, 2012, 1980, 1916, 1790, 1535, 1023]
theorem reject_A02504_3_3 : NoEmbed (rowGraph rows_A02504_3_3) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_3) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_4 : List Nat := [1792, 1664, 2040, 2036, 2028, 2012, 1980, 1918, 1789, 1535, 1023]
theorem reject_A02504_3_4 : NoEmbed (rowGraph rows_A02504_3_4) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_4) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_5 : List Nat := [1538, 1409, 2040, 2036, 2028, 2012, 1980, 1918, 1790, 1533, 1023]
theorem reject_A02504_3_5 : NoEmbed (rowGraph rows_A02504_3_5) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_5) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_6 : List Nat := [1792, 1920, 2032, 2032, 2028, 2012, 1980, 1918, 1791, 1535, 1023]
theorem reject_A02504_3_6 : NoEmbed (rowGraph rows_A02504_3_6) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_6) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_7 : List Nat := [1538, 1921, 2032, 2032, 2028, 2012, 1980, 1918, 1790, 1535, 1023]
theorem reject_A02504_3_7 : NoEmbed (rowGraph rows_A02504_3_7) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_7) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_8 : List Nat := [1794, 1793, 2032, 2032, 2028, 2012, 1980, 1916, 1791, 1535, 1023]
theorem reject_A02504_3_8 : NoEmbed (rowGraph rows_A02504_3_8) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_8) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_9 : List Nat := [1794, 1665, 2032, 2032, 2028, 2012, 1980, 1918, 1789, 1535, 1023]
theorem reject_A02504_3_9 : NoEmbed (rowGraph rows_A02504_3_9) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_9) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_10 : List Nat := [1920, 1920, 2016, 2032, 2024, 2012, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_3_10 : NoEmbed (rowGraph rows_A02504_3_10) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_10) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_11 : List Nat := [1794, 1921, 2016, 2032, 2024, 2012, 1980, 1918, 1791, 1535, 1023]
theorem reject_A02504_3_11 : NoEmbed (rowGraph rows_A02504_3_11) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_11) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_12 : List Nat := [1922, 1921, 1984, 2032, 2024, 2008, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_3_12 : NoEmbed (rowGraph rows_A02504_3_12) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_12) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_13 : List Nat := [1792, 1920, 1912, 2036, 2028, 2012, 1980, 1914, 1791, 1535, 1023]
theorem reject_A02504_3_13 : NoEmbed (rowGraph rows_A02504_3_13) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_13) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_14 : List Nat := [1538, 1921, 1912, 2036, 2028, 2012, 1980, 1914, 1790, 1535, 1023]
theorem reject_A02504_3_14 : NoEmbed (rowGraph rows_A02504_3_14) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_14) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_15 : List Nat := [1794, 1793, 1912, 2036, 2028, 2012, 1980, 1912, 1791, 1535, 1023]
theorem reject_A02504_3_15 : NoEmbed (rowGraph rows_A02504_3_15) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_15) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_16 : List Nat := [1794, 1665, 1912, 2036, 2028, 2012, 1980, 1914, 1789, 1535, 1023]
theorem reject_A02504_3_16 : NoEmbed (rowGraph rows_A02504_3_16) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_16) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_17 : List Nat := [1920, 1920, 1904, 2032, 2028, 2012, 1980, 1915, 1791, 1535, 1023]
theorem reject_A02504_3_17 : NoEmbed (rowGraph rows_A02504_3_17) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_17) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_18 : List Nat := [1794, 1921, 1904, 2032, 2028, 2012, 1980, 1914, 1791, 1535, 1023]
theorem reject_A02504_3_18 : NoEmbed (rowGraph rows_A02504_3_18) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_18) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_19 : List Nat := [1922, 1921, 1888, 2032, 2024, 2012, 1980, 1915, 1791, 1535, 1023]
theorem reject_A02504_3_19 : NoEmbed (rowGraph rows_A02504_3_19) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_19) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_20 : List Nat := [1792, 1920, 1784, 2036, 2028, 2012, 1980, 1918, 1787, 1535, 1023]
theorem reject_A02504_3_20 : NoEmbed (rowGraph rows_A02504_3_20) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_20) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_21 : List Nat := [1794, 1793, 1784, 2036, 2028, 2012, 1980, 1916, 1787, 1535, 1023]
theorem reject_A02504_3_21 : NoEmbed (rowGraph rows_A02504_3_21) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_21) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_22 : List Nat := [1794, 1921, 1776, 2032, 2028, 2012, 1980, 1918, 1787, 1535, 1023]
theorem reject_A02504_3_22 : NoEmbed (rowGraph rows_A02504_3_22) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_22) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_23 : List Nat := [1920, 1920, 1656, 2036, 2028, 2012, 1980, 1915, 1787, 1535, 1023]
theorem reject_A02504_3_23 : NoEmbed (rowGraph rows_A02504_3_23) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_23) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_24 : List Nat := [1794, 1921, 1656, 2036, 2028, 2012, 1980, 1914, 1787, 1535, 1023]
theorem reject_A02504_3_24 : NoEmbed (rowGraph rows_A02504_3_24) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_24) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_25 : List Nat := [1922, 1921, 1648, 2032, 2028, 2012, 1980, 1915, 1787, 1535, 1023]
theorem reject_A02504_3_25 : NoEmbed (rowGraph rows_A02504_3_25) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_25) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_26 : List Nat := [1538, 1921, 1528, 2036, 2028, 2012, 1980, 1918, 1790, 1531, 1023]
theorem reject_A02504_3_26 : NoEmbed (rowGraph rows_A02504_3_26) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_26) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_27 : List Nat := [1794, 1665, 1528, 2036, 2028, 2012, 1980, 1918, 1789, 1531, 1023]
theorem reject_A02504_3_27 : NoEmbed (rowGraph rows_A02504_3_27) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_27) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_28 : List Nat := [1794, 1921, 1272, 2036, 2028, 2012, 1980, 1918, 1787, 1531, 1023]
theorem reject_A02504_3_28 : NoEmbed (rowGraph rows_A02504_3_28) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_28) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_29 : List Nat := [1922, 1921, 1144, 2036, 2028, 2012, 1980, 1915, 1787, 1531, 1023]
theorem reject_A02504_3_29 : NoEmbed (rowGraph rows_A02504_3_29) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_29) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_30 : List Nat := [1922, 1921, 2016, 2016, 2016, 2012, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_3_30 : NoEmbed (rowGraph rows_A02504_3_30) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_30) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_31 : List Nat := [1922, 1921, 1656, 2020, 2020, 2012, 1980, 1915, 1787, 1535, 1023]
theorem reject_A02504_3_31 : NoEmbed (rowGraph rows_A02504_3_31) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_31) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_32 : List Nat := [1922, 1921, 2016, 2000, 2024, 2004, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_3_32 : NoEmbed (rowGraph rows_A02504_3_32) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_32) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_33 : List Nat := [1922, 1921, 2016, 1904, 2024, 2012, 1980, 1911, 1791, 1535, 1023]
theorem reject_A02504_3_33 : NoEmbed (rowGraph rows_A02504_3_33) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_33) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_34 : List Nat := [1920, 1920, 1912, 1908, 2028, 2012, 1980, 1907, 1791, 1535, 1023]
theorem reject_A02504_3_34 : NoEmbed (rowGraph rows_A02504_3_34) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_34) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_35 : List Nat := [1794, 1921, 1912, 1908, 2028, 2012, 1980, 1906, 1791, 1535, 1023]
theorem reject_A02504_3_35 : NoEmbed (rowGraph rows_A02504_3_35) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_35) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_36 : List Nat := [1922, 1921, 1904, 1904, 2028, 2012, 1980, 1907, 1791, 1535, 1023]
theorem reject_A02504_3_36 : NoEmbed (rowGraph rows_A02504_3_36) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_36) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_37 : List Nat := [1922, 1921, 1656, 1908, 2028, 2012, 1980, 1907, 1787, 1535, 1023]
theorem reject_A02504_3_37 : NoEmbed (rowGraph rows_A02504_3_37) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_37) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_38 : List Nat := [1920, 1920, 1912, 1780, 2028, 2012, 1980, 1915, 1783, 1535, 1023]
theorem reject_A02504_3_38 : NoEmbed (rowGraph rows_A02504_3_38) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_38) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_39 : List Nat := [1794, 1921, 1912, 1780, 2028, 2012, 1980, 1914, 1783, 1535, 1023]
theorem reject_A02504_3_39 : NoEmbed (rowGraph rows_A02504_3_39) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_39) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_40 : List Nat := [1922, 1921, 1904, 1776, 2028, 2012, 1980, 1915, 1783, 1535, 1023]
theorem reject_A02504_3_40 : NoEmbed (rowGraph rows_A02504_3_40) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_40) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_41 : List Nat := [1794, 1921, 1784, 1780, 2028, 2012, 1980, 1918, 1779, 1535, 1023]
theorem reject_A02504_3_41 : NoEmbed (rowGraph rows_A02504_3_41) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_41) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_42 : List Nat := [1794, 1921, 1784, 1524, 2028, 2012, 1980, 1918, 1787, 1527, 1023]
theorem reject_A02504_3_42 : NoEmbed (rowGraph rows_A02504_3_42) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_42) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_43 : List Nat := [1922, 1921, 1656, 1524, 2028, 2012, 1980, 1915, 1787, 1527, 1023]
theorem reject_A02504_3_43 : NoEmbed (rowGraph rows_A02504_3_43) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_43) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_44 : List Nat := [1920, 1920, 2032, 2032, 1996, 1996, 1980, 1919, 1791, 1535, 1023]
theorem reject_A02504_3_44 : NoEmbed (rowGraph rows_A02504_3_44) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_44) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_45 : List Nat := [1794, 1921, 2032, 2032, 1996, 1996, 1980, 1918, 1791, 1535, 1023]
theorem reject_A02504_3_45 : NoEmbed (rowGraph rows_A02504_3_45) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_45) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_46 : List Nat := [1922, 1921, 1904, 2032, 1996, 1996, 1980, 1915, 1791, 1535, 1023]
theorem reject_A02504_3_46 : NoEmbed (rowGraph rows_A02504_3_46) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_46) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_47 : List Nat := [1922, 1921, 1912, 1908, 1996, 1996, 1980, 1907, 1791, 1535, 1023]
theorem reject_A02504_3_47 : NoEmbed (rowGraph rows_A02504_3_47) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_47) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_48 : List Nat := [1922, 1921, 1912, 1780, 1996, 1996, 1980, 1915, 1783, 1535, 1023]
theorem reject_A02504_3_48 : NoEmbed (rowGraph rows_A02504_3_48) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A02504_3_48) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {2,3,4,6,9,10}) (t := {5,6,7,8,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_49 : List Nat := [1920, 1920, 2032, 2032, 1900, 2012, 1980, 1903, 1791, 1535, 1023]
theorem reject_A02504_3_49 : NoEmbed (rowGraph rows_A02504_3_49) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_49) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_50 : List Nat := [1794, 1921, 2032, 2032, 1900, 2012, 1980, 1902, 1791, 1535, 1023]
theorem reject_A02504_3_50 : NoEmbed (rowGraph rows_A02504_3_50) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_50) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_51 : List Nat := [1922, 1921, 1904, 2032, 1900, 2012, 1980, 1899, 1791, 1535, 1023]
theorem reject_A02504_3_51 : NoEmbed (rowGraph rows_A02504_3_51) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_51) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_52 : List Nat := [1922, 1921, 1912, 1908, 1900, 2012, 1980, 1891, 1791, 1535, 1023]
theorem reject_A02504_3_52 : NoEmbed (rowGraph rows_A02504_3_52) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_52) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_53 : List Nat := [1794, 1921, 2032, 2032, 1772, 2012, 1980, 1918, 1775, 1535, 1023]
theorem reject_A02504_3_53 : NoEmbed (rowGraph rows_A02504_3_53) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_53) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_54 : List Nat := [1922, 1921, 1904, 2032, 1772, 2012, 1980, 1915, 1775, 1535, 1023]
theorem reject_A02504_3_54 : NoEmbed (rowGraph rows_A02504_3_54) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_54) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_55 : List Nat := [1922, 1921, 1912, 1908, 1772, 2012, 1980, 1907, 1775, 1535, 1023]
theorem reject_A02504_3_55 : NoEmbed (rowGraph rows_A02504_3_55) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_55) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_56 : List Nat := [1922, 1921, 1912, 1780, 1516, 2012, 1980, 1915, 1783, 1519, 1023]
theorem reject_A02504_3_56 : NoEmbed (rowGraph rows_A02504_3_56) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A02504_3_56) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {2,3,4,5,6,10}) (t := {5,6,7,8,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_57 : List Nat := [1922, 1921, 2016, 2032, 2024, 1948, 1948, 1919, 1791, 1535, 1023]
theorem reject_A02504_3_57 : NoEmbed (rowGraph rows_A02504_3_57) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_57) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_58 : List Nat := [1922, 1921, 2016, 2032, 2024, 1884, 1980, 1887, 1791, 1535, 1023]
theorem reject_A02504_3_58 : NoEmbed (rowGraph rows_A02504_3_58) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_58) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_59 : List Nat := [1922, 1921, 2032, 2032, 1996, 1996, 1852, 1855, 1791, 1535, 1023]
theorem reject_A02504_3_59 : NoEmbed (rowGraph rows_A02504_3_59) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A02504_3_59) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {2,4,6,8,9,10}) (t := {3,5,7,8,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_60 : List Nat := [1792, 1920, 2040, 2036, 2028, 2012, 1980, 1662, 1663, 1535, 1023]
theorem reject_A02504_3_60 : NoEmbed (rowGraph rows_A02504_3_60) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_60) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_61 : List Nat := [1538, 1921, 2040, 2036, 2028, 2012, 1980, 1662, 1662, 1535, 1023]
theorem reject_A02504_3_61 : NoEmbed (rowGraph rows_A02504_3_61) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_61) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_62 : List Nat := [1794, 1793, 2040, 2036, 2028, 2012, 1980, 1660, 1663, 1535, 1023]
theorem reject_A02504_3_62 : NoEmbed (rowGraph rows_A02504_3_62) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_62) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_63 : List Nat := [1794, 1665, 2040, 2036, 2028, 2012, 1980, 1662, 1661, 1535, 1023]
theorem reject_A02504_3_63 : NoEmbed (rowGraph rows_A02504_3_63) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_63) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_64 : List Nat := [1920, 1920, 2032, 2032, 2028, 2012, 1980, 1663, 1663, 1535, 1023]
theorem reject_A02504_3_64 : NoEmbed (rowGraph rows_A02504_3_64) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_64) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_65 : List Nat := [1794, 1921, 2032, 2032, 2028, 2012, 1980, 1662, 1663, 1535, 1023]
theorem reject_A02504_3_65 : NoEmbed (rowGraph rows_A02504_3_65) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_65) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_66 : List Nat := [1922, 1921, 2016, 2032, 2024, 2012, 1980, 1663, 1663, 1535, 1023]
theorem reject_A02504_3_66 : NoEmbed (rowGraph rows_A02504_3_66) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_66) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_67 : List Nat := [1920, 1920, 1912, 2036, 2028, 2012, 1980, 1659, 1663, 1535, 1023]
theorem reject_A02504_3_67 : NoEmbed (rowGraph rows_A02504_3_67) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_67) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_68 : List Nat := [1794, 1921, 1912, 2036, 2028, 2012, 1980, 1658, 1663, 1535, 1023]
theorem reject_A02504_3_68 : NoEmbed (rowGraph rows_A02504_3_68) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_68) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_69 : List Nat := [1922, 1921, 1904, 2032, 2028, 2012, 1980, 1659, 1663, 1535, 1023]
theorem reject_A02504_3_69 : NoEmbed (rowGraph rows_A02504_3_69) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_69) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_70 : List Nat := [1794, 1921, 1784, 2036, 2028, 2012, 1980, 1662, 1659, 1535, 1023]
theorem reject_A02504_3_70 : NoEmbed (rowGraph rows_A02504_3_70) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_70) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_71 : List Nat := [1922, 1921, 1656, 2036, 2028, 2012, 1980, 1659, 1659, 1535, 1023]
theorem reject_A02504_3_71 : NoEmbed (rowGraph rows_A02504_3_71) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_71) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_72 : List Nat := [1922, 1921, 1912, 1908, 2028, 2012, 1980, 1651, 1663, 1535, 1023]
theorem reject_A02504_3_72 : NoEmbed (rowGraph rows_A02504_3_72) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_72) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_73 : List Nat := [1922, 1921, 1912, 1780, 2028, 2012, 1980, 1659, 1655, 1535, 1023]
theorem reject_A02504_3_73 : NoEmbed (rowGraph rows_A02504_3_73) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_73) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_74 : List Nat := [1922, 1921, 2032, 2032, 1996, 1996, 1980, 1663, 1663, 1535, 1023]
theorem reject_A02504_3_74 : NoEmbed (rowGraph rows_A02504_3_74) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A02504_3_74) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {2,4,6,7,9,10}) (t := {3,5,6,8,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_75 : List Nat := [1922, 1921, 2032, 2032, 1900, 2012, 1980, 1647, 1663, 1535, 1023]
theorem reject_A02504_3_75 : NoEmbed (rowGraph rows_A02504_3_75) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_75) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_76 : List Nat := [1538, 1921, 2040, 2036, 2028, 2012, 1980, 1406, 1790, 1407, 1023]
theorem reject_A02504_3_76 : NoEmbed (rowGraph rows_A02504_3_76) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_76) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_77 : List Nat := [1794, 1665, 2040, 2036, 2028, 2012, 1980, 1406, 1789, 1407, 1023]
theorem reject_A02504_3_77 : NoEmbed (rowGraph rows_A02504_3_77) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_77) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_78 : List Nat := [1794, 1921, 1784, 2036, 2028, 2012, 1980, 1406, 1787, 1407, 1023]
theorem reject_A02504_3_78 : NoEmbed (rowGraph rows_A02504_3_78) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_78) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_79 : List Nat := [1922, 1921, 1656, 2036, 2028, 2012, 1980, 1403, 1787, 1407, 1023]
theorem reject_A02504_3_79 : NoEmbed (rowGraph rows_A02504_3_79) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_79) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_80 : List Nat := [1922, 1921, 1912, 1780, 2028, 2012, 1980, 1403, 1783, 1407, 1023]
theorem reject_A02504_3_80 : NoEmbed (rowGraph rows_A02504_3_80) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_80) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_81 : List Nat := [1920, 1920, 2040, 2036, 2028, 2012, 1980, 1151, 1663, 1407, 1023]
theorem reject_A02504_3_81 : NoEmbed (rowGraph rows_A02504_3_81) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_81) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_82 : List Nat := [1794, 1921, 2040, 2036, 2028, 2012, 1980, 1150, 1663, 1407, 1023]
theorem reject_A02504_3_82 : NoEmbed (rowGraph rows_A02504_3_82) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_82) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_83 : List Nat := [898, 1921, 2040, 2036, 2028, 2012, 1980, 1151, 1663, 1407, 1022]
theorem reject_A02504_3_83 : NoEmbed (rowGraph rows_A02504_3_83) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_83) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_84 : List Nat := [1922, 1921, 2032, 2032, 2028, 2012, 1980, 1151, 1663, 1407, 1023]
theorem reject_A02504_3_84 : NoEmbed (rowGraph rows_A02504_3_84) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_84) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_85 : List Nat := [1922, 1921, 1912, 2036, 2028, 2012, 1980, 1147, 1663, 1407, 1023]
theorem reject_A02504_3_85 : NoEmbed (rowGraph rows_A02504_3_85) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_85) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_86 : List Nat := [1922, 1921, 1016, 2036, 2028, 2012, 1980, 1151, 1663, 1407, 1019]
theorem reject_A02504_3_86 : NoEmbed (rowGraph rows_A02504_3_86) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_86) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_87 : List Nat := [1922, 1921, 2040, 2036, 2028, 2012, 1980, 127, 1663, 1407, 895]
theorem reject_A02504_3_87 : NoEmbed (rowGraph rows_A02504_3_87) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_87) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_88 : List Nat := [1792, 1920, 2040, 2036, 2028, 2012, 1980, 1918, 1279, 1279, 1023]
theorem reject_A02504_3_88 : NoEmbed (rowGraph rows_A02504_3_88) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_88) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_89 : List Nat := [1794, 1793, 2040, 2036, 2028, 2012, 1980, 1916, 1279, 1279, 1023]
theorem reject_A02504_3_89 : NoEmbed (rowGraph rows_A02504_3_89) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_89) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_90 : List Nat := [1794, 1921, 2032, 2032, 2028, 2012, 1980, 1918, 1279, 1279, 1023]
theorem reject_A02504_3_90 : NoEmbed (rowGraph rows_A02504_3_90) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_90) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_91 : List Nat := [1920, 1920, 1912, 2036, 2028, 2012, 1980, 1915, 1279, 1279, 1023]
theorem reject_A02504_3_91 : NoEmbed (rowGraph rows_A02504_3_91) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_91) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_92 : List Nat := [1794, 1921, 1912, 2036, 2028, 2012, 1980, 1914, 1279, 1279, 1023]
theorem reject_A02504_3_92 : NoEmbed (rowGraph rows_A02504_3_92) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_92) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_93 : List Nat := [1922, 1921, 1904, 2032, 2028, 2012, 1980, 1915, 1279, 1279, 1023]
theorem reject_A02504_3_93 : NoEmbed (rowGraph rows_A02504_3_93) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_93) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_94 : List Nat := [1794, 1921, 1784, 2036, 2028, 2012, 1980, 1918, 1275, 1279, 1023]
theorem reject_A02504_3_94 : NoEmbed (rowGraph rows_A02504_3_94) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_94) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_95 : List Nat := [1922, 1921, 1912, 1908, 2028, 2012, 1980, 1907, 1279, 1279, 1023]
theorem reject_A02504_3_95 : NoEmbed (rowGraph rows_A02504_3_95) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_95) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_96 : List Nat := [1922, 1921, 2032, 2032, 1900, 2012, 1980, 1903, 1279, 1279, 1023]
theorem reject_A02504_3_96 : NoEmbed (rowGraph rows_A02504_3_96) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A02504_3_96) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {2,4,5,6,8,10}) (t := {3,5,6,7,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_97 : List Nat := [1794, 1921, 2040, 2036, 2028, 2012, 1980, 1662, 1151, 1279, 1023]
theorem reject_A02504_3_97 : NoEmbed (rowGraph rows_A02504_3_97) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_97) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_98 : List Nat := [1922, 1921, 1912, 2036, 2028, 2012, 1980, 1659, 1151, 1279, 1023]
theorem reject_A02504_3_98 : NoEmbed (rowGraph rows_A02504_3_98) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_98) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_99 : List Nat := [1922, 1921, 2040, 2036, 2028, 2012, 1980, 1151, 1151, 1151, 1023]
theorem reject_A02504_3_99 : NoEmbed (rowGraph rows_A02504_3_99) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_99) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_100 : List Nat := [1922, 1921, 2040, 2036, 2028, 2012, 1980, 1151, 639, 1407, 767]
theorem reject_A02504_3_100 : NoEmbed (rowGraph rows_A02504_3_100) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_100) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_101 : List Nat := [1538, 1921, 2040, 2036, 2028, 2012, 1980, 1918, 1790, 511, 511]
theorem reject_A02504_3_101 : NoEmbed (rowGraph rows_A02504_3_101) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_101) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_102 : List Nat := [1794, 1665, 2040, 2036, 2028, 2012, 1980, 1918, 1789, 511, 511]
theorem reject_A02504_3_102 : NoEmbed (rowGraph rows_A02504_3_102) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_102) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_103 : List Nat := [1794, 1921, 1784, 2036, 2028, 2012, 1980, 1918, 1787, 511, 511]
theorem reject_A02504_3_103 : NoEmbed (rowGraph rows_A02504_3_103) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_103) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_104 : List Nat := [1922, 1921, 1656, 2036, 2028, 2012, 1980, 1915, 1787, 511, 511]
theorem reject_A02504_3_104 : NoEmbed (rowGraph rows_A02504_3_104) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_104) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_105 : List Nat := [1922, 1921, 1912, 1780, 2028, 2012, 1980, 1915, 1783, 511, 511]
theorem reject_A02504_3_105 : NoEmbed (rowGraph rows_A02504_3_105) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A02504_3_105) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {2,3,4,5,6,9}) (t := {4,5,6,7,8,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_106 : List Nat := [1920, 1920, 2040, 2036, 2028, 2012, 1980, 1663, 1663, 511, 511]
theorem reject_A02504_3_106 : NoEmbed (rowGraph rows_A02504_3_106) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_106) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_107 : List Nat := [1794, 1921, 2040, 2036, 2028, 2012, 1980, 1662, 1663, 511, 511]
theorem reject_A02504_3_107 : NoEmbed (rowGraph rows_A02504_3_107) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_107) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_108 : List Nat := [1922, 1921, 2032, 2032, 2028, 2012, 1980, 1663, 1663, 511, 511]
theorem reject_A02504_3_108 : NoEmbed (rowGraph rows_A02504_3_108) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A02504_3_108) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {2,4,5,6,7,9}) (t := {3,4,5,6,8,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A02504_3_109 : List Nat := [1922, 1921, 1912, 2036, 2028, 2012, 1980, 1659, 1663, 511, 511]
theorem reject_A02504_3_109 : NoEmbed (rowGraph rows_A02504_3_109) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A02504_3_109) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {2,3,4,5,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A03215_0_0 : List Nat := [2022, 2021, 2019, 2000, 1992, 7, 1951, 1887, 1759, 1503, 991]
theorem reject_A03215_0_0 : NoEmbed (rowGraph rows_A03215_0_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A03215_0_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A03404_0_0 : List Nat := [1926, 1925, 1923, 2032, 2024, 2008, 1976, 1919, 1791, 1535, 1023]
theorem reject_A03404_0_0 : NoEmbed (rowGraph rows_A03404_0_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A03404_0_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A03404_1_0 : List Nat := [1924, 1924, 1923, 2032, 2024, 2008, 1976, 1919, 1791, 1535, 1023]
theorem reject_A03404_1_0 : NoEmbed (rowGraph rows_A03404_1_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A03404_1_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A03404_1_1 : List Nat := [1798, 1925, 1923, 2032, 2024, 2008, 1976, 1918, 1791, 1535, 1023]
theorem reject_A03404_1_1 : NoEmbed (rowGraph rows_A03404_1_1) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A03404_1_1) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A03404_1_2 : List Nat := [1926, 1925, 1923, 2016, 2016, 2008, 1976, 1919, 1791, 1535, 1023]
theorem reject_A03404_1_2 : NoEmbed (rowGraph rows_A03404_1_2) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A03404_1_2) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A03404_1_3 : List Nat := [1926, 1925, 1923, 1904, 2024, 2008, 1976, 1911, 1791, 1535, 1023]
theorem reject_A03404_1_3 : NoEmbed (rowGraph rows_A03404_1_3) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A03404_1_3) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A03404_1_4 : List Nat := [1926, 1925, 1923, 2032, 2024, 2008, 1976, 1663, 1663, 1535, 1023]
theorem reject_A03404_1_4 : NoEmbed (rowGraph rows_A03404_1_4) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A03404_1_4) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {3,4,5,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_0_0 : List Nat := [2030, 2029, 2027, 2023, 1984, 15, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_0_0 : NoEmbed (rowGraph rows_A04115_0_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_0_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_1_0 : List Nat := [2028, 2028, 2027, 2023, 1984, 15, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_1_0 : NoEmbed (rowGraph rows_A04115_1_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_1_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_1_1 : List Nat := [1998, 2029, 2027, 2023, 1984, 14, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_1_1 : NoEmbed (rowGraph rows_A04115_1_1) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_1_1) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_1_2 : List Nat := [1966, 2029, 2027, 2023, 1984, 15, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_1_2 : NoEmbed (rowGraph rows_A04115_1_2) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_1_2) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_1_3 : List Nat := [2030, 2029, 2027, 2023, 1920, 15, 1935, 1887, 1759, 1503, 991]
theorem reject_A04115_1_3 : NoEmbed (rowGraph rows_A04115_1_3) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_1_3) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_1_4 : List Nat := [2030, 2029, 2027, 2023, 1984, 15, 1823, 1823, 1759, 1503, 991]
theorem reject_A04115_1_4 : NoEmbed (rowGraph rows_A04115_1_4) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_1_4) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_0 : List Nat := [2024, 2028, 2026, 2023, 1984, 15, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_2_0 : NoEmbed (rowGraph rows_A04115_2_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_1 : List Nat := [1996, 2028, 2027, 2023, 1984, 14, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_2_1 : NoEmbed (rowGraph rows_A04115_2_1) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_1) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_2 : List Nat := [1964, 2028, 2027, 2023, 1984, 15, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_2_2 : NoEmbed (rowGraph rows_A04115_2_2) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_2) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_3 : List Nat := [1934, 2029, 2027, 2023, 1984, 14, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_2_3 : NoEmbed (rowGraph rows_A04115_2_3) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_3) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_4 : List Nat := [1838, 2029, 2027, 2023, 1984, 15, 1950, 1886, 1759, 1503, 991]
theorem reject_A04115_2_4 : NoEmbed (rowGraph rows_A04115_2_4) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_4) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_5 : List Nat := [1998, 1997, 2027, 2023, 1984, 12, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_2_5 : NoEmbed (rowGraph rows_A04115_2_5) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_5) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_6 : List Nat := [1998, 1965, 2027, 2023, 1984, 14, 1949, 1887, 1759, 1503, 991]
theorem reject_A04115_2_6 : NoEmbed (rowGraph rows_A04115_2_6) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_6) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_7 : List Nat := [1966, 1965, 2027, 2023, 1984, 15, 1948, 1887, 1759, 1503, 991]
theorem reject_A04115_2_7 : NoEmbed (rowGraph rows_A04115_2_7) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_7) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_8 : List Nat := [1966, 1901, 2027, 2023, 1984, 15, 1950, 1885, 1759, 1503, 991]
theorem reject_A04115_2_8 : NoEmbed (rowGraph rows_A04115_2_8) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_8) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_9 : List Nat := [2028, 2028, 2019, 2019, 1984, 15, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_2_9 : NoEmbed (rowGraph rows_A04115_2_9) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_9) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_10 : List Nat := [2028, 2028, 1995, 2023, 1984, 11, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_2_10 : NoEmbed (rowGraph rows_A04115_2_10) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_10) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_11 : List Nat := [2028, 2028, 1963, 2023, 1984, 15, 1947, 1887, 1759, 1503, 991]
theorem reject_A04115_2_11 : NoEmbed (rowGraph rows_A04115_2_11) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_11) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_12 : List Nat := [2028, 2028, 2027, 2023, 1920, 15, 1935, 1887, 1759, 1503, 991]
theorem reject_A04115_2_12 : NoEmbed (rowGraph rows_A04115_2_12) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_12) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_13 : List Nat := [1998, 2029, 2027, 2023, 1920, 14, 1935, 1887, 1759, 1503, 991]
theorem reject_A04115_2_13 : NoEmbed (rowGraph rows_A04115_2_13) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_13) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_14 : List Nat := [1966, 2029, 2027, 2023, 1920, 15, 1934, 1887, 1759, 1503, 991]
theorem reject_A04115_2_14 : NoEmbed (rowGraph rows_A04115_2_14) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_14) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_15 : List Nat := [1966, 2029, 2027, 2023, 1856, 15, 1950, 1871, 1759, 1503, 991]
theorem reject_A04115_2_15 : NoEmbed (rowGraph rows_A04115_2_15) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_15) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_16 : List Nat := [2030, 2029, 2027, 2023, 1792, 15, 1935, 1871, 1759, 1503, 991]
theorem reject_A04115_2_16 : NoEmbed (rowGraph rows_A04115_2_16) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_16) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_17 : List Nat := [2028, 2028, 2027, 2023, 1984, 15, 1823, 1823, 1759, 1503, 991]
theorem reject_A04115_2_17 : NoEmbed (rowGraph rows_A04115_2_17) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_17) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_18 : List Nat := [1998, 2029, 2027, 2023, 1984, 14, 1823, 1823, 1759, 1503, 991]
theorem reject_A04115_2_18 : NoEmbed (rowGraph rows_A04115_2_18) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_18) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_19 : List Nat := [1966, 2029, 2027, 2023, 1984, 15, 1822, 1823, 1759, 1503, 991]
theorem reject_A04115_2_19 : NoEmbed (rowGraph rows_A04115_2_19) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_19) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_20 : List Nat := [2030, 2029, 2027, 2023, 1920, 15, 1807, 1823, 1759, 1503, 991]
theorem reject_A04115_2_20 : NoEmbed (rowGraph rows_A04115_2_20) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_20) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_21 : List Nat := [2030, 2029, 2027, 2023, 1984, 15, 1567, 1823, 1695, 1503, 991]
theorem reject_A04115_2_21 : NoEmbed (rowGraph rows_A04115_2_21) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_21) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_22 : List Nat := [1966, 2029, 2027, 2023, 1984, 15, 1950, 1631, 1631, 1503, 991]
theorem reject_A04115_2_22 : NoEmbed (rowGraph rows_A04115_2_22) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_22) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_23 : List Nat := [2030, 2029, 2027, 2023, 1920, 15, 1935, 1631, 1631, 1503, 991]
theorem reject_A04115_2_23 : NoEmbed (rowGraph rows_A04115_2_23) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_23) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_2_24 : List Nat := [2030, 2029, 2027, 2023, 1984, 15, 1823, 1823, 1247, 1247, 991]
theorem reject_A04115_2_24 : NoEmbed (rowGraph rows_A04115_2_24) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_2_24) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_0 : List Nat := [2016, 2028, 2026, 2022, 1984, 15, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_0 : NoEmbed (rowGraph rows_A04115_3_0) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_0) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_1 : List Nat := [1992, 2028, 2026, 2023, 1984, 14, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_1 : NoEmbed (rowGraph rows_A04115_3_1) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_1) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_2 : List Nat := [1960, 2028, 2026, 2023, 1984, 15, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_3_2 : NoEmbed (rowGraph rows_A04115_3_2) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_2) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_3 : List Nat := [1932, 2028, 2027, 2023, 1984, 14, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_3_3 : NoEmbed (rowGraph rows_A04115_3_3) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_3) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_4 : List Nat := [1836, 2028, 2027, 2023, 1984, 15, 1950, 1886, 1759, 1503, 991]
theorem reject_A04115_3_4 : NoEmbed (rowGraph rows_A04115_3_4) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_4) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_5 : List Nat := [1806, 2029, 2027, 2023, 1984, 14, 1950, 1886, 1759, 1503, 991]
theorem reject_A04115_3_5 : NoEmbed (rowGraph rows_A04115_3_5) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_5) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_6 : List Nat := [1582, 2029, 2027, 2023, 1984, 15, 1950, 1886, 1758, 1503, 991]
theorem reject_A04115_3_6 : NoEmbed (rowGraph rows_A04115_3_6) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_6) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_7 : List Nat := [2024, 2024, 2024, 2023, 1984, 15, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_7 : NoEmbed (rowGraph rows_A04115_3_7) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_7) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_8 : List Nat := [1934, 2025, 2025, 2023, 1984, 14, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_3_8 : NoEmbed (rowGraph rows_A04115_3_8) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_8) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_9 : List Nat := [1838, 2025, 2025, 2023, 1984, 15, 1950, 1886, 1759, 1503, 991]
theorem reject_A04115_3_9 : NoEmbed (rowGraph rows_A04115_3_9) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_9) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_10 : List Nat := [2024, 2020, 2026, 2021, 1984, 15, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_10 : NoEmbed (rowGraph rows_A04115_3_10) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_10) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_11 : List Nat := [2024, 1996, 2026, 2023, 1984, 13, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_11 : NoEmbed (rowGraph rows_A04115_3_11) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_11) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_12 : List Nat := [1996, 1996, 2027, 2023, 1984, 12, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_12 : NoEmbed (rowGraph rows_A04115_3_12) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_12) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_13 : List Nat := [1934, 1997, 2027, 2023, 1984, 12, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_3_13 : NoEmbed (rowGraph rows_A04115_3_13) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_13) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_14 : List Nat := [1838, 1997, 2027, 2023, 1984, 13, 1950, 1886, 1759, 1503, 991]
theorem reject_A04115_3_14 : NoEmbed (rowGraph rows_A04115_3_14) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_14) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_15 : List Nat := [2024, 1964, 2026, 2023, 1984, 15, 1949, 1887, 1759, 1503, 991]
theorem reject_A04115_3_15 : NoEmbed (rowGraph rows_A04115_3_15) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_15) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_16 : List Nat := [1996, 1964, 2027, 2023, 1984, 14, 1949, 1887, 1759, 1503, 991]
theorem reject_A04115_3_16 : NoEmbed (rowGraph rows_A04115_3_16) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_16) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_17 : List Nat := [1964, 1964, 2027, 2023, 1984, 15, 1948, 1887, 1759, 1503, 991]
theorem reject_A04115_3_17 : NoEmbed (rowGraph rows_A04115_3_17) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_17) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_18 : List Nat := [1934, 1965, 2027, 2023, 1984, 14, 1948, 1887, 1759, 1503, 991]
theorem reject_A04115_3_18 : NoEmbed (rowGraph rows_A04115_3_18) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_18) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_19 : List Nat := [1838, 1965, 2027, 2023, 1984, 15, 1948, 1886, 1759, 1503, 991]
theorem reject_A04115_3_19 : NoEmbed (rowGraph rows_A04115_3_19) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_19) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_20 : List Nat := [1964, 1900, 2027, 2023, 1984, 15, 1950, 1885, 1759, 1503, 991]
theorem reject_A04115_3_20 : NoEmbed (rowGraph rows_A04115_3_20) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_20) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_21 : List Nat := [1934, 1901, 2027, 2023, 1984, 14, 1950, 1885, 1759, 1503, 991]
theorem reject_A04115_3_21 : NoEmbed (rowGraph rows_A04115_3_21) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_21) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_22 : List Nat := [1838, 1773, 2027, 2023, 1984, 15, 1950, 1886, 1757, 1503, 991]
theorem reject_A04115_3_22 : NoEmbed (rowGraph rows_A04115_3_22) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_22) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_23 : List Nat := [1996, 2028, 2019, 2019, 1984, 14, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_23 : NoEmbed (rowGraph rows_A04115_3_23) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_23) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_24 : List Nat := [1964, 2028, 2019, 2019, 1984, 15, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_3_24 : NoEmbed (rowGraph rows_A04115_3_24) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_24) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_25 : List Nat := [1998, 1997, 2019, 2019, 1984, 12, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_25 : NoEmbed (rowGraph rows_A04115_3_25) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_25) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_26 : List Nat := [1998, 1965, 2019, 2019, 1984, 14, 1949, 1887, 1759, 1503, 991]
theorem reject_A04115_3_26 : NoEmbed (rowGraph rows_A04115_3_26) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_26) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_27 : List Nat := [1966, 1965, 2019, 2019, 1984, 15, 1948, 1887, 1759, 1503, 991]
theorem reject_A04115_3_27 : NoEmbed (rowGraph rows_A04115_3_27) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_27) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_28 : List Nat := [1966, 1901, 2019, 2019, 1984, 15, 1950, 1885, 1759, 1503, 991]
theorem reject_A04115_3_28 : NoEmbed (rowGraph rows_A04115_3_28) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A04115_3_28) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {0,1,2,8,9,10}) (t := {3,6,7,8,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_29 : List Nat := [1996, 2028, 1995, 2023, 1984, 10, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_29 : NoEmbed (rowGraph rows_A04115_3_29) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_29) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_30 : List Nat := [1964, 2028, 1995, 2023, 1984, 11, 1950, 1887, 1759, 1503, 991]
theorem reject_A04115_3_30 : NoEmbed (rowGraph rows_A04115_3_30) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_30) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_31 : List Nat := [1998, 1997, 1995, 2023, 1984, 8, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_31 : NoEmbed (rowGraph rows_A04115_3_31) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_31) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_32 : List Nat := [1996, 2028, 1963, 2023, 1984, 14, 1947, 1887, 1759, 1503, 991]
theorem reject_A04115_3_32 : NoEmbed (rowGraph rows_A04115_3_32) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_32) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_33 : List Nat := [1964, 2028, 1963, 2023, 1984, 15, 1946, 1887, 1759, 1503, 991]
theorem reject_A04115_3_33 : NoEmbed (rowGraph rows_A04115_3_33) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_33) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_34 : List Nat := [1998, 1997, 1963, 2023, 1984, 12, 1947, 1887, 1759, 1503, 991]
theorem reject_A04115_3_34 : NoEmbed (rowGraph rows_A04115_3_34) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_34) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_35 : List Nat := [1998, 1965, 1963, 2023, 1984, 14, 1945, 1887, 1759, 1503, 991]
theorem reject_A04115_3_35 : NoEmbed (rowGraph rows_A04115_3_35) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_35) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_36 : List Nat := [1966, 1965, 1963, 2023, 1984, 15, 1944, 1887, 1759, 1503, 991]
theorem reject_A04115_3_36 : NoEmbed (rowGraph rows_A04115_3_36) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_36) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_37 : List Nat := [1964, 2028, 1899, 2023, 1984, 15, 1950, 1883, 1759, 1503, 991]
theorem reject_A04115_3_37 : NoEmbed (rowGraph rows_A04115_3_37) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_37) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_38 : List Nat := [1998, 1965, 1899, 2023, 1984, 14, 1949, 1883, 1759, 1503, 991]
theorem reject_A04115_3_38 : NoEmbed (rowGraph rows_A04115_3_38) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_38) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_39 : List Nat := [1966, 1965, 1899, 2023, 1984, 15, 1948, 1883, 1759, 1503, 991]
theorem reject_A04115_3_39 : NoEmbed (rowGraph rows_A04115_3_39) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_39) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_40 : List Nat := [1966, 1901, 1771, 2023, 1984, 15, 1950, 1885, 1755, 1503, 991]
theorem reject_A04115_3_40 : NoEmbed (rowGraph rows_A04115_3_40) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A04115_3_40) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {0,1,2,3,9,10}) (t := {3,6,7,8,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_41 : List Nat := [2024, 2028, 2026, 1991, 1984, 7, 1951, 1887, 1759, 1503, 991]
theorem reject_A04115_3_41 : NoEmbed (rowGraph rows_A04115_3_41) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_41) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_42 : List Nat := [2024, 2028, 2026, 1959, 1984, 15, 1943, 1887, 1759, 1503, 991]
theorem reject_A04115_3_42 : NoEmbed (rowGraph rows_A04115_3_42) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_42) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_43 : List Nat := [2024, 2028, 2026, 2023, 1920, 15, 1935, 1887, 1759, 1503, 991]
theorem reject_A04115_3_43 : NoEmbed (rowGraph rows_A04115_3_43) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_43) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,3,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_44 : List Nat := [1996, 2028, 2027, 2023, 1920, 14, 1935, 1887, 1759, 1503, 991]
theorem reject_A04115_3_44 : NoEmbed (rowGraph rows_A04115_3_44) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_44) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_45 : List Nat := [1964, 2028, 2027, 2023, 1920, 15, 1934, 1887, 1759, 1503, 991]
theorem reject_A04115_3_45 : NoEmbed (rowGraph rows_A04115_3_45) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_45) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_46 : List Nat := [1934, 2029, 2027, 2023, 1920, 14, 1934, 1887, 1759, 1503, 991]
theorem reject_A04115_3_46 : NoEmbed (rowGraph rows_A04115_3_46) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_46) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_47 : List Nat := [1838, 2029, 2027, 2023, 1920, 15, 1934, 1886, 1759, 1503, 991]
theorem reject_A04115_3_47 : NoEmbed (rowGraph rows_A04115_3_47) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_47) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_48 : List Nat := [1998, 1997, 2027, 2023, 1920, 12, 1935, 1887, 1759, 1503, 991]
theorem reject_A04115_3_48 : NoEmbed (rowGraph rows_A04115_3_48) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_48) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_49 : List Nat := [1998, 1965, 2027, 2023, 1920, 14, 1933, 1887, 1759, 1503, 991]
theorem reject_A04115_3_49 : NoEmbed (rowGraph rows_A04115_3_49) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_49) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_50 : List Nat := [1966, 1965, 2027, 2023, 1920, 15, 1932, 1887, 1759, 1503, 991]
theorem reject_A04115_3_50 : NoEmbed (rowGraph rows_A04115_3_50) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_50) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_51 : List Nat := [1966, 1901, 2027, 2023, 1920, 15, 1934, 1885, 1759, 1503, 991]
theorem reject_A04115_3_51 : NoEmbed (rowGraph rows_A04115_3_51) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_51) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_52 : List Nat := [2028, 2028, 2019, 2019, 1920, 15, 1935, 1887, 1759, 1503, 991]
theorem reject_A04115_3_52 : NoEmbed (rowGraph rows_A04115_3_52) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_52) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,6,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_53 : List Nat := [2028, 2028, 1995, 2023, 1920, 11, 1935, 1887, 1759, 1503, 991]
theorem reject_A04115_3_53 : NoEmbed (rowGraph rows_A04115_3_53) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_53) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_54 : List Nat := [2028, 2028, 1963, 2023, 1920, 15, 1931, 1887, 1759, 1503, 991]
theorem reject_A04115_3_54 : NoEmbed (rowGraph rows_A04115_3_54) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_54) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_55 : List Nat := [1964, 2028, 2027, 2023, 1856, 15, 1950, 1871, 1759, 1503, 991]
theorem reject_A04115_3_55 : NoEmbed (rowGraph rows_A04115_3_55) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_55) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_56 : List Nat := [1934, 2029, 2027, 2023, 1856, 14, 1950, 1871, 1759, 1503, 991]
theorem reject_A04115_3_56 : NoEmbed (rowGraph rows_A04115_3_56) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_56) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_57 : List Nat := [1998, 1965, 2027, 2023, 1856, 14, 1949, 1871, 1759, 1503, 991]
theorem reject_A04115_3_57 : NoEmbed (rowGraph rows_A04115_3_57) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_57) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_58 : List Nat := [1966, 1965, 2027, 2023, 1856, 15, 1948, 1871, 1759, 1503, 991]
theorem reject_A04115_3_58 : NoEmbed (rowGraph rows_A04115_3_58) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_58) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_59 : List Nat := [2028, 2028, 1963, 2023, 1856, 15, 1947, 1871, 1759, 1503, 991]
theorem reject_A04115_3_59 : NoEmbed (rowGraph rows_A04115_3_59) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_59) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_60 : List Nat := [2028, 2028, 2027, 2023, 1792, 15, 1935, 1871, 1759, 1503, 991]
theorem reject_A04115_3_60 : NoEmbed (rowGraph rows_A04115_3_60) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_60) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_61 : List Nat := [1998, 2029, 2027, 2023, 1792, 14, 1935, 1871, 1759, 1503, 991]
theorem reject_A04115_3_61 : NoEmbed (rowGraph rows_A04115_3_61) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_61) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_62 : List Nat := [1966, 2029, 2027, 2023, 1792, 15, 1934, 1871, 1759, 1503, 991]
theorem reject_A04115_3_62 : NoEmbed (rowGraph rows_A04115_3_62) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_62) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_63 : List Nat := [1838, 2029, 2027, 2023, 1728, 15, 1950, 1886, 1743, 1503, 991]
theorem reject_A04115_3_63 : NoEmbed (rowGraph rows_A04115_3_63) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_63) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_64 : List Nat := [1966, 1901, 2027, 2023, 1728, 15, 1950, 1885, 1743, 1503, 991]
theorem reject_A04115_3_64 : NoEmbed (rowGraph rows_A04115_3_64) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_64) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_65 : List Nat := [1966, 2029, 2027, 2023, 1600, 15, 1950, 1871, 1743, 1503, 991]
theorem reject_A04115_3_65 : NoEmbed (rowGraph rows_A04115_3_65) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_65) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_66 : List Nat := [2030, 2029, 2027, 2023, 1536, 15, 1935, 1871, 1743, 1503, 991]
theorem reject_A04115_3_66 : NoEmbed (rowGraph rows_A04115_3_66) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_66) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_67 : List Nat := [2024, 2028, 2026, 2023, 1984, 15, 1823, 1823, 1759, 1503, 991]
theorem reject_A04115_3_67 : NoEmbed (rowGraph rows_A04115_3_67) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_67) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_68 : List Nat := [1996, 2028, 2027, 2023, 1984, 14, 1823, 1823, 1759, 1503, 991]
theorem reject_A04115_3_68 : NoEmbed (rowGraph rows_A04115_3_68) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_68) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_69 : List Nat := [1964, 2028, 2027, 2023, 1984, 15, 1822, 1823, 1759, 1503, 991]
theorem reject_A04115_3_69 : NoEmbed (rowGraph rows_A04115_3_69) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_69) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_70 : List Nat := [1934, 2029, 2027, 2023, 1984, 14, 1822, 1823, 1759, 1503, 991]
theorem reject_A04115_3_70 : NoEmbed (rowGraph rows_A04115_3_70) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_70) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_71 : List Nat := [1838, 2029, 2027, 2023, 1984, 15, 1822, 1822, 1759, 1503, 991]
theorem reject_A04115_3_71 : NoEmbed (rowGraph rows_A04115_3_71) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_71) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_72 : List Nat := [1998, 1997, 2027, 2023, 1984, 12, 1823, 1823, 1759, 1503, 991]
theorem reject_A04115_3_72 : NoEmbed (rowGraph rows_A04115_3_72) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_72) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_73 : List Nat := [1998, 1965, 2027, 2023, 1984, 14, 1821, 1823, 1759, 1503, 991]
theorem reject_A04115_3_73 : NoEmbed (rowGraph rows_A04115_3_73) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_73) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_74 : List Nat := [1966, 1965, 2027, 2023, 1984, 15, 1820, 1823, 1759, 1503, 991]
theorem reject_A04115_3_74 : NoEmbed (rowGraph rows_A04115_3_74) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_74) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_75 : List Nat := [1966, 1901, 2027, 2023, 1984, 15, 1822, 1821, 1759, 1503, 991]
theorem reject_A04115_3_75 : NoEmbed (rowGraph rows_A04115_3_75) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_75) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_76 : List Nat := [2028, 2028, 2019, 2019, 1984, 15, 1823, 1823, 1759, 1503, 991]
theorem reject_A04115_3_76 : NoEmbed (rowGraph rows_A04115_3_76) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A04115_3_76) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {0,2,6,8,9,10}) (t := {1,3,7,8,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_77 : List Nat := [2028, 2028, 1995, 2023, 1984, 11, 1823, 1823, 1759, 1503, 991]
theorem reject_A04115_3_77 : NoEmbed (rowGraph rows_A04115_3_77) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_77) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_78 : List Nat := [2028, 2028, 1963, 2023, 1984, 15, 1819, 1823, 1759, 1503, 991]
theorem reject_A04115_3_78 : NoEmbed (rowGraph rows_A04115_3_78) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_78) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_79 : List Nat := [2028, 2028, 2027, 2023, 1920, 15, 1807, 1823, 1759, 1503, 991]
theorem reject_A04115_3_79 : NoEmbed (rowGraph rows_A04115_3_79) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_79) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_80 : List Nat := [1998, 2029, 2027, 2023, 1920, 14, 1807, 1823, 1759, 1503, 991]
theorem reject_A04115_3_80 : NoEmbed (rowGraph rows_A04115_3_80) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_80) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_81 : List Nat := [1966, 2029, 2027, 2023, 1920, 15, 1806, 1823, 1759, 1503, 991]
theorem reject_A04115_3_81 : NoEmbed (rowGraph rows_A04115_3_81) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_81) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_82 : List Nat := [1966, 2029, 2027, 2023, 1856, 15, 1822, 1807, 1759, 1503, 991]
theorem reject_A04115_3_82 : NoEmbed (rowGraph rows_A04115_3_82) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_82) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_83 : List Nat := [2030, 2029, 2027, 2023, 1792, 15, 1807, 1807, 1759, 1503, 991]
theorem reject_A04115_3_83 : NoEmbed (rowGraph rows_A04115_3_83) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_83) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_84 : List Nat := [1838, 2029, 2027, 2023, 1984, 15, 1694, 1886, 1695, 1503, 991]
theorem reject_A04115_3_84 : NoEmbed (rowGraph rows_A04115_3_84) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_84) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_85 : List Nat := [1966, 1901, 2027, 2023, 1984, 15, 1694, 1885, 1695, 1503, 991]
theorem reject_A04115_3_85 : NoEmbed (rowGraph rows_A04115_3_85) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_85) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_86 : List Nat := [1966, 2029, 2027, 2023, 1856, 15, 1694, 1871, 1695, 1503, 991]
theorem reject_A04115_3_86 : NoEmbed (rowGraph rows_A04115_3_86) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_86) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_87 : List Nat := [2030, 2029, 2027, 2023, 1792, 15, 1679, 1871, 1695, 1503, 991]
theorem reject_A04115_3_87 : NoEmbed (rowGraph rows_A04115_3_87) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_87) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_88 : List Nat := [2028, 2028, 2027, 2023, 1984, 15, 1567, 1823, 1695, 1503, 991]
theorem reject_A04115_3_88 : NoEmbed (rowGraph rows_A04115_3_88) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_88) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,7,8,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_89 : List Nat := [1998, 2029, 2027, 2023, 1984, 14, 1567, 1823, 1695, 1503, 991]
theorem reject_A04115_3_89 : NoEmbed (rowGraph rows_A04115_3_89) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_89) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_90 : List Nat := [1966, 2029, 2027, 2023, 1984, 15, 1566, 1823, 1695, 1503, 991]
theorem reject_A04115_3_90 : NoEmbed (rowGraph rows_A04115_3_90) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_90) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_91 : List Nat := [1518, 2029, 2027, 2023, 1984, 15, 1567, 1823, 1695, 1502, 991]
theorem reject_A04115_3_91 : NoEmbed (rowGraph rows_A04115_3_91) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_91) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_92 : List Nat := [2030, 2029, 2027, 2023, 1920, 15, 1551, 1823, 1695, 1503, 991]
theorem reject_A04115_3_92 : NoEmbed (rowGraph rows_A04115_3_92) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_92) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_93 : List Nat := [2030, 2029, 2027, 2023, 1472, 15, 1567, 1823, 1695, 1487, 991]
theorem reject_A04115_3_93 : NoEmbed (rowGraph rows_A04115_3_93) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_93) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_94 : List Nat := [2030, 2029, 2027, 2023, 1984, 15, 1055, 1823, 1695, 1439, 991]
theorem reject_A04115_3_94 : NoEmbed (rowGraph rows_A04115_3_94) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_94) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_95 : List Nat := [1964, 2028, 2027, 2023, 1984, 15, 1950, 1631, 1631, 1503, 991]
theorem reject_A04115_3_95 : NoEmbed (rowGraph rows_A04115_3_95) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_95) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_96 : List Nat := [1934, 2029, 2027, 2023, 1984, 14, 1950, 1631, 1631, 1503, 991]
theorem reject_A04115_3_96 : NoEmbed (rowGraph rows_A04115_3_96) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_96) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_97 : List Nat := [1998, 1965, 2027, 2023, 1984, 14, 1949, 1631, 1631, 1503, 991]
theorem reject_A04115_3_97 : NoEmbed (rowGraph rows_A04115_3_97) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_97) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_98 : List Nat := [1966, 1965, 2027, 2023, 1984, 15, 1948, 1631, 1631, 1503, 991]
theorem reject_A04115_3_98 : NoEmbed (rowGraph rows_A04115_3_98) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_98) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_99 : List Nat := [2028, 2028, 1963, 2023, 1984, 15, 1947, 1631, 1631, 1503, 991]
theorem reject_A04115_3_99 : NoEmbed (rowGraph rows_A04115_3_99) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A04115_3_99) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {0,2,3,7,9,10}) (t := {1,3,6,8,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_100 : List Nat := [2028, 2028, 2027, 2023, 1920, 15, 1935, 1631, 1631, 1503, 991]
theorem reject_A04115_3_100 : NoEmbed (rowGraph rows_A04115_3_100) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_100) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,2,3,6,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_101 : List Nat := [1998, 2029, 2027, 2023, 1920, 14, 1935, 1631, 1631, 1503, 991]
theorem reject_A04115_3_101 : NoEmbed (rowGraph rows_A04115_3_101) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_101) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_102 : List Nat := [1966, 2029, 2027, 2023, 1920, 15, 1934, 1631, 1631, 1503, 991]
theorem reject_A04115_3_102 : NoEmbed (rowGraph rows_A04115_3_102) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_102) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_103 : List Nat := [1966, 2029, 2027, 2023, 1856, 15, 1950, 1615, 1631, 1503, 991]
theorem reject_A04115_3_103 : NoEmbed (rowGraph rows_A04115_3_103) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_103) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_104 : List Nat := [1966, 2029, 2027, 2023, 1984, 15, 1822, 1567, 1631, 1503, 991]
theorem reject_A04115_3_104 : NoEmbed (rowGraph rows_A04115_3_104) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_104) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_105 : List Nat := [2030, 2029, 2027, 2023, 1920, 15, 1807, 1567, 1631, 1503, 991]
theorem reject_A04115_3_105 : NoEmbed (rowGraph rows_A04115_3_105) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_105) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_106 : List Nat := [2030, 2029, 2027, 2023, 1984, 15, 1567, 1567, 1567, 1503, 991]
theorem reject_A04115_3_106 : NoEmbed (rowGraph rows_A04115_3_106) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_106) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_107 : List Nat := [2030, 2029, 2027, 2023, 1984, 15, 1567, 1311, 1695, 1375, 991]
theorem reject_A04115_3_107 : NoEmbed (rowGraph rows_A04115_3_107) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_107) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,9}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_108 : List Nat := [1838, 2029, 2027, 2023, 1984, 15, 1950, 1886, 1247, 1247, 991]
theorem reject_A04115_3_108 : NoEmbed (rowGraph rows_A04115_3_108) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_108) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {1,2,3,6,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_109 : List Nat := [1966, 1901, 2027, 2023, 1984, 15, 1950, 1885, 1247, 1247, 991]
theorem reject_A04115_3_109 : NoEmbed (rowGraph rows_A04115_3_109) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A04115_3_109) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {0,1,2,3,8,10}) (t := {2,3,6,7,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_110 : List Nat := [1966, 2029, 2027, 2023, 1856, 15, 1950, 1871, 1247, 1247, 991]
theorem reject_A04115_3_110 : NoEmbed (rowGraph rows_A04115_3_110) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_110) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_111 : List Nat := [2030, 2029, 2027, 2023, 1792, 15, 1935, 1871, 1247, 1247, 991]
theorem reject_A04115_3_111 : NoEmbed (rowGraph rows_A04115_3_111) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_111) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_112 : List Nat := [2028, 2028, 2027, 2023, 1984, 15, 1823, 1823, 1247, 1247, 991]
theorem reject_A04115_3_112 : NoEmbed (rowGraph rows_A04115_3_112) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A04115_3_112) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {0,2,3,6,8,10}) (t := {1,2,3,7,9,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_113 : List Nat := [1998, 2029, 2027, 2023, 1984, 14, 1823, 1823, 1247, 1247, 991]
theorem reject_A04115_3_113 : NoEmbed (rowGraph rows_A04115_3_113) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_113) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_114 : List Nat := [1966, 2029, 2027, 2023, 1984, 15, 1822, 1823, 1247, 1247, 991]
theorem reject_A04115_3_114 : NoEmbed (rowGraph rows_A04115_3_114) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_114) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_115 : List Nat := [2030, 2029, 2027, 2023, 1920, 15, 1807, 1823, 1247, 1247, 991]
theorem reject_A04115_3_115 : NoEmbed (rowGraph rows_A04115_3_115) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_115) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_116 : List Nat := [2030, 2029, 2027, 2023, 1984, 15, 1567, 1823, 1695, 479, 479]
theorem reject_A04115_3_116 : NoEmbed (rowGraph rows_A04115_3_116) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_116) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,7,8}) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_117 : List Nat := [1966, 2029, 2027, 2023, 1984, 15, 1950, 1631, 1631, 479, 479]
theorem reject_A04115_3_117 : NoEmbed (rowGraph rows_A04115_3_117) Order11LowHost.target := by
  exact CrossObstruction.no_embedding_clique_pair (rowGraph rows_A04115_3_117) Order11LowHost.target 6 3 5
    Order11LowPair.pair_bound (s := {0,1,2,3,7,9}) (t := {1,2,3,6,8,10})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rows_A04115_3_118 : List Nat := [2030, 2029, 2027, 2023, 1920, 15, 1935, 1631, 1631, 479, 479]
theorem reject_A04115_3_118 : NoEmbed (rowGraph rows_A04115_3_118) Order11LowHost.target := by
  exact no_embedding_common (rowGraph rows_A04115_3_118) Order11LowHost.target 6 0
    Order11LowHost.bound6 (s := {0,1,2,3,6,7}) (by decide +kernel) (by decide +kernel)
end Order11LowLeaves

namespace Order11LowLeaves
def bad_A01415_0_0 := bad_of_rows (Order11LowOrbit.A01415.graph 0 0) (Order11LowOrbit.A01415.sourceRows 0 0)
  (Order11LowOrbit.A01415.graph_adj_iff 0 0 (by decide +kernel) (by decide +kernel))
  rows_A01415_0_0 (by decide +kernel) reject_A01415_0_0
def bad_A02504_0_0 := bad_of_rows (Order11LowOrbit.A02504.graph 0 0) (Order11LowOrbit.A02504.sourceRows 0 0)
  (Order11LowOrbit.A02504.graph_adj_iff 0 0 (by decide +kernel) (by decide +kernel))
  rows_A02504_0_0 (by decide +kernel) reject_A02504_0_0
def bad_A02504_1_0 := bad_of_rows (Order11LowOrbit.A02504.graph 1 0) (Order11LowOrbit.A02504.sourceRows 1 0)
  (Order11LowOrbit.A02504.graph_adj_iff 1 0 (by decide +kernel) (by decide +kernel))
  rows_A02504_1_0 (by decide +kernel) reject_A02504_1_0
def bad_A02504_1_1 := bad_of_rows (Order11LowOrbit.A02504.graph 1 1) (Order11LowOrbit.A02504.sourceRows 1 1)
  (Order11LowOrbit.A02504.graph_adj_iff 1 1 (by decide +kernel) (by decide +kernel))
  rows_A02504_1_1 (by decide +kernel) reject_A02504_1_1
def bad_A02504_1_2 := bad_of_rows (Order11LowOrbit.A02504.graph 1 2) (Order11LowOrbit.A02504.sourceRows 1 2)
  (Order11LowOrbit.A02504.graph_adj_iff 1 2 (by decide +kernel) (by decide +kernel))
  rows_A02504_1_2 (by decide +kernel) reject_A02504_1_2
def bad_A02504_1_3 := bad_of_rows (Order11LowOrbit.A02504.graph 1 3) (Order11LowOrbit.A02504.sourceRows 1 3)
  (Order11LowOrbit.A02504.graph_adj_iff 1 3 (by decide +kernel) (by decide +kernel))
  rows_A02504_1_3 (by decide +kernel) reject_A02504_1_3
def bad_A02504_1_4 := bad_of_rows (Order11LowOrbit.A02504.graph 1 4) (Order11LowOrbit.A02504.sourceRows 1 4)
  (Order11LowOrbit.A02504.graph_adj_iff 1 4 (by decide +kernel) (by decide +kernel))
  rows_A02504_1_4 (by decide +kernel) reject_A02504_1_4
def bad_A02504_2_0 := bad_of_rows (Order11LowOrbit.A02504.graph 2 0) (Order11LowOrbit.A02504.sourceRows 2 0)
  (Order11LowOrbit.A02504.graph_adj_iff 2 0 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_0 (by decide +kernel) reject_A02504_2_0
def bad_A02504_2_1 := bad_of_rows (Order11LowOrbit.A02504.graph 2 1) (Order11LowOrbit.A02504.sourceRows 2 1)
  (Order11LowOrbit.A02504.graph_adj_iff 2 1 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_1 (by decide +kernel) reject_A02504_2_1
def bad_A02504_2_2 := bad_of_rows (Order11LowOrbit.A02504.graph 2 2) (Order11LowOrbit.A02504.sourceRows 2 2)
  (Order11LowOrbit.A02504.graph_adj_iff 2 2 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_2 (by decide +kernel) reject_A02504_2_2
def bad_A02504_2_3 := bad_of_rows (Order11LowOrbit.A02504.graph 2 3) (Order11LowOrbit.A02504.sourceRows 2 3)
  (Order11LowOrbit.A02504.graph_adj_iff 2 3 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_3 (by decide +kernel) reject_A02504_2_3
def bad_A02504_2_4 := bad_of_rows (Order11LowOrbit.A02504.graph 2 4) (Order11LowOrbit.A02504.sourceRows 2 4)
  (Order11LowOrbit.A02504.graph_adj_iff 2 4 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_4 (by decide +kernel) reject_A02504_2_4
def bad_A02504_2_5 := bad_of_rows (Order11LowOrbit.A02504.graph 2 5) (Order11LowOrbit.A02504.sourceRows 2 5)
  (Order11LowOrbit.A02504.graph_adj_iff 2 5 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_5 (by decide +kernel) reject_A02504_2_5
def bad_A02504_2_6 := bad_of_rows (Order11LowOrbit.A02504.graph 2 6) (Order11LowOrbit.A02504.sourceRows 2 6)
  (Order11LowOrbit.A02504.graph_adj_iff 2 6 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_6 (by decide +kernel) reject_A02504_2_6
def bad_A02504_2_7 := bad_of_rows (Order11LowOrbit.A02504.graph 2 7) (Order11LowOrbit.A02504.sourceRows 2 7)
  (Order11LowOrbit.A02504.graph_adj_iff 2 7 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_7 (by decide +kernel) reject_A02504_2_7
def bad_A02504_2_8 := bad_of_rows (Order11LowOrbit.A02504.graph 2 8) (Order11LowOrbit.A02504.sourceRows 2 8)
  (Order11LowOrbit.A02504.graph_adj_iff 2 8 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_8 (by decide +kernel) reject_A02504_2_8
def bad_A02504_2_9 := bad_of_rows (Order11LowOrbit.A02504.graph 2 9) (Order11LowOrbit.A02504.sourceRows 2 9)
  (Order11LowOrbit.A02504.graph_adj_iff 2 9 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_9 (by decide +kernel) reject_A02504_2_9
def bad_A02504_2_10 := bad_of_rows (Order11LowOrbit.A02504.graph 2 10) (Order11LowOrbit.A02504.sourceRows 2 10)
  (Order11LowOrbit.A02504.graph_adj_iff 2 10 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_10 (by decide +kernel) reject_A02504_2_10
def bad_A02504_2_11 := bad_of_rows (Order11LowOrbit.A02504.graph 2 11) (Order11LowOrbit.A02504.sourceRows 2 11)
  (Order11LowOrbit.A02504.graph_adj_iff 2 11 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_11 (by decide +kernel) reject_A02504_2_11
def bad_A02504_2_12 := bad_of_rows (Order11LowOrbit.A02504.graph 2 12) (Order11LowOrbit.A02504.sourceRows 2 12)
  (Order11LowOrbit.A02504.graph_adj_iff 2 12 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_12 (by decide +kernel) reject_A02504_2_12
def bad_A02504_2_13 := bad_of_rows (Order11LowOrbit.A02504.graph 2 13) (Order11LowOrbit.A02504.sourceRows 2 13)
  (Order11LowOrbit.A02504.graph_adj_iff 2 13 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_13 (by decide +kernel) reject_A02504_2_13
def bad_A02504_2_14 := bad_of_rows (Order11LowOrbit.A02504.graph 2 14) (Order11LowOrbit.A02504.sourceRows 2 14)
  (Order11LowOrbit.A02504.graph_adj_iff 2 14 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_14 (by decide +kernel) reject_A02504_2_14
def bad_A02504_2_15 := bad_of_rows (Order11LowOrbit.A02504.graph 2 15) (Order11LowOrbit.A02504.sourceRows 2 15)
  (Order11LowOrbit.A02504.graph_adj_iff 2 15 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_15 (by decide +kernel) reject_A02504_2_15
def bad_A02504_2_16 := bad_of_rows (Order11LowOrbit.A02504.graph 2 16) (Order11LowOrbit.A02504.sourceRows 2 16)
  (Order11LowOrbit.A02504.graph_adj_iff 2 16 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_16 (by decide +kernel) reject_A02504_2_16
def bad_A02504_2_17 := bad_of_rows (Order11LowOrbit.A02504.graph 2 17) (Order11LowOrbit.A02504.sourceRows 2 17)
  (Order11LowOrbit.A02504.graph_adj_iff 2 17 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_17 (by decide +kernel) reject_A02504_2_17
def bad_A02504_2_18 := bad_of_rows (Order11LowOrbit.A02504.graph 2 18) (Order11LowOrbit.A02504.sourceRows 2 18)
  (Order11LowOrbit.A02504.graph_adj_iff 2 18 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_18 (by decide +kernel) reject_A02504_2_18
def bad_A02504_2_19 := bad_of_rows (Order11LowOrbit.A02504.graph 2 19) (Order11LowOrbit.A02504.sourceRows 2 19)
  (Order11LowOrbit.A02504.graph_adj_iff 2 19 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_19 (by decide +kernel) reject_A02504_2_19
def bad_A02504_2_20 := bad_of_rows (Order11LowOrbit.A02504.graph 2 20) (Order11LowOrbit.A02504.sourceRows 2 20)
  (Order11LowOrbit.A02504.graph_adj_iff 2 20 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_20 (by decide +kernel) reject_A02504_2_20
def bad_A02504_2_21 := bad_of_rows (Order11LowOrbit.A02504.graph 2 21) (Order11LowOrbit.A02504.sourceRows 2 21)
  (Order11LowOrbit.A02504.graph_adj_iff 2 21 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_21 (by decide +kernel) reject_A02504_2_21
def bad_A02504_2_22 := bad_of_rows (Order11LowOrbit.A02504.graph 2 22) (Order11LowOrbit.A02504.sourceRows 2 22)
  (Order11LowOrbit.A02504.graph_adj_iff 2 22 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_22 (by decide +kernel) reject_A02504_2_22
def bad_A02504_2_23 := bad_of_rows (Order11LowOrbit.A02504.graph 2 23) (Order11LowOrbit.A02504.sourceRows 2 23)
  (Order11LowOrbit.A02504.graph_adj_iff 2 23 (by decide +kernel) (by decide +kernel))
  rows_A02504_2_23 (by decide +kernel) reject_A02504_2_23
def bad_A02504_3_0 := bad_of_rows (Order11LowOrbit.A02504.graph 3 0) (Order11LowOrbit.A02504.sourceRows 3 0)
  (Order11LowOrbit.A02504.graph_adj_iff 3 0 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_0 (by decide +kernel) reject_A02504_3_0
def bad_A02504_3_1 := bad_of_rows (Order11LowOrbit.A02504.graph 3 1) (Order11LowOrbit.A02504.sourceRows 3 1)
  (Order11LowOrbit.A02504.graph_adj_iff 3 1 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_1 (by decide +kernel) reject_A02504_3_1
def bad_A02504_3_2 := bad_of_rows (Order11LowOrbit.A02504.graph 3 2) (Order11LowOrbit.A02504.sourceRows 3 2)
  (Order11LowOrbit.A02504.graph_adj_iff 3 2 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_2 (by decide +kernel) reject_A02504_3_2
def bad_A02504_3_3 := bad_of_rows (Order11LowOrbit.A02504.graph 3 3) (Order11LowOrbit.A02504.sourceRows 3 3)
  (Order11LowOrbit.A02504.graph_adj_iff 3 3 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_3 (by decide +kernel) reject_A02504_3_3
def bad_A02504_3_4 := bad_of_rows (Order11LowOrbit.A02504.graph 3 4) (Order11LowOrbit.A02504.sourceRows 3 4)
  (Order11LowOrbit.A02504.graph_adj_iff 3 4 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_4 (by decide +kernel) reject_A02504_3_4
def bad_A02504_3_5 := bad_of_rows (Order11LowOrbit.A02504.graph 3 5) (Order11LowOrbit.A02504.sourceRows 3 5)
  (Order11LowOrbit.A02504.graph_adj_iff 3 5 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_5 (by decide +kernel) reject_A02504_3_5
def bad_A02504_3_6 := bad_of_rows (Order11LowOrbit.A02504.graph 3 6) (Order11LowOrbit.A02504.sourceRows 3 6)
  (Order11LowOrbit.A02504.graph_adj_iff 3 6 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_6 (by decide +kernel) reject_A02504_3_6
def bad_A02504_3_7 := bad_of_rows (Order11LowOrbit.A02504.graph 3 7) (Order11LowOrbit.A02504.sourceRows 3 7)
  (Order11LowOrbit.A02504.graph_adj_iff 3 7 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_7 (by decide +kernel) reject_A02504_3_7
def bad_A02504_3_8 := bad_of_rows (Order11LowOrbit.A02504.graph 3 8) (Order11LowOrbit.A02504.sourceRows 3 8)
  (Order11LowOrbit.A02504.graph_adj_iff 3 8 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_8 (by decide +kernel) reject_A02504_3_8
def bad_A02504_3_9 := bad_of_rows (Order11LowOrbit.A02504.graph 3 9) (Order11LowOrbit.A02504.sourceRows 3 9)
  (Order11LowOrbit.A02504.graph_adj_iff 3 9 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_9 (by decide +kernel) reject_A02504_3_9
def bad_A02504_3_10 := bad_of_rows (Order11LowOrbit.A02504.graph 3 10) (Order11LowOrbit.A02504.sourceRows 3 10)
  (Order11LowOrbit.A02504.graph_adj_iff 3 10 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_10 (by decide +kernel) reject_A02504_3_10
def bad_A02504_3_11 := bad_of_rows (Order11LowOrbit.A02504.graph 3 11) (Order11LowOrbit.A02504.sourceRows 3 11)
  (Order11LowOrbit.A02504.graph_adj_iff 3 11 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_11 (by decide +kernel) reject_A02504_3_11
def bad_A02504_3_12 := bad_of_rows (Order11LowOrbit.A02504.graph 3 12) (Order11LowOrbit.A02504.sourceRows 3 12)
  (Order11LowOrbit.A02504.graph_adj_iff 3 12 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_12 (by decide +kernel) reject_A02504_3_12
def bad_A02504_3_13 := bad_of_rows (Order11LowOrbit.A02504.graph 3 13) (Order11LowOrbit.A02504.sourceRows 3 13)
  (Order11LowOrbit.A02504.graph_adj_iff 3 13 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_13 (by decide +kernel) reject_A02504_3_13
def bad_A02504_3_14 := bad_of_rows (Order11LowOrbit.A02504.graph 3 14) (Order11LowOrbit.A02504.sourceRows 3 14)
  (Order11LowOrbit.A02504.graph_adj_iff 3 14 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_14 (by decide +kernel) reject_A02504_3_14
def bad_A02504_3_15 := bad_of_rows (Order11LowOrbit.A02504.graph 3 15) (Order11LowOrbit.A02504.sourceRows 3 15)
  (Order11LowOrbit.A02504.graph_adj_iff 3 15 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_15 (by decide +kernel) reject_A02504_3_15
def bad_A02504_3_16 := bad_of_rows (Order11LowOrbit.A02504.graph 3 16) (Order11LowOrbit.A02504.sourceRows 3 16)
  (Order11LowOrbit.A02504.graph_adj_iff 3 16 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_16 (by decide +kernel) reject_A02504_3_16
def bad_A02504_3_17 := bad_of_rows (Order11LowOrbit.A02504.graph 3 17) (Order11LowOrbit.A02504.sourceRows 3 17)
  (Order11LowOrbit.A02504.graph_adj_iff 3 17 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_17 (by decide +kernel) reject_A02504_3_17
def bad_A02504_3_18 := bad_of_rows (Order11LowOrbit.A02504.graph 3 18) (Order11LowOrbit.A02504.sourceRows 3 18)
  (Order11LowOrbit.A02504.graph_adj_iff 3 18 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_18 (by decide +kernel) reject_A02504_3_18
def bad_A02504_3_19 := bad_of_rows (Order11LowOrbit.A02504.graph 3 19) (Order11LowOrbit.A02504.sourceRows 3 19)
  (Order11LowOrbit.A02504.graph_adj_iff 3 19 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_19 (by decide +kernel) reject_A02504_3_19
def bad_A02504_3_20 := bad_of_rows (Order11LowOrbit.A02504.graph 3 20) (Order11LowOrbit.A02504.sourceRows 3 20)
  (Order11LowOrbit.A02504.graph_adj_iff 3 20 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_20 (by decide +kernel) reject_A02504_3_20
def bad_A02504_3_21 := bad_of_rows (Order11LowOrbit.A02504.graph 3 21) (Order11LowOrbit.A02504.sourceRows 3 21)
  (Order11LowOrbit.A02504.graph_adj_iff 3 21 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_21 (by decide +kernel) reject_A02504_3_21
def bad_A02504_3_22 := bad_of_rows (Order11LowOrbit.A02504.graph 3 22) (Order11LowOrbit.A02504.sourceRows 3 22)
  (Order11LowOrbit.A02504.graph_adj_iff 3 22 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_22 (by decide +kernel) reject_A02504_3_22
def bad_A02504_3_23 := bad_of_rows (Order11LowOrbit.A02504.graph 3 23) (Order11LowOrbit.A02504.sourceRows 3 23)
  (Order11LowOrbit.A02504.graph_adj_iff 3 23 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_23 (by decide +kernel) reject_A02504_3_23
def bad_A02504_3_24 := bad_of_rows (Order11LowOrbit.A02504.graph 3 24) (Order11LowOrbit.A02504.sourceRows 3 24)
  (Order11LowOrbit.A02504.graph_adj_iff 3 24 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_24 (by decide +kernel) reject_A02504_3_24
def bad_A02504_3_25 := bad_of_rows (Order11LowOrbit.A02504.graph 3 25) (Order11LowOrbit.A02504.sourceRows 3 25)
  (Order11LowOrbit.A02504.graph_adj_iff 3 25 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_25 (by decide +kernel) reject_A02504_3_25
def bad_A02504_3_26 := bad_of_rows (Order11LowOrbit.A02504.graph 3 26) (Order11LowOrbit.A02504.sourceRows 3 26)
  (Order11LowOrbit.A02504.graph_adj_iff 3 26 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_26 (by decide +kernel) reject_A02504_3_26
def bad_A02504_3_27 := bad_of_rows (Order11LowOrbit.A02504.graph 3 27) (Order11LowOrbit.A02504.sourceRows 3 27)
  (Order11LowOrbit.A02504.graph_adj_iff 3 27 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_27 (by decide +kernel) reject_A02504_3_27
def bad_A02504_3_28 := bad_of_rows (Order11LowOrbit.A02504.graph 3 28) (Order11LowOrbit.A02504.sourceRows 3 28)
  (Order11LowOrbit.A02504.graph_adj_iff 3 28 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_28 (by decide +kernel) reject_A02504_3_28
def bad_A02504_3_29 := bad_of_rows (Order11LowOrbit.A02504.graph 3 29) (Order11LowOrbit.A02504.sourceRows 3 29)
  (Order11LowOrbit.A02504.graph_adj_iff 3 29 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_29 (by decide +kernel) reject_A02504_3_29
def bad_A02504_3_30 := bad_of_rows (Order11LowOrbit.A02504.graph 3 30) (Order11LowOrbit.A02504.sourceRows 3 30)
  (Order11LowOrbit.A02504.graph_adj_iff 3 30 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_30 (by decide +kernel) reject_A02504_3_30
def bad_A02504_3_31 := bad_of_rows (Order11LowOrbit.A02504.graph 3 31) (Order11LowOrbit.A02504.sourceRows 3 31)
  (Order11LowOrbit.A02504.graph_adj_iff 3 31 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_31 (by decide +kernel) reject_A02504_3_31
def bad_A02504_3_32 := bad_of_rows (Order11LowOrbit.A02504.graph 3 32) (Order11LowOrbit.A02504.sourceRows 3 32)
  (Order11LowOrbit.A02504.graph_adj_iff 3 32 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_32 (by decide +kernel) reject_A02504_3_32
def bad_A02504_3_33 := bad_of_rows (Order11LowOrbit.A02504.graph 3 33) (Order11LowOrbit.A02504.sourceRows 3 33)
  (Order11LowOrbit.A02504.graph_adj_iff 3 33 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_33 (by decide +kernel) reject_A02504_3_33
def bad_A02504_3_34 := bad_of_rows (Order11LowOrbit.A02504.graph 3 34) (Order11LowOrbit.A02504.sourceRows 3 34)
  (Order11LowOrbit.A02504.graph_adj_iff 3 34 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_34 (by decide +kernel) reject_A02504_3_34
def bad_A02504_3_35 := bad_of_rows (Order11LowOrbit.A02504.graph 3 35) (Order11LowOrbit.A02504.sourceRows 3 35)
  (Order11LowOrbit.A02504.graph_adj_iff 3 35 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_35 (by decide +kernel) reject_A02504_3_35
def bad_A02504_3_36 := bad_of_rows (Order11LowOrbit.A02504.graph 3 36) (Order11LowOrbit.A02504.sourceRows 3 36)
  (Order11LowOrbit.A02504.graph_adj_iff 3 36 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_36 (by decide +kernel) reject_A02504_3_36
def bad_A02504_3_37 := bad_of_rows (Order11LowOrbit.A02504.graph 3 37) (Order11LowOrbit.A02504.sourceRows 3 37)
  (Order11LowOrbit.A02504.graph_adj_iff 3 37 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_37 (by decide +kernel) reject_A02504_3_37
def bad_A02504_3_38 := bad_of_rows (Order11LowOrbit.A02504.graph 3 38) (Order11LowOrbit.A02504.sourceRows 3 38)
  (Order11LowOrbit.A02504.graph_adj_iff 3 38 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_38 (by decide +kernel) reject_A02504_3_38
def bad_A02504_3_39 := bad_of_rows (Order11LowOrbit.A02504.graph 3 39) (Order11LowOrbit.A02504.sourceRows 3 39)
  (Order11LowOrbit.A02504.graph_adj_iff 3 39 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_39 (by decide +kernel) reject_A02504_3_39
def bad_A02504_3_40 := bad_of_rows (Order11LowOrbit.A02504.graph 3 40) (Order11LowOrbit.A02504.sourceRows 3 40)
  (Order11LowOrbit.A02504.graph_adj_iff 3 40 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_40 (by decide +kernel) reject_A02504_3_40
def bad_A02504_3_41 := bad_of_rows (Order11LowOrbit.A02504.graph 3 41) (Order11LowOrbit.A02504.sourceRows 3 41)
  (Order11LowOrbit.A02504.graph_adj_iff 3 41 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_41 (by decide +kernel) reject_A02504_3_41
def bad_A02504_3_42 := bad_of_rows (Order11LowOrbit.A02504.graph 3 42) (Order11LowOrbit.A02504.sourceRows 3 42)
  (Order11LowOrbit.A02504.graph_adj_iff 3 42 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_42 (by decide +kernel) reject_A02504_3_42
def bad_A02504_3_43 := bad_of_rows (Order11LowOrbit.A02504.graph 3 43) (Order11LowOrbit.A02504.sourceRows 3 43)
  (Order11LowOrbit.A02504.graph_adj_iff 3 43 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_43 (by decide +kernel) reject_A02504_3_43
def bad_A02504_3_44 := bad_of_rows (Order11LowOrbit.A02504.graph 3 44) (Order11LowOrbit.A02504.sourceRows 3 44)
  (Order11LowOrbit.A02504.graph_adj_iff 3 44 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_44 (by decide +kernel) reject_A02504_3_44
def bad_A02504_3_45 := bad_of_rows (Order11LowOrbit.A02504.graph 3 45) (Order11LowOrbit.A02504.sourceRows 3 45)
  (Order11LowOrbit.A02504.graph_adj_iff 3 45 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_45 (by decide +kernel) reject_A02504_3_45
def bad_A02504_3_46 := bad_of_rows (Order11LowOrbit.A02504.graph 3 46) (Order11LowOrbit.A02504.sourceRows 3 46)
  (Order11LowOrbit.A02504.graph_adj_iff 3 46 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_46 (by decide +kernel) reject_A02504_3_46
def bad_A02504_3_47 := bad_of_rows (Order11LowOrbit.A02504.graph 3 47) (Order11LowOrbit.A02504.sourceRows 3 47)
  (Order11LowOrbit.A02504.graph_adj_iff 3 47 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_47 (by decide +kernel) reject_A02504_3_47
def bad_A02504_3_48 := bad_of_rows (Order11LowOrbit.A02504.graph 3 48) (Order11LowOrbit.A02504.sourceRows 3 48)
  (Order11LowOrbit.A02504.graph_adj_iff 3 48 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_48 (by decide +kernel) reject_A02504_3_48
def bad_A02504_3_49 := bad_of_rows (Order11LowOrbit.A02504.graph 3 49) (Order11LowOrbit.A02504.sourceRows 3 49)
  (Order11LowOrbit.A02504.graph_adj_iff 3 49 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_49 (by decide +kernel) reject_A02504_3_49
def bad_A02504_3_50 := bad_of_rows (Order11LowOrbit.A02504.graph 3 50) (Order11LowOrbit.A02504.sourceRows 3 50)
  (Order11LowOrbit.A02504.graph_adj_iff 3 50 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_50 (by decide +kernel) reject_A02504_3_50
def bad_A02504_3_51 := bad_of_rows (Order11LowOrbit.A02504.graph 3 51) (Order11LowOrbit.A02504.sourceRows 3 51)
  (Order11LowOrbit.A02504.graph_adj_iff 3 51 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_51 (by decide +kernel) reject_A02504_3_51
def bad_A02504_3_52 := bad_of_rows (Order11LowOrbit.A02504.graph 3 52) (Order11LowOrbit.A02504.sourceRows 3 52)
  (Order11LowOrbit.A02504.graph_adj_iff 3 52 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_52 (by decide +kernel) reject_A02504_3_52
def bad_A02504_3_53 := bad_of_rows (Order11LowOrbit.A02504.graph 3 53) (Order11LowOrbit.A02504.sourceRows 3 53)
  (Order11LowOrbit.A02504.graph_adj_iff 3 53 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_53 (by decide +kernel) reject_A02504_3_53
def bad_A02504_3_54 := bad_of_rows (Order11LowOrbit.A02504.graph 3 54) (Order11LowOrbit.A02504.sourceRows 3 54)
  (Order11LowOrbit.A02504.graph_adj_iff 3 54 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_54 (by decide +kernel) reject_A02504_3_54
def bad_A02504_3_55 := bad_of_rows (Order11LowOrbit.A02504.graph 3 55) (Order11LowOrbit.A02504.sourceRows 3 55)
  (Order11LowOrbit.A02504.graph_adj_iff 3 55 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_55 (by decide +kernel) reject_A02504_3_55
def bad_A02504_3_56 := bad_of_rows (Order11LowOrbit.A02504.graph 3 56) (Order11LowOrbit.A02504.sourceRows 3 56)
  (Order11LowOrbit.A02504.graph_adj_iff 3 56 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_56 (by decide +kernel) reject_A02504_3_56
def bad_A02504_3_57 := bad_of_rows (Order11LowOrbit.A02504.graph 3 57) (Order11LowOrbit.A02504.sourceRows 3 57)
  (Order11LowOrbit.A02504.graph_adj_iff 3 57 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_57 (by decide +kernel) reject_A02504_3_57
def bad_A02504_3_58 := bad_of_rows (Order11LowOrbit.A02504.graph 3 58) (Order11LowOrbit.A02504.sourceRows 3 58)
  (Order11LowOrbit.A02504.graph_adj_iff 3 58 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_58 (by decide +kernel) reject_A02504_3_58
def bad_A02504_3_59 := bad_of_rows (Order11LowOrbit.A02504.graph 3 59) (Order11LowOrbit.A02504.sourceRows 3 59)
  (Order11LowOrbit.A02504.graph_adj_iff 3 59 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_59 (by decide +kernel) reject_A02504_3_59
def bad_A02504_3_60 := bad_of_rows (Order11LowOrbit.A02504.graph 3 60) (Order11LowOrbit.A02504.sourceRows 3 60)
  (Order11LowOrbit.A02504.graph_adj_iff 3 60 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_60 (by decide +kernel) reject_A02504_3_60
def bad_A02504_3_61 := bad_of_rows (Order11LowOrbit.A02504.graph 3 61) (Order11LowOrbit.A02504.sourceRows 3 61)
  (Order11LowOrbit.A02504.graph_adj_iff 3 61 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_61 (by decide +kernel) reject_A02504_3_61
def bad_A02504_3_62 := bad_of_rows (Order11LowOrbit.A02504.graph 3 62) (Order11LowOrbit.A02504.sourceRows 3 62)
  (Order11LowOrbit.A02504.graph_adj_iff 3 62 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_62 (by decide +kernel) reject_A02504_3_62
def bad_A02504_3_63 := bad_of_rows (Order11LowOrbit.A02504.graph 3 63) (Order11LowOrbit.A02504.sourceRows 3 63)
  (Order11LowOrbit.A02504.graph_adj_iff 3 63 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_63 (by decide +kernel) reject_A02504_3_63
def bad_A02504_3_64 := bad_of_rows (Order11LowOrbit.A02504.graph 3 64) (Order11LowOrbit.A02504.sourceRows 3 64)
  (Order11LowOrbit.A02504.graph_adj_iff 3 64 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_64 (by decide +kernel) reject_A02504_3_64
def bad_A02504_3_65 := bad_of_rows (Order11LowOrbit.A02504.graph 3 65) (Order11LowOrbit.A02504.sourceRows 3 65)
  (Order11LowOrbit.A02504.graph_adj_iff 3 65 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_65 (by decide +kernel) reject_A02504_3_65
def bad_A02504_3_66 := bad_of_rows (Order11LowOrbit.A02504.graph 3 66) (Order11LowOrbit.A02504.sourceRows 3 66)
  (Order11LowOrbit.A02504.graph_adj_iff 3 66 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_66 (by decide +kernel) reject_A02504_3_66
def bad_A02504_3_67 := bad_of_rows (Order11LowOrbit.A02504.graph 3 67) (Order11LowOrbit.A02504.sourceRows 3 67)
  (Order11LowOrbit.A02504.graph_adj_iff 3 67 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_67 (by decide +kernel) reject_A02504_3_67
def bad_A02504_3_68 := bad_of_rows (Order11LowOrbit.A02504.graph 3 68) (Order11LowOrbit.A02504.sourceRows 3 68)
  (Order11LowOrbit.A02504.graph_adj_iff 3 68 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_68 (by decide +kernel) reject_A02504_3_68
def bad_A02504_3_69 := bad_of_rows (Order11LowOrbit.A02504.graph 3 69) (Order11LowOrbit.A02504.sourceRows 3 69)
  (Order11LowOrbit.A02504.graph_adj_iff 3 69 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_69 (by decide +kernel) reject_A02504_3_69
def bad_A02504_3_70 := bad_of_rows (Order11LowOrbit.A02504.graph 3 70) (Order11LowOrbit.A02504.sourceRows 3 70)
  (Order11LowOrbit.A02504.graph_adj_iff 3 70 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_70 (by decide +kernel) reject_A02504_3_70
def bad_A02504_3_71 := bad_of_rows (Order11LowOrbit.A02504.graph 3 71) (Order11LowOrbit.A02504.sourceRows 3 71)
  (Order11LowOrbit.A02504.graph_adj_iff 3 71 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_71 (by decide +kernel) reject_A02504_3_71
def bad_A02504_3_72 := bad_of_rows (Order11LowOrbit.A02504.graph 3 72) (Order11LowOrbit.A02504.sourceRows 3 72)
  (Order11LowOrbit.A02504.graph_adj_iff 3 72 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_72 (by decide +kernel) reject_A02504_3_72
def bad_A02504_3_73 := bad_of_rows (Order11LowOrbit.A02504.graph 3 73) (Order11LowOrbit.A02504.sourceRows 3 73)
  (Order11LowOrbit.A02504.graph_adj_iff 3 73 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_73 (by decide +kernel) reject_A02504_3_73
def bad_A02504_3_74 := bad_of_rows (Order11LowOrbit.A02504.graph 3 74) (Order11LowOrbit.A02504.sourceRows 3 74)
  (Order11LowOrbit.A02504.graph_adj_iff 3 74 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_74 (by decide +kernel) reject_A02504_3_74
def bad_A02504_3_75 := bad_of_rows (Order11LowOrbit.A02504.graph 3 75) (Order11LowOrbit.A02504.sourceRows 3 75)
  (Order11LowOrbit.A02504.graph_adj_iff 3 75 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_75 (by decide +kernel) reject_A02504_3_75
def bad_A02504_3_76 := bad_of_rows (Order11LowOrbit.A02504.graph 3 76) (Order11LowOrbit.A02504.sourceRows 3 76)
  (Order11LowOrbit.A02504.graph_adj_iff 3 76 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_76 (by decide +kernel) reject_A02504_3_76
def bad_A02504_3_77 := bad_of_rows (Order11LowOrbit.A02504.graph 3 77) (Order11LowOrbit.A02504.sourceRows 3 77)
  (Order11LowOrbit.A02504.graph_adj_iff 3 77 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_77 (by decide +kernel) reject_A02504_3_77
def bad_A02504_3_78 := bad_of_rows (Order11LowOrbit.A02504.graph 3 78) (Order11LowOrbit.A02504.sourceRows 3 78)
  (Order11LowOrbit.A02504.graph_adj_iff 3 78 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_78 (by decide +kernel) reject_A02504_3_78
def bad_A02504_3_79 := bad_of_rows (Order11LowOrbit.A02504.graph 3 79) (Order11LowOrbit.A02504.sourceRows 3 79)
  (Order11LowOrbit.A02504.graph_adj_iff 3 79 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_79 (by decide +kernel) reject_A02504_3_79
def bad_A02504_3_80 := bad_of_rows (Order11LowOrbit.A02504.graph 3 80) (Order11LowOrbit.A02504.sourceRows 3 80)
  (Order11LowOrbit.A02504.graph_adj_iff 3 80 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_80 (by decide +kernel) reject_A02504_3_80
def bad_A02504_3_81 := bad_of_rows (Order11LowOrbit.A02504.graph 3 81) (Order11LowOrbit.A02504.sourceRows 3 81)
  (Order11LowOrbit.A02504.graph_adj_iff 3 81 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_81 (by decide +kernel) reject_A02504_3_81
def bad_A02504_3_82 := bad_of_rows (Order11LowOrbit.A02504.graph 3 82) (Order11LowOrbit.A02504.sourceRows 3 82)
  (Order11LowOrbit.A02504.graph_adj_iff 3 82 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_82 (by decide +kernel) reject_A02504_3_82
def bad_A02504_3_83 := bad_of_rows (Order11LowOrbit.A02504.graph 3 83) (Order11LowOrbit.A02504.sourceRows 3 83)
  (Order11LowOrbit.A02504.graph_adj_iff 3 83 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_83 (by decide +kernel) reject_A02504_3_83
def bad_A02504_3_84 := bad_of_rows (Order11LowOrbit.A02504.graph 3 84) (Order11LowOrbit.A02504.sourceRows 3 84)
  (Order11LowOrbit.A02504.graph_adj_iff 3 84 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_84 (by decide +kernel) reject_A02504_3_84
def bad_A02504_3_85 := bad_of_rows (Order11LowOrbit.A02504.graph 3 85) (Order11LowOrbit.A02504.sourceRows 3 85)
  (Order11LowOrbit.A02504.graph_adj_iff 3 85 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_85 (by decide +kernel) reject_A02504_3_85
def bad_A02504_3_86 := bad_of_rows (Order11LowOrbit.A02504.graph 3 86) (Order11LowOrbit.A02504.sourceRows 3 86)
  (Order11LowOrbit.A02504.graph_adj_iff 3 86 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_86 (by decide +kernel) reject_A02504_3_86
def bad_A02504_3_87 := bad_of_rows (Order11LowOrbit.A02504.graph 3 87) (Order11LowOrbit.A02504.sourceRows 3 87)
  (Order11LowOrbit.A02504.graph_adj_iff 3 87 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_87 (by decide +kernel) reject_A02504_3_87
def bad_A02504_3_88 := bad_of_rows (Order11LowOrbit.A02504.graph 3 88) (Order11LowOrbit.A02504.sourceRows 3 88)
  (Order11LowOrbit.A02504.graph_adj_iff 3 88 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_88 (by decide +kernel) reject_A02504_3_88
def bad_A02504_3_89 := bad_of_rows (Order11LowOrbit.A02504.graph 3 89) (Order11LowOrbit.A02504.sourceRows 3 89)
  (Order11LowOrbit.A02504.graph_adj_iff 3 89 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_89 (by decide +kernel) reject_A02504_3_89
def bad_A02504_3_90 := bad_of_rows (Order11LowOrbit.A02504.graph 3 90) (Order11LowOrbit.A02504.sourceRows 3 90)
  (Order11LowOrbit.A02504.graph_adj_iff 3 90 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_90 (by decide +kernel) reject_A02504_3_90
def bad_A02504_3_91 := bad_of_rows (Order11LowOrbit.A02504.graph 3 91) (Order11LowOrbit.A02504.sourceRows 3 91)
  (Order11LowOrbit.A02504.graph_adj_iff 3 91 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_91 (by decide +kernel) reject_A02504_3_91
def bad_A02504_3_92 := bad_of_rows (Order11LowOrbit.A02504.graph 3 92) (Order11LowOrbit.A02504.sourceRows 3 92)
  (Order11LowOrbit.A02504.graph_adj_iff 3 92 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_92 (by decide +kernel) reject_A02504_3_92
def bad_A02504_3_93 := bad_of_rows (Order11LowOrbit.A02504.graph 3 93) (Order11LowOrbit.A02504.sourceRows 3 93)
  (Order11LowOrbit.A02504.graph_adj_iff 3 93 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_93 (by decide +kernel) reject_A02504_3_93
def bad_A02504_3_94 := bad_of_rows (Order11LowOrbit.A02504.graph 3 94) (Order11LowOrbit.A02504.sourceRows 3 94)
  (Order11LowOrbit.A02504.graph_adj_iff 3 94 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_94 (by decide +kernel) reject_A02504_3_94
def bad_A02504_3_95 := bad_of_rows (Order11LowOrbit.A02504.graph 3 95) (Order11LowOrbit.A02504.sourceRows 3 95)
  (Order11LowOrbit.A02504.graph_adj_iff 3 95 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_95 (by decide +kernel) reject_A02504_3_95
def bad_A02504_3_96 := bad_of_rows (Order11LowOrbit.A02504.graph 3 96) (Order11LowOrbit.A02504.sourceRows 3 96)
  (Order11LowOrbit.A02504.graph_adj_iff 3 96 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_96 (by decide +kernel) reject_A02504_3_96
def bad_A02504_3_97 := bad_of_rows (Order11LowOrbit.A02504.graph 3 97) (Order11LowOrbit.A02504.sourceRows 3 97)
  (Order11LowOrbit.A02504.graph_adj_iff 3 97 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_97 (by decide +kernel) reject_A02504_3_97
def bad_A02504_3_98 := bad_of_rows (Order11LowOrbit.A02504.graph 3 98) (Order11LowOrbit.A02504.sourceRows 3 98)
  (Order11LowOrbit.A02504.graph_adj_iff 3 98 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_98 (by decide +kernel) reject_A02504_3_98
def bad_A02504_3_99 := bad_of_rows (Order11LowOrbit.A02504.graph 3 99) (Order11LowOrbit.A02504.sourceRows 3 99)
  (Order11LowOrbit.A02504.graph_adj_iff 3 99 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_99 (by decide +kernel) reject_A02504_3_99
def bad_A02504_3_100 := bad_of_rows (Order11LowOrbit.A02504.graph 3 100) (Order11LowOrbit.A02504.sourceRows 3 100)
  (Order11LowOrbit.A02504.graph_adj_iff 3 100 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_100 (by decide +kernel) reject_A02504_3_100
def bad_A02504_3_101 := bad_of_rows (Order11LowOrbit.A02504.graph 3 101) (Order11LowOrbit.A02504.sourceRows 3 101)
  (Order11LowOrbit.A02504.graph_adj_iff 3 101 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_101 (by decide +kernel) reject_A02504_3_101
def bad_A02504_3_102 := bad_of_rows (Order11LowOrbit.A02504.graph 3 102) (Order11LowOrbit.A02504.sourceRows 3 102)
  (Order11LowOrbit.A02504.graph_adj_iff 3 102 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_102 (by decide +kernel) reject_A02504_3_102
def bad_A02504_3_103 := bad_of_rows (Order11LowOrbit.A02504.graph 3 103) (Order11LowOrbit.A02504.sourceRows 3 103)
  (Order11LowOrbit.A02504.graph_adj_iff 3 103 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_103 (by decide +kernel) reject_A02504_3_103
def bad_A02504_3_104 := bad_of_rows (Order11LowOrbit.A02504.graph 3 104) (Order11LowOrbit.A02504.sourceRows 3 104)
  (Order11LowOrbit.A02504.graph_adj_iff 3 104 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_104 (by decide +kernel) reject_A02504_3_104
def bad_A02504_3_105 := bad_of_rows (Order11LowOrbit.A02504.graph 3 105) (Order11LowOrbit.A02504.sourceRows 3 105)
  (Order11LowOrbit.A02504.graph_adj_iff 3 105 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_105 (by decide +kernel) reject_A02504_3_105
def bad_A02504_3_106 := bad_of_rows (Order11LowOrbit.A02504.graph 3 106) (Order11LowOrbit.A02504.sourceRows 3 106)
  (Order11LowOrbit.A02504.graph_adj_iff 3 106 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_106 (by decide +kernel) reject_A02504_3_106
def bad_A02504_3_107 := bad_of_rows (Order11LowOrbit.A02504.graph 3 107) (Order11LowOrbit.A02504.sourceRows 3 107)
  (Order11LowOrbit.A02504.graph_adj_iff 3 107 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_107 (by decide +kernel) reject_A02504_3_107
def bad_A02504_3_108 := bad_of_rows (Order11LowOrbit.A02504.graph 3 108) (Order11LowOrbit.A02504.sourceRows 3 108)
  (Order11LowOrbit.A02504.graph_adj_iff 3 108 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_108 (by decide +kernel) reject_A02504_3_108
def bad_A02504_3_109 := bad_of_rows (Order11LowOrbit.A02504.graph 3 109) (Order11LowOrbit.A02504.sourceRows 3 109)
  (Order11LowOrbit.A02504.graph_adj_iff 3 109 (by decide +kernel) (by decide +kernel))
  rows_A02504_3_109 (by decide +kernel) reject_A02504_3_109
def bad_A03215_0_0 := bad_of_rows (Order11LowOrbit.A03215.graph 0 0) (Order11LowOrbit.A03215.sourceRows 0 0)
  (Order11LowOrbit.A03215.graph_adj_iff 0 0 (by decide +kernel) (by decide +kernel))
  rows_A03215_0_0 (by decide +kernel) reject_A03215_0_0
def bad_A03404_0_0 := bad_of_rows (Order11LowOrbit.A03404.graph 0 0) (Order11LowOrbit.A03404.sourceRows 0 0)
  (Order11LowOrbit.A03404.graph_adj_iff 0 0 (by decide +kernel) (by decide +kernel))
  rows_A03404_0_0 (by decide +kernel) reject_A03404_0_0
def bad_A03404_1_0 := bad_of_rows (Order11LowOrbit.A03404.graph 1 0) (Order11LowOrbit.A03404.sourceRows 1 0)
  (Order11LowOrbit.A03404.graph_adj_iff 1 0 (by decide +kernel) (by decide +kernel))
  rows_A03404_1_0 (by decide +kernel) reject_A03404_1_0
def bad_A03404_1_1 := bad_of_rows (Order11LowOrbit.A03404.graph 1 1) (Order11LowOrbit.A03404.sourceRows 1 1)
  (Order11LowOrbit.A03404.graph_adj_iff 1 1 (by decide +kernel) (by decide +kernel))
  rows_A03404_1_1 (by decide +kernel) reject_A03404_1_1
def bad_A03404_1_2 := bad_of_rows (Order11LowOrbit.A03404.graph 1 2) (Order11LowOrbit.A03404.sourceRows 1 2)
  (Order11LowOrbit.A03404.graph_adj_iff 1 2 (by decide +kernel) (by decide +kernel))
  rows_A03404_1_2 (by decide +kernel) reject_A03404_1_2
def bad_A03404_1_3 := bad_of_rows (Order11LowOrbit.A03404.graph 1 3) (Order11LowOrbit.A03404.sourceRows 1 3)
  (Order11LowOrbit.A03404.graph_adj_iff 1 3 (by decide +kernel) (by decide +kernel))
  rows_A03404_1_3 (by decide +kernel) reject_A03404_1_3
def bad_A03404_1_4 := bad_of_rows (Order11LowOrbit.A03404.graph 1 4) (Order11LowOrbit.A03404.sourceRows 1 4)
  (Order11LowOrbit.A03404.graph_adj_iff 1 4 (by decide +kernel) (by decide +kernel))
  rows_A03404_1_4 (by decide +kernel) reject_A03404_1_4
def bad_A04115_0_0 := bad_of_rows (Order11LowOrbit.A04115.graph 0 0) (Order11LowOrbit.A04115.sourceRows 0 0)
  (Order11LowOrbit.A04115.graph_adj_iff 0 0 (by decide +kernel) (by decide +kernel))
  rows_A04115_0_0 (by decide +kernel) reject_A04115_0_0
def bad_A04115_1_0 := bad_of_rows (Order11LowOrbit.A04115.graph 1 0) (Order11LowOrbit.A04115.sourceRows 1 0)
  (Order11LowOrbit.A04115.graph_adj_iff 1 0 (by decide +kernel) (by decide +kernel))
  rows_A04115_1_0 (by decide +kernel) reject_A04115_1_0
def bad_A04115_1_1 := bad_of_rows (Order11LowOrbit.A04115.graph 1 1) (Order11LowOrbit.A04115.sourceRows 1 1)
  (Order11LowOrbit.A04115.graph_adj_iff 1 1 (by decide +kernel) (by decide +kernel))
  rows_A04115_1_1 (by decide +kernel) reject_A04115_1_1
def bad_A04115_1_2 := bad_of_rows (Order11LowOrbit.A04115.graph 1 2) (Order11LowOrbit.A04115.sourceRows 1 2)
  (Order11LowOrbit.A04115.graph_adj_iff 1 2 (by decide +kernel) (by decide +kernel))
  rows_A04115_1_2 (by decide +kernel) reject_A04115_1_2
def bad_A04115_1_3 := bad_of_rows (Order11LowOrbit.A04115.graph 1 3) (Order11LowOrbit.A04115.sourceRows 1 3)
  (Order11LowOrbit.A04115.graph_adj_iff 1 3 (by decide +kernel) (by decide +kernel))
  rows_A04115_1_3 (by decide +kernel) reject_A04115_1_3
def bad_A04115_1_4 := bad_of_rows (Order11LowOrbit.A04115.graph 1 4) (Order11LowOrbit.A04115.sourceRows 1 4)
  (Order11LowOrbit.A04115.graph_adj_iff 1 4 (by decide +kernel) (by decide +kernel))
  rows_A04115_1_4 (by decide +kernel) reject_A04115_1_4
def bad_A04115_2_0 := bad_of_rows (Order11LowOrbit.A04115.graph 2 0) (Order11LowOrbit.A04115.sourceRows 2 0)
  (Order11LowOrbit.A04115.graph_adj_iff 2 0 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_0 (by decide +kernel) reject_A04115_2_0
def bad_A04115_2_1 := bad_of_rows (Order11LowOrbit.A04115.graph 2 1) (Order11LowOrbit.A04115.sourceRows 2 1)
  (Order11LowOrbit.A04115.graph_adj_iff 2 1 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_1 (by decide +kernel) reject_A04115_2_1
def bad_A04115_2_2 := bad_of_rows (Order11LowOrbit.A04115.graph 2 2) (Order11LowOrbit.A04115.sourceRows 2 2)
  (Order11LowOrbit.A04115.graph_adj_iff 2 2 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_2 (by decide +kernel) reject_A04115_2_2
def bad_A04115_2_3 := bad_of_rows (Order11LowOrbit.A04115.graph 2 3) (Order11LowOrbit.A04115.sourceRows 2 3)
  (Order11LowOrbit.A04115.graph_adj_iff 2 3 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_3 (by decide +kernel) reject_A04115_2_3
def bad_A04115_2_4 := bad_of_rows (Order11LowOrbit.A04115.graph 2 4) (Order11LowOrbit.A04115.sourceRows 2 4)
  (Order11LowOrbit.A04115.graph_adj_iff 2 4 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_4 (by decide +kernel) reject_A04115_2_4
def bad_A04115_2_5 := bad_of_rows (Order11LowOrbit.A04115.graph 2 5) (Order11LowOrbit.A04115.sourceRows 2 5)
  (Order11LowOrbit.A04115.graph_adj_iff 2 5 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_5 (by decide +kernel) reject_A04115_2_5
def bad_A04115_2_6 := bad_of_rows (Order11LowOrbit.A04115.graph 2 6) (Order11LowOrbit.A04115.sourceRows 2 6)
  (Order11LowOrbit.A04115.graph_adj_iff 2 6 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_6 (by decide +kernel) reject_A04115_2_6
def bad_A04115_2_7 := bad_of_rows (Order11LowOrbit.A04115.graph 2 7) (Order11LowOrbit.A04115.sourceRows 2 7)
  (Order11LowOrbit.A04115.graph_adj_iff 2 7 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_7 (by decide +kernel) reject_A04115_2_7
def bad_A04115_2_8 := bad_of_rows (Order11LowOrbit.A04115.graph 2 8) (Order11LowOrbit.A04115.sourceRows 2 8)
  (Order11LowOrbit.A04115.graph_adj_iff 2 8 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_8 (by decide +kernel) reject_A04115_2_8
def bad_A04115_2_9 := bad_of_rows (Order11LowOrbit.A04115.graph 2 9) (Order11LowOrbit.A04115.sourceRows 2 9)
  (Order11LowOrbit.A04115.graph_adj_iff 2 9 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_9 (by decide +kernel) reject_A04115_2_9
def bad_A04115_2_10 := bad_of_rows (Order11LowOrbit.A04115.graph 2 10) (Order11LowOrbit.A04115.sourceRows 2 10)
  (Order11LowOrbit.A04115.graph_adj_iff 2 10 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_10 (by decide +kernel) reject_A04115_2_10
def bad_A04115_2_11 := bad_of_rows (Order11LowOrbit.A04115.graph 2 11) (Order11LowOrbit.A04115.sourceRows 2 11)
  (Order11LowOrbit.A04115.graph_adj_iff 2 11 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_11 (by decide +kernel) reject_A04115_2_11
def bad_A04115_2_12 := bad_of_rows (Order11LowOrbit.A04115.graph 2 12) (Order11LowOrbit.A04115.sourceRows 2 12)
  (Order11LowOrbit.A04115.graph_adj_iff 2 12 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_12 (by decide +kernel) reject_A04115_2_12
def bad_A04115_2_13 := bad_of_rows (Order11LowOrbit.A04115.graph 2 13) (Order11LowOrbit.A04115.sourceRows 2 13)
  (Order11LowOrbit.A04115.graph_adj_iff 2 13 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_13 (by decide +kernel) reject_A04115_2_13
def bad_A04115_2_14 := bad_of_rows (Order11LowOrbit.A04115.graph 2 14) (Order11LowOrbit.A04115.sourceRows 2 14)
  (Order11LowOrbit.A04115.graph_adj_iff 2 14 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_14 (by decide +kernel) reject_A04115_2_14
def bad_A04115_2_15 := bad_of_rows (Order11LowOrbit.A04115.graph 2 15) (Order11LowOrbit.A04115.sourceRows 2 15)
  (Order11LowOrbit.A04115.graph_adj_iff 2 15 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_15 (by decide +kernel) reject_A04115_2_15
def bad_A04115_2_16 := bad_of_rows (Order11LowOrbit.A04115.graph 2 16) (Order11LowOrbit.A04115.sourceRows 2 16)
  (Order11LowOrbit.A04115.graph_adj_iff 2 16 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_16 (by decide +kernel) reject_A04115_2_16
def bad_A04115_2_17 := bad_of_rows (Order11LowOrbit.A04115.graph 2 17) (Order11LowOrbit.A04115.sourceRows 2 17)
  (Order11LowOrbit.A04115.graph_adj_iff 2 17 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_17 (by decide +kernel) reject_A04115_2_17
def bad_A04115_2_18 := bad_of_rows (Order11LowOrbit.A04115.graph 2 18) (Order11LowOrbit.A04115.sourceRows 2 18)
  (Order11LowOrbit.A04115.graph_adj_iff 2 18 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_18 (by decide +kernel) reject_A04115_2_18
def bad_A04115_2_19 := bad_of_rows (Order11LowOrbit.A04115.graph 2 19) (Order11LowOrbit.A04115.sourceRows 2 19)
  (Order11LowOrbit.A04115.graph_adj_iff 2 19 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_19 (by decide +kernel) reject_A04115_2_19
def bad_A04115_2_20 := bad_of_rows (Order11LowOrbit.A04115.graph 2 20) (Order11LowOrbit.A04115.sourceRows 2 20)
  (Order11LowOrbit.A04115.graph_adj_iff 2 20 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_20 (by decide +kernel) reject_A04115_2_20
def bad_A04115_2_21 := bad_of_rows (Order11LowOrbit.A04115.graph 2 21) (Order11LowOrbit.A04115.sourceRows 2 21)
  (Order11LowOrbit.A04115.graph_adj_iff 2 21 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_21 (by decide +kernel) reject_A04115_2_21
def bad_A04115_2_22 := bad_of_rows (Order11LowOrbit.A04115.graph 2 22) (Order11LowOrbit.A04115.sourceRows 2 22)
  (Order11LowOrbit.A04115.graph_adj_iff 2 22 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_22 (by decide +kernel) reject_A04115_2_22
def bad_A04115_2_23 := bad_of_rows (Order11LowOrbit.A04115.graph 2 23) (Order11LowOrbit.A04115.sourceRows 2 23)
  (Order11LowOrbit.A04115.graph_adj_iff 2 23 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_23 (by decide +kernel) reject_A04115_2_23
def bad_A04115_2_24 := bad_of_rows (Order11LowOrbit.A04115.graph 2 24) (Order11LowOrbit.A04115.sourceRows 2 24)
  (Order11LowOrbit.A04115.graph_adj_iff 2 24 (by decide +kernel) (by decide +kernel))
  rows_A04115_2_24 (by decide +kernel) reject_A04115_2_24
def bad_A04115_3_0 := bad_of_rows (Order11LowOrbit.A04115.graph 3 0) (Order11LowOrbit.A04115.sourceRows 3 0)
  (Order11LowOrbit.A04115.graph_adj_iff 3 0 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_0 (by decide +kernel) reject_A04115_3_0
def bad_A04115_3_1 := bad_of_rows (Order11LowOrbit.A04115.graph 3 1) (Order11LowOrbit.A04115.sourceRows 3 1)
  (Order11LowOrbit.A04115.graph_adj_iff 3 1 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_1 (by decide +kernel) reject_A04115_3_1
def bad_A04115_3_2 := bad_of_rows (Order11LowOrbit.A04115.graph 3 2) (Order11LowOrbit.A04115.sourceRows 3 2)
  (Order11LowOrbit.A04115.graph_adj_iff 3 2 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_2 (by decide +kernel) reject_A04115_3_2
def bad_A04115_3_3 := bad_of_rows (Order11LowOrbit.A04115.graph 3 3) (Order11LowOrbit.A04115.sourceRows 3 3)
  (Order11LowOrbit.A04115.graph_adj_iff 3 3 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_3 (by decide +kernel) reject_A04115_3_3
def bad_A04115_3_4 := bad_of_rows (Order11LowOrbit.A04115.graph 3 4) (Order11LowOrbit.A04115.sourceRows 3 4)
  (Order11LowOrbit.A04115.graph_adj_iff 3 4 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_4 (by decide +kernel) reject_A04115_3_4
def bad_A04115_3_5 := bad_of_rows (Order11LowOrbit.A04115.graph 3 5) (Order11LowOrbit.A04115.sourceRows 3 5)
  (Order11LowOrbit.A04115.graph_adj_iff 3 5 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_5 (by decide +kernel) reject_A04115_3_5
def bad_A04115_3_6 := bad_of_rows (Order11LowOrbit.A04115.graph 3 6) (Order11LowOrbit.A04115.sourceRows 3 6)
  (Order11LowOrbit.A04115.graph_adj_iff 3 6 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_6 (by decide +kernel) reject_A04115_3_6
def bad_A04115_3_7 := bad_of_rows (Order11LowOrbit.A04115.graph 3 7) (Order11LowOrbit.A04115.sourceRows 3 7)
  (Order11LowOrbit.A04115.graph_adj_iff 3 7 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_7 (by decide +kernel) reject_A04115_3_7
def bad_A04115_3_8 := bad_of_rows (Order11LowOrbit.A04115.graph 3 8) (Order11LowOrbit.A04115.sourceRows 3 8)
  (Order11LowOrbit.A04115.graph_adj_iff 3 8 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_8 (by decide +kernel) reject_A04115_3_8
def bad_A04115_3_9 := bad_of_rows (Order11LowOrbit.A04115.graph 3 9) (Order11LowOrbit.A04115.sourceRows 3 9)
  (Order11LowOrbit.A04115.graph_adj_iff 3 9 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_9 (by decide +kernel) reject_A04115_3_9
def bad_A04115_3_10 := bad_of_rows (Order11LowOrbit.A04115.graph 3 10) (Order11LowOrbit.A04115.sourceRows 3 10)
  (Order11LowOrbit.A04115.graph_adj_iff 3 10 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_10 (by decide +kernel) reject_A04115_3_10
def bad_A04115_3_11 := bad_of_rows (Order11LowOrbit.A04115.graph 3 11) (Order11LowOrbit.A04115.sourceRows 3 11)
  (Order11LowOrbit.A04115.graph_adj_iff 3 11 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_11 (by decide +kernel) reject_A04115_3_11
def bad_A04115_3_12 := bad_of_rows (Order11LowOrbit.A04115.graph 3 12) (Order11LowOrbit.A04115.sourceRows 3 12)
  (Order11LowOrbit.A04115.graph_adj_iff 3 12 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_12 (by decide +kernel) reject_A04115_3_12
def bad_A04115_3_13 := bad_of_rows (Order11LowOrbit.A04115.graph 3 13) (Order11LowOrbit.A04115.sourceRows 3 13)
  (Order11LowOrbit.A04115.graph_adj_iff 3 13 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_13 (by decide +kernel) reject_A04115_3_13
def bad_A04115_3_14 := bad_of_rows (Order11LowOrbit.A04115.graph 3 14) (Order11LowOrbit.A04115.sourceRows 3 14)
  (Order11LowOrbit.A04115.graph_adj_iff 3 14 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_14 (by decide +kernel) reject_A04115_3_14
def bad_A04115_3_15 := bad_of_rows (Order11LowOrbit.A04115.graph 3 15) (Order11LowOrbit.A04115.sourceRows 3 15)
  (Order11LowOrbit.A04115.graph_adj_iff 3 15 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_15 (by decide +kernel) reject_A04115_3_15
def bad_A04115_3_16 := bad_of_rows (Order11LowOrbit.A04115.graph 3 16) (Order11LowOrbit.A04115.sourceRows 3 16)
  (Order11LowOrbit.A04115.graph_adj_iff 3 16 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_16 (by decide +kernel) reject_A04115_3_16
def bad_A04115_3_17 := bad_of_rows (Order11LowOrbit.A04115.graph 3 17) (Order11LowOrbit.A04115.sourceRows 3 17)
  (Order11LowOrbit.A04115.graph_adj_iff 3 17 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_17 (by decide +kernel) reject_A04115_3_17
def bad_A04115_3_18 := bad_of_rows (Order11LowOrbit.A04115.graph 3 18) (Order11LowOrbit.A04115.sourceRows 3 18)
  (Order11LowOrbit.A04115.graph_adj_iff 3 18 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_18 (by decide +kernel) reject_A04115_3_18
def bad_A04115_3_19 := bad_of_rows (Order11LowOrbit.A04115.graph 3 19) (Order11LowOrbit.A04115.sourceRows 3 19)
  (Order11LowOrbit.A04115.graph_adj_iff 3 19 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_19 (by decide +kernel) reject_A04115_3_19
def bad_A04115_3_20 := bad_of_rows (Order11LowOrbit.A04115.graph 3 20) (Order11LowOrbit.A04115.sourceRows 3 20)
  (Order11LowOrbit.A04115.graph_adj_iff 3 20 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_20 (by decide +kernel) reject_A04115_3_20
def bad_A04115_3_21 := bad_of_rows (Order11LowOrbit.A04115.graph 3 21) (Order11LowOrbit.A04115.sourceRows 3 21)
  (Order11LowOrbit.A04115.graph_adj_iff 3 21 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_21 (by decide +kernel) reject_A04115_3_21
def bad_A04115_3_22 := bad_of_rows (Order11LowOrbit.A04115.graph 3 22) (Order11LowOrbit.A04115.sourceRows 3 22)
  (Order11LowOrbit.A04115.graph_adj_iff 3 22 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_22 (by decide +kernel) reject_A04115_3_22
def bad_A04115_3_23 := bad_of_rows (Order11LowOrbit.A04115.graph 3 23) (Order11LowOrbit.A04115.sourceRows 3 23)
  (Order11LowOrbit.A04115.graph_adj_iff 3 23 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_23 (by decide +kernel) reject_A04115_3_23
def bad_A04115_3_24 := bad_of_rows (Order11LowOrbit.A04115.graph 3 24) (Order11LowOrbit.A04115.sourceRows 3 24)
  (Order11LowOrbit.A04115.graph_adj_iff 3 24 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_24 (by decide +kernel) reject_A04115_3_24
def bad_A04115_3_25 := bad_of_rows (Order11LowOrbit.A04115.graph 3 25) (Order11LowOrbit.A04115.sourceRows 3 25)
  (Order11LowOrbit.A04115.graph_adj_iff 3 25 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_25 (by decide +kernel) reject_A04115_3_25
def bad_A04115_3_26 := bad_of_rows (Order11LowOrbit.A04115.graph 3 26) (Order11LowOrbit.A04115.sourceRows 3 26)
  (Order11LowOrbit.A04115.graph_adj_iff 3 26 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_26 (by decide +kernel) reject_A04115_3_26
def bad_A04115_3_27 := bad_of_rows (Order11LowOrbit.A04115.graph 3 27) (Order11LowOrbit.A04115.sourceRows 3 27)
  (Order11LowOrbit.A04115.graph_adj_iff 3 27 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_27 (by decide +kernel) reject_A04115_3_27
def bad_A04115_3_28 := bad_of_rows (Order11LowOrbit.A04115.graph 3 28) (Order11LowOrbit.A04115.sourceRows 3 28)
  (Order11LowOrbit.A04115.graph_adj_iff 3 28 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_28 (by decide +kernel) reject_A04115_3_28
def bad_A04115_3_29 := bad_of_rows (Order11LowOrbit.A04115.graph 3 29) (Order11LowOrbit.A04115.sourceRows 3 29)
  (Order11LowOrbit.A04115.graph_adj_iff 3 29 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_29 (by decide +kernel) reject_A04115_3_29
def bad_A04115_3_30 := bad_of_rows (Order11LowOrbit.A04115.graph 3 30) (Order11LowOrbit.A04115.sourceRows 3 30)
  (Order11LowOrbit.A04115.graph_adj_iff 3 30 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_30 (by decide +kernel) reject_A04115_3_30
def bad_A04115_3_31 := bad_of_rows (Order11LowOrbit.A04115.graph 3 31) (Order11LowOrbit.A04115.sourceRows 3 31)
  (Order11LowOrbit.A04115.graph_adj_iff 3 31 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_31 (by decide +kernel) reject_A04115_3_31
def bad_A04115_3_32 := bad_of_rows (Order11LowOrbit.A04115.graph 3 32) (Order11LowOrbit.A04115.sourceRows 3 32)
  (Order11LowOrbit.A04115.graph_adj_iff 3 32 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_32 (by decide +kernel) reject_A04115_3_32
def bad_A04115_3_33 := bad_of_rows (Order11LowOrbit.A04115.graph 3 33) (Order11LowOrbit.A04115.sourceRows 3 33)
  (Order11LowOrbit.A04115.graph_adj_iff 3 33 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_33 (by decide +kernel) reject_A04115_3_33
def bad_A04115_3_34 := bad_of_rows (Order11LowOrbit.A04115.graph 3 34) (Order11LowOrbit.A04115.sourceRows 3 34)
  (Order11LowOrbit.A04115.graph_adj_iff 3 34 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_34 (by decide +kernel) reject_A04115_3_34
def bad_A04115_3_35 := bad_of_rows (Order11LowOrbit.A04115.graph 3 35) (Order11LowOrbit.A04115.sourceRows 3 35)
  (Order11LowOrbit.A04115.graph_adj_iff 3 35 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_35 (by decide +kernel) reject_A04115_3_35
def bad_A04115_3_36 := bad_of_rows (Order11LowOrbit.A04115.graph 3 36) (Order11LowOrbit.A04115.sourceRows 3 36)
  (Order11LowOrbit.A04115.graph_adj_iff 3 36 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_36 (by decide +kernel) reject_A04115_3_36
def bad_A04115_3_37 := bad_of_rows (Order11LowOrbit.A04115.graph 3 37) (Order11LowOrbit.A04115.sourceRows 3 37)
  (Order11LowOrbit.A04115.graph_adj_iff 3 37 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_37 (by decide +kernel) reject_A04115_3_37
def bad_A04115_3_38 := bad_of_rows (Order11LowOrbit.A04115.graph 3 38) (Order11LowOrbit.A04115.sourceRows 3 38)
  (Order11LowOrbit.A04115.graph_adj_iff 3 38 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_38 (by decide +kernel) reject_A04115_3_38
def bad_A04115_3_39 := bad_of_rows (Order11LowOrbit.A04115.graph 3 39) (Order11LowOrbit.A04115.sourceRows 3 39)
  (Order11LowOrbit.A04115.graph_adj_iff 3 39 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_39 (by decide +kernel) reject_A04115_3_39
def bad_A04115_3_40 := bad_of_rows (Order11LowOrbit.A04115.graph 3 40) (Order11LowOrbit.A04115.sourceRows 3 40)
  (Order11LowOrbit.A04115.graph_adj_iff 3 40 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_40 (by decide +kernel) reject_A04115_3_40
def bad_A04115_3_41 := bad_of_rows (Order11LowOrbit.A04115.graph 3 41) (Order11LowOrbit.A04115.sourceRows 3 41)
  (Order11LowOrbit.A04115.graph_adj_iff 3 41 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_41 (by decide +kernel) reject_A04115_3_41
def bad_A04115_3_42 := bad_of_rows (Order11LowOrbit.A04115.graph 3 42) (Order11LowOrbit.A04115.sourceRows 3 42)
  (Order11LowOrbit.A04115.graph_adj_iff 3 42 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_42 (by decide +kernel) reject_A04115_3_42
def bad_A04115_3_43 := bad_of_rows (Order11LowOrbit.A04115.graph 3 43) (Order11LowOrbit.A04115.sourceRows 3 43)
  (Order11LowOrbit.A04115.graph_adj_iff 3 43 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_43 (by decide +kernel) reject_A04115_3_43
def bad_A04115_3_44 := bad_of_rows (Order11LowOrbit.A04115.graph 3 44) (Order11LowOrbit.A04115.sourceRows 3 44)
  (Order11LowOrbit.A04115.graph_adj_iff 3 44 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_44 (by decide +kernel) reject_A04115_3_44
def bad_A04115_3_45 := bad_of_rows (Order11LowOrbit.A04115.graph 3 45) (Order11LowOrbit.A04115.sourceRows 3 45)
  (Order11LowOrbit.A04115.graph_adj_iff 3 45 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_45 (by decide +kernel) reject_A04115_3_45
def bad_A04115_3_46 := bad_of_rows (Order11LowOrbit.A04115.graph 3 46) (Order11LowOrbit.A04115.sourceRows 3 46)
  (Order11LowOrbit.A04115.graph_adj_iff 3 46 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_46 (by decide +kernel) reject_A04115_3_46
def bad_A04115_3_47 := bad_of_rows (Order11LowOrbit.A04115.graph 3 47) (Order11LowOrbit.A04115.sourceRows 3 47)
  (Order11LowOrbit.A04115.graph_adj_iff 3 47 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_47 (by decide +kernel) reject_A04115_3_47
def bad_A04115_3_48 := bad_of_rows (Order11LowOrbit.A04115.graph 3 48) (Order11LowOrbit.A04115.sourceRows 3 48)
  (Order11LowOrbit.A04115.graph_adj_iff 3 48 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_48 (by decide +kernel) reject_A04115_3_48
def bad_A04115_3_49 := bad_of_rows (Order11LowOrbit.A04115.graph 3 49) (Order11LowOrbit.A04115.sourceRows 3 49)
  (Order11LowOrbit.A04115.graph_adj_iff 3 49 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_49 (by decide +kernel) reject_A04115_3_49
def bad_A04115_3_50 := bad_of_rows (Order11LowOrbit.A04115.graph 3 50) (Order11LowOrbit.A04115.sourceRows 3 50)
  (Order11LowOrbit.A04115.graph_adj_iff 3 50 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_50 (by decide +kernel) reject_A04115_3_50
def bad_A04115_3_51 := bad_of_rows (Order11LowOrbit.A04115.graph 3 51) (Order11LowOrbit.A04115.sourceRows 3 51)
  (Order11LowOrbit.A04115.graph_adj_iff 3 51 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_51 (by decide +kernel) reject_A04115_3_51
def bad_A04115_3_52 := bad_of_rows (Order11LowOrbit.A04115.graph 3 52) (Order11LowOrbit.A04115.sourceRows 3 52)
  (Order11LowOrbit.A04115.graph_adj_iff 3 52 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_52 (by decide +kernel) reject_A04115_3_52
def bad_A04115_3_53 := bad_of_rows (Order11LowOrbit.A04115.graph 3 53) (Order11LowOrbit.A04115.sourceRows 3 53)
  (Order11LowOrbit.A04115.graph_adj_iff 3 53 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_53 (by decide +kernel) reject_A04115_3_53
def bad_A04115_3_54 := bad_of_rows (Order11LowOrbit.A04115.graph 3 54) (Order11LowOrbit.A04115.sourceRows 3 54)
  (Order11LowOrbit.A04115.graph_adj_iff 3 54 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_54 (by decide +kernel) reject_A04115_3_54
def bad_A04115_3_55 := bad_of_rows (Order11LowOrbit.A04115.graph 3 55) (Order11LowOrbit.A04115.sourceRows 3 55)
  (Order11LowOrbit.A04115.graph_adj_iff 3 55 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_55 (by decide +kernel) reject_A04115_3_55
def bad_A04115_3_56 := bad_of_rows (Order11LowOrbit.A04115.graph 3 56) (Order11LowOrbit.A04115.sourceRows 3 56)
  (Order11LowOrbit.A04115.graph_adj_iff 3 56 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_56 (by decide +kernel) reject_A04115_3_56
def bad_A04115_3_57 := bad_of_rows (Order11LowOrbit.A04115.graph 3 57) (Order11LowOrbit.A04115.sourceRows 3 57)
  (Order11LowOrbit.A04115.graph_adj_iff 3 57 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_57 (by decide +kernel) reject_A04115_3_57
def bad_A04115_3_58 := bad_of_rows (Order11LowOrbit.A04115.graph 3 58) (Order11LowOrbit.A04115.sourceRows 3 58)
  (Order11LowOrbit.A04115.graph_adj_iff 3 58 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_58 (by decide +kernel) reject_A04115_3_58
def bad_A04115_3_59 := bad_of_rows (Order11LowOrbit.A04115.graph 3 59) (Order11LowOrbit.A04115.sourceRows 3 59)
  (Order11LowOrbit.A04115.graph_adj_iff 3 59 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_59 (by decide +kernel) reject_A04115_3_59
def bad_A04115_3_60 := bad_of_rows (Order11LowOrbit.A04115.graph 3 60) (Order11LowOrbit.A04115.sourceRows 3 60)
  (Order11LowOrbit.A04115.graph_adj_iff 3 60 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_60 (by decide +kernel) reject_A04115_3_60
def bad_A04115_3_61 := bad_of_rows (Order11LowOrbit.A04115.graph 3 61) (Order11LowOrbit.A04115.sourceRows 3 61)
  (Order11LowOrbit.A04115.graph_adj_iff 3 61 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_61 (by decide +kernel) reject_A04115_3_61
def bad_A04115_3_62 := bad_of_rows (Order11LowOrbit.A04115.graph 3 62) (Order11LowOrbit.A04115.sourceRows 3 62)
  (Order11LowOrbit.A04115.graph_adj_iff 3 62 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_62 (by decide +kernel) reject_A04115_3_62
def bad_A04115_3_63 := bad_of_rows (Order11LowOrbit.A04115.graph 3 63) (Order11LowOrbit.A04115.sourceRows 3 63)
  (Order11LowOrbit.A04115.graph_adj_iff 3 63 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_63 (by decide +kernel) reject_A04115_3_63
def bad_A04115_3_64 := bad_of_rows (Order11LowOrbit.A04115.graph 3 64) (Order11LowOrbit.A04115.sourceRows 3 64)
  (Order11LowOrbit.A04115.graph_adj_iff 3 64 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_64 (by decide +kernel) reject_A04115_3_64
def bad_A04115_3_65 := bad_of_rows (Order11LowOrbit.A04115.graph 3 65) (Order11LowOrbit.A04115.sourceRows 3 65)
  (Order11LowOrbit.A04115.graph_adj_iff 3 65 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_65 (by decide +kernel) reject_A04115_3_65
def bad_A04115_3_66 := bad_of_rows (Order11LowOrbit.A04115.graph 3 66) (Order11LowOrbit.A04115.sourceRows 3 66)
  (Order11LowOrbit.A04115.graph_adj_iff 3 66 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_66 (by decide +kernel) reject_A04115_3_66
def bad_A04115_3_67 := bad_of_rows (Order11LowOrbit.A04115.graph 3 67) (Order11LowOrbit.A04115.sourceRows 3 67)
  (Order11LowOrbit.A04115.graph_adj_iff 3 67 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_67 (by decide +kernel) reject_A04115_3_67
def bad_A04115_3_68 := bad_of_rows (Order11LowOrbit.A04115.graph 3 68) (Order11LowOrbit.A04115.sourceRows 3 68)
  (Order11LowOrbit.A04115.graph_adj_iff 3 68 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_68 (by decide +kernel) reject_A04115_3_68
def bad_A04115_3_69 := bad_of_rows (Order11LowOrbit.A04115.graph 3 69) (Order11LowOrbit.A04115.sourceRows 3 69)
  (Order11LowOrbit.A04115.graph_adj_iff 3 69 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_69 (by decide +kernel) reject_A04115_3_69
def bad_A04115_3_70 := bad_of_rows (Order11LowOrbit.A04115.graph 3 70) (Order11LowOrbit.A04115.sourceRows 3 70)
  (Order11LowOrbit.A04115.graph_adj_iff 3 70 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_70 (by decide +kernel) reject_A04115_3_70
def bad_A04115_3_71 := bad_of_rows (Order11LowOrbit.A04115.graph 3 71) (Order11LowOrbit.A04115.sourceRows 3 71)
  (Order11LowOrbit.A04115.graph_adj_iff 3 71 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_71 (by decide +kernel) reject_A04115_3_71
def bad_A04115_3_72 := bad_of_rows (Order11LowOrbit.A04115.graph 3 72) (Order11LowOrbit.A04115.sourceRows 3 72)
  (Order11LowOrbit.A04115.graph_adj_iff 3 72 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_72 (by decide +kernel) reject_A04115_3_72
def bad_A04115_3_73 := bad_of_rows (Order11LowOrbit.A04115.graph 3 73) (Order11LowOrbit.A04115.sourceRows 3 73)
  (Order11LowOrbit.A04115.graph_adj_iff 3 73 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_73 (by decide +kernel) reject_A04115_3_73
def bad_A04115_3_74 := bad_of_rows (Order11LowOrbit.A04115.graph 3 74) (Order11LowOrbit.A04115.sourceRows 3 74)
  (Order11LowOrbit.A04115.graph_adj_iff 3 74 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_74 (by decide +kernel) reject_A04115_3_74
def bad_A04115_3_75 := bad_of_rows (Order11LowOrbit.A04115.graph 3 75) (Order11LowOrbit.A04115.sourceRows 3 75)
  (Order11LowOrbit.A04115.graph_adj_iff 3 75 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_75 (by decide +kernel) reject_A04115_3_75
def bad_A04115_3_76 := bad_of_rows (Order11LowOrbit.A04115.graph 3 76) (Order11LowOrbit.A04115.sourceRows 3 76)
  (Order11LowOrbit.A04115.graph_adj_iff 3 76 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_76 (by decide +kernel) reject_A04115_3_76
def bad_A04115_3_77 := bad_of_rows (Order11LowOrbit.A04115.graph 3 77) (Order11LowOrbit.A04115.sourceRows 3 77)
  (Order11LowOrbit.A04115.graph_adj_iff 3 77 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_77 (by decide +kernel) reject_A04115_3_77
def bad_A04115_3_78 := bad_of_rows (Order11LowOrbit.A04115.graph 3 78) (Order11LowOrbit.A04115.sourceRows 3 78)
  (Order11LowOrbit.A04115.graph_adj_iff 3 78 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_78 (by decide +kernel) reject_A04115_3_78
def bad_A04115_3_79 := bad_of_rows (Order11LowOrbit.A04115.graph 3 79) (Order11LowOrbit.A04115.sourceRows 3 79)
  (Order11LowOrbit.A04115.graph_adj_iff 3 79 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_79 (by decide +kernel) reject_A04115_3_79
def bad_A04115_3_80 := bad_of_rows (Order11LowOrbit.A04115.graph 3 80) (Order11LowOrbit.A04115.sourceRows 3 80)
  (Order11LowOrbit.A04115.graph_adj_iff 3 80 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_80 (by decide +kernel) reject_A04115_3_80
def bad_A04115_3_81 := bad_of_rows (Order11LowOrbit.A04115.graph 3 81) (Order11LowOrbit.A04115.sourceRows 3 81)
  (Order11LowOrbit.A04115.graph_adj_iff 3 81 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_81 (by decide +kernel) reject_A04115_3_81
def bad_A04115_3_82 := bad_of_rows (Order11LowOrbit.A04115.graph 3 82) (Order11LowOrbit.A04115.sourceRows 3 82)
  (Order11LowOrbit.A04115.graph_adj_iff 3 82 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_82 (by decide +kernel) reject_A04115_3_82
def bad_A04115_3_83 := bad_of_rows (Order11LowOrbit.A04115.graph 3 83) (Order11LowOrbit.A04115.sourceRows 3 83)
  (Order11LowOrbit.A04115.graph_adj_iff 3 83 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_83 (by decide +kernel) reject_A04115_3_83
def bad_A04115_3_84 := bad_of_rows (Order11LowOrbit.A04115.graph 3 84) (Order11LowOrbit.A04115.sourceRows 3 84)
  (Order11LowOrbit.A04115.graph_adj_iff 3 84 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_84 (by decide +kernel) reject_A04115_3_84
def bad_A04115_3_85 := bad_of_rows (Order11LowOrbit.A04115.graph 3 85) (Order11LowOrbit.A04115.sourceRows 3 85)
  (Order11LowOrbit.A04115.graph_adj_iff 3 85 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_85 (by decide +kernel) reject_A04115_3_85
def bad_A04115_3_86 := bad_of_rows (Order11LowOrbit.A04115.graph 3 86) (Order11LowOrbit.A04115.sourceRows 3 86)
  (Order11LowOrbit.A04115.graph_adj_iff 3 86 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_86 (by decide +kernel) reject_A04115_3_86
def bad_A04115_3_87 := bad_of_rows (Order11LowOrbit.A04115.graph 3 87) (Order11LowOrbit.A04115.sourceRows 3 87)
  (Order11LowOrbit.A04115.graph_adj_iff 3 87 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_87 (by decide +kernel) reject_A04115_3_87
def bad_A04115_3_88 := bad_of_rows (Order11LowOrbit.A04115.graph 3 88) (Order11LowOrbit.A04115.sourceRows 3 88)
  (Order11LowOrbit.A04115.graph_adj_iff 3 88 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_88 (by decide +kernel) reject_A04115_3_88
def bad_A04115_3_89 := bad_of_rows (Order11LowOrbit.A04115.graph 3 89) (Order11LowOrbit.A04115.sourceRows 3 89)
  (Order11LowOrbit.A04115.graph_adj_iff 3 89 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_89 (by decide +kernel) reject_A04115_3_89
def bad_A04115_3_90 := bad_of_rows (Order11LowOrbit.A04115.graph 3 90) (Order11LowOrbit.A04115.sourceRows 3 90)
  (Order11LowOrbit.A04115.graph_adj_iff 3 90 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_90 (by decide +kernel) reject_A04115_3_90
def bad_A04115_3_91 := bad_of_rows (Order11LowOrbit.A04115.graph 3 91) (Order11LowOrbit.A04115.sourceRows 3 91)
  (Order11LowOrbit.A04115.graph_adj_iff 3 91 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_91 (by decide +kernel) reject_A04115_3_91
def bad_A04115_3_92 := bad_of_rows (Order11LowOrbit.A04115.graph 3 92) (Order11LowOrbit.A04115.sourceRows 3 92)
  (Order11LowOrbit.A04115.graph_adj_iff 3 92 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_92 (by decide +kernel) reject_A04115_3_92
def bad_A04115_3_93 := bad_of_rows (Order11LowOrbit.A04115.graph 3 93) (Order11LowOrbit.A04115.sourceRows 3 93)
  (Order11LowOrbit.A04115.graph_adj_iff 3 93 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_93 (by decide +kernel) reject_A04115_3_93
def bad_A04115_3_94 := bad_of_rows (Order11LowOrbit.A04115.graph 3 94) (Order11LowOrbit.A04115.sourceRows 3 94)
  (Order11LowOrbit.A04115.graph_adj_iff 3 94 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_94 (by decide +kernel) reject_A04115_3_94
def bad_A04115_3_95 := bad_of_rows (Order11LowOrbit.A04115.graph 3 95) (Order11LowOrbit.A04115.sourceRows 3 95)
  (Order11LowOrbit.A04115.graph_adj_iff 3 95 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_95 (by decide +kernel) reject_A04115_3_95
def bad_A04115_3_96 := bad_of_rows (Order11LowOrbit.A04115.graph 3 96) (Order11LowOrbit.A04115.sourceRows 3 96)
  (Order11LowOrbit.A04115.graph_adj_iff 3 96 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_96 (by decide +kernel) reject_A04115_3_96
def bad_A04115_3_97 := bad_of_rows (Order11LowOrbit.A04115.graph 3 97) (Order11LowOrbit.A04115.sourceRows 3 97)
  (Order11LowOrbit.A04115.graph_adj_iff 3 97 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_97 (by decide +kernel) reject_A04115_3_97
def bad_A04115_3_98 := bad_of_rows (Order11LowOrbit.A04115.graph 3 98) (Order11LowOrbit.A04115.sourceRows 3 98)
  (Order11LowOrbit.A04115.graph_adj_iff 3 98 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_98 (by decide +kernel) reject_A04115_3_98
def bad_A04115_3_99 := bad_of_rows (Order11LowOrbit.A04115.graph 3 99) (Order11LowOrbit.A04115.sourceRows 3 99)
  (Order11LowOrbit.A04115.graph_adj_iff 3 99 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_99 (by decide +kernel) reject_A04115_3_99
def bad_A04115_3_100 := bad_of_rows (Order11LowOrbit.A04115.graph 3 100) (Order11LowOrbit.A04115.sourceRows 3 100)
  (Order11LowOrbit.A04115.graph_adj_iff 3 100 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_100 (by decide +kernel) reject_A04115_3_100
def bad_A04115_3_101 := bad_of_rows (Order11LowOrbit.A04115.graph 3 101) (Order11LowOrbit.A04115.sourceRows 3 101)
  (Order11LowOrbit.A04115.graph_adj_iff 3 101 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_101 (by decide +kernel) reject_A04115_3_101
def bad_A04115_3_102 := bad_of_rows (Order11LowOrbit.A04115.graph 3 102) (Order11LowOrbit.A04115.sourceRows 3 102)
  (Order11LowOrbit.A04115.graph_adj_iff 3 102 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_102 (by decide +kernel) reject_A04115_3_102
def bad_A04115_3_103 := bad_of_rows (Order11LowOrbit.A04115.graph 3 103) (Order11LowOrbit.A04115.sourceRows 3 103)
  (Order11LowOrbit.A04115.graph_adj_iff 3 103 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_103 (by decide +kernel) reject_A04115_3_103
def bad_A04115_3_104 := bad_of_rows (Order11LowOrbit.A04115.graph 3 104) (Order11LowOrbit.A04115.sourceRows 3 104)
  (Order11LowOrbit.A04115.graph_adj_iff 3 104 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_104 (by decide +kernel) reject_A04115_3_104
def bad_A04115_3_105 := bad_of_rows (Order11LowOrbit.A04115.graph 3 105) (Order11LowOrbit.A04115.sourceRows 3 105)
  (Order11LowOrbit.A04115.graph_adj_iff 3 105 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_105 (by decide +kernel) reject_A04115_3_105
def bad_A04115_3_106 := bad_of_rows (Order11LowOrbit.A04115.graph 3 106) (Order11LowOrbit.A04115.sourceRows 3 106)
  (Order11LowOrbit.A04115.graph_adj_iff 3 106 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_106 (by decide +kernel) reject_A04115_3_106
def bad_A04115_3_107 := bad_of_rows (Order11LowOrbit.A04115.graph 3 107) (Order11LowOrbit.A04115.sourceRows 3 107)
  (Order11LowOrbit.A04115.graph_adj_iff 3 107 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_107 (by decide +kernel) reject_A04115_3_107
def bad_A04115_3_108 := bad_of_rows (Order11LowOrbit.A04115.graph 3 108) (Order11LowOrbit.A04115.sourceRows 3 108)
  (Order11LowOrbit.A04115.graph_adj_iff 3 108 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_108 (by decide +kernel) reject_A04115_3_108
def bad_A04115_3_109 := bad_of_rows (Order11LowOrbit.A04115.graph 3 109) (Order11LowOrbit.A04115.sourceRows 3 109)
  (Order11LowOrbit.A04115.graph_adj_iff 3 109 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_109 (by decide +kernel) reject_A04115_3_109
def bad_A04115_3_110 := bad_of_rows (Order11LowOrbit.A04115.graph 3 110) (Order11LowOrbit.A04115.sourceRows 3 110)
  (Order11LowOrbit.A04115.graph_adj_iff 3 110 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_110 (by decide +kernel) reject_A04115_3_110
def bad_A04115_3_111 := bad_of_rows (Order11LowOrbit.A04115.graph 3 111) (Order11LowOrbit.A04115.sourceRows 3 111)
  (Order11LowOrbit.A04115.graph_adj_iff 3 111 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_111 (by decide +kernel) reject_A04115_3_111
def bad_A04115_3_112 := bad_of_rows (Order11LowOrbit.A04115.graph 3 112) (Order11LowOrbit.A04115.sourceRows 3 112)
  (Order11LowOrbit.A04115.graph_adj_iff 3 112 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_112 (by decide +kernel) reject_A04115_3_112
def bad_A04115_3_113 := bad_of_rows (Order11LowOrbit.A04115.graph 3 113) (Order11LowOrbit.A04115.sourceRows 3 113)
  (Order11LowOrbit.A04115.graph_adj_iff 3 113 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_113 (by decide +kernel) reject_A04115_3_113
def bad_A04115_3_114 := bad_of_rows (Order11LowOrbit.A04115.graph 3 114) (Order11LowOrbit.A04115.sourceRows 3 114)
  (Order11LowOrbit.A04115.graph_adj_iff 3 114 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_114 (by decide +kernel) reject_A04115_3_114
def bad_A04115_3_115 := bad_of_rows (Order11LowOrbit.A04115.graph 3 115) (Order11LowOrbit.A04115.sourceRows 3 115)
  (Order11LowOrbit.A04115.graph_adj_iff 3 115 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_115 (by decide +kernel) reject_A04115_3_115
def bad_A04115_3_116 := bad_of_rows (Order11LowOrbit.A04115.graph 3 116) (Order11LowOrbit.A04115.sourceRows 3 116)
  (Order11LowOrbit.A04115.graph_adj_iff 3 116 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_116 (by decide +kernel) reject_A04115_3_116
def bad_A04115_3_117 := bad_of_rows (Order11LowOrbit.A04115.graph 3 117) (Order11LowOrbit.A04115.sourceRows 3 117)
  (Order11LowOrbit.A04115.graph_adj_iff 3 117 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_117 (by decide +kernel) reject_A04115_3_117
def bad_A04115_3_118 := bad_of_rows (Order11LowOrbit.A04115.graph 3 118) (Order11LowOrbit.A04115.sourceRows 3 118)
  (Order11LowOrbit.A04115.graph_adj_iff 3 118 (by decide +kernel) (by decide +kernel))
  rows_A04115_3_118 (by decide +kernel) reject_A04115_3_118
theorem all_A01415 :
    ∀ k, k ≤ Order11LowOrbit.A01415.depth → ∀ j, j < Order11LowOrbit.A01415.count k →
    ¬ ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
      ∀ u v, (Order11LowOrbit.A01415.graph k j).Adj u v → Order11LowHost.target.Adj (f u) (f v) := by
  intro k hk j hj
  have hk' : k ∈ List.range 1 := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  change k ∈ [0] at hk'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  rcases hk' with rfl
  · have hj' : j ∈ List.range 1 := List.mem_range.mpr hj
    change j ∈ [0] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl
    exact bad_A01415_0_0
theorem all_A02504 :
    ∀ k, k ≤ Order11LowOrbit.A02504.depth → ∀ j, j < Order11LowOrbit.A02504.count k →
    ¬ ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
      ∀ u v, (Order11LowOrbit.A02504.graph k j).Adj u v → Order11LowHost.target.Adj (f u) (f v) := by
  intro k hk j hj
  have hk' : k ∈ List.range 4 := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  change k ∈ [0, 1, 2, 3] at hk'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  rcases hk' with rfl | rfl | rfl | rfl
  · have hj' : j ∈ List.range 1 := List.mem_range.mpr hj
    change j ∈ [0] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl
    exact bad_A02504_0_0
  · have hj' : j ∈ List.range 5 := List.mem_range.mpr hj
    change j ∈ [0, 1, 2, 3, 4] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact bad_A02504_1_0
    · exact bad_A02504_1_1
    · exact bad_A02504_1_2
    · exact bad_A02504_1_3
    · exact bad_A02504_1_4
  · have hj' : j ∈ List.range 24 := List.mem_range.mpr hj
    change j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bad_A02504_2_0
    · exact bad_A02504_2_1
    · exact bad_A02504_2_2
    · exact bad_A02504_2_3
    · exact bad_A02504_2_4
    · exact bad_A02504_2_5
    · exact bad_A02504_2_6
    · exact bad_A02504_2_7
    · exact bad_A02504_2_8
    · exact bad_A02504_2_9
    · exact bad_A02504_2_10
    · exact bad_A02504_2_11
    · exact bad_A02504_2_12
    · exact bad_A02504_2_13
    · exact bad_A02504_2_14
    · exact bad_A02504_2_15
    · exact bad_A02504_2_16
    · exact bad_A02504_2_17
    · exact bad_A02504_2_18
    · exact bad_A02504_2_19
    · exact bad_A02504_2_20
    · exact bad_A02504_2_21
    · exact bad_A02504_2_22
    · exact bad_A02504_2_23
  · have hj' : j ∈ List.range 110 := List.mem_range.mpr hj
    change j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bad_A02504_3_0
    · exact bad_A02504_3_1
    · exact bad_A02504_3_2
    · exact bad_A02504_3_3
    · exact bad_A02504_3_4
    · exact bad_A02504_3_5
    · exact bad_A02504_3_6
    · exact bad_A02504_3_7
    · exact bad_A02504_3_8
    · exact bad_A02504_3_9
    · exact bad_A02504_3_10
    · exact bad_A02504_3_11
    · exact bad_A02504_3_12
    · exact bad_A02504_3_13
    · exact bad_A02504_3_14
    · exact bad_A02504_3_15
    · exact bad_A02504_3_16
    · exact bad_A02504_3_17
    · exact bad_A02504_3_18
    · exact bad_A02504_3_19
    · exact bad_A02504_3_20
    · exact bad_A02504_3_21
    · exact bad_A02504_3_22
    · exact bad_A02504_3_23
    · exact bad_A02504_3_24
    · exact bad_A02504_3_25
    · exact bad_A02504_3_26
    · exact bad_A02504_3_27
    · exact bad_A02504_3_28
    · exact bad_A02504_3_29
    · exact bad_A02504_3_30
    · exact bad_A02504_3_31
    · exact bad_A02504_3_32
    · exact bad_A02504_3_33
    · exact bad_A02504_3_34
    · exact bad_A02504_3_35
    · exact bad_A02504_3_36
    · exact bad_A02504_3_37
    · exact bad_A02504_3_38
    · exact bad_A02504_3_39
    · exact bad_A02504_3_40
    · exact bad_A02504_3_41
    · exact bad_A02504_3_42
    · exact bad_A02504_3_43
    · exact bad_A02504_3_44
    · exact bad_A02504_3_45
    · exact bad_A02504_3_46
    · exact bad_A02504_3_47
    · exact bad_A02504_3_48
    · exact bad_A02504_3_49
    · exact bad_A02504_3_50
    · exact bad_A02504_3_51
    · exact bad_A02504_3_52
    · exact bad_A02504_3_53
    · exact bad_A02504_3_54
    · exact bad_A02504_3_55
    · exact bad_A02504_3_56
    · exact bad_A02504_3_57
    · exact bad_A02504_3_58
    · exact bad_A02504_3_59
    · exact bad_A02504_3_60
    · exact bad_A02504_3_61
    · exact bad_A02504_3_62
    · exact bad_A02504_3_63
    · exact bad_A02504_3_64
    · exact bad_A02504_3_65
    · exact bad_A02504_3_66
    · exact bad_A02504_3_67
    · exact bad_A02504_3_68
    · exact bad_A02504_3_69
    · exact bad_A02504_3_70
    · exact bad_A02504_3_71
    · exact bad_A02504_3_72
    · exact bad_A02504_3_73
    · exact bad_A02504_3_74
    · exact bad_A02504_3_75
    · exact bad_A02504_3_76
    · exact bad_A02504_3_77
    · exact bad_A02504_3_78
    · exact bad_A02504_3_79
    · exact bad_A02504_3_80
    · exact bad_A02504_3_81
    · exact bad_A02504_3_82
    · exact bad_A02504_3_83
    · exact bad_A02504_3_84
    · exact bad_A02504_3_85
    · exact bad_A02504_3_86
    · exact bad_A02504_3_87
    · exact bad_A02504_3_88
    · exact bad_A02504_3_89
    · exact bad_A02504_3_90
    · exact bad_A02504_3_91
    · exact bad_A02504_3_92
    · exact bad_A02504_3_93
    · exact bad_A02504_3_94
    · exact bad_A02504_3_95
    · exact bad_A02504_3_96
    · exact bad_A02504_3_97
    · exact bad_A02504_3_98
    · exact bad_A02504_3_99
    · exact bad_A02504_3_100
    · exact bad_A02504_3_101
    · exact bad_A02504_3_102
    · exact bad_A02504_3_103
    · exact bad_A02504_3_104
    · exact bad_A02504_3_105
    · exact bad_A02504_3_106
    · exact bad_A02504_3_107
    · exact bad_A02504_3_108
    · exact bad_A02504_3_109
theorem all_A03215 :
    ∀ k, k ≤ Order11LowOrbit.A03215.depth → ∀ j, j < Order11LowOrbit.A03215.count k →
    ¬ ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
      ∀ u v, (Order11LowOrbit.A03215.graph k j).Adj u v → Order11LowHost.target.Adj (f u) (f v) := by
  intro k hk j hj
  have hk' : k ∈ List.range 1 := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  change k ∈ [0] at hk'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  rcases hk' with rfl
  · have hj' : j ∈ List.range 1 := List.mem_range.mpr hj
    change j ∈ [0] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl
    exact bad_A03215_0_0
theorem all_A03404 :
    ∀ k, k ≤ Order11LowOrbit.A03404.depth → ∀ j, j < Order11LowOrbit.A03404.count k →
    ¬ ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
      ∀ u v, (Order11LowOrbit.A03404.graph k j).Adj u v → Order11LowHost.target.Adj (f u) (f v) := by
  intro k hk j hj
  have hk' : k ∈ List.range 2 := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  change k ∈ [0, 1] at hk'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  rcases hk' with rfl | rfl
  · have hj' : j ∈ List.range 1 := List.mem_range.mpr hj
    change j ∈ [0] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl
    exact bad_A03404_0_0
  · have hj' : j ∈ List.range 5 := List.mem_range.mpr hj
    change j ∈ [0, 1, 2, 3, 4] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact bad_A03404_1_0
    · exact bad_A03404_1_1
    · exact bad_A03404_1_2
    · exact bad_A03404_1_3
    · exact bad_A03404_1_4
theorem all_A04115 :
    ∀ k, k ≤ Order11LowOrbit.A04115.depth → ∀ j, j < Order11LowOrbit.A04115.count k →
    ¬ ∃ f : Fin 11 → Fin 21, Function.Injective f ∧
      ∀ u v, (Order11LowOrbit.A04115.graph k j).Adj u v → Order11LowHost.target.Adj (f u) (f v) := by
  intro k hk j hj
  have hk' : k ∈ List.range 4 := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  change k ∈ [0, 1, 2, 3] at hk'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  rcases hk' with rfl | rfl | rfl | rfl
  · have hj' : j ∈ List.range 1 := List.mem_range.mpr hj
    change j ∈ [0] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl
    exact bad_A04115_0_0
  · have hj' : j ∈ List.range 5 := List.mem_range.mpr hj
    change j ∈ [0, 1, 2, 3, 4] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact bad_A04115_1_0
    · exact bad_A04115_1_1
    · exact bad_A04115_1_2
    · exact bad_A04115_1_3
    · exact bad_A04115_1_4
  · have hj' : j ∈ List.range 25 := List.mem_range.mpr hj
    change j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bad_A04115_2_0
    · exact bad_A04115_2_1
    · exact bad_A04115_2_2
    · exact bad_A04115_2_3
    · exact bad_A04115_2_4
    · exact bad_A04115_2_5
    · exact bad_A04115_2_6
    · exact bad_A04115_2_7
    · exact bad_A04115_2_8
    · exact bad_A04115_2_9
    · exact bad_A04115_2_10
    · exact bad_A04115_2_11
    · exact bad_A04115_2_12
    · exact bad_A04115_2_13
    · exact bad_A04115_2_14
    · exact bad_A04115_2_15
    · exact bad_A04115_2_16
    · exact bad_A04115_2_17
    · exact bad_A04115_2_18
    · exact bad_A04115_2_19
    · exact bad_A04115_2_20
    · exact bad_A04115_2_21
    · exact bad_A04115_2_22
    · exact bad_A04115_2_23
    · exact bad_A04115_2_24
  · have hj' : j ∈ List.range 119 := List.mem_range.mpr hj
    change j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bad_A04115_3_0
    · exact bad_A04115_3_1
    · exact bad_A04115_3_2
    · exact bad_A04115_3_3
    · exact bad_A04115_3_4
    · exact bad_A04115_3_5
    · exact bad_A04115_3_6
    · exact bad_A04115_3_7
    · exact bad_A04115_3_8
    · exact bad_A04115_3_9
    · exact bad_A04115_3_10
    · exact bad_A04115_3_11
    · exact bad_A04115_3_12
    · exact bad_A04115_3_13
    · exact bad_A04115_3_14
    · exact bad_A04115_3_15
    · exact bad_A04115_3_16
    · exact bad_A04115_3_17
    · exact bad_A04115_3_18
    · exact bad_A04115_3_19
    · exact bad_A04115_3_20
    · exact bad_A04115_3_21
    · exact bad_A04115_3_22
    · exact bad_A04115_3_23
    · exact bad_A04115_3_24
    · exact bad_A04115_3_25
    · exact bad_A04115_3_26
    · exact bad_A04115_3_27
    · exact bad_A04115_3_28
    · exact bad_A04115_3_29
    · exact bad_A04115_3_30
    · exact bad_A04115_3_31
    · exact bad_A04115_3_32
    · exact bad_A04115_3_33
    · exact bad_A04115_3_34
    · exact bad_A04115_3_35
    · exact bad_A04115_3_36
    · exact bad_A04115_3_37
    · exact bad_A04115_3_38
    · exact bad_A04115_3_39
    · exact bad_A04115_3_40
    · exact bad_A04115_3_41
    · exact bad_A04115_3_42
    · exact bad_A04115_3_43
    · exact bad_A04115_3_44
    · exact bad_A04115_3_45
    · exact bad_A04115_3_46
    · exact bad_A04115_3_47
    · exact bad_A04115_3_48
    · exact bad_A04115_3_49
    · exact bad_A04115_3_50
    · exact bad_A04115_3_51
    · exact bad_A04115_3_52
    · exact bad_A04115_3_53
    · exact bad_A04115_3_54
    · exact bad_A04115_3_55
    · exact bad_A04115_3_56
    · exact bad_A04115_3_57
    · exact bad_A04115_3_58
    · exact bad_A04115_3_59
    · exact bad_A04115_3_60
    · exact bad_A04115_3_61
    · exact bad_A04115_3_62
    · exact bad_A04115_3_63
    · exact bad_A04115_3_64
    · exact bad_A04115_3_65
    · exact bad_A04115_3_66
    · exact bad_A04115_3_67
    · exact bad_A04115_3_68
    · exact bad_A04115_3_69
    · exact bad_A04115_3_70
    · exact bad_A04115_3_71
    · exact bad_A04115_3_72
    · exact bad_A04115_3_73
    · exact bad_A04115_3_74
    · exact bad_A04115_3_75
    · exact bad_A04115_3_76
    · exact bad_A04115_3_77
    · exact bad_A04115_3_78
    · exact bad_A04115_3_79
    · exact bad_A04115_3_80
    · exact bad_A04115_3_81
    · exact bad_A04115_3_82
    · exact bad_A04115_3_83
    · exact bad_A04115_3_84
    · exact bad_A04115_3_85
    · exact bad_A04115_3_86
    · exact bad_A04115_3_87
    · exact bad_A04115_3_88
    · exact bad_A04115_3_89
    · exact bad_A04115_3_90
    · exact bad_A04115_3_91
    · exact bad_A04115_3_92
    · exact bad_A04115_3_93
    · exact bad_A04115_3_94
    · exact bad_A04115_3_95
    · exact bad_A04115_3_96
    · exact bad_A04115_3_97
    · exact bad_A04115_3_98
    · exact bad_A04115_3_99
    · exact bad_A04115_3_100
    · exact bad_A04115_3_101
    · exact bad_A04115_3_102
    · exact bad_A04115_3_103
    · exact bad_A04115_3_104
    · exact bad_A04115_3_105
    · exact bad_A04115_3_106
    · exact bad_A04115_3_107
    · exact bad_A04115_3_108
    · exact bad_A04115_3_109
    · exact bad_A04115_3_110
    · exact bad_A04115_3_111
    · exact bad_A04115_3_112
    · exact bad_A04115_3_113
    · exact bad_A04115_3_114
    · exact bad_A04115_3_115
    · exact bad_A04115_3_116
    · exact bad_A04115_3_117
    · exact bad_A04115_3_118
end Order11LowLeaves

namespace Problem14.H3
open SimpleGraph Finset

/-- A single host excludes every dense subgraph once deletion orbits and
    all representative obstructions are certified. -/
theorem single_host_orbit_reject {V W : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (H : SimpleGraph W)
    (q K : ℕ) (E : Finset (Sym2 V)) (hE : E = B.edgeFinset)
    (hK : E.card - q ≤ K) (count : ℕ → ℕ)
    (rep : ℕ → ℕ → Finset (Sym2 V))
    (coverage : ∀ d : Finset (Sym2 V), d ⊆ E → d.card ≤ K →
      ∃ (p : Equiv.Perm V) (j : ℕ),
        E.map (NumericPermutations.sym2Perm p).toEmbedding = E ∧
        j < count d.card ∧
        rep d.card j = d.map (NumericPermutations.sym2Perm p).toEmbedding)
    (leaves : ∀ k, k ≤ K → ∀ j, j < count k →
      ¬ ∃ f : V → W, Function.Injective f ∧
        ∀ u v, (NumericPermutations.remainingGraph E (rep k j)).Adj u v →
          H.Adj (f u) (f v)) :
    ∀ F : SimpleGraph V, F ≤ B → q ≤ F.edgeSet.ncard →
      ¬ ∃ f : V ↪ W, ∀ u v, F.Adj u v → H.Adj (f u) (f v) := by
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
  have hi := leaves d.card hdK j hj
  rintro ⟨f,hf⟩
  have hrestore : NumericPermutations.remainingGraph E d = F := by
    unfold NumericPermutations.remainingGraph
    have hs : E \ d = F.edgeFinset := Finset.sdiff_sdiff_eq_self hFE
    rw [hs, F.coe_edgeFinset, fromEdgeSet_edgeSet]
  apply NumericPermutations.no_embedding_of_permuted p E d (rep d.card j) H hp hr.symm hi
  refine ⟨f,f.injective,?_⟩
  intro u v huv
  exact hf u v (hrestore ▸ huv)

end Problem14.H3

namespace Problem14.H3
open SimpleGraph Finset

def A01415_base : SimpleGraph (Fin 11) := flatCanonical cycle5 ![0,1,4,1,5]

instance : DecidableRel A01415_base.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,1,4,1,5])).symm i).1
    ((finSigmaFinEquiv (n := ![0,1,4,1,5])).symm j).1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A01415_baseEdges : Order11LowOrbit.A01415.baseEdges = A01415_base.edgeFinset := by
  have h : ∀ i j : Fin 11, s(i,j) ∈ Order11LowOrbit.A01415.baseEdges ↔
      A01415_base.Adj i j := by decide +kernel
  apply Finset.ext
  intro e
  refine Sym2.ind ?_ e
  intro i j
  exact (h i j).trans (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet A01415_base)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A01415_depth : Order11LowOrbit.A01415.baseEdges.card - 42 ≤ Order11LowOrbit.A01415.depth := by
  decide +kernel

theorem A01415_reject : ∀ G : SimpleGraph (Fin 11), G ≤ A01415_base →
    42 ≤ G.edgeSet.ncard → ¬ ∃ f : Fin 11 ↪ Fin 21, ∀ u v,
      G.Adj u v → Order11LowHost.target.Adj (f u) (f v) :=
  single_host_orbit_reject A01415_base Order11LowHost.target 42
    Order11LowOrbit.A01415.depth Order11LowOrbit.A01415.baseEdges
    A01415_baseEdges A01415_depth Order11LowOrbit.A01415.count
    Order11LowOrbit.A01415.representative Order11LowOrbit.A01415.packedCoverage
    Order11LowLeaves.all_A01415

def A02504_base : SimpleGraph (Fin 11) := flatCanonical cycle5 ![0,2,5,0,4]

instance : DecidableRel A02504_base.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,2,5,0,4])).symm i).1
    ((finSigmaFinEquiv (n := ![0,2,5,0,4])).symm j).1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A02504_baseEdges : Order11LowOrbit.A02504.baseEdges = A02504_base.edgeFinset := by
  have h : ∀ i j : Fin 11, s(i,j) ∈ Order11LowOrbit.A02504.baseEdges ↔
      A02504_base.Adj i j := by decide +kernel
  apply Finset.ext
  intro e
  refine Sym2.ind ?_ e
  intro i j
  exact (h i j).trans (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet A02504_base)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A02504_depth : Order11LowOrbit.A02504.baseEdges.card - 42 ≤ Order11LowOrbit.A02504.depth := by
  decide +kernel

theorem A02504_reject : ∀ G : SimpleGraph (Fin 11), G ≤ A02504_base →
    42 ≤ G.edgeSet.ncard → ¬ ∃ f : Fin 11 ↪ Fin 21, ∀ u v,
      G.Adj u v → Order11LowHost.target.Adj (f u) (f v) :=
  single_host_orbit_reject A02504_base Order11LowHost.target 42
    Order11LowOrbit.A02504.depth Order11LowOrbit.A02504.baseEdges
    A02504_baseEdges A02504_depth Order11LowOrbit.A02504.count
    Order11LowOrbit.A02504.representative Order11LowOrbit.A02504.packedCoverage
    Order11LowLeaves.all_A02504

def A03215_base : SimpleGraph (Fin 11) := flatCanonical cycle5 ![0,3,2,1,5]

instance : DecidableRel A03215_base.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,3,2,1,5])).symm i).1
    ((finSigmaFinEquiv (n := ![0,3,2,1,5])).symm j).1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A03215_baseEdges : Order11LowOrbit.A03215.baseEdges = A03215_base.edgeFinset := by
  have h : ∀ i j : Fin 11, s(i,j) ∈ Order11LowOrbit.A03215.baseEdges ↔
      A03215_base.Adj i j := by decide +kernel
  apply Finset.ext
  intro e
  refine Sym2.ind ?_ e
  intro i j
  exact (h i j).trans (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet A03215_base)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A03215_depth : Order11LowOrbit.A03215.baseEdges.card - 42 ≤ Order11LowOrbit.A03215.depth := by
  decide +kernel

theorem A03215_reject : ∀ G : SimpleGraph (Fin 11), G ≤ A03215_base →
    42 ≤ G.edgeSet.ncard → ¬ ∃ f : Fin 11 ↪ Fin 21, ∀ u v,
      G.Adj u v → Order11LowHost.target.Adj (f u) (f v) :=
  single_host_orbit_reject A03215_base Order11LowHost.target 42
    Order11LowOrbit.A03215.depth Order11LowOrbit.A03215.baseEdges
    A03215_baseEdges A03215_depth Order11LowOrbit.A03215.count
    Order11LowOrbit.A03215.representative Order11LowOrbit.A03215.packedCoverage
    Order11LowLeaves.all_A03215

def A03404_base : SimpleGraph (Fin 11) := flatCanonical cycle5 ![0,3,4,0,4]

instance : DecidableRel A03404_base.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,3,4,0,4])).symm i).1
    ((finSigmaFinEquiv (n := ![0,3,4,0,4])).symm j).1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A03404_baseEdges : Order11LowOrbit.A03404.baseEdges = A03404_base.edgeFinset := by
  have h : ∀ i j : Fin 11, s(i,j) ∈ Order11LowOrbit.A03404.baseEdges ↔
      A03404_base.Adj i j := by decide +kernel
  apply Finset.ext
  intro e
  refine Sym2.ind ?_ e
  intro i j
  exact (h i j).trans (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet A03404_base)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A03404_depth : Order11LowOrbit.A03404.baseEdges.card - 42 ≤ Order11LowOrbit.A03404.depth := by
  decide +kernel

theorem A03404_reject : ∀ G : SimpleGraph (Fin 11), G ≤ A03404_base →
    42 ≤ G.edgeSet.ncard → ¬ ∃ f : Fin 11 ↪ Fin 21, ∀ u v,
      G.Adj u v → Order11LowHost.target.Adj (f u) (f v) :=
  single_host_orbit_reject A03404_base Order11LowHost.target 42
    Order11LowOrbit.A03404.depth Order11LowOrbit.A03404.baseEdges
    A03404_baseEdges A03404_depth Order11LowOrbit.A03404.count
    Order11LowOrbit.A03404.representative Order11LowOrbit.A03404.packedCoverage
    Order11LowLeaves.all_A03404

def A04115_base : SimpleGraph (Fin 11) := flatCanonical cycle5 ![0,4,1,1,5]

instance : DecidableRel A04115_base.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ cycle5.Adj
    ((finSigmaFinEquiv (n := ![0,4,1,1,5])).symm i).1
    ((finSigmaFinEquiv (n := ![0,4,1,1,5])).symm j).1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A04115_baseEdges : Order11LowOrbit.A04115.baseEdges = A04115_base.edgeFinset := by
  have h : ∀ i j : Fin 11, s(i,j) ∈ Order11LowOrbit.A04115.baseEdges ↔
      A04115_base.Adj i j := by decide +kernel
  apply Finset.ext
  intro e
  refine Sym2.ind ?_ e
  intro i j
  exact (h i j).trans (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet A04115_base)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem A04115_depth : Order11LowOrbit.A04115.baseEdges.card - 42 ≤ Order11LowOrbit.A04115.depth := by
  decide +kernel

theorem A04115_reject : ∀ G : SimpleGraph (Fin 11), G ≤ A04115_base →
    42 ≤ G.edgeSet.ncard → ¬ ∃ f : Fin 11 ↪ Fin 21, ∀ u v,
      G.Adj u v → Order11LowHost.target.Adj (f u) (f v) :=
  single_host_orbit_reject A04115_base Order11LowHost.target 42
    Order11LowOrbit.A04115.depth Order11LowOrbit.A04115.baseEdges
    A04115_baseEdges A04115_depth Order11LowOrbit.A04115.count
    Order11LowOrbit.A04115.representative Order11LowOrbit.A04115.packedCoverage
    Order11LowLeaves.all_A04115

def CanonicalReject11 (a : Fin 5 → ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin (∑ i, a i)), G ≤ flatCanonical cycle5 a →
    42 ≤ G.edgeSet.ncard →
    ¬ ∃ f : Fin (∑ i, a i) ↪ Fin 21, ∀ u v, G.Adj u v →
      Order11LowHost.target.Adj (f u) (f v)

theorem low11_canonical (b : Fin 5 → Fin 6) (hb : b ∈ allocationLists 1) :
    (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard ≤ 45 →
      CanonicalReject11 (fun i => (b i).val) := by
  change b ∈ {![0,1,4,1,5], ![0,2,4,0,5], ![0,2,5,0,4], ![0,3,2,1,5],
    ![0,3,3,0,5], ![0,3,4,0,4], ![0,4,1,1,5]} at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv : (fun i : Fin 5 => ((![0,1,4,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,1,4,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact A01415_reject
  · have hv : (fun i : Fin 5 => ((![0,2,4,0,5] : Fin 5 → Fin 6) i).val) =
        (![0,2,4,0,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ¬ ((∑ i : Fin 5, (![0,2,4,0,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,2,4,0,5] : Fin 5 → ℕ) i * (![0,2,4,0,5] : Fin 5 → ℕ) (i+1)) ≤ 45 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,2,5,0,4] : Fin 5 → Fin 6) i).val) =
        (![0,2,5,0,4] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact A02504_reject
  · have hv : (fun i : Fin 5 => ((![0,3,2,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,3,2,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact A03215_reject
  · have hv : (fun i : Fin 5 => ((![0,3,3,0,5] : Fin 5 → Fin 6) i).val) =
        (![0,3,3,0,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro h
    rw [flatCanonical_ncard] at h
    have hn : ¬ ((∑ i : Fin 5, (![0,3,3,0,5] : Fin 5 → ℕ) i).choose 2 -
        ∑ i : Fin 5, (![0,3,3,0,5] : Fin 5 → ℕ) i * (![0,3,3,0,5] : Fin 5 → ℕ) (i+1)) ≤ 45 := by
      decide +kernel
    exact False.elim (hn h)
  · have hv : (fun i : Fin 5 => ((![0,3,4,0,4] : Fin 5 → Fin 6) i).val) =
        (![0,3,4,0,4] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact A03404_reject
  · have hv : (fun i : Fin 5 => ((![0,4,1,1,5] : Fin 5 → Fin 6) i).val) =
        (![0,4,1,1,5] : Fin 5 → ℕ) := by decide +kernel
    rw [hv]
    intro _
    exact A04115_reject

theorem low11_bound (G : SimpleGraph (Fin 11)) (f0 : Fin 11 ↪ Fin 21)
    (hG : G ≤ (balancedHost 21)ᶜ.comap f0)
    (hbase : ((balancedHost 21)ᶜ.comap f0).edgeSet.ncard ≤ 45)
    (hplace : ∃ f : Fin 11 ↪ Fin 21, G ≤ Order11LowHost.target.comap f) :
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
  have hbcard : (flatCanonical cycle5 (fun i => (b i).val)).edgeSet.ncard ≤ 45 := by
    rw [← edge_ncard_iso _ _ iso]
    exact hbase
  have hecard : 42 ≤ (G.map e.toEmbedding).edgeSet.ncard := by
    rw [edge_ncard_equiv_map]
    exact h42
  obtain ⟨f,hf⟩ := hplace
  apply low11_canonical b hb hbcard (G.map e.toEmbedding) he hecard
  refine ⟨e.symm.toEmbedding.trans f, ?_⟩
  intro u v huv
  exact map_placement G Order11LowHost.target e f hf huv

theorem low11_one_host :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨1, fun _ => Order11LowHost.mask0, ?_, ?_⟩
  · intro a
    exact Order11LowHost.encoded0_triangle_free
  · intro f0 f B D hbase _
    have hb : B = (balancedHost 21)ᶜ.comap f0 := by
      dsimp only [B]
      rw [mathlib_cycleGraph_eq]
      rfl
    have hD : D ≤ (balancedHost 21)ᶜ.comap f0 := by
      rw [← hb]
      exact inf_le_left
    have hDhost : D ≤ Order11LowHost.target.comap (f 0) := by
      have h : D ≤ (Order11LowHost.encoded Order11LowHost.mask0)ᶜ.comap (f 0) :=
        inf_le_right.trans (iInf_le _ 0)
      rw [← Order11LowHost.encoded0_eq] at h
      simpa only [Order11LowHost.host, compl_compl] using h
    apply low11_bound D f0 hD
    · rwa [← hb]
    · exact ⟨f 0,hDhost⟩

end Problem14.H3

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  Problem14.H3.low11_one_host