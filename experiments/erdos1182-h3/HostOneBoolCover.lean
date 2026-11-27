import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max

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

#print axioms complete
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

#print axioms checked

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

#print axioms exactly_twelve
#print axioms host_triangle_free
#print axioms pair_bound
#print axioms host_eq_published
#print axioms published_pair_bound
#print axioms published_triangle_free
end HostOneCliques
