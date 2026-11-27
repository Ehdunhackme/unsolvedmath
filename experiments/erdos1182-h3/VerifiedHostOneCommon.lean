import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup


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
    (by simpa only [← map_inter, card_map] using hi)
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

namespace HostOneCommon
open CrossObstruction CommonObstruction Finset SimpleGraph
def rows : List Nat := [1014782, 7404541, 7827275, 7272327, 6151907, 3915219, 7802807, 7247739, 3909359, 6145503, 8356860, 7827575, 7268539, 3922223, 6142495, 7894970, 1994613, 2964973, 4939485, 522169, 6418294, 5422574, 3464926]
def row (i : Nat) : Nat := rows.getD i 0
def target : SimpleGraph (Fin 23) where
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

theorem nat_edges_iff (u v : Nat) (hu : u < 23) (hv : v < 23) :
    natTarget.Adj u v ↔ (row u).testBit v = true := by
  constructor
  · exact nat_edges u v
  · intro h
    exact (map_adj Fin.valEmbedding target u v).mpr
      ⟨⟨u,hu⟩,⟨v,hv⟩,h,rfl,rfl⟩

theorem mask_common_eq (xs : List Nat) (hb : ∀ u ∈ xs, u < 23) :
    maskSet 23 (commonMask 23 row xs) = commonSet natTarget (range 23) xs.toFinset := by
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
  decide ((maskList 23 (commonMask 23 row picked)).length ≤ bound)

theorem common_bound_of_checked (k bound : Nat)
    (checked : BoolCliqueCover.check rawAdj (accept bound) k (List.range 23) [] = true)
    (s : Finset (Fin 23)) (hs : target.IsNClique k s) :
    (commonSet target univ s).card ≤ bound := by
  classical
  have sub : s.map Fin.valEmbedding ⊆ (List.range 23).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    simpa using a.isLt
  obtain ⟨out,ha,he⟩ := BoolCliqueCover.complete natTarget rawAdj nat_edges (accept bound) k
    (List.range 23) [] (s.map Fin.valEmbedding) checked sub hs.map
  have he' : out.toFinset = s.map Fin.valEmbedding := by simpa using he
  have hb : ∀ v ∈ out, v < 23 := by
    intro v hv
    have hm : v ∈ s.map Fin.valEmbedding := he' ▸ List.mem_toFinset.mpr hv
    obtain ⟨u,_,rfl⟩ := mem_map.mp hm
    exact u.isLt
  have hbound : (maskList 23 (commonMask 23 row out)).length ≤ bound := of_decide_eq_true ha
  rw [maskList_length,mask_common_eq out hb,he'] at hbound
  have hmap : ∀ u v, target.Adj u v → natTarget.Adj
      (Fin.valEmbedding u) (Fin.valEmbedding v) := by
    intro u v huv
    exact (map_adj Fin.valEmbedding target _ _).mpr ⟨u,v,huv,rfl,rfl⟩
  have hc := commonSet_map_le target natTarget Fin.valEmbedding hmap univ (range 23) s
    (by intro v _; exact mem_range.mpr v.isLt)
  exact hc.trans hbound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked3 : BoolCliqueCover.check rawAdj (accept 8) 3 (List.range 23) [] = true := by
  decide +kernel

theorem bound3 (s : Finset (Fin 23)) (hs : target.IsNClique 3 s) :
    (commonSet target univ s).card ≤ 8 := common_bound_of_checked 3 8 checked3 s hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked4 : BoolCliqueCover.check rawAdj (accept 5) 4 (List.range 23) [] = true := by
  decide +kernel

theorem bound4 (s : Finset (Fin 23)) (hs : target.IsNClique 4 s) :
    (commonSet target univ s).card ≤ 5 := common_bound_of_checked 4 5 checked4 s hs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def checked5 : BoolCliqueCover.check rawAdj (accept 3) 5 (List.range 23) [] = true := by
  decide +kernel

theorem bound5 (s : Finset (Fin 23)) (hs : target.IsNClique 5 s) :
    (commonSet target univ s).card ≤ 3 := common_bound_of_checked 5 3 checked5 s hs

def sourceRows : List Nat := [1008, 1016, 1016, 982, 943, 4055, 4015, 3967, 3839, 3583, 3040, 2016]
def source : SimpleGraph (Fin 12) where
  Adj i j := (sourceRows.getD i.val 0).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel source.Adj := fun i j =>
  inferInstanceAs (Decidable ((sourceRows.getD i.val 0).testBit j.val = true))

theorem pilot_no_embedding : ¬ ∃ f : Fin 12 ↪ Fin 23,
    ∀ u v, source.Adj u v → target.Adj (f u) (f v) := by
  exact no_embedding_common source target 3 8 bound3
    (s := {7,8,9}) (by decide +kernel) (by decide +kernel)

#print axioms bound3
#print axioms bound4
#print axioms bound5
#print axioms pilot_no_embedding
end HostOneCommon
