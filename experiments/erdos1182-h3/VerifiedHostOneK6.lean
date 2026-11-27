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

namespace HostOneK6
open CrossObstruction Finset SimpleGraph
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
def listedMasks : List Nat := [783, 8463, 16911, 24591, 839, 26631, 907, 28683, 243, 2163, 4275, 6195, 723, 22547, 483, 14371, 963, 30723, 139533, 279053, 66373, 196933, 328261, 198725, 329797, 395333, 458821, 205061, 344581, 92165, 206853, 346117, 460805, 525193, 655753, 787081, 397449, 659593, 790665, 917641, 663817, 803337, 552969, 667657, 806921, 921609, 67697, 528561, 262865, 328273, 329809, 787089, 790673, 344593, 606737, 803345, 852497, 284689, 346129, 806929, 868369, 131553, 196961, 198753, 655777, 659617, 205089, 598305, 663841, 721185, 145441, 206881, 667681, 729121, 460865, 921729, 729345, 868865, 2105614, 4211214, 1049414, 3146054, 5243462, 3147846, 5244998, 6293574, 7340102, 3154182, 5259782, 1075206, 3155974, 5261318, 7342086, 33674, 2130314, 4227722, 2134154, 4231306, 6295690, 6324362, 2138378, 4243978, 61450, 2142218, 4247562, 6328330, 1050738, 37042, 4195026, 5243474, 5245010, 4227730, 4231314, 1098258, 4243986, 5259794, 5276178, 4216850, 5261330, 4247570, 5292050, 2097634, 3146082, 3147874, 2130338, 2134178, 1089826, 2138402, 3154210, 3178786, 2111522, 3156002, 2142242, 3186722, 7342146, 6328450, 3186946, 5292546, 2229516, 2236684, 4457996, 4473356, 67396, 1050436, 1114948, 197956, 1115460, 2229572, 3147076, 329284, 1115716, 4458052, 5244484, 459844, 7341124, 460868, 7342148, 1115908, 1140740, 34696, 526216, 557960, 558472, 2131336, 656776, 2229640, 558728, 4228744, 788104, 4458120, 6325384, 918664, 6328456, 921736, 558856, 585736, 1115248, 1116272, 558256, 561328, 263888, 4196048, 4457168, 4457680, 329296, 1115728, 4458064, 5244496, 558736, 4228752, 788112, 4458128, 5277200, 853520, 5292560, 868880, 4478992, 132576, 2098656, 2228704, 2229472, 197984, 1115488, 2229600, 3147104, 558496, 2131360, 656800, 2229664, 3179808, 722208, 3186976, 729376, 2242592, 2229696, 4458176, 1115968, 558976]
def accept (picked : List Nat) : Bool := listedMasks.contains (listMask picked)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cover_checked : BoolCliqueCover.check rawAdj accept 6 (List.range 23) [] = true := by
  decide +kernel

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

theorem cover {s : Finset (Fin 23)} (hs : target.IsNClique 6 s) :
    ∃ a ∈ listedMasks, s.map Fin.valEmbedding = maskSet 23 a := by
  have sub : s.map Fin.valEmbedding ⊆ (List.range 23).toFinset := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_map.mp hv
    simpa using a.isLt
  obtain ⟨out,ha,he⟩ := BoolCliqueCover.complete natTarget rawAdj nat_edges accept 6
    (List.range 23) [] (s.map Fin.valEmbedding) cover_checked sub hs.map
  have he' : out.toFinset = s.map Fin.valEmbedding := by simpa using he
  have hb : ∀ v ∈ out, v < 23 := by
    intro v hv
    have hm : v ∈ s.map Fin.valEmbedding := he' ▸ List.mem_toFinset.mpr hv
    obtain ⟨u,_,rfl⟩ := mem_map.mp hm
    exact u.isLt
  have hm : maskSet 23 (listMask out) = out.toFinset := by
    ext v
    simp only [mem_maskSet, listMask_bit, List.mem_toFinset]
    exact ⟨And.right,fun hv => ⟨hb v hv,hv⟩⟩
  exact ⟨listMask out,List.mem_of_elem_eq_true ha,he'.symm.trans hm.symm⟩

def pairRow (a : Nat) : Bool := listedMasks.all fun b =>
  if (maskList 23 (a &&& b)).length = 2 then
    decide (rawCross row 23 (minusMask 23 a b) (minusMask 23 b a) ≤ 10)
  else true

def pairCheck : Bool := listedMasks.all pairRow
def chunk0 : List Nat := [783, 8463, 16911, 24591, 839, 26631, 907, 28683]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk0_checked : chunk0.all pairRow = true := by decide +kernel
def chunk1 : List Nat := [243, 2163, 4275, 6195, 723, 22547, 483, 14371]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk1_checked : chunk1.all pairRow = true := by decide +kernel
def chunk2 : List Nat := [963, 30723, 139533, 279053, 66373, 196933, 328261, 198725]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk2_checked : chunk2.all pairRow = true := by decide +kernel
def chunk3 : List Nat := [329797, 395333, 458821, 205061, 344581, 92165, 206853, 346117]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk3_checked : chunk3.all pairRow = true := by decide +kernel
def chunk4 : List Nat := [460805, 525193, 655753, 787081, 397449, 659593, 790665, 917641]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk4_checked : chunk4.all pairRow = true := by decide +kernel
def chunk5 : List Nat := [663817, 803337, 552969, 667657, 806921, 921609, 67697, 528561]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk5_checked : chunk5.all pairRow = true := by decide +kernel
def chunk6 : List Nat := [262865, 328273, 329809, 787089, 790673, 344593, 606737, 803345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk6_checked : chunk6.all pairRow = true := by decide +kernel
def chunk7 : List Nat := [852497, 284689, 346129, 806929, 868369, 131553, 196961, 198753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk7_checked : chunk7.all pairRow = true := by decide +kernel
def chunk8 : List Nat := [655777, 659617, 205089, 598305, 663841, 721185, 145441, 206881]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk8_checked : chunk8.all pairRow = true := by decide +kernel
def chunk9 : List Nat := [667681, 729121, 460865, 921729, 729345, 868865, 2105614, 4211214]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk9_checked : chunk9.all pairRow = true := by decide +kernel
def chunk10 : List Nat := [1049414, 3146054, 5243462, 3147846, 5244998, 6293574, 7340102, 3154182]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk10_checked : chunk10.all pairRow = true := by decide +kernel
def chunk11 : List Nat := [5259782, 1075206, 3155974, 5261318, 7342086, 33674, 2130314, 4227722]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk11_checked : chunk11.all pairRow = true := by decide +kernel
def chunk12 : List Nat := [2134154, 4231306, 6295690, 6324362, 2138378, 4243978, 61450, 2142218]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk12_checked : chunk12.all pairRow = true := by decide +kernel
def chunk13 : List Nat := [4247562, 6328330, 1050738, 37042, 4195026, 5243474, 5245010, 4227730]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk13_checked : chunk13.all pairRow = true := by decide +kernel
def chunk14 : List Nat := [4231314, 1098258, 4243986, 5259794, 5276178, 4216850, 5261330, 4247570]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk14_checked : chunk14.all pairRow = true := by decide +kernel
def chunk15 : List Nat := [5292050, 2097634, 3146082, 3147874, 2130338, 2134178, 1089826, 2138402]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk15_checked : chunk15.all pairRow = true := by decide +kernel
def chunk16 : List Nat := [3154210, 3178786, 2111522, 3156002, 2142242, 3186722, 7342146, 6328450]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk16_checked : chunk16.all pairRow = true := by decide +kernel
def chunk17 : List Nat := [3186946, 5292546, 2229516, 2236684, 4457996, 4473356, 67396, 1050436]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk17_checked : chunk17.all pairRow = true := by decide +kernel
def chunk18 : List Nat := [1114948, 197956, 1115460, 2229572, 3147076, 329284, 1115716, 4458052]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk18_checked : chunk18.all pairRow = true := by decide +kernel
def chunk19 : List Nat := [5244484, 459844, 7341124, 460868, 7342148, 1115908, 1140740, 34696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk19_checked : chunk19.all pairRow = true := by decide +kernel
def chunk20 : List Nat := [526216, 557960, 558472, 2131336, 656776, 2229640, 558728, 4228744]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk20_checked : chunk20.all pairRow = true := by decide +kernel
def chunk21 : List Nat := [788104, 4458120, 6325384, 918664, 6328456, 921736, 558856, 585736]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk21_checked : chunk21.all pairRow = true := by decide +kernel
def chunk22 : List Nat := [1115248, 1116272, 558256, 561328, 263888, 4196048, 4457168, 4457680]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk22_checked : chunk22.all pairRow = true := by decide +kernel
def chunk23 : List Nat := [329296, 1115728, 4458064, 5244496, 558736, 4228752, 788112, 4458128]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk23_checked : chunk23.all pairRow = true := by decide +kernel
def chunk24 : List Nat := [5277200, 853520, 5292560, 868880, 4478992, 132576, 2098656, 2228704]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk24_checked : chunk24.all pairRow = true := by decide +kernel
def chunk25 : List Nat := [2229472, 197984, 1115488, 2229600, 3147104, 558496, 2131360, 656800]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk25_checked : chunk25.all pairRow = true := by decide +kernel
def chunk26 : List Nat := [2229664, 3179808, 722208, 3186976, 729376, 2242592, 2229696, 4458176]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk26_checked : chunk26.all pairRow = true := by decide +kernel
def chunk27 : List Nat := [1115968, 558976]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def chunk27_checked : chunk27.all pairRow = true := by decide +kernel
def chunks : List (List Nat) := [chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15,chunk16,chunk17,chunk18,chunk19,chunk20,chunk21,chunk22,chunk23,chunk24,chunk25,chunk26,chunk27]
def listed_flatten : listedMasks = chunks.flatten := by decide +kernel

theorem chunks_checked : ∀ c ∈ chunks, c.all pairRow = true := by
  intro c hc
  change c ∈ ([chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7,chunk8,chunk9,chunk10,chunk11,chunk12,chunk13,chunk14,chunk15,chunk16,chunk17,chunk18,chunk19,chunk20,chunk21,chunk22,chunk23,chunk24,chunk25,chunk26,chunk27] : List (List Nat)) at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact chunk13_checked
  · exact chunk14_checked
  · exact chunk15_checked
  · exact chunk16_checked
  · exact chunk17_checked
  · exact chunk18_checked
  · exact chunk19_checked
  · exact chunk20_checked
  · exact chunk21_checked
  · exact chunk22_checked
  · exact chunk23_checked
  · exact chunk24_checked
  · exact chunk25_checked
  · exact chunk26_checked
  · exact chunk27_checked

def pair_checked : pairCheck = true := by
  apply List.all_eq_true.mpr
  intro a ha
  rw [listed_flatten] at ha
  obtain ⟨c,hc,ha⟩ := List.mem_flatten.mp ha
  exact List.all_eq_true.mp (chunks_checked c hc) a ha

theorem pair_nat (a b : Nat) (ha : a ∈ listedMasks) (hb : b ∈ listedMasks)
    (hi : (maskSet 23 a ∩ maskSet 23 b).card = 2) :
    crossCount natTarget (maskSet 23 a \ maskSet 23 b) (maskSet 23 b \ maskSet 23 a) ≤ 10 := by
  classical
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp pair_checked a ha) b hb
  have hi' : (maskList 23 (a &&& b)).length = 2 := by
    rw [maskList_length, maskSet_and]
    exact hi
  rw [if_pos hi', decide_eq_true_eq] at hcheck
  rw [rawCross_eq natTarget row 23 _ _ nat_edges_iff, maskSet_minus, maskSet_minus] at hcheck
  exact hcheck

theorem pair_bound (s t : Finset (Fin 23))
    (hs : target.IsNClique 6 s) (ht : target.IsNClique 6 t)
    (hi : (s ∩ t).card = 2) : crossCount target (s \ t) (t \ s) ≤ 10 := by
  classical
  obtain ⟨a,ha,hsa⟩ := cover hs
  obtain ⟨b,hb,htb⟩ := cover ht
  have hib : (maskSet 23 a ∩ maskSet 23 b).card = 2 := by
    rw [← hsa, ← htb, ← map_inter, card_map]
    exact hi
  have bound := pair_nat a b ha hb hib
  have hmap : ∀ u v, target.Adj u v → natTarget.Adj
      (Fin.valEmbedding u) (Fin.valEmbedding v) := by
    intro u v huv
    exact (map_adj Fin.valEmbedding target _ _).mpr ⟨u,v,huv,rfl,rfl⟩
  have hc := crossCount_map_le target natTarget Fin.valEmbedding hmap (s \ t) (t \ s)
  rw [Finset.map_sdiff,Finset.map_sdiff,hsa,htb] at hc
  exact hc.trans bound

def rows1891 : List Nat := [988, 1020, 987, 951, 879, 4058, 2999, 3951, 3839, 3583, 2976, 2016]
def source1891 : SimpleGraph (Fin 12) where
  Adj u v := (rows1891.getD u.val 0).testBit v.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel source1891.Adj := fun u v =>
  inferInstanceAs (Decidable ((rows1891.getD u.val 0).testBit v.val = true))

theorem pilot1891_no_embedding : ¬ ∃ f : Fin 12 ↪ Fin 23,
    ∀ u v, source1891.Adj u v → target.Adj (f u) (f v) := by
  exact no_embedding_clique_pair source1891 target 6 2 10 pair_bound
    (s := {0,2,3,4,8,9}) (t := {1,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms pilot1891_no_embedding

def rows989 : List Nat := [1950, 2013, 1915, 1783, 2031, 3036, 3006, 2939, 2807, 2559, 31, 992]
def source989 : SimpleGraph (Fin 12) where
  Adj u v := (rows989.getD u.val 0).testBit v.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel source989.Adj := fun u v =>
  inferInstanceAs (Decidable ((rows989.getD u.val 0).testBit v.val = true))

theorem pilot989_no_embedding : ¬ ∃ f : Fin 12 ↪ Fin 23,
    ∀ u v, source989.Adj u v → target.Adj (f u) (f v) := by
  exact no_embedding_clique_pair source989 target 6 2 10 pair_bound
    (s := {0,1,2,3,4,9}) (t := {4,5,6,7,8,9}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms pilot989_no_embedding

#print axioms pair_bound
end HostOneK6
