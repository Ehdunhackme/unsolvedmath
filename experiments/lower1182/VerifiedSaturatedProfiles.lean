import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.BitVec


namespace LowerProfiles

def weight (r s m : ℕ) : ℕ := (s + 1) ^ (2 ^ r - 1 - m)

def score (r s : ℕ) (profile : List ℕ) : ℕ :=
  (profile.map (weight r s)).sum

theorem score_append (r s : ℕ) (a b : List ℕ) :
    score r s (a ++ b) = score r s a + score r s b := by
  simp [score]

theorem weight_antitone (r s : ℕ) {a b : ℕ} (h : a ≤ b) :
    weight r s b ≤ weight r s a := by
  apply Nat.pow_le_pow_right (by omega)
  omega

theorem score_bound (r s low : ℕ) (tail : List ℕ)
    (h : ∀ m ∈ tail, low ≤ m) :
    score r s tail ≤ tail.length * weight r s low := by
  induction tail with
  | nil => simp [score]
  | cons a tail ih =>
    have ha := weight_antitone r s (h a (by simp))
    have hb := ih (fun m hm => h m (by simp [hm]))
    simp only [score, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at *
    omega

theorem score_map_prefix_le (r s : ℕ) (p : ℕ → ℕ) (initial tail : List ℕ) :
    score r s (initial.map p) ≤ score r s ((initial ++ tail).map p) := by
  rw [List.map_append, score_append]
  omega

theorem score_reject {r s low : ℕ} {initial tail : List ℕ} {p : ℕ → ℕ}
    (hlen : initial.length + tail.length = s)
    (hlo : ∀ m ∈ tail, low ≤ m)
    (hmax : score r s ((initial ++ tail).map p) ≤ score r s (initial ++ tail))
    (hcut : score r s initial + (s-initial.length) * weight r s low <
      score r s (initial.map p)) : False := by
  have hb := score_bound r s low tail hlo
  have hp := score_map_prefix_le r s p initial tail
  rw [score_append] at hmax
  have he : s-initial.length = tail.length := by omega
  rw [he] at hcut
  omega

theorem exists_max_relabel {r : ℕ} (value : Equiv.Perm (Fin r) → ℕ) :
    ∃ p : Equiv.Perm (Fin r), ∀ q : Equiv.Perm (Fin r), value (q.trans p) ≤ value p := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ value
    (Finset.univ_nonempty : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty)
  exact ⟨p, fun q => hp _ (Finset.mem_univ _)⟩

end LowerProfiles


/- Generic saturated-profile helpers adapted from justusklocke-cloud,
   PR13203, commit4efefe47d6a434961b6bc1d8a80e4138eb49598b.
   New work: canonical-score/degree certificates for the published n=7,8 target.
   This scratch module is not yet a verified target. -/

namespace LowerProfiles

open SimpleGraph Finset

theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt), List.getElem_ofFn]

def mask {V : Type} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (left : Fin r → V) (x : V) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i => decide (G.Adj (left i) x))).toNat

theorem mask_lt {V : Type} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (left : Fin r → V) (x : V) : mask G left x < 2^r := by
  unfold mask
  simpa only [List.length_ofFn] using BitVec.isLt
    (x := BitVec.ofBoolListLE (List.ofFn fun i => decide (G.Adj (left i) x)))

theorem mask_at {V : Type} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (left : Fin r → V) (x : V) (i : Fin r) :
    (mask G left x).testBit i.val = decide (G.Adj (left i) x) := by
  change (BitVec.ofBoolListLE (List.ofFn fun j => decide (G.Adj (left j) x))).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE, getD_ofFn]

theorem masks_disjoint_of_adjacent {V : Type} {r : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.CliqueFree 3)
    (left : Fin r → V) {x y : V} (hxy : G.Adj x y) :
    mask G left x &&& mask G left y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases h : i < r
  · let j : Fin r := ⟨i,h⟩
    change ((mask G left x).testBit j.val && (mask G left y).testBit j.val) = false
    rw [mask_at, mask_at]
    by_cases hx : G.Adj (left j) x
    · have hy : ¬ G.Adj (left j) y := fun hy =>
        G.isIndepSet_neighborSet_of_triangleFree ht (left j) hx hy hxy.ne hxy
      simp [hx, hy]
    · simp [hx]
  · have hx : (mask G left x).testBit i = false := Nat.testBit_eq_false_of_lt
      ((mask_lt G left x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hx]

/-- All edges allowed by the neighborhoods of the right-hand vertices. -/
def saturated (r : ℕ) (profile : List ℕ) (i j : ℕ) : Bool :=
  if i < r then
    if j < r then false else (profile.getD (j-r) 0).testBit i
  else if j < r then (profile.getD (i-r) 0).testBit j
  else (profile.getD (i-r) 0 &&& profile.getD (j-r) 0) == 0

theorem edge_in_saturated {V : Type} {r s : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (left : Fin r → V) (right : Fin s → V)
    (hi : ∀ i j, ¬ G.Adj (left i) (left j))
    (i j : Fin (r+s)) (he : G.Adj (Fin.addCases left right i) (Fin.addCases left right j)) :
    saturated r (List.ofFn (mask G left ∘ right)) i.val j.val = true := by
  revert he
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left]
      exact fun h => (hi i j h).elim
    | right j =>
      simp only [Fin.addCases_left,Fin.addCases_right]
      intro h
      have hi' : (Fin.castAdd s i).val < r := i.isLt
      have hj' : ¬ (Fin.natAdd r j).val < r := by simp [Fin.natAdd]
      have hidx : (Fin.natAdd r j).val - r = j.val := by simp
      rw [saturated, if_pos hi', if_neg hj', hidx]
      rw [getD_ofFn]
      exact (mask_at G left (right j) i).trans (decide_eq_true h)
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left,Fin.addCases_right]
      intro h
      have hi' : ¬ (Fin.natAdd r i).val < r := by simp [Fin.natAdd]
      have hj' : (Fin.castAdd s j).val < r := j.isLt
      have hidx : (Fin.natAdd r i).val - r = i.val := by simp
      rw [saturated, if_neg hi', if_pos hj', hidx]
      rw [getD_ofFn]
      exact (mask_at G left (right i) j).trans (decide_eq_true h.symm)
    | right j =>
      simp only [Fin.addCases_right]
      intro h
      have hi' : ¬ (Fin.natAdd r i).val < r := by simp [Fin.natAdd]
      have hj' : ¬ (Fin.natAdd r j).val < r := by simp [Fin.natAdd]
      have hidxi : (Fin.natAdd r i).val - r = i.val := by simp
      have hidxj : (Fin.natAdd r j).val - r = j.val := by simp
      rw [saturated, if_neg hi', if_neg hj', hidxi, hidxj]
      rw [getD_ofFn, getD_ofFn]
      simp [masks_disjoint_of_adjacent G ht left h]

theorem sort_outside {V : Type} [Fintype V] [DecidableEq V] {r s : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hs : Sᶜ.card = s) (left : Fin r → V) :
    ∃ right : Fin s ↪ V, (∀ j, right j ∉ S) ∧
      (List.ofFn (mask G left ∘ right)).Pairwise (· ≤ ·) := by
  let cmp (v w : V) : Bool := decide (mask G left v ≤ mask G left w)
  let ordered := Sᶜ.toList.mergeSort cmp
  have hlen : ordered.length = s := by simp [ordered, hs]
  have hnodup : ordered.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  let index (j : Fin s) : Fin ordered.length := ⟨j.val, by simpa [hlen] using j.isLt⟩
  let right : Fin s ↪ V := ⟨fun j => ordered.get (index j), by
    intro a b h
    exact Fin.ext (congrArg (fun x : Fin ordered.length => x.val) (hnodup.injective_get h))⟩
  have hr (j : Fin s) : right j ∉ S := by
    have hj := List.get_mem ordered (index j)
    have hU := (List.mergeSort_perm Sᶜ.toList cmp).mem_iff.mp hj
    simpa [right, List.get_eq_getElem] using hU
  have hpair : ordered.Pairwise (fun a b => mask G left a ≤ mask G left b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc => by
        simp only [cmp, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by
        simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) Sᶜ.toList
    exact h.imp (fun h => of_decide_eq_true h)
  refine ⟨right, hr, ?_⟩
  have heq : List.ofFn (mask G left ∘ right) = ordered.map (mask G left) := by
    apply List.ext_getElem (by simp [hlen])
    intro n h₁ h₂
    simp [right, index, List.get_eq_getElem]
  rw [heq, List.pairwise_map]
  exact hpair

def unionEmbedding {V : Type} {r s : ℕ} (left : Fin r ↪ V) (right : Fin s ↪ V)
    (apart : ∀ i j, left i ≠ right j) : Fin (r+s) ↪ V where
  toFun := Fin.addCases left right
  inj' := by
    intro i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simpa only [Fin.addCases_left, Fin.castAdd_inj] using left.injective.eq_iff.mp
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        exact fun h => (apart i j h).elim
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        exact fun h => (apart j i h.symm).elim
      | right j => simpa only [Fin.addCases_right, Fin.natAdd_inj] using right.injective.eq_iff.mp

end LowerProfiles

namespace LowerProfiles

def validEmbedding (r s k cap : ℕ) (profile vertex : List ℕ) : Bool :=
  decide (vertex.length = k ∧ vertex.Nodup ∧ ∀ x ∈ vertex, x < r+s) &&
    (List.range k).all (fun i => (List.range k).all (fun j =>
      !decide (i < j) || cap.testBit (i*k+j) ||
        !saturated r profile (vertex.getD i 0) (vertex.getD j 0)))

theorem validEmbedding_sound {r s k cap : ℕ} {profile vertex : List ℕ}
    (h : validEmbedding r s k cap profile vertex = true) :
    ∃ f : Fin k ↪ Fin (r+s), (∀ i, (f i).val ∈ vertex) ∧
      ∀ i j, i < j → cap.testBit (i.val*k+j.val) = false →
        saturated r profile (f i).val (f j).val = false := by
  unfold validEmbedding at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hnodup, hbounds⟩, hpairs⟩ := h
  let index (i : Fin k) : Fin vertex.length := ⟨i.val, by simpa [hlen] using i.isLt⟩
  let f : Fin k ↪ Fin (r+s) := ⟨fun i => ⟨vertex.get (index i),
    hbounds _ (List.get_mem vertex (index i))⟩, by
      intro i j hij
      have e := hnodup.injective_get (congrArg (fun v : Fin (r+s) => v.val) hij)
      exact Fin.ext (congrArg (fun v : Fin vertex.length => v.val) e)⟩
  refine ⟨f, fun i => List.get_mem vertex (index i), ?_⟩
  intro i j hij hcap
  have hi := (List.all_eq_true.mp hpairs) i.val (List.mem_range.mpr i.isLt)
  have hpair := (List.all_eq_true.mp hi) j.val (List.mem_range.mpr j.isLt)
  rw [decide_eq_true (show i.val < j.val from hij), hcap] at hpair
  simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true_eq_eq_false] at hpair
  rw [List.getD_eq_getElem _ _ (by simpa [hlen] using i.isLt),
    List.getD_eq_getElem _ _ (by simpa [hlen] using j.isLt)] at hpair
  exact hpair

theorem saturated_append {r i j : ℕ} {initial tail : List ℕ}
    (hi : i < r + initial.length) (hj : j < r + initial.length) :
    saturated r (initial++tail) i j = saturated r initial i j := by
  have same {n : ℕ} (hn : n < initial.length) :
      (initial++tail).getD n 0 = initial.getD n 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hn,
      List.getD_eq_getElem _ _ hn]
  unfold saturated
  split <;> split
  · rfl
  · rw [same (by omega : j-r < initial.length)]
  · rw [same (by omega : i-r < initial.length)]
  · rw [same (by omega : i-r < initial.length), same (by omega : j-r < initial.length)]

def relabel (r : ℕ) (p : List ℕ) (m : ℕ) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin r => m.testBit (p.getD i.val 0))).toNat

def validPerm (r : ℕ) (p : List ℕ) : Prop :=
  p.length = r ∧ p.Nodup ∧ ∀ x ∈ p, x < r

instance (r : ℕ) (p : List ℕ) : Decidable (validPerm r p) :=
  inferInstanceAs (Decidable (p.length = r ∧ p.Nodup ∧ ∀ x ∈ p, x < r))

def degreeCount (i : ℕ) (profile : List ℕ) : ℕ :=
  (profile.filter fun m => m.testBit i).length

theorem degreeCount_prefix_le (i : ℕ) (initial tail : List ℕ) :
    degreeCount i initial ≤ degreeCount i (initial ++ tail) := by
  simp [degreeCount]

def Maximal (r s : ℕ) (profile : List ℕ) : Prop :=
  ∀ p, validPerm r p → score r s (profile.map (relabel r p)) ≤ score r s profile

def Bounded (r bound : ℕ) (profile : List ℕ) : Prop :=
  ∀ i < r, degreeCount i profile ≤ bound

inductive WitnessTree where
  | solved (independent : Bool) (vertex : List ℕ)
  | split (children : List WitnessTree)
  | symmetry (p : List ℕ)
  | degree

def validLeaf (r s k cap : ℕ) (initial vertex : List ℕ) : Bool :=
  validEmbedding r s k cap initial vertex &&
    vertex.all (fun v => decide (v < r + initial.length))

theorem validLeaf_sound {r s k cap : ℕ} {initial tail v : List ℕ}
    (h : validLeaf r s k cap initial v = true) :
    ∃ f : Fin k ↪ Fin (r+s), ∀ i j, i < j →
      cap.testBit (i.val*k+j.val) = false →
      saturated r (initial++tail) (f i).val (f j).val = false := by
  unfold validLeaf at h
  rw [Bool.and_eq_true] at h
  obtain ⟨f,hrange,hf⟩ := validEmbedding_sound h.1
  refine ⟨f, fun i j hij hcap => ?_⟩
  have hb (i : Fin k) : (f i).val < r + initial.length :=
    of_decide_eq_true ((List.all_eq_true.mp h.2) _ (hrange i))
  rw [saturated_append (hb i) (hb j)]
  exact hf i j hij hcap

def checkSymmetry (r s low : ℕ) (initial p : List ℕ) : Bool :=
  decide (validPerm r p) &&
    decide (score r s initial + (s-initial.length) * weight r s low <
      score r s (initial.map (relabel r p)))

def checkDegree (r bound : ℕ) (initial : List ℕ) : Bool :=
  (List.range r).any fun i => decide (bound < degreeCount i initial)

def checkTree (r s k cap bound : ℕ) : ℕ → ℕ → List ℕ → WitnessTree → Bool
  | _, _, initial, .solved ind v =>
      if ind then validLeaf r s (r+1) 0 initial v else validLeaf r s k cap initial v
  | _, low, initial, .symmetry p => checkSymmetry r s low initial p
  | _, _, initial, .degree => checkDegree r bound initial
  | 0, _, _, .split _ => false
  | len+1, low, initial, .split children =>
      decide (children.length = 2^r-low) && (List.range children.length).all (fun j =>
        checkTree r s k cap bound len (low+j) (initial++[low+j])
          (children.getD j (.solved false [])))

def HasEmbedding (r s k cap : ℕ) (profile : List ℕ) : Prop :=
  ∃ f : Fin k ↪ Fin (r+s), ∀ i j, i < j →
    cap.testBit (i.val*k+j.val) = false →
      saturated r profile (f i).val (f j).val = false

def Outcome (r s k cap : ℕ) (profile : List ℕ) : Prop :=
  HasEmbedding r s k cap profile ∨ HasEmbedding r s (r+1) 0 profile

theorem checkSymmetry_false {r s low : ℕ} {initial tail p : List ℕ}
    (hlen : initial.length + tail.length = s)
    (hlo : ∀ x ∈ tail, low ≤ x)
    (hmax : Maximal r s (initial++tail))
    (h : checkSymmetry r s low initial p = true) : False := by
  simp only [checkSymmetry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact score_reject hlen hlo (hmax p h.1) h.2

theorem checkDegree_false {r bound : ℕ} {initial tail : List ℕ}
    (hbound : Bounded r bound (initial++tail))
    (h : checkDegree r bound initial = true) : False := by
  obtain ⟨i, hi, h⟩ := List.any_eq_true.mp h
  have hi' := List.mem_range.mp hi
  have hb := hbound i hi'
  have hp := degreeCount_prefix_le i initial tail
  have hc : bound < degreeCount i initial := of_decide_eq_true h
  omega

theorem checkTree_sound {r s k cap bound : ℕ} {tree : WitnessTree}
    {low : ℕ} {initial tail : List ℕ}
    (h : checkTree r s k cap bound tail.length low initial tree = true)
    (hlen : initial.length + tail.length = s)
    (hlo : ∀ x ∈ tail, low ≤ x) (hhi : ∀ x ∈ tail, x < 2^r)
    (hs : tail.Pairwise (· ≤ ·))
    (hmax : Maximal r s (initial++tail))
    (hbound : Bounded r bound (initial++tail)) :
    Outcome r s k cap (initial++tail) := by
  induction tail generalizing tree initial low with
  | nil =>
    cases tree with
    | solved ind v =>
      cases ind with
      | false => exact Or.inl (validLeaf_sound h)
      | true => exact Or.inr (validLeaf_sound h)
    | split _ => exact (Bool.false_ne_true h).elim
    | symmetry p => exact (checkSymmetry_false hlen hlo hmax h).elim
    | degree => exact (checkDegree_false hbound h).elim
  | cons a rest ih =>
    cases tree with
    | solved ind v =>
      cases ind with
      | false => exact Or.inl (validLeaf_sound h)
      | true => exact Or.inr (validLeaf_sound h)
    | symmetry p => exact (checkSymmetry_false hlen hlo hmax h).elim
    | degree => exact (checkDegree_false hbound h).elim
    | split children =>
      change (decide (children.length = 2^r-low) && _) = true at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have ha := hlo a List.mem_cons_self
      have ha' := hhi a List.mem_cons_self
      have hb : a-low < children.length := by omega
      have h' := (List.all_eq_true.mp h.2) (a-low) (List.mem_range.mpr hb)
      rw [Nat.add_sub_of_le ha] at h'
      have hrest := ih h' (by simp only [List.length_append, List.length_singleton,
          List.length_cons, List.length_nil] at hlen ⊢; omega)
        (fun x hx => (List.pairwise_cons.mp hs).1 x hx)
        (fun x hx => hhi x (List.mem_cons_of_mem a hx)) hs.of_cons
        (by simpa only [List.append_assoc, List.singleton_append] using hmax)
        (by simpa only [List.append_assoc, List.singleton_append] using hbound)
      simpa only [List.append_assoc, List.singleton_append] using hrest

end LowerProfiles


namespace LowerProfiles

def permutationFunction {r : ℕ} {p : List ℕ} (h : validPerm r p) (i : Fin r) : Fin r :=
  ⟨p.get ⟨i.val, by simpa [h.1] using i.isLt⟩,
    h.2.2 _ (List.get_mem _ _)⟩

theorem permutationFunction_val {r : ℕ} {p : List ℕ} (h : validPerm r p) (i : Fin r) :
    (permutationFunction h i).val = p.getD i.val 0 := by
  simp only [permutationFunction, List.get_eq_getElem]
  rw [List.getD_eq_getElem _ _ (by simpa [h.1] using i.isLt)]

theorem permutationFunction_injective {r : ℕ} {p : List ℕ} (h : validPerm r p) :
    Function.Injective (permutationFunction h) := by
  intro i j hij
  have hg := congrArg (fun v : Fin r => v.val) hij
  have he := h.2.1.injective_get hg
  exact Fin.ext (congrArg (fun v : Fin p.length => v.val) he)

noncomputable def permutation {r : ℕ} {p : List ℕ} (h : validPerm r p) :
    Equiv.Perm (Fin r) :=
  Equiv.ofBijective (permutationFunction h) (permutationFunction_injective h).bijective_of_finite

theorem permutation_val {r : ℕ} {p : List ℕ} (h : validPerm r p) (i : Fin r) :
    (permutation h i).val = p.getD i.val 0 := permutationFunction_val h i

theorem relabel_mask {V : Type} {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (left : Fin r → V) (x : V) {p : List ℕ} (h : validPerm r p) :
    relabel r p (mask G left x) = mask G (left ∘ permutation h) x := by
  unfold relabel
  rw [show (List.ofFn fun i : Fin r => (mask G left x).testBit (p.getD i.val 0)) =
      List.ofFn (fun i : Fin r => decide (G.Adj (left (permutation h i)) x)) from ?_]
  · rfl
  · congr 1
    funext i
    rw [← permutation_val h i]
    exact mask_at G left x (permutation h i)

theorem score_reindex {r s : ℕ} (m : Fin s → ℕ) (p : Equiv.Perm (Fin s)) :
    score r s (List.ofFn (m ∘ p)) = score r s (List.ofFn m) := by
  simp only [score, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp p (weight r s ∘ m)

theorem exists_maximal_left {V : Type} {r s : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (left : Fin r → V) (right : Fin s → V) :
    ∃ p : Equiv.Perm (Fin r),
      Maximal r s (List.ofFn (mask G (left ∘ p) ∘ right)) := by
  classical
  let value (p : Equiv.Perm (Fin r)) := score r s (List.ofFn (mask G (left ∘ p) ∘ right))
  obtain ⟨p, hp⟩ := exists_max_relabel value
  refine ⟨p, ?_⟩
  intro q hq
  have he : (List.ofFn (mask G (left ∘ p) ∘ right)).map (relabel r q) =
      List.ofFn (mask G (left ∘ ((permutation hq).trans p)) ∘ right) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact relabel_mask G (left ∘ p) (right i) hq
  rw [he]
  exact hp (permutation hq)

theorem Maximal.reindex {r s : ℕ} {m : Fin s → ℕ}
    (h : Maximal r s (List.ofFn m)) (p : Equiv.Perm (Fin s)) :
    Maximal r s (List.ofFn (m ∘ p)) := by
  intro q hq
  rw [score_reindex]
  rw [List.map_ofFn]
  change score r s (List.ofFn ((relabel r q ∘ m) ∘ p)) ≤ _
  rw [score_reindex]
  simpa only [List.map_ofFn, Function.comp_def] using h q hq

end LowerProfiles
#print axioms LowerProfiles.checkTree_sound
#print axioms LowerProfiles.exists_maximal_left
#print axioms LowerProfiles.Maximal.reindex
