import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
Kedlaya's product-free bound from a finite transitive action.
Source: K. S. Kedlaya, Product-free subsets of groups, then and now,
arXiv:0708.2295, Theorem 3.2. We average the base point rather than the subset.
Target: Green5.green_5.variants.kedlaya.R1.H2 (merged reduction, not yet desk-indexed).
-/

open Finset
open scoped Classical

namespace OMA.Kedlaya

variable {G X : Type*} [Group G] [Fintype G] [Fintype X]
  [MulAction G X] [MulAction.IsPretransitive G X]

lemma uniform_fiber (x y : X) :
    Fintype.card X * (univ.filter fun g : G => g • x = y).card = Fintype.card G := by
  classical
  have same (z : X) :
      (univ.filter fun g : G => g • x = z).card =
        (univ.filter fun g : G => g • x = y).card := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G z y
    apply Finset.card_bij (fun g _ => a * g)
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [mul_smul, hg, ha]
    · intro g _ h _ he
      exact mul_left_cancel he
    · intro g hg
      refine ⟨a⁻¹ * g, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [mul_smul, hg, ← ha, inv_smul_smul]
  have total := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset G)) (t := (univ : Finset X))
    (f := fun g => g • x) (fun _ _ => mem_univ _)
  simpa only [card_univ, same, sum_const, smul_eq_mul] using total.symm

omit [Fintype G] [MulAction.IsPretransitive G X] in
lemma preimage_card (g : G) (S : Finset X) :
    (univ.filter fun x : X => g • x ∈ S).card = S.card := by
  classical
  have himage : (univ.filter fun x : X => g • x ∈ S).image (fun x => g • x) = S := by
    ext y
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      exact ⟨g⁻¹ • y, by simpa using hy, by simp⟩
  rw [← Finset.card_image_of_injective _ (MulAction.injective g), himage]

lemma action_bound [Nonempty X] (S : Finset X)
    (hsq : 2 * S.card ^ 2 ≤ Fintype.card X) :
    ∃ T : Finset G, IsProductFree (T : Set G) ∧
      S.card * Fintype.card G ≤ 2 * Fintype.card X * T.card := by
  classical
  let m := Fintype.card X
  let E : Finset G := univ.filter fun g => ∀ s ∈ S, g • s ∉ S
  let bad : Finset G := (S ×ˢ S).biUnion fun p => univ.filter fun g => g • p.1 = p.2
  have hcomp : Eᶜ ⊆ bad := by
    intro g hg
    have hn : ¬ ∀ s ∈ S, g • s ∉ S := by simpa [E] using hg
    push Not at hn
    obtain ⟨s, hs, hgs⟩ := hn
    exact mem_biUnion.mpr ⟨(s, g • s), mem_product.mpr ⟨hs, hgs⟩,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hbad : m * Eᶜ.card ≤ S.card ^ 2 * Fintype.card G := by
    calc
      m * Eᶜ.card ≤ m * bad.card := Nat.mul_le_mul_left _ (card_le_card hcomp)
      _ ≤ m * ∑ p ∈ S ×ˢ S, (univ.filter fun g : G => g • p.1 = p.2).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = S.card ^ 2 * Fintype.card G := by
        rw [Finset.mul_sum]
        simp only [m, uniform_fiber, sum_const, card_product, smul_eq_mul, pow_two]
  have hE : Fintype.card G ≤ 2 * E.card := by
    have hc : E.card + Eᶜ.card = Fintype.card G := card_add_card_compl E
    have hm : 0 < m := Fintype.card_pos
    have hsq' : 2 * S.card ^ 2 ≤ m := hsq
    have hsqN := Nat.mul_le_mul_right (Fintype.card G) hsq'
    have hc' := congrArg (fun n => m * n) hc
    apply le_of_mul_le_mul_left (a := m) (show m * Fintype.card G ≤ m * (2 * E.card) from by nlinarith) hm
  let T (x : X) : Finset G := E.filter fun g => g • x ∈ S
  have hsum : ∑ x : X, (T x).card = E.card * S.card := by
    calc
      (∑ x : X, (T x).card) =
          ∑ x : X, ∑ g ∈ E, if g • x ∈ S then 1 else 0 := by
        simp only [T, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ g ∈ E, ∑ x : X, if g • x ∈ S then 1 else 0 := Finset.sum_comm
      _ =
          ∑ g ∈ E, (univ.filter fun x : X => g • x ∈ S).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = E.card * S.card := by simp only [preimage_card, sum_const, smul_eq_mul]
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset X))
    (f := fun _ => E.card * S.card) (g := fun x => m * (T x).card)
    univ_nonempty (by
      simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum, hsum, m]
      exact le_rfl)
  refine ⟨T x, ?_, ?_⟩
  · rw [isProductFree_iff]
    intro a ha b hb hab
    have hEa := (mem_filter.mp ha).1
    have hbx := (mem_filter.mp hb).2
    have habx := (mem_filter.mp hab).2
    have hfree := (mem_filter.mp hEa).2 (b • x) hbx
    exact hfree (by simpa only [mul_smul] using habx)
  · dsimp only [m] at hx
    have hmul := Nat.mul_le_mul_left S.card hE
    nlinarith

lemma choose_size (m : ℕ) (hm : 2 ≤ m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ 2 * k ^ 2 ≤ m ∧ m ≤ 16 * k ^ 2 := by
  let s := Nat.sqrt m
  let k := max 1 (s / 2)
  have hkp : 0 < k := lt_of_lt_of_le (by decide) (le_max_left _ _)
  have hs : s ^ 2 ≤ m := Nat.sqrt_le' m
  have hs' : m < (s + 1) ^ 2 := Nat.lt_succ_sqrt' m
  have hk : s / 2 ≤ k := le_max_right _ _
  have hs2 : s ≤ 2 * k + 1 := by omega
  have hkk : k ≤ k ^ 2 := by
    have hk1 : 1 ≤ k := by omega
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left k hk1
  have hbound : m ≤ 16 * k ^ 2 := by
    have := Nat.pow_le_pow_left hs2 2
    nlinarith
  have hsq : 2 * k ^ 2 ≤ m := by
    by_cases h : s / 2 ≤ 1
    · have he : k = 1 := max_eq_left h
      simpa only [he, one_pow, mul_one] using hm
    · have he : k = s / 2 := max_eq_right (by omega)
      have hk2 : 2 * k ≤ s := by omega
      have := Nat.pow_le_pow_left hk2 2
      nlinarith
  exact ⟨k, hkp, by nlinarith, hsq, hbound⟩

theorem transitive_bound [Nonempty X] (hm : 2 ≤ Fintype.card X) :
    ∃ T : Finset G, IsProductFree (T : Set G) ∧
      (1 / 8 : ℝ) * Fintype.card G / Real.sqrt (Fintype.card X) ≤ T.card := by
  classical
  obtain ⟨k, hk, hkm, hksq, hmk⟩ := choose_size (Fintype.card X) hm
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset X)) (by simpa only [card_univ] using hkm)
  obtain ⟨T, hT, hcard⟩ := action_bound (G := G) S (by simpa [hS] using hksq)
  refine ⟨T, hT, ?_⟩
  rw [hS] at hcard
  have hmx : (0 : ℝ) < Fintype.card X := by exact_mod_cast (lt_of_lt_of_le (by decide) hm)
  have hroot : 0 < Real.sqrt (Fintype.card X : ℝ) := Real.sqrt_pos.2 hmx
  have hroot_sq := Real.sq_sqrt hmx.le
  have hmk' : (Fintype.card X : ℝ) ≤ 16 * (k : ℝ) ^ 2 := by exact_mod_cast hmk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hroot_le : Real.sqrt (Fintype.card X : ℝ) ≤ 4 * k := by nlinarith
  have hcard' : (k : ℝ) * Fintype.card G ≤
      2 * (Fintype.card X : ℝ) * T.card := by exact_mod_cast hcard
  apply (div_le_iff₀ hroot).2
  have hn : (0 : ℝ) ≤ Fintype.card G := by positivity
  have ht : (0 : ℝ) ≤ T.card := by positivity
  have hmult : Real.sqrt (Fintype.card X : ℝ) * Fintype.card G ≤
      Real.sqrt (Fintype.card X : ℝ) * (8 * Real.sqrt (Fintype.card X : ℝ) * T.card) := by
    calc
      _ ≤ (4 * k : ℝ) * Fintype.card G := mul_le_mul_of_nonneg_right hroot_le hn
      _ ≤ 8 * (Fintype.card X : ℝ) * T.card := by nlinarith
      _ = 8 * Real.sqrt (Fintype.card X : ℝ) ^ 2 * T.card := by rw [hroot_sq]
      _ = _ := by ring
  have hfinal := le_of_mul_le_mul_left hmult hroot
  nlinarith

theorem subgroup_bound (Q : Type*) [Group Q] [Fintype Q] (H : Subgroup Q)
    (hH : H ≠ ⊤) :
    ∃ T : Finset Q, IsProductFree (T : Set Q) ∧
      (1 / 8 : ℝ) * Fintype.card Q / (H.index : ℝ) ^ ((1 : ℝ) / 2) ≤ T.card := by
  classical
  let : Fintype (Q ⧸ H) := Fintype.ofFinite _
  have hm : 2 ≤ Fintype.card (Q ⧸ H) := by
    have hi := H.one_lt_index_of_ne_top hH
    rw [H.index_eq_card, Nat.card_eq_fintype_card] at hi
    omega
  obtain ⟨T, hT, hcard⟩ := transitive_bound (G := Q) (X := Q ⧸ H) hm
  refine ⟨T, hT, ?_⟩
  simpa only [Real.sqrt_eq_rpow, H.index_eq_card, Nat.card_eq_fintype_card] using hcard

end OMA.Kedlaya

#print axioms OMA.Kedlaya.subgroup_bound
