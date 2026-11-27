import OMAReductions.R_Erdos423_erdos_423_variants_upper_bound_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Proof of the exact published component
Erdos423.erdos_423.variants.upper_bound.R1.H2, reduction PR 9171.
Tang, arXiv:2603.09939, supplies the counting-to-growth argument.
The exponent allowance lets strong induction replace the logarithmic iteration.
This proves a component of a known upper bound, not the open Erdős conjecture.
-/

open Finset Filter Asymptotics

namespace UnsolvedMath.HofstadterTransfer

lemma mono_from_one {a : ℕ → ℕ} (ha : Erdos423.IsHofstadterSeq a)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : a i ≤ a j := by
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · exact ((ha.lt_iff_lt hi (by omega)).2 hij).le

lemma last_lt_block {a : ℕ → ℕ} (ha : Erdos423.IsHofstadterSeq a)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 ≤ j) :
    a j < ∑ l ∈ Icc i j, a l := by
  have hsub : ({i, j} : Finset ℕ) ⊆ Icc i j := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le (a x))
  rw [Finset.sum_pair (show i ≠ j by omega)] at hs
  have := ha.le_apply i hi
  omega

lemma block_occurs {a : ℕ → ℕ} (ha : Erdos423.IsHofstadterSeq a)
    {m x : ℕ} (hx : Erdos423.IsConsecutiveBlockSum a m x) :
    ∃ k : ℕ, 1 ≤ k ∧ a k = x := by
  classical
  obtain ⟨i, j, hi, hij, hjm, hx⟩ := hx
  have hjx : a j < x := by simpa only [hx] using last_lt_block ha hi hij
  have hj : 2 ≤ j := by omega
  have hx3 : 3 ≤ x := by have := ha.le_apply j (by omega); omega
  have hex : ∃ k : ℕ, 1 ≤ k ∧ x ≤ a k :=
    ⟨x, by omega, ha.le_apply x (by omega)⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  change 1 ≤ k ∧ x ≤ a k at hk
  have hk3 : 3 ≤ k := by
    by_contra h
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with h | h
    · rw [h, ha.1] at hk; omega
    · rw [h, ha.2.1] at hk; omega
  refine ⟨k, hk.1, ?_⟩
  by_contra hne
  have hxk : x < a k := lt_of_le_of_ne hk.2 (Ne.symm hne)
  have hprev : a (k - 1) < x := by
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    change ¬ (1 ≤ k - 1 ∧ x ≤ a (k - 1)) at hmin
    omega
  have hjk : j + 1 ≤ k := by
    have := (ha.lt_iff_lt (by omega) hk.1).1 (hjx.trans hxk)
    omega
  exact (ha.2.2 k hk3).2.2 x hprev hxk ⟨i, j, hi, hij, hjk, hx⟩

lemma block_le_prefix_bound {a : ℕ → ℕ} (ha : Erdos423.IsHofstadterSeq a)
    {m x : ℕ} (hx : Erdos423.IsConsecutiveBlockSum a (m + 1) x) :
    x ≤ m * a m := by
  obtain ⟨i, j, hi, hij, hjm, rfl⟩ := hx
  calc
    ∑ l ∈ Icc i j, a l ≤ ∑ _l ∈ Icc i j, a m := by
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Finset.mem_Icc.1 hl
      exact mono_from_one ha (by omega) (by omega)
    _ = (j + 1 - i) * a m := by simp [Nat.card_Icc, nsmul_eq_mul]
    _ ≤ m * a m := Nat.mul_le_mul_right _ (by omega)

lemma count_implies_growth {a : ℕ → ℕ} (ha : Erdos423.IsHofstadterSeq a)
    {m n : ℕ} (hn : 1 ≤ n)
    (hcount : n ≤ {s : ℕ | Erdos423.IsConsecutiveBlockSum a (m + 1) s}.ncard) :
    a n ≤ m * a m := by
  classical
  by_contra h
  have hlt : m * a m < a n := by omega
  have hsub : {s : ℕ | Erdos423.IsConsecutiveBlockSum a (m + 1) s} ⊆
      (((Icc 1 (n - 1)).image a : Finset ℕ) : Set ℕ) := by
    intro x hx
    obtain ⟨k, hk, hax⟩ := block_occurs ha hx
    have hxlt := (block_le_prefix_bound ha hx).trans_lt hlt
    have hkn : k < n := (ha.lt_iff_lt hk hn).1 (hax.symm ▸ hxlt)
    exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨hk, by omega⟩, hax⟩
  have hc := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc
  have hi := Finset.card_image_le (s := Icc 1 (n - 1)) (f := a)
  rw [Nat.card_Icc] at hi
  omega

lemma strong_induction_growth (a : ℕ → ℕ) {p : ℝ} (hp : 0 < p)
    (hstep : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
      (a n : ℝ) ≤ (m : ℝ) * a m ∧ (m : ℝ) ^ (p + 1) ≤ (n : ℝ) ^ p) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ p) := by
  obtain ⟨N, hN⟩ := hstep.exists_forall_of_atTop
  let D : ℝ := (∑ i ∈ range N, (a i : ℝ)) + 1
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hall : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ D * (n : ℝ) ^ p := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hnN : n < N
      · have haD : (a n : ℝ) ≤ D := by
          have hs := Finset.single_le_sum (f := fun i => (a i : ℝ))
            (fun i _ => Nat.cast_nonneg (a i)) (Finset.mem_range.2 hnN)
          dsimp [D]
          linarith
        have hpow : (1 : ℝ) ≤ (n : ℝ) ^ p := by
          simpa using Real.rpow_le_rpow_of_exponent_le
            (show (1 : ℝ) ≤ n by exact_mod_cast hn) hp.le
        exact haD.trans (le_mul_of_one_le_right hD hpow)
      · obtain ⟨m, hm, hmn, ham, hpow⟩ := hN n (by omega)
        calc
          (a n : ℝ) ≤ (m : ℝ) * a m := ham
          _ ≤ (m : ℝ) * (D * (m : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left (ih m hmn hm) (Nat.cast_nonneg _)
          _ = D * (m : ℝ) ^ (p + 1) := by
            rw [Real.rpow_add_one (show (m : ℝ) ≠ 0 by exact_mod_cast (by omega : m ≠ 0))]
            ring
          _ ≤ D * (n : ℝ) ^ p := mul_le_mul_of_nonneg_left hpow hD
  refine Asymptotics.IsBigO.of_bound D ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (a n) : (0 : ℝ) ≤ (a n : ℝ)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)] using hall n hn

lemma floor_power_step {a : ℕ → ℕ} (ha : Erdos423.IsHofstadterSeq a)
    {p d : ℝ} (hp : 0 < p) (hd : 0 < d) (hpd : p + 1 < p * d)
    {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ d ≤
      C * ({s : ℕ | Erdos423.IsConsecutiveBlockSum a (m + 1) s}.ncard : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
      (a n : ℝ) ≤ (m : ℝ) * a m ∧ (m : ℝ) ^ (p + 1) ≤ (n : ℝ) ^ p := by
  let q : ℝ := p / (p + 1)
  have hp1 : 0 < p + 1 := by linarith
  have hq : 0 < q := div_pos hp hp1
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one hp1).2 (by linarith)
  have hqp : q * (p + 1) = p := by
    exact div_mul_cancel₀ p (ne_of_gt hp1)
  have hqd : 1 < q * d := by
    have he : q * d = p * d / (p + 1) := by dsimp [q]; ring
    rw [he]
    exact (one_lt_div hp1).2 hpd
  obtain ⟨M, hM⟩ := hc.exists_forall_of_atTop
  have htq : Tendsto (fun n : ℕ => (n : ℝ) ^ q) atTop atTop :=
    (tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop
  have htd : Tendsto (fun n : ℕ => (n : ℝ) ^ (q * d - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    htq.eventually (eventually_ge_atTop (max 2 (M : ℝ))),
    htd.eventually (eventually_ge_atTop (C * (2 : ℝ) ^ d))] with n hn hx hlarge
  let m : ℕ := ⌊(n : ℝ) ^ q⌋₊
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hx0 : 0 ≤ (n : ℝ) ^ q := Real.rpow_nonneg hn0.le _
  have hx2 : (2 : ℝ) ≤ (n : ℝ) ^ q := (le_max_left _ _).trans hx
  have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hmM : M ≤ m := Nat.le_floor ((le_max_right _ _).trans hx)
  have hmlt : m < n := by
    apply (Nat.floor_lt hx0).2
    simpa using Real.rpow_lt_rpow_of_exponent_lt hn1 hq1
  have hmle : (m : ℝ) ≤ (n : ℝ) ^ q := Nat.floor_le hx0
  have hmhalf : (n : ℝ) ^ q / 2 ≤ m := by
    have hh := Nat.lt_floor_add_one ((n : ℝ) ^ q)
    change (n : ℝ) ^ q < (m : ℝ) + 1 at hh
    linarith
  have h2 : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) _
  have hncount : C * (n : ℝ) ≤ (m : ℝ) ^ d := by
    have hlower := Real.rpow_le_rpow (div_nonneg hx0 (by norm_num)) hmhalf hd.le
    rw [Real.div_rpow hx0 (by norm_num), ← Real.rpow_mul hn0.le] at hlower
    have he : (n : ℝ) ^ (q * d) = (n : ℝ) ^ (q * d - 1) * n := by
      calc
        (n : ℝ) ^ (q * d) = (n : ℝ) ^ ((q * d - 1) + 1) := by congr 1; ring
        _ = (n : ℝ) ^ (q * d - 1) * n := Real.rpow_add_one hn0.ne' _
    rw [he] at hlower
    have hmul := mul_le_mul_of_nonneg_right hlarge hn0.le
    have hdiv : C * (n : ℝ) ≤ (n : ℝ) ^ (q * d - 1) * n / (2 : ℝ) ^ d := by
      apply (le_div_iff₀ h2).2
      nlinarith
    exact hdiv.trans hlower
  have hcount : n ≤ {s : ℕ | Erdos423.IsConsecutiveBlockSum a (m + 1) s}.ncard := by
    have hh := hncount.trans (hM m hmM)
    have hnr := (mul_le_mul_iff_right₀ hC).1 hh
    exact_mod_cast hnr
  refine ⟨m, hm1, hmlt, ?_, ?_⟩
  · exact_mod_cast count_implies_growth ha (by omega : 1 ≤ n) hcount
  · calc
      (m : ℝ) ^ (p + 1) ≤ ((n : ℝ) ^ q) ^ (p + 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hmle hp1.le
      _ = (n : ℝ) ^ p := by rw [← Real.rpow_mul hn0.le, hqp]

theorem transfer (a : ℕ → ℕ) (ha : Erdos423.IsHofstadterSeq a)
    (c : ℝ) (hc : 1 < c)
    (hcount : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ (c - η) ≤
        C * ({s : ℕ | Erdos423.IsConsecutiveBlockSum a (m + 1) s}.ncard : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (c - 1) + ε)) := by
  let p : ℝ := 1 / (c - 1) + ε
  have hc1 : 0 < c - 1 := by linarith
  have hp : 0 < p := add_pos (div_pos zero_lt_one hc1) hε
  have hpc : 1 < p * (c - 1) := by
    dsimp [p]
    have he : (1 / (c - 1) + ε) * (c - 1) = 1 + ε * (c - 1) := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hc1)]
    rw [he]
    nlinarith [mul_pos hε hc1]
  let η : ℝ := (c - 1 - 1 / p) / 2
  have hinv : 1 / p < c - 1 := (div_lt_iff₀ hp).2 (by nlinarith)
  have hη : 0 < η := by dsimp [η]; linarith
  have hd : 0 < c - η := by
    have hi : 0 < 1 / p := div_pos zero_lt_one hp
    dsimp [η]
    linarith
  have hpd : p + 1 < p * (c - η) := by
    have he : p * (1 / p) = 1 := by field_simp [ne_of_gt hp]
    dsimp [η]
    nlinarith
  obtain ⟨C, hC, hcountC⟩ := hcount η hη
  exact strong_induction_growth a hp (floor_power_step ha hp hd hpd hC hcountC)

end UnsolvedMath.HofstadterTransfer

theorem OMA.solution : OMA.R_Erdos423_erdos_423_variants_upper_bound_R1.H2 :=
  UnsolvedMath.HofstadterTransfer.transfer
