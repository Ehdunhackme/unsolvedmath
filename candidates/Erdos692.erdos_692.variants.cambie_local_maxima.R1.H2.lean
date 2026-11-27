import OMAReductions.R_Erdos692_erdos_692_variants_cambie_local_maxima_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Periodic

-- Independent component formalization for Ehdunhackme.
-- The periodic-density counting lemma is adapted from the merged
-- Erdős697 density-existence proof, which credits GMoney4362 (Erdős859).
-- https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/7030dae25b6c9f2db6050843bcd565062b4f0824/proofs/Erdos697.density_exists.lean

namespace Root692
open Filter Erdos692
open scoped Topology

-- Periodic-density counting adapted from the merged Erdős697 proof,
-- which credits GMoney4362's Erdős859 argument.
lemma periodic_density {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) :
    {n : ℕ | p n}.HasDensity ((Nat.count p d : ℝ) / d) := by
  classical
  let count := Nat.count p
  let density : ℝ := (count d : ℝ) / (d : ℝ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdensity : 0 ≤ density := div_nonneg (Nat.cast_nonneg _) hd'.le
  have hdensity_le : density ≤ 1 := by
    apply (div_le_one hd').mpr
    exact_mod_cast Nat.count_le (p := p) (n := d)
  have hshift (n : ℕ) : Nat.count (fun i ↦ p (i + d)) n = count n := by
    change Nat.count (fun i ↦ p (i + d)) n = Nat.count p n
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, hp i]
  have hblocks (q r : ℕ) : count (q * d + r) = q * count d + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      change Nat.count p ((q + 1) * d + r) = (q + 1) * count d + count r
      rw [Nat.succ_mul, add_right_comm (q * d) d r, Nat.count_add', hshift]
      change count (q * d + r) + count d = (q + 1) * count d + count r
      rw [ih, Nat.succ_mul, add_right_comm]
  have hncard (n : ℕ) : ({m : ℕ | p m} ∩ Set.Iio n).ncard = count n := by
    rw [show {m : ℕ | p m} ∩ Set.Iio n =
        (↑((Finset.range n).filter p) : Set ℕ) by ext m; simp [and_comm],
      Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  have herr : ∀ᶠ n : ℕ in atTop, |(count n : ℝ) / (n : ℝ) - density| ≤ (d : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let r := n % d
    let q := n / d
    have hsplit : q * d + r = n := by simpa [q, r, mul_comm] using Nat.div_add_mod n d
    have hcount : q * count d + count r = count n := (hblocks q r).symm.trans (congrArg count hsplit)
    have hsplit' : (q : ℝ) * (d : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hsplit
    have hcount' : (q : ℝ) * (count d : ℝ) + (count r : ℝ) = (count n : ℝ) := by
      exact_mod_cast hcount
    have hd_mul : (d : ℝ) * density = (count d : ℝ) :=
      mul_div_cancel₀ _ hd'.ne'
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
    have hr : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt n hd).le
    have hcount_r : (count r : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.count_le (p := p)
    have herror : (count n : ℝ) / (n : ℝ) - density =
        ((count r : ℝ) - (r : ℝ) * density) / (n : ℝ) := by
      apply (eq_div_iff hn'.ne').mpr
      calc
        _ = (count n : ℝ) - (n : ℝ) * density := by field_simp
        _ = _ := by rw [← hcount', ← hsplit', add_mul, mul_assoc, hd_mul]; ring
    rw [herror, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hdensity_le (Nat.cast_nonneg r)
      linarith [Nat.cast_nonneg (α := ℝ) (count r)]
    · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hdensity
      linarith
  have ht : Tendsto (fun n : ℕ ↦ (count n : ℝ) / (n : ℝ) - density) atTop (𝓝 0) := by
    have hu := tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    have hl : Tendsto (fun n : ℕ ↦ -((d : ℝ) / n)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hu.neg
    refine hl.squeeze' hu ?_ ?_
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).1
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).2
  simpa [Set.HasDensity, Set.partialDensity, hncard] using ht.add_const density



lemma period (n m M : ℕ) (hm : m ≤ M + 1) :
    Function.Periodic (fun x => x ∈ exactlyOneDivisorIn n m) M.factorial := by
  intro x
  change ({d ∈ Set.Ioo n m | d ∣ x + M.factorial}.ncard = 1) =
    ({d ∈ Set.Ioo n m | d ∣ x}.ncard = 1)
  congr 2
  ext d
  simp only [Set.mem_setOf_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hd, hv⟩
    have hdiv : d ∣ M.factorial := Nat.dvd_factorial (by omega) (by omega)
    exact ⟨hd, (Nat.dvd_add_iff_left hdiv).mpr hv⟩
  · rintro ⟨hd, hv⟩
    have hdiv : d ∣ M.factorial := Nat.dvd_factorial (by omega) (by omega)
    exact ⟨hd, dvd_add hv hdiv⟩

lemma new_subset {n q : ℕ} (hnq : n < q) (hq : 0 < q) :
    exactlyOneDivisorIn n (2*q+1) ⊆ exactlyOneDivisorIn n (2*q) := by
  intro x hx
  change {d ∈ Set.Ioo n (2*q+1) | d ∣ x}.ncard = 1 at hx
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx
  have hnot : ¬ 2*q ∣ x := by
    intro hdiv
    have hqmem : q ∈ {d ∈ Set.Ioo n (2*q+1) | d ∣ x} :=
      ⟨⟨hnq, by omega⟩, dvd_trans (dvd_mul_left q 2) hdiv⟩
    have h2mem : 2*q ∈ {d ∈ Set.Ioo n (2*q+1) | d ∣ x} :=
      ⟨⟨by omega, by omega⟩, hdiv⟩
    rw [ha, Set.mem_singleton_iff] at hqmem h2mem
    omega
  have heq : {d ∈ Set.Ioo n (2*q) | d ∣ x} =
      {d ∈ Set.Ioo n (2*q+1) | d ∣ x} := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨hd, hv⟩; exact ⟨⟨hd.1, by omega⟩, hv⟩
    · rintro ⟨hd, hv⟩
      have hlt : d < 2*q := by
        by_contra h
        have he : d = 2*q := by omega
        exact hnot (he ▸ hv)
      exact ⟨⟨hd.1, hlt⟩, hv⟩
  change {d ∈ Set.Ioo n (2*q) | d ∣ x}.ncard = 1
  rw [heq, ha]
  simp

lemma old_witness {n q : ℕ} (hn : 2 ≤ n) (hnq : n < q) (hq : q.Prime) :
    2*q ∈ exactlyOneDivisorIn n (2*q) := by
  change {d ∈ Set.Ioo n (2*q) | d ∣ 2*q}.ncard = 1
  apply Set.ncard_eq_one.mpr
  refine ⟨q, ?_⟩
  ext d
  simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd, hdiv⟩
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop : d.Coprime q := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hd2 : d ∣ 2 := hcop.dvd_of_dvd_mul_right hdiv
      have := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    obtain ⟨k, hk⟩ := hqd
    have hkpos : 0 < k := by
      by_contra h
      have he : k = 0 := by omega
      rw [he, mul_zero] at hk
      omega
    have hklt : k < 2 := by nlinarith [hq.pos]
    have : k = 1 := by omega
    simp [this] at hk
    exact hk
  · rintro rfl
    exact ⟨⟨hnq, by omega⟩, dvd_mul_left _ 2⟩

lemma not_new_witness {n q : ℕ} (hnq : n < q) (hq : 0 < q) :
    2*q ∉ exactlyOneDivisorIn n (2*q+1) := by
  intro hx
  change {d ∈ Set.Ioo n (2*q+1) | d ∣ 2*q}.ncard = 1 at hx
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx
  have hqmem : q ∈ {d ∈ Set.Ioo n (2*q+1) | d ∣ 2*q} :=
    ⟨⟨hnq, by omega⟩, dvd_mul_left q 2⟩
  have h2mem : 2*q ∈ {d ∈ Set.Ioo n (2*q+1) | d ∣ 2*q} :=
    ⟨⟨by omega, by omega⟩, dvd_refl _⟩
  rw [ha, Set.mem_singleton_iff] at hqmem h2mem
  omega

theorem strict_drop (δ : ℕ → ℕ → ℝ) (hδ : ∀ a b, IsDelta₁ a b (δ a b))
    (n q : ℕ) (hn : 2 ≤ n) (hnq : n < q) (hq : q.Prime) :
    δ n (2*q+1) < δ n (2*q) := by
  classical
  let P := fun x => x ∈ exactlyOneDivisorIn n (2*q)
  let Q := fun x => x ∈ exactlyOneDivisorIn n (2*q+1)
  let M := (2*q).factorial
  have hM : 0 < M := Nat.factorial_pos _
  have hp : {x | P x}.HasDensity ((Nat.count P M : ℝ) / M) :=
    periodic_density hM (period n (2*q) (2*q) (by omega))
  have hq' : {x | Q x}.HasDensity ((Nat.count Q M : ℝ) / M) :=
    periodic_density hM (period n (2*q+1) (2*q) (by omega))
  have hep : δ n (2*q) = (Nat.count P M : ℝ) / M := tendsto_nhds_unique (hδ _ _) hp
  have heq : δ n (2*q+1) = (Nat.count Q M : ℝ) / M := tendsto_nhds_unique (hδ _ _) hq'
  have hss : (Finset.range M).filter Q ⊂ (Finset.range M).filter P := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro x hx
      obtain ⟨hxM, hxQ⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxM, new_subset hnq hq.pos hxQ⟩
    · intro he
      have hx : 2*q ∈ (Finset.range M).filter P := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_factorial_self (by omega)), old_witness hn hnq hq⟩
      rw [← he] at hx
      exact not_new_witness hnq hq.pos (Finset.mem_filter.mp hx).2
  have hcount : Nat.count Q M < Nat.count P M := by
    simpa only [Nat.count_eq_card_filter_range] using Finset.card_lt_card hss
  rw [hep, heq]
  exact div_lt_div_of_pos_right (by exact_mod_cast hcount) (by exact_mod_cast hM)

end Root692

theorem OMA.solution : OMA.R_Erdos692_erdos_692_variants_cambie_local_maxima_R1.H2 :=
  Root692.strict_drop
