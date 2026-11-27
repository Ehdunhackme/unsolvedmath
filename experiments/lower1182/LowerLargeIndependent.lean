import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Lean.Elab.Tactic.Omega

noncomputable section
namespace Problem14.LowerLargeIndependent
open SimpleGraph Finset

variable {A B V : Type*} [Fintype A] [Fintype B]

/-- A bijection can place a designated subset inside any sufficiently large subset. -/
theorem equiv_maps_predicate (P : A → Prop) (Q : B → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hc : Fintype.card A = Fintype.card B)
    (hpq : Fintype.card {a // P a} ≤ Fintype.card {b // Q b}) :
    ∃ e : A ≃ B, ∀ a, P a → Q (e a) := by
  classical
  let e : A ≃ B := Fintype.equivOfCardEq hc
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hpq
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair
    (fun a : {a // P a} => e a.val) (fun a => (g a).val)
    (e.injective.comp Subtype.val_injective) (Subtype.val_injective.comp g.injective)
  refine ⟨e.trans p, fun a ha => ?_⟩
  change Q (p (e a))
  rw [hp ⟨a, ha⟩]
  exact (g ⟨a, ha⟩).property

variable [DecidableEq V]

lemma card_predicate_on_finset (I : Finset V) (P : V → Prop) [DecidablePred P] :
    Fintype.card {v : I // P v.val} = (I.filter P).card := by
  let e : {v : I // P v.val} ≃ (I.filter P) :=
    { toFun := fun v => ⟨v.val.val, by simpa using And.intro v.val.property v.property⟩
      invFun := fun v => ⟨⟨v.val, (Finset.mem_filter.mp v.property).1⟩,
        (Finset.mem_filter.mp v.property).2⟩
      left_inv := by intro v; rfl
      right_inv := by intro v; rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- Place one new vertex at the center and put all its neighbors at permitted leaves. -/
theorem place_star {n : ℕ} (C : SimpleGraph V) (I : Finset V)
    (hc : I.card = n - 1) (hI : C.IsIndepSet I)
    (v : V) (hv : v ∉ I) (c : Fin n) (L : Finset (Fin n)) (hLc : c ∉ L)
    [DecidableRel C.Adj]
    (hdeg : (I.filter (C.Adj v)).card ≤ L.card) :
    ∃ f : Fin n ↪ V, ∀ i j, C.Adj (f i) (f j) →
      (i = c ∧ j ∈ L) ∨ (j = c ∧ i ∈ L) := by
  classical
  let W := {i : Fin n // i ≠ c}
  have hw : Fintype.card W = n - 1 := by
    simp [W, Fintype.card_subtype_compl]
  have hLcard : Fintype.card {i : W // i.val ∈ L} = L.card := by
    let e : {i : W // i.val ∈ L} ≃ L :=
      { toFun := fun i => ⟨i.val.val, i.property⟩
        invFun := fun i => ⟨⟨i.val, fun hi => hLc (hi ▸ i.property)⟩, i.property⟩
        left_inv := by intro i; rfl
        right_inv := by intro i; rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  obtain ⟨e, he⟩ := equiv_maps_predicate (fun i : I => C.Adj v i.val)
    (fun i : W => i.val ∈ L)
    (by simpa only [Fintype.card_coe, hw] using hc)
    (by simpa only [card_predicate_on_finset, hLcard] using hdeg)
  let f : Fin n → V := fun i => if hi : i = c then v else (e.symm ⟨i, hi⟩).val
  have fi : Function.Injective f := by
    intro i j hij
    by_cases hi : i = c
    · by_cases hj : j = c
      · exact hi.trans hj.symm
      · have hmem := (e.symm ⟨j, hj⟩).property
        have hvj : v = (e.symm ⟨j, hj⟩).val := by simpa [f, hi, hj] using hij
        exact (hv (hvj.symm ▸ hmem)).elim
    · by_cases hj : j = c
      · have hmem := (e.symm ⟨i, hi⟩).property
        have hiv : (e.symm ⟨i, hi⟩).val = v := by simpa [f, hi, hj] using hij
        exact (hv (hiv ▸ hmem)).elim
      · have heq : e.symm ⟨i, hi⟩ = e.symm ⟨j, hj⟩ :=
          Subtype.ext (by simpa [f, hi, hj] using hij)
        exact congrArg Subtype.val (e.symm.injective heq)
  refine ⟨⟨f, fi⟩, fun i j hij => ?_⟩
  change C.Adj (f i) (f j) at hij
  by_cases hi : i = c
  · by_cases hj : j = c
    · have : False := by simpa [f, hi, hj] using hij
      exact this.elim
    · have hd : C.Adj v (e.symm ⟨j, hj⟩).val := by simpa [f, hi, hj] using hij
      exact Or.inl ⟨hi, by simpa using he (e.symm ⟨j, hj⟩) hd⟩
  · by_cases hj : j = c
    · have hd : C.Adj v (e.symm ⟨i, hi⟩).val := by simpa [f, hi, hj] using hij.symm
      exact Or.inr ⟨hj, by simpa using he (e.symm ⟨i, hi⟩) hd⟩
    · have hne : (e.symm ⟨i, hi⟩).val ≠ (e.symm ⟨j, hj⟩).val := by
        simpa [f, hi, hj] using hij.ne
      exact (hI (e.symm ⟨i, hi⟩).property (e.symm ⟨j, hj⟩).property hne
        (by simpa [f, hi, hj] using hij)).elim

/-- Two more-than-half-sized neighborhoods in a fixed set must meet. -/
theorem outside_independent_of_large_neighbors (C : SimpleGraph V)
    [Fintype V] [DecidableRel C.Adj] (ht : C.CliqueFree 3)
    (I : Finset V) (d : ℕ) (hsmall : I.card < 2 * d)
    (hdeg : ∀ v ∉ I, d ≤ (I.filter (C.Adj v)).card) :
    C.IsIndepSet (↑(Iᶜ) : Set V) := by
  intro x hx y hy hxy hadj
  have hxI : x ∉ I := by simpa using hx
  have hyI : y ∉ I := by simpa using hy
  let X := I.filter (C.Adj x)
  let Y := I.filter (C.Adj y)
  have hu : (X ∪ Y).card ≤ I.card := Finset.card_le_card (by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_filter.mp hz).1
    · exact (Finset.mem_filter.mp hz).1)
  have hxcard := hdeg x hxI
  have hycard := hdeg y hyI
  have hc := Finset.card_union_add_card_inter X Y
  have hi : 0 < (X ∩ Y).card := by dsimp [X, Y] at *; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hi
  have hzx := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
  have hzy := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
  exact ht {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj, hzx, hzy⟩)

/-- For n≤8, an independent (n−1)-set supplies a star placement or an independent n-set. -/
theorem large_independent_embedding {n : ℕ} (hn : 1 ≤ n) (hn8 : n ≤ 8)
    (C : SimpleGraph (Fin (2*n-1))) (ht : C.CliqueFree 3)
    (I : Finset (Fin (2*n-1))) (hc : I.card = n-1) (hI : C.IsIndepSet I)
    (c : Fin n) (L : Finset (Fin n)) (hLc : c ∉ L) (hL : 3 ≤ L.card) :
    ∃ f : Fin n ↪ Fin (2*n-1), ∀ i j, C.Adj (f i) (f j) →
      (i = c ∧ j ∈ L) ∨ (j = c ∧ i ∈ L) := by
  classical
  by_cases hex : ∃ v, v ∉ I ∧ (I.filter (C.Adj v)).card ≤ 3
  · obtain ⟨v, hv, hd⟩ := hex
    exact place_star C I hc hI v hv c L hLc (hd.trans hL)
  · have hdeg : ∀ v ∉ I, 4 ≤ (I.filter (C.Adj v)).card := by
      intro v hv
      have hnot : ¬ (I.filter (C.Adj v)).card ≤ 3 := fun hd => hex ⟨v, hv, hd⟩
      omega
    have hJ := outside_independent_of_large_neighbors C ht I 4 (by omega) hdeg
    have hcard : n ≤ (Iᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin, hc]
      omega
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin n) (s := Iᶜ) (by simpa only [Fintype.card_fin] using hcard)
    refine ⟨f, fun i j hij => ?_⟩
    exact (hJ (hf ⟨i, rfl⟩) (hf ⟨j, rfl⟩) hij.ne hij).elim

def starCenter : (t : Fin 2) → Fin (t.val + 7) := fun t =>
  ⟨if t.val = 0 then 3 else 5, by split <;> omega⟩

def starLeaves : (t : Fin 2) → Finset (Fin (t.val + 7)) := fun t =>
  if h : t.val = 0 then {⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩}
  else {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩}

def targetMask : Fin 2 → ℕ := ![8757838336,36169948434793600]

theorem star_mask_facts : ∀ t : Fin 2,
    starCenter t ∉ starLeaves t ∧ 3 ≤ (starLeaves t).card ∧
    ∀ i j : Fin (t.val+7), i < j →
      ((i = starCenter t ∧ j ∈ starLeaves t) ∨
       (j = starCenter t ∧ i ∈ starLeaves t)) →
      (targetMask t).testBit (i.val*(t.val+7)+j.val) = true := by
  decide +kernel

/-- The exact order-seven/order-eight mask conclusion, assuming a large independent set. -/
theorem exact_large_independent (t : Fin 2)
    (C : SimpleGraph (Fin (2*(t.val+7)-1))) (ht : C.CliqueFree 3)
    (I : Finset (Fin (2*(t.val+7)-1))) (hc : I.card = t.val+6)
    (hI : C.IsIndepSet I) :
    ∃ f : Fin (t.val+7) ↪ Fin (2*(t.val+7)-1), ∀ i j, i < j →
      (targetMask t).testBit (i.val*(t.val+7)+j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  obtain ⟨hcL, hLc, hmask⟩ := star_mask_facts t
  obtain ⟨f, hf⟩ := large_independent_embedding (by omega) (by omega) C ht I
    (by omega) hI (starCenter t) (starLeaves t) hcL hLc
  refine ⟨f, fun i j hij hfalse hadj => ?_⟩
  have htrue := hmask i j hij (hf i j hadj)
  rw [hfalse] at htrue
  contradiction

#print axioms exact_large_independent
end Problem14.LowerLargeIndependent
