import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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

theorem exists_ordered_embedding {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (R : Fin n → Fin n → Prop)
    (hswap : ∀ i j, R i j → ∀ u v,
      G.Adj u v → G.Adj (Equiv.swap i j u) (Equiv.swap i j v))
    (hex : ∃ f : Fin n ↪ Fin m, ∀ u v, G.Adj u v → H.Adj (f u) (f v)) :
    ∃ f : Fin n ↪ Fin m,
      (∀ u v, G.Adj u v → H.Adj (f u) (f v)) ∧
      ∀ i j, R i j → i < j → f i < f j := by
  classical
  let valid (f : Fin n → Fin m) : Prop :=
    Function.Injective f ∧ ∀ u v, G.Adj u v → H.Adj (f u) (f v)
  let S := Finset.univ.filter valid
  have hS : S.Nonempty := by
    obtain ⟨f,hf⟩ := hex
    exact ⟨f, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨f.injective,hf⟩⟩
  obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image S score hS
  have hvalid : valid f := (Finset.mem_filter.mp hf).2
  refine ⟨⟨f,hvalid.1⟩, hvalid.2, ?_⟩
  intro i j hij hlt
  change f i < f j
  by_contra hnlt
  have hne : i ≠ j := ne_of_lt hlt
  have hfi : f j < f i := lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm (hvalid.1.ne hne))
  let g : Fin n → Fin m := f ∘ Equiv.swap i j
  have hg : g ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hvalid.1.comp (Equiv.swap i j).injective, ?_⟩
    intro u v huv
    exact hvalid.2 _ _ (hswap i j hij u v huv)
  have hle := hmax g hg
  have hiZ : (i.val : ℤ) < j.val := by exact_mod_cast hlt
  have hfZ : ((f j).val : ℤ) < (f i).val := by exact_mod_cast hfi
  have hp : 0 < ((j.val : ℤ) - i.val) * ((f i).val - (f j).val) :=
    mul_pos (sub_pos.mpr hiZ) (sub_pos.mpr hfZ)
  have he := score_swap f i j hne
  change score (f ∘ Equiv.swap i j) ≤ score f at hle
  omega

#print axioms score_swap
#print axioms exists_ordered_embedding
end TwinSorted
