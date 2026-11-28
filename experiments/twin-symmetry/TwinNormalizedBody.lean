
namespace TwinSorted
open Finset SimpleGraph

def imageSum {n m : ℕ} (f : Fin n → Fin m) : ℤ := ∑ i, ((f i).val : ℤ)

theorem imageSum_source_swap {n m : ℕ} (f : Fin n → Fin m) (i j : Fin n) :
    imageSum (f ∘ Equiv.swap i j) = imageSum f := by
  simpa only [imageSum, Function.comp_apply] using
    (Equiv.sum_comp (Equiv.swap i j) (fun x => ((f x).val : ℤ)))

theorem target_swap_eq_source {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) (i j : Fin n) :
    Equiv.swap (f i) (f j) ∘ f = f ∘ Equiv.swap i j := by
  funext x
  simp only [Function.comp_apply]
  by_cases hi : x = i
  · subst x; simp
  by_cases hj : x = j
  · subst x; simp
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,
    Equiv.swap_apply_of_ne_of_ne (hf.ne hi) (hf.ne hj)]

theorem imageSum_target_unused {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) (a b : Fin m) (i : Fin n)
    (hi : f i = b) (ha : ∀ x, f x ≠ a) :
    imageSum (Equiv.swap a b ∘ f) = imageSum f + (a.val : ℤ) - b.val := by
  have pointwise (x : Fin n) :
      (((Equiv.swap a b) (f x)).val : ℤ) =
        ((f x).val : ℤ) + if x = i then (a.val : ℤ) - b.val else 0 := by
    by_cases hx : x = i
    · subst x; rw [hi]; simp
    have hb : f x ≠ b := by simpa only [← hi] using hf.ne hx
    rw [Equiv.swap_apply_of_ne_of_ne (ha x) hb]
    simp only [if_neg hx, add_zero]
  unfold imageSum
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl (fun x _ => pointwise x)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem exists_normalized_embedding {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (R : Fin n → Fin n → Prop) (T : Fin m → Fin m → Prop)
    (hsource : ∀ i j, R i j → ∀ u v,
      G.Adj u v → G.Adj (Equiv.swap i j u) (Equiv.swap i j v))
    (htarget : ∀ a b, T a b → ∀ u v,
      H.Adj u v → H.Adj (Equiv.swap a b u) (Equiv.swap a b v))
    (hex : ∃ f : Fin n ↪ Fin m, ∀ u v, G.Adj u v → H.Adj (f u) (f v)) :
    ∃ f : Fin n ↪ Fin m,
      (∀ u v, G.Adj u v → H.Adj (f u) (f v)) ∧
      (∀ i j, R i j → i < j → f i < f j) ∧
      (∀ i j, T (f i) (f j) → i < j → f i < f j) ∧
      (∀ a b, T a b → a < b → b ∈ Set.range f → a ∈ Set.range f) := by
  classical
  let valid (f : Fin n → Fin m) : Prop :=
    Function.Injective f ∧ ∀ u v, G.Adj u v → H.Adj (f u) (f v)
  let S := Finset.univ.filter valid
  have hS : S.Nonempty := by
    obtain ⟨f,hf⟩ := hex
    exact ⟨f, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨f.injective,hf⟩⟩
  obtain ⟨f0,hf0,hmin⟩ := Finset.exists_min_image S imageSum hS
  let M := S.filter fun f => imageSum f = imageSum f0
  have hM : M.Nonempty := ⟨f0, Finset.mem_filter.mpr ⟨hf0,rfl⟩⟩
  obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image M score hM
  have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
  have hvalid : valid f := (Finset.mem_filter.mp hfS).2
  have hfSum : imageSum f = imageSum f0 := (Finset.mem_filter.mp hf).2
  have minimal (g : Fin n → Fin m) (hg : valid g) : imageSum f ≤ imageSum g := by
    rw [hfSum]
    exact hmin g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
  have maximal (g : Fin n → Fin m) (hg : valid g)
      (heq : imageSum g = imageSum f) : score g ≤ score f := by
    apply hmax g
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩,heq.trans hfSum⟩
  have ordered (i j : Fin n) (hlt : i < j)
      (hg : valid (f ∘ Equiv.swap i j)) : f i < f j := by
    by_contra hnlt
    have hne : i ≠ j := ne_of_lt hlt
    have hfi : f j < f i := lt_of_le_of_ne (le_of_not_gt hnlt) (Ne.symm (hvalid.1.ne hne))
    have hle := maximal (f ∘ Equiv.swap i j) hg (imageSum_source_swap f i j)
    have hiZ : (i.val : ℤ) < j.val := by exact_mod_cast hlt
    have hfZ : ((f j).val : ℤ) < (f i).val := by exact_mod_cast hfi
    have hp : 0 < ((j.val : ℤ) - i.val) * ((f i).val - (f j).val) :=
      mul_pos (sub_pos.mpr hiZ) (sub_pos.mpr hfZ)
    have he := score_swap f i j hne
    omega
  refine ⟨⟨f,hvalid.1⟩,hvalid.2,?_,?_,?_⟩
  · intro i j hij hlt
    apply ordered i j hlt
    refine ⟨hvalid.1.comp (Equiv.swap i j).injective, ?_⟩
    intro u v huv
    exact hvalid.2 _ _ (hsource i j hij u v huv)
  · intro i j hij hlt
    apply ordered i j hlt
    rw [← target_swap_eq_source f hvalid.1 i j]
    refine ⟨(Equiv.swap (f i) (f j)).injective.comp hvalid.1, ?_⟩
    intro u v huv
    exact htarget (f i) (f j) hij _ _ (hvalid.2 u v huv)
  · intro a b hab hlt hb
    obtain ⟨i,hi⟩ := hb
    by_contra ha
    have hnone : ∀ x, f x ≠ a := by
      intro x hx
      exact ha ⟨x,hx⟩
    let g : Fin n → Fin m := Equiv.swap a b ∘ f
    have hg : valid g := by
      refine ⟨(Equiv.swap a b).injective.comp hvalid.1, ?_⟩
      intro u v huv
      exact htarget a b hab _ _ (hvalid.2 u v huv)
    have hm := minimal g hg
    have he := imageSum_target_unused f hvalid.1 a b i hi hnone
    have hz : (a.val : ℤ) < b.val := by exact_mod_cast hlt
    change imageSum f ≤ imageSum (Equiv.swap a b ∘ f) at hm
    omega

#print axioms imageSum_source_swap
#print axioms imageSum_target_unused
#print axioms exists_normalized_embedding
end TwinSorted
