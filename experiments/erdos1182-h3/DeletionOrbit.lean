import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End

/-! Generic coverage and transport for deletion-set orbit certificates.

The acting monoid is kept separate from the edge type: it can be the group
of color-preserving vertex permutations, with `act` its induced action on
unordered edges. Thus a certificate never needs arbitrary edge permutations.
No concrete finite enumeration is asserted in this file.
-/
namespace DeletionOrbit

variable {Edge : Type*} [DecidableEq Edge]
variable {G : Type*} [Monoid G]

def move (act : G →* Equiv.Perm Edge) (g : G) (s : Finset Edge) : Finset Edge :=
  s.map (act g).toEmbedding

omit [DecidableEq Edge] in
@[simp] theorem move_one (act : G →* Equiv.Perm Edge) (s : Finset Edge) :
    move act 1 s = s := by
  simp only [move, map_one]
  exact Finset.map_refl

omit [DecidableEq Edge] in
theorem move_mul (act : G →* Equiv.Perm Edge) (g h : G) (s : Finset Edge) :
    move act (g * h) s = move act g (move act h s) := by
  simp only [move, map_mul, Finset.map_map]
  rfl

@[simp] theorem move_insert (act : G →* Equiv.Perm Edge) (g : G)
    (e : Edge) (s : Finset Edge) :
    move act g (insert e s) = insert (act g e) (move act g s) := by
  simp [move]

omit [DecidableEq Edge] in
theorem move_subset (act : G →* Equiv.Perm Edge) (g : G)
    {s t : Finset Edge} (h : s ⊆ t) : move act g s ⊆ move act g t :=
  Finset.map_subset_map.mpr h

theorem move_sdiff (act : G →* Equiv.Perm Edge) (g : G) (s t : Finset Edge) :
    move act g (s \ t) = move act g s \ move act g t :=
  Finset.map_sdiff s t

/-- It is enough to check one new edge from each orbit of the stabilizer of
the current deletion set. For twin pruning, the first witness can be a
composition of swaps of twins and need not be stored in the certificate. -/
theorem extension_via_stabilizer (act : G →* Equiv.Perm Edge)
    (E r choices : Finset Edge) (Next : Finset Edge → Prop)
    (choose : ∀ e, e ∈ E → e ∉ r →
      ∃ e' ∈ choices, ∃ g, move act g r = r ∧ act g e = e')
    (checked : ∀ e' ∈ choices, ∃ h, Next (move act h (insert e' r))) :
    ∀ e, e ∈ E → e ∉ r → ∃ g, Next (move act g (insert e r)) := by
  intro e he hn
  obtain ⟨e', hc, g, hfix, heq⟩ := choose e he hn
  obtain ⟨h, hh⟩ := checked e' hc
  refine ⟨h * g, ?_⟩
  rw [move_mul, move_insert, hfix, heq]
  exact hh

/-- A certified extension step for every representative covers every deletion
set up to `K` edges. `Rep k s` can mean membership in an explicit finite layer.
The extension certificate only has to provide an admissible symmetry and
membership of its image in the next representative layer. -/
theorem coverage_up_to (act : G →* Equiv.Perm Edge) (E : Finset Edge)
    (Rep : ℕ → Finset Edge → Prop) (K : ℕ)
    (preserves : ∀ g, move act g E = E)
    (base : Rep 0 ∅)
    (step : ∀ k, k < K → ∀ r, Rep k r → r ⊆ E →
      ∀ e, e ∈ E → e ∉ r → ∃ g, Rep (k + 1) (move act g (insert e r))) :
    ∀ d : Finset Edge, d ⊆ E → d.card ≤ K →
      ∃ g, Rep d.card (move act g d) := by
  intro d
  induction d using Finset.induction_on with
  | empty =>
      intro _ _
      exact ⟨1, by simpa using base⟩
  | @insert e s he ih =>
      intro hd hcard
      have hs : s ⊆ E := fun x hx => hd (Finset.mem_insert_of_mem hx)
      have heE : e ∈ E := hd (Finset.mem_insert_self e s)
      have hk : s.card < K := Nat.lt_of_succ_le (by
        simpa only [Finset.card_insert_of_notMem he] using hcard)
      obtain ⟨g, hg⟩ := ih hs (Nat.le_of_lt hk)
      have hr : move act g s ⊆ E := by
        simpa only [preserves g] using move_subset act g hs
      have hge : act g e ∈ E := by
        have hm : act g e ∈ move act g E := by simpa [move] using heE
        simpa only [preserves g] using hm
      have hgn : act g e ∉ move act g s := by simpa [move] using he
      obtain ⟨h, hh⟩ := step s.card hk (move act g s) hg hr (act g e) hge hgn
      refine ⟨h * g, ?_⟩
      simpa only [Finset.card_insert_of_notMem he, move_mul, move_insert,
        map_mul, Equiv.Perm.mul_apply] using hh

/-- If a property of the remaining graph transports back along the admissible
symmetries, checking the representatives proves it for every deletion set of
the requested cardinality. The base edge set is preserved explicitly. -/
theorem property_of_representatives (act : G →* Equiv.Perm Edge)
    (E : Finset Edge) (Rep : ℕ → Finset Edge → Prop) (K k : ℕ)
    (preserves : ∀ g, move act g E = E)
    (base : Rep 0 ∅)
    (step : ∀ j, j < K → ∀ r, Rep j r → r ⊆ E →
      ∀ e, e ∈ E → e ∉ r → ∃ g, Rep (j + 1) (move act g (insert e r)))
    (P : Finset Edge → Prop)
    (transport : ∀ g s, P (move act g s) → P s)
    (checked : ∀ r, Rep k r → P (E \ r))
    (hk : k ≤ K) :
    ∀ d : Finset Edge, d ⊆ E → d.card = k → P (E \ d) := by
  intro d hd hcard
  obtain ⟨g, hg⟩ := coverage_up_to act E Rep K preserves base step d hd
    (by simpa only [hcard] using hk)
  apply transport g (E \ d)
  rw [move_sdiff, preserves]
  apply checked
  simpa only [hcard] using hg

#print axioms coverage_up_to
#print axioms property_of_representatives
#print axioms extension_via_stabilizer

end DeletionOrbit
