namespace EmbeddingDFS

def coveredBranch (source target : Nat → Nat) (m fuel v dom : Nat)
    (rest : List (Nat × Nat)) (known : List (List (Nat × Nat))) (w : Nat) : Bool :=
  known.contains (propagate source target m v w rest) ||
    !(branch source target m fuel v dom rest w)

theorem bitSearch_false_of_known_children (source target : Nat → Nat)
    (m fuel v dom : Nat) (rest : List (Nat × Nat))
    (known : List (List (Nat × Nat)))
    (hknown : ∀ s ∈ known, bitSearch source target m fuel s = false)
    (hcovered : (List.range m).all (coveredBranch source target m fuel v dom rest known) = true) :
    bitSearch source target m (fuel+1) ((v,dom)::rest) = false := by
  apply bitSearch_false_of_branches
  intro w hw
  have hc := (List.all_eq_true.mp hcovered) w hw
  simp only [coveredBranch, Bool.or_eq_true, Bool.not_eq_true'] at hc
  rcases hc with hk | hb
  · apply branch_false_of_child
    exact hknown _ (by simpa using hk)
  · exact hb

#print axioms bitSearch_false_of_known_children

theorem bitSearch_false_of_certified_children (source target : Nat → Nat)
    (m fuel v dom : Nat) (rest : List (Nat × Nat))
    (known : List {s : List (Nat × Nat) // bitSearch source target m fuel s = false})
    (hcovered : (List.range m).all
      (coveredBranch source target m fuel v dom rest (known.map Subtype.val)) = true) :
    bitSearch source target m (fuel+1) ((v,dom)::rest) = false := by
  apply bitSearch_false_of_known_children source target m fuel v dom rest
    (known.map Subtype.val) _ hcovered
  intro s hs
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hs
  subst s
  exact a.property

#print axioms bitSearch_false_of_certified_children

end EmbeddingDFS
