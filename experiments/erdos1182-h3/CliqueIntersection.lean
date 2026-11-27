import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Two-clique intersection obstructions to injective graph homomorphisms.
For a triangle-free host C, instantiate the target graph below with Cᶜ.
The source and target cliques are finite sets, so injectivity preserves
their cardinalities, distinctness, and intersection cardinalities exactly.
-/
namespace CliqueIntersection

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every bound on intersections of distinct target k-cliques also holds for
source k-cliques under an injective adjacency-preserving map. -/
theorem intersection_bound (f : V ↪ W)
    (hom : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (k b : ℕ)
    (bound : ∀ a c : Finset W, H.IsNClique k a → H.IsNClique k c →
      a ≠ c → (a ∩ c).card ≤ b)
    {s t : Finset V} (hs : G.IsNClique k s) (ht : G.IsNClique k t)
    (hne : s ≠ t) : (s ∩ t).card ≤ b := by
  have hmap : G.map f ≤ H := by
    rw [SimpleGraph.map_le_iff_le_comap]
    exact hom
  have hs' : H.IsNClique k (s.map f) := SimpleGraph.IsNClique.mono hmap hs.map
  have ht' : H.IsNClique k (t.map f) := SimpleGraph.IsNClique.mono hmap ht.map
  have hne' : s.map f ≠ t.map f := fun he => hne (Finset.map_injective f he)
  have hb := bound (s.map f) (t.map f) hs' ht' hne'
  simpa only [← Finset.map_inter, Finset.card_map] using hb

/-- A single pair of overlapping cliques can certify nonembedding, avoiding
an exhaustive search over vertex placements. -/
theorem no_embedding_of_clique_pair (k b : ℕ)
    (bound : ∀ a c : Finset W, H.IsNClique k a → H.IsNClique k c →
      a ≠ c → (a ∩ c).card ≤ b)
    {s t : Finset V} (hs : G.IsNClique k s) (ht : G.IsNClique k t)
    (hne : s ≠ t) (large : b < (s ∩ t).card) :
    ¬ ∃ f : V ↪ W, ∀ u v, G.Adj u v → H.Adj (f u) (f v) := by
  rintro ⟨f, hf⟩
  exact (Nat.not_lt_of_ge (intersection_bound f hf k b bound hs ht hne)) large

/-- The numerical obstruction used in the order-12 pilot: two distinct K7s
intersecting in at least four vertices cannot map into a graph whose
distinct K7s intersect in at most three vertices. -/
theorem no_embedding_two_seven_cliques
    (bound : ∀ a c : Finset W, H.IsNClique 7 a → H.IsNClique 7 c →
      a ≠ c → (a ∩ c).card ≤ 3)
    {s t : Finset V} (hs : G.IsNClique 7 s) (ht : G.IsNClique 7 t)
    (hne : s ≠ t) (large : 4 ≤ (s ∩ t).card) :
    ¬ ∃ f : V ↪ W, ∀ u v, G.Adj u v → H.Adj (f u) (f v) :=
  no_embedding_of_clique_pair 7 3 bound hs ht hne
    (lt_of_lt_of_le (by decide : 3 < 4) large)

/-- Finite host data need only give a covering list of all k-cliques and
check the intersection bound on distinct members of that list. -/
theorem bound_of_covering_family (k b : ℕ) (cliques : Finset (Finset W))
    (cover : ∀ a, H.IsNClique k a → a ∈ cliques)
    (checked : ∀ a ∈ cliques, ∀ c ∈ cliques, a ≠ c → (a ∩ c).card ≤ b) :
    ∀ a c : Finset W, H.IsNClique k a → H.IsNClique k c →
      a ≠ c → (a ∩ c).card ≤ b := by
  intro a c ha hc hne
  exact checked a (cover a ha) c (cover c hc) hne

#print axioms intersection_bound
#print axioms no_embedding_of_clique_pair
#print axioms no_embedding_two_seven_cliques
#print axioms bound_of_covering_family

end CliqueIntersection
