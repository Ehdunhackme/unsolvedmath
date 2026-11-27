

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Sort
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


/-! A bare-list certificate interface for edge-deletion orbit coverage.
The decoder, target lookup and witness selector are deliberately arbitrary:
only their checked outputs matter. No concrete enumeration is asserted. -/
namespace ListEncodedOrbit

variable {Edge : Type*} [DecidableEq Edge]

/-- Interpret a short list of edge indices. Repetitions are harmless. -/
def represented (edge : Nat → Edge) (xs : List Nat) : Finset Edge :=
  (xs.map edge).toFinset

@[simp] theorem mem_represented (edge : Nat → Edge) (xs : List Nat) (e : Edge) :
    e ∈ represented edge xs ↔ ∃ i ∈ xs, edge i = e := by
  simp [represented]

@[simp] theorem represented_nil (edge : Nat → Edge) : represented edge [] = ∅ := by
  simp [represented]

@[simp] theorem represented_cons (edge : Nat → Edge) (i : Nat) (xs : List Nat) :
    represented edge (i :: xs) = insert (edge i) (represented edge xs) := by
  simp [represented]

/-- Equality of small sets without sorting or a proof-bearing finite set. -/
def sameSet (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

theorem sameSet_sound {xs ys : List Nat} (h : sameSet xs ys = true) :
    ∀ i, i ∈ xs ↔ i ∈ ys := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true] at h
  intro i
  constructor
  · intro hi
    simpa using h.1 i hi
  · intro hi
    simpa using h.2 i hi

theorem represented_eq_of_sameSet (edge : Nat → Edge) {xs ys : List Nat}
    (h : sameSet xs ys = true) : represented edge xs = represented edge ys := by
  ext e
  simp only [mem_represented]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, (sameSet_sound h i).mp hi, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, (sameSet_sound h i).mpr hi, he⟩

def valid (m : Nat) (xs : List Nat) : Bool := xs.all (fun i => decide (i < m))

theorem valid_iff (m : Nat) (xs : List Nat) :
    valid m xs = true ↔ ∀ i ∈ xs, i < m := by
  simp [valid, List.all_eq_true]

theorem represented_map (edge : Nat → Edge) (p : Equiv.Perm Edge)
    (a : Nat → Nat) (xs : List Nat)
    (h : ∀ i ∈ xs, edge (a i) = p (edge i)) :
    represented edge (xs.map a) = (represented edge xs).map p.toEmbedding := by
  ext e
  simp only [mem_represented, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, ⟨i, hi, rfl⟩, he⟩
    exact ⟨edge i, ⟨i, hi, rfl⟩, (h i hi).symm.trans he⟩
  · rintro ⟨x, ⟨i, hi, rfl⟩, he⟩
    exact ⟨a i, ⟨i, hi, rfl⟩, (h i hi).trans he⟩

/-- Generators act in list order: the head acts first. -/
def runWord (actions : Nat → Nat → Nat) : List Nat → List Nat → List Nat
  | [], xs => xs
  | g :: gs, xs => runWord actions gs (xs.map (actions g))

variable {G : Type*} [Monoid G]

def wordValue (generators : Nat → G) : List Nat → G
  | [] => 1
  | g :: gs => wordValue generators gs * generators g

/-- The semantic part is separate from the numerical checker. -/
theorem runWord_sound (act : G →* Equiv.Perm Edge) (edge : Nat → Edge)
    (generators : Nat → G) (actions : Nat → Nat → Nat) (m c : Nat)
    (action_sound : ∀ g, g < c → ∀ i, i < m →
      edge (actions g i) = act (generators g) (edge i))
    (action_closed : ∀ g, g < c → ∀ i, i < m → actions g i < m)
    (word xs : List Nat) (hw : valid c word = true) (hx : valid m xs = true) :
    represented edge (runWord actions word xs) =
      (represented edge xs).map (act (wordValue generators word)).toEmbedding := by
  induction word generalizing xs with
  | nil =>
      simp only [runWord, wordValue, map_one]
      exact Finset.map_refl.symm
  | cons g gs ih =>
    have hg : g < c := (valid_iff c (g :: gs)).mp hw g (by simp)
    have hgs : valid c gs = true := (valid_iff c gs).mpr (by
      intro i hi
      exact (valid_iff c (g :: gs)).mp hw i (by simp [hi]))
    have hnext : valid m (xs.map (actions g)) = true := (valid_iff _ _).mpr (by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      exact action_closed g hg i ((valid_iff _ _).mp hx i hi))
    rw [runWord, ih _ hgs hnext]
    rw [represented_map edge (act (generators g)) (actions g) xs (by
      intro i hi
      exact action_sound g hg i ((valid_iff _ _).mp hx i hi))]
    simp only [wordValue, map_mul, Finset.map_map]
    rfl

/-- Each lookup returns a generator word and an index of the next layer. -/
def checkParent (m c : Nat) (actions : Nat → Nat → Nat)
    (parent : List Nat) (nextCount : Nat) (next : Nat → List Nat)
    (witness : Nat → List Nat × Nat) : Bool :=
  valid m parent && (List.range m).all (fun i =>
    parent.contains i ||
      let w := witness i
      valid c w.1 && decide (w.2 < nextCount) &&
        sameSet (runWord actions w.1 (i :: parent)) (next w.2))

theorem checkParent_sound (act : G →* Equiv.Perm Edge) (edge : Nat → Edge)
    (generators : Nat → G) (actions : Nat → Nat → Nat) (m c : Nat)
    (action_sound : ∀ g, g < c → ∀ i, i < m →
      edge (actions g i) = act (generators g) (edge i))
    (action_closed : ∀ g, g < c → ∀ i, i < m → actions g i < m)
    (parent : List Nat) (nextCount : Nat) (next : Nat → List Nat)
    (witness : Nat → List Nat × Nat)
    (hc : checkParent m c actions parent nextCount next witness = true) :
    ∀ i, i < m → edge i ∉ represented edge parent →
      ∃ g j, j < nextCount ∧
        represented edge (next j) =
          (insert (edge i) (represented edge parent)).map (act g).toEmbedding := by
  simp only [checkParent, Bool.and_eq_true, List.all_eq_true] at hc
  intro i hi hn
  have hni : i ∉ parent := by
    intro h
    exact hn (mem_represented edge parent (edge i) |>.mpr ⟨i, h, rfl⟩)
  have step := hc.2 i (List.mem_range.mpr hi)
  simp [hni, Bool.and_eq_true] at step
  refine ⟨wordValue generators (witness i).1, (witness i).2, step.1.2, ?_⟩
  rw [← represented_cons]
  rw [← runWord_sound act edge generators actions m c action_sound action_closed
    (witness i).1 (i :: parent) step.1.1 ((valid_iff _ _).mpr (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact (valid_iff _ _).mp hc.1 j hj))]
  exact (represented_eq_of_sameSet edge step.2).symm

#print axioms runWord_sound
#print axioms checkParent_sound
end ListEncodedOrbit



namespace ListEncodedOrbit
variable {Edge : Type*} [DecidableEq Edge] {G : Type*} [Monoid G]

/-- A layer is accessed lazily so packed blocks need not be expanded globally. -/
def checkLayer (m c : Nat) (actions : Nat → Nat → Nat)
    (count : Nat → Nat) (layer : Nat → Nat → List Nat)
    (witness : Nat → Nat → Nat → List Nat × Nat) (k : Nat) : Bool :=
  (List.range (count k)).all fun r =>
    checkParent m c actions (layer k r) (count (k+1)) (layer (k+1)) (witness k r)

def checkCoverage (m c K : Nat) (actions : Nat → Nat → Nat)
    (count : Nat → Nat) (layer : Nat → Nat → List Nat)
    (witness : Nat → Nat → Nat → List Nat × Nat) : Bool :=
  decide (0 < count 0) && sameSet (layer 0 0) [] &&
    (List.range K).all (checkLayer m c actions count layer witness)

/-- Packed target lookup is trusted only after the resulting list is checked.
No statement about sorting, ranking or unranking is assumed here. -/
theorem checked_coverage (act : G →* Equiv.Perm Edge) (edge : Nat → Edge)
    (generators : Nat → G) (actions : Nat → Nat → Nat) (m c K : Nat)
    (action_sound : ∀ g, g < c → ∀ i, i < m →
      edge (actions g i) = act (generators g) (edge i))
    (action_closed : ∀ g, g < c → ∀ i, i < m → actions g i < m)
    (preserves : ∀ g, DeletionOrbit.move act g (represented edge (List.range m)) =
      represented edge (List.range m))
    (count : Nat → Nat) (layer : Nat → Nat → List Nat)
    (witness : Nat → Nat → Nat → List Nat × Nat)
    (hc : checkCoverage m c K actions count layer witness = true) :
    ∀ d : Finset Edge, d ⊆ represented edge (List.range m) → d.card ≤ K →
      ∃ g j, j < count d.card ∧
        represented edge (layer d.card j) = DeletionOrbit.move act g d := by
  simp only [checkCoverage, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hc
  let Rep : Nat → Finset Edge → Prop :=
    fun k s => ∃ j, j < count k ∧ represented edge (layer k j) = s
  have hb : Rep 0 ∅ := ⟨0, hc.1.1,
    (represented_eq_of_sameSet edge hc.1.2).trans (represented_nil edge)⟩
  have hs : ∀ k, k < K → ∀ r, Rep k r →
      r ⊆ represented edge (List.range m) →
      ∀ e, e ∈ represented edge (List.range m) → e ∉ r →
      ∃ g, Rep (k+1) (DeletionOrbit.move act g (insert e r)) := by
    intro k hk r hr _ e he hn
    obtain ⟨j, hj, rfl⟩ := hr
    obtain ⟨i, hi, rfl⟩ := (mem_represented edge (List.range m) e).mp he
    have hL := hc.2 k (List.mem_range.mpr hk)
    have hP := List.all_eq_true.mp hL j (List.mem_range.mpr hj)
    obtain ⟨g, t, ht, hm⟩ := checkParent_sound act edge generators actions m c
      action_sound action_closed (layer k j) (count (k+1)) (layer (k+1))
      (witness k j) hP i (List.mem_range.mp hi) hn
    exact ⟨g, t, ht, hm⟩
  intro d hd hk
  exact DeletionOrbit.coverage_up_to act (represented edge (List.range m)) Rep K
    preserves hb hs d hd hk

#print axioms checked_coverage
end ListEncodedOrbit


namespace PackedOrbitDecoder

/-- Small binomial values used only for decoding and lookup.
Their mathematical meaning is not a soundness assumption. -/
def chooseSmall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => chooseSmall n k * (n-k) / (k+1)

def unrankAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | _, 0, _ => []
  | upper+1, k+1, rank =>
      let b := chooseSmall upper (k+1)
      if b ≤ rank then upper :: unrankAux upper k (rank-b)
      else unrankAux upper (k+1) rank

def insertSorted (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: xs => if i ≤ j then i :: j :: xs else j :: insertSorted i xs

def sortIndices : List Nat → List Nat
  | [] => []
  | i :: xs => insertSorted i (sortIndices xs)

def rankSet (xs : List Nat) : Nat :=
  ((sortIndices xs).zipIdx).foldl (fun acc p => acc + chooseSmall p.1 (p.2+1)) 0

def packedAt (words : Array Nat) (width i : Nat) : Nat :=
  (words[i/64]!).shiftRight (width*(i%64)) % (2^width)

def localWitness (word width i : Nat) : Nat :=
  let r := word % 128
  if r = 0 then word.shiftRight (7+width*i) % (2^width)
  else
    let w := max 1 ((r-1).log2+1)
    let j := word.shiftRight (7+width*r+w*i) % (2^w)
    word.shiftRight (7+width*j) % (2^width)

def findRank (lookup : Nat → Nat) (target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
      if lo < hi then
        let mid := (lo+hi)/2
        if lookup mid < target then findRank lookup target fuel (mid+1) hi
        else findRank lookup target fuel lo mid
      else lo

def swapVal (a b v : Nat) : Nat := if v = a then b else if v = b then a else v

def decodeVal (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | k+1, code, v =>
      let a := n-(k+1)
      let b := a+code%(k+1)
      decodeVal n k (code/(k+1)) (swapVal a b v)

def normPair (a b : Nat) : Nat × Nat := (min a b, max a b)

def partColors (parts : List Nat) : List Nat :=
  parts.zipIdx.flatMap fun p => List.replicate p.1 p.2

def allowedEdges (colors : List Nat) : List (Nat × Nat) :=
  (List.range colors.length).flatMap fun i =>
    ((List.range colors.length).filter fun j => decide (i < j) &&
      let delta := (colors.getD i 0 + 5 - colors.getD j 0) % 5
      delta != 1 && delta != 4).map fun j => (i,j)

def swapPairs (colors : List Nat) : List (Nat × Nat) :=
  (List.range colors.length).flatMap fun i =>
    ((List.range colors.length).filter fun j => colors.getD i 0 == colors.getD j 0).map fun j => (i,j)

def edgeAction (edges : List (Nat × Nat)) (values : List Nat) (i : Nat) : Nat :=
  let p := edges.getD i (0,0)
  edges.idxOf (normPair (values.getD p.1 0) (values.getD p.2 0))

def generatorValues (colors : List Nat) (codes : Array Nat) : List (List Nat) :=
  let vs := List.range colors.length
  (codes.toList.map fun code => vs.map (decodeVal colors.length colors.length code)) ++
    (swapPairs colors).map (fun p => vs.map (swapVal p.1 p.2))

def actionTable (colors : List Nat) (codes : Array Nat) : Array (Array Nat) :=
  let edges := allowedEdges colors
  ((generatorValues colors codes).map fun values =>
    ((List.range edges.length).map (edgeAction edges values)).toArray).toArray

def deletionRows (n : Nat) (edges : List (Nat × Nat)) (parent : List Nat) : List Nat :=
  (List.range n).map fun v => parent.foldl (fun row i =>
    let p := edges.getD i (0,0)
    if p.1 = v then row ||| (2^p.2)
    else if p.2 = v then row ||| (2^p.1) else row) 0

def twins (colors : List Nat) (edges : List (Nat × Nat)) (parent : List Nat) : List Nat :=
  let n := colors.length
  let rows := deletionRows n edges parent
  (List.range n).map fun i =>
    ((List.range (i+1)).find? fun j => colors.getD i 0 == colors.getD j 0 &&
      (rows.getD i 0 &&& ((2^n-1) ^^^ (2^j))) ==
      (rows.getD j 0 &&& ((2^n-1) ^^^ (2^i)))).getD i

def choices (edges : List (Nat × Nat)) (parent twin : List Nat) : List Nat :=
  (List.range edges.length).filter fun e =>
    let p := edges.getD e (0,0)
    !parent.contains e && twin.getD p.1 p.1 == p.1 &&
      if twin.getD p.1 p.1 != twin.getD p.2 p.2 then twin.getD p.2 p.2 == p.2
      else p.2 == ((List.range twin.length).find? fun t =>
        decide (p.1 < t) && twin.getD t t == p.1).getD twin.length

/-- Expand a pruned witness into two within-color swaps followed by a palette
permutation. The caller validates the resulting image, so no correctness of
this normalization heuristic is assumed. -/
def normalizeWord (colors : List Nat) (edges : List (Nat × Nat))
    (paletteSize : Nat) (parent twin : List Nat) (packed width e : Nat) : List Nat :=
  let p := edges.getD e (0,0)
  let a := twin.getD p.1 p.1
  let b := if a != twin.getD p.2 p.2 then twin.getD p.2 p.2
    else ((List.range twin.length).find? fun t => decide (a < t) && twin.getD t t == a).getD p.2
  let j := swapVal p.1 a p.2
  let swaps := swapPairs colors
  let firstSteps := [paletteSize + swaps.idxOf (p.1,a), paletteSize + swaps.idxOf (j,b)]
  let e' := edges.idxOf (normPair a b)
  let cursor := (choices edges parent twin).idxOf e'
  firstSteps ++ [localWitness packed width cursor]

end PackedOrbitDecoder



namespace NumericPermutations

def check (n : Nat) (values : Nat → Nat) : Bool :=
  (List.range n).all fun i => decide (values i < n) &&
    (List.range i).all (fun j => values i != values j)

theorem checked_bound {n : Nat} {values : Nat → Nat} (hc : check n values = true)
    {i : Nat} (hi : i < n) : values i < n := by
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

def asFin {n : Nat} (hn : 0 < n) (values : Nat → Nat) (i : Fin n) : Fin n :=
  ⟨values i.val % n, Nat.mod_lt _ hn⟩

theorem checked_val {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) (i : Fin n) :
    (asFin hn values i).val = values i.val :=
  Nat.mod_eq_of_lt (checked_bound hc i.isLt)

theorem checked_injective {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) : Function.Injective (asFin hn values) := by
  intro i j heq
  have hv : values i.val = values j.val := by
    simpa only [checked_val hn values hc] using congrArg Fin.val heq
  have ne : ∀ a b : Nat, a < n → b < a → values a ≠ values b := by
    intro a b ha hb
    have h := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
    have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 b (List.mem_range.mpr hb)
    simpa using hh
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · exact False.elim (ne j.val i.val j.isLt hlt hv.symm)
  · exact Fin.ext he
  · exact False.elim (ne i.val j.val i.isLt hgt hv)

noncomputable def toPerm {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (asFin hn values) (checked_injective hn values hc).bijective_of_finite

theorem toPerm_val {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) (i : Fin n) :
    (toPerm hn values hc i).val = values i.val := checked_val hn values hc i

/-- Vertex permutations induce actual permutations of unordered edges. -/
def sym2Perm {V : Type*} (p : Equiv.Perm V) : Equiv.Perm (Sym2 V) where
  toFun := Sym2.map p
  invFun := Sym2.map p.symm
  left_inv := by
    intro x
    rw [Sym2.map_map]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    exact congrFun Sym2.map_id' x
  right_inv := by
    intro x
    rw [Sym2.map_map]
    simp only [Function.comp_def, Equiv.apply_symm_apply]
    exact congrFun Sym2.map_id' x

def sym2Action (V : Type*) : Equiv.Perm V →* Equiv.Perm (Sym2 V) where
  toFun := sym2Perm
  map_one' := by
    apply Equiv.ext
    intro x
    exact congrFun Sym2.map_id' x
  map_mul' p q := by
    apply Equiv.ext
    intro x
    exact (Sym2.map_map (g := p) (f := q) x).symm

def normPair (a b : Nat) : Nat × Nat := (min a b, max a b)

theorem normPair_sym2 (a b : Nat) :
    s((normPair a b).1, (normPair a b).2) = (s(a,b) : Sym2 Nat) := by
  rcases le_total a b with h | h
  · simp [normPair, min_eq_left h, max_eq_right h]
  · simpa [normPair, min_eq_right h, max_eq_left h] using (Sym2.eq_swap (a := b) (b := a))

theorem normPair_sound {a b c d : Nat} (h : normPair a b = normPair c d) :
    (s(a,b) : Sym2 Nat) = s(c,d) := by
  rw [← normPair_sym2 a b, h, normPair_sym2 c d]

end NumericPermutations

namespace DeletionOrbit
variable {Edge : Type*} [DecidableEq Edge] {G : Type*} [Monoid G]

/-- Restrict to symmetries of the fixed allowed edge set. Only a monoid is
needed; inverses and color-specific automorphism theory are unnecessary. -/
def preserving (act : G →* Equiv.Perm Edge) (E : Finset Edge) : Submonoid G where
  carrier := {g | move act g E = E}
  one_mem' := move_one act E
  mul_mem' := by
    intro a b ha hb
    change move act (a*b) E = E
    rw [move_mul, hb, ha]

def preservingAction (act : G →* Equiv.Perm Edge) (E : Finset Edge) :
    preserving act E →* Equiv.Perm Edge := act.comp (preserving act E).subtype

theorem preservingAction_preserves (act : G →* Equiv.Perm Edge) (E : Finset Edge)
    (g : preserving act E) : move (preservingAction act E) g E = E := g.property

end DeletionOrbit

namespace NumericPermutations

def rawFin {n : Nat} (hn : 0 < n) (i : Nat) : Fin n := ⟨i % n, Nat.mod_lt _ hn⟩

def rawEdge {n : Nat} (hn : 0 < n) (pairs : Nat → Nat × Nat) (i : Nat) : Sym2 (Fin n) :=
  s(rawFin hn (pairs i).1, rawFin hn (pairs i).2)

def checkEdgeBounds (n m : Nat) (pairs : Nat → Nat × Nat) : Bool :=
  (List.range m).all fun i => decide ((pairs i).1 < n) && decide ((pairs i).2 < n)

def checkAction (m : Nat) (pairs : Nat → Nat × Nat)
    (values action : Nat → Nat) : Bool :=
  (List.range m).all fun i => decide (action i < m) &&
    (normPair (values (pairs i).1) (values (pairs i).2) ==
      normPair (pairs (action i)).1 (pairs (action i)).2)

def checkGenerators (n m c : Nat) (pairs : Nat → Nat × Nat)
    (values : Nat → Nat → Nat) (actions : Nat → Nat → Nat) : Bool :=
  checkEdgeBounds n m pairs && (List.range c).all fun g =>
    check n (values g) && checkAction m pairs (values g) (actions g)

theorem toPerm_rawFin {n : Nat} (hn : 0 < n) (values : Nat → Nat)
    (hc : check n values = true) {i : Nat} (hi : i < n) :
    toPerm hn values hc (rawFin hn i) = rawFin hn (values i) := by
  apply Fin.ext
  rw [toPerm_val]
  change values (i % n) = values i % n
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (checked_bound hc hi)]

theorem checked_action {n m : Nat} (hn : 0 < n) (pairs : Nat → Nat × Nat)
    (values action : Nat → Nat) (hp : check n values = true)
    (hb : checkEdgeBounds n m pairs = true)
    (ha : checkAction m pairs values action = true) :
    ∀ i, i < m → action i < m ∧
      rawEdge hn pairs (action i) = sym2Perm (toPerm hn values hp) (rawEdge hn pairs i) := by
  intro i hi
  have bound := List.all_eq_true.mp hb i (List.mem_range.mpr hi)
  have h := List.all_eq_true.mp ha i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bound h
  refine ⟨h.1, ?_⟩
  have eq := congrArg (Sym2.map (rawFin hn)) (normPair_sound h.2).symm
  change s(rawFin hn (pairs (action i)).1, rawFin hn (pairs (action i)).2) =
    s(toPerm hn values hp (rawFin hn (pairs i).1),
      toPerm hn values hp (rawFin hn (pairs i).2))
  rw [toPerm_rawFin hn values hp bound.1, toPerm_rawFin hn values hp bound.2]
  exact eq

end NumericPermutations

namespace ListEncodedOrbit
variable {Edge : Type*} [DecidableEq Edge]

theorem preserves_of_index_action (edge : Nat → Edge) (p : Equiv.Perm Edge)
    (m : Nat) (action : Nat → Nat)
    (closed : ∀ i, i < m → action i < m)
    (sound : ∀ i, i < m → edge (action i) = p (edge i)) :
    (represented edge (List.range m)).map p.toEmbedding = represented edge (List.range m) := by
  apply Finset.map_eq_of_subset
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨i, hi, rfl⟩ := (mem_represented edge (List.range m) x).mp hx
  apply (mem_represented edge (List.range m) (p (edge i))).mpr
  exact ⟨action i, List.mem_range.mpr (closed i (List.mem_range.mp hi)),
    sound i (List.mem_range.mp hi)⟩
end ListEncodedOrbit

namespace NumericPermutations

/-- Soundness of the complete raw-index orbit checker for a genuine vertex
permutation action. The only trusted inputs are proved Boolean equalities. -/
theorem checked_vertex_orbit_coverage
    (n m c K : Nat) (hn : 0 < n) (pairs : Nat → Nat × Nat)
    (values actions : Nat → Nat → Nat)
    (count : Nat → Nat) (layer : Nat → Nat → List Nat)
    (witness : Nat → Nat → Nat → List Nat × Nat)
    (hg : checkGenerators n m c pairs values actions = true)
    (hc : ListEncodedOrbit.checkCoverage m c K actions count layer witness = true) :
    ∀ d : Finset (Sym2 (Fin n)),
      d ⊆ ListEncodedOrbit.represented (rawEdge hn pairs) (List.range m) →
      d.card ≤ K →
      ∃ (p : Equiv.Perm (Fin n)) (j : Nat),
        (ListEncodedOrbit.represented (rawEdge hn pairs) (List.range m)).map
          (sym2Perm p).toEmbedding =
            ListEncodedOrbit.represented (rawEdge hn pairs) (List.range m) ∧
        j < count d.card ∧
        ListEncodedOrbit.represented (rawEdge hn pairs) (layer d.card j) =
          d.map (sym2Perm p).toEmbedding := by
  classical
  let edge := rawEdge hn pairs
  let E := ListEncodedOrbit.represented edge (List.range m)
  let A := sym2Action (Fin n)
  let T := DeletionOrbit.preserving A E
  let act := DeletionOrbit.preservingAction A E
  have bounds : checkEdgeBounds n m pairs = true := (Bool.and_eq_true_iff.mp hg).1
  have specs : ∀ g, g < c → ∃ p : Equiv.Perm (Fin n),
      ∀ i, i < m → actions g i < m ∧
        edge (actions g i) = sym2Perm p (edge i) := by
    intro g hgc
    have hg' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg).2 g (List.mem_range.mpr hgc)
    exact ⟨toPerm hn (values g) (Bool.and_eq_true_iff.mp hg').1,
      checked_action hn pairs (values g) (actions g) (Bool.and_eq_true_iff.mp hg').1
        bounds (Bool.and_eq_true_iff.mp hg').2⟩
  have existsGenerators : ∀ g, ∃ p : T, ∀ i, g < c → i < m →
      actions g i < m ∧ edge (actions g i) = act p (edge i) := by
    intro g
    by_cases hgc : g < c
    · obtain ⟨p, hp⟩ := specs g hgc
      have hpres : DeletionOrbit.move A p E = E :=
        ListEncodedOrbit.preserves_of_index_action edge (sym2Perm p) m (actions g)
          (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2)
      exact ⟨⟨p, hpres⟩, fun i _ hi => hp i hi⟩
    · exact ⟨1, fun _ h _ => False.elim (hgc h)⟩
  let generators : Nat → T := fun g => Classical.choose (existsGenerators g)
  have hgenerators : ∀ g i, g < c → i < m →
      actions g i < m ∧ edge (actions g i) = act (generators g) (edge i) :=
    fun g => Classical.choose_spec (existsGenerators g)
  intro d hd hk
  obtain ⟨g, j, hj, he⟩ := ListEncodedOrbit.checked_coverage act edge generators actions
    m c K (fun g hg i hi => (hgenerators g i hg hi).2)
    (fun g hg i hi => (hgenerators g i hg hi).1)
    (DeletionOrbit.preservingAction_preserves A E) count layer witness hc d hd hk
  exact ⟨g.val, j, g.property, hj, he⟩

#print axioms checked_vertex_orbit_coverage
end NumericPermutations

namespace DeletionRows

/-- A union of vertex bits; repeated indices have no effect. -/
def bitSet : List Nat → Nat
  | [] => 0
  | i :: xs => (2^i) ||| bitSet xs

theorem testBit_bitSet (xs : List Nat) (v : Nat) :
    (bitSet xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [bitSet]
  | cons i xs ih =>
      rw [bitSet, Nat.testBit_or, Nat.testBit_two_pow]
      rw [Bool.or_eq_true_iff, decide_eq_true_eq, ih, List.mem_cons]
      exact or_congr eq_comm Iff.rfl

/-- Neighbors generated by an unordered raw edge list. -/
def neighborList (pairs : Nat → Nat × Nat) (indices : List Nat) (v : Nat) : List Nat :=
  indices.flatMap fun i =>
    (if (pairs i).1 = v then [(pairs i).2] else []) ++
    (if (pairs i).2 = v then [(pairs i).1] else [])

def row (pairs : Nat → Nat × Nat) (indices : List Nat) (v : Nat) : Nat :=
  bitSet (neighborList pairs indices v)

theorem row_iff (pairs : Nat → Nat × Nat) (indices : List Nat) (u v : Nat) :
    (row pairs indices u).testBit v = true ↔
      ∃ i ∈ indices, ((pairs i).1 = u ∧ (pairs i).2 = v) ∨
        ((pairs i).1 = v ∧ (pairs i).2 = u) := by
  simp only [row, testBit_bitSet, neighborList, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rcases h with h | h
    · by_cases hu : (pairs i).1 = u
      · exact Or.inl ⟨hu, by simpa [hu, eq_comm] using h⟩
      · simp [hu] at h
    · by_cases hu : (pairs i).2 = u
      · exact Or.inr ⟨by simpa [hu, eq_comm] using h, hu⟩
      · simp [hu] at h
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rcases h with ⟨hu,hv⟩ | ⟨hv,hu⟩
    · exact Or.inl (by simp [hu,hv])
    · exact Or.inr (by simp [hu,hv])

/-- Cutting an arbitrary deletion row out of the base row is duplicate-safe. -/
def remaining (n : Nat) (base deleted : Nat → Nat) (u : Nat) : Nat :=
  base u &&& ((2^n-1) ^^^ deleted u)

theorem remaining_iff (n : Nat) (base deleted : Nat → Nat) (u v : Nat) (hv : v < n) :
    (remaining n base deleted u).testBit v = true ↔
      (base u).testBit v = true ∧ (deleted u).testBit v = false := by
  simp [remaining, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hv]

end DeletionRows


namespace NumericPermutations

theorem rawFin_eq {n : Nat} (hn : 0 < n) {i : Nat} (hi : i < n) (v : Fin n) :
    rawFin hn i = v ↔ i = v.val := by
  rw [Fin.ext_iff]
  simp only [rawFin, Nat.mod_eq_of_lt hi]

theorem rawEdge_membership_row {n : Nat} (hn : 0 < n)
    (pairs : Nat → Nat × Nat) (indices : List Nat)
    (bound : ∀ i ∈ indices, (pairs i).1 < n ∧ (pairs i).2 < n)
    (u v : Fin n) :
    s(u,v) ∈ ListEncodedOrbit.represented (rawEdge hn pairs) indices ↔
      (DeletionRows.row pairs indices u.val).testBit v.val = true := by
  rw [ListEncodedOrbit.mem_represented, DeletionRows.row_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨i, hi, ?_⟩
    simpa only [rawEdge, Sym2.eq_iff, rawFin_eq hn (bound i hi).1,
      rawFin_eq hn (bound i hi).2] using he
  · rintro ⟨i, hi, he⟩
    refine ⟨i, hi, ?_⟩
    simpa only [rawEdge, Sym2.eq_iff, rawFin_eq hn (bound i hi).1,
      rawFin_eq hn (bound i hi).2] using he

/-- Exact row interpretation of a base graph with the decoded deletion set
removed. Distinctness of every base edge supplies looplessness. -/
theorem deleted_graph_row {n : Nat} (hn : 0 < n)
    (pairs : Nat → Nat × Nat) (base deleted : List Nat)
    (base_bound : ∀ i ∈ base, (pairs i).1 < n ∧ (pairs i).2 < n)
    (deleted_bound : ∀ i ∈ deleted, (pairs i).1 < n ∧ (pairs i).2 < n)
    (no_loop : ∀ i ∈ base, (pairs i).1 ≠ (pairs i).2)
    (u v : Fin n) :
    (SimpleGraph.fromEdgeSet
      ((ListEncodedOrbit.represented (rawEdge hn pairs) base \
        ListEncodedOrbit.represented (rawEdge hn pairs) deleted : Finset (Sym2 (Fin n))) :
          Set (Sym2 (Fin n)))).Adj u v ↔
      (DeletionRows.remaining n (DeletionRows.row pairs base)
        (DeletionRows.row pairs deleted) u.val).testBit v.val = true := by
  rw [SimpleGraph.fromEdgeSet_adj, DeletionRows.remaining_iff _ _ _ _ _ v.isLt]
  simp only [Finset.mem_coe, Finset.mem_sdiff]
  rw [rawEdge_membership_row hn pairs base base_bound,
    rawEdge_membership_row hn pairs deleted deleted_bound]
  have hne : (DeletionRows.row pairs base u.val).testBit v.val = true → u ≠ v := by
    intro h he
    obtain ⟨i, hi, hpair⟩ := (DeletionRows.row_iff pairs base u.val v.val).mp h
    have hv : u.val = v.val := congrArg Fin.val he
    rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact no_loop i hi (ha.trans (hv.trans hb.symm))
    · exact no_loop i hi (ha.trans (hv.symm.trans hb.symm))
  cases hb : (DeletionRows.row pairs base u.val).testBit v.val <;>
    cases hd : (DeletionRows.row pairs deleted u.val).testBit v.val <;> simp_all

end NumericPermutations

/-! Evaluation helpers adapted from agent12's domain materializer. These are
identities; they merely force Nat values before invoking a continuation. -/
namespace StrictNatLists

def withNat {α : Sort*} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | d+1 => k (d+1)

theorem withNat_eq {α : Sort*} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

def withList {α : Sort*} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: xs, k => withNat x fun x => withList xs fun xs => k (x :: xs)

theorem withList_eq {α : Sort*} (xs : List Nat) (k : List Nat → α) :
    withList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [withList, withNat_eq, ih]

def withMatrix {α : Sort*} : List (List Nat) → (List (List Nat) → α) → α
  | [], k => k []
  | xs :: xss, k => withList xs fun xs => withMatrix xss fun xss => k (xs :: xss)

theorem withMatrix_eq {α : Sort*} (xss : List (List Nat)) (k : List (List Nat) → α) :
    withMatrix xss k = k xss := by
  induction xss generalizing k with
  | nil => rfl
  | cons xs xss ih => simp only [withMatrix, withList_eq, ih]
end StrictNatLists
namespace CheckedBlocks

/-- Numerically check one fixed-size block, ignoring indices past the end. -/
def block (f : Nat → Bool) (total width b : Nat) : Bool :=
  (List.range width).all fun j =>
    let i := b*width+j
    if i < total then f i else true

/-- Separately checked blocks combine without rerunning their computations. -/
theorem all_of_blocks (f : Nat → Bool) (total width blocks : Nat)
    (hw : 0 < width) (cover : total ≤ blocks*width)
    (hc : ∀ b, b < blocks → block f total width b = true) :
    (List.range total).all f = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  have hb : i / width < blocks :=
    (Nat.div_lt_iff_lt_mul hw).mpr (lt_of_lt_of_le hi' cover)
  have hj : i % width < width := Nat.mod_lt i hw
  have h := List.all_eq_true.mp (hc (i/width) hb) (i%width) (List.mem_range.mpr hj)
  have he : i/width*width+i%width = i := Nat.div_add_mod' i width
  simpa only [he, if_pos hi'] using h

end CheckedBlocks

#print axioms NumericPermutations.deleted_graph_row

-- Native witness data only; no completed Lean proof is asserted.
namespace NativeOrbitData.N10_A03304
def permutationCodes : Array Nat := #[907200,151200,5760,11,0]
def vertexCount : Nat := 10
def allowedEdgeCount : Nat := 36
def permutationWidth : Nat := 3
def layerSizes : Array Nat := #[1,5,25]
def rankWidths : Array Nat := #[1,6,10]
def ranks0 : Array Nat := #[0]
def witnesses0 : Array Nat := #[513]
def ranks1 : Array Nat := #[507834496]
def witnesses1 : Array Nat := #[513,8352130,513,45743769731,1798146]
def ranks2 : Array Nat := #[1105220672289725568384841467212260289578173691629772368084227922947224896512]
def witnesses2 : Array Nat := #[]
end NativeOrbitData.N10_A03304

namespace SmallFastPilot
open PackedOrbitDecoder ListEncodedOrbit NativeOrbitData.N10_A03304
def vertexWords : Array Nat := #[646515536400,654568600080,654819152400,654820258050,654820258320,654820258320,654820258305,654820257810,654820258305,654820258320,654820258080,654820257810,654820258080,654820258320,654820258320,654820196880,654818169360,654820196880,654820258320,654819275280,654818169360,654819275280,654820258320,654820258320,654568600080,646263878160,448712159760,654568600080,654820258320,650793726480,517918175760,646263878160,650793726480,654820258320,590395748880,448712159760,517918175760,590395748880,654820258320]
def edgeIndices : Array Nat := #[91211263300866084,182712964561791232,255914325570634113,365716345256560932,457218052232988964,530419429096442148,585320920168837570,621938644194214403,640784343304557124,658521734694101637]
def edgePairs : Array (Nat × Nat) := #[(0,1),(0,2),(0,6),(0,7),(0,8),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]
def colors : List Nat := partColors [0,3,3,0,4]
def edges : List (Nat × Nat) := edgePairs.toList
def values (g v : Nat) : Nat := (vertexWords[g]!).shiftRight (4*v) % 16
def actions (g i : Nat) : Nat :=
  let p := edgePairs[i]!
  (edgeIndices[values g p.1]!).shiftRight (6*values g p.2) % 64
def count (k : Nat) : Nat := layerSizes[k]!
def rankWords : Nat → Array Nat | 0 => ranks0 | 1 => ranks1 | _ => ranks2
def rankAt (k i : Nat) : Nat := packedAt (rankWords k) (rankWidths[k]!) i
def layer (k i : Nat) : List Nat := unrankAux allowedEdgeCount k (rankAt k i)
def witnessWords : Nat → Array Nat | 0 => witnesses0 | 1 => witnesses1 | _ => witnesses2
def witness (k r e : Nat) : List Nat × Nat :=
  let parent := layer k r
  let twin := twins colors edges parent
  let word := normalizeWord colors edges permutationCodes.size parent twin
    ((witnessWords k)[r]!) permutationWidth e
  let rank := rankSet (runWord actions word (e :: parent))
  (word, findRank (rankAt (k+1)) rank 32 0 (count (k+1)))
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def closedCoverage : checkCoverage allowedEdgeCount vertexWords.size 2 actions count layer witness = true := by
  decide +kernel
#print axioms closedCoverage

def checkedGenerators : NumericPermutations.checkGenerators 10 allowedEdgeCount vertexWords.size
    (fun i => edges.getD i (0,0)) values actions = true := by
  decide +kernel
#print axioms checkedGenerators

theorem packedCoverage (d : Finset (Sym2 (Fin 10)))
    (hd : d ⊆ represented
      (NumericPermutations.rawEdge (by decide : 0 < 10) (fun i => edges.getD i (0,0)))
      (List.range allowedEdgeCount)) (hk : d.card ≤ 2) :
    ∃ (p : Equiv.Perm (Fin 10)) (j : Nat),
      (represented (NumericPermutations.rawEdge (by decide : 0 < 10)
        (fun i => edges.getD i (0,0))) (List.range allowedEdgeCount)).map
        (NumericPermutations.sym2Perm p).toEmbedding =
      represented (NumericPermutations.rawEdge (by decide : 0 < 10)
        (fun i => edges.getD i (0,0))) (List.range allowedEdgeCount) ∧
      j < count d.card ∧ represented
        (NumericPermutations.rawEdge (by decide : 0 < 10) (fun i => edges.getD i (0,0)))
        (layer d.card j) = d.map (NumericPermutations.sym2Perm p).toEmbedding :=
  NumericPermutations.checked_vertex_orbit_coverage 10 allowedEdgeCount vertexWords.size 2
    (by decide) (fun i => edges.getD i (0,0)) values actions count layer witness
    checkedGenerators closedCoverage d hd hk
#print axioms packedCoverage
end SmallFastPilot
