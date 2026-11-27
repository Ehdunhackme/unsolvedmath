import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup

namespace EmbeddingDFS
open Finset SimpleGraph

def search {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ℕ → List V → (V → Finset W) → Bool
  | 0, _, _ => true
  | _+1, [], _ => true
  | fuel+1, v::rest, domains =>
    decide (∃ w ∈ domains v, search G H fuel rest
      (fun u => (domains u).filter fun x => x ≠ w ∧ (G.Adj v u → H.Adj w x)) = true)

theorem search_complete {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V ↪ W) (hadj : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (fuel : ℕ) (todo : List V) (domains : V → Finset W)
    (hn : todo.Nodup) (hd : ∀ v ∈ todo, f v ∈ domains v) :
    search G H fuel todo domains = true := by
  induction fuel generalizing todo domains with
  | zero => rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons v rest =>
      simp only [search, decide_eq_true_eq]
      refine ⟨f v, hd v (by simp), ?_⟩
      apply ih rest _ (List.nodup_cons.mp hn).2
      intro u hu
      apply mem_filter.mpr
      refine ⟨hd u (List.mem_cons_of_mem _ hu), ?_, hadj v u⟩
      apply f.injective.ne
      intro huv
      subst u
      exact (List.nodup_cons.mp hn).1 hu

theorem search_false_no_embedding {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (fuel : ℕ) (todo : List V) (domains : V → Finset W)
    (hn : todo.Nodup) (hfalse : search G H fuel todo domains = false) :
    ¬ ∃ f : V ↪ W, (∀ u v, G.Adj u v → H.Adj (f u) (f v)) ∧
      (∀ v ∈ todo, f v ∈ domains v) := by
  rintro ⟨f,ha,hd⟩
  have htrue := search_complete G H f ha fuel todo domains hn hd
  rw [hfalse] at htrue
  contradiction

def available (m w : ℕ) : ℕ := (2^m-1) ^^^ 2^w

theorem available_testBit (m w x : ℕ) (hx : x < m) (hne : x ≠ w) :
    (available m w).testBit x = true := by
  simp [available, Nat.testBit_xor, Nat.testBit_two_pow, hx, Ne.symm hne]

def propagate (source target : ℕ → ℕ) (m v w : ℕ)
    (todo : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  todo.map fun (u,dom) =>
    (u, (if (source v).testBit u then dom &&& target w else dom) &&& available m w)

def unionMask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,dom)::rest => dom ||| unionMask rest

theorem unionMask_bit_of_mem (todo : List (ℕ × ℕ)) (v dom x : ℕ)
    (hmem : (v,dom) ∈ todo) (hbit : dom.testBit x = true) :
    (unionMask todo).testBit x = true := by
  induction todo with
  | nil => simp at hmem
  | cons pair rest ih =>
    rcases pair with ⟨u,d⟩
    rcases List.mem_cons.mp hmem with h | h
    · cases h
      simp [unionMask, Nat.testBit_or, hbit]
    · simp [unionMask, Nat.testBit_or, ih h]

def withNat {α : Sort*} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | d+1 => k (d+1)

theorem withNat_eq {α : Sort*} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

def withDomains {α : Sort*} : List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], k => k []
  | (v,d)::rest, k => withNat d (fun d => withDomains rest (fun rest => k ((v,d)::rest)))

theorem withDomains_eq {α : Sort*} (todo : List (Nat × Nat))
    (k : List (Nat × Nat) → α) : withDomains todo k = k todo := by
  induction todo generalizing k with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v,d⟩
    simp only [withDomains, withNat_eq, ih]

def capacity (m : ℕ) (todo : List (ℕ × ℕ)) : ℕ :=
  withNat (unionMask todo) (fun mask => ((List.range m).filter mask.testBit).length)

def feasible (m : ℕ) (todo : List (ℕ × ℕ)) : Bool :=
  (todo.all fun p => decide (p.2 ≠ 0)) && decide (todo.length ≤ capacity m todo)

theorem feasible_of_embedding (m : ℕ) (valid : ℕ → Prop) (f : ℕ → ℕ)
    (hinj : ∀ u, valid u → ∀ v, valid v → u ≠ v → f u ≠ f v)
    (todo : List (ℕ × ℕ)) (hn : (todo.map Prod.fst).Nodup)
    (hv : ∀ v dom, (v,dom) ∈ todo → valid v)
    (hd : ∀ v dom, (v,dom) ∈ todo → f v < m ∧ dom.testBit (f v) = true) :
    feasible m todo = true := by
  have hvalid : ∀ v ∈ todo.map Prod.fst, valid v := by
    intro v hmem
    obtain ⟨⟨u,dom⟩,hu,heq⟩ := List.mem_map.mp hmem
    cases heq
    exact hv u dom hu
  have himage : ((todo.map Prod.fst).map f).Nodup := by
    apply List.Nodup.map_on _ hn
    intro u hu v hv' heq
    by_contra hne
    exact hinj u (hvalid u hu) v (hvalid v hv') hne heq
  have hsub : ((todo.map Prod.fst).map f) ⊆
      (List.range m).filter (unionMask todo).testBit := by
    intro x hx
    obtain ⟨v,hvkey,rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨u,dom⟩,hu,heq⟩ := List.mem_map.mp hvkey
    cases heq
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hd u dom hu).1,
      unionMask_bit_of_mem todo u dom (f u) hu (hd u dom hu).2⟩
  unfold feasible
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [List.all_eq_true, decide_eq_true_eq]
    rintro ⟨v,dom⟩ hmem hz
    have hbit := (hd v dom hmem).2
    change dom = 0 at hz
    rw [hz] at hbit
    simpa only [Nat.zero_testBit, Bool.false_eq_true] using hbit
  · apply decide_eq_true_eq.mpr
    simpa only [List.length_map, capacity, withNat_eq] using himage.length_le_of_subset hsub

def bitSearch (source target : ℕ → ℕ) (m : ℕ) :
    ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _+1, [] => true
  | fuel+1, (v,dom)::rest =>
    if feasible m ((v,dom)::rest) then
      (List.range m).any fun w => dom.testBit w &&
        withDomains (propagate source target m v w rest) (fun child =>
          feasible m (child.filter fun pair => (source v).testBit pair.1) &&
          bitSearch source target m fuel child)
    else false

@[simp] theorem propagate_keys (source target : ℕ → ℕ) (m v w : ℕ)
    (todo : List (ℕ × ℕ)) :
    (propagate source target m v w todo).map Prod.fst = todo.map Prod.fst := by
  simp [propagate, List.map_map]

theorem bitSearch_complete (source target : ℕ → ℕ) (m : ℕ)
    (valid : ℕ → Prop) (f : ℕ → ℕ)
    (hinj : ∀ u, valid u → ∀ v, valid v → u ≠ v → f u ≠ f v)
    (hadj : ∀ u, valid u → ∀ v, valid v →
      (source u).testBit v = true → (target (f u)).testBit (f v) = true)
    (fuel : ℕ) (todo : List (ℕ × ℕ))
    (hn : (todo.map Prod.fst).Nodup)
    (hv : ∀ v dom, (v,dom) ∈ todo → valid v)
    (hd : ∀ v dom, (v,dom) ∈ todo → f v < m ∧ dom.testBit (f v) = true) :
    bitSearch source target m fuel todo = true := by
  induction fuel generalizing todo with
  | zero => rfl
  | succ fuel ih =>
    cases todo with
    | nil => rfl
    | cons pair rest =>
      rcases pair with ⟨v,dom⟩
      have hhead : (v,dom) ∈ (v,dom)::rest := by simp
      have hdom := hd v dom hhead
      have hfeasible := feasible_of_embedding m valid f hinj ((v,dom)::rest) hn hv hd
      let child := propagate source target m v (f v) rest
      have hnc : (child.map Prod.fst).Nodup := by
        simpa [child] using hn.tail
      have hvc : ∀ u d, (u,d) ∈ child → valid u := by
        intro u d hu
        obtain ⟨⟨x,dx⟩,hx,hpair⟩ := List.mem_map.mp hu
        cases hpair
        exact hv u dx (by simp [hx])
      have hdc : ∀ u d, (u,d) ∈ child → f u < m ∧ d.testBit (f u) = true := by
        intro u d hu
        obtain ⟨⟨x,dx⟩,hx,hpair⟩ := List.mem_map.mp hu
        cases hpair
        have hxall : (u,dx) ∈ (v,dom)::rest := by simp [hx]
        have hdx := hd u dx hxall
        have hxne : u ≠ v := by
          intro h
          subst u
          have hmem : v ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(v,dx),hx,rfl⟩
          exact (List.nodup_cons.mp hn).1 hmem
        have hfn := hinj u (hv u dx hxall) v (hv v dom hhead) hxne
        refine ⟨hdx.1, ?_⟩
        rw [Nat.testBit_and, available_testBit m (f v) (f u) hdx.1 hfn]
        simp only [Bool.and_true]
        split
        · rename_i hsource
          rw [Nat.testBit_and, hdx.2, hadj v (hv v dom hhead) u (hv u dx hxall) hsource]
          rfl
        · exact hdx.2
      have hneighbor : feasible m (child.filter fun pair => (source v).testBit pair.1) = true := by
        apply feasible_of_embedding m valid f hinj
        · exact hnc.sublist (List.filter_sublist.map Prod.fst)
        · intro u d hmem
          exact hvc u d (List.mem_of_mem_filter hmem)
        · intro u d hmem
          exact hdc u d (List.mem_of_mem_filter hmem)
      rw [bitSearch, if_pos hfeasible, List.any_eq_true]
      refine ⟨f v, List.mem_range.mpr hdom.1, Bool.and_eq_true_iff.mpr ⟨hdom.2, ?_⟩⟩
      rw [withDomains_eq]
      exact Bool.and_eq_true_iff.mpr ⟨hneighbor, ih child hnc hvc hdc⟩

def extendMap {n m : ℕ} (f : Fin n ↪ Fin m) (v : ℕ) : ℕ :=
  if h : v < n then (f ⟨v,h⟩).val else 0

theorem bitSearch_false_no_embedding {n m : ℕ}
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (source target : ℕ → ℕ)
    (hg : ∀ u v : Fin n, G.Adj u v ↔ (source u.val).testBit v.val = true)
    (hh : ∀ u v : Fin m, H.Adj u v ↔ (target u.val).testBit v.val = true)
    (vertices : List ℕ) (hn : vertices.Nodup) (hv : ∀ v ∈ vertices, v < n)
    (fuel : ℕ)
    (hfalse : bitSearch source target m fuel
      (vertices.map fun v => (v,2^m-1)) = false) :
    ¬ ∃ f : Fin n ↪ Fin m, ∀ u v, G.Adj u v → H.Adj (f u) (f v) := by
  rintro ⟨f,ha⟩
  have hi : ∀ u, u < n → ∀ v, v < n → u ≠ v → extendMap f u ≠ extendMap f v := by
    intro u hu v hv hne heq
    simp only [extendMap, dif_pos hu, dif_pos hv] at heq
    exact hne (congrArg Fin.val (f.injective (Fin.ext heq)))
  have hadj : ∀ u, u < n → ∀ v, v < n →
      (source u).testBit v = true → (target (extendMap f u)).testBit (extendMap f v) = true := by
    intro u hu v hv hbit
    simp only [extendMap, dif_pos hu, dif_pos hv]
    exact (hh _ _).mp (ha _ _ ((hg ⟨u,hu⟩ ⟨v,hv⟩).mpr hbit))
  have htrue := bitSearch_complete source target m (fun v => v < n) (extendMap f)
    hi hadj fuel (vertices.map fun v => (v,2^m-1))
    (by simpa [List.map_map, Function.comp_def] using hn)
    (by intro v dom hmem; obtain ⟨x,hx,h⟩ := List.mem_map.mp hmem; cases h; exact hv v hx)
    (by
      intro v dom hmem
      obtain ⟨x,hx,h⟩ := List.mem_map.mp hmem
      cases h
      have hb : extendMap f v < m := by simpa [extendMap, hv v hx] using (f ⟨v,hv v hx⟩).isLt
      exact ⟨hb, by simp [Nat.testBit_two_pow_sub_one, hb]⟩)
  rw [hfalse] at htrue
  contradiction

end EmbeddingDFS

namespace EmbeddingDFS

def branch (source target : Nat → Nat) (m fuel v dom : Nat)
    (rest : List (Nat × Nat)) (w : Nat) : Bool :=
  dom.testBit w && withDomains (propagate source target m v w rest) (fun child =>
    feasible m (child.filter fun pair => (source v).testBit pair.1) &&
    bitSearch source target m fuel child)

theorem branch_false_of_child (source target : Nat → Nat) (m fuel v dom : Nat)
    (rest : List (Nat × Nat)) (w : Nat)
    (h : bitSearch source target m fuel (propagate source target m v w rest) = false) :
    branch source target m fuel v dom rest w = false := by
  simp only [branch, withDomains_eq, h, Bool.and_false]

theorem bitSearch_false_of_branches (source target : Nat → Nat) (m fuel v dom : Nat)
    (rest : List (Nat × Nat))
    (h : ∀ w ∈ List.range m, branch source target m fuel v dom rest w = false) :
    bitSearch source target m (fuel+1) ((v,dom)::rest) = false := by
  change (if feasible m ((v,dom)::rest) then
    (List.range m).any (branch source target m fuel v dom rest) else false) = false
  split
  · exact List.any_eq_false.mpr (fun w hw => by simp only [h w hw, Bool.false_eq_true, not_false_eq_true])
  · rfl

end EmbeddingDFS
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
