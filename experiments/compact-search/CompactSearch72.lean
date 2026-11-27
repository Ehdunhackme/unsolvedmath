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

namespace Order10Search72
open EmbeddingDFS
def sourceRows : List Nat := [962, 961, 1008, 1008, 972, 972, 831, 831, 767, 511]
def targetRows : List Nat := [493502, 505981, 64443, 292727, 159471, 89567, 490554, 249653, 382637, 451997, 476153, 258294, 387438, 449118, 16380, 473991, 433635, 372435, 243531]
def source (v : Nat) : Nat := sourceRows.getD v 0
def target (v : Nat) : Nat := targetRows.getD v 0
def st0 : List (Nat × Nat) := [(7,524286), (8,493502), (1,493502), (0,493502), (9,493502), (5,493502), (2,493502), (4,493502), (3,493502)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok0 : bitSearch source target 19 9 st0 = false := by
  decide +kernel
def st1 : List (Nat × Nat) := [(7,524285), (8,505981), (1,505981), (0,505981), (9,505981), (5,505981), (2,505981), (4,505981), (3,505981)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok1 : bitSearch source target 19 9 st1 = false := by
  decide +kernel
def st2 : List (Nat × Nat) := [(7,524283), (8,64443), (1,64443), (0,64443), (9,64443), (5,64443), (2,64443), (4,64443), (3,64443)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok2 : bitSearch source target 19 9 st2 = false := by
  decide +kernel
def st3 : List (Nat × Nat) := [(7,524279), (8,292727), (1,292727), (0,292727), (9,292727), (5,292727), (2,292727), (4,292727), (3,292727)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok3 : bitSearch source target 19 9 st3 = false := by
  decide +kernel
def st4 : List (Nat × Nat) := [(7,524271), (8,159471), (1,159471), (0,159471), (9,159471), (5,159471), (2,159471), (4,159471), (3,159471)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok4 : bitSearch source target 19 9 st4 = false := by
  decide +kernel
def st5 : List (Nat × Nat) := [(7,524255), (8,89567), (1,89567), (0,89567), (9,89567), (5,89567), (2,89567), (4,89567), (3,89567)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok5 : bitSearch source target 19 9 st5 = false := by
  decide +kernel
def st6 : List (Nat × Nat) := [(7,524223), (8,490554), (1,490554), (0,490554), (9,490554), (5,490554), (2,490554), (4,490554), (3,490554)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok6 : bitSearch source target 19 9 st6 = false := by
  decide +kernel
def st7 : List (Nat × Nat) := [(7,524159), (8,249653), (1,249653), (0,249653), (9,249653), (5,249653), (2,249653), (4,249653), (3,249653)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok7 : bitSearch source target 19 9 st7 = false := by
  decide +kernel
def st8 : List (Nat × Nat) := [(7,524031), (8,382637), (1,382637), (0,382637), (9,382637), (5,382637), (2,382637), (4,382637), (3,382637)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok8 : bitSearch source target 19 9 st8 = false := by
  decide +kernel
def st9 : List (Nat × Nat) := [(7,523775), (8,451997), (1,451997), (0,451997), (9,451997), (5,451997), (2,451997), (4,451997), (3,451997)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok9 : bitSearch source target 19 9 st9 = false := by
  decide +kernel
def st10 : List (Nat × Nat) := [(7,523263), (8,476153), (1,476153), (0,476153), (9,476153), (5,476153), (2,476153), (4,476153), (3,476153)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok10 : bitSearch source target 19 9 st10 = false := by
  decide +kernel
def st11 : List (Nat × Nat) := [(7,522239), (8,258294), (1,258294), (0,258294), (9,258294), (5,258294), (2,258294), (4,258294), (3,258294)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok11 : bitSearch source target 19 9 st11 = false := by
  decide +kernel
def st12 : List (Nat × Nat) := [(7,520191), (8,387438), (1,387438), (0,387438), (9,387438), (5,387438), (2,387438), (4,387438), (3,387438)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok12 : bitSearch source target 19 9 st12 = false := by
  decide +kernel
def st13 : List (Nat × Nat) := [(7,516095), (8,449118), (1,449118), (0,449118), (9,449118), (5,449118), (2,449118), (4,449118), (3,449118)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok13 : bitSearch source target 19 9 st13 = false := by
  decide +kernel
def st14 : List (Nat × Nat) := [(7,507903), (8,16380), (1,16380), (0,16380), (9,16380), (5,16380), (2,16380), (4,16380), (3,16380)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok14 : bitSearch source target 19 9 st14 = false := by
  decide +kernel
def st15 : List (Nat × Nat) := [(7,491519), (8,473991), (1,473991), (0,473991), (9,473991), (5,473991), (2,473991), (4,473991), (3,473991)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok15 : bitSearch source target 19 9 st15 = false := by
  decide +kernel
def st16 : List (Nat × Nat) := [(7,458751), (8,433635), (1,433635), (0,433635), (9,433635), (5,433635), (2,433635), (4,433635), (3,433635)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok16 : bitSearch source target 19 9 st16 = false := by
  decide +kernel
def st17 : List (Nat × Nat) := [(7,393215), (8,372435), (1,372435), (0,372435), (9,372435), (5,372435), (2,372435), (4,372435), (3,372435)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok17 : bitSearch source target 19 9 st17 = false := by
  decide +kernel
def st18 : List (Nat × Nat) := [(7,262143), (8,243531), (1,243531), (0,243531), (9,243531), (5,243531), (2,243531), (4,243531), (3,243531)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok18 : bitSearch source target 19 9 st18 = false := by
  decide +kernel
def st19 : List (Nat × Nat) := [(6,524287), (7,524287), (8,524287), (1,524287), (0,524287), (9,524287), (5,524287), (2,524287), (4,524287), (3,524287)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ok19 : bitSearch source target 19 10 st19 = false := by
  apply bitSearch_false_of_certified_children source target 19 9 6 524287
    [(7,524287), (8,524287), (1,524287), (0,524287), (9,524287), (5,524287), (2,524287), (4,524287), (3,524287)] [⟨st0,ok0⟩, ⟨st1,ok1⟩, ⟨st2,ok2⟩, ⟨st3,ok3⟩, ⟨st4,ok4⟩, ⟨st5,ok5⟩, ⟨st6,ok6⟩, ⟨st7,ok7⟩, ⟨st8,ok8⟩, ⟨st9,ok9⟩, ⟨st10,ok10⟩, ⟨st11,ok11⟩, ⟨st12,ok12⟩, ⟨st13,ok13⟩, ⟨st14,ok14⟩, ⟨st15,ok15⟩, ⟨st16,ok16⟩, ⟨st17,ok17⟩, ⟨st18,ok18⟩]
  decide +kernel

def sourceGraph : SimpleGraph (Fin 10) where
  Adj i j := (source i.val).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
def targetGraph : SimpleGraph (Fin 19) where
  Adj i j := (target i.val).testBit j.val = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
def vertices : List Nat := [6, 7, 8, 1, 0, 9, 5, 2, 4, 3]
theorem no_embedding : ¬ ∃ f : Fin 10 ↪ Fin 19,
    ∀ u v, sourceGraph.Adj u v → targetGraph.Adj (f u) (f v) := by
  refine bitSearch_false_no_embedding sourceGraph targetGraph source target
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) vertices
    (by decide +kernel) (by decide +kernel) 10 ?_
  have h : (vertices.map fun v => (v,2^19-1)) = st19 := by decide +kernel
  rw [h]
  exact ok19
end Order10Search72

#print axioms Order10Search72.no_embedding
