import Mathlib.Data.Nat.Basic

namespace ThetaPilot

def pack (p g : Nat) : Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, n, x => if n = 0 then (0,0,0,x) else (x%2,x%2,x%2,x*g%p)
  | d+1, n, x =>
    let k := n/2
    let a := pack p g d k x
    let b := pack p g d (n-k) a.2.2.2
    (a.1 + (b.1 <<< (40*k)),
     b.2.1 + (a.2.1 <<< (40*(n-k))),
     a.2.2.1+b.2.2.1, b.2.2.2)

def sumValue (p g : Nat) : Int :=
  let n := p-1
  let a := pack p g 17 n 1
  let prod := a.1*a.1*a.2.1
  let c := (prod >>> (40*(n-1))) % (2^40) + (prod >>> (40*(2*n-1))) % (2^40)
  ((4*c : Nat) : Int) - ((2*a.2.2.1*a.2.2.1 : Nat) : Int)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem sample : sumValue 99991 6 = 749314 := by decide +kernel

#print axioms sample

end ThetaPilot
