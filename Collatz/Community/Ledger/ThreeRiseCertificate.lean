import Mathlib
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.ThreeRiseArithmetic
def peel : Nat → Nat → Nat × Nat
  | 0, n => (0,n)
  | f+1, n => if n=0 ∨ n%2=1 then (0,n) else
      let t := peel f (n/2)
      (t.1+1,t.2)
def checkStart (a e t : Nat) : Bool :=
  let n1 := (3^a*t-1)/2^e
  let v := peel 512 (n1+1)
  let n2 := (peel 512 (3^v.1*v.2-1)).2
  decide (a+v.1+(peel 512 (n2+1)).1 ≤ 190)
def residue (a e : Nat) : Nat :=
  let h := max 1 (71-a)
  let bits := e+h
  let m := 2^bits
  let inv := (2^(bits+(if bits%2=0 then 1 else 0))+1)/3
  ((m+1-2^e)*Nat.powMod inv a m)%m
def checkProfile (a e : Nat) : Bool :=
  let m := 2^(e+max 1 (71-a))
  let r := residue a e
  let lim := 2^(80-a)
  if r>lim then true else
    ((List.range ((lim-r)/m+1)).all fun j => checkStart a e (r+j*m))
def checkBand (lo len : Nat) : Bool :=
  ((List.range' lo len).all fun a =>
    (List.range' 1 159).all fun e => checkProfile a e)
/-- Complete kernel computation over all 12,720 congruence profiles. Coverage of arbitrary starts is proved separately. -/
theorem finite_certificate : checkBand 1 80 = true := by decide +kernel
end CollatzConjecture.ThreeRiseArithmetic
