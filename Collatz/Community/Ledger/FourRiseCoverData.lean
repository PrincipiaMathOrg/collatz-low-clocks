import Collatz.Community.Ledger.ThreeRiseSoundness
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.FourRiseCover
open ThreeRiseArithmetic
def invBase : Nat := (2^257+1)/3
def invPow (a : Nat) : Nat := Nat.powMod invBase a (2^256)
def scoreAfter (fuel runs n : Nat) : Nat :=
  match runs with
  | 0 => 0
  | r+1 =>
    let v := peel fuel (n+1)
    if v.2%2 ≠ 1 then 194 else
      let y := peel fuel (3^v.1*v.2-1)
      if y.2%2 ≠ 1 then 194 else
        v.1 + scoreAfter fuel r y.2
def checkStart (a t : Nat) : Bool :=
  if t=0 ∨ t%2=0 then true else
    let y := peel 160 (3^a*t-1)
    if y.2%2 ≠ 1 then false else
      decide (a+scoreAfter 160 3 y.2 ≤ 193)
def cohort (a bits value : Nat) : Bool :=
  let r := value % 2^bits
  let lim := 2^(80-a)
  if r>lim then true else
    (List.range ((lim-r)/2^bits+1)).all fun j => checkStart a (r+j*2^bits)
def fBand (a e b invS : Nat) : Bool :=
  let L := 80-a
  (List.range' 1 (L-e-b)).all fun f =>
    if f=L-e-b then cohort a L ((3^b*(2^256+1-2^e)+2^(e+b))*invS) else
      cohort a (e+b+f+(74-a-b))
        ((3^b*(2^256+1-2^e)+2^(e+b)*(2^256+1-2^f))*invS)
def bBand (a e invA : Nat) : Bool :=
  let L := 80-a
  let base := invA*(2^256+1-2^e)
  (List.range' 1 (min (74-a) (L-e))).all fun b =>
    if a+b≥74 ∨ e+b≥L then cohort a (e+b) base else fBand a e b (invPow (a+b))
def aBand (a : Nat) : Bool :=
  let L := 80-a
  let invA := invPow a
  if a≥74 then cohort a 0 1 else
    (List.range' 1 L).all fun e => if e=L then cohort a L invA else bBand a e invA
def checkBand (lo len : Nat) : Bool := (List.range' lo len).all aBand
theorem checkBand_member {lo len a : Nat} (h : checkBand lo len=true)
    (hlow : lo≤a) (hhigh : a<lo+len) : aBand a=true := by
  unfold checkBand at h
  rw [List.all_eq_true] at h
  exact h a (by simp only [List.mem_range'_1];omega)
theorem checkBand_of_points {lo len : Nat}
    (h : ∀ a : Nat,lo≤a → a<lo+len → aBand a=true) :
    checkBand lo len=true := by
  unfold checkBand
  rw [List.all_eq_true]
  intro a ha
  exact h a (List.mem_range'_1.mp ha).1 (List.mem_range'_1.mp ha).2
end CollatzConjecture.FourRiseCover
