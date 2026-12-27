import Collatz.Community.Ledger.ExactPureFirstHit
import Collatz.Community.Ledger.PureConsecutiveUpper1344

namespace CollatzConjecture.PureSuccessorSlopeCertificate
open Function PurePackedSteps PureExitOdds SuccessorExactEvenGate ExactPureFirstHit

set_option exponentiation.threshold 400000
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

theorem odds_le_clock (r x : ℕ) : odds r x≤r := by
  induction r generalizing x with
  | zero => simp [odds]
  | succ r ih =>
    have previous := ih (shortcutStep x)
    rw [odds]
    split <;> omega

theorem slope_eq_odd_count (r x : ℕ) : shortcutSlope r x=3^odds r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    by_cases he : Even x <;> simp [shortcutSlope,odds,he,pow_add,ih]

theorem slope_translate (r y q : ℕ) :
    shortcutSlope r (y+2^r*q)=shortcutSlope r y := by
  have first:=shortcutIterate_add_pow r y q
  have second:=shortcutIterate_add_pow r y (q+1)
  have shifted:=shortcutIterate_add_pow r (y+2^r*q) 1
  simp only [Nat.mul_one] at shifted
  have x : y+2^r*(q+1)=y+2^r*q+2^r := by ring
  rw [x,shifted,first,Nat.mul_add,Nat.mul_one,←Nat.add_assoc] at second
  exact Nat.add_left_cancel second

/-- Two small-residue evaluations recover the full affine slope. -/
def slope (n x : ℕ) : ℕ :=
  let d:=2^(8*n)
  let y:=x%d
  steps n (y+d)-steps n y

theorem slope_eq (n x : ℕ) : slope n x=shortcutSlope (8*n) x := by
  let y:=x%2^(8*n)
  have split : y+2^(8*n)*(x/2^(8*n))=x := Nat.mod_add_div _ _
  have same:=slope_translate (8*n) y (x/2^(8*n))
  rw [split] at same
  have probe:=shortcutIterate_add_pow (8*n) y 1
  simp only [Nat.mul_one] at probe
  change steps n (y+2^(8*n))-steps n y=_
  rw [steps_eq,steps_eq,probe,Nat.add_sub_cancel_left,←same]

theorem firstUnderSlope (r x H : ℕ)
    (clock : 3*shortcutSlope r x*x < (3*(H+1)-r)*2^r) :
    ∃ i≤r, shortcutStep^[i] x≤H := by
  have numeric : 3^(odds r x+1)*x<(3*(H+1)-r)*2^r := by
    rw [pow_succ,←slope_eq_odd_count r x,Nat.mul_comm (shortcutSlope r x) 3]
    exact clock
  have room : 3*(H+1)-r≤3*(H+1)-odds r x := Nat.sub_le_sub_left (odds_le_clock r x) _
  exact firstUnder r x H (numeric.trans_le (Nat.mul_le_mul_right _ room))

open private positive from Collatz.Community.Ledger.HeightThreeCurrentWallet

/-- A checked slope provides a later full successor-rank upper receipt. -/
theorem certify (t j : ℕ)
    (cash : let x:=PureExitSandwich.U (MixedLateSquare.grade t)
      3*slope j x*x <
        (3*(limit rate (4617*MixedLateSquare.source t)+1)-8*j)*2^(8*j)) :
    ∃ i≤8*j, rate*ExactEvenGatePrice.last
        (shortcutStep^[i] (PureExitSandwich.U (MixedLateSquare.grade t)))<
      ThreeHeightSixRank.W (MixedLateSquare.source t) := by
  let k:=MixedLateSquare.grade t
  let x:=PureExitSandwich.U k
  let H:=limit rate (4617*MixedLateSquare.source t)
  change 3*slope j x*x<(3*(H+1)-8*j)*2^(8*j) at cash
  rw [slope_eq] at cash
  obtain ⟨i,hi,below⟩:=firstUnderSlope (8*j) x H cash
  have xp : 0<x := by
    have p : 0<(3:ℕ)^(7*k) := by positivity
    unfold x PureExitSandwich.U
    rw [pow_add]
    change 0<3^(7*k)*729-17
    omega
  exact ⟨i,hi,(successor_iff (positive i x xp)).mpr below⟩

theorem grade4096 : ∃ i≤13440, rate*ExactEvenGatePrice.last
      (shortcutStep^[i] (PureExitSandwich.U (MixedLateSquare.grade 4096)))<
    ThreeHeightSixRank.W (MixedLateSquare.source 4096) :=
  certify 4096 1680 (by decide +kernel)

theorem grade4623 : ∃ i≤16576, rate*ExactEvenGatePrice.last
      (shortcutStep^[i] (PureExitSandwich.U (MixedLateSquare.grade 4623)))<
    ThreeHeightSixRank.W (MixedLateSquare.source 4623) :=
  certify 4623 2072 (by decide +kernel)

#print axioms grade4096
#print axioms grade4623
#print axioms slope_eq
#print axioms firstUnderSlope
#print axioms certify
end CollatzConjecture.PureSuccessorSlopeCertificate
