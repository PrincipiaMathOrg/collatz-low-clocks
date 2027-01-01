import Collatz.Community.Ledger.Row314Depth15ExpandingReturns

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000

namespace CollatzConjecture.Row314Depth15ReturnCylinders

open Row314Depth15ExpandingReturns (index signedBase no_source_of_expanding_returns
  no_source_of_equal_expanding_returns)
open Row314BatchRationalReturns (Returns)
open Row314ResidualBuyerRank (Source)

theorem cut1 (z : ℕ) : ¬Source (index (2^138*3^7*(z+1)-14)) := by
  have lower : Returns 1 (signedBase 14) 170 11 7 := by decide +kernel
  have upper : Returns 1 (9*signedBase 14-1) 170 11 7 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 14≤(2^138*2^11)*(z+1) :=
    (by decide +kernel : 14≤2^138*2^11).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_equal_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) tpos fits

theorem cut2 (z : ℕ) : ¬Source (index (2^161*3^2*(z+1)-9894)) := by
  have lower : Returns 1 (signedBase 9894) 193 3 2 := by decide +kernel
  have upper : Returns 1 (9*signedBase 9894-1) 193 3 2 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 9894≤(2^161*2^3)*(z+1) :=
    (by decide +kernel : 9894≤2^161*2^3).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_equal_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) tpos fits

theorem cut3 (z : ℕ) : ¬Source (index (2^164*3^1*(z+1)-416)) := by
  have lower : Returns 1 (signedBase 416) 196 1 1 := by decide +kernel
  have upper : Returns 1 (9*signedBase 416-1) 196 1 1 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 416≤(2^164*2^1)*(z+1) :=
    (by decide +kernel : 416≤2^164*2^1).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_equal_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) tpos fits

theorem cut4 (z : ℕ) : ¬Source (index (2^181*3^1*3^7*(z+1)-2)) := by
  have lower : Returns 1 (signedBase 2) 213 1 1 := by decide +kernel
  have upper : Returns 1 (9*signedBase 2-1) 191 11 7 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 2≤(2^181*2^1*2^11)*(z+1) :=
    (by decide +kernel : 2≤2^181*2^1*2^11).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) tpos fits

theorem cut5 (z : ℕ) : ¬Source (index (2^195*3^2*3^7*(z+1)-5436)) := by
  have lower : Returns 1 (signedBase 5436) 227 3 2 := by decide +kernel
  have upper : Returns 1 (9*signedBase 5436-1) 174 11 7 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 5436≤(2^195*2^3*2^11)*(z+1) :=
    (by decide +kernel : 5436≤2^195*2^3*2^11).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) tpos fits

theorem cut6 (z : ℕ) : ¬Source (index (2^201*3^2*3^1*(z+1)-16558)) := by
  have lower : Returns 1 (signedBase 16558) 227 3 2 := by decide +kernel
  have upper : Returns 1 (9*signedBase 16558-1) 233 1 1 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 16558≤(2^201*2^3*2^1)*(z+1) :=
    (by decide +kernel : 16558≤2^201*2^3*2^1).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) tpos fits

theorem cut7 (z : ℕ) : ¬Source (index (2^201*3^7*3^1*(z+1)-5009)) := by
  have lower : Returns 1 (signedBase 5009) 233 11 7 := by decide +kernel
  have upper : Returns 1 (9*signedBase 5009-1) 198 1 1 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 5009≤(2^201*2^11*2^1)*(z+1) :=
    (by decide +kernel : 5009≤2^201*2^11*2^1).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) tpos fits

theorem cut8 (z : ℕ) : ¬Source (index (2^201*3^7*3^2*(z+1)-4444)) := by
  have lower : Returns 1 (signedBase 4444) 222 11 7 := by decide +kernel
  have upper : Returns 1 (9*signedBase 4444-1) 233 3 2 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 4444≤(2^201*2^11*2^3)*(z+1) :=
    (by decide +kernel : 4444≤2^201*2^11*2^3).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) tpos fits

theorem cut9 (z : ℕ) : ¬Source (index (2^202*3^1*3^2*(z+1)-10893)) := by
  have lower : Returns 1 (signedBase 10893) 234 1 1 := by decide +kernel
  have upper : Returns 1 (9*signedBase 10893-1) 190 3 2 := by decide +kernel
  have tpos : 0<z+1 := Nat.succ_pos z
  have fits : 10893≤(2^202*2^1*2^3)*(z+1) :=
    (by decide +kernel : 10893≤2^202*2^1*2^3).trans (Nat.le_mul_of_pos_right _ tpos)
  exact no_source_of_expanding_returns lower upper (by decide) (by decide) (by decide +kernel) (by decide +kernel) tpos fits
#print axioms cut1
#print axioms cut2
#print axioms cut3
#print axioms cut4
#print axioms cut5
#print axioms cut6
#print axioms cut7
#print axioms cut8
#print axioms cut9
end CollatzConjecture.Row314Depth15ReturnCylinders
