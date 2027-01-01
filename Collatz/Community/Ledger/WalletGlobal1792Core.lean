import Collatz.Community.Ledger.Row314FootCore
import Collatz.Community.Ledger.Row314TariffBottom
namespace CollatzConjecture.WalletGlobal1792Core
open TriplingNineStackedThree (rank weight)
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
set_option exponentiation.threshold 3000
set_option maxHeartbeats 2500000

private theorem weights (v : ℕ) : weight v≤weight 5:=by
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 =>decide +kernel
  | _+6 =>change 1≤weight 5;decide +kernel

private theorem ranks (b : ℕ) : rank b≤(weight 5*152)*b:=by
  unfold rank;split
  · exact (Nat.mul_le_mul_right _ (weights _)).trans (Nat.mul_le_mul_right _ (by omega : weight 5≤weight 5*152))
  · rw [Nat.mul_assoc]

theorem coefficient (fee : ℕ→ℕ)
    (bounded_fee : ∀ b,fee b≤Row314TariffBottom.ceiling Row314FootRank.high) (b : ℕ) :
    Row314TariffBottom.weight Row314FootRank.high fee (2^78) b ≤ 2^1792*b :=by
  let L:ℕ:=2^78
  let M:=Row314TariffBottom.ceiling Row314FootRank.high
  let S:=ThreeLowPairRank.step ThreeRow303Closed.budget
  have top : Row314TariffBottom.weight Row314FootRank.high fee L b≤M*Row224FourHeights.weight L b:=ThreeRow314Price.weight_le bounded_fee b
  have four : Row224FourHeights.weight L b≤L^4*ThreeRow303Closed.weight b:=bound
    (fun c=>L^Row224FourHeights.grade c) (L^4)
    (fun c=>Nat.pow_le_pow_right (by decide +kernel) (Row224FourHeights.grade_le c)) b
  have old : ThreeRow303Closed.weight b≤(S*S)*(cap*(weight 5*152*b)) :=
    Nat.mul_le_mul (factor_bound _ b) ((cap_bound b).trans (Nat.mul_le_mul_left _ (ranks b)))
  calc
    _ ≤ M*(L^4*((S*S)*(cap*(weight 5*152*b)))) :=
      top.trans (Nat.mul_le_mul_left _ (four.trans (Nat.mul_le_mul_left _ old)))
    _ = (M*L^4*(S*S)*cap*(weight 5*152))*b :=by ring
    _ ≤ 2^1792*b := Nat.mul_le_mul_right _ (by decide +kernel)
#print axioms coefficient
end CollatzConjecture.WalletGlobal1792Core
