import Collatz.Community.Ledger.Row314BatchSideRowBudget
import Collatz.Community.Ledger.Row314BatchRationalReturns

namespace CollatzConjecture.Row314SideRowLinearPrice

open Row314BatchShieldCrossed (cost)
open Row314BatchRetainedShield (stock K)
open Row314BatchRationalReturns (Returns)
open ThreeRow224Closed (scale)
open ThreeRow303Closed (budget)
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

set_option exponentiation.threshold 8192
set_option maxRecDepth 10000

/-- On the whole closed row 303, the earlier baseline tier is zero and every
    subsequent repricing contributes at most a fixed multiplier. -/
theorem upper_price (extra : ℕ → Prop) {w : ℕ} (row : w%144=91) :
    cost extra w ≤ 2^4096*w := by
  classical
  have bottom : TriplingNineStackedThree.Bottom w := Or.inr (Or.inl row)
  obtain ⟨free,_,tier⟩ := bottom_data w bottom
  have baseline : TriplingNineStackedThree.rank w=w := by
    simp [TriplingNineStackedThree.rank,free,tier,TriplingNineStackedThree.weight]
  let s := ThreeLowPairRank.step budget
  let m := Row314TariffBottom.ceiling Row314FootRank.high
  have old : ThreeRow303Closed.weight w ≤ (s*s*cap)*w := by
    have bound := Nat.mul_le_mul (factor_bound budget w) (cap_bound w)
    rw [baseline,←Nat.mul_assoc] at bound
    exact bound
  have off : ¬ThreeRow224Price.Live w := by
    intro live
    rcases live.2 with r|r <;> omega
  have price : stock w=m*(scale^4*ThreeRow303Closed.weight w) := by
    change ThreeRow314Price.weight scale _ m w=_
    rw [ThreeRow314Price.at_protected (fun yes => off yes.1)]
    simp only [Row224FourHeights.weight,ThreeRow224Price.W,if_neg off]
  calc cost extra w ≤ K*stock w := Row314BatchMixedPrice.ceiling extra w
       _ = K*(m*(scale^4*ThreeRow303Closed.weight w)) := by rw [price]
       _ ≤ K*(m*(scale^4*((s*s*cap)*w))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ old))
       _ = (K*m*scale^4*(s*s*cap))*w := by ac_rfl
       _ ≤ 2^4096*w := Nat.mul_le_mul_right _ (by decide +kernel)

theorem crossed_price {w : ℕ} (row : w%144=91) :
    Row314CrossedFloorBatchCriterion.weight w ≤ 2^4096*w := upper_price _ row

/-- Both rational numerators of the ray-12 side-row center are on the positive
    two-cycle after the same 162-step prefix. -/
theorem centers :
    Returns 1 64900246699 162 2 1 ∧ Returns 1 (9*64900246699-1) 162 2 1 := by
  decide +kernel

#print axioms upper_price
#print axioms crossed_price
#print axioms centers
end CollatzConjecture.Row314SideRowLinearPrice
