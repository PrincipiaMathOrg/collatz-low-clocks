import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314OriginalUniversalFloor

open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private Discounted stock from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

private theorem tier_pos (t : ℕ) : 0 < TriplingNineStackedThree.weight t := by
  unfold TriplingNineStackedThree.weight
  split <;> decide

private theorem stacked_floor (c : ℕ) : c ≤ TriplingNineStackedThree.rank c := by
  unfold TriplingNineStackedThree.rank
  split
  · exact Nat.le_mul_of_pos_left _ (tier_pos _)
  · exact (Nat.le_mul_of_pos_left c (by decide : 0 < 152)).trans
      (Nat.le_mul_of_pos_left _ (tier_pos 5))

private theorem legacy_floor (c : ℕ) : c ≤ ThreeRow303Closed.weight c := by
  classical
  by_cases bottom : TriplingNineStackedThree.Bottom c
  · exact floor_old bottom
  · have pos : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget c := by
      unfold ThreeLowPairRank.factor
      split_ifs <;> decide
    have h : c ≤ ThreeHeightSixRank.W c := by
      rw [off_price c bottom]
      exact (stacked_floor c).trans (Nat.le_mul_of_pos_left _ (by decide +kernel : 0 < cap))
    exact h.trans (Nat.le_mul_of_pos_left _ pos)

private theorem stock_floor (c : ℕ) : c ≤ stock c := by
  classical
  let L := ThreeRow224Closed.scale
  let C := Row314TariffBottom.ceiling Row314FootRank.high
  have lp : 0 < L := by decide
  have cp : 0 < C := by decide +kernel
  have old224 : c ≤ Row224FourHeights.weight L c := by
    by_cases live : ThreeRow224Price.Live c
    · rw [Row224FourHeights.weight, ThreeRow224Price.at_live live]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos lp)
    · change c ≤ ThreeRow224Price.W _ (L^4) c
      simp only [ThreeRow224Price.W,if_neg live]
      exact (legacy_floor c).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos lp))
  change c ≤ ThreeRow314Price.weight L Row314TwoFamilyIndependentPointed.fee C c
  by_cases row : ThreeRow224Price.Live c ∧ c % 288 = 82
  · rw [ThreeRow314Price.at_open314 row.1 row.2]
    exact Nat.le_mul_of_pos_left _ (positive c)
  · rw [ThreeRow314Price.at_protected row]
    exact old224.trans (Nat.le_mul_of_pos_left _ cp)

/-- The genuine original terminal price is bounded below by the literal face everywhere. -/
theorem original_floor (c : ℕ) : c ≤ Row314CriticalOriginal.old c := by
  classical
  by_cases reduced : Discounted c
  · exact (Row314CostlyTerminalLift.at_discount reduced :
      Row314CriticalOriginal.old c = c).symm.le
  · have retained : Row314CriticalOriginal.old c = Row314CostedPointed.K * stock c :=
      Row314CostlyTerminalLift.at_retained reduced
    rw [retained]
    exact (stock_floor c).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

#print axioms original_floor

end CollatzConjecture.Row314OriginalUniversalFloor
