import Collatz.Community.Ledger.Row314LongFloorFour
import Collatz.Community.Ledger.Row314LongFloorWallets

namespace CollatzConjecture.Row314LongFloorOriginal
open Row314LongFloorFour
open Row314DirectAffineCoupons (stock val)
open Row314RegisteredCarryCharts (buyer)

theorem price (c : Cell) (j : ℕ) : stock (val (donor c) j) = val (donor c) j := by
  cases c with
  | c3601140 => exact Row314LongFloorWallets.w3601140 j
  | c5943293 => exact Row314LongFloorWallets.w5943293 j
  | c6182795 => exact Row314LongFloorWallets.w6182795 j
  | c8384109 => exact Row314LongFloorWallets.w8384109 j

theorem original (c : Cell) (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (start c + stride*k))) :
    ThreeLowPairRank.Q P (buyer (start c + stride*k)) :=
  Row314LongFloorFour.original c (price c) k inv below

#print axioms price
#print axioms original
end CollatzConjecture.Row314LongFloorOriginal
