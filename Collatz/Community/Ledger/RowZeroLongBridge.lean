import Collatz.Community.Ledger.RowZeroLongTail
import Collatz.Community.Ledger.RowZeroLongRoutes
import Collatz.Community.Ledger.RowZeroSuffixSlack27

/-! # Bridge: long-route parents at row zero are at most 0.11·M(L) for L > 3000

`RowZeroLongRoutes.shiftedSet L` and `RowZeroLongTail.A17 (L-16)` are the same filter on
`[2^(L-16), 2^(L-16+1))`, so `long_routes_le_twice` (konradburnik) and `long_tail` combine
to `100·#longParents L ≤ 11·M L` for every `L > 3000`. The same bound follows from
`RowZeroSuffixSlack27.long_routes_le_twice_14`, since `shiftedSet14 L ⊆ shiftedSet L`.
This is a size bound on the row-zero part of the open StepOn Residual4 domain; it proves
no Step instance.
-/

namespace CollatzConjecture.RowZeroLongBridge

open Finset

/-- The shifted-terminal word set of `RowZeroLongRoutes` has exactly `A17 (L-16)` words. -/
theorem shiftedSet_card (L : ℕ) :
    (RowZeroLongRoutes.shiftedSet L).card = RowZeroLongTail.A17 (L-16) := by
  unfold RowZeroLongRoutes.shiftedSet RowZeroLongTail.A17
  congr 1

/-- The `+14` word set has at most `A17 (L-16)` words. -/
theorem shiftedSet14_card_le (L : ℕ) :
    (RowZeroSuffixSlack27.shiftedSet14 L).card ≤ RowZeroLongTail.A17 (L-16) := by
  rw [← shiftedSet_card]
  exact card_le_card (RowZeroSuffixSlack27.shiftedSet14_subset L)

/-- Long(L) ≤ 0.11·M(L) for every L > 3000. -/
theorem long_parents_bound (L : ℕ) (hL : 3000 < L) :
    100 * (RowZeroLongRoutes.longParents L).card ≤ 11 * RowZeroBallotConvolution.M L := by
  have twice := RowZeroLongRoutes.long_routes_le_twice L (by omega)
  rw [shiftedSet_card] at twice
  have tail := RowZeroLongTail.long_tail L hL
  calc
    100 * (RowZeroLongRoutes.longParents L).card
        ≤ 100 * (2 * RowZeroLongTail.A17 (L-16)) := Nat.mul_le_mul_left _ twice
    _ ≤ _ := tail

/-- The same bound through the `+14` count `long_routes_le_twice_14`. -/
theorem long_parents_bound_14 (L : ℕ) (hL : 3000 < L) :
    100 * (2 * (RowZeroSuffixSlack27.shiftedSet14 L).card) ≤
      11 * RowZeroBallotConvolution.M L :=
  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (shiftedSet14_card_le L))).trans
    (RowZeroLongTail.long_tail L hL)

end CollatzConjecture.RowZeroLongBridge

#print axioms CollatzConjecture.RowZeroLongBridge.shiftedSet_card
#print axioms CollatzConjecture.RowZeroLongBridge.long_parents_bound
#print axioms CollatzConjecture.RowZeroLongBridge.long_parents_bound_14
