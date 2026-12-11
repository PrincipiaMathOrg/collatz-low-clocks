import Collatz.Community.Ledger.RowZeroLongBridge
import Collatz.Community.Ledger.RowZeroLongRoutesExact

/-! # Factor-one long-route bound: 200·#longParents L ≤ 11·M L for L > 3000

kelvinleung's `RowZeroLongRoutesExact.card_long_parents` (`#longParents L ≤ #shiftedSet L`),
`RowZeroLongBridge.shiftedSet_card` and `RowZeroLongTail.long_tail` give Long(L) ≤ 0.055·M(L).
`long_routes_exact_bound` states it for the literal left side of
`RowZeroLongRoutesExact.long_routes`. This is a size bound on the row-zero part of the open
StepOn Residual4 domain; it proves no Step instance.
-/

namespace CollatzConjecture.RowZeroLongBridgeExact

/-- Factor one: Long(L) ≤ 0.055·M(L) for every L > 3000. -/
theorem long_parents_bound_exact (L : ℕ) (hL : 3000 < L) :
    200 * (RowZeroLongRoutes.longParents L).card ≤ 11 * RowZeroBallotConvolution.M L := by
  have one := RowZeroLongRoutesExact.card_long_parents L (by omega)
  rw [RowZeroLongBridge.shiftedSet_card] at one
  have tail := RowZeroLongTail.long_tail L hL
  calc
    200 * (RowZeroLongRoutes.longParents L).card
        ≤ 200 * RowZeroLongTail.A17 (L-16) := Nat.mul_le_mul_left _ one
    _ = 100 * (2 * RowZeroLongTail.A17 (L-16)) := by ring
    _ ≤ _ := tail

open scoped Classical in
open RegistryRowZeroWordCount RegistryPhysicalWords FullHorizonOccupancy ParityCylinder in
/-- Factor one, with the literal left side of `RowZeroLongRoutesExact.long_routes`. -/
theorem long_routes_exact_bound (L : ℕ) (hL : 3000 < L) :
    200 * ((rowZeroBand L).filter (fun B =>
      (∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L+1 ∧ shortcutStep^[j] y = 9*B-1) ∧
        ¬ ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L-16 ∧ shortcutStep^[j] y = 9*B-1)).card ≤
      11 * RowZeroBallotConvolution.M L := by
  have one := (RowZeroLongRoutesExact.long_routes L (by omega)).trans
    (le_of_eq (show _ = RowZeroLongTail.A17 (L-16) by unfold RowZeroLongTail.A17; congr 1))
  have tail := RowZeroLongTail.long_tail L hL
  calc
    _ ≤ 200 * RowZeroLongTail.A17 (L-16) := Nat.mul_le_mul_left _ one
    _ = 100 * (2 * RowZeroLongTail.A17 (L-16)) := by ring
    _ ≤ _ := tail

end CollatzConjecture.RowZeroLongBridgeExact

#print axioms CollatzConjecture.RowZeroLongBridgeExact.long_parents_bound_exact
#print axioms CollatzConjecture.RowZeroLongBridgeExact.long_routes_exact_bound
