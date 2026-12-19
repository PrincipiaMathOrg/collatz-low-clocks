import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 2432, 2496

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsO
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower2432 :
    2^500 * shortcutStep^[8*56820] (3^(11*MixedLateSquare.grade 2432+5)-1) < source 2432 := by
  rw [show 8*56820 = 8*20 + 256*1775 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2432 :
    2^500 * shortcutStep^[8*1160] (3^(7*MixedLateSquare.grade 2432+6)-17) < source 2432 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2432 : receipt 2432 (8 * 56820 + exponent 2432) (8 * 1160 + exponent 2432) :=
  PureStrongReceipt4096.receipt_of_arms 2432 56820 1160 lower2432 upper2432

theorem new2432 :
    let h:=max (8*56820+exponent 2432) (8*1160+exponent 2432)
    strong (index 2432 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2432 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2432 h 0) :=
  fresh rec2432 (by omega) (le_max_of_le_left (by omega))

theorem lower2496 :
    2^500 * shortcutStep^[8*58392] (3^(11*MixedLateSquare.grade 2496+5)-1) < source 2496 := by
  rw [show 8*58392 = 8*24 + 256*1824 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2496 :
    2^500 * shortcutStep^[8*1248] (3^(7*MixedLateSquare.grade 2496+6)-17) < source 2496 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2496 : receipt 2496 (8 * 58392 + exponent 2496) (8 * 1248 + exponent 2496) :=
  PureStrongReceipt4096.receipt_of_arms 2496 58392 1248 lower2496 upper2496

theorem new2496 :
    let h:=max (8*58392+exponent 2496) (8*1248+exponent 2496)
    strong (index 2496 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2496 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2496 h 0) :=
  fresh rec2496 (by omega) (le_max_of_le_left (by omega))

#print axioms new2432
#print axioms new2496

end CollatzConjecture.PureStrongReceiptsO
