import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 3200, 3264

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsU
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3200 :
    2^500 * shortcutStep^[8*74439] (3^(11*MixedLateSquare.grade 3200+5)-1) < source 3200 := by
  rw [show 8*74439 = 8*7 + 256*2326 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3200 :
    2^500 * shortcutStep^[8*1437] (3^(7*MixedLateSquare.grade 3200+6)-17) < source 3200 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3200 : receipt 3200 (8 * 74439 + exponent 3200) (8 * 1437 + exponent 3200) :=
  PureStrongReceipt4096.receipt_of_arms 3200 74439 1437 lower3200 upper3200

theorem new3200 :
    let h:=max (8*74439+exponent 3200) (8*1437+exponent 3200)
    strong (index 3200 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3200 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3200 h 0) :=
  fresh rec3200 (by omega) (le_max_of_le_left (by omega))

theorem lower3264 :
    2^500 * shortcutStep^[8*76701] (3^(11*MixedLateSquare.grade 3264+5)-1) < source 3264 := by
  rw [show 8*76701 = 8*29 + 256*2396 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3264 :
    2^500 * shortcutStep^[8*1387] (3^(7*MixedLateSquare.grade 3264+6)-17) < source 3264 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3264 : receipt 3264 (8 * 76701 + exponent 3264) (8 * 1387 + exponent 3264) :=
  PureStrongReceipt4096.receipt_of_arms 3264 76701 1387 lower3264 upper3264

theorem new3264 :
    let h:=max (8*76701+exponent 3264) (8*1387+exponent 3264)
    strong (index 3264 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3264 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3264 h 0) :=
  fresh rec3264 (by omega) (le_max_of_le_left (by omega))

#print axioms new3200
#print axioms new3264

end CollatzConjecture.PureStrongReceiptsU
