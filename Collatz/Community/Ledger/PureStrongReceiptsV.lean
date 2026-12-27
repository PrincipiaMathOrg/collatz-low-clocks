import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 3328, 3392

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsV
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3328 :
    2^500 * shortcutStep^[8*77856] (3^(11*MixedLateSquare.grade 3328+5)-1) < source 3328 := by
  rw [show 8*77856 = 8*0 + 256*2433 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3328 :
    2^500 * shortcutStep^[8*1405] (3^(7*MixedLateSquare.grade 3328+6)-17) < source 3328 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3328 : receipt 3328 (8 * 77856 + exponent 3328) (8 * 1405 + exponent 3328) :=
  PureStrongReceipt4096.receipt_of_arms 3328 77856 1405 lower3328 upper3328

theorem new3328 :
    let h:=max (8*77856+exponent 3328) (8*1405+exponent 3328)
    strong (index 3328 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3328 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3328 h 0) :=
  fresh rec3328 (by omega) (le_max_of_le_left (by omega))

theorem lower3392 :
    2^500 * shortcutStep^[8*79143] (3^(11*MixedLateSquare.grade 3392+5)-1) < source 3392 := by
  rw [show 8*79143 = 8*7 + 256*2473 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3392 :
    2^500 * shortcutStep^[8*1426] (3^(7*MixedLateSquare.grade 3392+6)-17) < source 3392 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3392 : receipt 3392 (8 * 79143 + exponent 3392) (8 * 1426 + exponent 3392) :=
  PureStrongReceipt4096.receipt_of_arms 3392 79143 1426 lower3392 upper3392

theorem new3392 :
    let h:=max (8*79143+exponent 3392) (8*1426+exponent 3392)
    strong (index 3392 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3392 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3392 h 0) :=
  fresh rec3392 (by omega) (le_max_of_le_left (by omega))

#print axioms new3328
#print axioms new3392

end CollatzConjecture.PureStrongReceiptsV
