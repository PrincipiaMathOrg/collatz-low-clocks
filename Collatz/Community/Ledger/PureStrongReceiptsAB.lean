import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 4160, 4224

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAB
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4160 :
    2^500 * shortcutStep^[8*96914] (3^(11*MixedLateSquare.grade 4160+5)-1) < source 4160 := by
  rw [show 8*96914 = 8*18 + 256*3028 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4160 :
    2^500 * shortcutStep^[8*1740] (3^(7*MixedLateSquare.grade 4160+6)-17) < source 4160 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4160 : receipt 4160 (8 * 96914 + exponent 4160) (8 * 1740 + exponent 4160) :=
  PureStrongReceipt4096.receipt_of_arms 4160 96914 1740 lower4160 upper4160

theorem new4160 :
    let h:=max (8*96914+exponent 4160) (8*1740+exponent 4160)
    strong (index 4160 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4160 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4160 h 0) :=
  fresh rec4160 (by omega) (le_max_of_le_left (by omega))

theorem lower4224 :
    2^500 * shortcutStep^[8*99038] (3^(11*MixedLateSquare.grade 4224+5)-1) < source 4224 := by
  rw [show 8*99038 = 8*30 + 256*3094 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4224 :
    2^500 * shortcutStep^[8*1684] (3^(7*MixedLateSquare.grade 4224+6)-17) < source 4224 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4224 : receipt 4224 (8 * 99038 + exponent 4224) (8 * 1684 + exponent 4224) :=
  PureStrongReceipt4096.receipt_of_arms 4224 99038 1684 lower4224 upper4224

theorem new4224 :
    let h:=max (8*99038+exponent 4224) (8*1684+exponent 4224)
    strong (index 4224 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4224 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4224 h 0) :=
  fresh rec4224 (by omega) (le_max_of_le_left (by omega))

#print axioms new4160
#print axioms new4224

end CollatzConjecture.PureStrongReceiptsAB
