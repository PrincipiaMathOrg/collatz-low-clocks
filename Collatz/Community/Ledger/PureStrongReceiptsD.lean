import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 1280, 1536, 1792

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsD
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower1280 :
    2^500 * shortcutStep^[8*30444] (3^(11*MixedLateSquare.grade 1280+5)-1) < source 1280 := by
  rw [show 8*30444 = 8*12 + 256*951 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1280 :
    2^500 * shortcutStep^[8*726] (3^(7*MixedLateSquare.grade 1280+6)-17) < source 1280 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1280 : receipt 1280 (8 * 30444 + exponent 1280) (8 * 726 + exponent 1280) :=
  PureStrongReceipt4096.receipt_of_arms 1280 30444 726 lower1280 upper1280

theorem new1280 :
    let h:=max (8*30444+exponent 1280) (8*726+exponent 1280)
    strong (index 1280 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1280 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1280 h 0) :=
  fresh rec1280 (by omega) (le_max_of_le_left (by omega))

theorem lower1536 :
    2^500 * shortcutStep^[8*36614] (3^(11*MixedLateSquare.grade 1536+5)-1) < source 1536 := by
  rw [show 8*36614 = 8*6 + 256*1144 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1536 :
    2^500 * shortcutStep^[8*781] (3^(7*MixedLateSquare.grade 1536+6)-17) < source 1536 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1536 : receipt 1536 (8 * 36614 + exponent 1536) (8 * 781 + exponent 1536) :=
  PureStrongReceipt4096.receipt_of_arms 1536 36614 781 lower1536 upper1536

theorem new1536 :
    let h:=max (8*36614+exponent 1536) (8*781+exponent 1536)
    strong (index 1536 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1536 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1536 h 0) :=
  fresh rec1536 (by omega) (le_max_of_le_left (by omega))

theorem lower1792 :
    2^500 * shortcutStep^[8*42233] (3^(11*MixedLateSquare.grade 1792+5)-1) < source 1792 := by
  rw [show 8*42233 = 8*25 + 256*1319 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1792 :
    2^500 * shortcutStep^[8*867] (3^(7*MixedLateSquare.grade 1792+6)-17) < source 1792 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1792 : receipt 1792 (8 * 42233 + exponent 1792) (8 * 867 + exponent 1792) :=
  PureStrongReceipt4096.receipt_of_arms 1792 42233 867 lower1792 upper1792

theorem new1792 :
    let h:=max (8*42233+exponent 1792) (8*867+exponent 1792)
    strong (index 1792 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1792 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1792 h 0) :=
  fresh rec1792 (by omega) (le_max_of_le_left (by omega))

#print axioms new1280
#print axioms new1536
#print axioms new1792

end CollatzConjecture.PureStrongReceiptsD
