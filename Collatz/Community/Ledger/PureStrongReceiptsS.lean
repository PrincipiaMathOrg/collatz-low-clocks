import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 2944, 3008

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsS
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower2944 :
    2^500 * shortcutStep^[8*69344] (3^(11*MixedLateSquare.grade 2944+5)-1) < source 2944 := by
  rw [show 8*69344 = 8*0 + 256*2167 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2944 :
    2^500 * shortcutStep^[8*1260] (3^(7*MixedLateSquare.grade 2944+6)-17) < source 2944 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2944 : receipt 2944 (8 * 69344 + exponent 2944) (8 * 1260 + exponent 2944) :=
  PureStrongReceipt4096.receipt_of_arms 2944 69344 1260 lower2944 upper2944

theorem new2944 :
    let h:=max (8*69344+exponent 2944) (8*1260+exponent 2944)
    strong (index 2944 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2944 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2944 h 0) :=
  fresh rec2944 (by omega) (le_max_of_le_left (by omega))

theorem lower3008 :
    2^500 * shortcutStep^[8*70076] (3^(11*MixedLateSquare.grade 3008+5)-1) < source 3008 := by
  rw [show 8*70076 = 8*28 + 256*2189 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3008 :
    2^500 * shortcutStep^[8*1403] (3^(7*MixedLateSquare.grade 3008+6)-17) < source 3008 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3008 : receipt 3008 (8 * 70076 + exponent 3008) (8 * 1403 + exponent 3008) :=
  PureStrongReceipt4096.receipt_of_arms 3008 70076 1403 lower3008 upper3008

theorem new3008 :
    let h:=max (8*70076+exponent 3008) (8*1403+exponent 3008)
    strong (index 3008 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3008 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3008 h 0) :=
  fresh rec3008 (by omega) (le_max_of_le_left (by omega))

#print axioms new2944
#print axioms new3008

end CollatzConjecture.PureStrongReceiptsS
