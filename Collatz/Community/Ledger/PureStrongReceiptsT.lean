import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 3072, 3136

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsT
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3072 :
    2^500 * shortcutStep^[8*72023] (3^(11*MixedLateSquare.grade 3072+5)-1) < source 3072 := by
  rw [show 8*72023 = 8*23 + 256*2250 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3072 :
    2^500 * shortcutStep^[8*1331] (3^(7*MixedLateSquare.grade 3072+6)-17) < source 3072 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3072 : receipt 3072 (8 * 72023 + exponent 3072) (8 * 1331 + exponent 3072) :=
  PureStrongReceipt4096.receipt_of_arms 3072 72023 1331 lower3072 upper3072

theorem new3072 :
    let h:=max (8*72023+exponent 3072) (8*1331+exponent 3072)
    strong (index 3072 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3072 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3072 h 0) :=
  fresh rec3072 (by omega) (le_max_of_le_left (by omega))

theorem lower3136 :
    2^500 * shortcutStep^[8*73440] (3^(11*MixedLateSquare.grade 3136+5)-1) < source 3136 := by
  rw [show 8*73440 = 8*0 + 256*2295 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3136 :
    2^500 * shortcutStep^[8*1401] (3^(7*MixedLateSquare.grade 3136+6)-17) < source 3136 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3136 : receipt 3136 (8 * 73440 + exponent 3136) (8 * 1401 + exponent 3136) :=
  PureStrongReceipt4096.receipt_of_arms 3136 73440 1401 lower3136 upper3136

theorem new3136 :
    let h:=max (8*73440+exponent 3136) (8*1401+exponent 3136)
    strong (index 3136 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3136 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3136 h 0) :=
  fresh rec3136 (by omega) (le_max_of_le_left (by omega))

#print axioms new3072
#print axioms new3136

end CollatzConjecture.PureStrongReceiptsT
