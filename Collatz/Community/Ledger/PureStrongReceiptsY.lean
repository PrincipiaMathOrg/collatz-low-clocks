import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 3712, 3776

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsY
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3712 :
    2^500 * shortcutStep^[8*87105] (3^(11*MixedLateSquare.grade 3712+5)-1) < source 3712 := by
  rw [show 8*87105 = 8*1 + 256*2722 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3712 :
    2^500 * shortcutStep^[8*1532] (3^(7*MixedLateSquare.grade 3712+6)-17) < source 3712 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3712 : receipt 3712 (8 * 87105 + exponent 3712) (8 * 1532 + exponent 3712) :=
  PureStrongReceipt4096.receipt_of_arms 3712 87105 1532 lower3712 upper3712

theorem new3712 :
    let h:=max (8*87105+exponent 3712) (8*1532+exponent 3712)
    strong (index 3712 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3712 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3712 h 0) :=
  fresh rec3712 (by omega) (le_max_of_le_left (by omega))

theorem lower3776 :
    2^500 * shortcutStep^[8*88755] (3^(11*MixedLateSquare.grade 3776+5)-1) < source 3776 := by
  rw [show 8*88755 = 8*19 + 256*2773 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3776 :
    2^500 * shortcutStep^[8*1670] (3^(7*MixedLateSquare.grade 3776+6)-17) < source 3776 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3776 : receipt 3776 (8 * 88755 + exponent 3776) (8 * 1670 + exponent 3776) :=
  PureStrongReceipt4096.receipt_of_arms 3776 88755 1670 lower3776 upper3776

theorem new3776 :
    let h:=max (8*88755+exponent 3776) (8*1670+exponent 3776)
    strong (index 3776 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3776 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3776 h 0) :=
  fresh rec3776 (by omega) (le_max_of_le_left (by omega))

#print axioms new3712
#print axioms new3776

end CollatzConjecture.PureStrongReceiptsY
