import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 2176, 2240

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsM
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower2176 :
    2^500 * shortcutStep^[8*51313] (3^(11*MixedLateSquare.grade 2176+5)-1) < source 2176 := by
  rw [show 8*51313 = 8*17 + 256*1603 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2176 :
    2^500 * shortcutStep^[8*1011] (3^(7*MixedLateSquare.grade 2176+6)-17) < source 2176 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2176 : receipt 2176 (8 * 51313 + exponent 2176) (8 * 1011 + exponent 2176) :=
  PureStrongReceipt4096.receipt_of_arms 2176 51313 1011 lower2176 upper2176

theorem new2176 :
    let h:=max (8*51313+exponent 2176) (8*1011+exponent 2176)
    strong (index 2176 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2176 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2176 h 0) :=
  fresh rec2176 (by omega) (le_max_of_le_left (by omega))

theorem lower2240 :
    2^500 * shortcutStep^[8*52835] (3^(11*MixedLateSquare.grade 2240+5)-1) < source 2240 := by
  rw [show 8*52835 = 8*3 + 256*1651 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2240 :
    2^500 * shortcutStep^[8*1056] (3^(7*MixedLateSquare.grade 2240+6)-17) < source 2240 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2240 : receipt 2240 (8 * 52835 + exponent 2240) (8 * 1056 + exponent 2240) :=
  PureStrongReceipt4096.receipt_of_arms 2240 52835 1056 lower2240 upper2240

theorem new2240 :
    let h:=max (8*52835+exponent 2240) (8*1056+exponent 2240)
    strong (index 2240 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2240 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2240 h 0) :=
  fresh rec2240 (by omega) (le_max_of_le_left (by omega))

#print axioms new2176
#print axioms new2240

end CollatzConjecture.PureStrongReceiptsM
