import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 2304, 2368

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsN
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower2304 :
    2^500 * shortcutStep^[8*54576] (3^(11*MixedLateSquare.grade 2304+5)-1) < source 2304 := by
  rw [show 8*54576 = 8*16 + 256*1705 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2304 :
    2^500 * shortcutStep^[8*1094] (3^(7*MixedLateSquare.grade 2304+6)-17) < source 2304 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2304 : receipt 2304 (8 * 54576 + exponent 2304) (8 * 1094 + exponent 2304) :=
  PureStrongReceipt4096.receipt_of_arms 2304 54576 1094 lower2304 upper2304

theorem new2304 :
    let h:=max (8*54576+exponent 2304) (8*1094+exponent 2304)
    strong (index 2304 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2304 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2304 h 0) :=
  fresh rec2304 (by omega) (le_max_of_le_left (by omega))

theorem lower2368 :
    2^500 * shortcutStep^[8*55822] (3^(11*MixedLateSquare.grade 2368+5)-1) < source 2368 := by
  rw [show 8*55822 = 8*14 + 256*1744 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2368 :
    2^500 * shortcutStep^[8*1163] (3^(7*MixedLateSquare.grade 2368+6)-17) < source 2368 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2368 : receipt 2368 (8 * 55822 + exponent 2368) (8 * 1163 + exponent 2368) :=
  PureStrongReceipt4096.receipt_of_arms 2368 55822 1163 lower2368 upper2368

theorem new2368 :
    let h:=max (8*55822+exponent 2368) (8*1163+exponent 2368)
    strong (index 2368 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2368 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2368 h 0) :=
  fresh rec2368 (by omega) (le_max_of_le_left (by omega))

#print axioms new2304
#print axioms new2368

end CollatzConjecture.PureStrongReceiptsN
