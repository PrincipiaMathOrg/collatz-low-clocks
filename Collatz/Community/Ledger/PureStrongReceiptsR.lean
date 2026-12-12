import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 2816, 2880

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsR
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower2816 :
    2^500 * shortcutStep^[8*65645] (3^(11*MixedLateSquare.grade 2816+5)-1) < source 2816 := by
  rw [show 8*65645 = 8*13 + 256*2051 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2816 :
    2^500 * shortcutStep^[8*1204] (3^(7*MixedLateSquare.grade 2816+6)-17) < source 2816 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2816 : receipt 2816 (8 * 65645 + exponent 2816) (8 * 1204 + exponent 2816) :=
  PureStrongReceipt4096.receipt_of_arms 2816 65645 1204 lower2816 upper2816

theorem new2816 :
    let h:=max (8*65645+exponent 2816) (8*1204+exponent 2816)
    strong (index 2816 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2816 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2816 h 0) :=
  fresh rec2816 (by omega) (le_max_of_le_left (by omega))

theorem lower2880 :
    2^500 * shortcutStep^[8*67822] (3^(11*MixedLateSquare.grade 2880+5)-1) < source 2880 := by
  rw [show 8*67822 = 8*14 + 256*2119 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2880 :
    2^500 * shortcutStep^[8*1359] (3^(7*MixedLateSquare.grade 2880+6)-17) < source 2880 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2880 : receipt 2880 (8 * 67822 + exponent 2880) (8 * 1359 + exponent 2880) :=
  PureStrongReceipt4096.receipt_of_arms 2880 67822 1359 lower2880 upper2880

theorem new2880 :
    let h:=max (8*67822+exponent 2880) (8*1359+exponent 2880)
    strong (index 2880 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2880 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2880 h 0) :=
  fresh rec2880 (by omega) (le_max_of_le_left (by omega))

#print axioms new2816
#print axioms new2880

end CollatzConjecture.PureStrongReceiptsR
