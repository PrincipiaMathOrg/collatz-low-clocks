import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 2560, 2624

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsP
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower2560 :
    2^500 * shortcutStep^[8*60741] (3^(11*MixedLateSquare.grade 2560+5)-1) < source 2560 := by
  rw [show 8*60741 = 8*5 + 256*1898 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2560 :
    2^500 * shortcutStep^[8*1256] (3^(7*MixedLateSquare.grade 2560+6)-17) < source 2560 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2560 : receipt 2560 (8 * 60741 + exponent 2560) (8 * 1256 + exponent 2560) :=
  PureStrongReceipt4096.receipt_of_arms 2560 60741 1256 lower2560 upper2560

theorem new2560 :
    let h:=max (8*60741+exponent 2560) (8*1256+exponent 2560)
    strong (index 2560 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2560 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2560 h 0) :=
  fresh rec2560 (by omega) (le_max_of_le_left (by omega))

theorem lower2624 :
    2^500 * shortcutStep^[8*61311] (3^(11*MixedLateSquare.grade 2624+5)-1) < source 2624 := by
  rw [show 8*61311 = 8*31 + 256*1915 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2624 :
    2^500 * shortcutStep^[8*1212] (3^(7*MixedLateSquare.grade 2624+6)-17) < source 2624 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2624 : receipt 2624 (8 * 61311 + exponent 2624) (8 * 1212 + exponent 2624) :=
  PureStrongReceipt4096.receipt_of_arms 2624 61311 1212 lower2624 upper2624

theorem new2624 :
    let h:=max (8*61311+exponent 2624) (8*1212+exponent 2624)
    strong (index 2624 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2624 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2624 h 0) :=
  fresh rec2624 (by omega) (le_max_of_le_left (by omega))

#print axioms new2560
#print axioms new2624

end CollatzConjecture.PureStrongReceiptsP
