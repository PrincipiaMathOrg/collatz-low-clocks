import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 2688, 2752

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsQ
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower2688 :
    2^500 * shortcutStep^[8*63082] (3^(11*MixedLateSquare.grade 2688+5)-1) < source 2688 := by
  rw [show 8*63082 = 8*10 + 256*1971 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2688 :
    2^500 * shortcutStep^[8*1205] (3^(7*MixedLateSquare.grade 2688+6)-17) < source 2688 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2688 : receipt 2688 (8 * 63082 + exponent 2688) (8 * 1205 + exponent 2688) :=
  PureStrongReceipt4096.receipt_of_arms 2688 63082 1205 lower2688 upper2688

theorem new2688 :
    let h:=max (8*63082+exponent 2688) (8*1205+exponent 2688)
    strong (index 2688 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2688 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2688 h 0) :=
  fresh rec2688 (by omega) (le_max_of_le_left (by omega))

theorem lower2752 :
    2^500 * shortcutStep^[8*64403] (3^(11*MixedLateSquare.grade 2752+5)-1) < source 2752 := by
  rw [show 8*64403 = 8*19 + 256*2012 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2752 :
    2^500 * shortcutStep^[8*1168] (3^(7*MixedLateSquare.grade 2752+6)-17) < source 2752 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2752 : receipt 2752 (8 * 64403 + exponent 2752) (8 * 1168 + exponent 2752) :=
  PureStrongReceipt4096.receipt_of_arms 2752 64403 1168 lower2752 upper2752

theorem new2752 :
    let h:=max (8*64403+exponent 2752) (8*1168+exponent 2752)
    strong (index 2752 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2752 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2752 h 0) :=
  fresh rec2752 (by omega) (le_max_of_le_left (by omega))

#print axioms new2688
#print axioms new2752

end CollatzConjecture.PureStrongReceiptsQ
