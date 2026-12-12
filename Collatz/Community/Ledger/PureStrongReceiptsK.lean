import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 1856, 1920

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsK
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower1856 :
    2^500 * shortcutStep^[8*43641] (3^(11*MixedLateSquare.grade 1856+5)-1) < source 1856 := by
  rw [show 8*43641 = 8*25 + 256*1363 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1856 :
    2^500 * shortcutStep^[8*907] (3^(7*MixedLateSquare.grade 1856+6)-17) < source 1856 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1856 : receipt 1856 (8 * 43641 + exponent 1856) (8 * 907 + exponent 1856) :=
  PureStrongReceipt4096.receipt_of_arms 1856 43641 907 lower1856 upper1856

theorem new1856 :
    let h:=max (8*43641+exponent 1856) (8*907+exponent 1856)
    strong (index 1856 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1856 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1856 h 0) :=
  fresh rec1856 (by omega) (le_max_of_le_left (by omega))

theorem lower1920 :
    2^500 * shortcutStep^[8*45213] (3^(11*MixedLateSquare.grade 1920+5)-1) < source 1920 := by
  rw [show 8*45213 = 8*29 + 256*1412 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1920 :
    2^500 * shortcutStep^[8*1011] (3^(7*MixedLateSquare.grade 1920+6)-17) < source 1920 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1920 : receipt 1920 (8 * 45213 + exponent 1920) (8 * 1011 + exponent 1920) :=
  PureStrongReceipt4096.receipt_of_arms 1920 45213 1011 lower1920 upper1920

theorem new1920 :
    let h:=max (8*45213+exponent 1920) (8*1011+exponent 1920)
    strong (index 1920 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1920 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1920 h 0) :=
  fresh rec1920 (by omega) (le_max_of_le_left (by omega))

#print axioms new1856
#print axioms new1920

end CollatzConjecture.PureStrongReceiptsK
