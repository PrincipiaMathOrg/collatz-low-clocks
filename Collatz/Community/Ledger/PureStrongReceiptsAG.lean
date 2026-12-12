import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4544

Minimal block counts (computed exactly); `rec4544` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4544` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAG
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4544 :
    2^500 * shortcutStep^[8*106452] (3^(11*MixedLateSquare.grade 4544+5)-1) < source 4544 := by
  rw [show 8*106452 = 8*20 + 256*3326 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4544 :
    2^500 * shortcutStep^[8*1776] (3^(7*MixedLateSquare.grade 4544+6)-17) < source 4544 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4544 : receipt 4544 (8 * 106452 + exponent 4544) (8 * 1776 + exponent 4544) :=
  PureStrongReceipt4096.receipt_of_arms 4544 106452 1776 lower4544 upper4544

theorem new4544 :
    let h:=max (8*106452+exponent 4544) (8*1776+exponent 4544)
    strong (index 4544 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4544 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4544 h 0) :=
  fresh rec4544 (by omega) (le_max_of_le_left (by omega))

#print axioms new4544

end CollatzConjecture.PureStrongReceiptsAG
