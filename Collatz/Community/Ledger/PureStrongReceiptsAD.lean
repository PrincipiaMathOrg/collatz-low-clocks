import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4352

Minimal block counts (computed exactly); `rec4352` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4352` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAD
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4352 :
    2^500 * shortcutStep^[8*101274] (3^(11*MixedLateSquare.grade 4352+5)-1) < source 4352 := by
  rw [show 8*101274 = 8*26 + 256*3164 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4352 :
    2^500 * shortcutStep^[8*1797] (3^(7*MixedLateSquare.grade 4352+6)-17) < source 4352 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4352 : receipt 4352 (8 * 101274 + exponent 4352) (8 * 1797 + exponent 4352) :=
  PureStrongReceipt4096.receipt_of_arms 4352 101274 1797 lower4352 upper4352

theorem new4352 :
    let h:=max (8*101274+exponent 4352) (8*1797+exponent 4352)
    strong (index 4352 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4352 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4352 h 0) :=
  fresh rec4352 (by omega) (le_max_of_le_left (by omega))

#print axioms new4352

end CollatzConjecture.PureStrongReceiptsAD
