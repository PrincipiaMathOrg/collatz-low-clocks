import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4672

Minimal block counts (computed exactly); `rec4672` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4672` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAI
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4672 :
    2^500 * shortcutStep^[8*108868] (3^(11*MixedLateSquare.grade 4672+5)-1) < source 4672 := by
  rw [show 8*108868 = 8*4 + 256*3402 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4672 :
    2^500 * shortcutStep^[8*1947] (3^(7*MixedLateSquare.grade 4672+6)-17) < source 4672 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4672 : receipt 4672 (8 * 108868 + exponent 4672) (8 * 1947 + exponent 4672) :=
  PureStrongReceipt4096.receipt_of_arms 4672 108868 1947 lower4672 upper4672

theorem new4672 :
    let h:=max (8*108868+exponent 4672) (8*1947+exponent 4672)
    strong (index 4672 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4672 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4672 h 0) :=
  fresh rec4672 (by omega) (le_max_of_le_left (by omega))

#print axioms new4672

end CollatzConjecture.PureStrongReceiptsAI
