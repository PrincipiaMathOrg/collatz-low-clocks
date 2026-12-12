import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4288

Minimal block counts (computed exactly); `rec4288` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4288` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAC
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4288 :
    2^500 * shortcutStep^[8*100059] (3^(11*MixedLateSquare.grade 4288+5)-1) < source 4288 := by
  rw [show 8*100059 = 8*27 + 256*3126 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4288 :
    2^500 * shortcutStep^[8*1738] (3^(7*MixedLateSquare.grade 4288+6)-17) < source 4288 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4288 : receipt 4288 (8 * 100059 + exponent 4288) (8 * 1738 + exponent 4288) :=
  PureStrongReceipt4096.receipt_of_arms 4288 100059 1738 lower4288 upper4288

theorem new4288 :
    let h:=max (8*100059+exponent 4288) (8*1738+exponent 4288)
    strong (index 4288 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4288 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4288 h 0) :=
  fresh rec4288 (by omega) (le_max_of_le_left (by omega))

#print axioms new4288

end CollatzConjecture.PureStrongReceiptsAC
