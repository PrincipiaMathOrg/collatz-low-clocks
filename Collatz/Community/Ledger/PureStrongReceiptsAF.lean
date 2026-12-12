import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4480

Minimal block counts (computed exactly); `rec4480` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4480` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAF
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4480 :
    2^500 * shortcutStep^[8*103879] (3^(11*MixedLateSquare.grade 4480+5)-1) < source 4480 := by
  rw [show 8*103879 = 8*7 + 256*3246 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4480 :
    2^500 * shortcutStep^[8*1894] (3^(7*MixedLateSquare.grade 4480+6)-17) < source 4480 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4480 : receipt 4480 (8 * 103879 + exponent 4480) (8 * 1894 + exponent 4480) :=
  PureStrongReceipt4096.receipt_of_arms 4480 103879 1894 lower4480 upper4480

theorem new4480 :
    let h:=max (8*103879+exponent 4480) (8*1894+exponent 4480)
    strong (index 4480 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4480 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4480 h 0) :=
  fresh rec4480 (by omega) (le_max_of_le_left (by omega))

#print axioms new4480

end CollatzConjecture.PureStrongReceiptsAF
