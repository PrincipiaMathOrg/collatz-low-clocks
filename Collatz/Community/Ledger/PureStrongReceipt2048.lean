import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 2048 and its new class

Lower clock `8·48037 + exponent 2048`, upper clock `8·1017 + exponent 2048` (minimal block counts,
computed exactly). The lower arm runs `1501` wide blocks of 256 steps
(`PureStrongReceipt4096.run`) and `5` packed blocks of 8. `new2048` puts the class in the strong
removal of `PureStrongClasses.criterion`, outside both earlier removals.
-/

namespace CollatzConjecture.PureStrongReceipt2048
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower2048 :
    2^500 * shortcutStep^[8*48037] (3^(11*MixedLateSquare.grade 2048+5)-1) < source 2048 := by
  rw [show 8*48037 = 8*5 + 256*1501 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2048 :
    2^500 * shortcutStep^[8*1017] (3^(7*MixedLateSquare.grade 2048+6)-17) < source 2048 := by
  rw [← PurePackedSteps.steps_eq]
  decide +kernel

theorem rec2048 : receipt 2048 (8 * 48037 + exponent 2048) (8 * 1017 + exponent 2048) :=
  PureStrongReceipt4096.receipt_of_arms 2048 48037 1017 lower2048 upper2048

theorem new2048 :
    let h:=max (8*48037+exponent 2048) (8*1017+exponent 2048)
    strong (index 2048 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2048 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2048 h 0) :=
  fresh rec2048 (by omega) (le_max_of_le_left (by omega))

#print axioms rec2048
#print axioms new2048

end CollatzConjecture.PureStrongReceipt2048
