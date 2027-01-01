import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 3000 and its new class

Lower clock `8·70185 + exponent 3000`, upper clock `8·1307 + exponent 3000` (minimal block counts,
computed exactly). The lower arm runs `2193` wide blocks of 256 steps
(`PureStrongReceipt4096.run`) and `9` packed blocks of 8. `new3000` puts the class in the strong
removal of `PureStrongClasses.criterion`, outside both earlier removals.
-/

namespace CollatzConjecture.PureStrongReceipt3000
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3000 :
    2^500 * shortcutStep^[8*70185] (3^(11*MixedLateSquare.grade 3000+5)-1) < source 3000 := by
  rw [show 8*70185 = 8*9 + 256*2193 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3000 :
    2^500 * shortcutStep^[8*1307] (3^(7*MixedLateSquare.grade 3000+6)-17) < source 3000 := by
  rw [← PurePackedSteps.steps_eq]
  decide +kernel

theorem rec3000 : receipt 3000 (8 * 70185 + exponent 3000) (8 * 1307 + exponent 3000) :=
  PureStrongReceipt4096.receipt_of_arms 3000 70185 1307 lower3000 upper3000

theorem new3000 :
    let h:=max (8*70185+exponent 3000) (8*1307+exponent 3000)
    strong (index 3000 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3000 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3000 h 0) :=
  fresh rec3000 (by omega) (le_max_of_le_left (by omega))

#print axioms rec3000
#print axioms new3000

end CollatzConjecture.PureStrongReceipt3000
