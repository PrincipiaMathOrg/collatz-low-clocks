import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4608

Minimal block counts (computed exactly); `rec4608` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4608` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAH
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4608 :
    2^500 * shortcutStep^[8*107916] (3^(11*MixedLateSquare.grade 4608+5)-1) < source 4608 := by
  rw [show 8*107916 = 8*12 + 256*3372 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4608 :
    2^500 * shortcutStep^[8*1925] (3^(7*MixedLateSquare.grade 4608+6)-17) < source 4608 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4608 : receipt 4608 (8 * 107916 + exponent 4608) (8 * 1925 + exponent 4608) :=
  PureStrongReceipt4096.receipt_of_arms 4608 107916 1925 lower4608 upper4608

theorem new4608 :
    let h:=max (8*107916+exponent 4608) (8*1925+exponent 4608)
    strong (index 4608 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4608 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4608 h 0) :=
  fresh rec4608 (by omega) (le_max_of_le_left (by omega))

#print axioms new4608

end CollatzConjecture.PureStrongReceiptsAH
