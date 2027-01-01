import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4736

Minimal block counts (computed exactly); `rec4736` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4736` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAJ
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4736 :
    2^500 * shortcutStep^[8*110922] (3^(11*MixedLateSquare.grade 4736+5)-1) < source 4736 := by
  rw [show 8*110922 = 8*10 + 256*3466 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4736 :
    2^500 * shortcutStep^[8*1969] (3^(7*MixedLateSquare.grade 4736+6)-17) < source 4736 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4736 : receipt 4736 (8 * 110922 + exponent 4736) (8 * 1969 + exponent 4736) :=
  PureStrongReceipt4096.receipt_of_arms 4736 110922 1969 lower4736 upper4736

theorem new4736 :
    let h:=max (8*110922+exponent 4736) (8*1969+exponent 4736)
    strong (index 4736 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4736 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4736 h 0) :=
  fresh rec4736 (by omega) (le_max_of_le_left (by omega))

#print axioms new4736

end CollatzConjecture.PureStrongReceiptsAJ
