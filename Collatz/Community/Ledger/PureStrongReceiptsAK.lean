import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4800

Minimal block counts (computed exactly); `rec4800` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4800` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAK
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4800 :
    2^500 * shortcutStep^[8*112715] (3^(11*MixedLateSquare.grade 4800+5)-1) < source 4800 := by
  rw [show 8*112715 = 8*11 + 256*3522 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4800 :
    2^500 * shortcutStep^[8*1830] (3^(7*MixedLateSquare.grade 4800+6)-17) < source 4800 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4800 : receipt 4800 (8 * 112715 + exponent 4800) (8 * 1830 + exponent 4800) :=
  PureStrongReceipt4096.receipt_of_arms 4800 112715 1830 lower4800 upper4800

theorem new4800 :
    let h:=max (8*112715+exponent 4800) (8*1830+exponent 4800)
    strong (index 4800 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4800 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4800 h 0) :=
  fresh rec4800 (by omega) (le_max_of_le_left (by omega))

#print axioms new4800

end CollatzConjecture.PureStrongReceiptsAK
