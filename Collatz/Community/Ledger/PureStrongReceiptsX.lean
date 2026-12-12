import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 3584, 3648

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsX
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3584 :
    2^500 * shortcutStep^[8*83749] (3^(11*MixedLateSquare.grade 3584+5)-1) < source 3584 := by
  rw [show 8*83749 = 8*5 + 256*2617 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3584 :
    2^500 * shortcutStep^[8*1582] (3^(7*MixedLateSquare.grade 3584+6)-17) < source 3584 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3584 : receipt 3584 (8 * 83749 + exponent 3584) (8 * 1582 + exponent 3584) :=
  PureStrongReceipt4096.receipt_of_arms 3584 83749 1582 lower3584 upper3584

theorem new3584 :
    let h:=max (8*83749+exponent 3584) (8*1582+exponent 3584)
    strong (index 3584 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3584 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3584 h 0) :=
  fresh rec3584 (by omega) (le_max_of_le_left (by omega))

theorem lower3648 :
    2^500 * shortcutStep^[8*85160] (3^(11*MixedLateSquare.grade 3648+5)-1) < source 3648 := by
  rw [show 8*85160 = 8*8 + 256*2661 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3648 :
    2^500 * shortcutStep^[8*1528] (3^(7*MixedLateSquare.grade 3648+6)-17) < source 3648 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3648 : receipt 3648 (8 * 85160 + exponent 3648) (8 * 1528 + exponent 3648) :=
  PureStrongReceipt4096.receipt_of_arms 3648 85160 1528 lower3648 upper3648

theorem new3648 :
    let h:=max (8*85160+exponent 3648) (8*1528+exponent 3648)
    strong (index 3648 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3648 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3648 h 0) :=
  fresh rec3648 (by omega) (le_max_of_le_left (by omega))

#print axioms new3584
#print axioms new3648

end CollatzConjecture.PureStrongReceiptsX
