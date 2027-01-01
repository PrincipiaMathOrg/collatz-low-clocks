import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 3968, 4032

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAA
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3968 :
    2^500 * shortcutStep^[8*92464] (3^(11*MixedLateSquare.grade 3968+5)-1) < source 3968 := by
  rw [show 8*92464 = 8*16 + 256*2889 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3968 :
    2^500 * shortcutStep^[8*1625] (3^(7*MixedLateSquare.grade 3968+6)-17) < source 3968 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3968 : receipt 3968 (8 * 92464 + exponent 3968) (8 * 1625 + exponent 3968) :=
  PureStrongReceipt4096.receipt_of_arms 3968 92464 1625 lower3968 upper3968

theorem new3968 :
    let h:=max (8*92464+exponent 3968) (8*1625+exponent 3968)
    strong (index 3968 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3968 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3968 h 0) :=
  fresh rec3968 (by omega) (le_max_of_le_left (by omega))

theorem lower4032 :
    2^500 * shortcutStep^[8*94661] (3^(11*MixedLateSquare.grade 4032+5)-1) < source 4032 := by
  rw [show 8*94661 = 8*5 + 256*2958 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4032 :
    2^500 * shortcutStep^[8*1677] (3^(7*MixedLateSquare.grade 4032+6)-17) < source 4032 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4032 : receipt 4032 (8 * 94661 + exponent 4032) (8 * 1677 + exponent 4032) :=
  PureStrongReceipt4096.receipt_of_arms 4032 94661 1677 lower4032 upper4032

theorem new4032 :
    let h:=max (8*94661+exponent 4032) (8*1677+exponent 4032)
    strong (index 4032 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4032 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4032 h 0) :=
  fresh rec4032 (by omega) (le_max_of_le_left (by omega))

#print axioms new3968
#print axioms new4032

end CollatzConjecture.PureStrongReceiptsAA
