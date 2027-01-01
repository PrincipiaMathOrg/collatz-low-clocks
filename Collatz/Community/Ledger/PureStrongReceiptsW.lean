import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 3456, 3520

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsW
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3456 :
    2^500 * shortcutStep^[8*81064] (3^(11*MixedLateSquare.grade 3456+5)-1) < source 3456 := by
  rw [show 8*81064 = 8*8 + 256*2533 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3456 :
    2^500 * shortcutStep^[8*1473] (3^(7*MixedLateSquare.grade 3456+6)-17) < source 3456 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3456 : receipt 3456 (8 * 81064 + exponent 3456) (8 * 1473 + exponent 3456) :=
  PureStrongReceipt4096.receipt_of_arms 3456 81064 1473 lower3456 upper3456

theorem new3456 :
    let h:=max (8*81064+exponent 3456) (8*1473+exponent 3456)
    strong (index 3456 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3456 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3456 h 0) :=
  fresh rec3456 (by omega) (le_max_of_le_left (by omega))

theorem lower3520 :
    2^500 * shortcutStep^[8*82522] (3^(11*MixedLateSquare.grade 3520+5)-1) < source 3520 := by
  rw [show 8*82522 = 8*26 + 256*2578 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3520 :
    2^500 * shortcutStep^[8*1504] (3^(7*MixedLateSquare.grade 3520+6)-17) < source 3520 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3520 : receipt 3520 (8 * 82522 + exponent 3520) (8 * 1504 + exponent 3520) :=
  PureStrongReceipt4096.receipt_of_arms 3520 82522 1504 lower3520 upper3520

theorem new3520 :
    let h:=max (8*82522+exponent 3520) (8*1504+exponent 3520)
    strong (index 3520 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3520 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3520 h 0) :=
  fresh rec3520 (by omega) (le_max_of_le_left (by omega))

#print axioms new3456
#print axioms new3520

end CollatzConjecture.PureStrongReceiptsW
