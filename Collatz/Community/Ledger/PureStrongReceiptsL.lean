import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 1984, 2112

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsL
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower1984 :
    2^500 * shortcutStep^[8*46623] (3^(11*MixedLateSquare.grade 1984+5)-1) < source 1984 := by
  rw [show 8*46623 = 8*31 + 256*1456 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1984 :
    2^500 * shortcutStep^[8*1008] (3^(7*MixedLateSquare.grade 1984+6)-17) < source 1984 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1984 : receipt 1984 (8 * 46623 + exponent 1984) (8 * 1008 + exponent 1984) :=
  PureStrongReceipt4096.receipt_of_arms 1984 46623 1008 lower1984 upper1984

theorem new1984 :
    let h:=max (8*46623+exponent 1984) (8*1008+exponent 1984)
    strong (index 1984 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1984 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1984 h 0) :=
  fresh rec1984 (by omega) (le_max_of_le_left (by omega))

theorem lower2112 :
    2^500 * shortcutStep^[8*49850] (3^(11*MixedLateSquare.grade 2112+5)-1) < source 2112 := by
  rw [show 8*49850 = 8*26 + 256*1557 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper2112 :
    2^500 * shortcutStep^[8*1020] (3^(7*MixedLateSquare.grade 2112+6)-17) < source 2112 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec2112 : receipt 2112 (8 * 49850 + exponent 2112) (8 * 1020 + exponent 2112) :=
  PureStrongReceipt4096.receipt_of_arms 2112 49850 1020 lower2112 upper2112

theorem new2112 :
    let h:=max (8*49850+exponent 2112) (8*1020+exponent 2112)
    strong (index 2112 h 0) ∧ ¬HeightThreeResidualRank.covered (index 2112 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 2112 h 0) :=
  fresh rec2112 (by omega) (le_max_of_le_left (by omega))

#print axioms new1984
#print axioms new2112

end CollatzConjecture.PureStrongReceiptsL
