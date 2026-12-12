import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 3840, 3904

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsZ
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower3840 :
    2^500 * shortcutStep^[8*90122] (3^(11*MixedLateSquare.grade 3840+5)-1) < source 3840 := by
  rw [show 8*90122 = 8*10 + 256*2816 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3840 :
    2^500 * shortcutStep^[8*1631] (3^(7*MixedLateSquare.grade 3840+6)-17) < source 3840 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3840 : receipt 3840 (8 * 90122 + exponent 3840) (8 * 1631 + exponent 3840) :=
  PureStrongReceipt4096.receipt_of_arms 3840 90122 1631 lower3840 upper3840

theorem new3840 :
    let h:=max (8*90122+exponent 3840) (8*1631+exponent 3840)
    strong (index 3840 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3840 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3840 h 0) :=
  fresh rec3840 (by omega) (le_max_of_le_left (by omega))

theorem lower3904 :
    2^500 * shortcutStep^[8*91982] (3^(11*MixedLateSquare.grade 3904+5)-1) < source 3904 := by
  rw [show 8*91982 = 8*14 + 256*2874 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper3904 :
    2^500 * shortcutStep^[8*1672] (3^(7*MixedLateSquare.grade 3904+6)-17) < source 3904 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec3904 : receipt 3904 (8 * 91982 + exponent 3904) (8 * 1672 + exponent 3904) :=
  PureStrongReceipt4096.receipt_of_arms 3904 91982 1672 lower3904 upper3904

theorem new3904 :
    let h:=max (8*91982+exponent 3904) (8*1672+exponent 3904)
    strong (index 3904 h 0) ∧ ¬HeightThreeResidualRank.covered (index 3904 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 3904 h 0) :=
  fresh rec3904 (by omega) (le_max_of_le_left (by omega))

#print axioms new3840
#print axioms new3904

end CollatzConjecture.PureStrongReceiptsZ
