import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 768, 896, 1152

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsC
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower768 :
    2^500 * shortcutStep^[8*18250] (3^(11*MixedLateSquare.grade 768+5)-1) < source 768 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper768 :
    2^500 * shortcutStep^[8*589] (3^(7*MixedLateSquare.grade 768+6)-17) < source 768 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec768 : receipt 768 (8 * 18250 + exponent 768) (8 * 589 + exponent 768) :=
  PureStrongReceipt4096.receipt_of_arms 768 18250 589 lower768 upper768

theorem new768 :
    let h:=max (8*18250+exponent 768) (8*589+exponent 768)
    strong (index 768 h 0) ∧ ¬HeightThreeResidualRank.covered (index 768 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 768 h 0) :=
  fresh rec768 (by omega) (le_max_of_le_left (by omega))

theorem lower896 :
    2^500 * shortcutStep^[8*21492] (3^(11*MixedLateSquare.grade 896+5)-1) < source 896 := by
  rw [show 8*21492 = 8*20 + 256*671 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper896 :
    2^500 * shortcutStep^[8*609] (3^(7*MixedLateSquare.grade 896+6)-17) < source 896 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec896 : receipt 896 (8 * 21492 + exponent 896) (8 * 609 + exponent 896) :=
  PureStrongReceipt4096.receipt_of_arms 896 21492 609 lower896 upper896

theorem new896 :
    let h:=max (8*21492+exponent 896) (8*609+exponent 896)
    strong (index 896 h 0) ∧ ¬HeightThreeResidualRank.covered (index 896 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 896 h 0) :=
  fresh rec896 (by omega) (le_max_of_le_left (by omega))

theorem lower1152 :
    2^500 * shortcutStep^[8*27601] (3^(11*MixedLateSquare.grade 1152+5)-1) < source 1152 := by
  rw [show 8*27601 = 8*17 + 256*862 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper1152 :
    2^500 * shortcutStep^[8*688] (3^(7*MixedLateSquare.grade 1152+6)-17) < source 1152 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec1152 : receipt 1152 (8 * 27601 + exponent 1152) (8 * 688 + exponent 1152) :=
  PureStrongReceipt4096.receipt_of_arms 1152 27601 688 lower1152 upper1152

theorem new1152 :
    let h:=max (8*27601+exponent 1152) (8*688+exponent 1152)
    strong (index 1152 h 0) ∧ ¬HeightThreeResidualRank.covered (index 1152 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 1152 h 0) :=
  fresh rec1152 (by omega) (le_max_of_le_left (by omega))

#print axioms new768
#print axioms new896
#print axioms new1152

end CollatzConjecture.PureStrongReceiptsC
