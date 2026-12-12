import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipts at t = 800, 864, 928, 992

Minimal block counts (computed exactly); each `rec t` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new t` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. Long lower arms use the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsH
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower800 :
    2^500 * shortcutStep^[8*19196] (3^(11*MixedLateSquare.grade 800+5)-1) < source 800 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem upper800 :
    2^500 * shortcutStep^[8*584] (3^(7*MixedLateSquare.grade 800+6)-17) < source 800 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec800 : receipt 800 (8 * 19196 + exponent 800) (8 * 584 + exponent 800) :=
  PureStrongReceipt4096.receipt_of_arms 800 19196 584 lower800 upper800

theorem new800 :
    let h:=max (8*19196+exponent 800) (8*584+exponent 800)
    strong (index 800 h 0) ∧ ¬HeightThreeResidualRank.covered (index 800 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 800 h 0) :=
  fresh rec800 (by omega) (le_max_of_le_left (by omega))

theorem lower864 :
    2^500 * shortcutStep^[8*20989] (3^(11*MixedLateSquare.grade 864+5)-1) < source 864 := by
  rw [show 8*20989 = 8*29 + 256*655 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper864 :
    2^500 * shortcutStep^[8*537] (3^(7*MixedLateSquare.grade 864+6)-17) < source 864 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec864 : receipt 864 (8 * 20989 + exponent 864) (8 * 537 + exponent 864) :=
  PureStrongReceipt4096.receipt_of_arms 864 20989 537 lower864 upper864

theorem new864 :
    let h:=max (8*20989+exponent 864) (8*537+exponent 864)
    strong (index 864 h 0) ∧ ¬HeightThreeResidualRank.covered (index 864 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 864 h 0) :=
  fresh rec864 (by omega) (le_max_of_le_left (by omega))

theorem lower928 :
    2^500 * shortcutStep^[8*22354] (3^(11*MixedLateSquare.grade 928+5)-1) < source 928 := by
  rw [show 8*22354 = 8*18 + 256*698 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper928 :
    2^500 * shortcutStep^[8*638] (3^(7*MixedLateSquare.grade 928+6)-17) < source 928 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec928 : receipt 928 (8 * 22354 + exponent 928) (8 * 638 + exponent 928) :=
  PureStrongReceipt4096.receipt_of_arms 928 22354 638 lower928 upper928

theorem new928 :
    let h:=max (8*22354+exponent 928) (8*638+exponent 928)
    strong (index 928 h 0) ∧ ¬HeightThreeResidualRank.covered (index 928 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 928 h 0) :=
  fresh rec928 (by omega) (le_max_of_le_left (by omega))

theorem lower992 :
    2^500 * shortcutStep^[8*23764] (3^(11*MixedLateSquare.grade 992+5)-1) < source 992 := by
  rw [show 8*23764 = 8*20 + 256*742 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper992 :
    2^500 * shortcutStep^[8*676] (3^(7*MixedLateSquare.grade 992+6)-17) < source 992 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec992 : receipt 992 (8 * 23764 + exponent 992) (8 * 676 + exponent 992) :=
  PureStrongReceipt4096.receipt_of_arms 992 23764 676 lower992 upper992

theorem new992 :
    let h:=max (8*23764+exponent 992) (8*676+exponent 992)
    strong (index 992 h 0) ∧ ¬HeightThreeResidualRank.covered (index 992 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 992 h 0) :=
  fresh rec992 (by omega) (le_max_of_le_left (by omega))

#print axioms new800
#print axioms new864
#print axioms new928
#print axioms new992

end CollatzConjecture.PureStrongReceiptsH
