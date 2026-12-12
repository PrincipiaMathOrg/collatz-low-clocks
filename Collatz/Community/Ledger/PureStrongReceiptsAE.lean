import Collatz.Community.Ledger.PureStrongReceipt4096

/-!
# Strong pure receipt at t = 4416

Minimal block counts (computed exactly); `rec4416` is a current-price receipt
(`PureCurrentCylinder.receipt`), and `new4416` puts its whole class in the strong removal of
`PureStrongClasses.criterion`, outside both earlier removals. The lower arm uses the 256-step
blocks of `PureStrongReceipt4096.run`.
-/

namespace CollatzConjecture.PureStrongReceiptsAE
open Function MixedLateSquare PureCurrentCylinder PureStrongClasses
set_option maxRecDepth 64000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000

theorem lower4416 :
    2^500 * shortcutStep^[8*103201] (3^(11*MixedLateSquare.grade 4416+5)-1) < source 4416 := by
  rw [show 8*103201 = 8*1 + 256*3225 by norm_num, iterate_add_apply, ← PureStrongReceipt4096.run_eq,
    ← PurePackedSteps.steps_eq]
  decide +kernel

theorem upper4416 :
    2^500 * shortcutStep^[8*1836] (3^(7*MixedLateSquare.grade 4416+6)-17) < source 4416 := by
  rw [← PurePackedSteps.steps_eq]; decide +kernel

theorem rec4416 : receipt 4416 (8 * 103201 + exponent 4416) (8 * 1836 + exponent 4416) :=
  PureStrongReceipt4096.receipt_of_arms 4416 103201 1836 lower4416 upper4416

theorem new4416 :
    let h:=max (8*103201+exponent 4416) (8*1836+exponent 4416)
    strong (index 4416 h 0) ∧ ¬HeightThreeResidualRank.covered (index 4416 h 0) ∧
      ¬PureCurrentResidualRank.covered (index 4416 h 0) :=
  fresh rec4416 (by omega) (le_max_of_le_left (by omega))

#print axioms new4416

end CollatzConjecture.PureStrongReceiptsAE
