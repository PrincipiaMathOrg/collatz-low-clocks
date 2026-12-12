import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TowerJumpLevelThree
import Collatz.Community.Ledger.TowerJumpLevelFour

/-! # The main theorem of the one-family write-up (n-b0fc1b0af0, gap G1)

Consolidation only: one statement composing four landed equivalences, so that the write-up can cite a
single name. For `R = ReachesOne`,

  (∀ n > 0, R n) ↔ StepOn Residual4 ↔ LevelAt 3 R ↔ LevelAt 4 R ↔ ∀ u > 0, R (16u-1) → R (32u-1).

Sources: `TriplingFullHorizonResidual.r4_iff_collatz`, `TowerJumpLevelThree.collatz_iff_level`,
`TowerJumpLevelFour.collatz_iff_level`, `TowerJumpLevelFour.collatz_iff_binary`.

This restates the open link `StepOn Residual4`; it proves no link and asserts nothing about any
particular parent. -/

namespace CollatzConjecture.OneFamilyMainTheorem

/-- **Main theorem** of the one-family write-up: four Lean-equivalent forms of the conjecture. -/
theorem main :
    ((∀ n, 0 < n → ReachesOne n) ↔
        OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ DeepTowerJumpTwo.LevelAt 3 ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ DeepTowerJumpTwo.LevelAt 4 ReachesOne) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔
        ∀ u, 0 < u → ReachesOne (16*u-1) → ReachesOne (32*u-1)) :=
  ⟨TriplingFullHorizonResidual.r4_iff_collatz,
   TowerJumpLevelThree.collatz_iff_level,
   TowerJumpLevelFour.collatz_iff_level,
   TowerJumpLevelFour.collatz_iff_binary⟩

/-- The open statement in its smallest landed form implies the official conjecture's hypothesis form. -/
theorem collatz_of_binary
    (h : ∀ u, 0 < u → ReachesOne (16*u-1) → ReachesOne (32*u-1)) :
    ∀ n, 0 < n → ReachesOne n :=
  main.2.2.2.mpr h

#print axioms main
#print axioms collatz_of_binary

end CollatzConjecture.OneFamilyMainTheorem
