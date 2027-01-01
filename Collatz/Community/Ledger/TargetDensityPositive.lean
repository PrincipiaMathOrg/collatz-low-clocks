import Mathlib
import Collatz.Ledger.MazurPredecessorDensity

/-!
# Positive target density from Mazur predecessor mass

If the proportion of starts in `[1, N]` whose Collatz orbit reaches a target `y` (positive,
prime to `3`) converges, its limit is positive. The landed Mazur theorem
`positiveUnitPredecessorMass_fromMazur` supplies the eventual lower bound, so the corollary
`targetDensity_pos` has no hypothesis besides convergence.

This is a step toward Anton's pointwise positivity claim (n-11bdcbd5b3). The bridge from
positive hitting density to `q(y) > 0` is not formalized here.
-/

namespace CollatzConjecture.TargetDensityPositive

open Filter Topology

/-- An eventual positive lower bound on predecessor fractions forces any existing limiting
target density to be positive. -/
theorem targetDensity_pos_of_predecessorMass
    (hpred : PositiveUnitPredecessorMass)
    {y : ℕ} (hy : 0 < y) (hthree : ¬ 3 ∣ y)
    {d : ℝ}
    (hd : Tendsto (fun N : ℕ => predecessorFraction y N) atTop (𝓝 d)) :
    0 < d := by
  obtain ⟨δ, hδ, N₀, hmass⟩ := hpred y hy hthree
  have hlarge : ∀ᶠ N : ℕ in atTop, δ ≤ predecessorFraction y N :=
    Filter.eventually_atTop.mpr ⟨N₀, hmass⟩
  exact lt_of_lt_of_le hδ (ge_of_tendsto hd hlarge)

/-- Unconditional form: the hypothesis is the landed Mazur theorem. -/
theorem targetDensity_pos
    {y : ℕ} (hy : 0 < y) (hthree : ¬ 3 ∣ y)
    {d : ℝ}
    (hd : Tendsto (fun N : ℕ => predecessorFraction y N) atTop (𝓝 d)) :
    0 < d :=
  targetDensity_pos_of_predecessorMass positiveUnitPredecessorMass_fromMazur hy hthree hd

end CollatzConjecture.TargetDensityPositive

#print axioms CollatzConjecture.TargetDensityPositive.targetDensity_pos
