import Mathlib.Tactic

namespace CollatzConjecture.TerminalCostConditional

theorem density_bound {n bound X density : ℚ}
    (hcost : n ≤ bound)
    (hdensity : density ≤ n / X)
    (hX : 0 < X) :
    density ≤ bound / X := by
  refine le_trans hdensity ?_
  exact div_le_div_of_nonneg_right hcost (le_of_lt hX)

end CollatzConjecture.TerminalCostConditional
