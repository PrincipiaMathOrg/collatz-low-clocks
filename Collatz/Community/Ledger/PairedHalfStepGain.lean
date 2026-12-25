import Collatz.Community.Ledger.PairedVarianceOptimum

/-! Companion prep (lean-e, do-not-submit until delegated):
maximal paired-variance decrease and half-step gain.
d = sa - rho*sd; optimum reduction h=d decreases variance
by d^2; half-step h=d/2 already gains 3/4 of that.
Abstract reals only; identification/persistence not established. -/

namespace CollatzConjecture.PairedHalfStepGain

open CollatzConjecture.PairedMarginalTrichotomy

theorem var_sub_min (sa sd rho : ℝ) :
    (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd)
    - ((rho * sd) ^ 2 + sd ^ 2 - 2 * rho * (rho * sd) * sd)
    = (sa - rho * sd) ^ 2 := by ring

theorem half_step_gain (sa sd rho : ℝ) :
    ((sa - (sa - rho * sd) / 2) ^ 2 + sd ^ 2
      - 2 * rho * (sa - (sa - rho * sd) / 2) * sd)
    - (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd)
    = -3 / 4 * (sa - rho * sd) ^ 2 := by ring

theorem half_step_le_var (sa sd rho : ℝ) :
    (sa - (sa - rho * sd) / 2) ^ 2 + sd ^ 2
      - 2 * rho * (sa - (sa - rho * sd) / 2) * sd
    ≤ sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd := by
  have h := half_step_gain sa sd rho
  have hsq : (0:ℝ) ≤ (sa - rho * sd) ^ 2 := sq_nonneg _
  linarith

theorem optimum_gain (sa sd rho : ℝ) :
    ((rho * sd) ^ 2 + sd ^ 2 - 2 * rho * (rho * sd) * sd)
    - (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd)
    = -(sa - rho * sd) ^ 2 := by ring

end CollatzConjecture.PairedHalfStepGain
