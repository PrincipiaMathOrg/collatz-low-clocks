import Collatz.Community.Ledger.PairedMarginalTrichotomy

/-! Companion to PairedMarginalTrichotomy (lean-e prep,
do-not-submit until delegated/taken): variance decomposition,
minimizer at sa = rho*sd, and the correct decrease criterion.
Reducing sa by h>0 strictly decreases the paired variance iff
h < 2*(sa - rho*sd) -- note the sign: this needs sa > rho*sd.
At h = 2*(sa - rho*sd) the variance is unchanged (mirror
point); beyond it, it increases. Persistence not established. -/

namespace CollatzConjecture.PairedVarianceOptimum

open CollatzConjecture.PairedMarginalTrichotomy

theorem paired_var_eq (sa sd rho : ℝ) :
    sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd
    = (sa - rho * sd) ^ 2 + (1 - rho ^ 2) * sd ^ 2 := by ring

theorem paired_var_nonneg {sa sd rho : ℝ} (hrho : |rho| ≤ 1) :
    0 ≤ sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd := by
  rw [paired_var_eq]
  have h1 : (0 : ℝ) ≤ 1 - rho ^ 2 := by
    have h2 : rho ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact hrho
    linarith
  positivity

theorem paired_var_min (sd rho sa : ℝ) :
    (rho * sd) ^ 2 + sd ^ 2 - 2 * rho * (rho * sd) * sd
    ≤ sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd := by
  rw [paired_var_eq, paired_var_eq]
  have h0 : (rho * sd - rho * sd : ℝ) ^ 2 = 0 := by ring
  have h : (0 : ℝ) ≤ (sa - rho * sd) ^ 2 := sq_nonneg _
  linarith

theorem marginal_decreases_iff {sa sd rho h : ℝ} (hh : 0 < h) :
    (sa - h) ^ 2 + sd ^ 2 - 2 * rho * (sa - h) * sd
      - (sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd) < 0
    ↔ h < 2 * (sa - rho * sd) := by
  rw [marginal_identity]
  have hfact : h ^ 2 - 2 * h * (sa - rho * sd)
      = h * (h - 2 * (sa - rho * sd)) := by ring
  rw [hfact]
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    have : (0 : ℝ) ≤ h * (h - 2 * (sa - rho * sd)) := by
      apply mul_nonneg hh.le; linarith
    linarith
  · intro hlt
    have : h * (h - 2 * (sa - rho * sd)) < 0 := by
      apply mul_neg_of_pos_of_neg hh; linarith
    exact this

theorem marginal_mirror_eq (sa sd rho : ℝ) :
    (sa - 2 * (sa - rho * sd)) ^ 2 + sd ^ 2
      - 2 * rho * (sa - 2 * (sa - rho * sd)) * sd
    = sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd := by ring

end CollatzConjecture.PairedVarianceOptimum
