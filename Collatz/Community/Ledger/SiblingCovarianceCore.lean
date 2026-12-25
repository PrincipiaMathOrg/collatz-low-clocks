import Collatz.Community.Ledger.TraceWeightABeta

open Filter Topology

namespace CollatzConjecture.SiblingCovarianceCore

/- Abstract conditional core for lean-f9c995ce778b
(Sibling covariance tail block regime Hdiag, n-ae196966ec).

`rho s` is an abstract sibling covariance at scale `s`, `M s`
an abstract mean/residual ratio. Proved from stated hypotheses:
(1) signed cancellation: if `|rho s| ≤ exp (δ s * s)` with
    `δ → 0`, then for every `ε > 0` eventually
    `|rho s| ≤ exp (ε * s)` (`exp (o(s))` control);
(2) if additionally `|rho s| ≤ B s` with `B → 0`, then
    `rho → 0` (decorrelation conclusion);
(3) block form at scale `83 * s` as in Hdiag block regime.
NOT proved here: translate decorrelation at lag ±1094 mod 2187,
block range `83 ≤ j ≤ s-34`, M/Hmean/Hres identification, or
signed cancellation for actual quantities. Collatz not proved. -/

theorem eventually_abs_le_exp_of_defect {rho δ : ℕ → ℝ}
    (h : ∀ s, |rho s| ≤ Real.exp (δ s * s))
    (hδ : Tendsto δ atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, |rho s| ≤ Real.exp (ε * s) := by
  filter_upwards [hδ.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with s hs hs0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  exact le_trans (h s) (Real.exp_le_exp.mpr (by nlinarith [hs, hs']))

theorem tendsto_zero_of_abs_le {rho B : ℕ → ℝ}
    (h : ∀ s, |rho s| ≤ B s) (hB : Tendsto B atTop (nhds 0)) :
    Tendsto rho atTop (nhds 0) := by
  apply squeeze_zero_norm (a := B)
  · intro s
    rw [Real.norm_eq_abs]
    exact h s
  · exact hB

theorem block83_eventually_abs_le_exp {rho δ : ℕ → ℝ}
    (h : ∀ s, |rho s| ≤ Real.exp (δ s * (83 * s)))
    (hδ : Tendsto δ atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, |rho s| ≤ Real.exp (ε * (83 * s)) := by
  filter_upwards [hδ.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with s hs hs0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  exact le_trans (h s) (Real.exp_le_exp.mpr (by nlinarith [hs, hs']))

end CollatzConjecture.SiblingCovarianceCore
