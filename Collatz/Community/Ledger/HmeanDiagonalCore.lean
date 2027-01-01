import Collatz.Community.Ledger.TraceWeightABeta

open Filter Topology

namespace CollatzConjecture.HmeanDiagonalCore

/- Abstract conditional core for lean-bcc3d98768ca
(Hmean Hres diagonal scale coarse residual, n-e88bf91735).

`R s` is an abstract diagonal-scale ratio
(`kappa_mean / kappa_res` shape) and `δ s` an abstract coherence /
decorrelation defect. Proved from the stated hypotheses alone:
(1) if `R s ≤ exp (δ s * s)` with `δ → 0`, then `R` is
    `exp (o(s))`: for every `ε > 0`, eventually
    `R s ≤ exp (ε * s)`;
(2) two-sided version with `|log (R s)| ≤ δ s * s` gives
    eventually `exp (-ε * s) ≤ R s ≤ exp (ε * s)` for `R s > 0`;
(3) block form: the same conclusion at block scale `83 * s`
    from a defect bound at that scale.
NOT proved here: Aw coherence, sibling decorrelation, the
identification of `R/δ` with Hmean/Hres quantities, or any
pointwise Xi statement. Collatz is not proved. -/

theorem eventually_le_exp_of_defect {R δ : ℕ → ℝ}
    (hR : ∀ s, R s ≤ Real.exp (δ s * s))
    (hδ : Tendsto δ atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, R s ≤ Real.exp (ε * s) := by
  filter_upwards [hδ.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with s hs hs0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  exact le_trans (hR s)
    (Real.exp_le_exp.mpr (by nlinarith [hs, hs']))

theorem eventually_exp_bounds_of_abs_log_le {R δ : ℕ → ℝ}
    (hRpos : ∀ s, 0 < R s)
    (hR : ∀ s, |Real.log (R s)| ≤ δ s * s)
    (hδ : Tendsto δ atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      Real.exp (-ε * s) ≤ R s ∧ R s ≤ Real.exp (ε * s) := by
  filter_upwards [hδ.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with s hs hs0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  have habs := abs_le.mp (hR s)
  have hup : Real.log (R s) ≤ ε * s := by nlinarith [habs.2, hs, hs']
  have hlo : -ε * s ≤ Real.log (R s) := by nlinarith [habs.1, hs, hs']
  constructor
  · calc Real.exp (-ε * s) ≤ Real.exp (Real.log (R s)) :=
        Real.exp_le_exp.mpr hlo
      _ = R s := Real.exp_log (hRpos s)
  · calc R s = Real.exp (Real.log (R s)) := (Real.exp_log (hRpos s)).symm
      _ ≤ Real.exp (ε * s) := Real.exp_le_exp.mpr hup

theorem block83_eventually_le_exp {R δ : ℕ → ℝ}
    (hR : ∀ s, R s ≤ Real.exp (δ s * (83 * s)))
    (hδ : Tendsto δ atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, R s ≤ Real.exp (ε * (83 * s)) := by
  filter_upwards [hδ.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with s hs hs0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  exact le_trans (hR s)
    (Real.exp_le_exp.mpr (by nlinarith [hs, hs']))

end CollatzConjecture.HmeanDiagonalCore
