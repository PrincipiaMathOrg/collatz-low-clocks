import Mathlib

/-!
# E_peak unified coverage (abstract corollary core)

Corollaries of the unified E_peak coverage statement, from the
regime facts as explicit hypotheses: the `E` sandwich
`min(Epair,Eae) - 5/(4V) <= E <= Epair` (and `E <= Eae` when
`aE > 0`), theta_pair / theta_AE bounds, `q > 20` pair-only,
`theta < 301/100` in the small-`i` regime under an explicit
`q` lower bound, and the deficit bound
`f - E <= 31/(10V) + 715/(10000 Uc)` from `theta = (f-E)V`,
`w = Uc/V`.

Scope: gap-line closed forms, sign facts `aA < 0 < aD`,
`i`-regime sign of `aE`, theta_pair decomposition, and remainder
bounds in situ are explicit consumer hypotheses, not proved here.
No census/gamma/persistence claim.
-/

namespace EPeakUnifiedCoverage

/-- E sandwich from the two upper bounds and the lower bound. -/
theorem E_sandwich {E Epair Eae V aE : ℝ}
    (hlo : min Epair Eae - 5 / (4 * V) ≤ E)
    (hpair : E ≤ Epair)
    (hae : 0 < aE → E ≤ Eae) :
    min Epair Eae - 5 / (4 * V) ≤ E ∧ E ≤ Epair ∧
      (0 < aE → E ≤ Eae) :=
  ⟨hlo, hpair, hae⟩

/-- q > 20 pair-only: theta_AE is far below theta_pair, so the
max is theta_pair. -/
theorem q_gt_20_pair_only {theta thetaPair thetaAE q rem w : ℝ}
    (htheta : theta = max thetaPair thetaAE)
    (hpair : 14925 / 10000 < thetaPair)
    (hAE : thetaAE = 3 - 3 * q / 8 + rem)
    (hq : 20 < q) (hw : 1 ≤ w)
    (hrem : rem ≤ 699 / (10000 * w)) :
    theta = thetaPair := by
  have hrem' : rem ≤ 699 / 10000 := by
    have h1 : 699 / (10000 * w) ≤ 699 / 10000 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith [hw]
    linarith
  rw [htheta]
  apply max_eq_left
  rw [hAE]
  linarith [hpair, hq, hrem']

/-- Small-i regime theta bound under explicit q lower bound. -/
theorem theta_lt_301 {theta thetaPair thetaAE q rem w : ℝ}
    (htheta : theta = max thetaPair thetaAE)
    (hpair : thetaPair < 3 / 2 + 715 / (10000 * w))
    (hAE : thetaAE = 3 - 3 * q / 8 + rem)
    (hq : 16 / 100 ≤ q) (hw : 1 ≤ w)
    (hrem : rem ≤ 699 / (10000 * w)) :
    theta < 301 / 100 := by
  have hrem' : rem ≤ 699 / 10000 := by
    have h1 : 699 / (10000 * w) ≤ 699 / 10000 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith [hw]
    linarith
  have hpair' : thetaPair < 301 / 100 := by
    have h1 : 715 / (10000 * w) ≤ 715 / 10000 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith [hw]
    linarith [hpair, h1]
  rw [htheta]
  rcases le_total thetaPair thetaAE with hle | hle
  · rw [max_eq_right hle, hAE]; linarith [hq, hrem']
  · rw [max_eq_left hle]; exact hpair'

/-- Deficit bound from the theta bound and `w = Uc / V`. -/
theorem deficit_le {theta f E V Uc w : ℝ}
    (hV : 0 < V) (hUc : 0 < Uc) (hw : w = Uc / V)
    (htheta : theta = (f - E) * V)
    (hbound : theta ≤ 31 / 10 + 715 / (10000 * w)) :
    f - E ≤ 31 / (10 * V) + 715 / (10000 * Uc) := by
  have hwV : w * V = Uc := by
    rw [hw]; field_simp
  have h1 : (f - E) * V ≤ (31 / (10 * V) + 715 / (10000 * Uc)) * V := by
    have h2 : (31 / (10 * V) + 715 / (10000 * Uc)) * V
        = 31 / 10 + 715 / (10000 * w) := by
      have hw0 : w ≠ 0 := by
        rw [hw]
        exact div_ne_zero hUc.ne' hV.ne'
      field_simp [hw0]
      rw [← hwV]
      field_simp [hw0]
    rw [h2, ← htheta]
    exact hbound
  exact le_of_mul_le_mul_right h1 hV

end EPeakUnifiedCoverage
