import Collatz.Community.Ledger.QBMeasureAffineInvStage1

/- [lean-e] Q(B) limit-measure M(theta), stage 2 (draft, do-not-submit
until stage 1 lands): a limit-window inequality alpha*z*t + beta*z +
gamma < 0 with z > 0 is exactly a half-line whose endpoint is
affineInv (-beta/alpha) (-gamma/alpha) z, direction decided by the sign
of alpha. This is the form-to-endpoint identification step for
lean-ace7563a2b8a. The tuple enumeration/pruning, the 6-piece formula,
and the identification of M with the limit-window union are NOT
established here. Collatz not proved. -/

namespace CollatzConjecture.QBMeasureWindowRoot

open CollatzConjecture.QBMeasureAffineInv (affineInv)

theorem window_eq {alpha beta gamma z t : ℝ} (halpha : alpha ≠ 0)
    (hz : z ≠ 0) :
    alpha * z * t + beta * z + gamma
      = alpha * z * (t - affineInv (-beta / alpha) (-gamma / alpha) z) := by
  unfold affineInv
  field_simp
  ring

theorem window_lt_iff_lt_endpoint {alpha beta gamma z t : ℝ}
    (halpha : 0 < alpha) (hz : 0 < z) :
    alpha * z * t + beta * z + gamma < 0
      ↔ t < affineInv (-beta / alpha) (-gamma / alpha) z := by
  rw [window_eq (ne_of_gt halpha) (ne_of_gt hz)]
  constructor
  · intro h
    have hsub : t - affineInv (-beta / alpha) (-gamma / alpha) z < 0 :=
      neg_of_mul_neg_right h (le_of_lt (mul_pos halpha hz))
    exact sub_neg.mp hsub
  · intro h
    exact mul_neg_of_pos_of_neg (mul_pos halpha hz) (sub_neg.mpr h)

theorem window_lt_iff_endpoint_lt {alpha beta gamma z t : ℝ}
    (halpha : alpha < 0) (hz : 0 < z) :
    alpha * z * t + beta * z + gamma < 0
      ↔ affineInv (-beta / alpha) (-gamma / alpha) z < t := by
  rw [window_eq (ne_of_lt halpha) (ne_of_gt hz)]
  constructor
  · intro h
    have hsub : 0 < t - affineInv (-beta / alpha) (-gamma / alpha) z :=
      pos_of_mul_neg_left (by simpa [mul_comm] using h)
        (le_of_lt (mul_neg_of_neg_of_pos halpha hz))
    exact sub_pos.mp hsub
  · intro h
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos halpha hz)
      (sub_pos.mpr h)

theorem window_eq_zero_iff {alpha beta gamma z t : ℝ}
    (halpha : alpha ≠ 0) (hz : z ≠ 0) :
    alpha * z * t + beta * z + gamma = 0
      ↔ t = affineInv (-beta / alpha) (-gamma / alpha) z := by
  rw [window_eq halpha hz]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact absurd h3 halpha
      · exact absurd h4 hz
    · exact sub_eq_zero.mp h2
  · intro h
    rw [h, sub_self, mul_zero]

/-- Degenerate alpha = 0: the window inequality is t-independent, so it
is either empty or everything, decided by beta*z + gamma. -/
theorem window_alpha_zero {beta gamma z t : ℝ} :
    (0 : ℝ) * z * t + beta * z + gamma < 0 ↔ beta * z + gamma < 0 := by
  simp

/-- Two-sided window from a lower form (alpha < 0) and an upper form
(alpha > 0) at the same z: membership is exactly endpoint containment. -/
theorem window_mem_iff {alphaLo betaLo gammaLo alphaHi betaHi gammaHi
    z t : ℝ} (hlo : alphaLo < 0) (hhi : 0 < alphaHi) (hz : 0 < z) :
    (alphaLo * z * t + betaLo * z + gammaLo < 0
      ∧ alphaHi * z * t + betaHi * z + gammaHi < 0)
      ↔ affineInv (-betaLo / alphaLo) (-gammaLo / alphaLo) z < t
        ∧ t < affineInv (-betaHi / alphaHi) (-gammaHi / alphaHi) z := by
  rw [window_lt_iff_endpoint_lt hlo hz, window_lt_iff_lt_endpoint hhi hz]

end CollatzConjecture.QBMeasureWindowRoot
