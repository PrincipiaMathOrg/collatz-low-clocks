import Mathlib.Tactic

namespace CcollGridEnclosureArithmetic

theorem grid_enclosure {gridMax err supBound : ℝ}
    (hgrid : gridMax ≤ 207 / 100000) (herr : err ≤ 203 / 100000)
    (hsup : supBound ≤ gridMax + err) : supBound ≤ 41 / 10000 := by
  linarith

theorem lipschitz_error_of_sum {s : ℝ} (h : s / 2 ≤ 203 / 100000) :
    s ≤ 406 / 100000 := by linarith

theorem pointwise_enclosure {f : ℝ → ℝ} {gridMax err : ℝ}
    (hgrid : gridMax ≤ 207 / 100000) (herr : err ≤ 203 / 100000)
    (h : ∀ x, f x ≤ gridMax + err) (x : ℝ) : f x ≤ 41 / 10000 := by
  have := h x
  linarith

theorem kappa_slack : (754 : ℝ) / 1000 - 705 / 1000 = 49 / 1000 := by
  norm_num

theorem beta_threshold {beta : ℝ} : beta < 1195 / 100 ↔ beta < 239 / 20 := by
  norm_num

end CcollGridEnclosureArithmetic
