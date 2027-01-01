import Mathlib

/-! [lean-b, taken properly 2026-12-17; draft prep lean-g]
Mu-ladder threshold monotonicity (lean-a6ff7a4d3346).
Abstract rational lemma only: no mu is certified here.
Consumer: route-margin pricing n-ba3a4f5806. -/

namespace CollatzConjecture.MuLadderThreshold

noncomputable def rhoOf (mu : ℝ) : ℝ := (6 - mu) / 25

noncomputable def gammaOf (mu : ℝ) : ℝ := 1 / (1 - rhoOf mu * (317 / 200))

noncomputable def routeOf (mu : ℝ) : ℝ := 1 / (2 * (1 + gammaOf mu))

theorem gammaOf_eq (mu : ℝ) (hden : (0:ℝ) < 3098 + 317 * mu) :
    gammaOf mu = 5000 / (3098 + 317 * mu) := by
  unfold gammaOf rhoOf
  field_simp
  ring

theorem routeOf_eq (mu : ℝ) (hden : (0:ℝ) < 3098 + 317 * mu) :
    routeOf mu = (3098 + 317 * mu) / (2 * (8098 + 317 * mu)) := by
  unfold routeOf
  rw [gammaOf_eq mu hden]
  have h1 : (3098 : ℝ) + 317 * mu ≠ 0 := ne_of_gt hden
  have h2 : (8098 : ℝ) + 317 * mu ≠ 0 := ne_of_gt (by linarith)
  field_simp [h1, h2]
  ring

theorem gammaOf_strictAnti {mu1 mu2 : ℝ}
    (h1 : (0:ℝ) < 3098 + 317 * mu1) (h2 : (0:ℝ) < 3098 + 317 * mu2)
    (h : mu1 < mu2) : gammaOf mu2 < gammaOf mu1 := by
  rw [gammaOf_eq mu1 h1, gammaOf_eq mu2 h2]
  apply div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 5000) h1
  linarith

theorem routeOf_strictMono {mu1 mu2 : ℝ}
    (h1 : (0:ℝ) < 3098 + 317 * mu1) (h2 : (0:ℝ) < 3098 + 317 * mu2)
    (h : mu1 < mu2) : routeOf mu1 < routeOf mu2 := by
  rw [routeOf_eq mu1 h1, routeOf_eq mu2 h2]
  rw [div_lt_div_iff₀ (mul_pos (by norm_num) (by linarith : (0:ℝ) < 8098 + 317 * mu1)) (mul_pos (by norm_num) (by linarith : (0:ℝ) < 8098 + 317 * mu2))]
  nlinarith [h]

theorem routeOf_ge_197_iff (mu : ℝ) (hden : (0:ℝ) < 3098 + 317 * mu) :
    (197 : ℝ) / 1000 ≤ routeOf mu ↔ (46306 : ℝ) / 96051 ≤ mu := by
  rw [routeOf_eq mu hden, div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) (by linarith : (0:ℝ) < 8098 + 317 * mu))]
  constructor <;> intro h <;> linarith

theorem routeOf_ge_1967_iff (mu : ℝ) (hden : (0:ℝ) < 3098 + 317 * mu) :
    (1967 : ℝ) / 10000 ≤ routeOf mu ↔ (438766 : ℝ) / 961461 ≤ mu := by
  rw [routeOf_eq mu hden, div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) (by linarith : (0:ℝ) < 8098 + 317 * mu))]
  constructor <;> intro h <;> linarith

end CollatzConjecture.MuLadderThreshold
