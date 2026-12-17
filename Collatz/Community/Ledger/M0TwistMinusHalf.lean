import Mathlib.Tactic

/-!
Conditional formalization of the `m = 0` twist exact minus-half identity
(part `lean-98a193514994`): `F_s(3^(s-1), 0) / rms^2 = -1/2` under the
symmetry hypotheses, which enter as explicit inputs.  The symmetry
computation itself and the `S_s` bound are not proved here.
-/

namespace M0TwistMinusHalf

/-- The twist point `3 ^ (s - 1)` is positive for `s ≥ 1`. -/
theorem twist_point_pos {s : ℕ} (hs : 1 ≤ s) : 0 < 3 ^ (s - 1) :=
  by positivity

/-- The twist point `3 ^ (s - 1)` is odd. -/
theorem twist_point_odd (s : ℕ) : Odd (3 ^ (s - 1)) :=
  Odd.pow (by decide)

/-- Exact minus half, conditional form: if the symmetry computation
gives `F = -(1/2) * rms^2` at the twist point and `rms ≠ 0`, then
`F / rms^2 = -1/2`. -/
theorem twist_ratio_eq_minus_half {F rms : ℝ} (hrms : rms ≠ 0)
    (hsym : F = -(1 / 2) * rms ^ 2) : F / rms ^ 2 = -1 / 2 := by
  rw [hsym]
  field_simp

/-- Symmetry-packaged form: if `F` is the negative of a symmetric
counterpart `G` and `G = (1/2) * rms^2`, the ratio is `-1/2`. -/
theorem twist_ratio_of_symmetry {F G rms : ℝ} (hrms : rms ≠ 0)
    (hanti : F = -G) (hG : G = (1 / 2) * rms ^ 2) :
    F / rms ^ 2 = -1 / 2 := by
  apply twist_ratio_eq_minus_half hrms
  rw [hanti, hG]
  ring

/-- Sign consequence: at the twist point `F` is strictly negative
whenever `rms ≠ 0`. -/
theorem twist_neg {F rms : ℝ} (hrms : rms ≠ 0)
    (hsym : F = -(1 / 2) * rms ^ 2) : F < 0 := by
  rw [hsym]
  have h : (0 : ℝ) < rms ^ 2 := sq_pos_of_ne_zero hrms
  linarith

/-- Magnitude consequence: `|F| = (1/2) * rms^2` at the twist point. -/
theorem twist_abs {F rms : ℝ} (hsym : F = -(1 / 2) * rms ^ 2) :
    |F| = (1 / 2) * rms ^ 2 := by
  rw [hsym, neg_mul, abs_neg]
  exact abs_of_nonneg (by positivity)

end M0TwistMinusHalf
