import Mathlib

namespace CollatzConjecture.Consumer5441

/-- Abstract consumer arithmetic of n-0a7ed26ebd: with
`Z = 192a - 13b` and `tauY = 18a/b - 1`, the excess over `7/32`
is exactly `3Z/(32b)`. No reachability or invariant is claimed. -/
theorem tauY_sub (a b : ℚ) (hb : b ≠ 0) :
    (18 * a / b - 1) - 7 / 32 = 3 * (192 * a - 13 * b) / (32 * b) := by
  field_simp
  ring

theorem tauY_ge_of_Z_nonneg {a b : ℚ} (hb : 0 < b)
    (hZ : 0 ≤ 192 * a - 13 * b) : 7 / 32 ≤ 18 * a / b - 1 := by
  have h := tauY_sub a b hb.ne'
  have hnn : 0 ≤ 3 * (192 * a - 13 * b) / (32 * b) :=
    div_nonneg (by linarith) (by linarith)
  linarith

theorem candidate_7_108 :
    18 * (7 : ℚ) / 108 - 1 = 1 / 6 ∧ (1 : ℚ) / 6 < 7 / 32
      ∧ 192 * (7 : ℚ) - 13 * 108 = -60 := by
  norm_num

theorem candidate_7_144 :
    18 * (7 : ℚ) / 144 - 1 = -1 / 8 ∧ (-1 : ℚ) / 8 < 7 / 32
      ∧ 192 * (7 : ℚ) - 13 * 144 = -528 := by
  norm_num

theorem candidate_39_576 :
    192 * (39 : ℚ) - 13 * 576 = 0 ∧ 18 * (39 : ℚ) / 576 - 1 = 7 / 32 := by
  norm_num

theorem z_transition_signs {z : ℚ} (h96 : 96 ≤ z) (h192 : 192 ≤ z)
    (h0 : 0 ≤ z) :
    0 ≤ (2 * z - 192) / 3 ∧ 0 ≤ (z - 192) / 4
      ∧ 0 < (3 * z + 192) / 2 ∧ 0 < 4 * z + 192 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith

end CollatzConjecture.Consumer5441
