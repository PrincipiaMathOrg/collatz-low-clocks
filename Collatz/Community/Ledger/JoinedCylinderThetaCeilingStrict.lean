import Mathlib

/-! JoinedCylinderThetaCeilingStrict (lean-g, 2026-12-18).
Companion to JoinedCylinderThetaCeiling (lean-0105644e2c0d):
strict form under a strict theta hypothesis, plus k = 2 equality
for the numeric core. Explicit hypotheses only; embedding of an
actual joined cylinder is NOT established here. -/

namespace CollatzConjecture.JoinedCylinderThetaCeilingStrict

theorem numeric_core_k2 :
    (32 : ℚ) / 9 = (2 : ℚ) ^ (2 * 3 ^ (2 - 1) - 1) / (3 : ℚ) ^ 2 := by
  norm_num

theorem theta_mul_C_gt {k f : ℕ} (hk : 2 ≤ k) {theta C : ℚ}
    (hcore : (32 : ℚ) / 9
      ≤ (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k)
    (htheta_gt : 1 / (2 : ℚ) ^ f < theta)
    (hphase : ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
      / (3 : ℚ) ^ k ≤ C) :
    (32 : ℚ) / 9 < theta * C := by
  have h2f : (0 : ℚ) < (2 : ℚ) ^ f := by positivity
  have hphase_pos : (0 : ℚ)
      < ((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)) / (3 : ℚ) ^ k := by
    positivity
  have hCpos : 0 < C := lt_of_lt_of_le hphase_pos hphase
  have hsimp : (1 / (2 : ℚ) ^ f)
        * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1)) / (3 : ℚ) ^ k)
      = (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k := by
    rw [mul_div_assoc, ← mul_assoc,
      one_div_mul_cancel (ne_of_gt h2f), one_mul]
  calc (32 : ℚ) / 9
      ≤ (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1) / (3 : ℚ) ^ k := hcore
    _ = (1 / (2 : ℚ) ^ f)
          * (((2 : ℚ) ^ f * (2 : ℚ) ^ (2 * 3 ^ (k - 1) - 1))
            / (3 : ℚ) ^ k) := hsimp.symm
    _ ≤ (1 / (2 : ℚ) ^ f) * C :=
        mul_le_mul_of_nonneg_left hphase (by positivity)
    _ < theta * C := mul_lt_mul_of_pos_right htheta_gt hCpos

end CollatzConjecture.JoinedCylinderThetaCeilingStrict
