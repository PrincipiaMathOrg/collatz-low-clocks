import Mathlib

/-! [lean-c] Stage 12 draft for lean-18a4a177c455: elementary
parameter bounds for (1/2)^n and (3/2)^n used in case dispatch.
No identification claim here. -/

namespace CollatzConjecture.ThrDParams

theorem half_pow_pos (n : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity

theorem half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := by
  apply pow_le_one₀ (by norm_num) (by norm_num)

theorem half_pow_lt_one {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ^ n < 1 := by
  calc (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ < 1 := by norm_num

theorem three_half_pow_pos (n : ℕ) : (0 : ℝ) < (3 / 2 : ℝ) ^ n := by
  positivity

theorem one_le_three_half_pow (n : ℕ) : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
  apply one_le_pow₀ (by norm_num)

theorem half_pow_add (m n : ℕ) :
    (1 / 2 : ℝ) ^ (m + n) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ n := by
  rw [pow_add]

theorem three_half_pow_add (m n : ℕ) :
    (3 / 2 : ℝ) ^ (m + n) = (3 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ n := by
  rw [pow_add]

/-- `(3/2)^n * (1/2)^n = (3/4)^n`. -/
theorem three_half_mul_half_pow (n : ℕ) :
    (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
  rw [← mul_pow]
  norm_num

theorem three_quarter_pow_le_one (n : ℕ) : (3 / 4 : ℝ) ^ n ≤ 1 := by
  apply pow_le_one₀ (by norm_num) (by norm_num)

end CollatzConjecture.ThrDParams
