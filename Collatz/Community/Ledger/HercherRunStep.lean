import Mathlib

/-!
# Hercher's run step in real-power form (n-8b5095fe8f, (L20))

If `2^k ≤ a + 1` and `2^(k+1) a' < 3^k (a+1)` (the conclusion of
`OddRunExact.next_start_bound` together with `OddRunExact.start_ge`), then
`2 a' < (a+1)^(log₂ 3)`.
-/

namespace CollatzConjecture.HercherRunStep

open Real

theorem three_pow_eq (k : ℕ) : (3 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ (Real.logb 2 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

theorem logb_ge_one : 1 ≤ Real.logb 2 3 := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num

/-- **(L20).** `2^k ≤ a+1` and `2^(k+1) a' < 3^k (a+1)` give `2 a' < (a+1)^(log₂ 3)`. -/
theorem run_step {k a a' : ℕ} (hk : 2 ^ k ≤ a + 1) (h : 2 ^ (k + 1) * a' < 3 ^ k * (a + 1)) :
    (2 * a' : ℝ) < ((a : ℝ) + 1) ^ Real.logb 2 3 := by
  set δ := Real.logb 2 3
  have hδ : 0 ≤ δ - 1 := by have := logb_ge_one; linarith
  have hk' : ((2 : ℝ) ^ k) ≤ (a : ℝ) + 1 := by exact_mod_cast hk
  have h2pos : (0 : ℝ) < 2 ^ k := by positivity
  have hr : ((2 : ℝ) ^ (k + 1)) * a' < 3 ^ k * ((a : ℝ) + 1) := by exact_mod_cast h
  have e3 : (3 : ℝ) ^ k = 2 ^ k * ((2 : ℝ) ^ k) ^ (δ - 1) := by
    rw [three_pow_eq, show Real.logb 2 3 = δ from rfl, Real.rpow_sub h2pos, Real.rpow_one]
    field_simp
  have mono : ((2 : ℝ) ^ k) ^ (δ - 1) ≤ ((a : ℝ) + 1) ^ (δ - 1) :=
    Real.rpow_le_rpow h2pos.le hk' hδ
  have ea : ((a : ℝ) + 1) ^ δ = ((a : ℝ) + 1) ^ (δ - 1) * ((a : ℝ) + 1) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one]; field_simp
  rw [ea]
  have : (2 : ℝ) ^ k * (2 * a') < 2 ^ k * (((a : ℝ) + 1) ^ (δ - 1) * ((a : ℝ) + 1)) := by
    calc (2 : ℝ) ^ k * (2 * a') = 2 ^ (k + 1) * a' := by ring
      _ < 3 ^ k * ((a : ℝ) + 1) := hr
      _ = 2 ^ k * (((2 : ℝ) ^ k) ^ (δ - 1) * ((a : ℝ) + 1)) := by rw [e3]; ring
      _ ≤ 2 ^ k * (((a : ℝ) + 1) ^ (δ - 1) * ((a : ℝ) + 1)) := by gcongr
  exact lt_of_mul_lt_mul_left this h2pos.le

end CollatzConjecture.HercherRunStep
