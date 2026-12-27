import Mathlib

/- Q(B) sharp threshold arithmetic (lean-a1ad7c370e95, thinking-e).
Abstract exact arithmetic only: c_r=(2/3)(1-2^-r) satisfies
c_0=0, c_1=1/3, c_2=1/2, c_r<2/3, and c>=(2/3)(1-(1/2)^r) with
r>=1 gives c>=1/3, r>=2 gives c>=1/2. The 4-phase optimality
statement and any Q(B)/ChartAsk or Collatz conclusion are NOT
established here. -/

namespace SharpThresholdBounds

theorem threshold_zero : (2 / 3 : ℝ) * (1 - (1 / 2) ^ 0) = 0 := by norm_num

theorem threshold_one : (2 / 3 : ℝ) * (1 - (1 / 2) ^ 1) = 1 / 3 := by norm_num

theorem threshold_two : (2 / 3 : ℝ) * (1 - (1 / 2) ^ 2) = 1 / 2 := by norm_num

theorem threshold_lt (r : ℕ) :
    (2 / 3 : ℝ) * (1 - (1 / 2) ^ r) < 2 / 3 := by
  have h : (0 : ℝ) < (1 / 2) ^ r := by positivity
  nlinarith

theorem threshold_ge_one_third {c : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hc : (2 / 3 : ℝ) * (1 - (1 / 2) ^ r) ≤ c) : 1 / 3 ≤ c := by
  have h : (1 / 2 : ℝ) ^ r ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ r ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ = 1 / 2 := by norm_num
  nlinarith

theorem threshold_ge_half {c : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hc : (2 / 3 : ℝ) * (1 - (1 / 2) ^ r) ≤ c) : 1 / 2 ≤ c := by
  have h : (1 / 2 : ℝ) ^ r ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ r ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    _ = 1 / 4 := by norm_num
  nlinarith

end SharpThresholdBounds
