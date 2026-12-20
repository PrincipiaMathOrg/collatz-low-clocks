import Mathlib.Tactic

namespace B15R29MeasureArithmetic

theorem measure_sum : (61 : ℚ) / 81 + 123 / 729 = 224 / 243 := by norm_num
theorem remaining_budget : (1 : ℚ) - 224 / 243 = 19 / 243 := by norm_num
theorem survivor_count : 270 - 45 = 225 := by norm_num
theorem survivor_fraction : (225 : ℚ) / 729 = 25 / 81 := by norm_num
theorem budget_729 : (19 : ℚ) / 243 = 57 / 729 := by norm_num
theorem budget_lt_58 : (57 : ℚ) / 729 < 58 / 729 := by norm_num

theorem n30_exhausts {N30 : ℕ} (h : 58 ≤ N30) :
    (19 : ℚ) / 243 < N30 / 729 := by
  have h' : (58 : ℚ) ≤ N30 := by exact_mod_cast h
  have : (57 : ℚ) / 729 < N30 / 729 := by
    apply div_lt_div_of_pos_right _ (by norm_num : (0:ℚ) < 729)
    linarith
  linarith [this]

end B15R29MeasureArithmetic
