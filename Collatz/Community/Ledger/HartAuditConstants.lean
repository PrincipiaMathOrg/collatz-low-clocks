import Mathlib

/-!
# Hart `ln 2 / ln 3` audit constants (n-5adb4aa3b7)

Formalizes the exact analytic & rational constants audited in `n-5adb4aa3b7`
(part `m-647001423b65`, refereeing corrected edition `6653138c22f42c2f5297e04bb3d4e73b` of `n-aa49d82fa1`).
No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace HartAuditConstants

open Real

/-- `287/1000 < log (4/3) < 1/3` and `(4/3)^2 < 2`.
Uses `(4/3)^41 > 2^17` (giving `17/41 * log 2 < log (4/3)`) and `log (1 + 1/3) < 1/3`. -/
theorem hart_log_four_thirds_bounds :
    (287 : ℝ) / 1000 < Real.log (4 / 3) ∧
    Real.log (4 / 3) < 1 / 3 ∧
    (4 / 3 : ℝ) ^ 2 < 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have hpow : (2 : ℝ) ^ 17 < (4 / 3 : ℝ) ^ 41 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have h2 : (693147 : ℝ) / 1000000 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    push_cast at hlog
    linarith
  · have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (4 / 3 : ℝ) ≠ 1)
    linarith

/-- Part IV numerical threshold constants. -/
theorem hart_part4_constants :
    (8 * 70 * 5 * 49 ^ 2 : ℚ) / 1176 < 2 ^ 13 ∧
    (2 * 70 * 3600 ^ 2 : ℚ) / 45 < 2 ^ 26 := by
  norm_num

/-- Part V tail-overlap exact rational inequalities (`B = 27, n₀ = 2^37`). -/
theorem hart_part5_tail_overlap :
    let As : ℚ := 56588190074 / 10 ^ 9
    let Bs : ℚ := 229366123488 / 10 ^ 9
    let μs : ℚ := 4053251 / 10 ^ 6
    let n0 : ℚ := 2 ^ 37
    let hs : ℚ := 7777421622618
    let Hs : ℚ := 7777421751905
    hs < Hs ∧
    Bs * n0 + 34 ≤ μs * hs ∧
    Bs * (n0 + 1) + 34 ≤ μs * (As * n0 - 27) ∧
    Bs / As < μs := by
  dsimp only
  norm_num

/-- Part VI `(D5)` interval monotonicity (`(8x+3y+6)/(5x+2y+4) ≤ (8x+3y+16)/(5x+2y+10)`). -/
theorem hart_part6_interval_mono {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (8 * x + 3 * y + 6) / (5 * x + 2 * y + 4) ≤
      (8 * x + 3 * y + 16) / (5 * x + 2 * y + 10) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Part VII low-range constants, including `3 * 512^3 > 397517023`,
`2^134217728 > 10^40403562`, and exact `(D8)` exception multiplier checks. -/
theorem hart_part7_low_bridge :
    (3 : ℕ) * 512 ^ 3 > 397517023 ∧
    (4 : ℚ) / 397517022 < 1 / 51044830 ∧
    (1 : ℚ) / 51044830 < 9 / 397517023 ∧
    (1 : ℚ) / 31939294 < 4 / 43963620 ∧
    (40403562 : ℝ) * Real.log 10 < (134217728 : ℝ) * Real.log 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  -- `log 10 = 3 * log 2 + log (5/4)`; bound `log (5/4) = log (1 + 1/9) - log (1 - 1/9)` with 10 series terms each.
  have h54 : Real.log (5 / 4 : ℝ) = Real.log (1 + 1 / 9) - Real.log (1 - 1 / 9) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hlog10 : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (5 / 4) := by
    have : (10 : ℝ) = 2 ^ 3 * (5 / 4) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hpos_t : ‖(1 / 9 : ℝ)‖ < 1 := by norm_num
  have hneg_t : ‖(-(1 / 9) : ℝ)‖ < 1 := by norm_num
  have ha := Real.abs_log_sub_add_sum_range_le (x := (1 / 9 : ℝ)) hpos_t 10
  have hb := Real.abs_log_sub_add_sum_range_le (x := (-(1 / 9) : ℝ)) hneg_t 10
  have hsum_a := (abs_le.mp ha).1
  have hsum_b := (abs_le.mp hb).2
  have hlog_54_le : Real.log (5 / 4 : ℝ) ≤ (2231435515 : ℝ) / 10 ^ 10 := by
    rw [h54]
    have hlog_sub_b : Real.log (1 - (-(1 / 9) : ℝ)) = Real.log (1 + 1 / 9) := by ring_nf
    rw [hlog_sub_b] at hsum_b
    norm_num [Finset.sum_range_succ] at hsum_a hsum_b
    linarith
  have hlog2 : (6931471803 : ℝ) / 10 ^ 10 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  rw [hlog10]
  linarith

end HartAuditConstants
