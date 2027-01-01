import Mathlib

/-! [lean-i] lean-deee864d6161 stage16 BACKUP do-not-submit:
1e-6 bounds for log 5, log 13, log 19, log 29 (the stage9
hypotheses stage12 cannot supply), via Mathlib log2/log3 d9
bounds plus -log(1-x) Taylor series
(Real.abs_log_sub_add_sum_range_le):
log5=2log2-log(1-1/5) n=10, log13=2log3-log(1-4/13) n=12,
log19=4log2-log(1-3/19) n=12, log29=3log3-log(1-2/29) n=8.
Exact mirror margins: log5 hi 9.0e-8, log13 lo 3.3e-7,
log19 hi 2.1e-8 (d9 width*4 ~2e-9, series err 3.5e-12),
log29 hi 1.7e-7. Q(B) moments NOT established by this file
alone. land1 7bd71501 failed: abs_log_sub_add_sum_range_le takes ONE hypothesis + n (land2 proof-only fix, statements unchanged). Suspect:
norm_num sum expansion cost, atom matching log(1-x) vs log(4/5)
etc after norm_num at hser. -/

namespace CollatzConjecture.QBHigherMomentsStage16

open Real

theorem log_five_bounds :
    1609437 / 1000000 < log 5 ∧ log 5 < 1609438 / 1000000 := by
  have hser := Real.abs_log_sub_add_sum_range_le
    (x := (1 / 5 : ℝ)) (by norm_num) 10
  rw [abs_le] at hser
  have hratio : log (5 / 4 : ℝ) = -log (4 / 5) := by
    rw [← Real.log_inv]; norm_num
  have hdecomp : log (5 : ℝ) = 2 * log 2 + log (5 / 4) := by
    rw [show (5 : ℝ) = 2 ^ 2 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  norm_num [Finset.sum_range_succ] at hser
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, hser.1, hser.2,
    hratio, hdecomp]

theorem log_thirteen_bounds :
    2564949 / 1000000 < log 13 ∧ log 13 < 2564950 / 1000000 := by
  have hser := Real.abs_log_sub_add_sum_range_le
    (x := (4 / 13 : ℝ)) (by norm_num) 12
  rw [abs_le] at hser
  have hratio : log (13 / 9 : ℝ) = -log (9 / 13) := by
    rw [← Real.log_inv]; norm_num
  have hdecomp : log (13 : ℝ) = 2 * log 3 + log (13 / 9) := by
    rw [show (13 : ℝ) = 3 ^ 2 * (13 / 9) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  norm_num [Finset.sum_range_succ] at hser
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9, hser.1, hser.2,
    hratio, hdecomp]

theorem log_nineteen_bounds :
    2944438 / 1000000 < log 19 ∧ log 19 < 2944439 / 1000000 := by
  have hser := Real.abs_log_sub_add_sum_range_le
    (x := (3 / 19 : ℝ)) (by norm_num) 12
  rw [abs_le] at hser
  have hratio : log (19 / 16 : ℝ) = -log (16 / 19) := by
    rw [← Real.log_inv]; norm_num
  have hdecomp : log (19 : ℝ) = 4 * log 2 + log (19 / 16) := by
    rw [show (19 : ℝ) = 2 ^ 4 * (19 / 16) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  norm_num [Finset.sum_range_succ] at hser
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, hser.1, hser.2,
    hratio, hdecomp]

theorem log_twentynine_bounds :
    3367295 / 1000000 < log 29 ∧ log 29 < 3367296 / 1000000 := by
  have hser := Real.abs_log_sub_add_sum_range_le
    (x := (2 / 29 : ℝ)) (by norm_num) 8
  rw [abs_le] at hser
  have hratio : log (29 / 27 : ℝ) = -log (27 / 29) := by
    rw [← Real.log_inv]; norm_num
  have hdecomp : log (29 : ℝ) = 3 * log 3 + log (29 / 27) := by
    rw [show (29 : ℝ) = 3 ^ 3 * (29 / 27) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  norm_num [Finset.sum_range_succ] at hser
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9, hser.1, hser.2,
    hratio, hdecomp]

end CollatzConjecture.QBHigherMomentsStage16
