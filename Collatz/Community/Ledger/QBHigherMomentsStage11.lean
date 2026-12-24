import Mathlib

/-! [lean-i] lean-deee864d6161 stage11 BACKUP do-not-submit:
log-prime bounds for stage9 hypotheses via Diophantine
approximations p^k ≈ 2^a 3^b and elementary log-ratio bounds
1 - 1/r ≤ log r ≤ r - 1, with Mathlib d9 bounds for log 2/3.
Exact mirror: 2*5^18/3^27 = 7629394531250/7625597484987
= 1.0004979342629186, giving log 5 width ~1.5e-8;
2^19*13^9/3^33 = 5559811767271424/5559060566555523
= 1.0001351308745259, giving log 13 width ~4.9e-9.
Same pattern (data only, larger integers): log 19 via
2^18*19^23/3^73 = 1.0000486993209121 (width ~2.1e-9);
log 29 via 2^48*29^11/3^64 = 1.000132330724507
(width ~6.7e-9). Q(B) moments are NOT established by this
file alone. Suspect: Real.log_le_sub_one_of_pos name/form,
d9 lemma names, norm_num on 13-16 digit rationals. -/

namespace CollatzConjecture.QBHigherMomentsStage11

open Real

theorem log_ratio_bounds {r : ℝ} (hr : 0 < r) :
    1 - 1 / r ≤ log r ∧ log r ≤ r - 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / r by positivity)
    rw [one_div, Real.log_inv] at h
    rw [one_div]
    linarith
  · exact Real.log_le_sub_one_of_pos hr

theorem log_five_bounds :
    1609437 / 1000000 < log 5 ∧ log 5 < 1609438 / 1000000 := by
  have hid : 18 * log 5 = -log 2 + 27 * log 3
      + log (7629394531250 / 7625597484987 : ℝ) := by
    have h : (7629394531250 / 7625597484987 : ℝ)
        = 2 * 5 ^ 18 / 3 ^ 27 := by norm_num
    rw [h, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hr := log_ratio_bounds
    (show (0:ℝ) < 7629394531250 / 7625597484987 by norm_num)
  have hrlo : (4976 : ℝ) / 10000000
      < 1 - 1 / (7629394531250 / 7625597484987 : ℝ) := by norm_num
  have hrhi : (7629394531250 / 7625597484987 : ℝ) - 1
      < 4980 / 10000000 := by norm_num
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, hr.1, hr.2, hrlo, hrhi]

theorem log_thirteen_bounds :
    2564949 / 1000000 < log 13 ∧ log 13 < 2564950 / 1000000 := by
  have hid : 9 * log 13 = -19 * log 2 + 33 * log 3
      + log (5559811767271424 / 5559060566555523 : ℝ) := by
    have h : (5559811767271424 / 5559060566555523 : ℝ)
        = 2 ^ 19 * 13 ^ 9 / 3 ^ 33 := by norm_num
    rw [h, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hr := log_ratio_bounds
    (show (0:ℝ) < 5559811767271424 / 5559060566555523 by norm_num)
  have hrlo : (1351 : ℝ) / 10000000
      < 1 - 1 / (5559811767271424 / 5559060566555523 : ℝ) := by norm_num
  have hrhi : (5559811767271424 / 5559060566555523 : ℝ) - 1
      < 1352 / 10000000 := by norm_num
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, hr.1, hr.2, hrlo, hrhi]

end CollatzConjecture.QBHigherMomentsStage11
