import Mathlib

/- [lean-e] lean-d5868094e3a5 stage1: two-gap pricing corollaries,
abstract hypothesis form. alpha = Ca / 2^(L-1) and the two-gap
pricing bound (n-cafbb5564a) are caller hypotheses; Lemma C
alpha > 1 is a caller hypothesis. Word/Ca identification NOT
established here. q_last = 2 globally is FALSE and dl >= 12 is
unproved; neither is formalized. Collatz not proved. -/

namespace CollatzConjecture.MGapPricing

theorem pricing_oa_gt {oa q1 q2 m : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ q1
      + 2 * (1 / 2 : ℝ) ^ (q1 + q2) * ((3 / 2 : ℝ) ^ oa - 3 / 2))
    (hm : (1 / 2 : ℝ) ^ q1
      + 2 * (1 / 2 : ℝ) ^ (q1 + q2) * ((3 / 2 : ℝ) ^ m - 3 / 2)
      ≤ 1) :
    m < oa := by
  by_contra h
  push Not at h
  have hpow : (3 / 2 : ℝ) ^ oa ≤ (3 / 2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) h
  have hcoef : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (q1 + q2) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hpow (3 / 2 : ℝ)) hcoef
  linarith

theorem oa_ge_seven_of_q4_q2_one {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 4
      + 2 * (1 / 2 : ℝ) ^ (4 + 1) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    7 ≤ oa := by
  have h := pricing_oa_gt (m := 6) h1 hb (by norm_num)
  omega

theorem oa_ge_eleven_of_q4_q2_three {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 4
      + 2 * (1 / 2 : ℝ) ^ (4 + 3) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    11 ≤ oa := by
  have h := pricing_oa_gt (m := 10) h1 hb (by norm_num)
  omega

theorem oa_ge_fourteen_of_q4_q2_five {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 4
      + 2 * (1 / 2 : ℝ) ^ (4 + 5) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    14 ≤ oa := by
  have h := pricing_oa_gt (m := 13) h1 hb (by norm_num)
  omega

theorem oa_ge_three_of_q2_q2_zero {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + 2 * (1 / 2 : ℝ) ^ (2 + 0) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    3 ≤ oa := by
  have h := pricing_oa_gt (m := 2) h1 hb (by norm_num)
  omega

theorem oa_ge_five_of_q2_q2_two {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + 2 * (1 / 2 : ℝ) ^ (2 + 2) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    5 ≤ oa := by
  have h := pricing_oa_gt (m := 4) h1 hb (by norm_num)
  omega

theorem oa_ge_eight_of_q2_q2_four {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + 2 * (1 / 2 : ℝ) ^ (2 + 4) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    8 ≤ oa := by
  have h := pricing_oa_gt (m := 7) h1 hb (by norm_num)
  omega

theorem oa_ge_nine_of_q6_q2_zero {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 6
      + 2 * (1 / 2 : ℝ) ^ (6 + 0) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    9 ≤ oa := by
  have h := pricing_oa_gt (m := 8) h1 hb (by norm_num)
  omega

theorem oa_ge_eleven_of_q6_q2_one {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 6
      + 2 * (1 / 2 : ℝ) ^ (6 + 1) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    11 ≤ oa := by
  have h := pricing_oa_gt (m := 10) h1 hb (by norm_num)
  omega

theorem oa_ge_twelve_of_q8_q2_zero {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 8
      + 2 * (1 / 2 : ℝ) ^ (8 + 0) * ((3 / 2 : ℝ) ^ oa - 3 / 2)) :
    12 ≤ oa := by
  have h := pricing_oa_gt (m := 11) h1 hb (by norm_num)
  omega

end CollatzConjecture.MGapPricing
