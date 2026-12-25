import Mathlib
import Collatz.Community.Ledger.MGapPricingStage1

/- [lean-e] lean-d5868094e3a5 stage3 PREP do-not-submit until
stage1 lands: generic pricing engine + three-gap corollaries
(n-513a339800). The three-gap m-gap bound and alpha > 1 are
caller hypotheses; word/Ca identification NOT established.
q_last = 2 globally is FALSE, dl >= 12 unproved; neither is
formalized. Collatz not proved. -/

namespace CollatzConjecture.MGapPricing

theorem pricing_gt_of_bound {oa m : ℕ} {alpha A C D : ℝ}
    (hC : 0 ≤ C) (h1 : 1 < alpha)
    (hb : alpha ≤ A + C * ((3 / 2 : ℝ) ^ oa - D))
    (hm : A + C * ((3 / 2 : ℝ) ^ m - D) ≤ 1) :
    m < oa := by
  by_contra h
  push Not at h
  have hpow : (3 / 2 : ℝ) ^ oa ≤ (3 / 2 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) h
  have hmul := mul_le_mul_of_nonneg_left
    (sub_le_sub_right hpow D) hC
  linarith

theorem three_gap_oa_gt {oa q1 q2 q3 m : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ q1
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (q1 + q2)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (q1 + q2 + q3)
      + 2 * (1 / 2 : ℝ) ^ (q1 + q2 + q3)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3))
    (hm : (1 / 2 : ℝ) ^ q1
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (q1 + q2)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (q1 + q2 + q3)
      + 2 * (1 / 2 : ℝ) ^ (q1 + q2 + q3)
        * ((3 / 2 : ℝ) ^ m - (3 / 2 : ℝ) ^ 3) ≤ 1) :
    m < oa := by
  have h := pricing_gt_of_bound
    (A := (1 / 2 : ℝ) ^ q1
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (q1 + q2)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (q1 + q2 + q3))
    (C := 2 * (1 / 2 : ℝ) ^ (q1 + q2 + q3))
    (D := (3 / 2 : ℝ) ^ 3) (by positivity) h1 hb hm
  exact h

theorem oa_ge_9_of_q4_q1_q1 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 4
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1 + 1)
      + 2 * (1 / 2 : ℝ) ^ (4 + 1 + 1)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    9 ≤ oa := by
  have h := three_gap_oa_gt (m := 8) h1 hb (by norm_num)
  omega

theorem oa_ge_11_of_q4_q1_q2 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 4
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1 + 2)
      + 2 * (1 / 2 : ℝ) ^ (4 + 1 + 2)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    11 ≤ oa := by
  have h := three_gap_oa_gt (m := 10) h1 hb (by norm_num)
  omega

theorem oa_ge_12_of_q4_q1_q3 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 4
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1 + 3)
      + 2 * (1 / 2 : ℝ) ^ (4 + 1 + 3)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    12 ≤ oa := by
  have h := three_gap_oa_gt (m := 11) h1 hb (by norm_num)
  omega

theorem oa_ge_14_of_q4_q1_q4 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 4
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1 + 4)
      + 2 * (1 / 2 : ℝ) ^ (4 + 1 + 4)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    14 ≤ oa := by
  have h := three_gap_oa_gt (m := 13) h1 hb (by norm_num)
  omega

theorem oa_ge_17_of_q4_q1_q6 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 4
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 + 1 + 6)
      + 2 * (1 / 2 : ℝ) ^ (4 + 1 + 6)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    17 ≤ oa := by
  have h := three_gap_oa_gt (m := 16) h1 hb (by norm_num)
  omega

theorem oa_ge_4_of_q2_q0_q1 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0 + 1)
      + 2 * (1 / 2 : ℝ) ^ (2 + 0 + 1)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    4 ≤ oa := by
  have h := three_gap_oa_gt (m := 3) h1 hb (by norm_num)
  omega

theorem oa_ge_5_of_q2_q0_q2 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0 + 2)
      + 2 * (1 / 2 : ℝ) ^ (2 + 0 + 2)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    5 ≤ oa := by
  have h := three_gap_oa_gt (m := 4) h1 hb (by norm_num)
  omega

theorem oa_ge_6_of_q2_q0_q3 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0 + 3)
      + 2 * (1 / 2 : ℝ) ^ (2 + 0 + 3)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    6 ≤ oa := by
  have h := three_gap_oa_gt (m := 5) h1 hb (by norm_num)
  omega

theorem oa_ge_7_of_q2_q0_q4 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0 + 4)
      + 2 * (1 / 2 : ℝ) ^ (2 + 0 + 4)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    7 ≤ oa := by
  have h := three_gap_oa_gt (m := 6) h1 hb (by norm_num)
  omega

theorem oa_ge_9_of_q2_q0_q5 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 + 0 + 5)
      + 2 * (1 / 2 : ℝ) ^ (2 + 0 + 5)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    9 ≤ oa := by
  have h := three_gap_oa_gt (m := 8) h1 hb (by norm_num)
  omega

theorem oa_ge_11_of_q6_q0_q1 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 6
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (6 + 0)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (6 + 0 + 1)
      + 2 * (1 / 2 : ℝ) ^ (6 + 0 + 1)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    11 ≤ oa := by
  have h := three_gap_oa_gt (m := 10) h1 hb (by norm_num)
  omega

theorem oa_ge_12_of_q6_q0_q2 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 6
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (6 + 0)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (6 + 0 + 2)
      + 2 * (1 / 2 : ℝ) ^ (6 + 0 + 2)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    12 ≤ oa := by
  have h := three_gap_oa_gt (m := 11) h1 hb (by norm_num)
  omega

theorem oa_ge_14_of_q6_q0_q3 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 6
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (6 + 0)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (6 + 0 + 3)
      + 2 * (1 / 2 : ℝ) ^ (6 + 0 + 3)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    14 ≤ oa := by
  have h := three_gap_oa_gt (m := 13) h1 hb (by norm_num)
  omega

theorem oa_ge_12_of_q6_q1_q1 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 6
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (6 + 1)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (6 + 1 + 1)
      + 2 * (1 / 2 : ℝ) ^ (6 + 1 + 1)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    12 ≤ oa := by
  have h := three_gap_oa_gt (m := 11) h1 hb (by norm_num)
  omega

theorem oa_ge_7_of_q2_q2_q1 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 2)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 + 2 + 1)
      + 2 * (1 / 2 : ℝ) ^ (2 + 2 + 1)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    7 ≤ oa := by
  have h := three_gap_oa_gt (m := 6) h1 hb (by norm_num)
  omega

theorem oa_ge_8_of_q2_q2_q2 {oa : ℕ} {alpha : ℝ}
    (h1 : 1 < alpha)
    (hb : alpha ≤ (1 / 2 : ℝ) ^ 2
      + (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 2)
      + (9 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 + 2 + 2)
      + 2 * (1 / 2 : ℝ) ^ (2 + 2 + 2)
        * ((3 / 2 : ℝ) ^ oa - (3 / 2 : ℝ) ^ 3)) :
    8 ≤ oa := by
  have h := three_gap_oa_gt (m := 7) h1 hb (by norm_num)
  omega

theorem two_gap_bound_antitone_q2 {oa q1 q2 q2' : ℕ}
    (hq : q2 ≤ q2') (hoa : 1 ≤ oa) :
    (1 / 2 : ℝ) ^ q1
      + 2 * (1 / 2 : ℝ) ^ (q1 + q2') * ((3 / 2 : ℝ) ^ oa - 3 / 2)
      ≤ (1 / 2 : ℝ) ^ q1
      + 2 * (1 / 2 : ℝ) ^ (q1 + q2) * ((3 / 2 : ℝ) ^ oa - 3 / 2) := by
  have hcoef : (1 / 2 : ℝ) ^ (q1 + q2')
      ≤ (1 / 2 : ℝ) ^ (q1 + q2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)
  have hpos : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ oa - 3 / 2 := by
    have h1 : (3 / 2 : ℝ) ^ 1 ≤ (3 / 2 : ℝ) ^ oa :=
      pow_le_pow_right₀ (by norm_num) hoa
    simp at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hpos
  linarith

end CollatzConjecture.MGapPricing
