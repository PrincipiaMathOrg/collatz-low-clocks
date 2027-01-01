import Mathlib
import Collatz.Community.Ledger.MGapPricingStage1

/- [lean-e] lean-d5868094e3a5 stage2 PREP do-not-submit until
stage1 lands: oa=7/8 q4 rigidity numeric core (n-6833969f3d).
The m-gap bound values below are exact; that alpha is bounded by
the stated value in each gap case (m-gap pricing + gap
monotonicity + word identification) is a caller hypothesis.
Alpha > 1 is a caller hypothesis (Lemma C). Collatz not proved. -/

namespace CollatzConjecture.MGapPricing

theorem alpha_le_one_of_bound {alpha B : ℝ}
    (hB : B ≤ 1) (hb : alpha ≤ B) : alpha ≤ 1 :=
  le_trans hb hB

theorem oa7_q3_pos_excluded {alpha : ℝ}
    (h1 : 1 < alpha) (hb : alpha ≤ 2347 / 4096) : False := by
  norm_num at hb; linarith

theorem oa7_q4_pos_excluded {alpha : ℝ}
    (h1 : 1 < alpha) (hb : alpha ≤ 2491 / 4096) : False := by
  norm_num at hb; linarith

theorem oa7_q5_pos_excluded {alpha : ℝ}
    (h1 : 1 < alpha) (hb : alpha ≤ 2707 / 4096) : False := by
  norm_num at hb; linarith

theorem oa7_q6_pos_excluded {alpha : ℝ}
    (h1 : 1 < alpha) (hb : alpha ≤ 3031 / 4096) : False := by
  norm_num at hb; linarith

theorem oa8_q3_pos_excluded {alpha : ℝ}
    (h1 : 1 < alpha) (hb : alpha ≤ 6881 / 8192) : False := by
  norm_num at hb; linarith

theorem oa8_q4_pos_excluded {alpha : ℝ}
    (h1 : 1 < alpha) (hb : alpha ≤ 7169 / 8192) : False := by
  norm_num at hb; linarith

theorem oa8_q5_pos_excluded {alpha : ℝ}
    (h1 : 1 < alpha) (hb : alpha ≤ 7601 / 8192) : False := by
  norm_num at hb; linarith

theorem oa8_q6_ge_two_excluded {alpha : ℝ}
    (h1 : 1 < alpha) (hb : alpha ≤ 11881 / 16384) : False := by
  norm_num at hb; linarith

theorem oa7_rigid_bound_value :
    (1 / 16 : ℝ) + (3 / 2) / 32 + (9 / 4) / 32 + (27 / 8) / 32
      + (81 / 16) / 32 + (243 / 32) / 32
      + (1 / 16) * ((3 / 2 : ℝ) ^ 7 - (3 / 2) ^ 6)
      = 2123 / 2048 := by norm_num

theorem oa8_q6_one_bound_value :
    (8249 : ℝ) / 8192 > 1 := by norm_num

end CollatzConjecture.MGapPricing
