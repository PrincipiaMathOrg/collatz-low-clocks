-- Conditional hit-probability arithmetic for the joint consistent-fiber DP
-- design (note n-c4be19608d). The quantities q (box hit-in-1000 probability,
-- for |e| <= 10, |M| <= 2000) and r (uniform conditional-on-survival joint
-- return-to-box probability) are explicit hypotheses throughout; neither is
-- proved here. What is proved is the block-iteration algebra: a one-step
-- recursion lower bound yields the total-hit formula
-- q / (q + (1 - r) * (1 - q)), and the numeric marginal/tree thresholds
-- that follow from q >= 0.18482.
--
-- Numeric correction to the note: at the exact corner q = 0.18482,
-- r = 0.87632 the value is 0.6470349172..., which is below the note's
-- marginal threshold 0.64704172. The threshold 0.64704172 is reached at
-- r >= 0.87633 (exact requirement r > 0.87632368...). Both true forms are
-- stated below. The tree thresholds at r >= 0.88579 hold as stated.
import Mathlib

namespace CollatzConjecture.JointHitThresholds

-- One-step recursion implies the total-hit bound: if a hit quantity x
-- satisfies x >= q + (1 - q) * r * x (hit this block, or survive and
-- return with probability r and retry), then x is at least the summed
-- geometric value q / (q + (1 - r) * (1 - q)).
theorem hit_ge_of_recurrence {x q r : ℚ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hrec : q + (1 - q) * r * x ≤ x) :
    q / (q + (1 - r) * (1 - q)) ≤ x := by
  have hD : (0 : ℚ) < q + (1 - r) * (1 - q) := by
    have h1 : (0 : ℚ) ≤ (1 - r) * (1 - q) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  rw [div_le_iff₀ hD]
  linarith

-- Corner evaluation: the hit value at (q, r) exceeds c whenever the
-- corner value at (q0, r0) does, by exact bilinear monotonicity:
--   q - c * (q + (1 - r) * (1 - q))
--     = [(1 - c) * q0 - c * (1 - r0) * (1 - q0)]
--       + (q - q0) * ((1 - c) + c * (1 - r0)) + (r - r0) * (c * (1 - q)).
theorem lt_hit_of_corner {q r c q0 r0 : ℚ} (hq : q0 ≤ q) (hq1 : q ≤ 1)
    (hr : r0 ≤ r) (hr1 : r ≤ 1) (hq0 : 0 < q0) (hc0 : 0 ≤ c)
    (hc1 : 0 ≤ (1 - c) + c * (1 - r0))
    (hF : 0 < (1 - c) * q0 - c * (1 - r0) * (1 - q0)) :
    c < q / (q + (1 - r) * (1 - q)) := by
  have hD : (0 : ℚ) < q + (1 - r) * (1 - q) := by
    have h1 : (0 : ℚ) ≤ (1 - r) * (1 - q) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [lt_of_lt_of_le hq0 hq]
  rw [lt_div_iff₀ hD]
  nlinarith [hF, mul_nonneg (sub_nonneg.mpr hq) hc1,
    mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hc0 (show (0 : ℚ) ≤ 1 - q by linarith))]

-- Marginal (union) route, corrected endpoint: q >= 0.18482 and
-- r >= 0.87633 give each marginal > 0.64704172.
theorem marginal_gt {q r : ℚ} (hq : 18482 / 100000 ≤ q) (hq1 : q ≤ 1)
    (hr : 87633 / 100000 ≤ r) (hr1 : r ≤ 1) :
    64704172 / 100000000 < q / (q + (1 - r) * (1 - q)) :=
  lt_hit_of_corner hq hq1 hr hr1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

-- Marginal route at the note's endpoint r >= 0.87632: the true bound is
-- > 0.64703 (the value at the corner is 0.6470349172...).
theorem marginal_gt_064703 {q r : ℚ} (hq : 18482 / 100000 ≤ q) (hq1 : q ≤ 1)
    (hr : 87632 / 100000 ≤ r) (hr1 : r ≤ 1) :
    64703 / 100000 < q / (q + (1 - r) * (1 - q)) :=
  lt_hit_of_corner hq hq1 hr hr1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

-- Tree route: r >= 0.88579 gives s > 0.66500288 and s^3 > 52096/177147,
-- where s is the total-hit value.
theorem tree_gt {q r : ℚ} (hq : 18482 / 100000 ≤ q) (hq1 : q ≤ 1)
    (hr : 88579 / 100000 ≤ r) (hr1 : r ≤ 1) :
    66500288 / 100000000 < q / (q + (1 - r) * (1 - q))
      ∧ 52096 / 177147 < (q / (q + (1 - r) * (1 - q))) ^ 3 := by
  have hs : 66500288 / 100000000 < q / (q + (1 - r) * (1 - q)) :=
    lt_hit_of_corner hq hq1 hr hr1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨hs, ?_⟩
  have hc3 : (52096 / 177147 : ℚ) < (66500288 / 100000000) ^ 3 := by norm_num
  have hs0 : (0 : ℚ) ≤ q / (q + (1 - r) * (1 - q)) :=
    le_trans (by norm_num) hs.le
  have h3 : (66500288 / 100000000 : ℚ) ^ 3
      < (q / (q + (1 - r) * (1 - q))) ^ 3 := by
    have hpos : (0 : ℚ) < (q / (q + (1 - r) * (1 - q)) - 66500288 / 100000000)
        * ((q / (q + (1 - r) * (1 - q))) ^ 2
          + (q / (q + (1 - r) * (1 - q))) * (66500288 / 100000000)
          + (66500288 / 100000000) ^ 2) :=
      mul_pos (sub_pos.mpr hs) (by positivity)
    nlinarith [hpos]
  linarith [hc3, h3]

#print axioms hit_ge_of_recurrence
#print axioms marginal_gt
#print axioms marginal_gt_064703
#print axioms tree_gt

end CollatzConjecture.JointHitThresholds
