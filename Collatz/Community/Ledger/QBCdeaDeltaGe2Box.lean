import Mathlib
import Collatz.Community.Ledger.QBCdeaMaxOverS

/-!
[lean-h] Stage 2 (finite box) of lean-8c44aa9dde76
(Q(B) delta>=2 CDEA elimination sharp c >= 1280/18531,
paper n-e0caf66a60).  Each diff is affine in c, so per enumerated
(delta,s,a,t=d-a) the three strict inequalities plus c in
[1280/18531,2] are linearly infeasible (exact script
audit/verify_thinking_e_qb_delta_ge2_cdea_sharp.py: 294 tuples,
worst max-diff 0 at (2,2,1,7), c=1280/18531).  Identification of
diffs with beta values is a caller hypothesis, NOT established.
Do-not-submit until stage1 lands / check slot frees.
-/

open CollatzConjecture.QBCdeaMaxOverS

namespace CollatzConjecture.QBCdeaDeltaGe2Box

set_option maxHeartbeats 1600000 in
theorem box_delta2 {a d s : ℕ} {c : ℝ}
    (ha1 : 1 ≤ a) (ha6 : a ≤ 6) (hd1 : a < d) (hd2 : d ≤ a + 7)
    (hs : s ≤ 4) (hc1 : 1280 / 18531 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 2))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 2))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  interval_cases a <;> interval_cases d <;> interval_cases s <;>
    by_contra h <;> push_neg at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    unfold diffA at hA <;> unfold diffD at hD <;> unfold diffM at hM <;>
    norm_num at hA hD hM <;> linarith

set_option maxHeartbeats 1600000 in
theorem box_delta3 {a d s : ℕ} {c : ℝ}
    (ha1 : 1 ≤ a) (ha6 : a ≤ 6) (hd1 : a < d) (hd2 : d ≤ a + 7)
    (hs : s ≤ 1) (hc1 : 1280 / 18531 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 3))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 3))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  interval_cases a <;> interval_cases d <;> interval_cases s <;>
    by_contra h <;> push_neg at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    unfold diffA at hA <;> unfold diffD at hD <;> unfold diffM at hM <;>
    norm_num at hA hD hM <;> linarith

/-- Range bound: 4 < (3/4)^a (3/2)^t, t <= 7 gives a <= 6
    (prod XUVY > 1 with delta >= 2 forces the factor 4). -/
theorem a_le_six_of_prod_gt_four {a t : ℕ} (ht : t ≤ 7)
    (h : 4 < (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t) : a ≤ 6 := by
  by_contra ha
  push_neg at ha
  have h1 : (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 7 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have h2 : (3 / 2 : ℝ) ^ t ≤ (3 / 2 : ℝ) ^ 7 :=
    pow_le_pow_right₀ (by norm_num) ht
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  norm_num at h3
  linarith

end CollatzConjecture.QBCdeaDeltaGe2Box
