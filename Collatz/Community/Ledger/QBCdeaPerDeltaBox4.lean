import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaStage1
import Collatz.Community.Ledger.QBCdeaPerDeltaBox3

/- [lean-e] Stage 2 of lean-8416eebc1ba8: D=4 finite box.
Each diff affine in c; enumerated (delta,a,d,s) with c in
[thr 4, 2] linearly infeasible for all three diffs negative
(exact script audit/verify_thinking_e_qb_cdea_per_delta.py:
D=3 box=306 worst=0 extremal delta=3 s=2 a=1 t=8 c=thr).
Ranges are the prod>1 ranges; beta identification caller hyp.
Do-not-submit until QBCdeaPerDeltaStage1 lands. -/

open CollatzConjecture.QBCdeaPerDelta

namespace CollatzConjecture.QBCdeaPerDeltaBox4

set_option maxHeartbeats 0 in
theorem box4_delta4 {a d s : ℕ} {c : ℝ}
    (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hd1 : a < d) (hd2 : d ≤ a + 10)
    (hs : s ≤ 3) (hc1 : thr 4 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 4))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 4))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  interval_cases a <;> interval_cases d <;> interval_cases s <;>
    by_contra h <;> push Not at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    simp only [diffA, diffD, diffM, thr] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

set_option maxHeartbeats 0 in
theorem box4_delta5 {a d s : ℕ} {c : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hd1 : a < d) (hd2 : d ≤ a + 10)
    (hs : s ≤ 1) (hc1 : thr 4 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 5))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 5))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  interval_cases a <;> interval_cases d <;> interval_cases s <;>
    by_contra h <;> push Not at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    simp only [diffA, diffD, diffM, thr] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

end CollatzConjecture.QBCdeaPerDeltaBox4
