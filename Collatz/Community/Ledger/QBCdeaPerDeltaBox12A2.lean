import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaStage1
import Collatz.Community.Ledger.QBCdeaPerDelta9Stage1
import Collatz.Community.Ledger.QBCdeaPerDeltaBox9A1

/- [lean-e] PREP do-not-submit: D=12 box a=2, D9..12 gap chain.
Ranges [(12, 4, 3), (13, 2, 1)], t<=24. Seq-gated behind 4ccee + 9Stage1 landing.
Beta identification caller hyp, NOT established. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDelta9

namespace CollatzConjecture.QBCdeaPerDeltaBox12A2

set_option maxHeartbeats 0 in
theorem box12_delta12_a2 {d s : ℕ} {c : ℝ}
    (hd1 : 2 < d) (hd2 : d ≤ 2 + 24)
    (hs : s ≤ 3) (hc1 : thr9 12 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ (s + 12))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ (s + 12))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ 2) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) 2) := by
  interval_cases d <;> interval_cases s <;>
    by_contra h <;> push Not at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    simp only [diffA, diffD, diffM, thr9] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

set_option maxHeartbeats 0 in
theorem box12_delta13_a2 {d s : ℕ} {c : ℝ}
    (hd1 : 2 < d) (hd2 : d ≤ 2 + 24)
    (hs : s ≤ 1) (hc1 : thr9 12 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ (s + 13))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ (s + 13))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ 2) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) 2) := by
  interval_cases d <;> interval_cases s <;>
    by_contra h <;> push Not at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    simp only [diffA, diffD, diffM, thr9] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

end CollatzConjecture.QBCdeaPerDeltaBox12A2
