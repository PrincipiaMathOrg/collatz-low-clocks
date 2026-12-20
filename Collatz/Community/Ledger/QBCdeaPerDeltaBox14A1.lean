import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaStage1
import Collatz.Community.Ledger.QBCdeaPerDelta13Stage1
import Collatz.Community.Ledger.QBCdeaPerDeltaBox13A1

/- [lean-e] D=14 box a=1 for lean-4ccee954620f.
Ranges [(14, 5, 4), (15, 3, 2)], t<=28. Seq-gated behind 8416 Final + 13Stage1
landing + taking 4ccee. Beta identification caller hyp, NOT established. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDelta13

namespace CollatzConjecture.QBCdeaPerDeltaBox14A1

set_option maxHeartbeats 0 in
theorem box14_delta14_a1 {d s : ℕ} {c : ℝ}
    (hd1 : 1 < d) (hd2 : d ≤ 1 + 28)
    (hs : s ≤ 4) (hc1 : thr13 14 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ (s + 14))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ (s + 14))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ 1) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) 1) := by
  interval_cases d <;> interval_cases s <;>
    by_contra h <;> push Not at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    simp only [diffA, diffD, diffM, thr13] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

set_option maxHeartbeats 0 in
theorem box14_delta15_a1 {d s : ℕ} {c : ℝ}
    (hd1 : 1 < d) (hd2 : d ≤ 1 + 28)
    (hs : s ≤ 2) (hc1 : thr13 14 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ (s + 15))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ (s + 15))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ 1) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) 1) := by
  interval_cases d <;> interval_cases s <;>
    by_contra h <;> push Not at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    simp only [diffA, diffD, diffM, thr13] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

end CollatzConjecture.QBCdeaPerDeltaBox14A1
