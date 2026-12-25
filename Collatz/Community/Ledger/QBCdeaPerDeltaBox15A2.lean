import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaStage1
import Collatz.Community.Ledger.QBCdeaPerDelta13Stage1
import Collatz.Community.Ledger.QBCdeaPerDeltaBox13A1

/- [lean-e] D=15 box a=2 for lean-4ccee954620f.
Ranges [(15, 4, 3), (16, 2, 1)], t<=29. Seq-gated behind 8416 Final + 13Stage1
landing + taking 4ccee. Beta identification caller hyp, NOT established. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDelta13

namespace CollatzConjecture.QBCdeaPerDeltaBox15A2

set_option maxHeartbeats 0 in
theorem box15_delta15_a2 {d s : ℕ} {c : ℝ}
    (hd1 : 2 < d) (hd2 : d ≤ 2 + 29)
    (hs : s ≤ 3) (hc1 : thr13 15 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ (s + 15))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ (s + 15))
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
    simp only [diffA, diffD, diffM, thr13] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

set_option maxHeartbeats 0 in
theorem box15_delta16_a2 {d s : ℕ} {c : ℝ}
    (hd1 : 2 < d) (hd2 : d ≤ 2 + 29)
    (hs : s ≤ 1) (hc1 : thr13 15 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ (s + 16))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ (s + 16))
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
    simp only [diffA, diffD, diffM, thr13] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

end CollatzConjecture.QBCdeaPerDeltaBox15A2
