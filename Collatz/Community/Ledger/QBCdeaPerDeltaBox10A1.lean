import Mathlib
import Collatz.Community.Ledger.QBCdeaPerDeltaStage1
import Collatz.Community.Ledger.QBCdeaPerDelta9Stage1
import Collatz.Community.Ledger.QBCdeaPerDeltaBox9A1

/- [lean-e] PREP do-not-submit: D=10 box a=1, D9..12 gap chain.
Ranges [(10, 5, 4), (11, 3, 2)], t<=21. Seq-gated behind 4ccee + 9Stage1 landing.
Beta identification caller hyp, NOT established. -/

open CollatzConjecture.QBCdeaPerDelta
open CollatzConjecture.QBCdeaPerDelta9

namespace CollatzConjecture.QBCdeaPerDeltaBox10A1

set_option maxHeartbeats 0 in
theorem box10_delta10_a1 {d s : ℕ} {c : ℝ}
    (hd1 : 1 < d) (hd2 : d ≤ 1 + 21)
    (hs : s ≤ 4) (hc1 : thr9 10 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ (s + 10))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ (s + 10))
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
    simp only [diffA, diffD, diffM, thr9] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

set_option maxHeartbeats 0 in
theorem box10_delta11_a1 {d s : ℕ} {c : ℝ}
    (hd1 : 1 < d) (hd2 : d ≤ 1 + 21)
    (hs : s ≤ 2) (hc1 : thr9 10 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ (s + 11))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ 1) ((1 / 2 : ℝ) ^ (s + 11))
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
    simp only [diffA, diffD, diffM, thr9] at hA hD hM hc1 <;>
    ring_nf at hA hD hM hc1 <;> linarith

end CollatzConjecture.QBCdeaPerDeltaBox10A1
