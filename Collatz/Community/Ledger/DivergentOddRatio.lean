import Mathlib
import Collatz.Community.Ledger.NonConvergentRecordRatio

/-! # A divergent orbit has a high odd-step ratio infinitely often

If `n > 0` does not reach `1` and its shortcut orbit is unbounded, then beyond every index `N`
there is a time `k` with `2^k · 10000001^e < 30000004^e`, `e` the number of odd steps among the
first `k` (`ratio_infinitely_often`): take `k` with `T^k n` above `n` and above every earlier
point, and apply `NonConvergentRecordRatio.record_ratio`. -/

namespace CollatzConjecture.DivergentOddRatio


open CollatzConjecture Finset

theorem ratio_infinitely_often {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n)
    (hunb : ∀ B, ∃ i, B < shortcutStep^[i] n) (N : ℕ) :
    ∃ k, N ≤ k ∧ 2 ^ k * 10000001 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) <
      30000004 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by
  obtain ⟨k, hk⟩ := hunb (n + ∑ i ∈ range N, shortcutStep^[i] n)
  refine ⟨k, ?_, NonConvergentRecordRatio.record_ratio hn hbad (by omega)⟩
  by_contra hlt
  push_neg at hlt
  have := single_le_sum (f := fun i => shortcutStep^[i] n) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hlt)
  omega

end CollatzConjecture.DivergentOddRatio
