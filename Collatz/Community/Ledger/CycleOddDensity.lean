import Collatz.Community.Ledger.NonConvergentOddDensitySharp
import Collatz.Community.Ledger.NonConvergentRecordRatio
import Collatz.Community.Ledger.CycleOddStepsTenMillion
import Collatz.Community.Ledger.CycleNontrivialRatio

/-!
Odd-step fraction of a nontrivial shortcut cycle: with `e` odd steps in period `k`,
`94/149 ≤ e/k < log 2 / log 3`, i.e. `94k ≤ 149e` and `3^e < 2^k`.
-/

namespace CollatzConjecture.CycleOddDensity


open CollatzConjecture Finset

theorem ratio {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    2 ^ k * 10000001 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)
      ≤ 30000004 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by
  have hm : ∀ i, 10000001 ≤ shortcutStep^[i] n := fun i =>
    CycleOddStepsTenMillion.points_gt hk hn hc h1 i
  have h := NonConvergentRecordRatio.seg_le hn hm k
  rw [hc] at h
  refine Nat.le_of_mul_le_mul_right ?_ hn
  calc _ = 2 ^ k * n * 10000001 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by ring
    _ ≤ _ := h

theorem density {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    94 * k ≤ 149 * ∑ i ∈ range k, shortcutStep^[i] n % 2 ∧
      3 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) < 2 ^ k :=
  ⟨NonConvergentOddDensitySharp.mul_le_of_numeric NonConvergentOddDensitySharp.numeric
    (ratio hk hn hc h1), (CycleNontrivialRatio.ratio hk hn hc h1).1⟩

end CollatzConjecture.CycleOddDensity
