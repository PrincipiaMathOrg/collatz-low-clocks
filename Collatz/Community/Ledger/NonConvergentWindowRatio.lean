import Mathlib
import Collatz.Community.Ledger.NonConvergentRecordRatio
import Collatz.Community.Ledger.NonConvergentTailMinima

/-! # Every window after a tail minimum has a high odd-step ratio

Let `n > 0` not reach `1`. Beyond every index `N` there is an orbit point `x = T^i n` that no later
point undercuts (`NonConvergentTailMinima.tail_min`). From `x`, every window of `k` steps with `e`
odd steps satisfies `2^k · 10000001^e ≤ 30000004^e` (`window_ratio`), by
`NonConvergentRecordRatio.seg_le` with `x ≤ T^k x`. This holds for divergent orbits and for
eventual cycles alike. -/

namespace CollatzConjecture.NonConvergentWindowRatio


open CollatzConjecture Finset

theorem window_ratio {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, 2 ^ k * 10000001 ^ (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2)
      ≤ 30000004 ^ (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2) := by
  obtain ⟨i, hi, hmin⟩ := NonConvergentTailMinima.tail_min shortcutStep n N
  refine ⟨i, hi, fun k => ?_⟩
  have hx : 0 < shortcutStep^[i] n := CycleOddFraction.iterate_pos hn i
  have hm : ∀ j, 10000001 ≤ shortcutStep^[j] (shortcutStep^[i] n) := fun j => by
    rw [← Function.iterate_add_apply]
    exact NonConvergentRecordRatio.shortcut_gt hn hbad _
  have h := NonConvergentRecordRatio.seg_le hx hm k
  generalize ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 = e at h ⊢
  have hle := hmin k
  have hy : 0 < shortcutStep^[k] (shortcutStep^[i] n) := lt_of_lt_of_le hx hle
  have h2 : 2 ^ k * 10000001 ^ e * shortcutStep^[k] (shortcutStep^[i] n) ≤
      30000004 ^ e * shortcutStep^[k] (shortcutStep^[i] n) := by
    calc 2 ^ k * 10000001 ^ e * shortcutStep^[k] (shortcutStep^[i] n)
        = 2 ^ k * shortcutStep^[k] (shortcutStep^[i] n) * 10000001 ^ e := by ring
      _ ≤ (3 * 10000001 + 1) ^ e * shortcutStep^[i] n := h
      _ ≤ (3 * 10000001 + 1) ^ e * shortcutStep^[k] (shortcutStep^[i] n) :=
        Nat.mul_le_mul_left _ hle
      _ = 30000004 ^ e * shortcutStep^[k] (shortcutStep^[i] n) := by norm_num
  exact Nat.le_of_mul_le_mul_right h2 hy

end CollatzConjecture.NonConvergentWindowRatio
