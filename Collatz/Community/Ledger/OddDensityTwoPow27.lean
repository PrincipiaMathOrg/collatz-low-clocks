import Mathlib
import Collatz.Community.Ledger.CycleOddStepsTwoPow27
import Collatz.Community.Ledger.OddDensityTwoPow24

/-! # Odd-step density `≥ 30537/48400` at `2^27`

As `OddDensityTwoPow24`, with every point of a non-convergent orbit above `2^27`
(`shortcut_gt`) and `m = 2^27 + 1`. `30537/48400 ≈ 0.63092975207` satisfies
`(3m+1)^30537 ≤ 2^48400 m^30537` (`numeric`); it is the best such fraction with denominator
below `60000`, against `log 2/log 3 ≈ 0.63092975357`. -/

namespace CollatzConjecture.OddDensityTwoPow27



open CollatzConjecture Finset

theorem shortcut_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    134217728 < shortcutStep^[i] n := by
  obtain ⟨j, hj⟩ := NoShortCollatzCycle.shortcut_in_orbit n i
  rw [hj]
  exact CollatzCyclePeriodTwoPow27.collatz_gt hn hbad j

set_option maxHeartbeats 0 in
theorem numeric : (3 * 134217729 + 1) ^ 30537 ≤ 2 ^ 48400 * 134217729 ^ 30537 := by
  decide +kernel

theorem window_ratio {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, 2 ^ k * 134217729 ^ (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2)
      ≤ (3 * 134217729 + 1) ^ (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2) := by
  obtain ⟨i, hi, hmin⟩ := NonConvergentTailMinima.tail_min shortcutStep n N
  refine ⟨i, hi, fun k => ?_⟩
  have hx : 0 < shortcutStep^[i] n := CycleOddFraction.iterate_pos hn i
  have hm : ∀ j, 134217729 ≤ shortcutStep^[j] (shortcutStep^[i] n) := fun j => by
    rw [← Function.iterate_add_apply]
    exact shortcut_gt hn hbad _
  have h := NonConvergentRecordRatio.seg_le hx hm k
  generalize ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 = e at h ⊢
  have hle := hmin k
  have hy : 0 < shortcutStep^[k] (shortcutStep^[i] n) := lt_of_lt_of_le hx hle
  refine Nat.le_of_mul_le_mul_right ?_ hy
  calc 2 ^ k * 134217729 ^ e * shortcutStep^[k] (shortcutStep^[i] n)
      = 2 ^ k * shortcutStep^[k] (shortcutStep^[i] n) * 134217729 ^ e := by ring
    _ ≤ (3 * 134217729 + 1) ^ e * shortcutStep^[i] n := h
    _ ≤ (3 * 134217729 + 1) ^ e * shortcutStep^[k] (shortcutStep^[i] n) :=
      Nat.mul_le_mul_left _ hle

/-- Past any time, a non-convergent orbit has a point from which every window of `k`
shortcut steps contains at least `30537k/48400` odd steps. -/
theorem odd_density {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k,
      30537 * k ≤ 48400 * ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 := by
  obtain ⟨i, hi, h⟩ := window_ratio hn hbad N
  exact ⟨i, hi, fun k => OddDensityTwoPow24.mul_le_of_numeric (by norm_num) numeric (h k)⟩

theorem cycle_ratio {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    2 ^ k * 134217729 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)
      ≤ (3 * 134217729 + 1) ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by
  have hm : ∀ i, 134217729 ≤ shortcutStep^[i] n := fun i =>
    CycleOddStepsTwoPow27.points_gt hk hn hc h1 i
  have h := NonConvergentRecordRatio.seg_le hn hm k
  rw [hc] at h
  refine Nat.le_of_mul_le_mul_right ?_ hn
  calc _ = 2 ^ k * n * 134217729 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by ring
    _ ≤ _ := h

/-- A nontrivial shortcut cycle of period `k` with `e` odd steps has `30537k ≤ 48400e`. -/
theorem cycle_density {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    30537 * k ≤ 48400 * ∑ i ∈ range k, shortcutStep^[i] n % 2 :=
  OddDensityTwoPow24.mul_le_of_numeric (by norm_num) numeric (cycle_ratio hk hn hc h1)

end CollatzConjecture.OddDensityTwoPow27
