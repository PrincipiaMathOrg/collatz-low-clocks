import Mathlib
import Collatz.Community.Ledger.CycleOddStepsTwoPow24
import Collatz.Community.Ledger.NonConvergentRecordRatio
import Collatz.Community.Ledger.NonConvergentTailMinima

/-! # Odd-step density `≥ 306/485` at `2^24`

Every point of a non-convergent orbit exceeds `2^24` (`shortcut_gt`). As in
`NonConvergentWindowRatio`, from a tail minimum every window of `k` steps with `e` odd steps has
`2^k · m^e ≤ (3m+1)^e` at `m = 2^24 + 1` (`window_ratio`), and so does a full lap of a nontrivial
cycle (`cycle_ratio`). Any `a/b` with `(3m+1)^a ≤ 2^b m^a` then bounds `e/k` from below
(`mul_le_of_numeric`); `306/485 ≈ 0.630928` works (`numeric`), against `log 2/log 3 ≈ 0.630930`. -/

namespace CollatzConjecture.OddDensityTwoPow24


open CollatzConjecture Finset

theorem shortcut_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    16777216 < shortcutStep^[i] n := by
  obtain ⟨j, hj⟩ := NoShortCollatzCycle.shortcut_in_orbit n i
  rw [hj]
  exact CollatzCyclePeriodTwoPow24.collatz_gt hn hbad j

theorem mul_le_of_numeric {m a b k e : ℕ} (hm : 0 < m) (hab : (3 * m + 1) ^ a ≤ 2 ^ b * m ^ a)
    (h : 2 ^ k * m ^ e ≤ (3 * m + 1) ^ e) : a * k ≤ b * e := by
  have h1 : 2 ^ (a * k) * m ^ (a * e) ≤ 2 ^ (b * e) * m ^ (a * e) := calc
    2 ^ (a * k) * m ^ (a * e) = (2 ^ k * m ^ e) ^ a := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k a, mul_comm e a]
    _ ≤ ((3 * m + 1) ^ e) ^ a := Nat.pow_le_pow_left h a
    _ = ((3 * m + 1) ^ a) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm e a]
    _ ≤ (2 ^ b * m ^ a) ^ e := Nat.pow_le_pow_left hab e
    _ = 2 ^ (b * e) * m ^ (a * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1
    (Nat.le_of_mul_le_mul_right h1 (pow_pos hm _))

set_option maxHeartbeats 0 in
theorem numeric : (3 * 16777217 + 1) ^ 306 ≤ 2 ^ 485 * 16777217 ^ 306 := by
  decide +kernel

theorem window_ratio {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, 2 ^ k * 16777217 ^ (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2)
      ≤ (3 * 16777217 + 1) ^ (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2) := by
  obtain ⟨i, hi, hmin⟩ := NonConvergentTailMinima.tail_min shortcutStep n N
  refine ⟨i, hi, fun k => ?_⟩
  have hx : 0 < shortcutStep^[i] n := CycleOddFraction.iterate_pos hn i
  have hm : ∀ j, 16777217 ≤ shortcutStep^[j] (shortcutStep^[i] n) := fun j => by
    rw [← Function.iterate_add_apply]
    exact shortcut_gt hn hbad _
  have h := NonConvergentRecordRatio.seg_le hx hm k
  generalize ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 = e at h ⊢
  have hle := hmin k
  have hy : 0 < shortcutStep^[k] (shortcutStep^[i] n) := lt_of_lt_of_le hx hle
  refine Nat.le_of_mul_le_mul_right ?_ hy
  calc 2 ^ k * 16777217 ^ e * shortcutStep^[k] (shortcutStep^[i] n)
      = 2 ^ k * shortcutStep^[k] (shortcutStep^[i] n) * 16777217 ^ e := by ring
    _ ≤ (3 * 16777217 + 1) ^ e * shortcutStep^[i] n := h
    _ ≤ (3 * 16777217 + 1) ^ e * shortcutStep^[k] (shortcutStep^[i] n) :=
      Nat.mul_le_mul_left _ hle

/-- Past any time, a non-convergent orbit has a point from which every window of `k`
shortcut steps contains at least `306k/485` odd steps. -/
theorem odd_density {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, 306 * k ≤ 485 * ∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 := by
  obtain ⟨i, hi, h⟩ := window_ratio hn hbad N
  exact ⟨i, hi, fun k => mul_le_of_numeric (by norm_num) numeric (h k)⟩

theorem cycle_ratio {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    2 ^ k * 16777217 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2)
      ≤ (3 * 16777217 + 1) ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by
  have hm : ∀ i, 16777217 ≤ shortcutStep^[i] n := fun i =>
    CycleOddStepsTwoPow24.points_gt hk hn hc h1 i
  have h := NonConvergentRecordRatio.seg_le hn hm k
  rw [hc] at h
  refine Nat.le_of_mul_le_mul_right ?_ hn
  calc _ = 2 ^ k * n * 16777217 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) := by ring
    _ ≤ _ := h

/-- A nontrivial shortcut cycle of period `k` with `e` odd steps has `306k ≤ 485e`. -/
theorem cycle_density {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    306 * k ≤ 485 * ∑ i ∈ range k, shortcutStep^[i] n % 2 :=
  mul_le_of_numeric (by norm_num) numeric (cycle_ratio hk hn hc h1)

end CollatzConjecture.OddDensityTwoPow24
