import Mathlib
import Collatz.Community.Ledger.CycleNontrivialBounds
import Collatz.Community.Ledger.CycleProductBound
import Collatz.Community.Ledger.CycleProductBoundMax

/-! # Odd-step ratio of a nontrivial shortcut cycle

For a positive shortcut cycle `T^k n = n` with `e` odd steps:
* `three_pow_lt`: `3^e < 2^k` (from the product bound at the maximum point);
* `ratio`: if the cycle avoids `1`, also `2^k · 99781^e ≤ 299344^e`, using that every point
  exceeds `99780` (`CycleNontrivialBounds.points_gt`).
So `log 2 / log 3 · k > e ≥ k · log 2 / log (3 + 1/99781)`. -/

namespace CollatzConjecture.CycleNontrivialRatio


open CollatzConjecture Finset

theorem three_pow_lt {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n) :
    3 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) < 2 ^ k := by
  set M := (range k).sup fun i => shortcutStep^[i] n
  have hM : ∀ i < k, shortcutStep^[i] n ≤ M := fun i hi =>
    le_sup (f := fun i => shortcutStep^[i] n) (mem_range.mpr hi)
  have hM0 : 0 < M := lt_of_lt_of_le hn (hM 0 hk)
  have h := CycleProductBoundMax.pow_le_cycle hn hc hM
  generalize (∑ i ∈ range k, shortcutStep^[i] n % 2) = e at h ⊢
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using Nat.one_lt_two_pow (by omega : k ≠ 0)
  have hlt : (3 * M) ^ e < (3 * M + 1) ^ e := Nat.pow_lt_pow_left (by omega) (by omega)
  rw [mul_pow] at hlt
  have hMe : 0 < M ^ e := by positivity
  by_contra hge
  have := Nat.mul_le_mul_right (M ^ e) (not_lt.mp hge)
  omega

theorem ratio {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    3 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) < 2 ^ k ∧
      2 ^ k * 99781 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) ≤
        299344 ^ (∑ i ∈ range k, shortcutStep^[i] n % 2) :=
  ⟨three_pow_lt hk hn hc, CycleProductBound.cycle_pow_le (by norm_num) hc
    fun i _ => CycleNontrivialBounds.points_gt hk hn hc h1 i⟩

end CollatzConjecture.CycleNontrivialRatio
