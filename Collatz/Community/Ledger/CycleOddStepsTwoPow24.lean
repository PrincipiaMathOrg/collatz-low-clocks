import Mathlib
import Collatz.Community.Ledger.CollatzCyclePeriodTwoPow24
import Collatz.Community.Ledger.CycleOddStepsTenMillion

/-! # Size of a nontrivial shortcut cycle, at `2^24`

A positive shortcut cycle `T^k n = n` that avoids `1` has
* every point above `2^24` (`points_gt`, from `DescentTwoPow24.reachesOne_le`);
* period `k ≥ 19457` (`period_ge`, from `CollatzCyclePeriodTwoPow24.contains_one`);
* at least `12276` odd steps (`odd_steps_ge`): the product bound
  `2^k · 16777217^e ≤ 50331652^e` fails for `k ≥ 19457`, `e ≤ 12275`. -/

namespace CollatzConjecture.CycleOddStepsTwoPow24


open CollatzConjecture Finset

theorem points_gt {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) (i : ℕ) : 16777216 < shortcutStep^[i] n := by
  by_contra hle
  have hr := DescentTwoPow24.reachesOne_le _ (CycleOddFraction.iterate_pos hn i) (by omega)
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
  obtain ⟨a, ha, ha1⟩ := CycleNontrivialBounds.one_on_cycle hk hc hj
  exact h1 a ha ha1

theorem period_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : 19457 ≤ k := by
  by_contra hle
  obtain ⟨a, ha, ha1⟩ := CollatzCyclePeriodTwoPow24.contains_one hk (by omega) hn hc
  exact h1 a ha ha1

theorem odd_steps_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    12276 ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  have hprod := CycleProductBound.cycle_pow_le (m := 16777217) (by norm_num) hc
    fun i _ => points_gt hk hn hc h1 i
  have hk' := period_ge hk hn hc h1
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hprod ⊢
  by_contra he
  have h := CycleShortPeriodThousand.pow_mono (by omega : e ≤ 12275)
    CycleProductTwoPow24.numeric_odd
  have h2 : 2 ^ 19457 * 16777217 ^ e ≤ 2 ^ k * 16777217 ^ e :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk')
  omega

end CollatzConjecture.CycleOddStepsTwoPow24
