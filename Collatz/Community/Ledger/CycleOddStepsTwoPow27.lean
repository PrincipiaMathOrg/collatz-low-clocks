import Mathlib
import Collatz.Community.Ledger.CollatzCyclePeriodTwoPow27
import Collatz.Community.Ledger.CycleOddStepsTwoPow26

/-! # Size of a nontrivial shortcut cycle, at `2^27`

A positive shortcut cycle `T^k n = n` that avoids `1` has
* every point above `2^27` (`points_gt`, from `DescentTwoPow27.reachesOne_le`);
* period `k ≥ 24727` (`period_ge`, from `CollatzCyclePeriodTwoPow27.contains_one`);
* at least `15601` odd steps (`odd_steps_ge`): the product bound
  `2^k · 134217729^e ≤ 402653188^e` fails for `k ≥ 24727`, `e ≤ 15600`. -/

namespace CollatzConjecture.CycleOddStepsTwoPow27



open CollatzConjecture Finset

theorem points_gt {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) (i : ℕ) : 134217728 < shortcutStep^[i] n := by
  by_contra hle
  have hr := DescentTwoPow27.reachesOne_le _ (CycleOddFraction.iterate_pos hn i) (by omega)
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
  obtain ⟨a, ha, ha1⟩ := CycleNontrivialBounds.one_on_cycle hk hc hj
  exact h1 a ha ha1

theorem period_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : 24727 ≤ k := by
  by_contra hle
  obtain ⟨a, ha, ha1⟩ := CollatzCyclePeriodTwoPow27.contains_one hk (by omega) hn hc
  exact h1 a ha ha1

theorem odd_steps_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    15601 ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  have hprod := CycleProductBound.cycle_pow_le (m := 134217729) (by norm_num) hc
    fun i _ => points_gt hk hn hc h1 i
  have hk' := period_ge hk hn hc h1
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hprod ⊢
  by_contra he
  have h := CycleShortPeriodThousand.pow_mono (by omega : e ≤ 15600)
    CycleProductTwoPow27.numeric_odd
  have h2 : 2 ^ 24727 * 134217729 ^ e ≤ 2 ^ k * 134217729 ^ e :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk')
  omega

end CollatzConjecture.CycleOddStepsTwoPow27
