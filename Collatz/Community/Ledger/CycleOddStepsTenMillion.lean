import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodTenMillion
import Collatz.Community.Ledger.CycleNontrivialBounds
import Collatz.Community.Ledger.CycleProductBound

/-! # Size of a nontrivial shortcut cycle

A positive shortcut cycle `T^k n = n` that avoids `1` has
* every point above `10^7` (`points_gt`, from `DescentTenMillion.reachesOne_le`);
* period `k ≥ 17349` (`period_ge`, from `CycleShortPeriodTenMillion.contains_one`);
* at least `10946` odd steps (`odd_steps_ge`): the product bound
  `2^k · 10000001^e ≤ 30000004^e` fails for `k ≥ 17349`, `e ≤ 10945`. -/

namespace CollatzConjecture.CycleOddStepsTenMillion


open CollatzConjecture Finset

theorem points_gt {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) (i : ℕ) : 10000000 < shortcutStep^[i] n := by
  by_contra hle
  have hr := DescentTenMillion.reachesOne_le _ (CycleOddFraction.iterate_pos hn i) (by omega)
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
  obtain ⟨a, ha, ha1⟩ := CycleNontrivialBounds.one_on_cycle hk hc hj
  exact h1 a ha ha1

theorem period_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : 17349 ≤ k := by
  by_contra hle
  obtain ⟨a, ha, ha1⟩ := CycleShortPeriodTenMillion.contains_one hk (by omega) hn hc
  exact h1 a ha ha1

theorem numeric : (3 * 10000001 + 1) ^ 10945 < 2 ^ 17349 * 10000001 ^ 10945 := by
  decide +kernel

theorem odd_steps_ge {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    10946 ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  have hprod := CycleProductBound.cycle_pow_le (m := 10000001) (by norm_num) hc
    fun i _ => points_gt hk hn hc h1 i
  have hk' := period_ge hk hn hc h1
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hprod ⊢
  by_contra he
  have h := CycleShortPeriodThousand.pow_mono (by omega : e ≤ 10945) numeric
  have h2 : 2 ^ 17349 * 10000001 ^ e ≤ 2 ^ k * 10000001 ^ e :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk')
  omega

end CollatzConjecture.CycleOddStepsTenMillion
