import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodThousand
import Collatz.Community.Ledger.CycleOddFraction

/-! # Size and period bounds for a nontrivial shortcut cycle

A positive shortcut cycle that avoids `1` has every point above `99780` (`points_gt`) and
period above `1000` (`period_gt`). Both follow from `CycleShortPeriodThousand`:
`reachesOne_le` for the points and `contains_one` for the period. -/

namespace CollatzConjecture.CycleNontrivialBounds


open CollatzConjecture

/-- A point of a shortcut cycle that eventually reaches `1` puts `1` on the cycle. -/
theorem one_on_cycle {k n i j : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (hj : shortcutStep^[j] (shortcutStep^[i] n) = 1) : ∃ a < k, shortcutStep^[a] n = 1 := by
  refine ⟨(j + i) % k, Nat.mod_lt _ hk, ?_⟩
  have hp : Function.IsPeriodicPt shortcutStep k n := hc
  rw [hp.iterate_mod_apply, Function.iterate_add_apply, hj]

theorem points_gt {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) (i : ℕ) : 99780 < shortcutStep^[i] n := by
  by_contra hle
  have hr := CycleShortPeriodThousand.reachesOne_le _ (CycleOddFraction.iterate_pos hn i)
    (by omega)
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
  obtain ⟨a, ha, ha1⟩ := one_on_cycle hk hc hj
  exact h1 a ha ha1

theorem period_gt {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : 1000 < k := by
  by_contra hle
  obtain ⟨a, ha, ha1⟩ := CycleShortPeriodThousand.contains_one hk (by omega) hn hc
  exact h1 a ha ha1

end CollatzConjecture.CycleNontrivialBounds
