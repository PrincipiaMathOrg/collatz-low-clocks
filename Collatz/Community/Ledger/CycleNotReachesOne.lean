import Collatz.Community.Ledger.NonConvergentOddDensitySharp
import Collatz.Community.Ledger.NonConvergentModFour
import Collatz.Community.Ledger.CycleNontrivialBounds

/-!
A point of a nontrivial shortcut cycle does not reach `1`, so the non-convergent window
results apply inside the cycle: some cycle point starts windows of odd density `≥ 94/149`
for every length, and some cycle point is `≡ 3 (mod 4)`.
-/

namespace CollatzConjecture.CycleNotReachesOne


open CollatzConjecture Finset

theorem not_reachesOne {k n : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : ¬ReachesOne n := by
  rw [reachesOne_iff_shortcut]
  rintro ⟨j, hj⟩
  obtain ⟨a, ha, h⟩ := CycleNontrivialBounds.one_on_cycle (i := 0) (j := j) hk hc hj
  exact h1 a ha h

theorem window_density {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    ∃ i, ∀ l, 94 * l ≤ 149 * ∑ j ∈ range l, shortcutStep^[j] (shortcutStep^[i] n) % 2 :=
  let ⟨i, _, h⟩ := NonConvergentOddDensitySharp.odd_density hn (not_reachesOne hk hc h1) 0
  ⟨i, h⟩

theorem mod_four {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) : ∃ i, shortcutStep^[i] n % 4 = 3 :=
  let ⟨i, _, h⟩ := NonConvergentModFour.mod_four hn (not_reachesOne hk hc h1) 0
  ⟨i, h⟩

end CollatzConjecture.CycleNotReachesOne
