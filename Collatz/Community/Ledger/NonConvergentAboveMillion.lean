import Mathlib
import Collatz.Community.Ledger.CollatzCycleAboveMillion

/-! # A non-convergent orbit stays above `10^6`

If `n > 0` does not reach `1`, then every `collatzStep` iterate and every shortcut iterate of `n`
exceeds `10^6`. From `FiniteConvergenceMillion.reachesOne_le_million`. -/

namespace CollatzConjecture.NonConvergentAboveMillion


open CollatzConjecture

theorem collatz_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    1000000 < collatzStep^[i] n := by
  by_contra hle
  exact hbad ((reachesOne_iff_iterate i n).mp (FiniteConvergenceMillion.reachesOne_le_million _
    (CollatzCycleAboveMillion.iterate_pos hn i) (by omega)))

theorem shortcut_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    1000000 < shortcutStep^[i] n := by
  obtain ⟨j, hj⟩ := NoShortCollatzCycle.shortcut_in_orbit n i
  rw [hj]
  exact collatz_gt hn hbad j

end CollatzConjecture.NonConvergentAboveMillion
