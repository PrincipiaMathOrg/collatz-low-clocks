import Mathlib
import Collatz.Community.Ledger.OpenStepsAboveMillion
import Collatz.Community.Ledger.CycleShortPeriodTenMillion

/-! # The two open steps, restricted to orbits above `10^7`

Sharper form of `OpenStepsAboveMillion`, from `DescentTenMillion.reachesOne_le` and
`CycleShortPeriodTenMillion.periodic_point`:
* `collatz_gt`: a non-convergent orbit stays above `10^7`;
* `noNontrivialCycle_of_large`: it suffices to exclude cycles of period `p > 17348` with every
  point above `10^7`;
* `noDivergentOrbit_of_large`: it suffices to bound orbits with every point above `10^7`. -/

namespace CollatzConjecture.OpenStepsAboveTenMillion


open CollatzConjecture

theorem collatz_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    10000000 < collatzStep^[i] n := by
  by_contra hle
  exact hbad ((reachesOne_iff_iterate i n).mp (DescentTenMillion.reachesOne_le _
    (CollatzCycleAboveMillion.iterate_pos hn i) (by omega)))

theorem noNontrivialCycle_of_large
    (H : ∀ n p, 0 < n → 17348 < p → (∀ i, 10000000 < collatzStep^[i] n) →
      collatzStep^[p] n = n → False) : NoNontrivialCycle := by
  intro n p hn hp hc
  by_contra hne
  have hbad : ¬ReachesOne n := fun hr => by
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
    obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
    exact hne (CollatzCycleAboveMillion.of_reaches hp hc (hi ▸ hj))
  rcases Nat.lt_or_ge 17348 p with h | h
  · exact H n p hn h (collatz_gt hn hbad) hc
  · exact hne (CycleShortPeriodTenMillion.periodic_point n p hn hp h hc)

theorem noDivergentOrbit_of_large
    (H : ∀ n, 0 < n → (∀ i, 10000000 < collatzStep^[i] n) → ∃ B, ∀ m, collatzStep^[m] n ≤ B) :
    NoDivergentOrbit :=
  OpenStepsAboveMillion.noDivergentOrbit_of_large fun n hn _ => by
    by_cases hr : ReachesOne n
    · obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
      obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
      exact OpenStepsAboveMillion.bounded_of_hits_one (hi ▸ hj)
    · exact H n hn (collatz_gt hn hr)

end CollatzConjecture.OpenStepsAboveTenMillion
