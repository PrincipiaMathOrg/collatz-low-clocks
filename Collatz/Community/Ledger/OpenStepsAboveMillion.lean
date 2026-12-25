import Mathlib
import Collatz.Reduction
import Collatz.Community.Ledger.CounterexampleShapeMillion

/-! # The two open steps, restricted to orbits above `10^6`

* `noNontrivialCycle_of_large`: to prove `NoNontrivialCycle` it suffices to exclude cycles of
  period `p > 4700` all of whose points exceed `10^6`.
* `noDivergentOrbit_of_large`: to prove `NoDivergentOrbit` it suffices to bound every orbit all
  of whose points exceed `10^6`.

Both use `FiniteConvergenceMillion.reachesOne_le_million`; the cycle reduction also uses
`CycleShortPeriodMillion.periodic_point`. -/

namespace CollatzConjecture.OpenStepsAboveMillion


open CollatzConjecture

theorem noNontrivialCycle_of_large
    (H : ∀ n p, 0 < n → 4700 < p → (∀ i, 1000000 < collatzStep^[i] n) →
      collatzStep^[p] n = n → False) : NoNontrivialCycle := by
  intro n p hn hp hc
  by_contra hne
  have hgt := CollatzCycleAboveMillion.points_gt hn hp hc hne
  rcases Nat.lt_or_ge 4700 p with h | h
  · exact H n p hn h hgt hc
  · exact hne (CycleShortPeriodMillion.periodic_point n p hn hp h hc)

/-- An orbit that hits `1` is bounded. -/
theorem bounded_of_hits_one {n m₀ : ℕ} (hm₀ : collatzStep^[m₀] n = 1) :
    ∃ B, ∀ m, collatzStep^[m] n ≤ B := by
  refine ⟨4 + ∑ k ∈ Finset.range m₀, collatzStep^[k] n, fun m => ?_⟩
  rcases lt_or_ge m m₀ with hlt | hge
  · have := Finset.single_le_sum (f := fun k => collatzStep^[k] n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hlt)
    omega
  · have heq : collatzStep^[m] n = collatzStep^[m - m₀] 1 := by
      rw [← hm₀, ← Function.iterate_add_apply, Nat.sub_add_cancel hge]
    rw [heq]
    rcases iterate_one_mem (m - m₀) with h1 | h1 | h1 <;> rw [h1] <;> omega

theorem noDivergentOrbit_of_large
    (H : ∀ n, 0 < n → (∀ i, 1000000 < collatzStep^[i] n) → ∃ B, ∀ m, collatzStep^[m] n ≤ B) :
    NoDivergentOrbit := by
  intro n hn
  by_cases hr : ReachesOne n
  · obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
    obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
    exact bounded_of_hits_one (hi ▸ hj)
  · exact H n hn (NonConvergentAboveMillion.collatz_gt hn hr)

end CollatzConjecture.OpenStepsAboveMillion
