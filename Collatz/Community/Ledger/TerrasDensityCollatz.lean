import Mathlib
import Collatz.Community.Ledger.TerrasDensity
import Collatz.Community.Ledger.NoShortCollatzCycle

/-! # Terras's theorem for `collatzStep`

Every shortcut iterate is a `collatzStep` iterate (`NoShortCollatzCycle.shortcut_in_orbit`), so a
start whose `collatzStep` orbit never falls below it has the same property for the shortcut map.
Hence `TerrasDensity.density_zero` gives `density_zero`: the proportion of `n < N` whose
`collatzStep` orbit never drops below `n` tends to `0`. -/

namespace CollatzConjecture.TerrasDensityCollatz


open CollatzConjecture Finset Filter Topology

open Classical in
theorem density_zero :
    Tendsto (fun N : ℕ => (((range N).filter fun n => ∀ j, n ≤ collatzStep^[j] n).card : ℝ) / N)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) TerrasDensity.density_zero
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  refine ⟨hn.1, fun j => ?_⟩
  obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
  rw [hi]
  exact hn.2 i

end CollatzConjecture.TerrasDensityCollatz
