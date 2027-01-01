import Mathlib
import Collatz.Community.Ledger.TerrasScaled
import Collatz.Community.Ledger.NoShortCollatzCycle

/-! # Scaled Terras for `collatzStep`

Every shortcut iterate is a `collatzStep` iterate (`NoShortCollatzCycle.shortcut_in_orbit`).
So `TerrasScaled.density_zero_mul` transfers: for every `M`, almost every `n` has a
`collatzStep` iterate below `n / M`. -/

namespace CollatzConjecture.TerrasScaledCollatz



open CollatzConjecture Finset Filter Topology

open Classical in
theorem density_zero_mul (M : ℕ) :
    Tendsto (fun N : ℕ =>
      (((range N).filter fun n => ∀ j, n ≤ M * collatzStep^[j] n).card : ℝ) / N)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) (TerrasScaled.density_zero_mul M)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (card_le_card fun n hn => ?_)
  simp only [mem_filter] at hn ⊢
  refine ⟨hn.1, fun j => ?_⟩
  obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
  rw [hi]
  exact hn.2 i

end CollatzConjecture.TerrasScaledCollatz
