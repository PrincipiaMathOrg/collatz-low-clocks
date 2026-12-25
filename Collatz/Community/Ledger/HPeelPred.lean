import Mathlib
import Collatz.Community.Ledger.HPeelSizeBounds

/- Predecessor companion for HPeelSize (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPred

open Collatz.Community.Ledger.HPeelSize

theorem pow_dvd_size_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    2 ^ k ∣ b (j + k) + 3 ^ (j + k) := by
  have heq := size_eq_of_g_eq_one_run hpeel hg k
  rw [heq]
  exact ⟨b j + 3 ^ j, rfl⟩

end Collatz.Community.Ledger.HPeelPred
