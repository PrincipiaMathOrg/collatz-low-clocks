import Mathlib
import Collatz.Community.Ledger.HPeelPred

/- Predecessor quotient companion for HPeelPred (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPredDiv

open Collatz.Community.Ledger.HPeelSize

theorem size_div_pow_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    (b (j + k) + 3 ^ (j + k)) / 2 ^ k = b j + 3 ^ j := by
  have heq := size_eq_of_g_eq_one_run hpeel hg k
  rw [heq]
  have hpos : 0 < 2 ^ k := by positivity
  exact Nat.mul_div_cancel_left _ hpos

end Collatz.Community.Ledger.HPeelPredDiv
