import Mathlib
import Collatz.Community.Ledger.HPeelParity

/- Exact divisibility companion for HPeelSize (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelDiv

open Collatz.Community.Ledger.HPeelSize

theorem pow_two_dvd_size_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    2 ^ k ∣ b (j + k) + 3 ^ (j + k) := by
  rw [size_eq_of_g_eq_one_run hpeel hg k]
  exact ⟨b j + 3 ^ j, rfl⟩

theorem size_div_pow_two_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    (b (j + k) + 3 ^ (j + k)) / 2 ^ k = b j + 3 ^ j := by
  rw [size_eq_of_g_eq_one_run hpeel hg k]
  exact Nat.mul_div_cancel_left _ (by positivity)

theorem size_mod_pow_two_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    (b (j + k) + 3 ^ (j + k)) % 2 ^ k = 0 := by
  exact Nat.mod_eq_zero_of_dvd (pow_two_dvd_size_of_g_eq_one_run hpeel hg)

end Collatz.Community.Ledger.HPeelDiv
