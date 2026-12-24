import Mathlib
import Collatz.Community.Ledger.HPeelDiv

/- Doubling-gap companion for HPeelSize (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelGap

open Collatz.Community.Ledger.HPeelSize

theorem size_succ_eq_two_mul_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b (j + (k + 1)) + 3 ^ (j + (k + 1)) =
      2 * (b (j + k) + 3 ^ (j + k)) := by
  rw [size_eq_of_g_eq_one_run hpeel hg (k + 1),
      size_eq_of_g_eq_one_run hpeel hg k]
  have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [h2]; ring

theorem size_gap_eq_size_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b (j + (k + 1)) + 3 ^ (j + (k + 1)) =
      (b (j + k) + 3 ^ (j + k)) + (b (j + k) + 3 ^ (j + k)) := by
  rw [size_succ_eq_two_mul_of_g_eq_one_run hpeel hg]; ring

theorem size_le_two_mul_succ_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b (j + k) + 3 ^ (j + k) ≤ b (j + (k + 1)) + 3 ^ (j + (k + 1)) := by
  rw [size_gap_eq_size_of_g_eq_one_run hpeel hg]
  exact Nat.le_add_right _ _

end Collatz.Community.Ledger.HPeelGap
