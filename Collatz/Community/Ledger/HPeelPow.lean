import Mathlib
import Collatz.Community.Ledger.HPeelMono

/- Power-size companion for HPeelSize (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPow

open Collatz.Community.Ledger.HPeelSize

theorem pow_three_le_size_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    3 ^ (j + k) ≤ b (j + k) + 3 ^ (j + k) :=
  Nat.le_add_left _ _

theorem b_le_size_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b (j + k) ≤ b (j + k) + 3 ^ (j + k) :=
  Nat.le_add_right _ _

theorem size_pos_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    0 < b (j + k) + 3 ^ (j + k) := by
  have hpos : 0 < 3 ^ (j + k) := by positivity
  exact Nat.lt_of_lt_of_le hpos (Nat.le_add_left _ _)

end Collatz.Community.Ledger.HPeelPow
