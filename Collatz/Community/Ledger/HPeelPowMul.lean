import Mathlib
import Collatz.Community.Ledger.HPeelPow

/- Product power-size companion for HPeelPow (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPowMul

open Collatz.Community.Ledger.HPeelSize

theorem pow_mul_pow_three_le_size_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    2 ^ k * 3 ^ j ≤ b (j + k) + 3 ^ (j + k) := by
  have heq := size_eq_of_g_eq_one_run hpeel hg k
  have hle : 2 ^ k * 3 ^ j ≤ 2 ^ k * (b j + 3 ^ j) := by
    have h1 : 3 ^ j ≤ b j + 3 ^ j := Nat.le_add_left _ _
    calc 2 ^ k * 3 ^ j = 3 ^ j * 2 ^ k := by ring
    _ ≤ (b j + 3 ^ j) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h1
    _ = 2 ^ k * (b j + 3 ^ j) := by ring
  rw [heq]
  exact hle

end Collatz.Community.Ledger.HPeelPowMul
