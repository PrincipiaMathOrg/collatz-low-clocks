import Mathlib
import Collatz.Community.Ledger.HPeelPredDiv

/- Predecessor bounds companion for HPeelPred (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelPredBounds

open Collatz.Community.Ledger.HPeelSizeBounds

theorem pred_le_size_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b j ≤ b (j + k) + 3 ^ (j + k) := by
  have hle := pow_mul_b_le_of_g_eq_one_run hpeel hg (j := j) (k := k)
  have h1 : b j ≤ 2 ^ k * b j := by
    calc b j = 1 * b j := by ring
    _ ≤ 2 ^ k * b j := Nat.mul_le_mul_right (b j) Nat.one_le_two_pow
  omega

theorem pred_lt_pow_mul_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hb : Odd (b j))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b j < 2 ^ k * (b j + 3 ^ j) ∨ k = 0 := by
  by_cases hk : k = 0
  · exact Or.inr hk
  · left
    have hpos : 0 < b j + 3 ^ j := by positivity
    have h2 : 2 ≤ 2 ^ k := by
      calc (2 : ℕ) = 2 ^ 1 := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc b j < b j + 3 ^ j := by
          have : 0 < 3 ^ j := by positivity
          omega
    _ = 1 * (b j + 3 ^ j) := by ring
    _ ≤ 2 ^ k * (b j + 3 ^ j) :=
          Nat.mul_le_mul_right (b j + 3 ^ j) (by omega)

end Collatz.Community.Ledger.HPeelPredBounds
