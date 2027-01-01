import Mathlib
import Collatz.Community.Ledger.HPeelPred

/- Monotonicity companion for HPeelSize/HPeelPred (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelMono

open Collatz.Community.Ledger.HPeelSize
open Collatz.Community.Ledger.HPeelPred

theorem size_le_size_add_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b j + 3 ^ j ≤ b (j + k) + 3 ^ (j + k) := by
  rw [size_eq_of_g_eq_one_run hpeel hg k]
  calc b j + 3 ^ j = 1 * (b j + 3 ^ j) := by ring
  _ ≤ 2 ^ k * (b j + 3 ^ j) :=
        Nat.mul_le_mul_right (b j + 3 ^ j) Nat.one_le_two_pow

theorem size_lt_size_add_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hk : 0 < k)
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b j + 3 ^ j < b (j + k) + 3 ^ (j + k) := by
  rw [size_eq_of_g_eq_one_run hpeel hg k]
  have hpos : 0 < b j + 3 ^ j := by positivity
  have h2 : 2 ≤ 2 ^ k := by
    calc (2 : ℕ) = 2 ^ 1 := by ring
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc b j + 3 ^ j = 1 * (b j + 3 ^ j) := by ring
  _ < 2 * (b j + 3 ^ j) := by omega
  _ ≤ 2 ^ k * (b j + 3 ^ j) :=
        Nat.mul_le_mul_right (b j + 3 ^ j) h2

theorem size_add_le_size_add_add_of_g_eq_one_run {b g : ℕ → ℕ} {j k m : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b (j + k) + 3 ^ (j + k) ≤ b (j + k + m) + 3 ^ (j + k + m) := by
  have h := size_le_size_add_of_g_eq_one_run (j := j + k) (k := m) hpeel
    (fun i => by have := hg (k + i); rwa [show j + (k + i) + 1 = j + k + i + 1 by omega] at this)
  exact h

end Collatz.Community.Ledger.HPeelMono
