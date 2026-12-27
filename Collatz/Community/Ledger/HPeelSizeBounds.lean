import Mathlib
import Collatz.Community.Ledger.HPeelSize

/- Size bounds companion for HPeelSize (lean-f).
   Abstract peel only; absorption NOT asserted,
   SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.HPeelSizeBounds

open Collatz.Community.Ledger.HPeelSize

theorem b_lt_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    b (j + k) < 2 ^ k * (b j + 3 ^ j) := by
  have heq := size_eq_of_g_eq_one_run hpeel hg k
  have hpos : 0 < 3 ^ (j + k) := by positivity
  omega

theorem pow_mul_b_le_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    2 ^ k * b j ≤ b (j + k) + 3 ^ (j + k) := by
  have heq := size_eq_of_g_eq_one_run hpeel hg k
  calc 2 ^ k * b j ≤ 2 ^ k * b j + 2 ^ k * 3 ^ j := Nat.le_add_right _ _
  _ = 2 ^ k * (b j + 3 ^ j) := by ring
  _ = b (j + k) + 3 ^ (j + k) := heq.symm

theorem pow_le_size_of_g_eq_one_run {b g : ℕ → ℕ} {j k : ℕ}
    (hb : Odd (b j))
    (hpeel : ∀ i, b (i + 1) + 3 ^ i = 2 ^ g (i + 1) * b i)
    (hg : ∀ i, g (j + i + 1) = 1) :
    2 ^ k ≤ b (j + k) + 3 ^ (j + k) := by
  have heq := size_eq_of_g_eq_one_run hpeel hg k
  obtain ⟨t, ht⟩ := hb
  have hpos : 0 < 3 ^ j := by positivity
  have h1 : 1 ≤ b j + 3 ^ j := by omega
  calc 2 ^ k = 2 ^ k * 1 := by ring
  _ ≤ 2 ^ k * (b j + 3 ^ j) := Nat.mul_le_mul_left (2 ^ k) h1
  _ = b (j + k) + 3 ^ (j + k) := heq.symm

theorem size_eq_succ_of_g_eq_one {b g : ℕ → ℕ} {j : ℕ}
    (hpeel : b (j + 1) + 3 ^ j = 2 ^ g (j + 1) * b j)
    (hg : g (j + 1) = 1) :
    b (j + 1) + 3 ^ (j + 1) = 2 * (b j + 3 ^ j) := by
  rw [hg] at hpeel
  simp only [pow_one] at hpeel
  have h3 : (3 : ℕ) ^ (j + 1) = 3 ^ j + 2 * 3 ^ j := by ring
  omega

end Collatz.Community.Ledger.HPeelSizeBounds
