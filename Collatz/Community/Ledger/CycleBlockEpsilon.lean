import Mathlib
import Collatz.Community.Ledger.CycleBlockDeficit

/-!
# Block correction `ε = F/2^(B-1)` lies in `[1/2, 2)` (n-c320e555a9)

For `t ≥ 1` drops `b_j ≥ 2` with `B = P_t`: `2^B ≤ 4F` and `F < 2^B`.
-/

namespace CollatzConjecture.CycleBlockDeficit


open Finset

theorem term_nonneg (b : ℕ → ℕ) (t j : ℕ) (hb : 1 ≤ b j) :
    (0 : ℤ) ≤ 3 ^ (t - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 1) := by
  have : (1 : ℤ) ≤ 2 ^ (b j - 1) := one_le_pow₀ (by norm_num)
  have : (0 : ℤ) ≤ 2 ^ (b j - 1) - 1 := by linarith
  positivity

theorem Fsum_lt (b : ℕ → ℕ) (t : ℕ) (hb : ∀ j < t, 2 ≤ b j) : Fsum b t < 2 ^ P b t := by
  rw [F_eq b t (fun j hj => by have := hb j hj; omega)]
  have := Def_nonneg b t hb
  have : (0 : ℤ) < 3 ^ t := by positivity
  linarith

theorem pow_le_four_mul_Fsum (b : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t) (hb : ∀ j < t, 2 ≤ b j) :
    (2 : ℤ) ^ P b t ≤ 4 * Fsum b t := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hbn := hb n (by omega)
  have hlast : (2 : ℤ) ^ P b (n + 1) ≤ 4 * (3 ^ (n + 1 - 1 - n) * 2 ^ P b n * (2 ^ (b n - 1) - 1)) := by
    rw [show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul]
    have hP : P b (n + 1) = P b n + b n := sum_range_succ _ _
    have e1 : (2 : ℤ) ^ (b n - 1) = 2 * 2 ^ (b n - 2) := by rw [← pow_succ']; congr 1; omega
    have e2 : (2 : ℤ) ^ b n = 4 * 2 ^ (b n - 2) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have : (1 : ℤ) ≤ 2 ^ (b n - 2) := one_le_pow₀ (by norm_num)
    rw [hP, pow_add, e2, e1]
    have : (0 : ℤ) ≤ 2 ^ P b n := by positivity
    nlinarith
  have hrest : (0 : ℤ) ≤ ∑ j ∈ range n, 3 ^ (n + 1 - 1 - j) * 2 ^ P b j * (2 ^ (b j - 1) - 1) :=
    sum_nonneg fun j hj => term_nonneg b (n + 1) j (by have := hb j (by have := mem_range.1 hj; omega); omega)
  unfold Fsum
  rw [sum_range_succ]
  linarith

end CollatzConjecture.CycleBlockDeficit
