import Mathlib
import Collatz.Community.Ledger.SurviveOdd

/-!
# Per-row lower bound on the signed block excess

Rows as in n-a9bd8a5d1a: from a restart value `z ≤ R = 2^L`, followed while the values stay
`≥ 16` (no entry into `[1,15]`). For block `j` (steps `64j … 64j+63`) let
`J_j = oddCount 64 (T^(64j) z)` and `W_j = 2 J_j - 64` (odd minus even departures).

* `oddCount_add`: `oddCount (a+b) z = oddCount a z + oddCount b (T^a z)`.
* `blocks_sum`: `∑_{j<m} J_j = oddCount (64m) z`.
* `survive_linear`: if `16 ≤ T^i z` for `i ≤ ℓ` and `z ≤ 2^L`, then
  `619 (ℓ+4) ≤ 1000 J + 619 L` (from `SurviveOdd.survive_count` and `147^619 ≤ 48^619 2^1000`).
* `row_excess`: for a row with `m` complete blocks,
  `1000 ∑_{j<m} W_j ≥ 15232 m + 4952 - 1238 L` (in `ℤ`).

So `∑_j W_j ≥ 15.23 m - 1.24 log₂ R`, and with Cauchy–Schwarz `∑_j W_j² ≥ (∑_j W_j)²/m`; this is
the deterministic lower side of the main target `P_k = ∑ (W² - 128) ≤ C Q log k`.
-/

namespace CollatzConjecture.RowExcess


open Finset CollatzConjecture.SignedPrefixGate

theorem oddCount_add : ∀ a b z : ℕ,
    oddCount (a + b) z = oddCount a z + oddCount b (shortcutStep^[a] z)
  | 0, b, z => by simp [oddCount]
  | a + 1, b, z => by
    rw [show a + 1 + b = (a + b) + 1 by omega, oddCount, oddCount, oddCount_add a b,
      Function.iterate_succ_apply]
    ring

theorem blocks_sum (z : ℕ) : ∀ m : ℕ,
    ∑ j ∈ range m, oddCount 64 (shortcutStep^[64 * j] z) = oddCount (64 * m) z
  | 0 => by simp [oddCount]
  | m + 1 => by
    rw [sum_range_succ, blocks_sum z m, show 64 * (m + 1) = 64 * m + 64 by ring, oddCount_add]

theorem survive_linear {ℓ z L : ℕ} (h : ∀ i ≤ ℓ, 16 ≤ shortcutStep^[i] z) (hz : z ≤ 2 ^ L) :
    619 * (ℓ + 4) ≤ 1000 * oddCount ℓ z + 619 * L := by
  have hc := SurviveOdd.survive_count h hz
  generalize oddCount ℓ z = J at hc ⊢
  have h1 := Nat.pow_le_pow_left hc 619
  have k : 147 ^ 619 ≤ 48 ^ 619 * 2 ^ 1000 := by decide +kernel
  have k2 : (147 ^ 619) ^ J ≤ (48 ^ 619 * 2 ^ 1000) ^ J := Nat.pow_le_pow_left k J
  have e1 : (2 ^ (ℓ + 4) * 48 ^ J) ^ 619 = 2 ^ (619 * (ℓ + 4)) * 48 ^ (619 * J) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (ℓ + 4) 619, mul_comm J 619]
  have e2 : (147 ^ J * 2 ^ L) ^ 619 = (147 ^ 619) ^ J * 2 ^ (619 * L) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm J 619, mul_comm L 619]
  have e3 : (48 ^ 619 * 2 ^ 1000) ^ J * 2 ^ (619 * L) =
      2 ^ (1000 * J + 619 * L) * 48 ^ (619 * J) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ac_rfl
  rw [e1, e2] at h1
  have h2 : 2 ^ (619 * (ℓ + 4)) * 48 ^ (619 * J) ≤ 2 ^ (1000 * J + 619 * L) * 48 ^ (619 * J) :=
    le_trans h1 (by rw [← e3]; exact Nat.mul_le_mul_right _ k2)
  have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3

theorem row_excess {z L m : ℕ} (h : ∀ i ≤ 64 * m, 16 ≤ shortcutStep^[i] z) (hz : z ≤ 2 ^ L) :
    (15232 * m + 4952 : ℤ) - 1238 * L ≤
      1000 * ∑ j ∈ range m, ((2 : ℤ) * oddCount 64 (shortcutStep^[64 * j] z) - 64) := by
  have hl := survive_linear h hz
  have hs := blocks_sum z m
  have : ∑ j ∈ range m, ((2 : ℤ) * oddCount 64 (shortcutStep^[64 * j] z) - 64) =
      2 * (oddCount (64 * m) z : ℤ) - 64 * m := by
    rw [sum_sub_distrib, ← mul_sum, ← hs, Nat.cast_sum]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [this]
  have hl' : (619 : ℤ) * (64 * m + 4) ≤ 1000 * oddCount (64 * m) z + 619 * L := by
    exact_mod_cast hl
  linarith

end CollatzConjecture.RowExcess
