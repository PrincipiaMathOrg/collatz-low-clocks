import Mathlib
import Collatz.Community.Ledger.AscentRunIdentity

/-!
# Runs of single halvings at bounded height ratio

From `AscentRunIdentity.run_identity`: a run of `r` single halvings from `x_0` ending at
`x_r ≤ P` has `3^r (x_0 + 1) ≤ 2^r (P + 1)`. Under a peak cap `P + 1 ≤ 24 (x_0 + 1)` (Rossi's
`P < 24 m` from the minimum) the run has length `r ≤ 7`; under `P + 1 ≤ 9 (x_0 + 1)` it has
`r ≤ 5`.
-/

namespace CollatzConjecture.AscentRunRatio

theorem run_ratio {x : ℕ → ℕ} {r P : ℕ} (h : ∀ i < r, 2 * x (i + 1) = 3 * x i + 1)
    (hP : x r ≤ P) : 3 ^ r * (x 0 + 1) ≤ 2 ^ r * (P + 1) := by
  rw [← AscentRunIdentity.run_identity h]
  exact Nat.mul_le_mul_left _ (by omega)

theorem pow_gap {r c : ℕ} (k : ℕ) (hc : c * 2 ^ k < 3 ^ k) (hr : k ≤ r) : c * 2 ^ r < 3 ^ r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add, pow_add]
  have h1 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have h2 : 0 < 2 ^ t := by positivity
  calc c * (2 ^ k * 2 ^ t) = (c * 2 ^ k) * 2 ^ t := by ring
    _ < 3 ^ k * 2 ^ t := Nat.mul_lt_mul_of_pos_right hc h2
    _ ≤ 3 ^ k * 3 ^ t := Nat.mul_le_mul_left _ h1

theorem run_le_of_ratio {x : ℕ → ℕ} {r P c k : ℕ} (h : ∀ i < r, 2 * x (i + 1) = 3 * x i + 1)
    (hP : x r ≤ P) (hc : P + 1 ≤ c * (x 0 + 1)) (hk : c * 2 ^ k < 3 ^ k) : r < k := by
  by_contra hcon
  push Not at hcon
  have h1 := run_ratio h hP
  have h2 := pow_gap k hk hcon
  have hpos : 0 < x 0 + 1 := by omega
  have : 3 ^ r * (x 0 + 1) ≤ c * 2 ^ r * (x 0 + 1) := by
    calc 3 ^ r * (x 0 + 1) ≤ 2 ^ r * (P + 1) := h1
      _ ≤ 2 ^ r * (c * (x 0 + 1)) := Nat.mul_le_mul_left _ hc
      _ = c * 2 ^ r * (x 0 + 1) := by ring
  have := Nat.le_of_mul_le_mul_right this hpos
  omega

theorem run_le_seven {x : ℕ → ℕ} {r P : ℕ} (h : ∀ i < r, 2 * x (i + 1) = 3 * x i + 1)
    (hP : x r ≤ P) (hc : P + 1 ≤ 24 * (x 0 + 1)) : r ≤ 7 := by
  have := run_le_of_ratio (k := 8) h hP hc (by norm_num)
  omega

theorem run_le_five {x : ℕ → ℕ} {r P : ℕ} (h : ∀ i < r, 2 * x (i + 1) = 3 * x i + 1)
    (hP : x r ≤ P) (hc : P + 1 ≤ 9 * (x 0 + 1)) : r ≤ 5 := by
  have := run_le_of_ratio (k := 6) h hP hc (by norm_num)
  omega

end CollatzConjecture.AscentRunRatio
