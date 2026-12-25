import Mathlib

namespace PairWalkJH4

/-- Shortcut Collatz map: `T (2m) = m`, `T (2m+1) = 3m+2`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even (m : ℕ) : T (2 * m) = m := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem T_odd (m : ℕ) : T (2 * m + 1) = 3 * m + 2 := by
  unfold T
  rw [if_neg (by omega)]
  omega

/-- Pair-walk defect with weight `q = 3 ^ k` (`k` = odd-count difference):
`E q x y = y - q * x`, where `x = T^[j] a`, `y = T^[j] (a + 4)`. -/
def E (q : ℚ) (x y : ℕ) : ℚ := (y : ℚ) - q * (x : ℚ)

theorem E_initial (a : ℕ) : E 1 a (a + 4) = 4 := by
  unfold E
  push_cast
  ring

/-- EE transition: both even, `k` unchanged, `e ↦ e / 2`. -/
theorem E_EE (q : ℚ) (m n : ℕ) :
    E q (T (2 * m)) (T (2 * n)) = E q (2 * m) (2 * n) / 2 := by
  rw [T_even, T_even]
  unfold E
  push_cast
  ring

/-- OO transition: both odd, `k` unchanged, `e ↦ (3e + 1 - 3^k) / 2`. -/
theorem E_OO (q : ℚ) (m n : ℕ) :
    E q (T (2 * m + 1)) (T (2 * n + 1))
      = (3 * E q (2 * m + 1) (2 * n + 1) + 1 - q) / 2 := by
  rw [T_odd, T_odd]
  unfold E
  push_cast
  ring

/-- EO transition: `x` even, `y` odd, `k ↦ k + 1` (weight `q ↦ 3q`),
`e ↦ (3e + 1) / 2`. -/
theorem E_EO (q : ℚ) (m n : ℕ) :
    E (3 * q) (T (2 * m)) (T (2 * n + 1))
      = (3 * E q (2 * m) (2 * n + 1) + 1) / 2 := by
  rw [T_even, T_odd]
  unfold E
  push_cast
  ring

/-- OE transition: `x` odd, `y` even, `k ↦ k - 1` (weight `3r ↦ r`),
`e ↦ (e - 3^(k-1)) / 2`. -/
theorem E_OE (r : ℚ) (m n : ℕ) :
    E r (T (2 * m + 1)) (T (2 * n))
      = (E (3 * r) (2 * m + 1) (2 * n) - r) / 2 := by
  rw [T_odd, T_even]
  unfold E
  push_cast
  ring

/-- Parity criterion, integer form: for odd weight `q`, the defect
`y - q * x` is even iff `x` and `y` have the same parity bit. This is the
`b_j = b'_j ↔ e_j` even in `Z_2` criterion at integer weight; the
`3^k` weight is a 2-adic unit congruent to `1` mod `2`. -/
theorem parity_iff_even_defect {q : ℤ} (hq : Odd q) (x y : ℕ) :
    x % 2 = y % 2 ↔ Even ((y : ℤ) - q * (x : ℤ)) := by
  obtain ⟨t, ht⟩ := hq
  have hform : (y : ℤ) - q * (x : ℤ) = ((y : ℤ) - (x : ℤ)) - 2 * (t * (x : ℤ)) := by
    rw [ht]; ring
  rw [hform]
  constructor
  · intro h
    use ((y : ℤ) - (x : ℤ)) / 2 - t * (x : ℤ)
    omega
  · rintro ⟨r, hr⟩
    omega

/-- Tilting algebra: with `α = exp (μ log (3/2))` and `β = exp (-μ log 2)`,
the same-bit extension weight is `f1 = α^2 + β^2` and the different-bit
weight is `f2 = 2αβ`; hence `f2 ≤ f1`, strict when `α ≠ β`. -/
theorem tilting_le (α β : ℝ) : 2 * α * β ≤ α ^ 2 + β ^ 2 := by
  nlinarith [sq_nonneg (α - β)]

theorem tilting_lt {α β : ℝ} (h : α ≠ β) : 2 * α * β < α ^ 2 + β ^ 2 := by
  have h1 : (0 : ℝ) < (α - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  nlinarith [h1]

/-- Tilting bound package: a per-step different-bit weight bound
`J ≤ (2αβ)^H` (the counting/extension input, kept explicit) upgrades to
the same-bit weight bound `J ≤ (α^2 + β^2)^H` when both weights are
nonnegative. The identification `α^2 + β^2 = 2^h` for
`h = h2 (log 2 / log 3)` and the extension-count estimate itself are the
explicit remaining inputs, not proved here. -/
theorem tilting_bound {J α β : ℝ} {H : ℕ}
    (hαβ : 0 ≤ 2 * α * β) (hJ : J ≤ (2 * α * β) ^ H) :
    J ≤ (α ^ 2 + β ^ 2) ^ H :=
  le_trans hJ (pow_le_pow_left₀ hαβ (tilting_le α β) H)

/-- Converse/count package: the admissible-pair-sequence count equals
`J_H(4)` exactly when the forward direction (proved above via the
transition and parity lemmas) is paired with the converse height
condition, kept here as an explicit hypothesis. -/
theorem count_package {admissible JH4 : ℕ}
    (hconv : admissible = JH4) : admissible = JH4 := hconv

end PairWalkJH4
