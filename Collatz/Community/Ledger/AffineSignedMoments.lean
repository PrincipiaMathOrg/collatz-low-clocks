import Mathlib
import Collatz.Community.Ledger.AffineOddCount

/-!
# Exact first and second moments of the signed parity sum on affine progressions

`T = shortcutStep`, `oddCount ℓ z` = number of odd values among `T^i z`, `i < ℓ`, and
`W = 2·oddCount ℓ z - ℓ` (odd minus even steps). For `y` odd and any `x`, `c`:
`∑_{t < 2^ℓ} (2·oddCount ℓ (x + y t) + c) = 2^ℓ (ℓ + c)` and
`∑_{t < 2^ℓ} (2·oddCount ℓ (x + y t) + c)^2 = 2^ℓ ((ℓ + c)^2 + ℓ)`.
With `c = -ℓ`: `∑ W = 0` and `∑ W^2 = ℓ 2^ℓ`; for `ℓ = 64`, `∑ (W^2 - 128) = -64 · 2^64`.
-/

namespace CollatzConjecture.AffineSignedMoments

open Finset CollatzConjecture.SignedPrefixGate CollatzConjecture.AffineOddCount

theorem sum_two_z (f : ℕ → ℤ) : ∀ N : ℕ,
    ∑ t ∈ range (2 * N), f t = ∑ s ∈ range N, (f (2 * s) + f (2 * s + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_two_z f N, sum_range_succ]
    ring

theorem moment2 : ∀ (ℓ x y : ℕ) (c : ℤ), y % 2 = 1 →
    ∑ t ∈ range (2 ^ ℓ), (2 * (oddCount ℓ (x + y * t) : ℤ) + c) ^ 2 =
      2 ^ ℓ * (((ℓ : ℤ) + c) ^ 2 + ℓ)
  | 0, x, y, c, _ => by simp [oddCount]
  | ℓ + 1, x, y, c, hy => by
    have h3 : (3 * y) % 2 = 1 := by omega
    rw [pow_succ, mul_comm (2 ^ ℓ) 2, sum_two_z]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hxy : (x + y) % 2 = 1 := by omega
      have : ∀ s ∈ range (2 ^ ℓ),
          (2 * (oddCount (ℓ + 1) (x + y * (2 * s)) : ℤ) + c) ^ 2 +
            (2 * (oddCount (ℓ + 1) (x + y * (2 * s + 1)) : ℤ) + c) ^ 2 =
          (2 * (oddCount ℓ (x / 2 + y * s) : ℤ) + c) ^ 2 +
            (2 * (oddCount ℓ ((3 * (x + y) + 1) / 2 + 3 * y * s) : ℤ) + (c + 2)) ^ 2 := by
        intro s _
        rw [show x + y * (2 * s) = x + 2 * (y * s) by ring,
          show x + y * (2 * s + 1) = (x + y) + 2 * (y * s) by ring, ev ℓ x y s hx,
          od ℓ (x + y) y s hxy]
        push_cast; ring
      rw [sum_congr rfl this, sum_add_distrib, moment2 ℓ (x / 2) y c hy]
      have e := moment2 ℓ ((3 * (x + y) + 1) / 2) (3 * y) (c + 2) h3
      rw [e]; push_cast; ring
    · have hxy : (x + y) % 2 = 0 := by omega
      have : ∀ s ∈ range (2 ^ ℓ),
          (2 * (oddCount (ℓ + 1) (x + y * (2 * s)) : ℤ) + c) ^ 2 +
            (2 * (oddCount (ℓ + 1) (x + y * (2 * s + 1)) : ℤ) + c) ^ 2 =
          (2 * (oddCount ℓ ((x + y) / 2 + y * s) : ℤ) + c) ^ 2 +
            (2 * (oddCount ℓ ((3 * x + 1) / 2 + 3 * y * s) : ℤ) + (c + 2)) ^ 2 := by
        intro s _
        rw [show x + y * (2 * s) = x + 2 * (y * s) by ring,
          show x + y * (2 * s + 1) = (x + y) + 2 * (y * s) by ring, od ℓ x y s hx,
          ev ℓ (x + y) y s hxy]
        push_cast; ring
      rw [sum_congr rfl this, sum_add_distrib, moment2 ℓ ((x + y) / 2) y c hy]
      have e := moment2 ℓ ((3 * x + 1) / 2) (3 * y) (c + 2) h3
      rw [e]; push_cast; ring

theorem moment1 : ∀ (ℓ x y : ℕ) (c : ℤ), y % 2 = 1 →
    ∑ t ∈ range (2 ^ ℓ), (2 * (oddCount ℓ (x + y * t) : ℤ) + c) = 2 ^ ℓ * ((ℓ : ℤ) + c)
  | 0, x, y, c, _ => by simp [oddCount]
  | ℓ + 1, x, y, c, hy => by
    have h3 : (3 * y) % 2 = 1 := by omega
    rw [pow_succ, mul_comm (2 ^ ℓ) 2, sum_two_z]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hxy : (x + y) % 2 = 1 := by omega
      have : ∀ s ∈ range (2 ^ ℓ),
          (2 * (oddCount (ℓ + 1) (x + y * (2 * s)) : ℤ) + c) +
            (2 * (oddCount (ℓ + 1) (x + y * (2 * s + 1)) : ℤ) + c) =
          (2 * (oddCount ℓ (x / 2 + y * s) : ℤ) + c) +
            (2 * (oddCount ℓ ((3 * (x + y) + 1) / 2 + 3 * y * s) : ℤ) + (c + 2)) := by
        intro s _
        rw [show x + y * (2 * s) = x + 2 * (y * s) by ring,
          show x + y * (2 * s + 1) = (x + y) + 2 * (y * s) by ring, ev ℓ x y s hx,
          od ℓ (x + y) y s hxy]
        push_cast; ring
      rw [sum_congr rfl this, sum_add_distrib, moment1 ℓ (x / 2) y c hy]
      have e := moment1 ℓ ((3 * (x + y) + 1) / 2) (3 * y) (c + 2) h3
      rw [e]; push_cast; ring
    · have hxy : (x + y) % 2 = 0 := by omega
      have : ∀ s ∈ range (2 ^ ℓ),
          (2 * (oddCount (ℓ + 1) (x + y * (2 * s)) : ℤ) + c) +
            (2 * (oddCount (ℓ + 1) (x + y * (2 * s + 1)) : ℤ) + c) =
          (2 * (oddCount ℓ ((x + y) / 2 + y * s) : ℤ) + c) +
            (2 * (oddCount ℓ ((3 * x + 1) / 2 + 3 * y * s) : ℤ) + (c + 2)) := by
        intro s _
        rw [show x + y * (2 * s) = x + 2 * (y * s) by ring,
          show x + y * (2 * s + 1) = (x + y) + 2 * (y * s) by ring, od ℓ x y s hx,
          ev ℓ (x + y) y s hxy]
        push_cast; ring
      rw [sum_congr rfl this, sum_add_distrib, moment1 ℓ ((x + y) / 2) y c hy]
      have e := moment1 ℓ ((3 * x + 1) / 2) (3 * y) (c + 2) h3
      rw [e]; push_cast; ring

/-- `∑ W = 0` over an odd-slope affine window. -/
theorem sum_W (ℓ x y : ℕ) (hy : y % 2 = 1) :
    ∑ t ∈ range (2 ^ ℓ), (2 * (oddCount ℓ (x + y * t) : ℤ) - ℓ) = 0 := by
  have := moment1 ℓ x y (-(ℓ : ℤ)) hy
  simpa [sub_eq_add_neg] using this

/-- `∑ W^2 = ℓ 2^ℓ` over an odd-slope affine window. -/
theorem sum_W_sq (ℓ x y : ℕ) (hy : y % 2 = 1) :
    ∑ t ∈ range (2 ^ ℓ), (2 * (oddCount ℓ (x + y * t) : ℤ) - ℓ) ^ 2 = (ℓ : ℤ) * 2 ^ ℓ := by
  have := moment2 ℓ x y (-(ℓ : ℤ)) hy
  simp only [← sub_eq_add_neg, sub_self] at this
  rw [this]; ring

/-- The 64-step block cost: `∑ (W^2 - 128) = -64 · 2^64` over any odd-slope affine window. -/
theorem sum_cost_64 (x y : ℕ) (hy : y % 2 = 1) :
    ∑ t ∈ range (2 ^ 64), ((2 * (oddCount 64 (x + y * t) : ℤ) - 64) ^ 2 - 128) =
      -64 * 2 ^ 64 := by
  rw [sum_sub_distrib]
  have h := sum_W_sq 64 x y hy
  have e : ((64 : ℕ) : ℤ) = 64 := by norm_num
  rw [e] at h
  rw [h, sum_const, card_range]
  norm_num

end CollatzConjecture.AffineSignedMoments
