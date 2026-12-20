import Mathlib

namespace CollatzConjecture.QBGranularity

/-- Abstract Q(B) granularity: for odd integers `X, Y` and
`B = Y - 3^(2-D) * X` in `ℚ`, if `D ≤ 2` then `B` is an even
integer.  Granularity is `2ℤ`, not `4ℤ` (see sharpness below).
The concrete Q(B) identification remains outside this file. -/
theorem even_of_le_two (X Y D : ℤ) (hX : Odd X) (hY : Odd Y)
    (hD : D ≤ 2) :
    ∃ k : ℤ, (Y : ℚ) - (3 : ℚ) ^ (2 - D) * X = 2 * k := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  set e : ℕ := (2 - D).toNat with he
  have hpow : (3 : ℚ) ^ (2 - D) = (3 : ℚ) ^ e := by
    rw [← zpow_natCast]
    congr 1
    rw [he, Int.toNat_of_nonneg (by omega)]
  have hodd : Odd (3 ^ e : ℤ) := Odd.pow (by decide)
  obtain ⟨m, hm⟩ := hodd
  refine ⟨y - 2 * m * x - m - x, ?_⟩
  rw [hpow]
  have hcast : ((3 : ℚ) ^ e) = ((3 ^ e : ℤ) : ℚ) := by push_cast; ring
  rw [hcast, hm]
  push_cast [hx, hy]
  ring

/-- If `D ≥ 3` then `3^(D-2) * B` is an even integer, i.e.
`B ∈ (2 / 3^(D-2)) ℤ`. -/
theorem scaled_even_of_ge_three (X Y D : ℤ) (hX : Odd X) (hY : Odd Y)
    (hD : 3 ≤ D) :
    ∃ k : ℤ, (3 : ℚ) ^ (D - 2) *
      ((Y : ℚ) - (3 : ℚ) ^ (2 - D) * X) = 2 * k := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  set e : ℕ := (D - 2).toNat with he
  have hpow : (3 : ℚ) ^ (D - 2) = (3 : ℚ) ^ e := by
    rw [← zpow_natCast]
    congr 1
    rw [he, Int.toNat_of_nonneg (by omega)]
  have hodd : Odd (3 ^ e : ℤ) := Odd.pow (by decide)
  obtain ⟨m, hm⟩ := hodd
  refine ⟨2 * m * y + m + y - x, ?_⟩
  have hprod : (3 : ℚ) ^ (D - 2) * (3 : ℚ) ^ (2 - D) = 1 := by
    rw [← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    simp
  rw [hpow]
  have hcast : ((3 : ℚ) ^ e) = ((3 ^ e : ℤ) : ℚ) := by push_cast; ring
  rw [hcast, hm]
  have hprod' : ((2 * m + 1 : ℤ) : ℚ) * (3 : ℚ) ^ (2 - D) = 1 := by
    have := hprod
    rw [hpow, hcast, hm] at this
    exact this
  push_cast [hx, hy]
  rw [mul_sub]
  have h1 : ((2 * m + 1 : ℤ) : ℚ) * ((3 : ℚ) ^ (2 - D) *
      (2 * x + 1)) = 2 * x + 1 := by
    rw [← mul_assoc, hprod', one_mul]
  have h2 : (2 * (m : ℚ) + 1) * (2 * y + 1) =
      2 * (2 * m * y + m + y) + 1 := by ring
  push_cast at h1
  linarith [h1, h2]

/-- Sharpness: `4ℤ` granularity is false.  `X = 1, Y = 3, D = 2`
gives `B = 2`, which is not divisible by `4`. -/
theorem not_fourZ_sharp :
    ∃ X Y D : ℤ, Odd X ∧ Odd Y ∧ D ≤ 2 ∧
      (Y : ℚ) - (3 : ℚ) ^ (2 - D) * X = 2 ∧
      ¬ ∃ k : ℤ, (Y : ℚ) - (3 : ℚ) ^ (2 - D) * X = 4 * k := by
  refine ⟨1, 3, 2, by decide, by decide, le_rfl, by norm_num, ?_⟩
  rintro ⟨k, hk⟩
  norm_num at hk
  have hk2 : (2 : ℤ) = 4 * k := by exact_mod_cast hk
  omega
end CollatzConjecture.QBGranularity
