import Mathlib

namespace CollatzConjecture.H1GapmaxAlpha0FiniteAlgebra

-- Abstract rational/finite algebra of n-6be5056c40. No gap_n definition,
-- Phi identification, or tau claim is made here. mu0.51 is paper+finite
-- only and is not claimed; mu0.515 is not cited.
-- imin = (11,9,6,5,4,2,1,0), d = (1,2,0,0,1,0,0).

theorem gapmax_values :
    (31247 : ℚ) / 6561 = 1 / 3 + (2 : ℚ) ^ (1 + 1) / 3 * (7265 / 2187)
    ∧ (7265 : ℚ) / 2187 = 1 / 3 + (2 : ℚ) ^ (2 + 1) / 3 * (817 / 729)
    ∧ (817 : ℚ) / 729 = 1 / 3 + (2 : ℚ) ^ (0 + 1) / 3 * (287 / 243)
    ∧ (287 : ℚ) / 243 = 1 / 3 + (2 : ℚ) ^ (0 + 1) / 3 * (103 / 81)
    ∧ (103 : ℚ) / 81 = 1 / 3 + (2 : ℚ) ^ (1 + 1) / 3 * (19 / 27)
    ∧ (19 : ℚ) / 27 = 1 / 3 + (2 : ℚ) ^ (0 + 1) / 3 * (5 / 9)
    ∧ (5 : ℚ) / 9 = 1 / 3 + (2 : ℚ) ^ (0 + 1) / 3 * (1 / 3) := by
  norm_num

theorem F_values :
    152 * (2 : ℚ) ^ 11 / 3 ^ (7 - 0) = 311296 / 2187
    ∧ 152 * (2 : ℚ) ^ 9 / 3 ^ (7 - 1) = 77824 / 729
    ∧ 152 * (2 : ℚ) ^ 6 / 3 ^ (7 - 2) = 9728 / 243
    ∧ 152 * (2 : ℚ) ^ 5 / 3 ^ (7 - 3) = 4864 / 81
    ∧ 152 * (2 : ℚ) ^ 4 / 3 ^ (7 - 4) = 2432 / 27
    ∧ 152 * (2 : ℚ) ^ 2 / 3 ^ (7 - 5) = 608 / 9
    ∧ 152 * (2 : ℚ) ^ 1 / 3 ^ (7 - 6) = 304 / 3
    ∧ 152 * (2 : ℚ) ^ 0 / 3 ^ (7 - 7) = 152 := by
  norm_num

theorem alpha0_values :
    13 * (2 : ℚ) ^ 11 * 3 ^ 0 / 192 = 416 / 3
    ∧ 13 * (2 : ℚ) ^ 9 * 3 ^ 1 / 192 = 104
    ∧ 13 * (2 : ℚ) ^ 6 * 3 ^ 2 / 192 = 39
    ∧ 13 * (2 : ℚ) ^ 5 * 3 ^ 3 / 192 = 117 / 2
    ∧ 13 * (2 : ℚ) ^ 4 * 3 ^ 4 / 192 = 351 / 4
    ∧ 13 * (2 : ℚ) ^ 2 * 3 ^ 5 / 192 = 1053 / 16
    ∧ 13 * (2 : ℚ) ^ 1 * 3 ^ 6 / 192 = 3159 / 32
    ∧ 13 * (2 : ℚ) ^ 0 * 3 ^ 7 / 192 = 9477 / 64 := by
  norm_num

theorem F_sub_alpha0_values :
    (311296 : ℚ) / 2187 - 416 / 3 = 8032 / 2187
    ∧ (77824 : ℚ) / 729 - 104 = 2008 / 729
    ∧ (9728 : ℚ) / 243 - 39 = 251 / 243
    ∧ (4864 : ℚ) / 81 - 117 / 2 = 251 / 162
    ∧ (2432 : ℚ) / 27 - 351 / 4 = 251 / 108
    ∧ (608 : ℚ) / 9 - 1053 / 16 = 251 / 144
    ∧ (304 : ℚ) / 3 - 3159 / 32 = 251 / 96
    ∧ (152 : ℚ) - 9477 / 64 = 251 / 64 := by
  norm_num

theorem n0_thresholds :
    (311296 : ℚ) / 2187 - 31247 / 6561 = 902641 / 6561
    ∧ (902641 : ℚ) / 6561 < 416 / 3
    ∧ (416 : ℚ) / 3 < 1249 / 9 := by
  norm_num

-- With Z = 2^s * (192 * alpha - 13 * 2048) and b = 2^(s+11),
-- 96 * Z >= b iff alpha >= 1249/9.
theorem threshold_iff (s : ℕ) (alpha : ℚ) :
    (2 : ℚ) ^ (s + 11) ≤ 96 * ((2 : ℚ) ^ s * (192 * alpha - 13 * 2048))
      ↔ 1249 / 9 ≤ alpha := by
  have hs : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
  have hpow : (2 : ℚ) ^ (s + 11) = 2048 * (2 : ℚ) ^ s := by
    rw [pow_add]
    norm_num
    ring
  rw [hpow]
  constructor
  · intro h
    have h1 : (2048 : ℚ) ≤ 96 * (192 * alpha - 13 * 2048) := by
      have h2 := le_of_mul_le_mul_left (a := (2 : ℚ) ^ s) (by
        calc (2 : ℚ) ^ s * 2048 = 2048 * (2 : ℚ) ^ s := by ring
        _ ≤ 96 * ((2 : ℚ) ^ s * (192 * alpha - 13 * 2048)) := h
        _ = (2 : ℚ) ^ s * (96 * (192 * alpha - 13 * 2048)) := by ring) hs
      exact h2
    linarith
  · intro h
    have h1 : (2048 : ℚ) ≤ 96 * (192 * alpha - 13 * 2048) := by
      linarith
    calc 2048 * (2 : ℚ) ^ s = (2 : ℚ) ^ s * 2048 := by ring
    _ ≤ (2 : ℚ) ^ s * (96 * (192 * alpha - 13 * 2048)) :=
        mul_le_mul_of_nonneg_left h1 hs.le
    _ = 96 * ((2 : ℚ) ^ s * (192 * alpha - 13 * 2048)) := by ring

end CollatzConjecture.H1GapmaxAlpha0FiniteAlgebra
