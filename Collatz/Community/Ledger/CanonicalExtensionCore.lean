import Mathlib

namespace CanonicalExtension

theorem ratio_bounds :
    (2187 : ℚ) / 2048 = 3 ^ 7 / 2 ^ 11 ∧ 1 < (2187 : ℚ) / 2048 ∧
    (2187 : ℚ) / 2048 < 107 / 100 ∧ 2048 < 2187 ∧
    (2048 : ℚ) / 2187 < 1 := by
  norm_num

theorem price_ratio_ge_iff {a b : ℕ} :
    (2187 : ℚ) / 2048 ≤ 2 ^ a / 3 ^ b ↔ 2187 * 3 ^ b ≤ 2048 * 2 ^ a := by
  constructor <;> intro h
  · have h1 : (2187 : ℚ) * 3 ^ b ≤ 2048 * 2 ^ a := by
      rw [le_div_iff₀ (by positivity : (0:ℚ) < 3 ^ b)] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℚ) < 2048)] at h
      linarith [h]
    exact_mod_cast h1
  · have h1 : (2187 : ℚ) * 3 ^ b ≤ 2048 * 2 ^ a := by exact_mod_cast h
    rw [le_div_iff₀ (by positivity : (0:ℚ) < 3 ^ b)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℚ) < 2048)]
    linarith [h1]

theorem extension_package {canonical noncanonical : Prop}
    (h : canonical ∨ noncanonical) :
    (canonical ∨ noncanonical) ∧ 1 < (2187 : ℚ) / 2048 ∧
    (2187 : ℚ) / 2048 < 107 / 100 := by
  exact ⟨h, ratio_bounds.2.1, ratio_bounds.2.2.1⟩

end CanonicalExtension
