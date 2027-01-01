import Mathlib

/-!
# Parity resonance obstruction

Formalization of `lean-ce49229aa44a`: an integer `u` cannot satisfy
`2 * u = 2^H - 1` by parity.  Precisely, the equation has the unique
solution `H = 0, u = 0`; for every `H ≥ 1` there is no integer `u`
with `2 * u = 2^H - 1`, since the left side is even and the right
side is odd.
-/

namespace ParityResonance

/-- Parity obstruction: for `H ≥ 1`, no integer `u` satisfies
`2 * u = 2^H - 1`. -/
theorem two_mul_ne_two_pow_sub_one {u : ℤ} {H : ℕ} (hH : 1 ≤ H) :
    2 * u ≠ (2 : ℤ) ^ H - 1 := by
  intro hEq
  have hdvd : (2 : ℤ) ∣ (2 : ℤ) ^ H := dvd_pow_self 2 (by omega)
  have hge : (2 : ℤ) ≤ (2 : ℤ) ^ H := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
      _ ≤ (2 : ℤ) ^ H := pow_le_pow_right₀ (by norm_num) hH
  omega

/-- Complete classification: `2 * u = 2^H - 1` holds iff
`H = 0` and `u = 0`. -/
theorem eq_two_pow_sub_one_iff {u : ℤ} {H : ℕ} :
    2 * u = (2 : ℤ) ^ H - 1 ↔ H = 0 ∧ u = 0 := by
  constructor
  · intro hEq
    by_cases hH : H = 0
    · refine ⟨hH, ?_⟩
      rw [hH] at hEq
      norm_num at hEq
      omega
    · exact absurd hEq (two_mul_ne_two_pow_sub_one (by omega))
  · rintro ⟨rfl, rfl⟩
    norm_num

end ParityResonance
