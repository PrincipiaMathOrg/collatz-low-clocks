import Mathlib.Tactic

/-
Excursion drift deterministic core: per-step factor bound,
two-step unrolling, rho arithmetic bounds.
-/

namespace ExcursionDrift

theorem two_step_unroll (V V1 V2 a0 a1 c0 : ℚ)
    (h1 : V1 ≤ a0 * V + c0) (h2 : V2 ≤ a1 * V1 + c0)
    (ha1 : 0 ≤ a1) :
    V2 ≤ a1 * a0 * V + a1 * c0 + c0 := by
  nlinarith [h1, h2, ha1, mul_le_mul_of_nonneg_left h1 ha1]

theorem factor_cases (F : ℚ) (hF : F = 1 / 2 ∨ F = 3 / 2) :
    F ≤ 3 / 2 ∧ 1 / 2 ≤ F := by
  rcases hF with rfl | rfl <;> norm_num

theorem rho_lt_one : (973789 : ℚ) / 1000000 < 1 := by norm_num

theorem rho_sq : ((973789 : ℚ) / 1000000) ^ 2 < 95 / 100 := by norm_num

theorem theta_lt_one : (97 : ℚ) / 100 < 1 := by norm_num

end ExcursionDrift
