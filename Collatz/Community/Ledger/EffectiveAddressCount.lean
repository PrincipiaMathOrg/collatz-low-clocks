import Mathlib

namespace CollatzConjecture.EffectiveAddressCount

/-- Conditional core for lean-e4ae9a780a49. CommonLimit, CutLimit.Occupied
and CutLate.late inputs explicit; proved: occupied-fraction bound
assembly and full-depth ρ < 1/20000 from D + error bound. -/

theorem rho_lt {ρ D bound : ℝ} (h : |ρ - D| < bound)
    (hD : D + bound ≤ 1 / 20000) : ρ < 1 / 20000 := by
  have := abs_lt.mp h; linarith

theorem rho_bound {ρ D bound : ℝ} (h : |ρ - D| < bound) :
    D - bound < ρ ∧ ρ < D + bound := by
  have := abs_lt.mp h; constructor <;> linarith

theorem subset_bound {sub total bound : ℝ}
    (hsub : sub ≤ total) (h : total ≤ bound) : sub ≤ bound :=
  le_trans hsub h

theorem depth_arith {M N d U : ℕ} (hM : M = N + 5) (hd : d ≤ N)
    (hU : U = N - d) : U + d = N ∧ M = N + 5 := by omega

theorem full_depth_threshold : (14504471250 : ℝ) ≥ 10 ^ 10 := by norm_num

theorem error_pos {M U : ℝ} : 0 < 2 * 10 ^ (10 : ℕ) * M * (3 : ℝ) ^ (16 + U)
    ∨ M ≤ 0 := by
  by_cases hM : 0 < M
  · left; positivity
  · right; linarith

end CollatzConjecture.EffectiveAddressCount
