import Collatz.Community.Ledger.FejerCubeBound

/-!
# Fejér expansion of `f N θ = (sin(πNθ)/(N sin πθ))^2`

With `D N θ = ∑_{a<N} e^{2πiaθ}`: `‖D‖ = |sin πNθ| / |sin πθ|` when `sin πθ ≠ 0`, so
`f N θ = ‖D‖²/N²`, and `‖D‖² = ∑_{a,b<N} cos(2πθ(a-b))`. Hence `f` is the cosine polynomial
`N^{-2} ∑_{a,b<N} cos(2π(a-b)θ)` with nonnegative coefficients `(N-|k|)/N²`, and so is every
power `G = f^3`. Companion to `FejerCubeBound` (lean-3e6238a44e65).
-/

namespace CollatzConjecture.FejerCubeBound


open Complex Finset

noncomputable def D (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ range N, exp (((2 * Real.pi * θ * a : ℝ) : ℂ) * I)

theorem norm_exp_sub_one (x : ℝ) : ‖exp ((x : ℂ) * I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have e1 : exp ((x : ℂ) * I) = exp (((x / 2 : ℝ) : ℂ) * I) * exp (((x / 2 : ℝ) : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have e2 : exp (((x / 2 : ℝ) : ℂ) * I) * exp (-((x / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [← exp_add, show ((x / 2 : ℝ) : ℂ) * I + -((x / 2 : ℝ) : ℂ) * I = 0 by ring, exp_zero]
  have h : exp ((x : ℂ) * I) - 1 =
      exp (((x / 2 : ℝ) : ℂ) * I) * (2 * I * Complex.sin ((x / 2 : ℝ) : ℂ)) := by
    rw [e1, Complex.sin]
    linear_combination e2 + (exp (((x / 2 : ℝ) : ℂ) * I) ^ 2 -
      exp (((x / 2 : ℝ) : ℂ) * I) * exp (-((x / 2 : ℝ) : ℂ) * I)) * I_sq
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul, ← ofReal_sin, norm_mul, norm_mul, norm_I,
    norm_real, Real.norm_eq_abs]
  simp

theorem norm_D (N : ℕ) (θ : ℝ) (hs : Real.sin (Real.pi * θ) ≠ 0) :
    ‖D N θ‖ = |Real.sin (Real.pi * N * θ)| / |Real.sin (Real.pi * θ)| := by
  have hz : ∀ a : ℕ, exp (((2 * Real.pi * θ * a : ℝ) : ℂ) * I) =
      exp (((2 * Real.pi * θ : ℝ) : ℂ) * I) ^ a := by
    intro a; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hn1 : ‖exp (((2 * Real.pi * θ : ℝ) : ℂ) * I) - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    rw [norm_exp_sub_one, show 2 * Real.pi * θ / 2 = Real.pi * θ by ring]
  have hpos : 0 < |Real.sin (Real.pi * θ)| := abs_pos.mpr hs
  have hne : exp (((2 * Real.pi * θ : ℝ) : ℂ) * I) ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hn1; linarith
  unfold D
  simp_rw [hz]
  rw [geom_sum_eq hne, norm_div, ← hz N, norm_exp_sub_one, hn1,
    show 2 * Real.pi * θ * N / 2 = Real.pi * N * θ by ring]
  field_simp

theorem f_eq_norm_D (N : ℕ) (θ : ℝ) (hs : Real.sin (Real.pi * θ) ≠ 0) :
    f N θ = ‖D N θ‖ ^ 2 / N ^ 2 := by
  rw [f, norm_D N θ hs, div_pow, div_pow, sq_abs, sq_abs]
  ring

theorem norm_D_sq (N : ℕ) (θ : ℝ) :
    ‖D N θ‖ ^ 2 = ∑ a ∈ range N, ∑ b ∈ range N, Real.cos (2 * Real.pi * θ * (a - b)) := by
  have hre : Complex.normSq (D N θ) = (D N θ * (starRingEnd ℂ) (D N θ)).re := by
    rw [mul_conj, ofReal_re]
  rw [← normSq_eq_norm_sq, hre, D, map_sum, sum_mul_sum, re_sum]
  apply sum_congr rfl
  intro a _
  rw [re_sum]
  apply sum_congr rfl
  intro b _
  rw [← exp_conj, ← exp_add, map_mul, conj_ofReal, conj_I,
    show ((2 * Real.pi * θ * a : ℝ) : ℂ) * I + ((2 * Real.pi * θ * b : ℝ) : ℂ) * -I =
      ((2 * Real.pi * θ * (a - b) : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_re]

/-- Fejér: `f N θ = N^{-2} ∑_{a,b<N} cos(2π(a-b)θ)` away from integers. -/
theorem f_eq_cos_sum (N : ℕ) (θ : ℝ) (hs : Real.sin (Real.pi * θ) ≠ 0) :
    f N θ = (∑ a ∈ range N, ∑ b ∈ range N, Real.cos (2 * Real.pi * θ * (a - b))) / N ^ 2 := by
  rw [f_eq_norm_D N θ hs, norm_D_sq]

end CollatzConjecture.FejerCubeBound
