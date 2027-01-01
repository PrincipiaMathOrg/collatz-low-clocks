import Mathlib
import Collatz.Community.Ledger.AliasingMultiplierBounds

/-!
Aliased-case exact value companion (lean-b, prep do-not-submit until
AliasingMultiplierBounds land2 00989605 LANDED). Abstract
phase-averaging only: when exp(theta*I) = 1 every term is 1, so the
phase sum is exactly W, its norm is W, and the normalized multiplier
is exactly 1 -- the <=1 bound is sharp and no decay is possible in
the aliased case. This completes the case split with
phase_multiplier_le_min (non-aliased decay).
No persistence, census, or residual instantiation is claimed.
-/

namespace AliasingMultiplierAliased

open Finset Complex AliasingMultiplierBounds

/-- Each term is 1 in the aliased case. -/
theorem phase_term_eq_one_of_exp_eq_one (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) = 1) (j : ℕ) :
    Complex.exp (j * (θ * Complex.I)) = 1 := by
  rw [Complex.exp_nat_mul, hζ, one_pow]

/-- Aliased phase sum is exactly W. -/
theorem phase_sum_eq_of_exp_eq_one (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) = 1) (W : ℕ) :
    (∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))) = W := by
  rw [Finset.sum_congr rfl (fun j _ =>
    phase_term_eq_one_of_exp_eq_one θ hζ j)]
  simp

/-- Aliased phase sum norm is exactly W. -/
theorem phase_sum_norm_eq_of_exp_eq_one (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) = 1) (W : ℕ) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ = W := by
  rw [phase_sum_eq_of_exp_eq_one θ hζ W]
  simp

/-- Aliased normalized multiplier is exactly 1: the <=1 bound is
sharp and no decay holds in the aliased case. -/
theorem phase_multiplier_eq_one_of_exp_eq_one (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) = 1) {W : ℕ} (hW : 0 < W) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W = 1 := by
  rw [phase_sum_norm_eq_of_exp_eq_one θ hζ W]
  exact div_self (by exact_mod_cast hW.ne')

/-- Case split: the multiplier is either exactly 1 (aliased) or at
most min 1 (1 / (W * |sin (theta/2)|)) (non-aliased). -/
theorem phase_multiplier_case_split (θ : ℝ) {W : ℕ} (hW : 0 < W) :
    (Complex.exp (θ * Complex.I) = 1 ∧
      ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W = 1) ∨
    (Complex.exp (θ * Complex.I) ≠ 1 ∧
      ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W ≤
        min 1 (1 / (W * |Real.sin (θ / 2)|))) := by
  by_cases hζ : Complex.exp (θ * Complex.I) = 1
  · exact Or.inl ⟨hζ, phase_multiplier_eq_one_of_exp_eq_one θ hζ hW⟩
  · exact Or.inr ⟨hζ, phase_multiplier_le_min θ hζ hW⟩

end AliasingMultiplierAliased
