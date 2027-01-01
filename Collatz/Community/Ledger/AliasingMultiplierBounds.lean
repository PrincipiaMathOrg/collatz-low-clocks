import Mathlib
import Collatz.Community.Ledger.AliasingMultiplier

/-!
Aliasing multiplier bounds companion (lean-b, prep do-not-submit until
AliasingMultiplier land4 facaa388 lands).  Abstract phase-averaging
only: the normalized multiplier is at most 1 (triangle bound, no
hypotheses), and in the non-aliased case at most
`1 / (W * |sin (theta/2)|)` (decay in the window length).
No persistence, census, or residual instantiation is claimed.
-/

namespace AliasingMultiplierBounds

open Finset Complex AliasingMultiplier

/-- Triangle bound: a phase sum of `W` unit terms has norm at most `W`. -/
theorem phase_sum_norm_le (θ : ℝ) (W : ℕ) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ ≤ W := by
  calc ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖
      ≤ ∑ j ∈ range W, ‖Complex.exp (j * (θ * Complex.I))‖ :=
        norm_sum_le _ _
    _ = ∑ _j ∈ range W, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        have e : (j : ℂ) * (θ * Complex.I) =
            ((j * θ : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [e]
        exact Complex.norm_exp_ofReal_mul_I _
    _ = W := by simp

/-- Normalized multiplier is at most 1, unconditionally. -/
theorem phase_multiplier_le_one (θ : ℝ) {W : ℕ} (hW : 0 < W) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hW)]
  exact phase_sum_norm_le θ W

/-- Non-aliased decay bound: phase sum norm at most `1 / |sin (theta/2)|`. -/
theorem phase_sum_abs_le_inv_sin (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) ≠ 1) (W : ℕ) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ ≤
      1 / |Real.sin (θ / 2)| := by
  have hsin : Real.sin (θ / 2) ≠ 0 := by
    intro hs
    apply hζ
    have hnorm := norm_exp_mul_I_sub_one θ
    rw [hs] at hnorm
    simp at hnorm
    exact sub_eq_zero.mp hnorm
  have habs : |Real.sin (θ / 2)| ≠ 0 := abs_ne_zero.mpr hsin
  rw [phase_sum_abs_aux θ hζ W, abs_div,
    div_le_iff₀ (abs_pos.mpr hsin)]
  calc |Real.sin (W * θ / 2)| ≤ 1 :=
        abs_le.mpr ⟨by have h := Real.neg_one_le_sin (W * θ / 2); linarith,
          Real.sin_le_one _⟩
    _ = (1 / |Real.sin (θ / 2)|) * |Real.sin (θ / 2)| := by
        field_simp

/-- Normalized non-aliased decay: multiplier at most
`1 / (W * |sin (theta/2)|)`. -/
theorem phase_multiplier_le_inv (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) ≠ 1) {W : ℕ} (hW : 0 < W) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W ≤
      1 / (W * |Real.sin (θ / 2)|) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  calc ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W
      ≤ (1 / |Real.sin (θ / 2)|) / W := by
        have hWne : (W : ℝ) ≠ 0 := ne_of_gt hW'
        rw [div_le_iff₀ hW']
        calc ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖
            ≤ 1 / |Real.sin (θ / 2)| :=
              phase_sum_abs_le_inv_sin θ hζ W
          _ = ((1 / |Real.sin (θ / 2)|) / W) * W := by
              field_simp
    _ = 1 / (W * |Real.sin (θ / 2)|) := by
        rw [div_div, mul_comm]

/-- Combined bound: multiplier at most the minimum of 1 and the
non-aliased decay bound. -/
theorem phase_multiplier_le_min (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) ≠ 1) {W : ℕ} (hW : 0 < W) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W ≤
      min 1 (1 / (W * |Real.sin (θ / 2)|)) :=
  le_min (phase_multiplier_le_one θ hW) (phase_multiplier_le_inv θ hζ hW)

end AliasingMultiplierBounds
