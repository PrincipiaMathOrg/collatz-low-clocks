import Mathlib
import Collatz.Community.Ledger.AliasingMultiplierBounds

/-!
Strict-decay criterion companion (lean-b, prep do-not-submit until
AliasingMultiplierAliased lands and a consumer confirms need).
Abstract phase-averaging only: if W * |sin (theta/2)| > 1 then the
normalized multiplier is strictly below 1; combined with the aliased
case (multiplier exactly 1) this separates strict contraction from
aliasing. No persistence, census, or residual instantiation claimed.
-/

namespace AliasingStrictDecay

open Finset Complex AliasingMultiplierBounds

/-- Strict decay when `W * |sin (theta/2)| > 1`. -/
theorem phase_multiplier_lt_one_of_sin_gt (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) ≠ 1) {W : ℕ} (hW : 0 < W)
    (hsin : 1 < W * |Real.sin (θ / 2)|) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W < 1 := by
  have hle := phase_multiplier_le_inv θ hζ hW
  have hpos : (0 : ℝ) < W * |Real.sin (θ / 2)| := lt_trans one_pos hsin
  have hlt : 1 / (W * |Real.sin (θ / 2)|) < 1 := by
    rw [div_lt_one hpos]
    exact hsin
  exact lt_of_le_of_lt hle hlt

/-- Contrapositive form: multiplier `= 1` with `W > 0` forces
`W * |sin (theta/2)| ≤ 1` in the non-aliased case. -/
theorem sin_le_of_multiplier_eq_one (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) ≠ 1) {W : ℕ} (hW : 0 < W)
    (hmul : ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W = 1) :
    W * |Real.sin (θ / 2)| ≤ 1 := by
  by_contra h
  push_neg at h
  exact ne_of_lt (phase_multiplier_lt_one_of_sin_gt θ hζ hW h) hmul

/-- Quantitative decay: `W * |sin (theta/2)| >= c > 0` gives
multiplier at most `1 / c`. -/
theorem phase_multiplier_le_of_sin_ge (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) ≠ 1) {W : ℕ} (hW : 0 < W)
    {c : ℝ} (hc : 0 < c) (hsin : c ≤ W * |Real.sin (θ / 2)|) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W ≤ 1 / c :=
  le_trans (phase_multiplier_le_inv θ hζ hW)
    (one_div_le_one_div_of_le hc hsin)

/-- Gap form: `W * |sin (theta/2)| >= 1 + delta`, `delta > 0`, gives
multiplier at most `1 / (1 + delta) < 1`. -/
theorem phase_multiplier_le_inv_one_add (θ : ℝ)
    (hζ : Complex.exp (θ * Complex.I) ≠ 1) {W : ℕ} (hW : 0 < W)
    {δ : ℝ} (hδ : 0 < δ) (hsin : 1 + δ ≤ W * |Real.sin (θ / 2)|) :
    ‖∑ j ∈ range W, Complex.exp (j * (θ * Complex.I))‖ / W ≤
      1 / (1 + δ) :=
  phase_multiplier_le_of_sin_ge θ hζ hW (by linarith) hsin

end AliasingStrictDecay
