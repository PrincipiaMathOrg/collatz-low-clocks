import Mathlib.Tactic

/-!
# Identical Fourier mass, different next-step ratio: finite core

Model A shell ratio `R/E = 3‖Tg‖²/‖g‖² - 3/7`. Writing
`t = ‖Tg‖²/‖g‖²` for the contraction factor, the ratio is `3t - 3/7`:
`t = 77/350` gives exactly `81/350`, while `t → 1/7` gives ratio `→ 0`.
Hence identical multiplicative Fourier mass `ν` (an abstract label here)
does not determine the next-step ratio: two states with the same `ν`
and contraction factors `77/350` vs `1/7` have ratios `81/350` vs `0`.

Scope: the explicit `η₋` phase-relation constructions, primitivity,
and asymptotics in `r` are inputs not formalized; this certifies the
exact finite ratio identities and the `ν`-only obstruction shape.
-/

namespace CollatzConjecture.FourierMassRatio

/-- Model A next-step ratio from contraction factor `t = ‖Tg‖²/‖g‖²`. -/
noncomputable def ratio (t : ℝ) : ℝ := 3 * t - 3 / 7

theorem ratio_eq (t : ℝ) : ratio t = 3 * t - 3 / 7 := rfl

/-- Exact value: contraction factor `77/350` gives ratio `81/350`. -/
theorem ratio_at : ratio (77 / 350) = 81 / 350 := by
  unfold ratio
  norm_num

/-- Contraction factor `1/7` gives ratio `0` (the `o(1)` endpoint). -/
theorem ratio_zero : ratio (1 / 7) = 0 := by
  unfold ratio
  norm_num

/-- Ratio bounds from `0 ≤ t ≤ 1` (contraction): `-3/7 ≤ ratio ≤ 18/7`. -/
theorem ratio_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    -3 / 7 ≤ ratio t ∧ ratio t ≤ 18 / 7 := by
  unfold ratio
  constructor <;> linarith

/-- Ratio is strictly increasing in the contraction factor. -/
theorem ratio_strictMono : StrictMono ratio := by
  intro a b h
  unfold ratio
  linarith

/-- Identical Fourier mass does not determine the ratio: two abstract
states with the same mass label `ν` but contraction factors `77/350`
and `1/7` have different ratios `81/350 ≠ 0`. -/
theorem identical_mass_different_ratio :
    ∃ (ν t₁ t₂ : ℝ), t₁ = 77 / 350 ∧ t₂ = 1 / 7 ∧
      ratio t₁ = 81 / 350 ∧ ratio t₂ = 0 ∧ ratio t₁ ≠ ratio t₂ := by
  refine ⟨0, 77 / 350, 1 / 7, rfl, rfl, ratio_at, ratio_zero, ?_⟩
  rw [ratio_at, ratio_zero]
  norm_num

/-- Quantitative separation: the two ratios differ by exactly `81/350`,
so no function of `ν` alone can approximate both within `< 81/700`. -/
theorem ratio_separation :
    |ratio (77 / 350) - ratio (1 / 7)| = 81 / 350 := by
  rw [ratio_at, ratio_zero]
  norm_num

end CollatzConjecture.FourierMassRatio
