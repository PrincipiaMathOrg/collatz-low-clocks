import Mathlib

/-!
# Shifted-gamma wall-mass ratio identity

Abstract formalization of the delegated identity: for
`X = shift + Gamma(k, theta)` discretized, the wall mass
`P(K = -1) = F_gamma ((-0.5 - shift) / theta; k)`, where `F_gamma` is the
regularized lower incomplete gamma CDF.  Mathlib has no such CDF, so the
CDF is taken as an explicit hypothesis: a family `F : ℝ → ℝ → ℝ`
(`F k x`) monotone in `x` with values in `[0, 1]`.

Monotonicity stated only where true:
* in `shift` (for `theta > 0`): unconditional, from CDF monotonicity;
* in `k`: only under the explicit sign hypothesis `F k₂ x ≤ F k₁ x` at
  the relevant point — no unconditional claim.
-/

namespace ShiftedGammaWallMass

/-- Wall mass `P(K = -1)` for `X = shift + Gamma(k, theta)` discretized,
with `F k` the regularized lower incomplete gamma CDF (hypothesis). -/
noncomputable def wallMass (F : ℝ → ℝ → ℝ) (k shift theta : ℝ) : ℝ :=
  F k ((-1 / 2 - shift) / theta)

/-- The delegated identity, by definition. -/
theorem wallMass_eq (F : ℝ → ℝ → ℝ) (k shift theta : ℝ) :
    wallMass F k shift theta = F k ((-1 / 2 - shift) / theta) := rfl

/-- Wall mass lies in `[0, 1]` under the CDF range hypothesis. -/
theorem wallMass_mem (F : ℝ → ℝ → ℝ) (hF : ∀ k x, F k x ∈ Set.Icc (0 : ℝ) 1)
    (k shift theta : ℝ) : wallMass F k shift theta ∈ Set.Icc (0 : ℝ) 1 :=
  hF k _

/-- Antitonicity in `shift` for `theta > 0`: larger shift, smaller wall mass. -/
theorem wallMass_antitone_shift (F : ℝ → ℝ → ℝ)
    (hmono : ∀ k, Monotone (F k)) (k theta : ℝ) (htheta : 0 < theta) :
    Antitone (fun shift => wallMass F k shift theta) := by
  intro a b hab
  apply hmono k
  have h : (-1 / 2 - b) ≤ (-1 / 2 - a) := by linarith
  exact div_le_div_of_nonneg_right h (le_of_lt htheta)

/-- Comparison in `k` under the explicit sign hypothesis at the wall point.
No unconditional `k`-monotonicity is claimed. -/
theorem wallMass_le_of_sign (F : ℝ → ℝ → ℝ) (k₁ k₂ shift theta : ℝ)
    (hsign : F k₂ ((-1 / 2 - shift) / theta) ≤ F k₁ ((-1 / 2 - shift) / theta)) :
    wallMass F k₂ shift theta ≤ wallMass F k₁ shift theta := hsign

/-- Ratio form: `p₂ / p₁` is the ratio of the two CDF values. -/
theorem wallMass_ratio (F : ℝ → ℝ → ℝ) (k₁ k₂ s₁ s₂ t₁ t₂ : ℝ) :
    wallMass F k₂ s₂ t₂ / wallMass F k₁ s₁ t₁
      = F k₂ ((-1 / 2 - s₂) / t₂) / F k₁ ((-1 / 2 - s₁) / t₁) := rfl

/-- Log-ratio form for positive wall masses. -/
theorem wallMass_log_ratio (F : ℝ → ℝ → ℝ) (k₁ k₂ s₁ s₂ t₁ t₂ : ℝ)
    (h₁ : 0 < wallMass F k₁ s₁ t₁) (h₂ : 0 < wallMass F k₂ s₂ t₂) :
    Real.log (wallMass F k₂ s₂ t₂ / wallMass F k₁ s₁ t₁)
      = Real.log (F k₂ ((-1 / 2 - s₂) / t₂))
        - Real.log (F k₁ ((-1 / 2 - s₁) / t₁)) := by
  rw [Real.log_div (ne_of_gt h₂) (ne_of_gt h₁)]
  rfl

/-- Log-ratio is nonpositive when the second wall mass does not exceed
the first (e.g. larger shift, or the `k` sign hypothesis). -/
theorem wallMass_log_ratio_nonpos (F : ℝ → ℝ → ℝ) (k₁ k₂ s₁ s₂ t₁ t₂ : ℝ)
    (h₁ : 0 < wallMass F k₁ s₁ t₁) (h₂ : 0 ≤ wallMass F k₂ s₂ t₂)
    (hle : wallMass F k₂ s₂ t₂ ≤ wallMass F k₁ s₁ t₁) :
    Real.log (wallMass F k₂ s₂ t₂ / wallMass F k₁ s₁ t₁) ≤ 0 := by
  apply Real.log_nonpos
  · exact div_nonneg h₂ (le_of_lt h₁)
  · exact (div_le_one h₁).mpr hle

/-- Shift comparison in ratio form: increasing shift (theta > 0) gives
ratio at most one, for positive initial mass. -/
theorem wallMass_ratio_shift_le_one (F : ℝ → ℝ → ℝ)
    (hmono : ∀ k, Monotone (F k)) (k s₁ s₂ theta : ℝ)
    (htheta : 0 < theta) (hs : s₁ ≤ s₂)
    (h₁ : 0 < wallMass F k s₁ theta) :
    wallMass F k s₂ theta / wallMass F k s₁ theta ≤ 1 :=
  (div_le_one h₁).mpr (wallMass_antitone_shift F hmono k theta htheta hs)

/-- Scaling theta and the threshold together leaves the wall point fixed:
`(-1/2 - shift) / theta` is invariant under simultaneous scaling of
numerator offset and theta by a nonzero factor. -/
theorem wallMass_scale (F : ℝ → ℝ → ℝ) (k shift theta c : ℝ) (hc : c ≠ 0) :
    F k ((c * (-1 / 2 - shift)) / (c * theta)) = wallMass F k shift theta := by
  unfold wallMass
  rw [mul_div_mul_left _ _ hc]

end ShiftedGammaWallMass
