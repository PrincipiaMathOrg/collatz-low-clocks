import Mathlib

/-!
Gaussian wall-density ratio + shape-factor decomposition identity
(delegate lean-1e84b0a06c1e).

For `p = c * phi((-1-m)/s) / s` with `c, s > 0`, the finite-difference
log-ratio identity holds exactly.  The optional cap bound is stated in
the form that is true: `s₂ ≤ s_cap` alone gives
`((-1-m₂)/s₂)² ≥ ((-1-m₂)/s_cap)²`, so no hypothesis `m₂ ≥ m₁` is needed.
Census/shape inputs remain hypotheses; nothing here proves decay itself.
-/

namespace GaussianWallDensity

/-- Standard normal density. -/
noncomputable def phi (z : ℝ) : ℝ :=
  Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- Wall density `p = c * phi((-1-m)/s) / s`. -/
noncomputable def wallDensity (c m s : ℝ) : ℝ :=
  c * phi ((-1 - m) / s) / s

theorem phi_pos (z : ℝ) : 0 < phi z := by
  unfold phi
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))

theorem wallDensity_pos {c m s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    0 < wallDensity c m s := by
  unfold wallDensity
  exact div_pos (mul_pos hc (phi_pos _)) hs

/-- Shape-factor decomposition: amplitude `c/s` times shape `phi(z)`. -/
theorem wallDensity_eq_amplitude_mul_shape (c m s : ℝ) :
    wallDensity c m s = (c / s) * phi ((-1 - m) / s) := by
  unfold wallDensity
  ring

theorem log_phi (z : ℝ) :
    Real.log (phi z) = -z ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi)) := by
  unfold phi
  rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (Real.sqrt_pos.mpr (by positivity))), Real.log_exp]

theorem log_wallDensity {c m s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Real.log (wallDensity c m s)
      = Real.log c - ((-1 - m) / s) ^ 2 / 2
        - Real.log (Real.sqrt (2 * Real.pi)) - Real.log s := by
  unfold wallDensity
  rw [Real.log_div (ne_of_gt (mul_pos hc (phi_pos _))) (ne_of_gt hs),
    Real.log_mul (ne_of_gt hc) (ne_of_gt (phi_pos _)), log_phi]
  ring

/-- Exact finite-difference identity, as delegated. -/
theorem log_ratio {c₁ c₂ m₁ m₂ s₁ s₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    Real.log (wallDensity c₂ m₂ s₂ / wallDensity c₁ m₁ s₁)
      = Real.log (c₂ / c₁)
        - (((-1 - m₂) / s₂) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2
        - Real.log (s₂ / s₁) := by
  rw [Real.log_div (ne_of_gt (wallDensity_pos hc₂ hs₂))
      (ne_of_gt (wallDensity_pos hc₁ hs₁)),
    log_wallDensity hc₂ hs₂, log_wallDensity hc₁ hs₁,
    Real.log_div (ne_of_gt hc₂) (ne_of_gt hc₁),
    Real.log_div (ne_of_gt hs₂) (ne_of_gt hs₁)]
  ring

/-- Ratio in multiplicative form. -/
theorem ratio_eq {c₁ c₂ m₁ m₂ s₁ s₂ : ℝ}
    (hc₁ : 0 < c₁) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    wallDensity c₂ m₂ s₂ / wallDensity c₁ m₁ s₁
      = (c₂ / c₁)
        * Real.exp (-((( -1 - m₂) / s₂) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2)
        * (s₁ / s₂) := by
  unfold wallDensity phi
  field_simp
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Cap bound, true form: `s₂ ≤ s_cap` alone suffices (no `m₂ ≥ m₁` needed),
because `|(-1-m₂)/s₂| ≥ |(-1-m₂)/s_cap|`. -/
theorem ratio_le_of_le_cap {c₁ c₂ m₁ m₂ s₁ s₂ s_cap : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hcap : s₂ ≤ s_cap) :
    wallDensity c₂ m₂ s₂ / wallDensity c₁ m₁ s₁
      ≤ (c₂ / c₁)
        * Real.exp (-(((-1 - m₂) / s_cap) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2)
        * (s₁ / s₂) := by
  have hcap_pos : 0 < s_cap := lt_of_lt_of_le hs₂ hcap
  have hsq : ((-1 - m₂) / s_cap) ^ 2 ≤ ((-1 - m₂) / s₂) ^ 2 := by
    rw [div_pow, div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    exact pow_le_pow_left₀ (le_of_lt hs₂) hcap 2
  rw [ratio_eq hc₁ hs₁ hs₂]
  have hexp : Real.exp (-((( -1 - m₂) / s₂) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2)
      ≤ Real.exp (-(((-1 - m₂) / s_cap) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hpos : 0 ≤ (c₂ / c₁) * (s₁ / s₂) := by positivity
  calc (c₂ / c₁) * Real.exp (-((( -1 - m₂) / s₂) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2) * (s₁ / s₂)
      = ((c₂ / c₁) * (s₁ / s₂))
          * Real.exp (-((( -1 - m₂) / s₂) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2) := by ring
    _ ≤ ((c₂ / c₁) * (s₁ / s₂))
          * Real.exp (-(((-1 - m₂) / s_cap) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hexp hpos
    _ = (c₂ / c₁)
          * Real.exp (-(((-1 - m₂) / s_cap) ^ 2 - ((-1 - m₁) / s₁) ^ 2) / 2)
          * (s₁ / s₂) := by ring

end GaussianWallDensity

#print axioms GaussianWallDensity.log_ratio
#print axioms GaussianWallDensity.ratio_le_of_le_cap
