import Mathlib

/-!
# Möbius endpoint allowance iff

Asymmetric `C_rung` / `C_hi` consumer algebra for the uniform-gamma
StepOnS route (notes n-160a21f0be, n-05bff04709). Abstract reals only:
no census or persistence assertion. Distinct from
`IPMCentreMobius.mobius_identity` (n-3210d82213).
-/

namespace MobiusEndpointAllowance

/-- Denominator of the Möbius map at `g`. -/
def den (aS bS g : ℝ) : ℝ := aS * g + bS

/-- The Möbius map `T(g) = (ag * g + bg) / den(g)`. -/
noncomputable def T (ag bg aS bS g : ℝ) : ℝ := (ag * g + bg) / den aS bS g

/-- Allowance function `C(t) = rho_g - t * rho_s`. -/
def C (rho_g rho_s t : ℝ) : ℝ := rho_g - t * rho_s

/-- One perturbed step of the gamma recursion. -/
noncomputable def gammaNext (ag bg aS bS gamma rho_g rho_s : ℝ) : ℝ :=
  (ag * gamma + bg + rho_g) / (aS * gamma + bS + rho_s)

/-- Endpoint defect `A(g) = ag * g + bg - g * den(g)`. -/
def A (ag bg aS bS g : ℝ) : ℝ := ag * g + bg - g * den aS bS g

/-- Clean rung iff: `gammaNext ≥ rung` exactly when the allowance at
`rung` covers `-den(gamma) * (T(gamma) - rung)`. -/
theorem gammaNext_ge_rung_iff
    (ag bg aS bS gamma rho_g rho_s rung : ℝ)
    (hden : 0 < den aS bS gamma)
    (hstep : 0 < aS * gamma + bS + rho_s) :
    gammaNext ag bg aS bS gamma rho_g rho_s ≥ rung ↔
      C rho_g rho_s rung ≥ -den aS bS gamma * (T ag bg aS bS gamma - rung) := by
  have hT : den aS bS gamma * (T ag bg aS bS gamma - rung)
      = (ag * gamma + bg) - rung * den aS bS gamma := by
    unfold T
    field_simp
  unfold gammaNext C den at *
  rw [ge_iff_le, le_div_iff₀ hstep]
  constructor <;> intro h <;> linarith

/-- Clean hi iff: `gammaNext ≤ hi` exactly when the allowance at `hi`
is at most `den(gamma) * (hi - T(gamma))`. -/
theorem gammaNext_le_hi_iff
    (ag bg aS bS gamma rho_g rho_s hi : ℝ)
    (hden : 0 < den aS bS gamma)
    (hstep : 0 < aS * gamma + bS + rho_s) :
    gammaNext ag bg aS bS gamma rho_g rho_s ≤ hi ↔
      C rho_g rho_s hi ≤ den aS bS gamma * (hi - T ag bg aS bS gamma) := by
  have hT : den aS bS gamma * (hi - T ag bg aS bS gamma)
      = hi * den aS bS gamma - (ag * gamma + bg) := by
    unfold T
    field_simp
  unfold gammaNext C den at *
  rw [div_le_iff₀ hstep]
  constructor <;> intro h <;> linarith

/-- The endpoint defect factors through the Möbius displacement. -/
theorem A_eq_den_mul_T_sub
    (ag bg aS bS g : ℝ) (hden : den aS bS g ≠ 0) :
    A ag bg aS bS g = den aS bS g * (T ag bg aS bS g - g) := by
  unfold A T
  field_simp

/-- Numeric rung-side allowance for the explicit coefficient instance
(hypotheses only; no census assertion). -/
theorem numeric_A_rung :
    A (674728 / 1000000) (46860 / 1000000) (273992 / 1000000)
        (593981 / 1000000) (55 / 100) > 8388 / 1000000 := by
  unfold A den
  norm_num

/-- Numeric hi-side allowance for the explicit coefficient instance
(hypotheses only; no census assertion). -/
theorem numeric_neg_A_hi :
    -A (674728 / 1000000) (46860 / 1000000) (273992 / 1000000)
        (593981 / 1000000) (653628 / 1000000) > 17418 / 1000000 := by
  unfold A den
  norm_num

end MobiusEndpointAllowance
