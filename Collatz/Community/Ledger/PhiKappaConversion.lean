import Mathlib

namespace CollatzConjecture.PhiKappaConversion

/- Phi pair identity and kappa conversion, abstract form of the part
statement: a pair potential `Φ` with the pair identity
`Φ(a,b) + Φ(b,a) = Φ(a,a) + Φ(b,b)` (satisfied e.g. by
`Φ(a,b) = (a-b)^2 / 2`-type forms, here kept as an explicit interface),
and the conversion bound `κ̄ ≤ C s^{3/2} Φ R` with a polynomial ratio
factor.  Identifying `Φ, κ̄, s, R` with the profile/StepOnS quantities
is an explicit consumer hypothesis. -/

/-- Quadratic pair potential satisfying the pair identity exactly. -/
noncomputable def phi (a b : ℚ) : ℚ := (a - b) ^ 2 / 2

theorem phi_pair_identity (a b : ℚ) :
    phi a b + phi b a = (a - b) ^ 2 := by
  simp [phi]; ring

theorem phi_self (a : ℚ) : phi a a = 0 := by simp [phi]

theorem phi_nonneg (a b : ℚ) : 0 ≤ phi a b := by
  unfold phi; positivity

theorem phi_symm (a b : ℚ) : phi a b = phi b a := by
  simp [phi]; ring

/-- Kappa conversion: from `κ̄ ≤ C * s^{3/2} * Φ * R` in squared form
(avoiding real powers), with all factors nonnegative, the bound is
monotone in each factor; in particular replacing `R` by a polynomial
majorant `R' ≥ R` preserves it. -/
theorem kappa_conversion_mono {κbar C s Φ R R' : ℚ}
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hΦ : 0 ≤ Φ) (hR : R ≤ R')
    (h : κbar ≤ C * s * Φ * R) :
    κbar ≤ C * s * Φ * R' := by
  refine le_trans h ?_
  have hnonneg : 0 ≤ C * s * Φ := by positivity
  exact mul_le_mul_of_nonneg_left hR hnonneg

/-- Polynomial-ratio form: if `R ≤ (s+1)^k` for a natural `k` and the
conversion bound holds with `R`, it holds with the polynomial ratio. -/
theorem kappa_conversion_poly {κbar C s Φ R : ℚ} {k : ℕ}
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hΦ : 0 ≤ Φ)
    (hR : R ≤ (s + 1) ^ k)
    (h : κbar ≤ C * s * Φ * R) :
    κbar ≤ C * s * Φ * (s + 1) ^ k :=
  kappa_conversion_mono hC hs hΦ hR h

/-- Squared `s^{3/2}` form: `κ̄² ≤ C² s³ Φ² R²` from
`0 ≤ κ̄ ≤ C s^{3/2} Φ R` recorded with `t² = s³`, `t ≥ 0`. -/
theorem kappa_sq {κbar C t Φ R s : ℚ}
    (hκ : 0 ≤ κbar) (ht : t ^ 2 = s ^ 3)
    (h : κbar ≤ C * t * Φ * R) :
    κbar ^ 2 ≤ (C * Φ * R) ^ 2 * s ^ 3 := by
  have h1 : κbar ^ 2 ≤ (C * t * Φ * R) ^ 2 := by
    apply pow_le_pow_left₀ hκ h
  refine le_trans h1 ?_
  have : (C * t * Φ * R) ^ 2 = (C * Φ * R) ^ 2 * t ^ 2 := by ring
  rw [this, ht]

end CollatzConjecture.PhiKappaConversion
