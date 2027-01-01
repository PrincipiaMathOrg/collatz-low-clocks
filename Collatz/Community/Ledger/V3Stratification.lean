import Mathlib.Tactic

namespace CollatzConjecture.V3Stratification

/-- Denominator stratum at exact 3-adic level `k`: `x = 3^k * u`
    with `u` not divisible by `3`. -/
def Stratum (k : ℕ) (x : ℤ) : Prop :=
  ∃ u : ℤ, x = 3 ^ k * u ∧ ¬ (3 : ℤ) ∣ u

/-- Scaling by `3` shifts the stratum up by one. -/
theorem stratum_succ_of_mul_three {k : ℕ} {x : ℤ}
    (h : Stratum k x) : Stratum (k + 1) (3 * x) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨u, by rw [pow_succ]; ring, hu⟩

/-- Scaling by `3^m` shifts the stratum up by `m`. -/
theorem stratum_add_of_mul_pow {k m : ℕ} {x : ℤ}
    (h : Stratum k x) : Stratum (k + m) (3 ^ m * x) := by
  obtain ⟨u, rfl, hu⟩ := h
  refine ⟨u, ?_, hu⟩
  rw [pow_add]
  ring

/-- Strata are disjoint at distinct levels for nonzero `x`:
    if `x` is in stratum `k` and also divisible by `3^(k+1)`,
    contradiction. -/
theorem not_dvd_succ_of_stratum {k : ℕ} {x : ℤ}
    (h : Stratum k x) : ¬ (3 : ℤ) ^ (k + 1) ∣ x := by
  obtain ⟨u, rfl, hu⟩ := h
  intro hdvd
  obtain ⟨v, hv⟩ := hdvd
  apply hu
  use v
  have h3 : (3 : ℤ) ^ k ≠ 0 := by positivity
  have : (3 : ℤ) ^ k * u = (3 : ℤ) ^ k * (3 * v) := by
    rw [hv, pow_succ]
    ring
  exact mul_left_cancel₀ h3 this

/-- Sign preservation under positive rational scaling. -/
theorem sign_pos_scaling {c x : ℚ} (hc : 0 < c) :
    (0 < c * x ↔ 0 < x) ∧ (c * x < 0 ↔ x < 0) := by
  constructor
  · exact mul_pos_iff_of_pos_left hc
  · constructor
    · intro h
      by_contra hx
      push_neg at hx
      exact not_lt_of_ge (mul_nonneg hc.le hx) h
    · intro h
      exact mul_neg_of_pos_of_neg hc h

/-- Sign preservation under scaling by `3^m` in particular. -/
theorem sign_pow_three_scaling (m : ℕ) (x : ℚ) :
    (0 < (3 : ℚ) ^ m * x ↔ 0 < x) ∧ ((3 : ℚ) ^ m * x < 0 ↔ x < 0) :=
  sign_pos_scaling (by positivity)

end CollatzConjecture.V3Stratification
