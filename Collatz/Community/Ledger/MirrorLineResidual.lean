import Mathlib

/-!
# Mirror-line residual equivalence

Abstract algebra for the mirror shape `resid / b = -2 * d` (consumer:
thinking-c 5938, note n-c1a285ea1c, feeding the gap105/mig105 chain).
Exact equivalences only; no census data and no persistence claim.
-/

namespace MirrorLineResidual

/-- The mirror residual identity: `(sel - a - b * d) / b = -2 * d`
holds exactly when `sel` lies on the mirror line `sel = a - b * d`. -/
theorem residual_eq_neg_two_mul_iff {a b sel d : ℝ} (hb : b ≠ 0) :
    (sel - a - b * d) / b = -2 * d ↔ sel = a - b * d := by
  constructor
  · intro h
    have h' : sel - a - b * d = -2 * d * b := by
      field_simp at h
      linarith [h]
    linarith [h']
  · intro h
    rw [h]
    field_simp
    ring

/-- Generalised mirror form with coefficient `c`:
`(sel - a - b * d) / b = c * (-d)` exactly when
`sel = a + b * d - b * c * d`.  The mirror case is `c = 2`. -/
theorem residual_eq_c_neg_iff {a b c sel d : ℝ} (hb : b ≠ 0) :
    (sel - a - b * d) / b = c * (-d) ↔ sel = a + b * d - b * c * d := by
  constructor
  · intro h
    have h' : sel - a - b * d = c * (-d) * b := by
      field_simp at h
      linarith [h]
    linarith [h']
  · intro h
    rw [h]
    field_simp
    ring

/-- Finite weighted version: if every index in a finite set lies on the
mirror line, the mass-weighted residual sum is `-2 * b` times the
mass-weighted `d` sum, for arbitrary masses. -/
theorem weighted_sum {ι : Type*} (s : Finset ι) (a b : ℝ)
    (sel d m : ι → ℝ) (h : ∀ i ∈ s, sel i = a - b * d i) :
    ∑ i ∈ s, m i * (sel i - a - b * d i) = -2 * b * ∑ i ∈ s, m i * d i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i hi]
  ring

/-- Finite weighted version of the generalised `c` form: if every index
satisfies `sel i = a + b * d i - b * c * d i`, the mass-weighted residual
sum is `-b * c` times the mass-weighted `d` sum. -/
theorem weighted_sum_c {ι : Type*} (s : Finset ι) (a b c : ℝ)
    (sel d m : ι → ℝ) (h : ∀ i ∈ s, sel i = a + b * d i - b * c * d i) :
    ∑ i ∈ s, m i * (sel i - a - b * d i) = -b * c * ∑ i ∈ s, m i * d i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i hi]
  ring

end MirrorLineResidual

#print axioms MirrorLineResidual.residual_eq_neg_two_mul_iff
#print axioms MirrorLineResidual.residual_eq_c_neg_iff
#print axioms MirrorLineResidual.weighted_sum
#print axioms MirrorLineResidual.weighted_sum_c
