import Mathlib

/-!
Donor maxPN telescoping bound, abstract finite core.

For finitely many signed terms `t i` (in the intended application
`t j = mu * B^j * (B - R) * R^(m-1-j) * f`, whose sum telescopes to
`mu * B^m * f - mu * R^m * f`), split the total signed deviation into
positive mass `P` and negative mass `N`. Then the deviation is exactly
`P - N`, it lies in the asymmetric interval `[-N, P]`, its absolute
value is at most `max P N`, and `max P N ≤ P + N = ∑ |t i|`. In the
sign-pure cases equality `|dev| = max P N` holds.

Honest scope: abstract signed-term algebra only. The matrix
telescoping identity instantiating `∑ t j` as
`mu * B^m * f - mu * R^m * f`, donor selection, and any gamma/StepOnS
consumer are explicit open links, not proved here.
-/

namespace CollatzConjecture.DonorMaxPNTelescoping

open Finset

variable {ι : Type*} (s : Finset ι) (t : ι → ℝ)

/-- Positive mass of the signed terms. -/
def posMass : ℝ := ∑ i ∈ s, max (t i) 0

/-- Negative mass of the signed terms. -/
def negMass : ℝ := ∑ i ∈ s, max (-t i) 0

theorem posMass_nonneg : 0 ≤ posMass s t :=
  sum_nonneg fun i _ => le_max_right _ _

theorem negMass_nonneg : 0 ≤ negMass s t :=
  sum_nonneg fun i _ => le_max_right _ _

/-- The signed deviation is exactly positive minus negative mass. -/
theorem sum_eq_pos_sub_neg : ∑ i ∈ s, t i = posMass s t - negMass s t := by
  rw [posMass, negMass, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (t i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Asymmetric allowance form: `-N ≤ dev ≤ P`. -/
theorem neg_le_sum : -negMass s t ≤ ∑ i ∈ s, t i := by
  rw [sum_eq_pos_sub_neg]
  have := posMass_nonneg s t
  linarith

theorem sum_le_pos : ∑ i ∈ s, t i ≤ posMass s t := by
  rw [sum_eq_pos_sub_neg]
  have := negMass_nonneg s t
  linarith

/-- `|dev| ≤ max P N`. -/
theorem abs_sum_le_max : |∑ i ∈ s, t i| ≤ max (posMass s t) (negMass s t) := by
  rw [abs_le]
  constructor
  · have h1 := neg_le_sum s t
    have h2 : negMass s t ≤ max (posMass s t) (negMass s t) := le_max_right _ _
    linarith
  · have h1 := sum_le_pos s t
    have h2 : posMass s t ≤ max (posMass s t) (negMass s t) := le_max_left _ _
    linarith

/-- `P + N = ∑ |t i|`. -/
theorem pos_add_neg_eq_sum_abs :
    posMass s t + negMass s t = ∑ i ∈ s, |t i| := by
  rw [posMass, negMass, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (t i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

/-- `max P N ≤ P + N = ∑ |t i|`. -/
theorem max_le_sum_abs :
    max (posMass s t) (negMass s t) ≤ ∑ i ∈ s, |t i| := by
  rw [← pos_add_neg_eq_sum_abs]
  have h1 := posMass_nonneg s t
  have h2 := negMass_nonneg s t
  rcases le_total (posMass s t) (negMass s t) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- Sign-pure nonnegative case: equality `|dev| = max P N`. -/
theorem abs_sum_eq_max_of_nonneg (h : ∀ i ∈ s, 0 ≤ t i) :
    |∑ i ∈ s, t i| = max (posMass s t) (negMass s t) := by
  have hN : negMass s t = 0 := by
    rw [negMass]
    apply sum_eq_zero
    intro i hi
    rw [max_eq_right (by linarith [h i hi])]
  have hP : posMass s t = ∑ i ∈ s, t i := by
    rw [posMass]
    apply sum_congr rfl
    intro i hi
    rw [max_eq_left (h i hi)]
  rw [hN, hP, max_eq_left (sum_nonneg h), abs_of_nonneg (sum_nonneg h)]

/-- Sign-pure nonpositive case: equality `|dev| = max P N`. -/
theorem abs_sum_eq_max_of_nonpos (h : ∀ i ∈ s, t i ≤ 0) :
    |∑ i ∈ s, t i| = max (posMass s t) (negMass s t) := by
  have hP : posMass s t = 0 := by
    rw [posMass]
    apply sum_eq_zero
    intro i hi
    rw [max_eq_right (h i hi)]
  have hN : negMass s t = -∑ i ∈ s, t i := by
    rw [negMass, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [max_eq_left (by linarith [h i hi])]
  have hsum : ∑ i ∈ s, t i ≤ 0 := sum_nonpos h
  rw [hP, hN, max_eq_right (by linarith), abs_of_nonpos hsum]

end CollatzConjecture.DonorMaxPNTelescoping
