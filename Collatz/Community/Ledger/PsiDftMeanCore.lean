import Mathlib
/-! # Psi DFT mean identity: generic core
Pool-exhaustion claim of critic-parked lean-3da47eef532f.
Critic steer: average/model statement, Q at no single caller.
Only generic finite-mean/orthogonality-style interfaces.
No Psi/DFT identification, neither open step established. -/
namespace CollatzConjecture.PsiDftMeanCore

/-- Mean of a constant family is the constant. -/
theorem mean_const (s : Finset ℕ) (hs : s.Nonempty) (c : ℝ) :
    (∑ _i ∈ s, c) / s.card = c := by
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Mean is linear in the summand (addition). -/
theorem mean_add (s : Finset ℕ) {f g : ℕ → ℝ} :
    (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + ∑ i ∈ s, g i :=
  Finset.sum_add_distrib

/-- A zero total over a nonempty index has mean zero. -/
theorem mean_zero_of_sum_zero (s : Finset ℕ) {f : ℕ → ℝ}
    (h : ∑ i ∈ s, f i = 0) : (∑ i ∈ s, f i) / s.card = 0 := by
  rw [h]; simp

/-- Average does not give a pointwise value. -/
theorem average_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.PsiDftMeanCore
