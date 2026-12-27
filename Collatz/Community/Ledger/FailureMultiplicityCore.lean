import Mathlib
/-!
# Failure multiplicity 16/14/16: residue bound core
NOT established: actual row40 table, first-visit/slope
identifications, tuple counting, either open step.
-/
namespace CollatzConjecture.FailureMultiplicityCore
def bound (R : ℕ) : ℕ := if R % 3 = 1 then 14 else 16
theorem bound_le (R : ℕ) : bound R ≤ 16 := by unfold bound; split <;> omega
theorem bound_cases (R : ℕ) : bound R = 14 ∨ bound R = 16 := by
  unfold bound; split <;> simp_all
theorem conditional {R n : ℕ} (h : n ≤ bound R) : n ≤ 16 :=
  le_trans h (bound_le R)
end CollatzConjecture.FailureMultiplicityCore
