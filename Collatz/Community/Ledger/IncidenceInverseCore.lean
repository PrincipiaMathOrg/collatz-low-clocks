import Collatz.Community.Ledger.IncidenceCompositeCore

/- Distinct requests and sparse pivots, inverse
   slice (lean-0bbef7abaf72), deepening
   IncidenceCompositeCore: over ZMod 2 a nonzero
   determinant equals one, the adjugate itself is
   the unique two-sided inverse, and the composite
   inverse is the reversed product of inverses.
   NOT established: SourceRule, actual requests/pivots,
   incidence identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace IncidenceInverseCore

open Matrix

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) :
    a = 1 := by
  revert a ha
  decide

theorem det_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) : A.det = 1 :=
  zmod2_eq_one_of_ne_zero hA

theorem adjugate_mul_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) : A.adjugate * A = 1 := by
  have h := IncidenceKernelCore.adjugate_mul_eq_one hA
  rw [det_eq_one hA] at h
  simpa using h

theorem mul_adjugate_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) : A * A.adjugate = 1 := by
  have h := IncidenceKernelCore.mul_adjugate_eq_one hA
  rw [det_eq_one hA] at h
  simpa using h

theorem eq_adjugate_of_mul_eq_one {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : A * B = 1) :
    B = A.adjugate := by
  calc B = (A.adjugate * A) * B := by
        rw [adjugate_mul_eq_one hA, Matrix.one_mul]
    _ = A.adjugate * (A * B) := by
        rw [Matrix.mul_assoc]
    _ = A.adjugate := by
        rw [hB, Matrix.mul_one]

theorem composite_adjugate {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (A * B).adjugate = B.adjugate * A.adjugate := by
  symm
  apply eq_adjugate_of_mul_eq_one
    (IncidenceCompositeCore.det_mul_ne_zero hA hB)
  have hassoc : (A * B) * (B.adjugate * A.adjugate)
      = A * ((B * B.adjugate) * A.adjugate) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, mul_adjugate_eq_one hB, Matrix.one_mul,
    mul_adjugate_eq_one hA]

theorem inverse_package {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    A.det = 1 ∧ A.adjugate * A = 1 ∧
    A * A.adjugate = 1 ∧
    (A * B).adjugate = B.adjugate * A.adjugate :=
  ⟨det_eq_one hA, adjugate_mul_eq_one hA,
   mul_adjugate_eq_one hA, composite_adjugate hA hB⟩

end IncidenceInverseCore
