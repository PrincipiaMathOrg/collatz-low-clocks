import Collatz.Community.Ledger.IncidenceInjectiveCore

/- Distinct requests and sparse pivots, kernel slice
   (lean-0bbef7abaf72), deepening
   IncidenceInjectiveCore: a nonzero-determinant
   incidence matrix over ZMod 2 has trivial kernel,
   injective mulVec, and an explicit two-sided inverse
   from the adjugate; both stages of the selection
   therefore admit no nonzero incidence relation.
   NOT established: SourceRule, actual requests/pivots,
   incidence identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace IncidenceKernelCore

open Matrix

/-- Explicit inverse from the adjugate over ZMod 2,
    where the determinant is a unit. -/
theorem adjugate_mul_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0) :
    (A.det⁻¹ • A.adjugate) * A = 1 := by
  rw [Matrix.smul_mul, Matrix.adjugate_mul]
  rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- The adjugate inverse also works on the other side. -/
theorem mul_adjugate_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0) :
    A * (A.det⁻¹ • A.adjugate) = 1 := by
  rw [Matrix.mul_smul, Matrix.mul_adjugate]
  rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Trivial kernel: no nonzero vector is annihilated. -/
theorem eq_zero_of_mulVec_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0)
    {v : Fin n → ZMod 2} (hv : A.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w => (A.det⁻¹ • A.adjugate).mulVec w) hv
  rw [Matrix.mulVec_mulVec, adjugate_mul_eq_one hdet] at h
  simpa using h

/-- The incidence action is injective. -/
theorem mulVec_injective {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0) :
    Function.Injective A.mulVec := by
  intro v w hvw
  have hsub : A.mulVec (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have := eq_zero_of_mulVec_eq_zero hdet hsub
  exact sub_eq_zero.mp this

/-- Both incidence stages together: request and pivot
    matrices with nonzero determinant each have trivial
    kernel, so neither stage admits a nonzero relation
    among the selected requests or pivots. -/
theorem two_stage_trivial_kernel {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    {v w : Fin n → ZMod 2}
    (hv : A.mulVec v = 0) (hw : B.mulVec w = 0) :
    v = 0 ∧ w = 0 :=
  ⟨eq_zero_of_mulVec_eq_zero hA hv,
   eq_zero_of_mulVec_eq_zero hB hw⟩

/-- The composite of the two stages also has trivial
    kernel. -/
theorem composite_trivial_kernel {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    {v : Fin n → ZMod 2} (hv : (A * B).mulVec v = 0) :
    v = 0 := by
  rw [← Matrix.mulVec_mulVec] at hv
  exact eq_zero_of_mulVec_eq_zero hB
    (eq_zero_of_mulVec_eq_zero hA hv)

end IncidenceKernelCore
