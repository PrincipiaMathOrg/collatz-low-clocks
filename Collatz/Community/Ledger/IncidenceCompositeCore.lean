import Collatz.Community.Ledger.IncidenceSurjectiveCore

/- Distinct requests and sparse pivots, composite
   slice (lean-0bbef7abaf72), deepening
   IncidenceSurjectiveCore: composite and transpose
   of nonzero-determinant incidence matrices over
   ZMod 2 keep nonzero determinant and act
   bijectively, so the two-stage system is uniquely
   solvable in either orientation.
   NOT established: SourceRule, actual requests/pivots,
   incidence identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace IncidenceCompositeCore

open Matrix

theorem det_mul_ne_zero {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (A * B).det ≠ 0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero hA hB

theorem det_transpose_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) :
    A.transpose.det ≠ 0 := by
  rw [Matrix.det_transpose]
  exact hA

theorem composite_mulVec_bijective {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Function.Bijective (A * B).mulVec :=
  IncidenceSurjectiveCore.mulVec_bijective
    (det_mul_ne_zero hA hB)

theorem transpose_mulVec_bijective {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) :
    Function.Bijective A.transpose.mulVec :=
  IncidenceSurjectiveCore.mulVec_bijective
    (det_transpose_ne_zero hA)

theorem composite_existsUnique {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (b : Fin n → ZMod 2) :
    ∃! v, (A * B).mulVec v = b :=
  IncidenceSurjectiveCore.existsUnique_mulVec_eq
    (det_mul_ne_zero hA hB) b

theorem transpose_existsUnique {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (b : Fin n → ZMod 2) :
    ∃! v, A.transpose.mulVec v = b :=
  IncidenceSurjectiveCore.existsUnique_mulVec_eq
    (det_transpose_ne_zero hA) b

theorem two_stage_package {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Function.Bijective (A * B).mulVec ∧
    Function.Bijective A.transpose.mulVec ∧
    Function.Bijective B.transpose.mulVec :=
  ⟨composite_mulVec_bijective hA hB,
   transpose_mulVec_bijective hA,
   transpose_mulVec_bijective hB⟩

end IncidenceCompositeCore
