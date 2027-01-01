import Collatz.Community.Ledger.IncidenceInverseCore

/- Distinct requests and sparse pivots, solve
   slice (lean-0bbef7abaf72), deepening
   IncidenceInverseCore: a ZMod 2 matrix with
   nonzero determinant gives a uniquely solvable
   system A *v x = b for every b, solution via
   the adjugate; composite systems likewise.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceSolveCore

open Matrix

theorem solve_exists {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (b : Fin n → ZMod 2) :
    A *ᵥ (A.adjugate *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec,
    IncidenceInverseCore.mul_adjugate_eq_one hA,
    Matrix.one_mulVec]

theorem solve_unique {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) {x b : Fin n → ZMod 2}
    (hx : A *ᵥ x = b) : x = A.adjugate *ᵥ b := by
  have h : A.adjugate *ᵥ (A *ᵥ x)
      = A.adjugate *ᵥ b := by rw [hx]
  rw [Matrix.mulVec_mulVec,
    IncidenceInverseCore.adjugate_mul_eq_one hA,
    Matrix.one_mulVec] at h
  exact h

theorem exists_unique_solve {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (b : Fin n → ZMod 2) :
    ∃! x, A *ᵥ x = b :=
  ⟨A.adjugate *ᵥ b, solve_exists hA b,
   fun x hx => solve_unique hA hx⟩

theorem composite_solve {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (b : Fin n → ZMod 2) :
    ∃! x, (A * B) *ᵥ x = b :=
  exists_unique_solve
    (IncidenceCompositeCore.det_mul_ne_zero hA hB) b

theorem solve_package {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (b : Fin n → ZMod 2) :
    (∃! x, A *ᵥ x = b) ∧ (∃! x, (A * B) *ᵥ x = b) :=
  ⟨exists_unique_solve hA b, composite_solve hA hB b⟩

end IncidenceSolveCore
