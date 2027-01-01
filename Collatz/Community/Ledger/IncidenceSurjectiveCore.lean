import Collatz.Community.Ledger.IncidenceKernelCore

/- Distinct requests and sparse pivots, surjectivity
   slice (lean-0bbef7abaf72), deepening
   IncidenceKernelCore: a nonzero-determinant
   incidence matrix over ZMod 2 acts bijectively, so
   every incidence target has a unique preimage at
   each of the two selection stages and for their
   composite.
   NOT established: SourceRule, actual requests/pivots,
   incidence identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace IncidenceSurjectiveCore

open Matrix

/-- Every target has a preimage, via the adjugate
    inverse. -/
theorem mulVec_surjective {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0) :
    Function.Surjective A.mulVec := by
  intro b
  refine ⟨(A.det⁻¹ • A.adjugate).mulVec b, ?_⟩
  rw [Matrix.mulVec_mulVec,
    IncidenceKernelCore.mul_adjugate_eq_one hdet]
  exact Matrix.one_mulVec b

/-- The incidence action is bijective. -/
theorem mulVec_bijective {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0) :
    Function.Bijective A.mulVec :=
  ⟨IncidenceKernelCore.mulVec_injective hdet,
   mulVec_surjective hdet⟩

/-- Unique solvability of the incidence system. -/
theorem existsUnique_mulVec_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0)
    (b : Fin n → ZMod 2) :
    ∃! v, A.mulVec v = b := by
  obtain ⟨v, hv⟩ := mulVec_surjective hdet b
  refine ⟨v, hv, fun w hw => ?_⟩
  exact IncidenceKernelCore.mulVec_injective hdet (by rw [hw, hv])

/-- Both stages are uniquely solvable. -/
theorem two_stage_existsUnique {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (b c : Fin n → ZMod 2) :
    (∃! v, A.mulVec v = b) ∧ (∃! w, B.mulVec w = c) :=
  ⟨existsUnique_mulVec_eq hA b, existsUnique_mulVec_eq hB c⟩

/-- The composite incidence system is uniquely
    solvable. -/
theorem composite_existsUnique {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (b : Fin n → ZMod 2) :
    ∃! v, (A * B).mulVec v = b := by
  have hdet : (A * B).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hA hB
  exact existsUnique_mulVec_eq hdet b

end IncidenceSurjectiveCore
