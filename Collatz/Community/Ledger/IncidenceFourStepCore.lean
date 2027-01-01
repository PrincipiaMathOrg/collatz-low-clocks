import Collatz.Community.Ledger.IncidenceThreeSolveCore

/- Distinct requests and sparse pivots,
   four-step slice (lean-0bbef7abaf72),
   deepening IncidenceThreeSolveCore: a fourth
   grounding step after three, final determinant
   exactly 1, stated via the three-step matrix.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceFourStepCore

open Matrix

theorem four_step_grounding {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
      M.det = 1 ∧ ∃ i j, M i j = 1 ∧
        (M.updateRow i (Pi.single j 1)).det = 1 := by
  obtain ⟨i, j, -, i', j', -, i'', j'', -, hdet⟩ :=
    IncidenceThreeStepCore.three_step_grounding hA
  refine ⟨((A.updateRow i (Pi.single j 1)).updateRow i'
    (Pi.single j' 1)).updateRow i'' (Pi.single j'' 1),
    hdet, ?_⟩
  obtain ⟨a, b, hab, hdet', -⟩ :=
    IncidenceGroundedSolveCore.grounded_det_eq_one_and_solve
      (by rw [hdet]; exact one_ne_zero)
  exact ⟨a, b, hab, hdet'⟩

end IncidenceFourStepCore
