import Collatz.Community.Ledger.IncidenceFourStepCore

/- Distinct requests and sparse pivots,
   four-solve slice (lean-0bbef7abaf72),
   deepening IncidenceFourStepCore: the
   four-step grounded system is uniquely
   solvable for every right-hand side.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceFourSolveCore

open Matrix

theorem four_step_solve {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
      M.det = 1 ∧ ∃ i j, M i j = 1 ∧
        ∀ b : Fin (n + 1) → ZMod 2,
          ∃! x, (M.updateRow i (Pi.single j 1)) *ᵥ x = b := by
  obtain ⟨M, hM, -⟩ :=
    IncidenceFourStepCore.four_step_grounding hA
  obtain ⟨i, j, hij, -, hsolve⟩ :=
    IncidenceGroundedSolveCore.grounded_det_eq_one_and_solve
      (by rw [hM]; exact one_ne_zero)
  exact ⟨M, hM, i, j, hij, hsolve⟩

end IncidenceFourSolveCore
