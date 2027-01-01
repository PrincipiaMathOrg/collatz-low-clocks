import Collatz.Community.Ledger.IncidenceFourSolveCore

/- Distinct requests and sparse pivots,
   five-step slice (lean-0bbef7abaf72),
   deepening IncidenceFourSolveCore: a fifth
   grounding step, final determinant exactly 1
   and unique solvability.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceFiveStepCore

open Matrix

theorem five_step_grounding {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
      M.det = 1 ∧ ∃ i j, M i j = 1 ∧
        (M.updateRow i (Pi.single j 1)).det = 1 ∧
        ∀ b : Fin (n + 1) → ZMod 2,
          ∃! x, (M.updateRow i (Pi.single j 1)) *ᵥ x = b := by
  obtain ⟨M, hM, -⟩ :=
    IncidenceFourSolveCore.four_step_solve hA
  obtain ⟨i, j, hij, hdet, hsolve⟩ :=
    IncidenceGroundedSolveCore.grounded_det_eq_one_and_solve
      (by rw [hM]; exact one_ne_zero)
  exact ⟨M, hM, i, j, hij, hdet, hsolve⟩

end IncidenceFiveStepCore
