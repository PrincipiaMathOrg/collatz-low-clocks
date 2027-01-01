import Collatz.Community.Ledger.IncidenceThreeStepCore

/- Distinct requests and sparse pivots,
   three-solve slice (lean-0bbef7abaf72),
   deepening IncidenceThreeStepCore: the
   three-step grounded system is uniquely
   solvable for every right-hand side.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceThreeSolveCore

open Matrix

theorem three_step_solve {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) :
    ∃ i j, A i j = 1 ∧
      ∃ i' j',
        (A.updateRow i (Pi.single j 1)) i' j' = 1 ∧
        ∃ i'' j'',
          ((A.updateRow i (Pi.single j 1)).updateRow i'
            (Pi.single j' 1)) i'' j'' = 1 ∧
          ∀ b : Fin (n + 1) → ZMod 2,
            ∃! x,
              (((A.updateRow i (Pi.single j 1)).updateRow i'
                (Pi.single j' 1)).updateRow i''
                (Pi.single j'' 1)) *ᵥ x = b := by
  obtain ⟨i, j, hij, i', j', hij', hdet⟩ :=
    IncidenceGroundingCore.two_step_grounding hA
  obtain ⟨i'', j'', hij'', -, hsolve⟩ :=
    IncidenceGroundedSolveCore.grounded_det_eq_one_and_solve hdet
  exact ⟨i, j, hij, i', j', hij', i'', j'', hij'', hsolve⟩

end IncidenceThreeSolveCore
