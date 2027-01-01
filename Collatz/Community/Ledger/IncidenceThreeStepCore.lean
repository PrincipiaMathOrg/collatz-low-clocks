import Collatz.Community.Ledger.IncidenceGroundedSolveCore

/- Distinct requests and sparse pivots,
   three-step slice (lean-0bbef7abaf72),
   deepening IncidenceGroundedSolveCore: three
   successive grounding steps, final grounded
   determinant exactly 1.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceThreeStepCore

open Matrix

theorem three_step_grounding {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) :
    ∃ i j, A i j = 1 ∧
      ∃ i' j',
        (A.updateRow i (Pi.single j 1)) i' j' = 1 ∧
        ∃ i'' j'',
          ((A.updateRow i (Pi.single j 1)).updateRow i'
            (Pi.single j' 1)) i'' j'' = 1 ∧
          (((A.updateRow i (Pi.single j 1)).updateRow i'
            (Pi.single j' 1)).updateRow i''
            (Pi.single j'' 1)).det = 1 := by
  obtain ⟨i, j, hij, i', j', hij', hdet⟩ :=
    IncidenceGroundingCore.two_step_grounding hA
  obtain ⟨i'', j'', hij'', hdet', -⟩ :=
    IncidenceGroundedSolveCore.grounded_det_eq_one_and_solve hdet
  exact ⟨i, j, hij, i', j', hij', i'', j'', hij'', hdet'⟩

end IncidenceThreeStepCore
