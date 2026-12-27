import Collatz.Community.Ledger.IncidenceFiveStepCore

/- Distinct requests and sparse pivots,
   five-package slice (lean-0bbef7abaf72),
   deepening IncidenceFiveStepCore: two
   incidence matrices each admit five-step
   grounding with determinant exactly 1.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceFivePackageCore

open Matrix

theorem five_step_package {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
      M.det = 1 ∧ ∃ i j, M i j = 1 ∧
        (M.updateRow i (Pi.single j 1)).det = 1) ∧
    (∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
      M.det = 1 ∧ ∃ i j, M i j = 1 ∧
        (M.updateRow i (Pi.single j 1)).det = 1) := by
  obtain ⟨M, hM, i, j, hij, hdet, -⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA
  obtain ⟨M', hM', i', j', hij', hdet', -⟩ :=
    IncidenceFiveStepCore.five_step_grounding hB
  exact ⟨⟨M, hM, i, j, hij, hdet⟩,
    ⟨M', hM', i', j', hij', hdet'⟩⟩

end IncidenceFivePackageCore
