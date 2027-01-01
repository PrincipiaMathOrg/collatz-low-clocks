import Collatz.Community.Ledger.IncidenceGroundingCore

/- Distinct requests and sparse pivots,
   grounded-solve slice (lean-0bbef7abaf72),
   deepening IncidenceGroundingCore: the
   grounded matrix has determinant exactly 1
   and its incidence system is uniquely solvable
   for every right-hand side.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceGroundedSolveCore

open Matrix

theorem grounded_det_eq_one_and_solve {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) :
    ∃ i j, A i j = 1 ∧
      (A.updateRow i (Pi.single j 1)).det = 1 ∧
      ∀ b : Fin (n + 1) → ZMod 2,
        ∃! x, (A.updateRow i (Pi.single j 1)) *ᵥ x = b := by
  obtain ⟨i, j, hij, hdet⟩ :=
    IncidenceMinorCore.exists_entry_one_cofactor_det_ne_zero hA
  exact ⟨i, j, hij, IncidenceMinorCore.det_eq_one hdet,
    fun b => IncidenceSolveCore.exists_unique_solve hdet b⟩

theorem grounded_solve_package {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (∃ i j, A i j = 1 ∧
      (A.updateRow i (Pi.single j 1)).det = 1) ∧
    (∃ i j, B i j = 1 ∧
      (B.updateRow i (Pi.single j 1)).det = 1) := by
  obtain ⟨i, j, hij, hdet, -⟩ :=
    grounded_det_eq_one_and_solve hA
  obtain ⟨i', j', hij', hdet', -⟩ :=
    grounded_det_eq_one_and_solve hB
  exact ⟨⟨i, j, hij, hdet⟩, ⟨i', j', hij', hdet'⟩⟩

end IncidenceGroundedSolveCore
