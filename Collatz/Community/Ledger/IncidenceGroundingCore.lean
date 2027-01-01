import Collatz.Community.Ledger.IncidenceMinorCore

/- Distinct requests and sparse pivots,
   grounding slice (lean-0bbef7abaf72),
   deepening IncidenceMinorCore: two successive
   grounding steps. A ZMod 2 matrix with nonzero
   determinant has an entry 1 with nonzero
   cofactor determinant, and the grounded matrix
   again has an entry 1 with nonzero cofactor
   determinant; package form for two incidence
   matrices.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceGroundingCore

open Matrix

theorem two_step_grounding {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) :
    ∃ i j, A i j = 1 ∧
      ∃ i' j',
        (A.updateRow i (Pi.single j 1)) i' j' = 1 ∧
        ((A.updateRow i (Pi.single j 1)).updateRow i'
          (Pi.single j' 1)).det ≠ 0 := by
  obtain ⟨i, j, hij, hdet⟩ :=
    IncidenceMinorCore.exists_entry_one_cofactor_det_ne_zero hA
  obtain ⟨i', j', hij', hdet'⟩ :=
    IncidenceMinorCore.exists_entry_one_cofactor_det_ne_zero hdet
  exact ⟨i, j, hij, i', j', hij', hdet'⟩

theorem two_step_package {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (∃ i j, A i j = 1 ∧
      ∃ i' j',
        (A.updateRow i (Pi.single j 1)) i' j' = 1 ∧
        ((A.updateRow i (Pi.single j 1)).updateRow i'
          (Pi.single j' 1)).det ≠ 0) ∧
    (∃ i j, B i j = 1 ∧
      ∃ i' j',
        (B.updateRow i (Pi.single j 1)) i' j' = 1 ∧
        ((B.updateRow i (Pi.single j 1)).updateRow i'
          (Pi.single j' 1)).det ≠ 0) :=
  ⟨two_step_grounding hA, two_step_grounding hB⟩

end IncidenceGroundingCore
