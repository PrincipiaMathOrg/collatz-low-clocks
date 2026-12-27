import Collatz.Community.Ledger.IncidenceFiveStepCore

/- Distinct requests and sparse pivots,
   three-matrix slice (lean-0bbef7abaf72):
   3 incidence matrices each admit
   five-step grounding, final determinant
   exactly 1, uniquely solvable.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceThreeMatrixCore

open Matrix

theorem three_matrix_grounding {n : ℕ}
    {A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    (∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
      M.det = 1 ∧ ∃ i j, M i j = 1 ∧
        (M.updateRow i (Pi.single j 1)).det = 1 ∧
        ∀ b : Fin (n + 1) → ZMod 2,
          ∃! x, (M.updateRow i (Pi.single j 1)) *ᵥ x = b) ∧
    (∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
      M.det = 1 ∧ ∃ i j, M i j = 1 ∧
        (M.updateRow i (Pi.single j 1)).det = 1 ∧
        ∀ b : Fin (n + 1) → ZMod 2,
          ∃! x, (M.updateRow i (Pi.single j 1)) *ᵥ x = b) ∧
    (∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2),
      M.det = 1 ∧ ∃ i j, M i j = 1 ∧
        (M.updateRow i (Pi.single j 1)).det = 1 ∧
        ∀ b : Fin (n + 1) → ZMod 2,
          ∃! x, (M.updateRow i (Pi.single j 1)) *ᵥ x = b) := by
  obtain ⟨M0, hM0, i0, j0, hij0, hdet0, hs0⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA
  obtain ⟨M1, hM1, i1, j1, hij1, hdet1, hs1⟩ :=
    IncidenceFiveStepCore.five_step_grounding hB
  obtain ⟨M2, hM2, i2, j2, hij2, hdet2, hs2⟩ :=
    IncidenceFiveStepCore.five_step_grounding hC
  exact ⟨⟨M0, hM0, i0, j0, hij0, hdet0, hs0⟩, ⟨M1, hM1, i1, j1, hij1, hdet1, hs1⟩, ⟨M2, hM2, i2, j2, hij2, hdet2, hs2⟩⟩

end IncidenceThreeMatrixCore
