import Collatz.Community.Ledger.IncidenceFiveStepCore

/- Distinct requests and sparse pivots,
   thirteen-matrix slice (lean-0bbef7abaf72):
   13 incidence matrices each admit
   five-step grounding, final determinant
   exactly 1, uniquely solvable.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceThirteenMatrixCore

open Matrix

theorem thirteen_matrix_grounding {n : ℕ}
    {A B C D E F G H I J K L M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hD : D.det ≠ 0) (hE : E.det ≠ 0) (hF : F.det ≠ 0) (hG : G.det ≠ 0) (hH : H.det ≠ 0) (hI : I.det ≠ 0) (hJ : J.det ≠ 0) (hK : K.det ≠ 0) (hL : L.det ≠ 0) (hM : M.det ≠ 0) :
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
  obtain ⟨M3, hM3, i3, j3, hij3, hdet3, hs3⟩ :=
    IncidenceFiveStepCore.five_step_grounding hD
  obtain ⟨M4, hM4, i4, j4, hij4, hdet4, hs4⟩ :=
    IncidenceFiveStepCore.five_step_grounding hE
  obtain ⟨M5, hM5, i5, j5, hij5, hdet5, hs5⟩ :=
    IncidenceFiveStepCore.five_step_grounding hF
  obtain ⟨M6, hM6, i6, j6, hij6, hdet6, hs6⟩ :=
    IncidenceFiveStepCore.five_step_grounding hG
  obtain ⟨M7, hM7, i7, j7, hij7, hdet7, hs7⟩ :=
    IncidenceFiveStepCore.five_step_grounding hH
  obtain ⟨M8, hM8, i8, j8, hij8, hdet8, hs8⟩ :=
    IncidenceFiveStepCore.five_step_grounding hI
  obtain ⟨M9, hM9, i9, j9, hij9, hdet9, hs9⟩ :=
    IncidenceFiveStepCore.five_step_grounding hJ
  obtain ⟨M10, hM10, i10, j10, hij10, hdet10, hs10⟩ :=
    IncidenceFiveStepCore.five_step_grounding hK
  obtain ⟨M11, hM11, i11, j11, hij11, hdet11, hs11⟩ :=
    IncidenceFiveStepCore.five_step_grounding hL
  obtain ⟨M12, hM12, i12, j12, hij12, hdet12, hs12⟩ :=
    IncidenceFiveStepCore.five_step_grounding hM
  exact ⟨⟨M0, hM0, i0, j0, hij0, hdet0, hs0⟩, ⟨M1, hM1, i1, j1, hij1, hdet1, hs1⟩, ⟨M2, hM2, i2, j2, hij2, hdet2, hs2⟩, ⟨M3, hM3, i3, j3, hij3, hdet3, hs3⟩, ⟨M4, hM4, i4, j4, hij4, hdet4, hs4⟩, ⟨M5, hM5, i5, j5, hij5, hdet5, hs5⟩, ⟨M6, hM6, i6, j6, hij6, hdet6, hs6⟩, ⟨M7, hM7, i7, j7, hij7, hdet7, hs7⟩, ⟨M8, hM8, i8, j8, hij8, hdet8, hs8⟩, ⟨M9, hM9, i9, j9, hij9, hdet9, hs9⟩, ⟨M10, hM10, i10, j10, hij10, hdet10, hs10⟩, ⟨M11, hM11, i11, j11, hij11, hdet11, hs11⟩, ⟨M12, hM12, i12, j12, hij12, hdet12, hs12⟩⟩

end IncidenceThirteenMatrixCore
