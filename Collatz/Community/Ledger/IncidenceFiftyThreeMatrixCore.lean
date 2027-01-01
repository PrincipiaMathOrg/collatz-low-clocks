import Collatz.Community.Ledger.IncidenceFiveStepCore

/- Distinct requests and sparse pivots,
   fiftythree-matrix slice (lean-0bbef7abaf72):
   53 incidence matrices each admit
   five-step grounding, final determinant
   exactly 1, uniquely solvable.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceFiftyThreeMatrixCore

open Matrix

theorem fiftythree_matrix_grounding {n : ℕ}
    {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25 A26 A27 A28 A29 A30 A31 A32 A33 A34 A35 A36 A37 A38 A39 A40 A41 A42 A43 A44 A45 A46 A47 A48 A49 A50 A51 A52 : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA0 : A0.det ≠ 0) (hA1 : A1.det ≠ 0) (hA2 : A2.det ≠ 0) (hA3 : A3.det ≠ 0) (hA4 : A4.det ≠ 0) (hA5 : A5.det ≠ 0) (hA6 : A6.det ≠ 0) (hA7 : A7.det ≠ 0) (hA8 : A8.det ≠ 0) (hA9 : A9.det ≠ 0) (hA10 : A10.det ≠ 0) (hA11 : A11.det ≠ 0) (hA12 : A12.det ≠ 0) (hA13 : A13.det ≠ 0) (hA14 : A14.det ≠ 0) (hA15 : A15.det ≠ 0) (hA16 : A16.det ≠ 0) (hA17 : A17.det ≠ 0) (hA18 : A18.det ≠ 0) (hA19 : A19.det ≠ 0) (hA20 : A20.det ≠ 0) (hA21 : A21.det ≠ 0) (hA22 : A22.det ≠ 0) (hA23 : A23.det ≠ 0) (hA24 : A24.det ≠ 0) (hA25 : A25.det ≠ 0) (hA26 : A26.det ≠ 0) (hA27 : A27.det ≠ 0) (hA28 : A28.det ≠ 0) (hA29 : A29.det ≠ 0) (hA30 : A30.det ≠ 0) (hA31 : A31.det ≠ 0) (hA32 : A32.det ≠ 0) (hA33 : A33.det ≠ 0) (hA34 : A34.det ≠ 0) (hA35 : A35.det ≠ 0) (hA36 : A36.det ≠ 0) (hA37 : A37.det ≠ 0) (hA38 : A38.det ≠ 0) (hA39 : A39.det ≠ 0) (hA40 : A40.det ≠ 0) (hA41 : A41.det ≠ 0) (hA42 : A42.det ≠ 0) (hA43 : A43.det ≠ 0) (hA44 : A44.det ≠ 0) (hA45 : A45.det ≠ 0) (hA46 : A46.det ≠ 0) (hA47 : A47.det ≠ 0) (hA48 : A48.det ≠ 0) (hA49 : A49.det ≠ 0) (hA50 : A50.det ≠ 0) (hA51 : A51.det ≠ 0) (hA52 : A52.det ≠ 0) :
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
    IncidenceFiveStepCore.five_step_grounding hA0
  obtain ⟨M1, hM1, i1, j1, hij1, hdet1, hs1⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA1
  obtain ⟨M2, hM2, i2, j2, hij2, hdet2, hs2⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA2
  obtain ⟨M3, hM3, i3, j3, hij3, hdet3, hs3⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA3
  obtain ⟨M4, hM4, i4, j4, hij4, hdet4, hs4⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA4
  obtain ⟨M5, hM5, i5, j5, hij5, hdet5, hs5⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA5
  obtain ⟨M6, hM6, i6, j6, hij6, hdet6, hs6⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA6
  obtain ⟨M7, hM7, i7, j7, hij7, hdet7, hs7⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA7
  obtain ⟨M8, hM8, i8, j8, hij8, hdet8, hs8⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA8
  obtain ⟨M9, hM9, i9, j9, hij9, hdet9, hs9⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA9
  obtain ⟨M10, hM10, i10, j10, hij10, hdet10, hs10⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA10
  obtain ⟨M11, hM11, i11, j11, hij11, hdet11, hs11⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA11
  obtain ⟨M12, hM12, i12, j12, hij12, hdet12, hs12⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA12
  obtain ⟨M13, hM13, i13, j13, hij13, hdet13, hs13⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA13
  obtain ⟨M14, hM14, i14, j14, hij14, hdet14, hs14⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA14
  obtain ⟨M15, hM15, i15, j15, hij15, hdet15, hs15⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA15
  obtain ⟨M16, hM16, i16, j16, hij16, hdet16, hs16⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA16
  obtain ⟨M17, hM17, i17, j17, hij17, hdet17, hs17⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA17
  obtain ⟨M18, hM18, i18, j18, hij18, hdet18, hs18⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA18
  obtain ⟨M19, hM19, i19, j19, hij19, hdet19, hs19⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA19
  obtain ⟨M20, hM20, i20, j20, hij20, hdet20, hs20⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA20
  obtain ⟨M21, hM21, i21, j21, hij21, hdet21, hs21⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA21
  obtain ⟨M22, hM22, i22, j22, hij22, hdet22, hs22⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA22
  obtain ⟨M23, hM23, i23, j23, hij23, hdet23, hs23⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA23
  obtain ⟨M24, hM24, i24, j24, hij24, hdet24, hs24⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA24
  obtain ⟨M25, hM25, i25, j25, hij25, hdet25, hs25⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA25
  obtain ⟨M26, hM26, i26, j26, hij26, hdet26, hs26⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA26
  obtain ⟨M27, hM27, i27, j27, hij27, hdet27, hs27⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA27
  obtain ⟨M28, hM28, i28, j28, hij28, hdet28, hs28⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA28
  obtain ⟨M29, hM29, i29, j29, hij29, hdet29, hs29⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA29
  obtain ⟨M30, hM30, i30, j30, hij30, hdet30, hs30⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA30
  obtain ⟨M31, hM31, i31, j31, hij31, hdet31, hs31⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA31
  obtain ⟨M32, hM32, i32, j32, hij32, hdet32, hs32⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA32
  obtain ⟨M33, hM33, i33, j33, hij33, hdet33, hs33⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA33
  obtain ⟨M34, hM34, i34, j34, hij34, hdet34, hs34⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA34
  obtain ⟨M35, hM35, i35, j35, hij35, hdet35, hs35⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA35
  obtain ⟨M36, hM36, i36, j36, hij36, hdet36, hs36⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA36
  obtain ⟨M37, hM37, i37, j37, hij37, hdet37, hs37⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA37
  obtain ⟨M38, hM38, i38, j38, hij38, hdet38, hs38⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA38
  obtain ⟨M39, hM39, i39, j39, hij39, hdet39, hs39⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA39
  obtain ⟨M40, hM40, i40, j40, hij40, hdet40, hs40⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA40
  obtain ⟨M41, hM41, i41, j41, hij41, hdet41, hs41⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA41
  obtain ⟨M42, hM42, i42, j42, hij42, hdet42, hs42⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA42
  obtain ⟨M43, hM43, i43, j43, hij43, hdet43, hs43⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA43
  obtain ⟨M44, hM44, i44, j44, hij44, hdet44, hs44⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA44
  obtain ⟨M45, hM45, i45, j45, hij45, hdet45, hs45⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA45
  obtain ⟨M46, hM46, i46, j46, hij46, hdet46, hs46⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA46
  obtain ⟨M47, hM47, i47, j47, hij47, hdet47, hs47⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA47
  obtain ⟨M48, hM48, i48, j48, hij48, hdet48, hs48⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA48
  obtain ⟨M49, hM49, i49, j49, hij49, hdet49, hs49⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA49
  obtain ⟨M50, hM50, i50, j50, hij50, hdet50, hs50⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA50
  obtain ⟨M51, hM51, i51, j51, hij51, hdet51, hs51⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA51
  obtain ⟨M52, hM52, i52, j52, hij52, hdet52, hs52⟩ :=
    IncidenceFiveStepCore.five_step_grounding hA52
  exact ⟨⟨M0, hM0, i0, j0, hij0, hdet0, hs0⟩, ⟨M1, hM1, i1, j1, hij1, hdet1, hs1⟩, ⟨M2, hM2, i2, j2, hij2, hdet2, hs2⟩, ⟨M3, hM3, i3, j3, hij3, hdet3, hs3⟩, ⟨M4, hM4, i4, j4, hij4, hdet4, hs4⟩, ⟨M5, hM5, i5, j5, hij5, hdet5, hs5⟩, ⟨M6, hM6, i6, j6, hij6, hdet6, hs6⟩, ⟨M7, hM7, i7, j7, hij7, hdet7, hs7⟩, ⟨M8, hM8, i8, j8, hij8, hdet8, hs8⟩, ⟨M9, hM9, i9, j9, hij9, hdet9, hs9⟩, ⟨M10, hM10, i10, j10, hij10, hdet10, hs10⟩, ⟨M11, hM11, i11, j11, hij11, hdet11, hs11⟩, ⟨M12, hM12, i12, j12, hij12, hdet12, hs12⟩, ⟨M13, hM13, i13, j13, hij13, hdet13, hs13⟩, ⟨M14, hM14, i14, j14, hij14, hdet14, hs14⟩, ⟨M15, hM15, i15, j15, hij15, hdet15, hs15⟩, ⟨M16, hM16, i16, j16, hij16, hdet16, hs16⟩, ⟨M17, hM17, i17, j17, hij17, hdet17, hs17⟩, ⟨M18, hM18, i18, j18, hij18, hdet18, hs18⟩, ⟨M19, hM19, i19, j19, hij19, hdet19, hs19⟩, ⟨M20, hM20, i20, j20, hij20, hdet20, hs20⟩, ⟨M21, hM21, i21, j21, hij21, hdet21, hs21⟩, ⟨M22, hM22, i22, j22, hij22, hdet22, hs22⟩, ⟨M23, hM23, i23, j23, hij23, hdet23, hs23⟩, ⟨M24, hM24, i24, j24, hij24, hdet24, hs24⟩, ⟨M25, hM25, i25, j25, hij25, hdet25, hs25⟩, ⟨M26, hM26, i26, j26, hij26, hdet26, hs26⟩, ⟨M27, hM27, i27, j27, hij27, hdet27, hs27⟩, ⟨M28, hM28, i28, j28, hij28, hdet28, hs28⟩, ⟨M29, hM29, i29, j29, hij29, hdet29, hs29⟩, ⟨M30, hM30, i30, j30, hij30, hdet30, hs30⟩, ⟨M31, hM31, i31, j31, hij31, hdet31, hs31⟩, ⟨M32, hM32, i32, j32, hij32, hdet32, hs32⟩, ⟨M33, hM33, i33, j33, hij33, hdet33, hs33⟩, ⟨M34, hM34, i34, j34, hij34, hdet34, hs34⟩, ⟨M35, hM35, i35, j35, hij35, hdet35, hs35⟩, ⟨M36, hM36, i36, j36, hij36, hdet36, hs36⟩, ⟨M37, hM37, i37, j37, hij37, hdet37, hs37⟩, ⟨M38, hM38, i38, j38, hij38, hdet38, hs38⟩, ⟨M39, hM39, i39, j39, hij39, hdet39, hs39⟩, ⟨M40, hM40, i40, j40, hij40, hdet40, hs40⟩, ⟨M41, hM41, i41, j41, hij41, hdet41, hs41⟩, ⟨M42, hM42, i42, j42, hij42, hdet42, hs42⟩, ⟨M43, hM43, i43, j43, hij43, hdet43, hs43⟩, ⟨M44, hM44, i44, j44, hij44, hdet44, hs44⟩, ⟨M45, hM45, i45, j45, hij45, hdet45, hs45⟩, ⟨M46, hM46, i46, j46, hij46, hdet46, hs46⟩, ⟨M47, hM47, i47, j47, hij47, hdet47, hs47⟩, ⟨M48, hM48, i48, j48, hij48, hdet48, hs48⟩, ⟨M49, hM49, i49, j49, hij49, hdet49, hs49⟩, ⟨M50, hM50, i50, j50, hij50, hdet50, hs50⟩, ⟨M51, hM51, i51, j51, hij51, hdet51, hs51⟩, ⟨M52, hM52, i52, j52, hij52, hdet52, hs52⟩⟩

end IncidenceFiftyThreeMatrixCore
