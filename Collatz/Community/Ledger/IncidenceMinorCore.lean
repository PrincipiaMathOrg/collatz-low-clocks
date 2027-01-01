import Collatz.Community.Ledger.IncidenceSolveCore

/- Distinct requests and sparse pivots, minor
   slice (lean-0bbef7abaf72), deepening
   IncidenceSolveCore: grounding one component
   at a time. A ZMod 2 matrix with nonzero
   determinant has an entry equal to 1 whose
   cofactor (determinant after replacing that
   row by the unit row) also nonzero, so
   grounding that component preserves a
   nonzero-determinant incidence system.
   NOT established: SourceRule, actual
   requests/pivots, incidence identification,
   StepOnS. Collatz is not proved; remainder
   released open. -/

namespace IncidenceMinorCore

open Matrix

theorem eq_one_of_ne_zero {x : ZMod 2}
    (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

theorem det_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.det ≠ 0) : A.det = 1 :=
  eq_one_of_ne_zero hA

theorem exists_entry_one_cofactor_det_ne_zero
    {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) :
    ∃ i j, A i j = 1 ∧
      (A.updateRow i (Pi.single j 1)).det ≠ 0 := by
  classical
  set i : Fin (n + 1) := ⟨0, by omega⟩ with hi
  have hmul := Matrix.mul_adjugate A
  have hentry :
      (∑ j, A i j * A.adjugate j i) = A.det := by
    have h := congrFun (congrFun hmul i) i
    simp [Matrix.mul_apply, det_eq_one hA] at h
    rw [det_eq_one hA]
    exact h
  have hex : ∃ j, A i j * A.adjugate j i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [Finset.sum_eq_zero (fun j _ => hcon j)] at hentry
    exact hA hentry.symm
  obtain ⟨j, hj⟩ := hex
  have hAij : A i j ≠ 0 :=
    fun h => hj (by rw [h, zero_mul])
  have hadj : A.adjugate j i ≠ 0 :=
    fun h => hj (by rw [h, mul_zero])
  refine ⟨i, j, eq_one_of_ne_zero hAij, ?_⟩
  intro hminor
  apply hadj
  rw [Matrix.adjugate_apply]
  exact hminor

theorem grounding_package
    {n : ℕ}
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (∃ i j, A i j = 1 ∧
      (A.updateRow i (Pi.single j 1)).det ≠ 0) ∧
    (∃ i j, B i j = 1 ∧
      (B.updateRow i (Pi.single j 1)).det ≠ 0) :=
  ⟨exists_entry_one_cofactor_det_ne_zero hA,
   exists_entry_one_cofactor_det_ne_zero hB⟩

end IncidenceMinorCore
