import Collatz.Community.Ledger.IncidenceDistinctCore

/- Distinct requests and sparse pivots, injectivity
   slice (lean-0bbef7abaf72), deepening
   IncidenceDistinctCore: nonzero determinant over
   ZMod 2 makes the column map and the row map
   injective, and selected summand families injective.
   NOT established: SourceRule, actual requests/pivots,
   incidence identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace IncidenceInjectiveCore

open Matrix

/-- The column map of a nonzero-determinant matrix is
    injective. -/
theorem columns_injective {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0) :
    Function.Injective (fun j i => A i j) := by
  intro a b h
  by_contra hab
  exact IncidenceDistinctCore.columns_pairwise_distinct hdet hab h

/-- Rows of a nonzero-determinant matrix are pairwise
    distinct, via the transpose. -/
theorem rows_pairwise_distinct {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0)
    {a b : Fin n} (hab : a ≠ b) :
    (fun j => A a j) ≠ (fun j => A b j) := by
  have hdetT : Aᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hdet
  intro hrow
  exact IncidenceDistinctCore.columns_pairwise_distinct hdetT hab (by
    funext j
    have := congrFun hrow j
    simpa [Matrix.transpose_apply] using this)

/-- The row map of a nonzero-determinant matrix is
    injective. -/
theorem rows_injective {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0) :
    Function.Injective (fun i j => A i j) := by
  intro a b h
  by_contra hab
  exact rows_pairwise_distinct hdet hab h

/-- A selected summand family with nonzero determinant
    is injective as a family of vectors. -/
theorem selected_family_injective {n m : ℕ}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (hdet : (Matrix.of fun i j => ∑ k, f j k i).det ≠ 0) :
    ∃ c : Fin n → Fin m,
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      Function.Injective (fun j => f j (c j)) := by
  obtain ⟨c, hc, hdist⟩ :=
    IncidenceDistinctCore.selected_summands_pairwise_distinct f hdet
  refine ⟨c, hc, fun a b h => ?_⟩
  by_contra hab
  exact hdist a b hab h

end IncidenceInjectiveCore
