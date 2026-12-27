import Collatz.Community.Ledger.IncidenceSelectionCore

/- Distinct requests and sparse pivots, distinctness
   slice (lean-0bbef7abaf72), deepening
   IncidenceSelectionCore: a matrix over ZMod 2 with
   nonzero determinant has pairwise distinct columns,
   no zero column, and a nonzero entry in every row
   and column. Hence selected incidence columns with
   nonzero determinant cannot repeat: equal selected
   edges would give equal columns.
   NOT established: SourceRule, actual requests/pivots,
   incidence identification, StepOnS. Collatz is not
   proved; remainder released open. -/

namespace IncidenceDistinctCore

open Matrix

/-- Columns of a nonzero-determinant matrix are
    pairwise distinct. -/
theorem columns_pairwise_distinct {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0)
    {a b : Fin n} (hab : a ≠ b) :
    (fun i => A i a) ≠ (fun i => A i b) := by
  intro hcol
  apply hdet
  exact Matrix.det_zero_of_column_eq hab (fun i => by
    have := congrFun hcol i
    exact this)

/-- No column of a nonzero-determinant matrix is
    zero; in fact every column has a nonzero entry,
    at the permutation row. -/
theorem exists_nonzero_in_column {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0)
    (j : Fin n) : ∃ i, A i j ≠ 0 := by
  obtain ⟨σ, hσ⟩ :=
    IncidenceSelectionCore.exists_perm_ne_zero_of_det_ne_zero hdet
  exact ⟨σ j, hσ j⟩

/-- Every row of a nonzero-determinant matrix has a
    nonzero entry. -/
theorem exists_nonzero_in_row {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0)
    (r : Fin n) : ∃ j, A r j ≠ 0 := by
  obtain ⟨σ, hσ⟩ :=
    IncidenceSelectionCore.exists_perm_ne_zero_of_det_ne_zero hdet
  refine ⟨σ.symm r, ?_⟩
  have h := hσ (σ.symm r)
  rwa [Equiv.apply_symm_apply] at h

/-- Selected summands with nonzero determinant are
    pairwise distinct as vectors: the distinctness
    conclusion for chosen incidence columns. -/
theorem selected_summands_pairwise_distinct {n m : ℕ}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (hdet : (Matrix.of fun i j => ∑ k, f j k i).det ≠ 0) :
    ∃ c : Fin n → Fin m,
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      ∀ a b : Fin n, a ≠ b → f a (c a) ≠ f b (c b) := by
  obtain ⟨c, hc⟩ :=
    IncidenceSelectionCore.exists_choice_det_ne_zero f hdet
  refine ⟨c, hc, fun a b hab hEq => ?_⟩
  exact columns_pairwise_distinct hc hab (by
    funext i
    have := congrFun hEq i
    simpa using this)

/-- Two-stage selected summands with nonzero
    determinant are pairwise distinct as vectors. -/
theorem two_stage_selected_pairwise_distinct {n m l : ℕ}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (g : Fin n → Fin m → Fin l → Fin n → ZMod 2)
    (hfg : ∀ j k i, f j k i = ∑ t, g j k t i)
    (hdet : (Matrix.of fun i j => ∑ k, f j k i).det ≠ 0) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      ∀ a b : Fin n, a ≠ b →
        g a (c a) (d a) ≠ g b (c b) (d b) := by
  obtain ⟨c, d, hd⟩ :=
    IncidenceSelectionCore.exists_two_stage_choice_det_ne_zero
      f g hfg hdet
  refine ⟨c, d, hd, fun a b hab hEq => ?_⟩
  exact columns_pairwise_distinct hd hab (by
    funext i
    have := congrFun hEq i
    simpa using this)

end IncidenceDistinctCore
