import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Collatz.Community.Ledger.ExactPrefixCashCore

/- Distinct requests and sparse pivots, algebra slice
   (lean-0bbef7abaf72), formalizing the abstract column
   selection and permutation extraction of n-5b68e2accf
   over ZMod 2: if every column of a matrix with
   nonzero determinant is a finite sum of vectors,
   some choice of a single summand per column still
   has nonzero determinant (twice successively too);
   and a nonzero incidence determinant yields a
   permutation of incident entries. Uniform in the
   matrix size.
   NOT established: SourceRule, actual paper requests,
   sparse pivot paths, distinctness of requests/pivots,
   or StepOnS identification. Collatz is not proved;
   remainder released open. -/

namespace IncidenceSelectionCore

open Matrix Finset

set_option maxHeartbeats 0 in
/-- Column selection: if each column of a matrix over
    ZMod 2 is a sum of m vectors and the determinant
    is nonzero, some choice of one summand per column
    has nonzero determinant. By multilinear expansion
    of the determinant. -/
theorem exists_choice_det_ne_zero {n m : ℕ}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (hdet : (Matrix.of fun i j => ∑ k, f j k i).det ≠ 0) :
    ∃ c : Fin n → Fin m,
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 := by
  have hexpand : (Matrix.of fun i j => ∑ k, f j k i).det
      = ∑ c : Fin n → Fin m,
          (Matrix.of fun i j => f j (c j) i).det := by
    simp only [Matrix.det_apply, Matrix.of_apply]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_univ_sum, Finset.smul_sum]
    congr 1
  rw [hexpand] at hdet
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  exact ⟨c, hc⟩

set_option maxHeartbeats 0 in
/-- Two successive column selections: if each column
    is a sum of vectors each of which is itself a sum,
    some two-stage choice of single summands still has
    nonzero determinant. -/
theorem exists_two_stage_choice_det_ne_zero {n m l : ℕ}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (g : Fin n → Fin m → Fin l → Fin n → ZMod 2)
    (hfg : ∀ j k i, f j k i = ∑ t, g j k t i)
    (hdet : (Matrix.of fun i j => ∑ k, f j k i).det ≠ 0) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_choice_det_ne_zero f hdet
  have hc' : (Matrix.of fun i j => ∑ t, g j (c j) t i).det ≠ 0 := by
    have heq : (Matrix.of fun i j => ∑ t, g j (c j) t i)
        = Matrix.of fun i j => f j (c j) i := by
      ext i j
      simp only [Matrix.of_apply]
      rw [← hfg j (c j) i]
    rw [heq]
    exact hc
  obtain ⟨d, hd⟩ :=
    exists_choice_det_ne_zero (fun j t i => g j (c j) t i) hc'
  exact ⟨c, d, hd⟩

/-- Permutation extraction: a matrix over ZMod 2 with
    nonzero determinant has a permutation all of whose
    entries are nonzero. -/
theorem exists_perm_ne_zero_of_det_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hdet : A.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, A (σ i) i ≠ 0 := by
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨σ, fun i => ?_⟩
  by_contra hi
  apply hσ
  have hprod : ∏ j, A (σ j) j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hprod, smul_zero]

/-- Incidence form: if the incidence matrix of a
    relation on Fin n has nonzero determinant over
    ZMod 2, some permutation is everywhere incident. -/
theorem exists_perm_incident_of_det_ne_zero {n : ℕ}
    {Incident : Fin n → Fin n → Prop} [DecidableRel Incident]
    (hdet : (Matrix.of fun i j =>
      if Incident i j then (1 : ZMod 2) else 0).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Incident (σ i) i := by
  obtain ⟨σ, hσ⟩ := exists_perm_ne_zero_of_det_ne_zero hdet
  refine ⟨σ, fun i => ?_⟩
  by_contra hi
  apply hσ i
  simp [hi]

end IncidenceSelectionCore
