import Mathlib
import Collatz.Community.Ledger.IncidenceSelectionCore
import Collatz.Community.Ledger.IncidenceDistinctCore

/- [lean-i] Two-stage incidence package (lean-0bbef7abaf72),
   assembling the landed IncidenceSelectionCore and
   IncidenceDistinctCore into the shape of n-5b68e2accf:
   triangular path sums have determinant 1; a two-stage
   choice retains BOTH layer determinants, both layers'
   selected vectors are pairwise distinct, and a
   permutation meets only nonzero second-layer entries.
   Label form: when each summand is either a fixed
   labelled vector or zero (off-path encoding), the
   chosen first-layer labels and second-layer labels
   are injective -- distinct requests and distinct
   pivots. Abstract only: SourceRule, actual paper
   requests, sparse pivot paths, incidence identification
   and StepOnS are NOT established. Collatz not proved. -/

namespace IncidenceTwoStagePackage

open Matrix

/-- Path-sum determinant: an upper-triangular matrix over
    ZMod 2 with unit diagonal (column j is the unit column
    at j plus entries only at smaller indices) has
    determinant 1. -/
theorem det_eq_one_of_upperTriangular_diag_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hupper : ∀ i j : Fin n, j < i → A i j = 0)
    (hdiag : ∀ i : Fin n, A i i = 1) :
    A.det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [hdiag]
  · intro i j hij
    exact hupper i j hij

/-- Two-stage package: some choice of one first-layer
    summand and one second-layer summand per column keeps
    both layer determinants nonzero, both layers' selected
    vectors are pairwise distinct, and some permutation
    meets only nonzero second-layer entries. -/
theorem exists_two_stage_package {n m l : ℕ}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (g : Fin n → Fin m → Fin l → Fin n → ZMod 2)
    (hfg : ∀ j k i, f j k i = ∑ t, g j k t i)
    (hdet : (Matrix.of fun i j => ∑ k, f j k i).det ≠ 0) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      ∃ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      (∀ a b : Fin n, a ≠ b → f a (c a) ≠ f b (c b)) ∧
      (∀ a b : Fin n, a ≠ b →
        g a (c a) (d a) ≠ g b (c b) (d b)) ∧
      (∀ i : Fin n, g i (c i) (d i) (σ i) ≠ 0) := by
  obtain ⟨c, hc⟩ :=
    IncidenceSelectionCore.exists_choice_det_ne_zero f hdet
  have hc' : (Matrix.of fun i j => ∑ t, g j (c j) t i).det ≠ 0 := by
    have heq : (Matrix.of fun i j => ∑ t, g j (c j) t i)
        = Matrix.of fun i j => f j (c j) i := by
      ext i j
      simp only [Matrix.of_apply]
      rw [← hfg j (c j) i]
    rw [heq]
    exact hc
  obtain ⟨d, hd⟩ :=
    IncidenceSelectionCore.exists_choice_det_ne_zero
      (fun j t i => g j (c j) t i) hc'
  obtain ⟨σ, hσ⟩ :=
    IncidenceSelectionCore.exists_perm_ne_zero_of_det_ne_zero hd
  refine ⟨c, d, σ, hc, hd, ?_, ?_, ?_⟩
  · intro a b hab hEq
    exact IncidenceDistinctCore.columns_pairwise_distinct
      hc hab (by
        funext i
        have h := congrFun hEq i
        simpa using h)
  · intro a b hab hEq
    exact IncidenceDistinctCore.columns_pairwise_distinct
      hd hab (by
        funext i
        have h := congrFun hEq i
        simpa using h)
  · intro i
    have h := hσ i
    simpa using h

/-- Label form: if every first-layer summand is either the
    fixed labelled vector `F (ρ k)` or zero (the off-path
    encoding), and every second-layer summand is either
    `H (π k t)` or zero, then the chosen labels are
    injective: distinct first-layer labels and distinct
    second-layer labels, with both determinants nonzero
    and a permutation meeting only nonzero second-layer
    entries. -/
theorem exists_distinct_labels_package {n m l : ℕ}
    {α β : Type*}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (g : Fin n → Fin m → Fin l → Fin n → ZMod 2)
    (F : α → Fin n → ZMod 2)
    (H : β → Fin n → ZMod 2)
    (ρ : Fin m → α)
    (π : Fin m → Fin l → β)
    (hf : ∀ j k, f j k = F (ρ k) ∨ f j k = 0)
    (hg : ∀ j k t, g j k t = H (π k t) ∨ g j k t = 0)
    (hfg : ∀ j k i, f j k i = ∑ t, g j k t i)
    (hdet : (Matrix.of fun i j => ∑ k, f j k i).det ≠ 0) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      ∃ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      Function.Injective (fun j => ρ (c j)) ∧
      Function.Injective (fun j => π (c j) (d j)) ∧
      (∀ i : Fin n, g i (c i) (d i) (σ i) ≠ 0) := by
  obtain ⟨c, d, σ, hc, hd, hfdist, hgdist, hσ⟩ :=
    exists_two_stage_package f g hfg hdet
  have hfne : ∀ j : Fin n, f j (c j) ≠ 0 := by
    intro j hj
    obtain ⟨i, hi⟩ :=
      IncidenceDistinctCore.exists_nonzero_in_column hc j
    apply hi
    have h := congrFun hj i
    simpa using h
  have hgne : ∀ j : Fin n, g j (c j) (d j) ≠ 0 := by
    intro j hj
    obtain ⟨i, hi⟩ :=
      IncidenceDistinctCore.exists_nonzero_in_column hd j
    apply hi
    have h := congrFun hj i
    simpa using h
  have hfeq : ∀ j : Fin n, f j (c j) = F (ρ (c j)) := by
    intro j
    rcases hf j (c j) with h | h
    · exact h
    · exact absurd h (hfne j)
  have hgeq : ∀ j : Fin n,
      g j (c j) (d j) = H (π (c j) (d j)) := by
    intro j
    rcases hg j (c j) (d j) with h | h
    · exact h
    · exact absurd h (hgne j)
  refine ⟨c, d, σ, hc, hd, ?_, ?_, hσ⟩
  · intro a b hab
    have hab' : ρ (c a) = ρ (c b) := hab
    by_contra hne
    apply hfdist a b hne
    rw [hfeq a, hfeq b, hab']
  · intro a b hab
    have hab' : π (c a) (d a) = π (c b) (d b) := hab
    by_contra hne
    apply hgdist a b hne
    rw [hgeq a, hgeq b, hab']

end IncidenceTwoStagePackage
