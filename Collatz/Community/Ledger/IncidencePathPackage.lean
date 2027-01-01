import Mathlib
import Collatz.Community.Ledger.IncidenceTwoStagePackage

/- [lean-i] BACKUP do-not-submit until IncidenceTwoStagePackage
   lands. Consumer one-shot (lean-0bbef7abaf72): if the
   first-layer column sums form a unit-diagonal
   upper-triangular matrix (request-path sums: unit at m
   plus smaller-index entries, n-5b68e2accf) and summands
   carry the off-path zero label encoding, then distinct
   first-layer labels, distinct second-layer labels, both
   determinants nonzero and an incident permutation follow
   in one step. Abstract only: components, actual
   requests/pivots, incidence identification and StepOnS
   NOT established. Collatz not proved. -/

namespace IncidencePathPackage

open Matrix

theorem exists_distinct_labels_of_triangular_path_sums
    {n m l : ℕ} {α β : Type*}
    (f : Fin n → Fin m → Fin n → ZMod 2)
    (g : Fin n → Fin m → Fin l → Fin n → ZMod 2)
    (F : α → Fin n → ZMod 2)
    (H : β → Fin n → ZMod 2)
    (ρ : Fin m → α)
    (π : Fin m → Fin l → β)
    (hf : ∀ j k, f j k = F (ρ k) ∨ f j k = 0)
    (hg : ∀ j k t, g j k t = H (π k t) ∨ g j k t = 0)
    (hfg : ∀ j k i, f j k i = ∑ t, g j k t i)
    (hupper : ∀ i j : Fin n, j < i → (∑ k, f j k i) = 0)
    (hdiag : ∀ i : Fin n, (∑ k, f i k i) = 1) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      ∃ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      Function.Injective (fun j => ρ (c j)) ∧
      Function.Injective (fun j => π (c j) (d j)) ∧
      (∀ i : Fin n, g i (c i) (d i) (σ i) ≠ 0) := by
  have hdet :
      (Matrix.of fun i j => ∑ k, f j k i).det ≠ 0 := by
    have h1 :=
      IncidenceTwoStagePackage.det_eq_one_of_upperTriangular_diag_one
        (A := Matrix.of fun i j => ∑ k, f j k i)
        (fun i j hij => hupper i j hij)
        (fun i => hdiag i)
    rw [h1]
    exact one_ne_zero
  exact IncidenceTwoStagePackage.exists_distinct_labels_package
    f g F H ρ π hf hg hfg hdet

end IncidencePathPackage
