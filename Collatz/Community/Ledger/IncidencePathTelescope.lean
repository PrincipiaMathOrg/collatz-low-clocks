import Mathlib

/- [lean-i] BACKUP do-not-submit until IncidenceTwoStagePackage
   lands (one in-flight check discipline). Path incidence
   telescoping (lean-0bbef7abaf72): over ZMod 2, the sum of
   the incidence columns of the edges of a vertex path
   v 0, v 1, ..., v k is the sum of the endpoint columns;
   interior vertices cancel in pairs. This is the identity
   behind the request-path column sum in n-5b68e2accf
   (unit column at m plus possibly a smaller-index column,
   after grounding). Abstract only: components, actual
   requests/pivots and StepOnS NOT established. -/

namespace IncidencePathTelescope

open Finset

/-- A unit column over ZMod 2 cancels against itself. -/
theorem single_add_self {n : ℕ} (a : Fin n) :
    (Pi.single a 1 : Fin n → ZMod 2) + Pi.single a 1 = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext i
  by_cases h : i = a <;> simp [h, h11]

/-- Telescoping: sum of edge incidence columns along the
    path `v 0, ..., v k` equals the endpoint columns. -/
theorem sum_edge_single {n : ℕ} (v : ℕ → Fin n) :
    ∀ k : ℕ,
      (∑ i ∈ Finset.range k,
        ((Pi.single (v i) 1 : Fin n → ZMod 2)
          + Pi.single (v (i + 1)) 1))
        = Pi.single (v 0) 1 + Pi.single (v k) 1 := by
  intro k
  induction k with
  | zero =>
      simp [single_add_self]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hcancel :
          (Pi.single (v k) 1 : Fin n → ZMod 2)
            + Pi.single (v k) 1 = 0 :=
        single_add_self (v k)
      calc (Pi.single (v 0) 1 + Pi.single (v k) 1)
            + (Pi.single (v k) 1 + Pi.single (v (k + 1)) 1)
          = Pi.single (v 0) 1
            + ((Pi.single (v k) 1 + Pi.single (v k) 1)
              + Pi.single (v (k + 1)) 1) := by
            abel
        _ = Pi.single (v 0) 1 + Pi.single (v (k + 1)) 1 := by
            rw [hcancel]
            simp

/-- Grounded form: if the final endpoint column is zero
    after grounding (endpoint outside the retained index
    set, encoded by a zero column), the path sum is the
    initial unit column alone. Stated with an arbitrary
    grounding map that is additive and kills the final
    endpoint column. -/
theorem grounded_path_sum {n : ℕ} (v : ℕ → Fin n) (k : ℕ)
    {γ : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hγadd : ∀ x y, γ (x + y) = γ x + γ y)
    (hγend : γ (Pi.single (v k) 1) = 0) :
    γ (∑ i ∈ Finset.range k,
        ((Pi.single (v i) 1 : Fin n → ZMod 2)
          + Pi.single (v (i + 1)) 1))
      = γ (Pi.single (v 0) 1) := by
  rw [sum_edge_single v k, hγadd, hγend, add_zero]

end IncidencePathTelescope
