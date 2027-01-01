import Mathlib
import Collatz.Community.Ledger.IncidencePathTelescope

/- [lean-i] BACKUP do-not-submit until IncidencePathTelescope
   lands (one in-flight check discipline, driver v6 stage
   order). Endpoint-distinctness form of path telescoping
   (lean-0bbef7abaf72): over ZMod 2 the edge-column sum
   along a path is nonzero iff its endpoints differ, and
   its coordinate at the initial endpoint is 1 when the
   final endpoint differs. Consumer: a request path from
   m to a distinct (grounded/smaller) endpoint carries a
   nonzero column with unit entry at m, the diagonal
   input to IncidencePathPackage. Abstract only: actual
   requests/pivots, incidence identification and StepOnS
   NOT established. Collatz not proved. -/

namespace IncidencePathNonzero

open Finset

theorem single_add_single_ne_zero {n : ℕ} {a b : Fin n}
    (h : a ≠ b) :
    (Pi.single a 1 : Fin n → ZMod 2) + Pi.single b 1 ≠ 0 := by
  intro hzero
  have hcoord := congrFun hzero a
  have h10 : (1 : ZMod 2) = 0 := by
    simpa [Pi.add_apply, Pi.single_apply, h, Ne.symm h] using hcoord
  exact one_ne_zero h10

theorem single_add_single_eq_zero {n : ℕ} (a : Fin n) :
    (Pi.single a 1 : Fin n → ZMod 2) + Pi.single a 1 = 0 :=
  IncidencePathTelescope.single_add_self a

theorem path_sum_ne_zero_of_endpoints_ne {n : ℕ}
    (v : ℕ → Fin n) (k : ℕ) (h : v 0 ≠ v k) :
    (∑ i ∈ Finset.range k,
      ((Pi.single (v i) 1 : Fin n → ZMod 2)
        + Pi.single (v (i + 1)) 1)) ≠ 0 := by
  rw [IncidencePathTelescope.sum_edge_single v k]
  exact single_add_single_ne_zero h

theorem path_sum_eq_zero_of_endpoints_eq {n : ℕ}
    (v : ℕ → Fin n) (k : ℕ) (h : v k = v 0) :
    (∑ i ∈ Finset.range k,
      ((Pi.single (v i) 1 : Fin n → ZMod 2)
        + Pi.single (v (i + 1)) 1)) = 0 := by
  rw [IncidencePathTelescope.sum_edge_single v k, h]
  exact single_add_single_eq_zero (v 0)

theorem path_sum_apply_initial {n : ℕ}
    (v : ℕ → Fin n) (k : ℕ) (h : v 0 ≠ v k) :
    ((∑ i ∈ Finset.range k,
      ((Pi.single (v i) 1 : Fin n → ZMod 2)
        + Pi.single (v (i + 1)) 1)) : Fin n → ZMod 2) (v 0) = 1 := by
  rw [IncidencePathTelescope.sum_edge_single v k]
  simp [Pi.add_apply, Pi.single_apply, h, Ne.symm h]

theorem grounded_path_sum_ne_zero {n : ℕ}
    (v : ℕ → Fin n) (k : ℕ)
    {γ : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hγadd : ∀ x y, γ (x + y) = γ x + γ y)
    (hγend : γ (Pi.single (v k) 1) = 0)
    (hγstart : γ (Pi.single (v 0) 1) ≠ 0) :
    γ (∑ i ∈ Finset.range k,
      ((Pi.single (v i) 1 : Fin n → ZMod 2)
        + Pi.single (v (i + 1)) 1)) ≠ 0 := by
  rw [IncidencePathTelescope.grounded_path_sum v k hγadd hγend]
  exact hγstart

end IncidencePathNonzero
