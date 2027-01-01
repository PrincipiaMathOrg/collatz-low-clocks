import Mathlib
import Collatz.Community.Ledger.IncidenceEndpointPackage

/- [lean-i] BACKUP do-not-submit until
   IncidenceEndpointPackage lands (one in-flight check
   discipline). Path-endpoint consumer (lean-0bbef7abaf72):
   if each first-layer column sum is the telescoped path
   column single (v j 0) + single (v j (len j)) -- the
   IncidencePathTelescope.sum_edge_single output -- with
   the path starting at its own index j and ending at a
   strictly smaller index, then distinct first-layer
   labels, distinct second-layer labels, both determinants
   nonzero and an incident permutation follow in one step.
   Abstract only: components, actual requests/pivots,
   incidence identification and StepOnS NOT established. -/

namespace IncidencePathEndpointPackage

open Matrix

theorem exists_distinct_labels_of_paths_to_smaller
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
    (v : Fin n → ℕ → Fin n)
    (len : Fin n → ℕ)
    (hstart : ∀ j, v j 0 = j)
    (hend : ∀ j, v j (len j) < j)
    (hpath : ∀ j i, (∑ k, f j k i)
      = (((Pi.single (v j 0) 1 + Pi.single (v j (len j)) 1) : Fin n → ZMod 2)) i) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      ∃ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      Function.Injective (fun j => ρ (c j)) ∧
      Function.Injective (fun j => π (c j) (d j)) ∧
      (∀ i : Fin n, g i (c i) (d i) (σ i) ≠ 0) :=
  IncidenceEndpointPackage.exists_distinct_labels_of_endpoint_columns
    f g F H ρ π hf hg hfg
    (fun j => Pi.single (v j (len j)) 1)
    (fun j => Or.inr ⟨v j (len j), hend j, rfl⟩)
    (fun j i => by
      rw [hpath j i, hstart j]
      simp [Pi.add_apply])

end IncidencePathEndpointPackage
