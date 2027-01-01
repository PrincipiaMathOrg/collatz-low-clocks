import Mathlib
import Collatz.Community.Ledger.IncidenceEndpointPackage

/- [lean-i] BACKUP do-not-submit until
   IncidenceEndpointPackage lands (one in-flight check
   discipline); append after SourceRuleDescentChainTerminal
   on next driver restart. Grounded-or-smaller column
   consumer (lean-0bbef7abaf72): each first-layer column
   sum is either exactly its own unit column (path
   endpoint grounded outside the retained set) or its own
   unit column plus a unit column at a strictly smaller
   index (endpoint retained and smaller), as in
   n-5b68e2accf after grounding. Then distinct labels,
   both determinants nonzero and an incident permutation
   follow in one step. Abstract only: components, actual
   requests/pivots, incidence identification and StepOnS
   NOT established. Collatz not proved. -/

namespace IncidenceGroundedOrSmallerPackage

open Matrix

theorem exists_distinct_labels_of_grounded_or_smaller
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
    (hcol : ∀ j, (∀ i, (∑ k, f j k i)
        = (Pi.single j 1 : Fin n → ZMod 2) i) ∨
      ∃ b : Fin n, b < j ∧ ∀ i, (∑ k, f j k i)
        = (Pi.single j 1 : Fin n → ZMod 2) i
          + (Pi.single b 1 : Fin n → ZMod 2) i) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      ∃ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      Function.Injective (fun j => ρ (c j)) ∧
      Function.Injective (fun j => π (c j) (d j)) ∧
      (∀ i : Fin n, g i (c i) (d i) (σ i) ≠ 0) := by
  have hex : ∀ j : Fin n, ∃ e : Fin n → ZMod 2,
      (e = 0 ∨ ∃ b : Fin n, b < j ∧ e = Pi.single b 1) ∧
      ∀ i, (∑ k, f j k i)
        = (Pi.single j 1 : Fin n → ZMod 2) i + e i := by
    intro j
    rcases hcol j with h0 | ⟨b, hb, hcolb⟩
    · exact ⟨0, Or.inl rfl, fun i => by rw [h0 i]; simp⟩
    · exact ⟨Pi.single b 1, Or.inr ⟨b, hb, rfl⟩, hcolb⟩
  choose e he hcole using hex
  exact IncidenceEndpointPackage.exists_distinct_labels_of_endpoint_columns
    f g F H ρ π hf hg hfg e (fun j => (he j)) hcole

end IncidenceGroundedOrSmallerPackage
