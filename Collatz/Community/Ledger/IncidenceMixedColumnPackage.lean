import Mathlib
import Collatz.Community.Ledger.IncidenceGroundedOrSmallerPackage

/- [lean-i] BACKUP do-not-submit until
   IncidenceGroundedOrSmallerPackage lands (one
   in-flight check discipline); append after
   SourceRuleDescentChainUniqueMin on next driver
   restart. Mixed grounded/path column consumer
   (lean-0bbef7abaf72): each first-layer column sum is
   either exactly its own unit column (endpoint
   grounded outside the retained set) or the telescoped
   path column single j + single b with b < j (endpoint
   retained and smaller), the two cases of
   n-5b68e2accf side by side. Distinct labels, both
   determinants nonzero and an incident permutation
   follow in one step. Abstract only: components,
   actual requests/pivots, incidence identification and
   StepOnS NOT established. Collatz not proved. -/

namespace IncidenceMixedColumnPackage

open Matrix

theorem exists_distinct_labels_of_mixed_columns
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
        = (((Pi.single j 1 + Pi.single b 1) : Fin n → ZMod 2)) i) :
    ∃ c : Fin n → Fin m, ∃ d : Fin n → Fin l,
      ∃ σ : Equiv.Perm (Fin n),
      (Matrix.of fun i j => f j (c j) i).det ≠ 0 ∧
      (Matrix.of fun i j => g j (c j) (d j) i).det ≠ 0 ∧
      Function.Injective (fun j => ρ (c j)) ∧
      Function.Injective (fun j => π (c j) (d j)) ∧
      (∀ i : Fin n, g i (c i) (d i) (σ i) ≠ 0) := by
  refine IncidenceGroundedOrSmallerPackage.exists_distinct_labels_of_grounded_or_smaller
    f g F H ρ π hf hg hfg (fun j => ?_)
  rcases hcol j with h0 | ⟨b, hb, hbcol⟩
  · exact Or.inl h0
  · exact Or.inr ⟨b, hb, fun i => by
      rw [hbcol i]; simp [Pi.add_apply]⟩

end IncidenceMixedColumnPackage
