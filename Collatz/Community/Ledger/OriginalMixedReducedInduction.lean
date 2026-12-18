import Collatz.Community.Ledger.OriginalPrimitiveFourResidual
import Collatz.Community.Ledger.OriginalGateSubstitution

/-! # Removing the proved families from both sides of the remaining induction

At an outer, middle or third label of a physical four-label chain, the
next comparison has strictly lower original rank. The terminal label is
available to later proofs when it still needs a comparison of its own.
-/
namespace CollatzConjecture.OriginalMixedReducedInduction

open OriginalPrimitiveTwoContacts (B C D Edge)
open OriginalRowZeroTemplateRealization (Step)
open OriginalRowZeroDistinctDefects (Branch chart)
open OriginalPrimitiveFourResidual (Four)
open OriginalSinglePairReduction (Q upper Invariant)
open OriginalRemainingPairAlternative (Total Complete)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OriginalGateSubstitution (remainingGates)
set_option Elab.async false

def Removed (x : ℕ) : Prop := (∃ b : Branch, OriginalRowZeroJointTemplates.Physical (chart b) x) ∨
  ∃ v E, Four v E ∧ (x=B v ∨ x=C v ∨ x=D v)

def Remaining (x : ℕ) : Prop := Residual4 x ∧ ¬Removed x

private theorem use_edge {P X i : ℕ} (edge : Edge P X i) {A : ℕ→Prop} (inv : Invariant A)
    (below : TriplingAgreementBelowWith V A P) : Q A P := by
  have lo:=edge.large
  have ph:=edge.child_profile
  exact (edge.coupled.agreement inv).mpr (below X (by omega) (by omega) edge.rank)

theorem removed_step {x : ℕ} (known : Removed x) (A : ℕ→Prop) (inv : Invariant A)
    (below : TriplingAgreementBelowWith V A x) : Q A x := by
  rcases known with ⟨b,v,rfl,old⟩|⟨v,E,h,outer|middle|inner⟩
  · exact old.callback inv below
  · subst x;exact use_edge h.first inv below
  · subst x;exact use_edge h.second inv below
  · subst x;exact h.third.callback inv below

theorem restricted : StepOn Residual4 ↔ StepOn Remaining := by
  constructor
  · intro full A inv x xp sparse rem below
    exact full A inv x xp sparse rem.1 below
  · intro rest A inv x xp sparse residual below
    by_cases known : Removed x
    · exact removed_step known A inv below
    · exact rest A inv x xp sparse ⟨residual,known⟩ below

/-- A remaining label only needs the earlier retained gate equations.
All uses of a removed gate can be replaced throughout a finite proof. -/
theorem retained_gates : StepOn Residual4 ↔ ∀ A : ℕ→Prop, Invariant A → ∀ x : ℕ,
    0<x → S x → Remaining x → (∀ c∈remainingGates Removed x, Q A c) → Q A x :=
  OriginalGateSubstitution.reduced_step_iff (fun _ known=>removed_step known) Residual4

/-- In particular, the unrestricted direct-or-one-cheaper-pair question
on the retained originals is an exact formulation of the conjecture. -/
theorem one_child_iff (paper : Total ↔ StepOn Residual4) : Total ↔ Complete Remaining :=
  OriginalRemainingPairAlternative.total_iff_complete (paper.trans restricted)

#print axioms retained_gates
#print axioms one_child_iff
end CollatzConjecture.OriginalMixedReducedInduction
