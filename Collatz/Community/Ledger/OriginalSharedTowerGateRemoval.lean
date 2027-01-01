import Collatz.Community.Ledger.OriginalDyadicPaidResidual
import Collatz.Community.Ledger.OriginalGateSubstitution

/-! # Removing the paid common-tower gates from the original induction

Both the removed side and the retained side contain arbitrarily large sparse
parents that satisfy the original fourth-residual test. On the removed
side neither arm has to meet the other inside the parent's bit horizon.
-/
namespace CollatzConjecture.OriginalSharedTowerGateRemoval

open OriginalSinglePairReduction (Invariant Q)
open OriginalGateSubstitution (remainingGates)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open WidePaidDiophantine (CZRational23)
set_option Elab.async false

def Removed (B : ℕ) : Prop := S B ∧ B%128=106 ∧ 3^51∣8192*B+25
def Remaining (B : ℕ) : Prop := Residual4 B ∧ ¬Removed B

theorem solved (B : ℕ) (known : Removed B) (I : ℕ→Prop)
    (inv : Invariant I) (below : TriplingAgreementBelowWith V I B) : Q I B := by
  obtain ⟨sparse,phase,u,power⟩:=known
  exact (OriginalFourthSharedTowerReduction.callback phase (by decide : 51≤51) power sparse inv below).2.2

theorem step_iff : StepOn Residual4 ↔ StepOn Remaining := by
  constructor
  · exact fun old I inv B pos sparse rem below=>old I inv B pos sparse rem.1 below
  · intro on I inv B pos sparse residual below
    by_cases h : Removed B
    · exact solved B h I inv below
    · exact on I inv B pos sparse ⟨residual,h⟩ below

/-- Every later finite list of earlier gates may also omit the removed members. -/
theorem gates_iff : StepOn Residual4 ↔ ∀ I : ℕ→Prop, Invariant I → ∀ B : ℕ,
    0<B → S B → Remaining B → (∀ C∈remainingGates Removed B, Q I C) → Q I B :=
  OriginalGateSubstitution.reduced_step_iff solved Residual4

/-- Genuine sparse parents from both sides occur above each cutoff. -/
theorem both_cofinal (cz : CZRational23) (L : ℕ) :
    (∃ B>L, Residual4 B ∧ Removed B ∧ OriginalDyadicPaidResidual.Paid B) ∧
    (∃ C>L, S C ∧ Remaining C) := by
  obtain ⟨B,lb,paid⟩:=OriginalDyadicPaidResidual.cofinal cz L
  obtain ⟨u,site,fees⟩:=paid
  obtain ⟨C,lc,_,_,other,_,_,_⟩:=OriginalSharedTowerResidualFamilies.cofinal_twenty_three cz L
  refine ⟨⟨B,lb,site.residual,⟨site.sparse,site.physical.binary,u,site.power⟩,⟨u,site,fees⟩⟩,
    ⟨C,lc,other.sparse,other.residual,?_⟩⟩
  intro removed
  exact other.exact_height ((pow_dvd_pow 3 (by decide : 23+1≤51)).trans removed.2.2)

#print axioms gates_iff
#print axioms both_cofinal
end CollatzConjecture.OriginalSharedTowerGateRemoval
