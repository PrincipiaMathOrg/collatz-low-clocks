import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilySparseReturnExitBuyers
namespace CollatzConjecture.OneFamilySparseReturnExitCharge
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open HeightOneSparseJacobiOriginal (Accepts)
open OneFamilyResidual (StepOn)

theorem original8 {B : ℕ} (hit : Accepts B 283951017802 743008370688)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  have p : 743008370688=2^22*3^11 := by decide +kernel
  rw [p] at hit
  obtain ⟨j,h⟩ := (HeightOneSparseJacobiOriginal.actual_membership B 283951017802 22 11).mp hit
  rw [← p] at h
  subst B
  exact OneFamilySparseReturnExitBuyers.original8 j inv below

theorem original6973 {B : ℕ} (hit : Accepts B 270398009674 835884417024)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  have p : 835884417024=2^19*3^13 := by decide +kernel
  rw [p] at hit
  obtain ⟨j,h⟩ := (HeightOneSparseJacobiOriginal.actual_membership B 270398009674 19 13).mp hit
  rw [← p] at h
  subst B
  exact OneFamilySparseReturnExitBuyers.original6973 j inv below

def Selected (B : ℕ) := Accepts B 283951017802 743008370688 ∨ Accepts B 270398009674 835884417024
theorem residual : StepOn TriplingFullHorizonResidual.Residual4 ↔ StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ¬ Selected B) := by
  constructor
  · intro all P inv B pos src h below
    exact all P inv B pos src h.1 below
  · intro rest P inv B pos src h below
    by_cases selected : Selected B
    · rcases selected with first|second
      · exact original8 first inv below
      · exact original6973 second inv below
    · exact rest P inv B pos src ⟨h,selected⟩ below
#print axioms original8
#print axioms original6973
#print axioms residual
end CollatzConjecture.OneFamilySparseReturnExitCharge
