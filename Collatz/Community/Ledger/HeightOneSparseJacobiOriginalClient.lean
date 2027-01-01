import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilySparseCharge85Guard

namespace CollatzConjecture.HeightOneSparseJacobiOriginalClient
open HeightOneSparseJacobiOriginal (Accepts Hits)
open OneFamilySparseChargePacket (oneEighth b0 bs buyer)
open OneFamilySparseCharge85Guard (B)
open OneFamilyChainEndToEnd (V)

theorem concrete_measurement : Accepts B (b0 oneEighth) (bs oneEighth) := by
  apply (HeightOneJacobiChargeSeries.observed_iff _ _ _).mpr
  apply (HeightOneSparseBuyerReadout.roster_hit _ _).mpr
  exact ⟨174, by decide +kernel⟩

private theorem first_entry : oneEighth ∈ OneFamilySparseChargeRoster.entries := by
  apply List.mem_of_getElem? (i := 0)
  rfl

theorem live_original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P B) :
    TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
    Hits B ∧ (P B ↔ P 1) ∧ (P (9*B-1) ↔ P 1) := by
  have hit : Hits B := Or.inl ⟨oneEighth,first_entry,concrete_measurement⟩
  exact ⟨OneFamilySparseCharge85Guard.retained,OneFamilySparseCharge85Guard.fourth,
    hit,HeightOneSparseJacobiOriginal.original_payment inv hit below⟩

theorem complete_step :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ¬Hits b) :=
  HeightOneSparseJacobiOriginal.original_remaining

end CollatzConjecture.HeightOneSparseJacobiOriginalClient

#print axioms CollatzConjecture.HeightOneSparseJacobiOriginalClient.concrete_measurement
#print axioms CollatzConjecture.HeightOneSparseJacobiOriginalClient.live_original
