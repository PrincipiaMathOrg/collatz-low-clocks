import Collatz.Community.Ledger.OneFamilySparseChargePacket
import Collatz.Community.Ledger.OneFamilySparseCharge85Guard

namespace CollatzConjecture.OneFamilySparseChargePacketClient
open OneFamilySparseChargePacket
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)
open TriplingOneFamilySparseRequests (Q)

theorem all_valid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {c : Charge}
    (ok : Valid c) (j : ℕ) (below : TriplingAgreementBelowWith V P (buyer c j)) :
    (P (buyer c j) ↔ P 1) ∧ (P (9*buyer c j-1) ↔ P 1) := paid inv ok j below

theorem original_step : StepOn Residual4 ↔
    StepOn (fun b => Residual4 b ∧ ∀ c j, Valid c → b≠buyer c j) := residual_iff

theorem full_class {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {v : ℕ}
    (hv : v%3^44=473782753690326876415) (below : TriplingAgreementBelowWith V P (10+144*v)) :
    (P (10+144*v) ↔ P 1) ∧ (P (9*(10+144*v)-1) ↔ P 1) := oneEighth_wallet inv hv below

theorem genuine (P : ℕ → Prop) (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 24742644441643970121270106) :
    let b := 24742644441643970121270106
    S b ∧ Residual4 b ∧ (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  refine ⟨OneFamilySparseCharge85Guard.retained,OneFamilySparseCharge85Guard.fourth,?_⟩
  exact paid inv oneEighth_valid 174 below

#print axioms OneFamilySparseChargePacket.of_sources
#print axioms OneFamilySparseChargePacket.oneEighth_valid
#print axioms all_valid
#print axioms original_step
#print axioms full_class
#print axioms genuine
end CollatzConjecture.OneFamilySparseChargePacketClient
