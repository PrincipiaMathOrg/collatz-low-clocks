import Collatz.Community.Ledger.OneFamilySparseValuationBall
import Collatz.Community.Ledger.OneFamilySparseCharacterResidual

namespace CollatzConjecture.OneFamilySparseValuationBallClient

open OneFamilySparseValuationBall
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)

theorem original_class {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {v : ℕ}
    (hv : v%3^70=296335269585363538046124774847900)
    (below : TriplingAgreementBelowWith V P (10+144*v)) : Q P (10+144*v) :=
  raw_wallet inv hv below

theorem previous_phases {k t u : ℕ} (hk : 67≤k)
    (phase : 2^27*(1459+4096*t)=15548057+3^(k+14)*u) :
    (1+3*t)%radius=residue := by
  apply (ball_iff t).mp
  have dvd : 3^69 ∣ 3^(k+14) := pow_dvd_pow 3 (by omega)
  have num : 2^27*(1459+4096*t)-15548057=3^(k+14)*u := by omega
  rw [num]
  exact dvd.trans (dvd_mul_right _ _)

theorem original_step : StepOn Residual4 ↔
    StepOn (fun c => Residual4 c ∧ ∀ j,c≠buyer j) := residual_iff

theorem witnessed {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer 18717988199073305977251745)) :
    let b := buyer 18717988199073305977251745
    S b ∧ Residual4 b ∧ (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  let j : ℕ := 18717988199073305977251745
  change S (buyer j) ∧ Residual4 (buyer j) ∧ _
  have id : buyer j=OneFamilySparseCharacterConnector.buyer 596474065321396 := by decide +kernel
  have admitted : S (buyer j) := id ▸ OneFamilySparseCharacterConnectorGuard.sample_support
  have guard : Residual4 (buyer j) := id ▸ OneFamilySparseCharacterResidual.sample_residual
  have ground : buyer j≤V (buyer j) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  exact ⟨admitted,guard,shared_wallet inv (buyer j) j below (by omega)⟩

#print axioms OneFamilySparseValuationBall.of_sources
#print axioms OneFamilySparseValuationBall.contacts
#print axioms original_class
#print axioms previous_phases
#print axioms original_step
#print axioms witnessed
end CollatzConjecture.OneFamilySparseValuationBallClient
