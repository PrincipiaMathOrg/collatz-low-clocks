import Collatz.Community.Ledger.OneFamilySparseCharacterPure

namespace CollatzConjecture.OneFamilySparseCharacterTowerClient

open OneFamilySparseCharacterTower
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)

theorem pure_wallet {k : ℕ} (hk : 67≤k) : ∃ r<3^(k+25),
    (∀ v, Member k v ↔ v%3^(k+25)=r) ∧
    ∀ v, v%3^(k+25)=r → ∀ P : ℕ → Prop,
      (∀ n,P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P (10+144*v) → Q P (10+144*v) :=
  all_cofactors hk

theorem synchronous {k t u s : ℕ} (h : Phase k t u s) :
    shortcutStep^[50+k] (donor s)=degree t ∧
    shortcutStep^[50+k] (9*donor s-1)=9*degree t-1 := raw h

theorem original_step : StepOn Residual4 ↔
    StepOn (fun b => Residual4 b ∧ ∀ t, b=buyer t → ¬Admitted t) := residual_iff

#print axioms pure_wallet
#print axioms synchronous
#print axioms original_step
end CollatzConjecture.OneFamilySparseCharacterTowerClient
