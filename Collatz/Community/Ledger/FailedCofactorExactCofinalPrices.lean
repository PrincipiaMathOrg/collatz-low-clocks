import Collatz.Community.Ledger.FailedCofactorLivePayments

/-! The exact same-witness fees from Desenyon's existing cofinal construction.
No new orbit computation or liveness proof is used. -/

namespace CollatzConjecture.FailedCofactorExactCofinalPrices

open Function
open FailedCofactorAlternatePurchase
open FailedCofactorLivePayments
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (drops)
open private crt source_stays drops_false terminal_price from
  Collatz.Community.Ledger.FailedCofactorLivePayments

theorem cofinal_actual_prices (H : ℕ) :
    ∃ t h v : ℕ, H < t ∧ H < h ∧ S (target t) ∧ 0 < v ∧
      shortcutStep^[19 + 2*h] (terminal t) = 1 + 2*3^h*v ∧
      shortcutStep^[24 + 2*h] (16*terminal t - 1) = v ∧
      196609*(1 + 2*3^h*v) ≤ target t ∧
      196609*v ≤ target t ∧ terminalPaid t ∧
      (∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P (target t) →
          (P (target t) ↔ P (9*target t - 1))) := by
  let h := H + 30
  have deep : 30 ≤ h := by dsimp [h]; omega
  obtain ⟨r,v,rge,rlt,vp,lift⟩ := crt (2*h - 9)
  have tr : r ≤ ray r := by unfold ray; omega
  have exp : H < 2*h - 9 := by dsimp [h]; omega
  have lr : H < r := exp.trans_le ((Nat.le_of_lt
    (Nat.lt_pow_self (n := 2*h - 9) (by decide : 1 < 2))).trans rge)
  have stays := source_stays deep vp rlt lift
  have survives :
      drops (targetSource (ray r)) (Nat.size (targetSource (ray r)))
        (targetSource (ray r)) = false := drops_false _ _ _ stays
  have live : S (target (ray r)) := target_sparse_of_live survives
  obtain ⟨lo,hi⟩ := terminal_visits deep lift
  obtain ⟨lc,uc⟩ := terminal_price deep vp lift
  have paid : terminalPaid (ray r) := by
    refine ⟨19 + 2*h,24 + 2*h,Or.inr ?_⟩
    change 0 < shortcutStep^[19 + 2*h] (terminal (ray r)) ∧
      196609*shortcutStep^[19 + 2*h] (terminal (ray r)) ≤ target (ray r) ∧
      0 < shortcutStep^[24 + 2*h] (16*terminal (ray r) - 1) ∧
      196609*shortcutStep^[24 + 2*h] (16*terminal (ray r) - 1) ≤ target (ray r)
    rw [lo,hi]
    exact ⟨by positivity,lc,vp,uc⟩
  refine ⟨ray r,h,v,lr.trans_le tr,by dsimp [h]; omega,
    live,vp,lo,hi,lc,uc,paid,?_⟩
  intro P inv below
  exact callback_of_paid_of_source inv survives below paid

#print axioms cofinal_actual_prices

end CollatzConjecture.FailedCofactorExactCofinalPrices
