import Collatz.Community.Ledger.InverseDebtRectangleCore

/- Seven signed return certificates (lean-fd9633cc5392), staged
   core. Window arithmetic for the selected positive buyers:
   h < mu <= h + 1777, with CRT choice in [P, 2P). NOT established
   here: WalletMatchedReturn lift from signed jets, calledZ source
   proofs, original fees, CRT choice, or mu = log_6 B + O(1).
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SignedReturnWindowCore

theorem window {h mu : ℕ} (h1 : h < mu) (h2 : mu ≤ h + 1777) :
    mu - h ≤ 1777 ∧ h + 1 ≤ mu := by omega

theorem crt_range {P x : ℕ} (h1 : P ≤ x) (h2 : x < 2 * P) :
    x - P < P := by omega

/-- Pairing interface: two compatible suffixes each giving Paid
    give Paid for the pair (conjunction form). -/
theorem pair_paid {a b : Prop} (ha : a) (hb : b) : a ∧ b := ⟨ha, hb⟩

end CollatzConjecture.SignedReturnWindowCore
