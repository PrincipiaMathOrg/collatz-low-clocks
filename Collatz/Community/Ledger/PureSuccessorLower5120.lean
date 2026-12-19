import Collatz.Community.Ledger.PureSuccessorUpper4736
import Collatz.Community.Ledger.PureWideAffineEval

namespace CollatzConjecture.PureSuccessorLower5120
open Function TriplingNineStackedThree MixedLateSquare
open SuccessorExactEvenGate ExactPureFirstHit
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 400000
set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

def lowerExit (t : ℕ) : ℕ := 3 ^ (11 * grade t + 5) - 1

def LowerPaid (t : ℕ) : Prop :=
  ∃ i ≤ (29 * exponent t) / 10,
    0 < shortcutStep^[i] (lowerExit t) ∧
    rate * ExactEvenGatePrice.last (shortcutStep^[i] (lowerExit t)) <
      ThreeHeightSixRank.W (source t)

/-- Evaluate the actual lower endpoint in bounded-width packets. -/
def check (t j : ℕ) : Bool :=
  let endpoint := PureWideAffineEval.wide j (lowerExit t)
  decide (10 * (8 * j) ≤ 29 * exponent t ∧ 0 < endpoint ∧
    endpoint ≤ limit rate (4617 * source t))

theorem of_check (t j : ℕ) (h : check t j = true) : LowerPaid t := by
  unfold check at h
  obtain ⟨clock, pos, fee⟩ := of_decide_eq_true h
  rw [PureWideAffineEval.wide_eq, PurePackedSteps.steps_eq] at pos fee
  have bound : 8 * j ≤ (29 * exponent t) / 10 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (10 : ℕ))).mpr
    rwa [Nat.mul_comm (8 * j) 10]
  exact ⟨8 * j, bound, pos, (successor_iff (t := t) pos).mpr fee⟩

theorem lowerPay {t : ℕ} {P : ℕ → Prop} (cert : LowerPaid t)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t)) :
    P (source t) ↔ P 1 := by
  obtain ⟨i, _, pos, fee⟩ := cert
  have exit := (MixedLateMargins.exit (grade t)).1
  change shortcutStep^[exponent t] (source t) = lowerExit t at exit
  have transport := label inv (exponent t) (source t)
  rw [exit] at transport
  exact transport.trans ((label inv i (lowerExit t)).trans (wallet inv below pos fee))

theorem bothPay {t : ℕ} {P : ℕ → Prop} (lower : LowerPaid t)
    (upper : PureSuccessorUpper4096.Paid t)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t)) :
    P (source t) ↔ P (9 * source t - 1) :=
  (lowerPay lower inv below).trans (PureSuccessorUpper4096.upperPay upper inv below).symm

theorem grade5120 : LowerPaid 5120 := of_check 5120 119884 (by decide +kernel)

theorem grade5566 : LowerPaid 5566 := of_check 5566 131572 (by decide +kernel)

theorem compare5120 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (source 5120)) :
    P (source 5120) ↔ P (9 * source 5120 - 1) :=
  bothPay grade5120 (PureSuccessorUpper4736.certificates 5120 (by decide) (by decide)) inv below

#print axioms of_check
#print axioms bothPay
#print axioms grade5120
#print axioms grade5566
#print axioms compare5120
end CollatzConjecture.PureSuccessorLower5120
