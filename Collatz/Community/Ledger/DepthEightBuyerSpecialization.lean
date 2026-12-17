import Collatz.Community.Ledger.DepthEightShieldPayments
import Collatz.Community.Ledger.Row314BuyerFootprints
namespace CollatzConjecture.DepthEightBuyerSpecialization
open DepthEightShieldContacts
open Row314BuyerFootprints (Allowed weight)

theorem paidA (L q : ℕ) : Row314CommonRank.Paid (weight L) (DepthEightShieldPayments.ProofA.h q) :=
  DepthEightShieldPayments.ProofA.paid (Allowed L) L q

theorem currentA {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L q : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (A.b q)) :
    (P (A.b q) ↔ P (9*A.b q-1)) ∧ (P (81*A.v q-1) ↔ P (A.v q-1)) :=
  DepthEightShieldPayments.ProofA.current (Allowed L) inv L q below

#print axioms currentA
#print axioms paidA

theorem paidB (L q : ℕ) : Row314CommonRank.Paid (weight L) (DepthEightShieldPayments.ProofB.h q) :=
  DepthEightShieldPayments.ProofB.paid (Allowed L) L q

theorem currentB {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L q : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (B.b q)) :
    (P (B.b q) ↔ P (9*B.b q-1)) ∧ (P (81*B.v q-1) ↔ P (B.v q-1)) :=
  DepthEightShieldPayments.ProofB.current (Allowed L) inv L q below

#print axioms currentB
#print axioms paidB
end CollatzConjecture.DepthEightBuyerSpecialization
