import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup00
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup01
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup02
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup03
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup04
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup05
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup06
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup07
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup08
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup09
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup10
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup11
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup12
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup13
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup14
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup15
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup16
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup17
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup18
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup19
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup20
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup21
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup22
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup23
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup24
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup25
import Collatz.Community.Ledger.OneFamilyIssuerPaymentGroup26

namespace CollatzConjecture.OneFamilyIssuerPayments

open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilyIssuerPayment

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def sections : List Section := List.flatten [
  OneFamilyIssuerPaymentGroup00.sections,
  OneFamilyIssuerPaymentGroup01.sections,
  OneFamilyIssuerPaymentGroup02.sections,
  OneFamilyIssuerPaymentGroup03.sections,
  OneFamilyIssuerPaymentGroup04.sections,
  OneFamilyIssuerPaymentGroup05.sections,
  OneFamilyIssuerPaymentGroup06.sections,
  OneFamilyIssuerPaymentGroup07.sections,
  OneFamilyIssuerPaymentGroup08.sections,
  OneFamilyIssuerPaymentGroup09.sections,
  OneFamilyIssuerPaymentGroup10.sections,
  OneFamilyIssuerPaymentGroup11.sections,
  OneFamilyIssuerPaymentGroup12.sections,
  OneFamilyIssuerPaymentGroup13.sections,
  OneFamilyIssuerPaymentGroup14.sections,
  OneFamilyIssuerPaymentGroup15.sections,
  OneFamilyIssuerPaymentGroup16.sections,
  OneFamilyIssuerPaymentGroup17.sections,
  OneFamilyIssuerPaymentGroup18.sections,
  OneFamilyIssuerPaymentGroup19.sections,
  OneFamilyIssuerPaymentGroup20.sections,
  OneFamilyIssuerPaymentGroup21.sections,
  OneFamilyIssuerPaymentGroup22.sections,
  OneFamilyIssuerPaymentGroup23.sections,
  OneFamilyIssuerPaymentGroup24.sections,
  OneFamilyIssuerPaymentGroup25.sections,
  OneFamilyIssuerPaymentGroup26.sections]

theorem count : sections.length=645 := by decide +kernel

theorem original (row k : ℕ) (f : Filing)
    (found : ∃ s ∈ sections, s.id=row ∧ s.filing=f ∧ ∃ c ∈ s.receipts, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer f k) (Nat.size (issuer f k)) (issuer f k)=false)
    (below : TriplingAgreementBelowWith V P (buyer f k)) : Q P (buyer f k) := by
  obtain ⟨s,_,_,rfl,c,mem,readout⟩ := found
  exact OneFamilyIssuerPayment.original s.filing s.paths c (List.all_eq_true.mp s.verified c mem) k readout inv live below
#print axioms count
#print axioms original
end CollatzConjecture.OneFamilyIssuerPayments
