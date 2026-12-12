import Collatz.Community.Ledger.Row314DirectChainPriceTable

/-! End-to-end price integration of Mali's n-46005d0a2c data using
Vadym Shvydun's existing AffineHelperChain.Valid checker. -/
namespace CollatzConjecture.Row314DirectChainPayments

open AffineHelperChain (Chain)
open Row314DirectChainPriceTable (batch)
open ThreeHeightSixGateCertificates (value)
open private chapter0 chapter1 chapter2 chapter3 chapter4 chapter5 chapter6 chapter7 chapter8 chapter9 chapter10 chapter11 from Collatz.Community.Ledger.Row314DirectChainPriceTable

set_option exponentiation.threshold 2048
set_option maxRecDepth 60000
set_option maxHeartbeats 120000000

private def valid (C : Chain) : Bool := decide C.Valid

private theorem checked0 : chapter0.all valid = true := by decide +kernel
private theorem checked1 : chapter1.all valid = true := by decide +kernel
private theorem checked2 : chapter2.all valid = true := by decide +kernel
private theorem checked3 : chapter3.all valid = true := by decide +kernel
private theorem checked4 : chapter4.all valid = true := by decide +kernel
private theorem checked5 : chapter5.all valid = true := by decide +kernel
private theorem checked6 : chapter6.all valid = true := by decide +kernel
private theorem checked7 : chapter7.all valid = true := by decide +kernel
private theorem checked8 : chapter8.all valid = true := by decide +kernel
private theorem checked9 : chapter9.all valid = true := by decide +kernel
private theorem checked10 : chapter10.all valid = true := by decide +kernel
private theorem checked11 : chapter11.all valid = true := by decide +kernel

theorem checked : batch.all valid = true := by
  simp only [batch,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,Bool.and_self]

/-- Every listed caller can use all three helpers at the one actual common
rank, with no remaining geometry, smallness, ticket or price hypotheses. -/
theorem pay {C : Chain} (member : C ∈ batch) (E : ℕ → Prop) (L z : ℕ)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (value C.caller z)) :
    P (value C.caller z) ↔ P (9*value C.caller z-1) := by
  apply Row314DirectChainPriceTable.pay member _ E L z inv below
  exact of_decide_eq_true (List.all_eq_true.mp checked C member)

#print axioms checked
#print axioms pay
end CollatzConjecture.Row314DirectChainPayments
